import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Supervised answers and two levels of decisions

A role identifies a move at a fresh root. For a known root the observed
action fixes one slot in a uniformly permuted role list. Two slots have
the same continuation value for the special policy. Marginal supervision
cannot distinguish the two after summing out this ordering.

The second calculation allows the state of the querying algorithm to
change after every answer. It prices the first discrepancy with an
ordinary transcript by tail events in the simulated queries.
-/

open Finset
namespace Supervised
noncomputable section

def E {X : Type} [Fintype X] (p f : X → ℝ) : ℝ := ∑ i, p i * f i

def Law {X : Type} [Fintype X] (p : X → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1

def constant_stmt : Prop :=
  ∀ {X : Type} [Fintype X] {p : X → ℝ}, Law p → ∀ a : ℝ, E p (fun _ => a) = a

theorem constant : constant_stmt := by
  intro X inst p h a
  unfold E
  rw [← sum_mul, h.2, one_mul]

def weighted_order_stmt : Prop :=
  ∀ {X : Type} [Fintype X] {p f g : X → ℝ}, Law p →
    (∀ i, f i ≤ g i) → E p f ≤ E p g

theorem weighted_order : weighted_order_stmt := by
  intro X inst p f g h hs
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hs i) (h.1 i)

def add_cost_stmt : Prop :=
  ∀ {X : Type} [Fintype X] (p f g : X → ℝ), E p (fun i => f i + g i) = E p f + E p g

theorem add_cost : add_cost_stmt := by
  intro X inst p f g
  simp only [E, mul_add, sum_add_distrib]

def scale_cost_stmt : Prop :=
  ∀ {X : Type} [Fintype X] (p f : X → ℝ) (a : ℝ),
    E p (fun i => a * f i) = a * E p f

theorem scale_cost : scale_cost_stmt := by
  intro X inst p f a
  unfold E
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

def total_cost_stmt : Prop :=
  ∀ {X : Type} [Fintype X] (p : X → ℝ) (a : ℕ → X → ℝ) (k : ℕ),
    E p (fun i => ∑ t ∈ range k, a t i) = ∑ t ∈ range k, E p (a t)

theorem total_cost : total_cost_stmt := by
  intro X inst p a k
  unfold E
  simp only [mul_sum]
  rw [sum_comm]

def flag (P : Prop) : ℝ := by
  classical
  exact if P then 1 else 0

def flag_yes_stmt : Prop := ∀ {P : Prop}, P → flag P = 1

theorem flag_yes : flag_yes_stmt := by
  intro P h
  unfold flag
  rw [if_pos h]

def flag_no_stmt : Prop := ∀ {P : Prop}, ¬P → flag P = 0

theorem flag_no : flag_no_stmt := by
  intro P h
  unfold flag
  rw [if_neg h]

def flag_bounds_stmt : Prop := ∀ P : Prop, 0 ≤ flag P ∧ flag P ≤ 1

theorem flag_bounds : flag_bounds_stmt := by
  intro P
  by_cases h : P
  · rw [flag_yes h]
    exact ⟨zero_le_one, le_rfl⟩
  · rw [flag_no h]
    exact ⟨le_rfl, zero_le_one⟩

/-! ## The four-action experiment -/

inductive Role where
  | plus
  | minus
  | even
  | hole
  deriving DecidableEq

open Role

def behaviour : Role → ℝ
  | plus => 1 / 4
  | minus => 1 / 4
  | even => 1 / 2
  | hole => 0

def continuation (a b : ℝ) : Role → ℝ
  | plus => a
  | minus => b
  | even => (a + b) / 2
  | hole => 1 / 2

def special := continuation 1 0

def testCost (r : Role) (u : ℝ) : ℝ :=
  1 / 2 - (if r = hole then 1 / 2 else u) / 2

def coverage_root_stmt : Prop :=
  ∀ r, (if r = plus then (1 : ℝ) / 2 else 0) ≤ 4 * (behaviour r / 2)

theorem coverage_root : coverage_root_stmt := by
  intro r
  cases r <;> norm_num [behaviour,
    show minus ≠ plus by decide, show even ≠ plus by decide, show hole ≠ plus by decide]

def coverage_terminal_stmt : Prop :=
  ∀ {p base : ℝ}, 0 ≤ p → p ≤ 4 * base → p / 4 ≤ 8 * (base / 8)

theorem coverage_terminal : coverage_terminal_stmt := by
  intro p base _ h
  linarith

def equal_continuation_stmt : Prop :=
  special even / 4 = special hole / 4 ∧
    behaviour even = 1 / 2 ∧ behaviour hole = 0 ∧
    testCost even 1 = 0 ∧ testCost hole 1 = 1 / 4

theorem equal_continuation : equal_continuation_stmt := by
  unfold equal_continuation_stmt
  norm_num [special, continuation, behaviour, testCost, show even ≠ hole by decide]

def common_backup_stmt : Prop :=
  ∀ r, continuation (1 / 2) (1 / 2) r / 4 = 1 / 8

theorem common_backup : common_backup_stmt := by
  intro r
  cases r <;> norm_num [continuation]

def root_price_stmt : Prop :=
  ∀ r u, u ≤ 1 → flag (r = hole) / 4 ≤ testCost r u

theorem root_price : root_price_stmt := by
  intro r u hu
  by_cases h : r = hole
  · rw [flag_yes h, testCost, if_pos h]
    norm_num
  · rw [flag_no h, testCost, if_neg h]
    linarith

def best_regular_stmt : Prop :=
  (testCost plus 1 + testCost minus 1 + testCost even 1 + testCost hole 1) / 4 = 1 / 16

theorem best_regular : best_regular_stmt := by
  unfold best_regular_stmt
  norm_num [testCost,
    show even ≠ hole by decide, show minus ≠ hole by decide, show plus ≠ hole by decide]

/-- Given the observed action, the slot of the special policy is uniform.
The three other slots are exchangeable after assigning the observed role. -/
def orderedMean (a b c d : ℝ) : ℝ :=
  behaviour plus * a + (behaviour minus + behaviour even + behaviour hole) *
    ((b + c + d) / 3)

def action_posterior_stmt : Prop :=
  ∀ a b c d, orderedMean a b c d = (a + b + c + d) / 4

theorem action_posterior : action_posterior_stmt := by
  intro a b c d
  change (1 : ℝ) / 4 * a + (1 / 4 + 1 / 2 + 0) * ((b + c + d) / 3) = _
  ring

def bitPosterior (f : Role → ℝ) : ℝ :=
  behaviour plus * f plus + behaviour minus * f minus +
    behaviour even * f even + behaviour hole * f hole

def bit_posterior_stmt : Prop :=
  bitPosterior special = 1 / 2 ∧
    bitPosterior (fun r => 1 - special r) = 1 / 2 ∧
    bitPosterior (fun r => if r = plus then 1 - special r else 0) = 0

theorem bit_posterior : bit_posterior_stmt := by
  unfold bit_posterior_stmt
  norm_num [bitPosterior, behaviour, special, continuation,
    show minus ≠ plus by decide, show even ≠ plus by decide, show hole ≠ plus by decide]

/-- For a fixed action vector with the two half-value positions collapsed,
both orientations of the equal pair induce this same vector. -/
def twinRole : Role → Role
  | plus => plus
  | minus => minus
  | even => hole
  | hole => even

def orientation_stmt : Prop :=
  ∀ r, special (twinRole r) = special r ∧ twinRole (twinRole r) = r ∧
    (behaviour r + behaviour (twinRole r)) / 2 = 1 / 4

theorem orientation : orientation_stmt := by
  intro r
  cases r <;> norm_num [special, continuation, twinRole, behaviour]

def criticPair {A : Type} (v : A → Role) := fun a => special (v a) / 4

def critic_posterior_stmt : Prop :=
  ∀ {A : Type} (obs : A) (v : A → Role) (loss : (A → ℝ) → ℝ),
    (behaviour (v obs) * loss (criticPair v) +
      behaviour (twinRole (v obs)) * loss (criticPair (twinRole ∘ v))) / 2 =
        (1 / 4 : ℝ) * loss (criticPair v)

theorem critic_posterior : critic_posterior_stmt := by
  intro A obs v loss
  have hv : criticPair (twinRole ∘ v) = criticPair v := by
    funext i
    unfold criticPair
    rw [Function.comp_apply, (orientation (v i)).1]
  rw [hv, ← add_mul]
  have ho := (orientation (v obs)).2.2
  linear_combination loss (criticPair v) * ho

/-! ## Signed moment balance -/

def signal (v : Bool) : ℝ := if v then 1 else -1

def signal_price_stmt : Prop :=
  ∀ {Y : Type} [Fintype Y] {p : Y → ℝ} (π : Y → Bool),
    Law p → E p (fun y => signal (π y)) = 0 →
      E p (fun y => if π y then 1 else 0) = 1 / 2

theorem signal_price : signal_price_stmt := by
  intro Y inst p π hp he
  have hid : (fun y => signal (π y)) =
      fun y => (2 : ℝ) * (if π y then 1 else 0) + (-1) := by
    funext y
    cases π y <;> norm_num [signal]
  rw [hid, add_cost, scale_cost, constant hp] at he
  linarith

def gram {Y I : Type} [Fintype Y] (m : Y → ℝ) (a : Y → I → ℝ) (i j : I) :=
  E m fun y => a y i * a y j

def adjust {Y I : Type} [Fintype I] (m : Y → ℝ) (a : Y → I → ℝ) (x : I → ℝ) :=
  fun y => m y * ∑ j, a y j * x j

def gram_price_stmt : Prop :=
  ∀ {Y I : Type} [Fintype Y] [Fintype I] (m : Y → ℝ) (a : Y → I → ℝ) (x : I → ℝ)
    (i : I), E (adjust m a x) (fun y => a y i) = ∑ j, gram m a i j * x j

theorem gram_price : gram_price_stmt := by
  intro Y I iy ii m a x i
  unfold gram adjust E
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro y _
  ring

def balanced_law_stmt : Prop :=
  ∀ {Y I : Type} [Fintype Y] [Fintype I] {m : Y → ℝ} {a : Y → I → ℝ} {x : I → ℝ}
    (k : I), (∀ y, a y k = 1) → (∀ y, 0 ≤ m y) →
    (∀ y, 0 ≤ ∑ j, a y j * x j) → (∑ j, gram m a k j * x j) = 1 →
    Law (adjust m a x)

theorem balanced_law : balanced_law_stmt := by
  intro Y I iy ii m a x k ha hm hx h
  refine ⟨fun y => mul_nonneg (hm y) (hx y), ?_⟩
  have ht := (gram_price m a x k).trans h
  simpa only [E, ha, mul_one] using ht

def balanced_policy_stmt : Prop :=
  ∀ {Y I : Type} [Fintype Y] [Fintype I] {m : Y → ℝ} {a : Y → I → ℝ} {x : I → ℝ}
    {π : Y → Bool} (i : I), Law (adjust m a x) →
    (∀ y, a y i = signal (π y)) → (∑ j, gram m a i j * x j) = 0 →
    E (adjust m a x) (fun y => if π y then 1 else 0) = 1 / 2

theorem balanced_policy : balanced_policy_stmt := by
  intro Y I iy ii m a x π i hp hi he
  apply signal_price π hp
  have ht := (gram_price m a x i).trans he
  simpa only [hi] using ht

def weight_bounds_stmt : Prop :=
  ∀ {Y I : Type} [Fintype I] (m : Y → ℝ) (a : Y → I → ℝ) (x target : I → ℝ)
    (y : Y) (ε : ℝ), 0 ≤ m y → (∀ j, |a y j| ≤ 1) →
    (∑ j, a y j * target j) = 1 → (∑ j, |x j - target j|) ≤ ε →
    m y * (1 - ε) ≤ adjust m a x y ∧ adjust m a x y ≤ m y * (1 + ε)

theorem weight_bounds : weight_bounds_stmt := by
  intro Y I ii m a x target y ε hm ha hbase he
  have hb : |∑ j, a y j * (x j - target j)| ≤ ε := by
    refine le_trans (abs_sum_le_sum_abs _ _) (le_trans ?_ he)
    apply sum_le_sum
    intro j _
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (ha j)
  simp_rw [mul_sub] at hb
  rw [sum_sub_distrib, hbase, abs_le] at hb
  unfold adjust
  exact ⟨mul_le_mul_of_nonneg_left (by linarith) hm, mul_le_mul_of_nonneg_left (by linarith) hm⟩

def changed_occupancy_stmt : Prop :=
  ∀ p q : ℝ, 0 ≤ q → p / 4 ≤ 4 * ((p + q) / 16)

theorem changed_occupancy : changed_occupancy_stmt := by
  intro p q hq
  linarith

/-! ## A common state before the root -/

def startGrid_stmt : Prop :=
  ∀ (m : ℕ) (v : Fin m → ℕ), (∀ i, v i ≤ 2) →
    ∃ j : ℕ, j ≤ 2 * m ∧
      ((∑ i, ((v i : ℝ) / 8)) / (m : ℝ)) / 2 = (j : ℝ) / (16 * (m : ℝ))

theorem startGrid : startGrid_stmt := by
  intro m v hv
  refine ⟨∑ i, v i, ?_, ?_⟩
  · calc
      (∑ i, v i) ≤ ∑ _ : Fin m, 2 := sum_le_sum fun i _ => hv i
      _ = 2 * m := by simp [Nat.mul_comm]
  · rw [Nat.cast_sum]
    simp only [div_eq_mul_inv, ← sum_mul]
    ring

def order_product_stmt : Prop :=
  ∀ {X Y : Type} (f : X → ℝ) (g : Y → ℝ) (x : X) (y : Y),
    (∀ x' y', f x + g y ≤ f x' + g y') ↔
      (∀ x', f x ≤ f x') ∧ (∀ y', g y ≤ g y')

theorem order_product : order_product_stmt := by
  intro X Y f g x y
  constructor
  · intro h
    exact ⟨fun a => le_of_add_le_add_right (h a y), fun b => le_of_add_le_add_left (h x b)⟩
  · rintro ⟨h, k⟩ a b
    exact add_le_add (h a) (k b)

def mass_product_stmt : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] (f : X → ℝ) (g : Y → ℝ),
    (∑ x, ∑ y, f x * g y) = (∑ x, f x) * ∑ y, g y

theorem mass_product : mass_product_stmt := by
  intro X Y ix iy f g
  rw [sum_mul]
  simp only [mul_sum]

def extra_group_stmt : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] (f : X → ℝ) (g : Y → ℝ)
    (mass r : ℝ), 0 ≤ ∑ y, g y → mass ≤ r * ∑ x, f x →
    (∑ y, mass * g y) ≤ r * ∑ x, ∑ y, f x * g y

theorem extra_group : extra_group_stmt := by
  intro X Y ix iy f g mass r hg h
  rw [mass_product, ← mul_sum, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h hg

/-! ## Tail probabilities and survival of ordinary rows -/

def mass {X : Type} [Fintype X] (p : X → ℝ) (A : X → Prop) :=
  E p (fun i => flag (A i))

def flag_and_stmt : Prop :=
  ∀ A B : Prop, flag (A ∧ B) = flag A * flag B

theorem flag_and : flag_and_stmt := by
  intro A B
  by_cases h : A
  · rw [flag_yes h, one_mul, and_iff_right h]
  · rw [flag_no h, zero_mul, flag_no (fun x => h x.1)]

def product_event_stmt : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] (p : X → ℝ) (q : Y → ℝ)
    (A : X → Prop) (B : Y → Prop),
    mass (fun w : X × Y => p w.1 * q w.2) (fun w => A w.1 ∧ B w.2) =
      mass p A * mass q B

theorem product_event : product_event_stmt := by
  intro X Y ix iy p q A B
  unfold mass E
  rw [Fintype.sum_prod_type, ← mass_product]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  change p x * q y * flag (A x ∧ B y) = p x * flag (A x) * (q y * flag (B y))
  rw [flag_and]
  ring

def weak_meet_stmt : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] (p : X → ℝ) (q : Y → ℝ)
    (A : X → Prop) (B : Y → Prop) {r : ℝ}, 0 ≤ r →
    r ≤ mass p A → r ≤ mass q B →
    r^2 ≤ mass (fun w : X × Y => p w.1 * q w.2) (fun w => A w.1 ∧ B w.2)

theorem weak_meet : weak_meet_stmt := by
  intro X Y ix iy p q A B r hr ha hb
  rw [product_event, sq]
  exact mul_le_mul ha hb hr (hr.trans ha)

def survive_stmt : Prop :=
  ∀ {X : Type} [Fintype X] {p : X → ℝ} {A B : X → Prop} {r ε : ℝ},
    Law p → r ≤ mass p A → (1 - ε) ≤ mass p B →
    r - ε ≤ mass p (fun x => A x ∧ B x)

theorem survive : survive_stmt := by
  intro X ix p A B r ε hp ha hb
  have h : mass p A + mass p B ≤ mass p (fun x => A x ∧ B x) + 1 := by
    unfold mass
    rw [← add_cost, ← constant hp 1, ← add_cost]
    apply weighted_order hp
    intro x
    rw [flag_and]
    have a := flag_bounds (A x)
    have b := flag_bounds (B x)
    nlinarith [mul_nonneg (sub_nonneg.mpr a.2) (sub_nonneg.mpr b.2)]
  linarith

def sampled {X : Type} (p : X → ℝ) (n : ℕ) (w : Fin n → X) : ℝ :=
  ∏ i, p (w i)

def independent_cost_stmt : Prop :=
  ∀ {X : Type} [Fintype X] (p f : X → ℝ) (n : ℕ),
    E (sampled p n) (sampled f n) = (E p f)^n

theorem independent_cost : independent_cost_stmt := by
  intro X ix p f n
  unfold E sampled
  simp only [← prod_mul_distrib]
  rw [Fintype.sum_pow]

def failure_mass_stmt : Prop :=
  ∀ {X : Type} [Fintype X] {p : X → ℝ} (A : X → Prop) (n : ℕ), Law p →
    mass (sampled p n) (fun w => ∀ i, ¬ A (w i)) = (1 - mass p A)^n

theorem failure_mass : failure_mass_stmt := by
  intro X ix p A n hp
  classical
  let g := fun x => flag (¬ A x)
  have he : E p g = 1 - mass p A := by
    apply eq_sub_of_add_eq
    unfold mass
    rw [← add_cost]
    have hu : (fun i => g i + flag (A i)) = fun _ : X => (1 : ℝ) := by
      funext i
      unfold g
      by_cases h : A i
      · rw [flag_no (not_not.mpr h), flag_yes h, zero_add]
      · rw [flag_yes h, flag_no h, add_zero]
    rw [hu, constant hp]
  rw [← he, ← independent_cost]
  unfold mass E
  apply sum_congr rfl
  intro w _
  congr 1
  unfold sampled
  change flag (∀ i, ¬ A (w i)) = ∏ i, g (w i)
  by_cases hw : ∀ i, ¬ A (w i)
  · rw [flag_yes hw]
    exact (prod_eq_one fun i _ => flag_yes (hw i)).symm
  · rw [flag_no hw]
    obtain ⟨i, hi⟩ := not_forall.mp hw
    exact (prod_eq_zero (mem_univ i) (flag_no hi)).symm

def tail_miss_stmt : Prop :=
  ∀ {X : Type} [Fintype X] {p : X → ℝ} (A : X → Prop) (n : ℕ) {r : ℝ},
    Law p → r ≤ mass p A →
    mass (sampled p n) (fun w => ∀ i, ¬ A (w i)) ≤ (1 - r)^n

theorem tail_miss : tail_miss_stmt := by
  intro X ix p A n r hp h
  rw [failure_mass A n hp]
  have ha : mass p A ≤ 1 := by
    calc
      mass p A ≤ E p (fun _ => 1) := weighted_order hp fun x => (flag_bounds (A x)).2
      _ = 1 := constant hp 1
  exact pow_le_pow_left₀ (sub_nonneg.mpr ha) (sub_le_sub_left h 1) n

def sampling_price_stmt : Prop :=
  ∀ {w mass k : ℝ}, 0 ≤ w → 0 ≤ k → k * w ≤ mass → 0 < mass + w →
    w / (mass + w) ≤ 1 / (k + 1)

theorem sampling_price : sampling_price_stmt := by
  intro w mass k _ hk h hpos
  apply (div_le_div_iff₀ hpos (show 0 < k + 1 by linarith)).mpr
  nlinarith

/-! ## An arbitrary adaptive strategy against a single special row

A query and its history may both be stored in the state S. Updates
are deterministic after fixing all random tapes in H. The special
row wins when the sum of its three scores beats the best ordinary
one. The third score can encode the independent mark for sampling.
-/

structure Play (H S : Type) where
  initial : H → S
  usual : ℕ → H → S → S
  other : ℕ → H → S → S
  left : ℕ → H → S → ℝ
  right : ℕ → H → S → ℝ
  mark : ℕ → H → S → ℝ
  best : ℕ → H → S → ℝ
  role : H → S → Role
  future : H → S → ℝ

def replay {H S : Type} (P : Play H S) (h : H) : ℕ → S
  | 0 => P.initial h
  | n + 1 => P.usual n h (replay P h n)

def total {H S : Type} (P : Play H S) (t : ℕ) (h : H) (s : S) : ℝ :=
  P.left t h s + P.right t h s + P.mark t h s

def run {H S : Type} (P : Play H S) (h : H) : ℕ → S
  | 0 => P.initial h
  | n + 1 =>
    let s := run P h n
    if P.best n h s < total P n h s then P.other n h s else P.usual n h s

def exception {H S : Type} (P : Play H S) (t : ℕ) (h : H) : Prop :=
  P.best t h (replay P h t) < total P t h (replay P h t)

def coupled_stmt : Prop :=
  ∀ {H S : Type} (P : Play H S) (h : H) (n : ℕ),
    (∀ t < n, ¬ exception P t h) → run P h n = replay P h n

theorem coupled : coupled_stmt := by
  intro H S P h n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hg
    have prev := ih (fun t ht => hg t (Nat.lt_succ_of_lt ht))
    have hlast := hg n (Nat.lt_succ_self n)
    unfold exception at hlast
    simp only [run, replay, prev, if_neg hlast]

def gap {H S : Type} (P : Play H S) (n : ℕ) (h : H) :=
  testCost (P.role h (run P h n)) (P.future h (run P h n))

def cleanLoss {H S : Type} (P : Play H S) (n : ℕ) (h : H) :=
  flag (P.role h (replay P h n) = hole)

def countWins {H S : Type} (P : Play H S) (n : ℕ) (h : H) :=
  ∑ t ∈ range n, flag (exception P t h)

def charge_path_stmt : Prop :=
  ∀ {H S : Type} (P : Play H S) (n : ℕ) (h : H),
    P.future h (run P h n) ≤ 1 →
    cleanLoss P n h ≤ 4 * gap P n h + countWins P n h

theorem charge_path : charge_path_stmt := by
  intro H S P n h hf
  have hc := root_price (P.role h (run P h n)) _ hf
  have hn : 0 ≤ countWins P n h :=
    sum_nonneg fun t _ => (flag_bounds (exception P t h)).1
  unfold gap cleanLoss
  by_cases hx : ∀ t < n, ¬ exception P t h
  · have hs := coupled P h n hx
    rw [← hs]
    linarith
  · obtain ⟨t, ht⟩ := not_forall.mp hx
    have hb : t < n := by
      by_contra ha
      exact ht (fun hk => False.elim (ha hk))
    have hd : exception P t h := by
      by_contra ha
      exact ht (fun _ => ha)
    have hk : flag (exception P t h) ≤ countWins P n h :=
      single_le_sum (f := fun j => flag (exception P j h))
        (fun j _ => (flag_bounds _).1) (mem_range.mpr hb)
    rw [flag_yes hd] at hk
    linarith [(flag_bounds (P.role h (run P h n) = hole)).1,
      (flag_bounds (P.role h (replay P h n) = hole)).2]

structure Cut (H : Type) where
  first : ℕ → H → ℝ
  second : ℕ → H → ℝ
  third : ℕ → H → ℝ

def crossed {H S : Type} (P : Play H S) (C : Cut H) (t : ℕ) (h : H) :=
  P.best t h (replay P h t) < C.first t h + C.second t h + C.third t h

def largeFirst {H S : Type} (P : Play H S) (C : Cut H) (t : ℕ) (h : H) :=
  C.first t h < P.left t h (replay P h t)

def largeSecond {H S : Type} (P : Play H S) (C : Cut H) (t : ℕ) (h : H) :=
  C.second t h < P.right t h (replay P h t)

def largeThird {H S : Type} (P : Play H S) (C : Cut H) (t : ℕ) (h : H) :=
  C.third t h < P.mark t h (replay P h t)

def split_charge_stmt : Prop :=
  ∀ {H S : Type} (P : Play H S) (C : Cut H) (t : ℕ) (h : H),
    flag (exception P t h) ≤
      flag (crossed P C t h) + flag (largeFirst P C t h) +
        flag (largeSecond P C t h) + flag (largeThird P C t h)

theorem split_charge : split_charge_stmt := by
  intro H S P C t h
  have h0 := (flag_bounds (crossed P C t h)).1
  have h1 := (flag_bounds (largeFirst P C t h)).1
  have h2 := (flag_bounds (largeSecond P C t h)).1
  have h3 := (flag_bounds (largeThird P C t h)).1
  have he := (flag_bounds (exception P t h)).2
  by_cases a : crossed P C t h
  · linarith [flag_yes a]
  by_cases b : largeFirst P C t h
  · linarith [flag_yes b]
  by_cases c : largeSecond P C t h
  · linarith [flag_yes c]
  by_cases d : largeThird P C t h
  · linarith [flag_yes d]
  have hn : ¬ exception P t h := by
    unfold exception total
    unfold crossed at a
    unfold largeFirst at b
    unfold largeSecond at c
    unfold largeThird at d
    exact not_lt.mpr (le_trans (add_le_add (add_le_add (le_of_not_gt b)
      (le_of_not_gt c)) (le_of_not_gt d)) (le_of_not_gt a))
  linarith [flag_no hn]

def Tails {H S : Type} [Fintype H] (p : H → ℝ) (P : Play H S)
    (C : Cut H) (n : ℕ) (r ε : ℝ) : Prop :=
  ∀ t < n, mass p (crossed P C t) ≤ ε ∧ mass p (largeFirst P C t) ≤ r ∧
    mass p (largeSecond P C t) ≤ r ∧ mass p (largeThird P C t) ≤ r

def exception_mass_stmt : Prop :=
  ∀ {H S : Type} [Fintype H] {p : H → ℝ} (P : Play H S)
    (C : Cut H) {n : ℕ} {r ε : ℝ}, Law p → Tails p P C n r ε →
    ∀ t < n, mass p (exception P t) ≤ ε + 3 * r

theorem exception_mass : exception_mass_stmt := by
  intro H S ih p P C n r ε hp ht t htn
  obtain ⟨a, b, c, d⟩ := ht t htn
  have h := weighted_order hp (split_charge P C t)
  rw [add_cost, add_cost, add_cost] at h
  unfold mass at a b c d ⊢
  linarith

def total_exceptions_stmt : Prop :=
  ∀ {H S : Type} [Fintype H] {p : H → ℝ} (P : Play H S)
    (C : Cut H) {n : ℕ} {r ε : ℝ}, Law p → Tails p P C n r ε →
    E p (countWins P n) ≤ (n : ℝ) * (ε + 3 * r)

theorem total_exceptions : total_exceptions_stmt := by
  intro H S ih p P C n r ε hp ht
  have hsum := total_cost p (fun t h => flag (exception P t h)) n
  unfold countWins
  rw [hsum]
  calc
    _ ≤ ∑ _t ∈ range n, (ε + 3 * r) := by
      apply sum_le_sum
      intro t h
      exact exception_mass P C hp ht t (mem_range.mp h)
    _ = _ := by simp [mul_add]

def adaptive_gap_stmt : Prop :=
  ∀ {H S : Type} [Fintype H] {p : H → ℝ} (P : Play H S)
    (C : Cut H) {n : ℕ} {r ε δ : ℝ}, Law p → Tails p P C n r ε →
    (∀ h, P.future h (run P h n) ≤ 1) →
    1 / 4 - δ ≤ E p (cleanLoss P n) →
    1 / 16 - (δ + (n : ℝ) * (ε + 3 * r)) / 4 ≤ E p (gap P n)

theorem adaptive_gap : adaptive_gap_stmt := by
  intro H S ih p P C n r ε δ hp ht hf hx
  have h := weighted_order hp (fun i => charge_path P n i (hf i))
  rw [add_cost, scale_cost] at h
  linarith [total_exceptions P C hp ht]

def transport_stmt : Prop :=
  ∀ {H : Type} [Fintype H] (p q f : H → ℝ) (τ : ℝ),
    (∀ h, 0 ≤ f h ∧ f h ≤ 1 / 2) → (∑ h, |p h - q h|) ≤ τ →
    E p f ≤ E q f + τ / 2

theorem transport : transport_stmt := by
  intro H ih p q f τ hf ht
  have h : E p f - E q f ≤ (∑ h, |p h - q h|) / 2 := by
    unfold E
    rw [← sum_sub_distrib, div_eq_mul_inv, sum_mul]
    refine sum_le_sum ?_
    intro i _
    rw [← sub_mul]
    have a := mul_le_mul_of_nonneg_right (le_abs_self (p i - q i)) (hf i).1
    have b := mul_le_mul_of_nonneg_left (hf i).2 (abs_nonneg (p i - q i))
    linarith
  linarith

def fixed_start_stmt : Prop :=
  ∀ {H S : Type} [Fintype H] {p : H → ℝ} (q : H → ℝ) (P : Play H S)
    (C : Cut H) {n : ℕ} {r ε δ τ : ℝ}, Law p → Tails p P C n r ε →
    (∀ h, 0 ≤ P.future h (run P h n) ∧ P.future h (run P h n) ≤ 1) →
    1 / 4 - δ ≤ E p (cleanLoss P n) → (∑ h, |p h - q h|) ≤ τ →
    1 / 32 - (δ + (n : ℝ) * (ε + 3 * r)) / 8 - τ / 4 ≤
      E q (fun h => (1 / 2 : ℝ) * gap P n h)

theorem fixed_start : fixed_start_stmt := by
  intro H S ih p q P C n r ε δ τ hp ht hf hx htv
  have h := adaptive_gap P C hp ht (fun i => (hf i).2) hx
  have hk : ∀ i, 0 ≤ gap P n i ∧ gap P n i ≤ 1 / 2 := by
    intro i
    obtain ⟨hl, hu⟩ := hf i
    unfold gap testCost
    split
    · norm_num
    · constructor <;> linarith
  rw [scale_cost]
  linarith [transport p q (gap P n) τ hk htv]

def probability_gap_stmt : Prop :=
  ∀ {H : Type} [Fintype H] {p : H → ℝ} (f : H → ℝ),
    Law p → (∀ i, f i ≤ 1 / 2) → 3 / 64 ≤ E p f →
      1 / 16 ≤ mass p (fun i => 1 / 64 < f i)

theorem probability_gap : probability_gap_stmt := by
  intro H ih p f hp hf he
  have h : E p f ≤ E p (fun i => (1 / 2 : ℝ) * flag (1 / 64 < f i) + 1 / 64) := by
    apply weighted_order hp
    intro i
    by_cases hi : 1 / 64 < f i
    · rw [flag_yes hi]
      linarith [hf i]
    · rw [flag_no hi]
      linarith
  rw [add_cost, scale_cost, constant hp] at h
  unfold mass
  linarith

/-! ## Empirical online oracle charges -/

def insertion_stmt : Prop :=
  ∀ {η u : ℝ}, 0 < η → 2 * u ≤ η * u^2 / 4 + 4 / η

theorem insertion : insertion_stmt := by
  intro η u he
  field_simp
  nlinarith [sq_nonneg (η * u - 4)]

def regret_budget_stmt : Prop :=
  ∀ {η u rangeSum sizeLog regret : ℝ}, 0 < η → u^2 ≤ rangeSum →
    12 + 2 * Real.log 2 ≤ sizeLog →
    regret ≤ (sizeLog + Real.log 2) / (3 * η / 2) + (3 * η / 4) * rangeSum + 2 * u →
    regret ≤ sizeLog / η + η * rangeSum

theorem regret_budget : regret_budget_stmt := by
  intro η u R L r he hr hl h
  have hb : (L + Real.log 2) / (3 * η / 2) + 4 / η ≤ L / η := by
    field_simp
    linarith
  have hi : 2 * u ≤ η * u^2 / 4 + 4 / η := insertion he
  linarith [mul_le_mul_of_nonneg_left hr he.le]

/-! A witness for every horizon. The ordinary and inserted answers
give different state transitions. A fresh two-bit root is independent
of the current state. All score cutoffs can be met with zero error. -/

abbrev PairBits := Bool × Bool

def uniformBits (_ : PairBits) : ℝ := 1 / 4

def fairRole (h : PairBits) (s : Bool) :=
  if h.1 = s then (if h.2 then hole else plus) else (if h.2 then even else minus)

def demo : Play PairBits Bool where
  initial := fun _ => false
  usual := fun _ _ s => !s
  other := fun _ _ s => s
  left := fun _ h s => if h.1 = s then 1 else 0
  right := fun _ h s => if h.2 = s then 1 else 0
  mark := fun _ _ _ => 0
  best := fun _ _ _ => 2
  role := fairRole
  future := fun _ _ => 1

def demoCut : Cut PairBits where
  first := fun _ _ => 1
  second := fun _ _ => 1
  third := fun _ _ => 0

def bits_law_stmt : Prop := Law uniformBits

theorem bits_law : bits_law_stmt := by
  refine ⟨fun _ => by norm_num [uniformBits], ?_⟩
  rw [Fintype.sum_prod_type]
  norm_num [Fintype.sum_bool, uniformBits]

def same_state_stmt : Prop :=
  ∀ n h, replay demo h n = replay demo (false, false) n

theorem same_state : same_state_stmt := by
  intro n h
  induction n with
  | zero => rfl
  | succ n ih =>
    change (!(replay demo h n)) = (!(replay demo (false, false) n))
    rw [ih]

def fresh_witness_stmt : Prop :=
  ∀ n, E uniformBits (cleanLoss demo n) = 1 / 4

theorem fresh_witness : fresh_witness_stmt := by
  intro n
  have h : cleanLoss demo n =
      fun i => flag (fairRole i (replay demo (false, false) n) = hole) := by
    funext i
    unfold cleanLoss
    rw [same_state n i]
    rfl
  rw [h]
  unfold E
  rw [Fintype.sum_prod_type]
  cases replay demo (false, false) n <;>
    norm_num [Fintype.sum_bool, uniformBits, fairRole, flag,
      show even ≠ hole by decide, show minus ≠ hole by decide, show plus ≠ hole by decide]

def demo_tails_stmt : Prop := ∀ n, Tails uniformBits demo demoCut n 0 0

theorem demo_tails : demo_tails_stmt := by
  intro n t _
  have a : ∀ h, ¬ crossed demo demoCut t h := by
    intro h
    norm_num [crossed, demo, demoCut]
  have b : ∀ h, ¬ largeFirst demo demoCut t h := by
    intro h
    change ¬ (1 : ℝ) < if h.1 = replay demo h t then 1 else 0
    split <;> norm_num
  have c : ∀ h, ¬ largeSecond demo demoCut t h := by
    intro h
    change ¬ (1 : ℝ) < if h.2 = replay demo h t then 1 else 0
    split <;> norm_num
  have d : ∀ h, ¬ largeThird demo demoCut t h := fun _ => lt_irrefl (0 : ℝ)
  have zeroMass : ∀ {A : PairBits → Prop}, (∀ h, ¬ A h) → mass uniformBits A ≤ 0 := by
    intro A h
    have hm : (fun i => flag (A i)) = fun _ : PairBits => (0 : ℝ) :=
      funext fun i => flag_no (h i)
    exact le_of_eq (by rw [mass, hm, constant bits_law])
  exact ⟨zeroMass a, zeroMass b, zeroMass c, zeroMass d⟩

def demo_gap_stmt : Prop := ∀ n, 1 / 16 ≤ E uniformBits (gap demo n)

theorem demo_gap : demo_gap_stmt := by
  intro n
  have hx : 1 / 4 - 0 ≤ E uniformBits (cleanLoss demo n) := by rw [sub_zero, fresh_witness]
  have h := adaptive_gap demo demoCut bits_law (demo_tails n)
    (fun _ => le_refl (1 : ℝ)) hx
  simpa using h

/-! ## Positive-part instruments and their budget -/

def posPart (z : ℝ) := max z 0

def clip_product_stmt : Prop :=
  ∀ w e, (posPart w)^2 + (posPart e)^2 - (w - e)^2 ≤ 2 * posPart w * e

theorem clip_product : clip_product_stmt := by
  intro w e
  unfold posPart
  rcases le_total 0 w with hw | hw
  · rw [max_eq_left hw]
    rcases le_total 0 e with he | he
    · rw [max_eq_left he]
      exact le_of_eq (by ring)
    · rw [max_eq_right he]
      nlinarith [sq_nonneg e]
  · rw [max_eq_right hw]
    rcases le_total 0 e with he | he
    · rw [max_eq_left he]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hw he, sq_nonneg w]
    · rw [max_eq_right he]
      nlinarith [sq_nonneg (w - e)]

def price_decomposition_stmt : Prop :=
  ∀ {X : Type} [Fintype X] {p : X → ℝ} (w e : X → ℝ), Law p →
    E p (fun i => (posPart (w i))^2) + E p (fun i => (posPart (e i))^2) ≤
      2 * E p (fun i => posPart (w i) * e i) + E p (fun i => (w i - e i)^2)

theorem price_decomposition : price_decomposition_stmt := by
  intro X ix p w e hp
  rw [← add_cost, ← scale_cost, ← add_cost]
  apply weighted_order hp
  intro i
  linarith [clip_product (w i) (e i)]

def signed_decomposition_stmt : Prop :=
  ∀ {X : Type} [Fintype X] (p w e : X → ℝ),
    E p (fun i => (w i)^2) + E p (fun i => (e i)^2) =
      2 * E p (fun i => w i * e i) + E p (fun i => (w i - e i)^2)

theorem signed_decomposition : signed_decomposition_stmt := by
  intro X ix p w e
  rw [← add_cost, ← scale_cost, ← add_cost]
  unfold E
  apply sum_congr rfl
  intro i _
  ring

def transfer_price_stmt : Prop :=
  ∀ {a b c : ℝ}, 0 < c → a * b ≤ b^2 / (2 * c) + c * a^2 / 2

theorem transfer_price : transfer_price_stmt := by
  intro a b c hc
  field_simp
  nlinarith [sq_nonneg (b - c * a)]

def startPay {S : Type} [Fintype S] (ρ : S → ℝ) (b : ℝ) (f : S → ℝ) :=
  b * E ρ f

def price {X S : Type} [Fintype X] [Fintype S] (μ f z r : X → ℝ)
    (ρ : S → ℝ) (P : X → S → ℝ) (b γ a : ℝ) (g : S → ℝ) :=
  a * startPay ρ b g + E μ (fun i => z i * (b * r i + γ * E (P i) g - f i))

def incoming {X S : Type} [Fintype X] [Fintype S] (μ z : X → ℝ)
    (ρ : S → ℝ) (P : X → S → ℝ) (b γ a : ℝ) (g h : S → ℝ) :=
  a * b * E ρ (fun s => g s - h s) +
    γ * E μ (fun i => z i * E (P i) (fun s => g s - h s))

def sub_cost_stmt : Prop :=
  ∀ {X : Type} [Fintype X] (p f g : X → ℝ),
    E p (fun i => f i - g i) = E p f - E p g

theorem sub_cost : sub_cost_stmt := by
  intro X ix p f g
  simp only [E, mul_sub, sum_sub_distrib]

def price_switch_stmt : Prop :=
  ∀ {X S : Type} [Fintype X] [Fintype S] (μ f z r : X → ℝ)
    (ρ : S → ℝ) (P : X → S → ℝ) (b γ a : ℝ) (g h : S → ℝ),
    price μ f z r ρ P b γ a g =
      price μ f z r ρ P b γ a h + incoming μ z ρ P b γ a g h

theorem price_switch : price_switch_stmt := by
  intro X S ix iS μ f z r ρ P b γ a g h
  unfold price startPay incoming
  have hstep : E μ (fun i => z i * (b * r i + γ * E (P i) g - f i)) =
      E μ (fun i => z i * (b * r i + γ * E (P i) h - f i)) +
        γ * E μ (fun i => z i * E (P i) (fun s => g s - h s)) := by
    rw [← scale_cost, ← add_cost]
    apply congrArg (E μ)
    funext i
    rw [sub_cost]
    ring
  rw [hstep, sub_cost]
  ring

def fixed_point_price_stmt : Prop :=
  ∀ {X S : Type} [Fintype X] [Fintype S] (μ f z r : X → ℝ)
    (ρ : S → ℝ) (P : X → S → ℝ) (b γ a : ℝ) (g h : S → ℝ),
    (∀ i, b * r i + γ * E (P i) h = f i) →
    price μ f z r ρ P b γ a g = a * startPay ρ b h + incoming μ z ρ P b γ a g h

theorem fixed_point_price : fixed_point_price_stmt := by
  intro X S ix iS μ f z r ρ P b γ a g h he
  rw [price_switch μ f z r ρ P b γ a g h]
  unfold price
  simp only [he, sub_self, mul_zero]
  have hz : E μ (fun _ => 0) = 0 := by simp [E]
  rw [hz, add_zero]

/-! ## From the realized loss inequalities to a simultaneous score -/

def budget_lower_stmt : Prop :=
  ∀ {J Z R V D G L score : ℝ},
    1 ≤ D → 0 ≤ Z → V ≤ 18 * D + 18 * Z →
    Z + R ≤ 2 * G + 16 * D →
    J + G - V / 256 - 256 * D ≤ L →
    score = L - 3 * V / 256 - 3 * 256 * D - 4 →
    J + R / 2 - 2048 * D ≤ score

theorem budget_lower : budget_lower_stmt := by
  intro J Z R V D G L score hd hz hv hg hl hs
  linarith

def budget_upper_stmt : Prop :=
  ∀ {L meanLoss testLoss testPay delta observedDelta V D J score : ℝ},
    L ≤ meanLoss + 3 → meanLoss ≤ testLoss + V / 256 + 256 * D →
    testLoss ≤ testPay + V / 256 + 256 * D →
    testPay = J + delta → delta ≤ observedDelta + V / 256 + 256 * D →
    observedDelta ≤ 1 → score = L - 3 * V / 256 - 3 * 256 * D - 4 →
    score ≤ J

theorem budget_upper : budget_upper_stmt := by
  intro L meanLoss testLoss testPay delta observedDelta V D J score hs hr ht hj he hd h
  linarith

def single_query_stmt : Prop :=
  ∀ {v J score gain R a c D n : ℝ},
    0 < a → 0 < n → v ≤ J + gain + c * R →
    J + R^2 / (2 * a) - 2048 * D / (a * n) ≤ score →
    v ≤ score + gain + a * c^2 / 2 + 2048 * D / (a * n)

theorem single_query : single_query_stmt := by
  intro v J score gain R a c D n ha _ hv hs
  have h : c * R ≤ R^2 / (2 * a) + a * c^2 / 2 := transfer_price ha
  linarith

def selection_stmt : Prop :=
  ∀ {K : Type} (score value penalty : K → ℝ) (v : ℝ) (best : K),
    (∀ i, score i ≤ value i) → (∀ i, v ≤ score i + penalty i) →
    (∀ i, score i ≤ score best) → ∀ i, v - value best ≤ penalty i

theorem selection : selection_stmt := by
  intro K score value penalty v best hu hl hm i
  linarith [hu best, hl i, hm i]

def rate_stmt : Prop :=
  ∀ {C a D n target loss r : ℝ}, 0 < n → 0 < a → 0 ≤ C → 0 ≤ target →
    a * C ≤ target → 7 * D ≤ 10 * target * (a * n) →
    loss ≤ r + a * C / 2 + 2048 * D / (a * n) →
    loss ≤ r + 3000 * target

theorem rate : rate_stmt := by
  intro C a D n T L r hn ha _ ht hb hc hl
  have h : D / (a * n) ≤ 10 * T / 7 := by
    apply (div_le_iff₀ (mul_pos ha hn)).mpr
    linarith
  rw [mul_div_assoc (2048 : ℝ) D (a * n)] at hl
  linarith

end

end Supervised

-- Public statement comparisons and dependency reports.
example : Supervised.constant_stmt := Supervised.constant
#print axioms Supervised.constant
example : Supervised.weighted_order_stmt := Supervised.weighted_order
#print axioms Supervised.weighted_order
example : Supervised.add_cost_stmt := Supervised.add_cost
#print axioms Supervised.add_cost
example : Supervised.scale_cost_stmt := Supervised.scale_cost
#print axioms Supervised.scale_cost
example : Supervised.total_cost_stmt := Supervised.total_cost
#print axioms Supervised.total_cost
example : Supervised.flag_yes_stmt := Supervised.flag_yes
#print axioms Supervised.flag_yes
example : Supervised.flag_no_stmt := Supervised.flag_no
#print axioms Supervised.flag_no
example : Supervised.flag_bounds_stmt := Supervised.flag_bounds
#print axioms Supervised.flag_bounds
example : Supervised.coverage_root_stmt := Supervised.coverage_root
#print axioms Supervised.coverage_root
example : Supervised.coverage_terminal_stmt := Supervised.coverage_terminal
#print axioms Supervised.coverage_terminal
example : Supervised.equal_continuation_stmt := Supervised.equal_continuation
#print axioms Supervised.equal_continuation
example : Supervised.common_backup_stmt := Supervised.common_backup
#print axioms Supervised.common_backup
example : Supervised.root_price_stmt := Supervised.root_price
#print axioms Supervised.root_price
example : Supervised.best_regular_stmt := Supervised.best_regular
#print axioms Supervised.best_regular
example : Supervised.action_posterior_stmt := Supervised.action_posterior
#print axioms Supervised.action_posterior
example : Supervised.bit_posterior_stmt := Supervised.bit_posterior
#print axioms Supervised.bit_posterior
example : Supervised.orientation_stmt := Supervised.orientation
#print axioms Supervised.orientation
example : Supervised.critic_posterior_stmt := Supervised.critic_posterior
#print axioms Supervised.critic_posterior
example : Supervised.signal_price_stmt := Supervised.signal_price
#print axioms Supervised.signal_price
example : Supervised.gram_price_stmt := Supervised.gram_price
#print axioms Supervised.gram_price
example : Supervised.balanced_law_stmt := Supervised.balanced_law
#print axioms Supervised.balanced_law
example : Supervised.balanced_policy_stmt := Supervised.balanced_policy
#print axioms Supervised.balanced_policy
example : Supervised.weight_bounds_stmt := Supervised.weight_bounds
#print axioms Supervised.weight_bounds
example : Supervised.changed_occupancy_stmt := Supervised.changed_occupancy
#print axioms Supervised.changed_occupancy
example : Supervised.startGrid_stmt := Supervised.startGrid
#print axioms Supervised.startGrid
example : Supervised.order_product_stmt := Supervised.order_product
#print axioms Supervised.order_product
example : Supervised.mass_product_stmt := Supervised.mass_product
#print axioms Supervised.mass_product
example : Supervised.extra_group_stmt := Supervised.extra_group
#print axioms Supervised.extra_group
example : Supervised.flag_and_stmt := Supervised.flag_and
#print axioms Supervised.flag_and
example : Supervised.product_event_stmt := Supervised.product_event
#print axioms Supervised.product_event
example : Supervised.weak_meet_stmt := Supervised.weak_meet
#print axioms Supervised.weak_meet
example : Supervised.survive_stmt := Supervised.survive
#print axioms Supervised.survive
example : Supervised.independent_cost_stmt := Supervised.independent_cost
#print axioms Supervised.independent_cost
example : Supervised.failure_mass_stmt := Supervised.failure_mass
#print axioms Supervised.failure_mass
example : Supervised.tail_miss_stmt := Supervised.tail_miss
#print axioms Supervised.tail_miss
example : Supervised.sampling_price_stmt := Supervised.sampling_price
#print axioms Supervised.sampling_price
example : Supervised.coupled_stmt := Supervised.coupled
#print axioms Supervised.coupled
example : Supervised.charge_path_stmt := Supervised.charge_path
#print axioms Supervised.charge_path
example : Supervised.split_charge_stmt := Supervised.split_charge
#print axioms Supervised.split_charge
example : Supervised.exception_mass_stmt := Supervised.exception_mass
#print axioms Supervised.exception_mass
example : Supervised.total_exceptions_stmt := Supervised.total_exceptions
#print axioms Supervised.total_exceptions
example : Supervised.adaptive_gap_stmt := Supervised.adaptive_gap
#print axioms Supervised.adaptive_gap
example : Supervised.transport_stmt := Supervised.transport
#print axioms Supervised.transport
example : Supervised.fixed_start_stmt := Supervised.fixed_start
#print axioms Supervised.fixed_start
example : Supervised.probability_gap_stmt := Supervised.probability_gap
#print axioms Supervised.probability_gap
example : Supervised.insertion_stmt := Supervised.insertion
#print axioms Supervised.insertion
example : Supervised.regret_budget_stmt := Supervised.regret_budget
#print axioms Supervised.regret_budget
example : Supervised.bits_law_stmt := Supervised.bits_law
#print axioms Supervised.bits_law
example : Supervised.same_state_stmt := Supervised.same_state
#print axioms Supervised.same_state
example : Supervised.fresh_witness_stmt := Supervised.fresh_witness
#print axioms Supervised.fresh_witness
example : Supervised.demo_tails_stmt := Supervised.demo_tails
#print axioms Supervised.demo_tails
example : Supervised.demo_gap_stmt := Supervised.demo_gap
#print axioms Supervised.demo_gap
example : Supervised.clip_product_stmt := Supervised.clip_product
#print axioms Supervised.clip_product
example : Supervised.price_decomposition_stmt := Supervised.price_decomposition
#print axioms Supervised.price_decomposition
example : Supervised.signed_decomposition_stmt := Supervised.signed_decomposition
#print axioms Supervised.signed_decomposition
example : Supervised.transfer_price_stmt := Supervised.transfer_price
#print axioms Supervised.transfer_price
example : Supervised.sub_cost_stmt := Supervised.sub_cost
#print axioms Supervised.sub_cost
example : Supervised.price_switch_stmt := Supervised.price_switch
#print axioms Supervised.price_switch
example : Supervised.fixed_point_price_stmt := Supervised.fixed_point_price
#print axioms Supervised.fixed_point_price
example : Supervised.budget_lower_stmt := Supervised.budget_lower
#print axioms Supervised.budget_lower
example : Supervised.budget_upper_stmt := Supervised.budget_upper
#print axioms Supervised.budget_upper
example : Supervised.single_query_stmt := Supervised.single_query
#print axioms Supervised.single_query
example : Supervised.selection_stmt := Supervised.selection
#print axioms Supervised.selection
example : Supervised.rate_stmt := Supervised.rate
#print axioms Supervised.rate

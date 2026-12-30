import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From a Bellman deviation to a finite test

Condition on the proposal, chosen bets and sampling decisions made
before collecting the fresh block. A tree can change the next row or
stop after any pair of observed symbols. If a policy has a profitable
deviation, its evaluation vector selects a box. The same box and
deviation witness validity of one test on every branch of the tree.
-/

namespace PolicyEvidence
noncomputable section
open Finset

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Row (s a : ℕ) := Fin s × Fin a
abbrev Policy (s a : ℕ) := Fin s → Fin a

variable {n m s a r b : ℕ}

structure Law (n : ℕ) where
  mass : Vec n
  nonneg : ∀ i, 0 ≤ mass i
  total : ∑ i, mass i = 1

def mean (p : Law n) (x : Vec n) : ℝ := ∑ i, p.mass i * x i

def mean_const_stmt : Prop :=
  ∀ {n} (p : Law n) (c : ℝ), mean p (fun _ => c) = c

theorem mean_const : mean_const_stmt := by
  intro n p c
  unfold mean
  rw [← sum_mul,p.total,one_mul]

def mean_scale_stmt : Prop :=
  ∀ {n} (p : Law n) (x : Vec n) (c : ℝ),
    mean p (fun i => c * x i) = c * mean p x

theorem mean_scale : mean_scale_stmt := by
  intro n p x c
  unfold mean
  rw [mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

def mean_add_stmt : Prop :=
  ∀ {n} (p : Law n) (x y : Vec n),
    mean p (fun i => x i + y i) = mean p x + mean p y

theorem mean_add : mean_add_stmt := by
  intro n p x y
  simp only [mean, mul_add, sum_add_distrib]

def mean_sub_stmt : Prop :=
  ∀ {n} (p : Law n) (x y : Vec n),
    mean p (fun i => x i - y i) = mean p x - mean p y

theorem mean_sub : mean_sub_stmt := by
  intro n p x y
  simp only [mean, mul_sub, sum_sub_distrib]

def mean_affine_stmt : Prop :=
  ∀ {n} (p : Law n) (x : Vec n) (c d : ℝ),
    mean p (fun i => c + d * x i) = c + d * mean p x

theorem mean_affine : mean_affine_stmt := by
  intro n p x c d
  rw [mean_add p (fun _ => c) (fun i => d * x i),mean_const,mean_scale]

def mean_mono_stmt : Prop :=
  ∀ {n} (p : Law n) {x y : Vec n}, (∀ i, x i ≤ y i) → mean p x ≤ mean p y

theorem mean_mono : mean_mono_stmt := by
  intro n p x y h
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (p.nonneg i)

def mean_upper_stmt : Prop :=
  ∀ {n} (p : Law n) {x : Vec n} {c : ℝ}, (∀ i, x i ≤ c) → mean p x ≤ c

theorem mean_upper : mean_upper_stmt := by
  intro n p x c h
  exact (mean_mono p (y := fun _ => c) h).trans_eq (mean_const p c)

def mean_lower_stmt : Prop :=
  ∀ {n} (p : Law n) {x : Vec n} {c : ℝ}, (∀ i, c ≤ x i) → c ≤ mean p x

theorem mean_lower : mean_lower_stmt := by
  intro n p x c h
  exact (mean_const p c).symm.trans_le (mean_mono p (x := fun _ => c) h)

def near (x y : Vec n) (d : ℝ) : Prop := ∀ i, |x i - y i| ≤ d

def mean_near_stmt : Prop :=
  ∀ {n} (p : Law n) {x y : Vec n} {d : ℝ},
    near x y d → |mean p x - mean p y| ≤ d

theorem mean_near : mean_near_stmt := by
  intro n p x y d h
  rw [← mean_sub,abs_le]
  exact ⟨mean_lower p fun i => (abs_le.mp (h i)).1,mean_upper p fun i => (abs_le.mp (h i)).2⟩

def pair (p : Law n) (q : Law m) (z : Fin n → Vec m) : ℝ :=
  mean p fun i => mean q (z i)

def pair_const_stmt : Prop :=
  ∀ {n m} (p : Law n) (q : Law m) (c : ℝ), pair p q (fun _ _ => c) = c

theorem pair_const : pair_const_stmt := by
  intro n m p q c
  exact (mean_const p (mean q (fun _ => c))).trans (mean_const q c)

def pair_mono_stmt : Prop :=
  ∀ {n m} (p : Law n) (q : Law m) {f g : Fin n → Vec m},
    (∀ i j, f i j ≤ g i j) → pair p q f ≤ pair p q g

theorem pair_mono : pair_mono_stmt := by
  intro n m p q f g h
  exact mean_mono p fun i => mean_mono q (h i)

def pair_scale_stmt : Prop :=
  ∀ {n m} (p : Law n) (q : Law m) (f : Fin n → Vec m) (c : ℝ),
    pair p q (fun i j => c * f i j) = c * pair p q f

theorem pair_scale : pair_scale_stmt := by
  intro n m p q f c
  unfold pair
  have h (i : Fin n) := mean_scale q (f i) c
  simp only [h]
  exact mean_scale p (fun i => mean q (f i)) c

def pair_product_stmt : Prop :=
  ∀ {n m} (p : Law n) (q : Law m) (u : Vec n) (v : Vec m),
    pair p q (fun i j => u i * v j) = mean p u * mean q v

theorem pair_product : pair_product_stmt := by
  intro n m p q u v
  have h (i : Fin n) : mean q (fun j => u i * v j) = mean q v * u i := by
    rw [mean_scale, mul_comm]
  unfold pair
  simp only [h]
  rw [mean_scale p u (mean q v),mul_comm]

/-! ## Policy evaluation and deviations -/

structure Model (s a r : ℕ) where
  discount : ℝ
  lower : 0 ≤ discount
  upper : discount < 1
  next : Row s a → Law s
  reward : Row s a → Law r
  pay : Vec r
  bounded : ∀ j, 0 ≤ pay j ∧ pay j ≤ 1

def amount (M : Model s a r) (i : Row s a) : ℝ := mean (M.reward i) M.pay

def backup (M : Model s a r) (x : Vec s) (i : Row s a) : ℝ :=
  (1-M.discount) * amount M i + M.discount * mean (M.next i) x

def residual (M : Model s a r) (x : Vec s) (i : Row s a) : ℝ :=
  backup M x i - x i.1

def evaluates (M : Model s a r) (π : Policy s a) (x : Vec s) : Prop :=
  ∀ t, residual M x (t,π t) = 0

def amount_range_stmt : Prop :=
  ∀ {s a r} (M : Model s a r) (i : Row s a), 0 ≤ amount M i ∧ amount M i ≤ 1

theorem amount_range : amount_range_stmt := by
  intro s a r M i
  exact ⟨mean_lower _ fun j => (M.bounded j).1,mean_upper _ fun j => (M.bounded j).2⟩

def backup_range_stmt : Prop :=
  ∀ {s a r} (M : Model s a r) {x : Vec s}, (∀ t, 0 ≤ x t ∧ x t ≤ 1) →
    ∀ i, 0 ≤ backup M x i ∧ backup M x i ≤ 1

theorem backup_range : backup_range_stmt := by
  intro s a r M x hx i
  have hp := sub_nonneg.mpr M.upper.le
  have hq := M.lower
  have h₁ : 0 ≤ mean (M.next i) x := mean_lower _ fun t => (hx t).1
  have h₂ : mean (M.next i) x ≤ 1 := mean_upper _ fun t => (hx t).2
  have z := amount_range M i
  unfold backup
  refine ⟨add_nonneg (mul_nonneg hp z.1) (mul_nonneg hq h₁),?_⟩
  have e := add_le_add (mul_le_mul_of_nonneg_left z.2 hp) (mul_le_mul_of_nonneg_left h₂ hq)
  simpa only [mul_one, sub_add_cancel] using e

def residual_difference_stmt : Prop :=
  ∀ {s a r} (M : Model s a r) (x z : Vec s) (i : Row s a),
    residual M z i - residual M x i =
    M.discount * (mean (M.next i) z - mean (M.next i) x) - (z i.1 - x i.1)

theorem residual_difference : residual_difference_stmt := by
  intro s a r M x z i
  unfold residual backup
  ring

def backup_bound_stmt : Prop :=
  ∀ {s a r} (M : Model s a r) {x z : Vec s} {d : ℝ}, near z x d →
    ∀ i, |backup M z i - backup M x i| ≤ M.discount*d

theorem backup_bound : backup_bound_stmt := by
  intro s a r M x z d h i
  unfold backup
  rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_nonneg M.lower]
  exact mul_le_mul_of_nonneg_left (mean_near _ h) M.lower

def padding (g d : ℝ) : ℝ := (1+g)*d

def residual_bound_stmt : Prop :=
  ∀ {s a r} (M : Model s a r) {x z : Vec s} {d : ℝ}, near z x d →
    ∀ i, |residual M z i - residual M x i| ≤ padding M.discount d

theorem residual_bound : residual_bound_stmt := by
  intro s a r M x z d h i
  have hb := abs_le.mp (backup_bound M h i)
  have hx := abs_le.mp (h i.1)
  unfold residual padding
  exact abs_le.mpr ⟨by linarith only [hb.1,hx.2], by linarith only [hb.2,hx.1]⟩

def selected_close_stmt : Prop :=
  ∀ {s a r} {M : Model s a r} {π : Policy s a} {x z : Vec s} {d : ℝ},
    evaluates M π x → near z x d → ∀ t,
    |residual M z (t,π t)| ≤ padding M.discount d

theorem selected_close : selected_close_stmt := by
  intro s a r M π x z d h hz t
  have e := residual_bound M hz (t,π t)
  rwa [h t,sub_zero] at e

def profitable_close_stmt : Prop :=
  ∀ {s a r} {M : Model s a r} {x z : Vec s} {d : ℝ} {i : Row s a},
    0 < residual M x i → near z x d →
    -padding M.discount d < residual M z i

theorem profitable_close : profitable_close_stmt := by
  intro s a r M x z d i h hz
  linarith only [h,(abs_le.mp (residual_bound M hz i)).1]

def other_action_stmt : Prop :=
  ∀ {s a r} {M : Model s a r} {π : Policy s a} {x : Vec s} {i : Row s a},
    evaluates M π x → 0 < residual M x i → i.2 ≠ π i.1

theorem other_action : other_action_stmt := by
  intro s a r M π x i h hi he
  have e := h i.1
  rw [← he] at e
  exact hi.ne' e

/-! ## Relaxing the alternative to one constraint on each row -/

structure Cell (s a : ℕ) where
  center : Vec s
  challenger : Row s a
  radius : ℝ
  width : 0 ≤ radius

def trial (g : ℝ) (z : Vec s) (t : Fin s) (p : Law s) (y : ℝ) : ℝ :=
  (1-g)*y + g*mean p z - z t

def fits (π : Policy s a) (g : ℝ) (C : Cell s a) (i : Row s a) (p : Law s) (y : ℝ) : Prop :=
  0 ≤ y ∧ y ≤ 1 ∧
  (i.2 = π i.1 → |trial g C.center i.1 p y| ≤ padding g C.radius) ∧
  (i = C.challenger → -padding g C.radius ≤ trial g C.center i.1 p y)

def covers (M : Model s a r) (π : Policy s a) (C : Cell s a) : Prop :=
  ∀ i, fits π M.discount C i (M.next i) (amount M i)

def addresses (C : Cell s a) (x : Vec s) (d : Row s a) : Prop :=
  d = C.challenger ∧ near C.center x C.radius

def trial_actual_stmt : Prop :=
  ∀ {s a r} (M : Model s a r) (i : Row s a) (x : Vec s),
    trial M.discount x i.1 (M.next i) (amount M i) = residual M x i

theorem trial_actual : trial_actual_stmt := by
  intro s a r M i x
  rfl

def at_selected_stmt : Prop :=
  ∀ {s a r} {M : Model s a r} {π : Policy s a} {x : Vec s} {C : Cell s a},
    evaluates M π x → near C.center x C.radius → ∀ i : Row s a, i.2 = π i.1 →
      |trial M.discount C.center i.1 (M.next i) (amount M i)| ≤ padding M.discount C.radius

theorem at_selected : at_selected_stmt := by
  intro s a r M π x C hx hz i hi
  have e := selected_close hx hz i.1
  rw [← hi] at e
  exact e

def box_witness_stmt : Prop :=
  ∀ {s a r} {M : Model s a r} {π : Policy s a} {x : Vec s} {C : Cell s a} {d : Row s a},
    evaluates M π x → 0 < residual M x d → addresses C x d → covers M π C

theorem box_witness : box_witness_stmt := by
  intro s a r M π x C d hx hd h i
  obtain ⟨hl,hr⟩ := amount_range M i
  refine ⟨hl,hr,at_selected hx h.2 i,?_⟩
  intro hi
  have e : i = d := hi.trans h.1.symm
  rw [e]
  exact (profitable_close hd h.2).le

def feasible (π : Policy s a) (g : ℝ) (C : Cell s a) : Prop :=
  ∀ i, ∃ p y, fits π g C i p y

def box_retained_stmt : Prop :=
  ∀ {s a r} {M : Model s a r} {π : Policy s a} {C : Cell s a},
    covers M π C → feasible π M.discount C

theorem box_retained : box_retained_stmt := by
  intro s a r M π C h i
  exact ⟨_,_,h i⟩

def family (π : Policy s a) (x : Vec s) (C : Fin b → Cell s a) : Prop :=
  ∀ i : Row s a, i.2 ≠ π i.1 → ∃ j, addresses (C j) x i

def box_exists_stmt : Prop :=
  ∀ {s a r b} {M : Model s a r} {π : Policy s a} {x : Vec s} {C : Fin b → Cell s a},
    evaluates M π x → (∃ d, 0 < residual M x d) → family π x C → ∃ j, covers M π (C j)

theorem box_exists : box_exists_stmt := by
  intro s a r b M π x C hx hd hc
  obtain ⟨d,h⟩ := hd
  obtain ⟨j,hj⟩ := hc d (other_action hx h)
  exact ⟨j,box_witness hx h hj⟩

def empty_implies_no_deviation_stmt : Prop :=
  ∀ {s a r b} {M : Model s a r} {π : Policy s a} {x : Vec s} {C : Fin b → Cell s a},
    evaluates M π x → family π x C → (∀ j, ¬ feasible π M.discount (C j)) →
      ∀ d, residual M x d ≤ 0

theorem empty_implies_no_deviation : empty_implies_no_deviation_stmt := by
  intro s a r b M π x C hx hc he d
  apply le_of_not_gt
  intro hd
  obtain ⟨j,hj⟩ := box_exists hx ⟨d,hd⟩ hc
  exact he j (box_retained hj)

/-! ## The two independent scores in the row test -/

structure Bet (s : ℕ) where
  u : Vec s
  intercept : ℝ
  slope : ℝ
  cap : ℝ

def factor (B : Bet s) (y : ℝ) : ℝ := B.intercept + B.slope*y

def wager (B : Bet s) (t : Fin s) (y : ℝ) : ℝ :=
  (4/B.cap^2) * (B.u t * factor B y)

def positive (B : Bet s) : Prop :=
  0 < B.cap ∧ (∀ t, 0 ≤ B.u t) ∧ ∀ y : ℝ, 0 ≤ y → y ≤ 1 → 0 ≤ factor B y

def allowed (π : Policy s a) (g : ℝ) (C : Cell s a) (i : Row s a) (B : Bet s) : Prop :=
  positive B ∧ ∀ (p : Law s) (y : ℝ), fits π g C i p y → mean p B.u + factor B y ≤ B.cap

def affine_mean_stmt : Prop :=
  ∀ {s r} (B : Bet s) (q : Law r) (pay : Vec r),
    mean q (fun j => factor B (pay j)) = factor B (mean q pay)

theorem affine_mean : affine_mean_stmt := by
  intro s r B q pay
  exact mean_affine q pay B.intercept B.slope

def wager_expectation_stmt : Prop :=
  ∀ {s r} (p : Law s) (q : Law r) (pay : Vec r) (B : Bet s),
    pair p q (fun t j => wager B t (pay j)) =
    4/B.cap^2 * (mean p B.u * factor B (mean q pay))

theorem wager_expectation : wager_expectation_stmt := by
  intro s r p q pay B
  unfold wager
  rw [pair_scale p q (fun t j => B.u t * factor B (pay j)),
    pair_product p q B.u (fun j => factor B (pay j)),affine_mean]

def am_gm_bound_stmt : Prop :=
  ∀ {u v h : ℝ}, 0 < h → 0 ≤ u → 0 ≤ v → u + v ≤ h → 4/h^2 * (u*v) ≤ 1

theorem am_gm_bound : am_gm_bound_stmt := by
  intro u v h hh hu hv hsum
  have hm := mul_self_le_mul_self (add_nonneg hu hv) hsum
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (sq_pos_of_pos hh)).mpr
  nlinarith only [hm,sq_nonneg (u-v)]

def wager_nonneg_stmt : Prop :=
  ∀ {s} {B : Bet s} {y : ℝ}, positive B → 0 ≤ y → y ≤ 1 → ∀ t, 0 ≤ wager B t y

theorem wager_nonneg : wager_nonneg_stmt := by
  intro s B y hp hy hz t
  exact mul_nonneg (div_nonneg (by norm_num) (sq_nonneg _))
    (mul_nonneg (hp.2.1 t) (hp.2.2 y hy hz))

def wager_bound_stmt : Prop :=
  ∀ {s r} {B : Bet s} (p : Law s) (q : Law r) (pay : Vec r),
    positive B → 0 ≤ mean q pay → mean q pay ≤ 1 →
    mean p B.u + factor B (mean q pay) ≤ B.cap →
    pair p q (fun t j => wager B t (pay j)) ≤ 1

theorem wager_bound : wager_bound_stmt := by
  intro s r B p q pay h hy hz hm
  rw [wager_expectation]
  exact am_gm_bound h.1 (mean_lower p h.2.1) (h.2.2 _ hy hz) hm

def covered_row_stmt : Prop :=
  ∀ {s a r} {M : Model s a r} {π : Policy s a} {C : Cell s a} {B : Bet s} {i : Row s a},
    covers M π C → allowed π M.discount C i B →
    pair (M.next i) (M.reward i) (fun t j => wager B t (M.pay j)) ≤ 1

theorem covered_row : covered_row_stmt := by
  intro s a r M π C B i hc hb
  exact wager_bound _ _ _ hb.1 (hc i).1 (hc i).2.1 (hb.2 _ _ (hc i))

def flat (s : ℕ) : Bet s := ⟨fun _ => 1,1,0,2⟩

def flat_wager_stmt : Prop :=
  ∀ {s} (t : Fin s) (y : ℝ), wager (flat s) t y = 1

theorem flat_wager : flat_wager_stmt := by
  intro s t y
  norm_num [wager,flat,factor]

def flat_allowed_stmt : Prop :=
  ∀ {s a} (π : Policy s a) (g : ℝ) (C : Cell s a) (i : Row s a),
    allowed π g C i (flat s)

theorem flat_allowed : flat_allowed_stmt := by
  intro s a π g C i
  unfold allowed positive
  refine ⟨⟨by norm_num [flat], fun _ => by norm_num [flat], ?_⟩,?_⟩
  · intro y _ _
    norm_num [factor,flat]
  · intro p y _
    norm_num [factor,flat]
    rw [mean_const]
    norm_num

/-! ## The same case remains valid on every branch -/

abbrev Book (s a b : ℕ) := Fin b → Row s a → Bet s

def licensed (π : Policy s a) (g : ℝ) (C : Fin b → Cell s a) (Q : Book s a b) : Prop :=
  ∀ j, feasible π g (C j) → ∀ i, allowed π g (C j) i (Q j i)

def paid (M : Model s a r) (Q : Book s a b) (i : Row s a)
    (t : Fin s) (y : Fin r) (j : Fin b) : ℝ := wager (Q j i) t (M.pay y)

def sound (M : Model s a r) (Q : Book s a b) (j : Fin b) : Prop :=
  (∀ i t y, 0 ≤ paid M Q i t y j) ∧
  ∀ i, pair (M.next i) (M.reward i) (fun t y => paid M Q i t y j) ≤ 1

def witness_sound_stmt : Prop :=
  ∀ {s a r b} {M : Model s a r} {π : Policy s a} {C : Fin b → Cell s a}
    {Q : Book s a b} {j : Fin b},
    covers M π (C j) → licensed π M.discount C Q → sound M Q j

theorem witness_sound : witness_sound_stmt := by
  intro s a r b M π C Q j hc hq
  have h := hq j (box_retained hc)
  refine ⟨?_,fun i => covered_row hc (h i)⟩
  intro i t y
  exact wager_nonneg (h i).1 (M.bounded y).1 (M.bounded y).2 t

def sound_exists_stmt : Prop :=
  ∀ {s a r b} {M : Model s a r} {π : Policy s a} {x : Vec s}
    {C : Fin b → Cell s a} {Q : Book s a b},
    evaluates M π x → (∃ d, 0 < residual M x d) →
    family π x C → licensed π M.discount C Q →
      ∃ j, feasible π M.discount (C j) ∧ sound M Q j

theorem sound_exists : sound_exists_stmt := by
  intro s a r b M π x C Q hx hd hc hq
  obtain ⟨j,hj⟩ := box_exists hx hd hc
  exact ⟨j,box_retained hj,witness_sound hj hq⟩

def update (M : Model s a r) (Q : Book s a b) (w : Vec b)
    (i : Row s a) (t : Fin s) (y : Fin r) : Vec b :=
  fun j => w j * paid M Q i t y j

def update_valid_stmt : Prop :=
  ∀ {s a r b} {M : Model s a r} {Q : Book s a b} {w : Vec b} {j : Fin b},
    sound M Q j → 0 ≤ w j → ∀ i t y, 0 ≤ update M Q w i t y j

theorem update_valid : update_valid_stmt := by
  intro s a r b M Q w j h hw i t y
  exact mul_nonneg hw (h.1 i t y)

def update_bound_stmt : Prop :=
  ∀ {s a r b} {M : Model s a r} {Q : Book s a b} {w : Vec b} {j : Fin b},
    sound M Q j → 0 ≤ w j → ∀ i,
    pair (M.next i) (M.reward i) (fun t y => update M Q w i t y j) ≤ w j

theorem update_bound : update_bound_stmt := by
  intro s a r b M Q w j h hw i
  unfold update
  rw [pair_scale (M.next i) (M.reward i) (fun t y => paid M Q i t y j)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (h.2 i) hw

/-! ## A bounded experiment with adaptive row choices and stopping -/

inductive Tree (s a r : ℕ) where
  | stop
  | read (i : Row s a) (child : Fin s → Fin r → Tree s a r)

def run (M : Model s a r) (Q : Book s a b) (payout : Vec b → ℝ) :
    Tree s a r → Vec b → ℝ
  | .stop, w => payout w
  | .read i child, w =>
    pair (M.next i) (M.reward i) fun t y =>
      run M Q payout (child t y) (update M Q w i t y)

def run_const_stmt : Prop :=
  ∀ {s a r b} (M : Model s a r) (Q : Book s a b) (c : ℝ)
    (T : Tree s a r) (w : Vec b), run M Q (fun _ => c) T w = c

theorem run_const : run_const_stmt := by
  intro s a r b M Q c T w
  induction T generalizing w with
  | stop => rw [run]
  | read i child ih =>
    simp only [run,ih]
    exact pair_const _ _ _

def run_mono_stmt : Prop :=
  ∀ {s a r b} (M : Model s a r) (Q : Book s a b) {f g : Vec b → ℝ},
    (∀ w, f w ≤ g w) → ∀ (T : Tree s a r) w, run M Q f T w ≤ run M Q g T w

theorem run_mono : run_mono_stmt := by
  intro s a r b M Q f g h T w
  induction T generalizing w with
  | stop => simpa only [run] using h w
  | read i child ih =>
    rw [run, run]
    exact pair_mono _ _ fun t y => ih t y _

def run_scale_stmt : Prop :=
  ∀ {s a r b} (M : Model s a r) (Q : Book s a b) (f : Vec b → ℝ) (c : ℝ)
    (T : Tree s a r) w, run M Q (fun z => c * f z) T w = c * run M Q f T w

theorem run_scale : run_scale_stmt := by
  intro s a r b M Q f c T w
  induction T generalizing w with
  | stop => rfl
  | read i child ih =>
    simp only [run,ih]
    exact pair_scale _ _ (fun t y => run M Q f (child t y) (update M Q w i t y)) c

def dominate_stmt : Prop :=
  ∀ {s a r b} {M : Model s a r} {Q : Book s a b} {j : Fin b} {f : Vec b → ℝ},
    sound M Q j → (∀ w, 0 ≤ w j → f w ≤ w j) →
    ∀ (T : Tree s a r) (w : Vec b), 0 ≤ w j → run M Q f T w ≤ w j

theorem dominate : dominate_stmt := by
  intro s a r b M Q j f hj hf T
  induction T with
  | stop =>
    intro w hw
    rw [run]
    exact hf w hw
  | read i child ih =>
    intro w hw
    rw [run]
    refine le_trans ?_ (update_bound hj hw i)
    exact pair_mono _ _ fun t y => ih t y _ (update_valid hj hw i t y)

def wealth_bound_stmt : Prop :=
  ∀ {s a r b} {M : Model s a r} {Q : Book s a b} {j : Fin b},
    sound M Q j → ∀ (T : Tree s a r) (w : Vec b), 0 ≤ w j →
    run M Q (fun z => z j) T w ≤ w j

theorem wealth_bound : wealth_bound_stmt := by
  intro s a r b M Q j h
  exact dominate h fun _ _ => le_rfl

/-! ## Testing all retained cases at a common threshold -/

open scoped Classical

def accept (keep : Fin b → Prop) (target : ℝ) (w : Vec b) : ℝ :=
  if ∀ j, keep j → target ≤ w j then 1 else 0

def accept_yes_stmt : Prop :=
  ∀ {b} {keep : Fin b → Prop} {target : ℝ} {w : Vec b},
    (∀ j, keep j → target ≤ w j) → accept keep target w = 1

theorem accept_yes : accept_yes_stmt := by
  intro b keep target w h
  exact if_pos h

def accept_no_stmt : Prop :=
  ∀ {b} {keep : Fin b → Prop} {target : ℝ} {w : Vec b} {j : Fin b},
    keep j → w j < target → accept keep target w = 0

theorem accept_no : accept_no_stmt := by
  intro b keep target w j h hj
  exact if_neg fun hf => hj.not_ge (hf j h)

def accept_charge_stmt : Prop :=
  ∀ {b} {keep : Fin b → Prop} {target : ℝ} {w : Vec b} {j : Fin b},
    keep j → 0 ≤ w j → target * accept keep target w ≤ w j

theorem accept_charge : accept_charge_stmt := by
  intro b keep target w j h hw
  unfold accept
  split
  · rename_i hall
    rw [mul_one]
    exact hall j h
  · rwa [mul_zero]

def ones (b : ℕ) : Vec b := fun _ => 1

def test (M : Model s a r) (Q : Book s a b) (T : Tree s a r)
    (keep : Fin b → Prop) (target : ℝ) : ℝ :=
  run M Q (accept keep target) T (ones b)

def probability_range_stmt : Prop :=
  ∀ {s a r b} (M : Model s a r) (Q : Book s a b) (T : Tree s a r)
    (keep : Fin b → Prop) (target : ℝ),
    0 ≤ test M Q T keep target ∧ test M Q T keep target ≤ 1

theorem probability_range : probability_range_stmt := by
  intro s a r b M Q T keep target
  have lo (w : Vec b) : 0 ≤ accept keep target w := by
    unfold accept
    split <;> norm_num
  have hi (w : Vec b) : accept keep target w ≤ 1 := by
    unfold accept
    split <;> norm_num
  unfold test
  exact ⟨(run_const M Q 0 T _).symm.trans_le (run_mono M Q (f := fun _ => 0) lo T _),
    (run_mono M Q (g := fun _ => 1) hi T _).trans_eq (run_const M Q 1 T _)⟩

def threshold_test_stmt : Prop :=
  ∀ {s a r b} {M : Model s a r} {Q : Book s a b} {keep : Fin b → Prop}
    {target : ℝ}, (∃ j, keep j ∧ sound M Q j) → 0 < target →
    ∀ T, test M Q T keep target ≤ 1/target

theorem threshold_test : threshold_test_stmt := by
  intro s a r b M Q keep target hj ht T
  obtain ⟨j,hk,hs⟩ := hj
  have h := dominate (f := fun w => target * accept keep target w) hs
    (fun _ hw => accept_charge hk hw) T (ones b) zero_le_one
  rw [run_scale] at h
  apply (le_div_iff₀ ht).mpr
  rw [mul_comm]
  exact h

def retained (π : Policy s a) (g : ℝ) (C : Fin b → Cell s a) (j : Fin b) : Prop :=
  feasible π g (C j)

def case_test_stmt : Prop :=
  ∀ {s a r b} (M : Model s a r) (π : Policy s a) (x : Vec s)
    (C : Fin b → Cell s a) (Q : Book s a b) (target : ℝ),
    evaluates M π x → (∃ d, 0 < residual M x d) →
    family π x C → licensed π M.discount C Q → 0 < target →
    ∀ T, test M Q T (retained π M.discount C) target ≤ 1/target

theorem case_test : case_test_stmt := by
  intro s a r b M π x C Q target hx hd hc hq ht T
  exact threshold_test (keep := retained π M.discount C) (sound_exists hx hd hc hq) ht T

def half_budget_stmt : Prop :=
  ∀ {s a r b} (M : Model s a r) (π : Policy s a) (x : Vec s)
    (C : Fin b → Cell s a) (Q : Book s a b) (δ : ℝ),
    evaluates M π x → (∃ d, 0 < residual M x d) →
    family π x C → licensed π M.discount C Q → 0 < δ →
    ∀ T, test M Q T (retained π M.discount C) (2/δ) ≤ δ/2

theorem half_budget : half_budget_stmt := by
  intro s a r b M π x C Q δ hx hd hc hq hδ T
  refine (case_test M π x C Q (2/δ) hx hd hc hq (by positivity) T).trans_eq ?_
  rw [one_div,inv_div]

/-! ## Starting with a genuinely better policy -/

def improves (M : Model s a r) (x : Vec s) : Prop :=
  ∃ (ρ : Policy s a) (y : Vec s), evaluates M ρ y ∧ ∃ t, x t < y t

def gap_upper_stmt : Prop :=
  ∀ {s a r} (M : Model s a r) (x y : Vec s) (d : ℝ),
    (∀ t, y t - x t ≤ d) →
    ∀ i, backup M y i - backup M x i ≤ M.discount * d

theorem gap_upper : gap_upper_stmt := by
  intro s a r M x y d h i
  unfold backup
  rw [add_sub_add_left_eq_sub, ← mul_sub, ← mean_sub]
  exact mul_le_mul_of_nonneg_left (mean_upper _ h) M.lower

def advantageous_stmt : Prop :=
  ∀ {s a r} {M : Model s a r} {x : Vec s},
    improves M x → ∃ i, 0 < residual M x i

theorem advantageous : advantageous_stmt := by
  intro s a r M x h
  obtain ⟨ρ,y,hy,t,ht⟩ := h
  obtain ⟨u,_,hu⟩ := exists_max_image univ (fun v => y v - x v) ⟨t,mem_univ _⟩
  have ha (w) : y w - x w ≤ y u - x u := hu w (mem_univ _)
  have hb := gap_upper M x y _ ha (u,ρ u)
  have hc := mul_lt_mul_of_pos_right M.upper ((sub_pos.mpr ht).trans_le (ha t))
  have he : backup M y (u,ρ u) - y u = 0 := hy u
  refine ⟨(u,ρ u),?_⟩
  change 0 < backup M x (u,ρ u) - x u
  linarith only [hb,hc,he]

def better_policy_test_stmt : Prop :=
  ∀ {s a r b} (M : Model s a r) (π : Policy s a) (x : Vec s)
    (C : Fin b → Cell s a) (Q : Book s a b) (δ : ℝ),
    evaluates M π x → improves M x →
    family π x C → licensed π M.discount C Q → 0 < δ →
    ∀ T, test M Q T (retained π M.discount C) (2/δ) ≤ δ/2

theorem better_policy_test : better_policy_test_stmt := by
  intro s a r b M π x C Q δ hx hi
  exact half_budget M π x C Q δ hx (advantageous hi)

def pilotRisk (M : Model s a r) (π : Policy s a) (x : Vec s)
    (C : Fin b → Cell s a) (Q : Book s a b) (T : Tree s a r) (δ : ℝ) : ℝ :=
  if improves M x then test M Q T (retained π M.discount C) (2/δ) else 0

def pilot_bound_stmt : Prop :=
  ∀ {s a r b n} (M : Model s a r) (p : Law n) (π : Fin n → Policy s a)
    (x : Fin n → Vec s) (C : Fin n → Fin b → Cell s a) (Q : Fin n → Book s a b)
    (T : Fin n → Tree s a r) (δ : ℝ), 0 < δ →
    (∀ l, evaluates M (π l) (x l)) → (∀ l, family (π l) (x l) (C l)) →
    (∀ l, licensed (π l) M.discount (C l) (Q l)) →
      mean p (fun l => pilotRisk M (π l) (x l) (C l) (Q l) (T l) δ) ≤ δ/2

theorem pilot_bound : pilot_bound_stmt := by
  intro s a r b n M p π x C Q T δ hδ hx hc hq
  apply mean_upper
  intro l
  unfold pilotRisk
  split
  · rename_i hi
    exact better_policy_test M _ _ _ _ δ (hx l) hi (hc l) (hq l) hδ _
  · positivity

/-! ## A communicating example with nonzero type I error -/

def coin (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) : Law 2 where
  mass := fun i => if i = 0 then 1-p else p
  nonneg := by
    intro i
    split
    · exact sub_nonneg.mpr hq
    · exact hp
  total := by simp [Fin.sum_univ_two]

def coin_mean_stmt : Prop :=
  ∀ (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) (x : Vec 2),
    mean (coin p hp hq) x = (1-p)*x 0 + p*x 1

theorem coin_mean : coin_mean_stmt := by
  intro p hp hq x
  simp [mean,coin,Fin.sum_univ_two]

def exampleMDP : Model 2 2 2 where
  discount := 1/2
  lower := by norm_num
  upper := by norm_num
  next := fun _ => coin (1/2) (by norm_num) (by norm_num)
  reward := fun i => if i.2 = 0 then coin (1/4) (by norm_num) (by norm_num)
                     else coin (3/4) (by norm_num) (by norm_num)
  pay := fun y => if y = 0 then 0 else 1
  bounded := by intro j; split <;> norm_num

def π₀ : Policy 2 2 := fun _ => 0
def x₀ : Vec 2 := fun _ => 1/4
def boxes (j : Fin 2) : Cell 2 2 := ⟨x₀,(j,1),0,le_rfl⟩

def two_actions_stmt : Prop :=
  ∀ t : Fin 2, amount exampleMDP (t,0) = 1/4 ∧ amount exampleMDP (t,1) = 3/4

theorem two_actions : two_actions_stmt := by
  intro t
  norm_num [amount,exampleMDP,mean,coin,Fin.sum_univ_two]

def evaluates_low_stmt : Prop :=
  evaluates exampleMDP π₀ x₀

theorem evaluates_low : evaluates_low_stmt := by
  intro t
  unfold residual backup π₀
  rw [(two_actions t).1]
  have h (p : Law 2) : mean p x₀ = 1/4 := mean_const p _
  rw [h]
  norm_num [x₀,exampleMDP]

def evaluates_high_stmt : Prop :=
  evaluates exampleMDP (fun _ => 1) (fun _ => 3/4)

theorem evaluates_high : evaluates_high_stmt := by
  intro t
  unfold residual backup
  rw [(two_actions t).2]
  rw [mean_const]
  norm_num [exampleMDP]

def improves_example_stmt : Prop :=
  improves exampleMDP x₀

theorem improves_example : improves_example_stmt := by
  exact ⟨_,_,evaluates_high,0,by norm_num [x₀]⟩

def profitable_high_stmt : Prop :=
  ∀ t : Fin 2, 0 < residual exampleMDP x₀ (t,1)

theorem profitable_high : profitable_high_stmt := by
  intro t
  unfold residual backup
  rw [(two_actions t).2]
  have h (p : Law 2) : mean p x₀ = 1/4 := mean_const p _
  rw [h]
  norm_num [x₀,exampleMDP]

def example_cover_stmt : Prop :=
  family π₀ x₀ boxes

theorem example_cover : example_cover_stmt := by
  rintro ⟨t,k⟩ h
  change k ≠ 0 at h
  have hk : k = 1 := by fin_cases k <;> simp_all
  subst k
  exact ⟨t,rfl,fun _ => by simp [boxes]⟩

def example_retained_stmt : Prop :=
  ∀ j, retained π₀ exampleMDP.discount boxes j

theorem example_retained : example_retained_stmt := by
  intro j
  apply box_retained (M := exampleMDP)
  exact box_witness evaluates_low (profitable_high j) ⟨rfl,fun _ => by simp [boxes]⟩

def risky : Bet 2 := ⟨fun _ => 1,1/2,2,2⟩
def stakes : Book 2 2 2 := fun _ i => if i.2 = 0 then risky else flat 2

def forced_quarter_stmt : Prop :=
  ∀ (j t : Fin 2) (p : Law 2) (y : ℝ),
    fits π₀ exampleMDP.discount (boxes j) (t,0) p y → y = 1/4

theorem forced_quarter : forced_quarter_stmt := by
  intro j t p y h
  have e := h.2.2.1 rfl
  have hx : mean p x₀ = 1/4 := mean_const p _
  norm_num [trial,padding,boxes,hx,x₀,exampleMDP,abs_nonpos_iff] at e
  linarith

def risky_allowed_stmt : Prop :=
  ∀ (j t : Fin 2), allowed π₀ exampleMDP.discount (boxes j) (t,0) risky

theorem risky_allowed : risky_allowed_stmt := by
  intro j t
  refine ⟨⟨by norm_num [risky],fun _ => by norm_num [risky],?_⟩,?_⟩
  · intro y hy _
    norm_num [risky,factor]
    linarith
  · intro p y h
    rw [forced_quarter j t p y h]
    norm_num [risky,factor]
    rw [mean_const]
    norm_num

def licensed_example_stmt : Prop :=
  licensed π₀ exampleMDP.discount boxes stakes

theorem licensed_example : licensed_example_stmt := by
  rintro j _ ⟨t,k⟩
  by_cases hk : k = 0
  · subst k
    exact risky_allowed j t
  · simp only [stakes,if_neg hk]
    exact flat_allowed _ _ _ _

def one_draw : Tree 2 2 2 := .read (0,0) fun _ _ => .stop

def draw_obs (t y : Fin 2) : Vec 2 := update exampleMDP stakes (ones 2) (0,0) t y

def draw_values_stmt : Prop :=
  ∀ t j, draw_obs t 0 j = 1/2 ∧ draw_obs t 1 j = 5/2

theorem draw_values : draw_values_stmt := by
  intro t j
  norm_num [draw_obs,update,ones,paid,stakes,exampleMDP,wager,risky,factor]

def draw_accept_stmt : Prop :=
  ∀ t y, accept (retained π₀ exampleMDP.discount boxes) (5/2) (draw_obs t y) =
    exampleMDP.pay y

theorem draw_accept : draw_accept_stmt := by
  intro t y
  fin_cases y
  · change accept _ _ (draw_obs t 0) = 0
    apply accept_no (example_retained 0)
    rw [(draw_values t 0).1]
    norm_num
  · change accept _ _ (draw_obs t 1) = 1
    exact accept_yes fun j _ => (draw_values t j).2.ge

def actual_error_stmt : Prop :=
  test exampleMDP stakes one_draw (retained π₀ exampleMDP.discount boxes) (5/2) = 1/4

theorem actual_error : actual_error_stmt := by
  unfold actual_error_stmt test one_draw
  rw [run]
  have f : (fun t y => run exampleMDP stakes (accept (retained π₀ exampleMDP.discount boxes)
      (5/2)) .stop (update exampleMDP stakes (ones 2) (0,0) t y)) =
      fun _ : Fin 2 => exampleMDP.pay := by
    funext t y
    rw [run]
    exact draw_accept t y
  rw [f]
  unfold pair
  rw [mean_const]
  exact (two_actions 0).1

def nonzero_error_stmt : Prop :=
  improves exampleMDP x₀ ∧
    0 < test exampleMDP stakes one_draw (retained π₀ exampleMDP.discount boxes) (5/2) ∧
    test exampleMDP stakes one_draw (retained π₀ exampleMDP.discount boxes) (5/2) ≤ 2/5

theorem nonzero_error : nonzero_error_stmt := by
  have h := case_test exampleMDP π₀ x₀ boxes stakes (5/2)
    evaluates_low ⟨(0,1),profitable_high 0⟩ example_cover licensed_example (by norm_num) one_draw
  refine ⟨improves_example,?_,h.trans_eq (by norm_num)⟩
  rw [actual_error]
  norm_num

/-! ## The additional test before the grid splits

The scores are specified by a vector of values z, a predicted
next-value mean p and a predicted reward mean y at each row. The
predictions need not themselves be accurate for validity.
-/

structure Pilot (s a : ℕ) where
  z : Vec s
  p : Row s a → ℝ
  y : Row s a → ℝ
  val_range : ∀ t, 0 ≤ z t ∧ z t ≤ 1
  next_range : ∀ i, 0 ≤ p i ∧ p i ≤ 1
  pay_range : ∀ i, 0 ≤ y i ∧ y i ≤ 1

def prediction (P : Pilot s a) (γ : ℝ) (i : Row s a) : ℝ :=
  γ * P.p i + (1-γ) * P.y i

def margin (P : Pilot s a) (γ : ℝ) (π : Policy s a) (g : ℝ) : Prop :=
  (∀ t, prediction P γ (t,π t) = P.z t) ∧
  ∀ i : Row s a, i.2 ≠ π i.1 → prediction P γ i ≤ P.z i.1 - g

def shift (M : Model s a r) (P : Pilot s a) (i : Row s a) : ℝ :=
  backup M P.z i - prediction P M.discount i

def theta (γ g : ℝ) : ℝ := (1-γ)*g/2

def shift_eq_stmt : Prop :=
  ∀ {s a r} (M : Model s a r) (P : Pilot s a) (i : Row s a),
    shift M P i = M.discount * (mean (M.next i) P.z - P.p i) +
      (1-M.discount) * (amount M i - P.y i)

theorem shift_eq : shift_eq_stmt := by
  intro s a r M P i
  unfold shift backup prediction
  ring

def prediction_range_stmt : Prop :=
  ∀ {s a r} (M : Model s a r) (P : Pilot s a) (i : Row s a),
    0 ≤ prediction P M.discount i ∧ prediction P M.discount i ≤ 1

theorem prediction_range : prediction_range_stmt := by
  intro s a r M P i
  have hd := sub_nonneg.mpr M.upper.le
  have hp := P.next_range i
  have hy := P.pay_range i
  constructor
  · exact add_nonneg (mul_nonneg M.lower hp.1) (mul_nonneg hd hy.1)
  · have h := add_le_add (mul_le_mul_of_nonneg_left hp.2 M.lower)
      (mul_le_mul_of_nonneg_left hy.2 hd)
    unfold prediction
    linarith only [h]

def gap_limit_stmt : Prop :=
  ∀ {s a r} {M : Model s a r} {P : Pilot s a} {π : Policy s a}
    {x : Vec s} {g : ℝ}, evaluates M π x → improves M x →
    margin P M.discount π g → g ≤ 1

theorem gap_limit : gap_limit_stmt := by
  intro s a r M P π x g hx hi hm
  obtain ⟨i,hi'⟩ := advantageous hi
  have h := hm.2 i (other_action hx hi')
  linarith only [h,(prediction_range M P i).1,(P.val_range i.1).2]

def theta_range_stmt : Prop :=
  ∀ {γ g : ℝ}, 0 ≤ γ → γ < 1 → 0 < g → g ≤ 1 → 0 < theta γ g ∧ theta γ g ≤ 1/2

theorem theta_range : theta_range_stmt := by
  intro γ g hγ hd hg hu
  unfold theta
  have h := sub_pos.mpr hd
  refine ⟨by positivity,?_⟩
  nlinarith only [hu, mul_nonneg hγ hg.le]

def selected_shift_stmt : Prop :=
  ∀ {s a r} {M : Model s a r} {P : Pilot s a} {π : Policy s a} {g : ℝ},
    margin P M.discount π g → ∀ t,
    shift M P (t,π t) = residual M P.z (t,π t)

theorem selected_shift : selected_shift_stmt := by
  intro s a r M P π g h t
  unfold shift
  rw [h.1]
  rfl

def selected_error_stmt : Prop :=
  ∀ {s a r} {M : Model s a r} {P : Pilot s a} {π : Policy s a} {x : Vec s} {g D : ℝ},
    evaluates M π x → margin P M.discount π g → near P.z x D →
    ∀ t, |P.z t - x t| ≤ |shift M P (t,π t)| + M.discount * D

theorem selected_error : selected_error_stmt := by
  intro s a r M P π x g D hx hm hn t
  rw [selected_shift (M := M) hm]
  have he : backup M x (t,π t) - x t = 0 := hx t
  have hb := abs_le.mp (backup_bound M hn (t,π t))
  have hs := abs_le.mp (le_refl |residual M P.z (t,π t)|)
  change -|residual M P.z (t,π t)| ≤ backup M P.z (t,π t) - P.z t ∧
    backup M P.z (t,π t) - P.z t ≤ |residual M P.z (t,π t)| at hs
  apply abs_le.mpr
  constructor <;> linarith only [he,hb.1,hb.2,hs.1,hs.2]

def nearby_evaluation_stmt : Prop :=
  ∀ {s a r} {M : Model s a r} {P : Pilot s a} {π : Policy s a} {x : Vec s} {g : ℝ},
    evaluates M π x → margin P M.discount π g →
    (∀ i, |shift M P i| ≤ theta M.discount g) → near P.z x (g/2)

theorem nearby_evaluation : nearby_evaluation_stmt := by
  intro s a r M P π x g hx hm hs t
  obtain ⟨u,_,hu⟩ := exists_max_image univ (fun w => |P.z w - x w|) ⟨t,mem_univ _⟩
  have h : near P.z x |P.z u - x u| := fun w => hu w (mem_univ _)
  have e := selected_error hx hm h u
  have v := hs (u,π u)
  unfold theta at v
  refine (h t).trans ?_
  apply le_of_mul_le_mul_left _ (sub_pos.mpr M.upper)
  linarith only [v,e]

def small_shift_optimal_stmt : Prop :=
  ∀ {s a r} {M : Model s a r} {P : Pilot s a} {π : Policy s a} {x : Vec s} {g : ℝ},
    evaluates M π x → margin P M.discount π g →
    (∀ i, |shift M P i| ≤ theta M.discount g) → ∀ i, residual M x i ≤ 0

theorem small_shift_optimal : small_shift_optimal_stmt := by
  intro s a r M P π x g hx hm hs i
  apply le_of_not_gt
  intro hi
  have hd := hm.2 i (other_action hx hi)
  have he := profitable_close hi (nearby_evaluation hx hm hs)
  have h := (abs_le.mp (hs i)).2
  unfold shift theta at h
  unfold padding residual at he
  linarith only [hd,he,h]

def direction (d : Bool) : ℝ := if d then 1 else -1

def direction_abs_stmt : Prop :=
  ∀ d, |direction d| = 1

theorem direction_abs : direction_abs_stmt := by
  intro d
  cases d <;> norm_num [direction]

def select_direction_stmt : Prop :=
  ∀ (x : ℝ), ∃ d, direction d * x = |x|

theorem select_direction : select_direction_stmt := by
  intro x
  by_cases h : 0 ≤ x
  · exact ⟨true,by simp [direction,abs_of_nonneg h]⟩
  · exact ⟨false,by simp [direction,abs_of_neg (lt_of_not_ge h)]⟩

def signed_discrepancy_stmt : Prop :=
  ∀ {s a r} {M : Model s a r} {P : Pilot s a} {π : Policy s a} {x : Vec s} {g : ℝ},
    evaluates M π x → improves M x → margin P M.discount π g →
    ∃ i d, theta M.discount g < direction d * shift M P i

theorem signed_discrepancy : signed_discrepancy_stmt := by
  intro s a r M P π x g hx hi hm
  by_contra he
  have h (i : Row s a) : |shift M P i| ≤ theta M.discount g := by
    obtain ⟨d,hd⟩ := select_direction (shift M P i)
    rw [← hd]
    exact le_of_not_gt fun ht => he ⟨i,d,ht⟩
  obtain ⟨i,hd⟩ := advantageous hi
  exact hd.not_ge (small_shift_optimal hx hm h i)

def stepSize (θ : ℝ) := θ/32

def bump (θ : ℝ) (d : Bool) (α u v : ℝ) : ℝ :=
  stepSize θ * (θ/2 - direction d * α * (v-u))

def score (θ : ℝ) (d : Bool) (α u v : ℝ) : ℝ := 1 + bump θ d α u v

def bump_abs_stmt : Prop :=
  ∀ {θ α u v : ℝ} (d : Bool), 0 < θ → θ ≤ 1/2 → 0 ≤ α → α ≤ 1 →
    0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → |bump θ d α u v| ≤ stepSize θ * (5/4)

theorem bump_abs : bump_abs_stmt := by
  intro θ α u v d ht hu ha hb hc hd he hf
  have h : |v-u| ≤ 1 := abs_le.mpr ⟨by linarith only [hc,hd,he],by linarith only [hc,hf]⟩
  have h' : |direction d * α * (v-u)| ≤ 1 := by
    rw [abs_mul,abs_mul,direction_abs,abs_of_nonneg ha,one_mul]
    simpa only [one_mul] using mul_le_mul hb h (abs_nonneg _) zero_le_one
  unfold bump
  have hstep : 0 ≤ stepSize θ := by unfold stepSize; positivity
  rw [abs_mul,abs_of_nonneg hstep]
  apply mul_le_mul_of_nonneg_left _ hstep
  obtain ⟨h₁,h₂⟩ := abs_le.mp h'
  apply abs_le.mpr
  constructor <;> linarith only [ht,hu,h₁,h₂]

def bump_small_stmt : Prop :=
  ∀ {θ x : ℝ}, 0 < θ → θ ≤ 1/2 → |x| ≤ stepSize θ * (5/4) → |x| ≤ 1/2

theorem bump_small : bump_small_stmt := by
  intro θ x _ hu hx
  unfold stepSize at hx
  linarith only [hu,hx]

def score_pos_stmt : Prop :=
  ∀ {θ α u v : ℝ} (d : Bool), 0 < θ → θ ≤ 1/2 → 0 ≤ α → α ≤ 1 →
    0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → 0 < score θ d α u v

theorem score_pos : score_pos_stmt := by
  intro θ α u v d ht hu ha hb hc hd he hf
  have h := bump_small ht hu (bump_abs d ht hu ha hb hc hd he hf)
  unfold score
  linarith only [(abs_le.mp h).1]

def bump_mean_stmt : Prop :=
  ∀ {n} (p : Law n) (x : Vec n) (θ : ℝ) (d : Bool) (α u : ℝ),
    mean p (fun t => bump θ d α u (x t)) = bump θ d α u (mean p x)

theorem bump_mean : bump_mean_stmt := by
  intro n p x θ d α u
  unfold bump
  rw [mean_scale p (fun t => θ/2 - direction d * α * (x t-u)),
    mean_sub p (fun _ => θ/2) (fun t => direction d * α * (x t-u)),
    mean_const,mean_scale p (fun t => x t-u),mean_sub p x (fun _ => u),mean_const]

def score_mean_stmt : Prop :=
  ∀ {n} (p : Law n) (x : Vec n) (θ : ℝ) (d : Bool) (α u : ℝ),
    mean p (fun t => score θ d α u (x t)) = score θ d α u (mean p x)

theorem score_mean : score_mean_stmt := by
  intro n p x θ d α u
  unfold score
  rw [mean_add p (fun _ => 1) (fun t => bump θ d α u (x t)),mean_const,bump_mean]

def position (P : Pilot s a) (i : Row s a) (γ θ : ℝ) (d : Bool) : Bet s where
  u := fun t => score θ d γ (P.p i) (P.z t)
  intercept := score θ d (1-γ) (P.y i) 0
  slope := -(stepSize θ * direction d * (1-γ))
  cap := 2

def reward_score_stmt : Prop :=
  ∀ {s a} (P : Pilot s a) (i : Row s a) (γ θ : ℝ) (d : Bool) (y : ℝ),
    factor (position P i γ θ d) y = score θ d (1-γ) (P.y i) y

theorem reward_score : reward_score_stmt := by
  intro s a P i γ θ d y
  simp only [factor,position,score,bump]
  ring

def position_positive_stmt : Prop :=
  ∀ {s a} (P : Pilot s a) (i : Row s a) {γ θ : ℝ} (d : Bool),
    0 ≤ γ → γ < 1 → 0 < θ → θ ≤ 1/2 → positive (position P i γ θ d)

theorem position_positive : position_positive_stmt := by
  intro s a P i γ θ d hg hl ht hu
  refine ⟨by norm_num [position],?_,?_⟩
  · intro t
    exact (score_pos d ht hu hg hl.le (P.next_range i).1 (P.next_range i).2
      (P.val_range t).1 (P.val_range t).2).le
  · intro y hy hz
    rw [reward_score]
    exact (score_pos d ht hu (sub_nonneg.mpr hl.le) (sub_le_self _ hg)
      (P.pay_range i).1 (P.pay_range i).2 hy hz).le

def position_sum_stmt : Prop :=
  ∀ {s a r} (M : Model s a r) (P : Pilot s a) (i : Row s a) (θ : ℝ) (d : Bool),
    mean (M.next i) (position P i M.discount θ d).u +
    factor (position P i M.discount θ d) (amount M i) =
    2 + stepSize θ * (θ - direction d * shift M P i)

theorem position_sum : position_sum_stmt := by
  intro s a r M P i θ d
  rw [reward_score,shift_eq]
  change mean (M.next i) (fun t => score θ d M.discount (P.p i) (P.z t)) + _ = _
  rw [score_mean]
  unfold score bump
  ring

def signed_bound_stmt : Prop :=
  ∀ {s a r} {M : Model s a r} {P : Pilot s a} {i : Row s a} {θ : ℝ} {d : Bool},
    0 < θ → θ ≤ 1/2 → θ ≤ direction d * shift M P i →
    pair (M.next i) (M.reward i)
      (fun t y => wager (position P i M.discount θ d) t (M.pay y)) ≤ 1

theorem signed_bound : signed_bound_stmt := by
  intro s a r M P i θ d ht hu hs
  refine wager_bound _ _ _ (position_positive P i d M.lower M.upper ht hu)
    (amount_range M i).1 (amount_range M i).2 ?_
  change _ + factor _ (amount M i) ≤ 2
  rw [position_sum]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
    (by unfold stepSize; positivity) (sub_nonpos.mpr hs))

def signedFamily (f : Fin b → Row s a × Bool) : Prop := ∀ i d, ∃ j, f j = (i,d)

def signedBook (P : Pilot s a) (γ θ : ℝ) (f : Fin b → Row s a × Bool) : Book s a b :=
  fun j i => if i = (f j).1 then position P i γ θ (f j).2 else flat s

def signed_sound_stmt : Prop :=
  ∀ {s a r b} {M : Model s a r} {P : Pilot s a} {θ : ℝ}
    {f : Fin b → Row s a × Bool} {j : Fin b},
    0 < θ → θ ≤ 1/2 → θ ≤ direction (f j).2 * shift M P (f j).1 →
    sound M (signedBook P M.discount θ f) j

theorem signed_sound : signed_sound_stmt := by
  intro s a r b M P θ f j ht hu hs
  constructor
  · intro i t y
    unfold paid signedBook
    by_cases hi : i = (f j).1
    · rw [if_pos hi]
      exact wager_nonneg (position_positive P i _ M.lower M.upper ht hu)
        (M.bounded y).1 (M.bounded y).2 _
    · rw [if_neg hi,flat_wager]
      exact zero_le_one
  · intro i
    unfold paid signedBook
    by_cases hi : i = (f j).1
    · subst i
      simp only [if_true]
      exact signed_bound ht hu hs
    · have h (t : Fin s) (y : ℝ) : wager (flat s) t y = 1 := flat_wager t y
      simp only [if_neg hi,h]
      exact (pair_const _ _ _).le

def early_test_stmt : Prop :=
  ∀ {s a r b} (M : Model s a r) (π : Policy s a) (x : Vec s)
    (P : Pilot s a) (f : Fin b → Row s a × Bool) (g target : ℝ),
    evaluates M π x → improves M x → margin P M.discount π g →
    0 < g → signedFamily f → 0 < target →
    ∀ T, test M (signedBook P M.discount (theta M.discount g) f) T
      (fun _ => True) target ≤ 1/target

theorem early_test : early_test_stmt := by
  intro s a r b M π x P f g target hx hi hm hg hf ht T
  obtain ⟨hl,hu⟩ := theta_range M.lower M.upper hg (gap_limit hx hi hm)
  obtain ⟨i,d,hd⟩ := signed_discrepancy hx hi hm
  obtain ⟨j,hj⟩ := hf i d
  refine threshold_test ⟨j,trivial,signed_sound hl hu ?_⟩ ht T
  rw [hj]
  exact hd.le

/-! ## Growth of the signed test under a small true shift -/

def log_quadratic_stmt : Prop :=
  ∀ {x : ℝ}, |x| ≤ 1/2 → x - 2*x^2 ≤ Real.log (1+x)

theorem log_quadratic : log_quadratic_stmt := by
  intro x hx
  have h := (abs_le.mp hx).1
  have hp : 0 < 1+x := by linarith
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hp)
  rw [le_sub_comm, ← one_div, div_le_iff₀ hp]
  have ha := mul_nonneg (show 0 ≤ 1+2*x by linarith) (sq_nonneg x)
  linarith only [ha]

def log_bump_stmt : Prop :=
  ∀ {θ x : ℝ}, 0 < θ → θ ≤ 1/2 → |x| ≤ stepSize θ * (5/4) →
    x - 4*(stepSize θ)^2 ≤ Real.log (1+x)

theorem log_bump : log_bump_stmt := by
  intro θ x ht hu h
  have he := mul_self_le_mul_self (abs_nonneg _) h
  rw [← sq, sq_abs] at he
  refine le_trans ?_ (log_quadratic (bump_small ht hu h))
  nlinarith only [he, sq_nonneg (stepSize θ)]

def mean_log_bound_stmt : Prop :=
  ∀ {n} (p : Law n) (x : Vec n) {θ α u : ℝ} (d : Bool),
    0 < θ → θ ≤ 1/2 → 0 ≤ α → α ≤ 1 → 0 ≤ u → u ≤ 1 →
    (∀ t, 0 ≤ x t ∧ x t ≤ 1) →
    bump θ d α u (mean p x) - 4*(stepSize θ)^2 ≤
    mean p (fun t => Real.log (score θ d α u (x t)))

theorem mean_log_bound : mean_log_bound_stmt := by
  intro n p x θ α u d ht hu ha hb hc hd hx
  rw [← bump_mean p x, ← mean_const p (4*(stepSize θ)^2), ← mean_sub]
  exact mean_mono p fun t =>
    log_bump ht hu (bump_abs d ht hu ha hb hc hd (hx t).1 (hx t).2)

def pair_sum_stmt : Prop :=
  ∀ {n m} (p : Law n) (q : Law m) (u : Vec n) (v : Vec m),
    pair p q (fun t y => u t + v y) = mean p u + mean q v

theorem pair_sum : pair_sum_stmt := by
  intro n m p q u v
  have h (t) : mean q (fun y => u t + v y) = u t + mean q v := by
    rw [mean_add q (fun _ => u t) v, mean_const]
  unfold pair
  simp only [h]
  rw [mean_add p u (fun _ => mean q v), mean_const]

def position_product_stmt : Prop :=
  ∀ {s a} (P : Pilot s a) (i : Row s a) (γ θ : ℝ) (d : Bool) (t : Fin s) (y : ℝ),
    wager (position P i γ θ d) t y =
    score θ d γ (P.p i) (P.z t) * score θ d (1-γ) (P.y i) y

theorem position_product : position_product_stmt := by
  intro s a P i γ θ d t y
  unfold wager
  rw [reward_score]
  norm_num [position]

def log_position_stmt : Prop :=
  ∀ {s a r} (M : Model s a r) (P : Pilot s a) (i : Row s a) {θ : ℝ} (d : Bool),
    0 < θ → θ ≤ 1/2 → ∀ t y,
    Real.log (wager (position P i M.discount θ d) t (M.pay y)) =
    Real.log (score θ d M.discount (P.p i) (P.z t)) +
    Real.log (score θ d (1-M.discount) (P.y i) (M.pay y))

theorem log_position : log_position_stmt := by
  intro s a r M P i θ d ht hu t y
  rw [position_product]
  exact Real.log_mul
    (score_pos d ht hu M.lower M.upper.le (P.next_range i).1 (P.next_range i).2
      (P.val_range t).1 (P.val_range t).2).ne'
    (score_pos d ht hu (sub_nonneg.mpr M.upper.le) (sub_le_self _ M.lower)
      (P.pay_range i).1 (P.pay_range i).2 (M.bounded y).1 (M.bounded y).2).ne'

def growth (M : Model s a r) (i : Row s a) (B : Bet s) : ℝ :=
  pair (M.next i) (M.reward i) (fun t y => Real.log (wager B t (M.pay y)))

def position_growth_stmt : Prop :=
  ∀ {s a r} (M : Model s a r) (P : Pilot s a) (i : Row s a) {θ : ℝ} (d : Bool),
    0 < θ → θ ≤ 1/2 →
    stepSize θ * (θ - direction d * shift M P i) - 8*(stepSize θ)^2 ≤
    growth M i (position P i M.discount θ d)

theorem position_growth : position_growth_stmt := by
  intro s a r M P i θ d ht hu
  have hp := mean_log_bound (M.next i) P.z d ht hu M.lower M.upper.le
    (P.next_range i).1 (P.next_range i).2 P.val_range
  have hy := mean_log_bound (M.reward i) M.pay d ht hu (sub_nonneg.mpr M.upper.le)
    (sub_le_self _ M.lower) (P.pay_range i).1 (P.pay_range i).2 M.bounded
  unfold growth
  simp only [log_position M P i d ht hu]
  rw [pair_sum _ _ (fun t => Real.log (score θ d M.discount (P.p i) (P.z t)))
    (fun y => Real.log (score θ d (1-M.discount) (P.y i) (M.pay y)))]
  refine le_trans ?_ (add_le_add hp hy)
  rw [shift_eq]
  unfold amount bump
  exact le_of_eq (by ring)

def early_growth_stmt : Prop :=
  ∀ {s a r} (M : Model s a r) (P : Pilot s a) (i : Row s a) {θ : ℝ} (d : Bool),
    0 < θ → θ ≤ 1/2 → |shift M P i| ≤ θ/2 →
    θ^2/128 ≤ growth M i (position P i M.discount θ d)

theorem early_growth : early_growth_stmt := by
  intro s a r M P i θ d ht hu hs
  have h : direction d * shift M P i ≤ θ/2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, direction_abs, one_mul]
    exact hs
  refine le_trans ?_ (position_growth M P i d ht hu)
  unfold stepSize
  linarith only [mul_le_mul_of_nonneg_left h ht.le]

def flat_growth_stmt : Prop :=
  ∀ {s a r} (M : Model s a r) (i : Row s a), growth M i (flat s) = 0

theorem flat_growth : flat_growth_stmt := by
  intro s a r M i
  have h (t : Fin s) (y : ℝ) : wager (flat s) t y = 1 := flat_wager t y
  simp only [growth,h,Real.log_one]
  exact pair_const _ _ _

def allocationRate (M : Model s a r) (B : Row s a → Bet s) (w : Row s a → ℝ) : ℝ :=
  ∑ i, w i * growth M i (B i)

def signed_rate_stmt : Prop :=
  ∀ {s a r b} (M : Model s a r) (P : Pilot s a) {θ : ℝ}
    (f : Fin b → Row s a × Bool) (w : Row s a → ℝ) (j : Fin b),
    allocationRate M (signedBook P M.discount θ f j) w =
    w (f j).1 * growth M (f j).1 (position P (f j).1 M.discount θ (f j).2)

theorem signed_rate : signed_rate_stmt := by
  intro s a r b M P θ f w j
  unfold allocationRate
  rw [sum_eq_single (f j).1]
  · simp only [signedBook,if_true]
  · intro i _ hi
    simp only [signedBook,if_neg hi]
    rw [flat_growth,mul_zero]
  · intro h
    exact (h (mem_univ _)).elim

def early_rate_stmt : Prop :=
  ∀ {s a r b} (M : Model s a r) (P : Pilot s a) {θ η : ℝ}
    (f : Fin b → Row s a × Bool) (w : Row s a → ℝ),
    0 < θ → θ ≤ 1/2 → 0 ≤ η → (∀ i, η ≤ w i) →
    (∀ i, |shift M P i| ≤ θ/2) →
    ∀ j, η * (θ^2/128) ≤ allocationRate M (signedBook P M.discount θ f j) w

theorem early_rate : early_rate_stmt := by
  intro s a r b M P θ η f w ht hu he hw hs j
  rw [signed_rate]
  exact mul_le_mul (hw _) (early_growth M P _ _ ht hu (hs _)) (by positivity) (he.trans (hw _))

end

end PolicyEvidence

-- Public statement comparisons and dependency reports.
example : PolicyEvidence.mean_const_stmt := PolicyEvidence.mean_const
#print axioms PolicyEvidence.mean_const
example : PolicyEvidence.mean_scale_stmt := PolicyEvidence.mean_scale
#print axioms PolicyEvidence.mean_scale
example : PolicyEvidence.mean_add_stmt := PolicyEvidence.mean_add
#print axioms PolicyEvidence.mean_add
example : PolicyEvidence.mean_sub_stmt := PolicyEvidence.mean_sub
#print axioms PolicyEvidence.mean_sub
example : PolicyEvidence.mean_affine_stmt := PolicyEvidence.mean_affine
#print axioms PolicyEvidence.mean_affine
example : PolicyEvidence.mean_mono_stmt := PolicyEvidence.mean_mono
#print axioms PolicyEvidence.mean_mono
example : PolicyEvidence.mean_upper_stmt := PolicyEvidence.mean_upper
#print axioms PolicyEvidence.mean_upper
example : PolicyEvidence.mean_lower_stmt := PolicyEvidence.mean_lower
#print axioms PolicyEvidence.mean_lower
example : PolicyEvidence.mean_near_stmt := PolicyEvidence.mean_near
#print axioms PolicyEvidence.mean_near
example : PolicyEvidence.pair_const_stmt := PolicyEvidence.pair_const
#print axioms PolicyEvidence.pair_const
example : PolicyEvidence.pair_mono_stmt := PolicyEvidence.pair_mono
#print axioms PolicyEvidence.pair_mono
example : PolicyEvidence.pair_scale_stmt := PolicyEvidence.pair_scale
#print axioms PolicyEvidence.pair_scale
example : PolicyEvidence.pair_product_stmt := PolicyEvidence.pair_product
#print axioms PolicyEvidence.pair_product
example : PolicyEvidence.amount_range_stmt := PolicyEvidence.amount_range
#print axioms PolicyEvidence.amount_range
example : PolicyEvidence.backup_range_stmt := PolicyEvidence.backup_range
#print axioms PolicyEvidence.backup_range
example : PolicyEvidence.residual_difference_stmt := PolicyEvidence.residual_difference
#print axioms PolicyEvidence.residual_difference
example : PolicyEvidence.backup_bound_stmt := PolicyEvidence.backup_bound
#print axioms PolicyEvidence.backup_bound
example : PolicyEvidence.residual_bound_stmt := PolicyEvidence.residual_bound
#print axioms PolicyEvidence.residual_bound
example : PolicyEvidence.selected_close_stmt := PolicyEvidence.selected_close
#print axioms PolicyEvidence.selected_close
example : PolicyEvidence.profitable_close_stmt := PolicyEvidence.profitable_close
#print axioms PolicyEvidence.profitable_close
example : PolicyEvidence.other_action_stmt := PolicyEvidence.other_action
#print axioms PolicyEvidence.other_action
example : PolicyEvidence.trial_actual_stmt := PolicyEvidence.trial_actual
#print axioms PolicyEvidence.trial_actual
example : PolicyEvidence.at_selected_stmt := PolicyEvidence.at_selected
#print axioms PolicyEvidence.at_selected
example : PolicyEvidence.box_witness_stmt := PolicyEvidence.box_witness
#print axioms PolicyEvidence.box_witness
example : PolicyEvidence.box_retained_stmt := PolicyEvidence.box_retained
#print axioms PolicyEvidence.box_retained
example : PolicyEvidence.box_exists_stmt := PolicyEvidence.box_exists
#print axioms PolicyEvidence.box_exists
example : PolicyEvidence.empty_implies_no_deviation_stmt := PolicyEvidence.empty_implies_no_deviation
#print axioms PolicyEvidence.empty_implies_no_deviation
example : PolicyEvidence.affine_mean_stmt := PolicyEvidence.affine_mean
#print axioms PolicyEvidence.affine_mean
example : PolicyEvidence.wager_expectation_stmt := PolicyEvidence.wager_expectation
#print axioms PolicyEvidence.wager_expectation
example : PolicyEvidence.am_gm_bound_stmt := PolicyEvidence.am_gm_bound
#print axioms PolicyEvidence.am_gm_bound
example : PolicyEvidence.wager_nonneg_stmt := PolicyEvidence.wager_nonneg
#print axioms PolicyEvidence.wager_nonneg
example : PolicyEvidence.wager_bound_stmt := PolicyEvidence.wager_bound
#print axioms PolicyEvidence.wager_bound
example : PolicyEvidence.covered_row_stmt := PolicyEvidence.covered_row
#print axioms PolicyEvidence.covered_row
example : PolicyEvidence.flat_wager_stmt := PolicyEvidence.flat_wager
#print axioms PolicyEvidence.flat_wager
example : PolicyEvidence.flat_allowed_stmt := PolicyEvidence.flat_allowed
#print axioms PolicyEvidence.flat_allowed
example : PolicyEvidence.witness_sound_stmt := PolicyEvidence.witness_sound
#print axioms PolicyEvidence.witness_sound
example : PolicyEvidence.sound_exists_stmt := PolicyEvidence.sound_exists
#print axioms PolicyEvidence.sound_exists
example : PolicyEvidence.update_valid_stmt := PolicyEvidence.update_valid
#print axioms PolicyEvidence.update_valid
example : PolicyEvidence.update_bound_stmt := PolicyEvidence.update_bound
#print axioms PolicyEvidence.update_bound
example : PolicyEvidence.run_const_stmt := PolicyEvidence.run_const
#print axioms PolicyEvidence.run_const
example : PolicyEvidence.run_mono_stmt := PolicyEvidence.run_mono
#print axioms PolicyEvidence.run_mono
example : PolicyEvidence.run_scale_stmt := PolicyEvidence.run_scale
#print axioms PolicyEvidence.run_scale
example : PolicyEvidence.dominate_stmt := PolicyEvidence.dominate
#print axioms PolicyEvidence.dominate
example : PolicyEvidence.wealth_bound_stmt := PolicyEvidence.wealth_bound
#print axioms PolicyEvidence.wealth_bound
example : PolicyEvidence.accept_yes_stmt := PolicyEvidence.accept_yes
#print axioms PolicyEvidence.accept_yes
example : PolicyEvidence.accept_no_stmt := PolicyEvidence.accept_no
#print axioms PolicyEvidence.accept_no
example : PolicyEvidence.accept_charge_stmt := PolicyEvidence.accept_charge
#print axioms PolicyEvidence.accept_charge
example : PolicyEvidence.probability_range_stmt := PolicyEvidence.probability_range
#print axioms PolicyEvidence.probability_range
example : PolicyEvidence.threshold_test_stmt := PolicyEvidence.threshold_test
#print axioms PolicyEvidence.threshold_test
example : PolicyEvidence.case_test_stmt := PolicyEvidence.case_test
#print axioms PolicyEvidence.case_test
example : PolicyEvidence.half_budget_stmt := PolicyEvidence.half_budget
#print axioms PolicyEvidence.half_budget
example : PolicyEvidence.gap_upper_stmt := PolicyEvidence.gap_upper
#print axioms PolicyEvidence.gap_upper
example : PolicyEvidence.advantageous_stmt := PolicyEvidence.advantageous
#print axioms PolicyEvidence.advantageous
example : PolicyEvidence.better_policy_test_stmt := PolicyEvidence.better_policy_test
#print axioms PolicyEvidence.better_policy_test
example : PolicyEvidence.pilot_bound_stmt := PolicyEvidence.pilot_bound
#print axioms PolicyEvidence.pilot_bound
example : PolicyEvidence.coin_mean_stmt := PolicyEvidence.coin_mean
#print axioms PolicyEvidence.coin_mean
example : PolicyEvidence.two_actions_stmt := PolicyEvidence.two_actions
#print axioms PolicyEvidence.two_actions
example : PolicyEvidence.evaluates_low_stmt := PolicyEvidence.evaluates_low
#print axioms PolicyEvidence.evaluates_low
example : PolicyEvidence.evaluates_high_stmt := PolicyEvidence.evaluates_high
#print axioms PolicyEvidence.evaluates_high
example : PolicyEvidence.improves_example_stmt := PolicyEvidence.improves_example
#print axioms PolicyEvidence.improves_example
example : PolicyEvidence.profitable_high_stmt := PolicyEvidence.profitable_high
#print axioms PolicyEvidence.profitable_high
example : PolicyEvidence.example_cover_stmt := PolicyEvidence.example_cover
#print axioms PolicyEvidence.example_cover
example : PolicyEvidence.example_retained_stmt := PolicyEvidence.example_retained
#print axioms PolicyEvidence.example_retained
example : PolicyEvidence.forced_quarter_stmt := PolicyEvidence.forced_quarter
#print axioms PolicyEvidence.forced_quarter
example : PolicyEvidence.risky_allowed_stmt := PolicyEvidence.risky_allowed
#print axioms PolicyEvidence.risky_allowed
example : PolicyEvidence.licensed_example_stmt := PolicyEvidence.licensed_example
#print axioms PolicyEvidence.licensed_example
example : PolicyEvidence.draw_values_stmt := PolicyEvidence.draw_values
#print axioms PolicyEvidence.draw_values
example : PolicyEvidence.draw_accept_stmt := PolicyEvidence.draw_accept
#print axioms PolicyEvidence.draw_accept
example : PolicyEvidence.actual_error_stmt := PolicyEvidence.actual_error
#print axioms PolicyEvidence.actual_error
example : PolicyEvidence.nonzero_error_stmt := PolicyEvidence.nonzero_error
#print axioms PolicyEvidence.nonzero_error
example : PolicyEvidence.shift_eq_stmt := PolicyEvidence.shift_eq
#print axioms PolicyEvidence.shift_eq
example : PolicyEvidence.prediction_range_stmt := PolicyEvidence.prediction_range
#print axioms PolicyEvidence.prediction_range
example : PolicyEvidence.gap_limit_stmt := PolicyEvidence.gap_limit
#print axioms PolicyEvidence.gap_limit
example : PolicyEvidence.theta_range_stmt := PolicyEvidence.theta_range
#print axioms PolicyEvidence.theta_range
example : PolicyEvidence.selected_shift_stmt := PolicyEvidence.selected_shift
#print axioms PolicyEvidence.selected_shift
example : PolicyEvidence.selected_error_stmt := PolicyEvidence.selected_error
#print axioms PolicyEvidence.selected_error
example : PolicyEvidence.nearby_evaluation_stmt := PolicyEvidence.nearby_evaluation
#print axioms PolicyEvidence.nearby_evaluation
example : PolicyEvidence.small_shift_optimal_stmt := PolicyEvidence.small_shift_optimal
#print axioms PolicyEvidence.small_shift_optimal
example : PolicyEvidence.direction_abs_stmt := PolicyEvidence.direction_abs
#print axioms PolicyEvidence.direction_abs
example : PolicyEvidence.select_direction_stmt := PolicyEvidence.select_direction
#print axioms PolicyEvidence.select_direction
example : PolicyEvidence.signed_discrepancy_stmt := PolicyEvidence.signed_discrepancy
#print axioms PolicyEvidence.signed_discrepancy
example : PolicyEvidence.bump_abs_stmt := PolicyEvidence.bump_abs
#print axioms PolicyEvidence.bump_abs
example : PolicyEvidence.bump_small_stmt := PolicyEvidence.bump_small
#print axioms PolicyEvidence.bump_small
example : PolicyEvidence.score_pos_stmt := PolicyEvidence.score_pos
#print axioms PolicyEvidence.score_pos
example : PolicyEvidence.bump_mean_stmt := PolicyEvidence.bump_mean
#print axioms PolicyEvidence.bump_mean
example : PolicyEvidence.score_mean_stmt := PolicyEvidence.score_mean
#print axioms PolicyEvidence.score_mean
example : PolicyEvidence.reward_score_stmt := PolicyEvidence.reward_score
#print axioms PolicyEvidence.reward_score
example : PolicyEvidence.position_positive_stmt := PolicyEvidence.position_positive
#print axioms PolicyEvidence.position_positive
example : PolicyEvidence.position_sum_stmt := PolicyEvidence.position_sum
#print axioms PolicyEvidence.position_sum
example : PolicyEvidence.signed_bound_stmt := PolicyEvidence.signed_bound
#print axioms PolicyEvidence.signed_bound
example : PolicyEvidence.signed_sound_stmt := PolicyEvidence.signed_sound
#print axioms PolicyEvidence.signed_sound
example : PolicyEvidence.early_test_stmt := PolicyEvidence.early_test
#print axioms PolicyEvidence.early_test
example : PolicyEvidence.log_quadratic_stmt := PolicyEvidence.log_quadratic
#print axioms PolicyEvidence.log_quadratic
example : PolicyEvidence.log_bump_stmt := PolicyEvidence.log_bump
#print axioms PolicyEvidence.log_bump
example : PolicyEvidence.mean_log_bound_stmt := PolicyEvidence.mean_log_bound
#print axioms PolicyEvidence.mean_log_bound
example : PolicyEvidence.pair_sum_stmt := PolicyEvidence.pair_sum
#print axioms PolicyEvidence.pair_sum
example : PolicyEvidence.position_product_stmt := PolicyEvidence.position_product
#print axioms PolicyEvidence.position_product
example : PolicyEvidence.log_position_stmt := PolicyEvidence.log_position
#print axioms PolicyEvidence.log_position
example : PolicyEvidence.position_growth_stmt := PolicyEvidence.position_growth
#print axioms PolicyEvidence.position_growth
example : PolicyEvidence.early_growth_stmt := PolicyEvidence.early_growth
#print axioms PolicyEvidence.early_growth
example : PolicyEvidence.flat_growth_stmt := PolicyEvidence.flat_growth
#print axioms PolicyEvidence.flat_growth
example : PolicyEvidence.signed_rate_stmt := PolicyEvidence.signed_rate
#print axioms PolicyEvidence.signed_rate
example : PolicyEvidence.early_rate_stmt := PolicyEvidence.early_rate
#print axioms PolicyEvidence.early_rate

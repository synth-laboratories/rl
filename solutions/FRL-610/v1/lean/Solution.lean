import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Module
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
# Equal constrained coefficients and unequal regret for two guesses

Actions can be encoded by their mean sign. Observations do not depend
on the guess. Both scores are functions of the complete signal.
All sums over histories keep the hidden coordinate fixed until the
product over time has been formed.
-/

open Finset
namespace Guess
noncomputable section

def E {X : Type} [Fintype X] (p f : X → ℝ) := ∑ x, p x * f x

def Law {X : Type} [Fintype X] (p : X → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ (∑ x, p x) = 1

def identical_stmt : Prop :=
  ∀ {X : Type} [Fintype X] (p : X → ℝ) {f g : X → ℝ},
    (∀ x, f x = g x) → E p f = E p g

theorem identical : identical_stmt := by
  intro X inst p f g h
  rw [funext h]

def constant_stmt : Prop :=
  ∀ {X : Type} [Fintype X] {p : X → ℝ}, Law p → ∀ a : ℝ, E p (fun _ => a) = a

theorem constant : constant_stmt := by
  intro X inst p hp a
  unfold E
  rw [← sum_mul, hp.2, one_mul]

def monotone_cost_stmt : Prop :=
  ∀ {X : Type} [Fintype X] {p : X → ℝ}, Law p → ∀ {f g : X → ℝ},
    (∀ x, f x ≤ g x) → E p f ≤ E p g

theorem monotone_cost : monotone_cost_stmt := by
  intro X inst p hp f g h
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hp.1 x)

def affine_stmt : Prop :=
  ∀ {X : Type} [Fintype X] (p f g : X → ℝ) (a b : ℝ),
    E p (fun i => a * f i + b * g i) = a * E p f + b * E p g

theorem affine : affine_stmt := by
  intro X inst p f g a b
  unfold E
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  ring

def tilt_stmt : Prop :=
  ∀ {X : Type} [Fintype X] (p f g : X → ℝ),
    E (fun i => p i * f i) g = E p (fun i => f i * g i)

theorem tilt : tilt_stmt := by
  intro X inst p f g
  unfold E
  simp only [mul_assoc]

def weighted {I X : Type} [Fintype I] (q : I → ℝ) (P : I → X → ℝ) (x : X) :=
  E q (fun i => P i x)

def integrate_stmt : Prop :=
  ∀ {I X : Type} [Fintype I] [Fintype X] (q : I → ℝ) (P : I → X → ℝ) (g : X → ℝ),
    E (weighted q P) g = E q (fun i => E (P i) g)

theorem integrate : integrate_stmt := by
  intro I X n m q P g
  unfold weighted E
  simp only [sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

def weighted_law_stmt : Prop :=
  ∀ {I X : Type} [Fintype I] [Fintype X] {q : I → ℝ} {P : I → X → ℝ},
    Law q → (∀ i, Law (P i)) → Law (weighted q P)

theorem weighted_law : weighted_law_stmt := by
  intro I X n m q P hq hP
  constructor
  · intro x
    exact sum_nonneg fun i _ => mul_nonneg (hq.1 i) ((hP i).1 x)
  · have h := integrate q P (fun _ => 1)
    have hi : ∀ i, E (P i) (fun _ => 1) = 1 := fun i => constant (hP i) 1
    simp_rw [hi] at h
    have hx := h.trans (constant hq 1)
    simpa only [E, mul_one] using hx

def hist {X : Type} (p : X → ℝ) (t : ℕ) (xs : Fin t → X) := ∏ r, p (xs r)

def factorize_stmt : Prop :=
  ∀ {X : Type} [Fintype X] (p f : X → ℝ) (t : ℕ),
    E (hist p t) (hist f t) = (E p f)^t

theorem factorize : factorize_stmt := by
  intro X n p f t
  unfold E hist
  simp only [← prod_mul_distrib]
  rw [Fintype.sum_pow]

def hist_law_stmt : Prop :=
  ∀ {X : Type} [Fintype X] {p : X → ℝ}, Law p → ∀ t, Law (hist p t)

theorem hist_law : hist_law_stmt := by
  intro X n p hp t
  refine ⟨fun xs => prod_nonneg fun r _ => hp.1 (xs r), ?_⟩
  unfold hist
  rw [← Fintype.sum_pow, hp.2, one_pow]

/-! ## Independent fair signs, with one possible biased coordinate -/

abbrev Key (m : ℕ) := Bool × Fin m
abbrev Word (m : ℕ) := Key m → Bool
abbrev Model (m : ℕ) := Bool × Option (Key m)
abbrev Tag := Option (Bool × Bool)
abbrev Body (m : ℕ) := Word m × Bool × Bool
abbrev Signal (m : ℕ) := Tag × Body m

def sign (b : Bool) : ℝ := if b then 1 else -1

def sign_sq_stmt : Prop := ∀ b, sign b * sign b = 1

theorem sign_sq : sign_sq_stmt := by
  intro b
  cases b <;> norm_num [sign]

def sign_bound_stmt : Prop := ∀ b, -1 ≤ sign b ∧ sign b ≤ 1

theorem sign_bound : sign_bound_stmt := by
  intro b
  cases b <;> norm_num [sign]

def uniform (X : Type) [Fintype X] (_ : X) : ℝ := (Fintype.card X : ℝ)⁻¹

def uniform_law_stmt : Prop := ∀ (X : Type) [Fintype X] [Nonempty X], Law (uniform X)

theorem uniform_law : uniform_law_stmt := by
  intro X inst ne
  have hc : (Fintype.card X : ℝ) ≠ 0 := by positivity
  constructor
  · intro x
    unfold uniform
    positivity
  · unfold uniform
    rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hc]

def flip {m : ℕ} (k : Key m) (x : Word m) : Word m :=
  fun j => if j = k then !(x j) else x j

def flip_involution_stmt : Prop := ∀ {m : ℕ} (k : Key m), Function.Involutive (flip k)

theorem flip_involution : flip_involution_stmt := by
  intro m k x
  funext j
  by_cases h : j = k <;> simp [flip, h]

def bit {m : ℕ} (k : Key m) (x : Word m) := sign (x k)

def odd_sum_stmt : Prop :=
  ∀ {m : ℕ} (k : Key m) (f : Word m → ℝ),
    (∀ x, f (flip k x) = -f x) → E (uniform _) f = 0

theorem odd_sum : odd_sum_stmt := by
  intro m k f h
  let σ : Word m ≃ Word m := ⟨flip k, flip k, flip_involution k, flip_involution k⟩
  have e := Equiv.sum_comp σ f
  change (∑ x, f (flip k x)) = ∑ x, f x at e
  simp_rw [h] at e
  rw [sum_neg_distrib] at e
  have z : (∑ x, f x) = 0 := by linarith
  unfold E uniform
  rw [← mul_sum, z, mul_zero]

def fair_stmt : Prop :=
  ∀ {m : ℕ} (k : Key m), E (uniform _) (bit k) = 0

theorem fair : fair_stmt := by
  intro m k
  apply odd_sum k
  intro x
  cases hx : x k <;> simp [bit, flip, sign, hx]

def orthogonal_stmt : Prop :=
  ∀ {m : ℕ} (k l : Key m),
    E (uniform _) (fun x => bit k x * bit l x) = if k = l then 1 else 0

theorem orthogonal : orthogonal_stmt := by
  intro m k l
  by_cases he : k = l
  · subst l
    rw [if_pos rfl]
    have e : (fun x : Word m => bit k x * bit k x) = fun _ => 1 :=
      funext fun x => sign_sq (x k)
    rw [e, constant (uniform_law _)]
  rw [if_neg he]
  apply odd_sum k
  intro x
  cases hx : x k <;> cases hy : x l <;> simp [bit, flip, Ne.symm he, hx, hy, sign]

def spike {m : ℕ} (k : Key m) (x : Word m) : ℝ := 1 + bit k x / 2

def spike_nn_stmt : Prop := ∀ {m : ℕ} (k : Key m) (x : Word m), 0 ≤ spike k x

theorem spike_nn : spike_nn_stmt := by
  intro m k x
  unfold spike bit
  linarith [(sign_bound (x k)).1]

def linear_stmt : Prop :=
  ∀ {X : Type} [Fintype X] {p : X → ℝ}, Law p →
    ∀ (f : X → ℝ) (a b : ℝ), E p (fun i => a + b * f i) = a + b * E p f

theorem linear : linear_stmt := by
  intro X inst p hp f a b
  have h := affine p (fun _ => 1) f a b
  rw [constant hp] at h
  simpa only [mul_one] using h

def spike_mean_stmt : Prop := ∀ {m : ℕ} (k : Key m), E (uniform _) (spike k) = 1

theorem spike_mean : spike_mean_stmt := by
  intro m k
  have h := linear (uniform_law _) (bit k) 1 (1/2)
  rw [fair] at h
  refine Eq.trans (identical _ (g := fun x => 1 + 1/2 * bit k x) ?_) ?_
  · intro x
    unfold spike
    ring
  · rw [h, mul_zero, add_zero]

def spike_response_stmt : Prop :=
  ∀ {m : ℕ} (k l : Key m),
    E (uniform _) (fun x => spike k x * bit l x) = if k = l then 1/2 else 0

theorem spike_response : spike_response_stmt := by
  intro m k l
  have h := affine (uniform _) (bit l) (fun x => bit k x * bit l x) 1 (1/2)
  rw [fair, orthogonal] at h
  refine Eq.trans ?_ (h.trans ?_)
  · apply identical
    intro x
    unfold spike
    ring
  · split <;> norm_num

def spike_pair_stmt : Prop :=
  ∀ {m : ℕ} (k l : Key m),
    E (uniform _) (fun x => spike k x * spike l x) = if k = l then 5/4 else 1

theorem spike_pair : spike_pair_stmt := by
  intro m k l
  have h := affine (uniform _) (spike k) (fun x => spike k x * bit l x) 1 (1/2)
  rw [spike_mean, spike_response] at h
  refine Eq.trans ?_ (h.trans ?_)
  · apply identical
    intro x
    unfold spike
    ring
  · split <;> norm_num

/-! ## The payload conditional on a tag -/

def coin (b : ℝ) (s : Bool) : ℝ := (1 + b * sign s)/2

def coin_law_stmt : Prop := ∀ b : ℝ, -1 ≤ b → b ≤ 1 → Law (coin b)

theorem coin_law : coin_law_stmt := by
  intro b lo hi
  constructor
  · intro s
    cases s <;> simp [coin, sign] <;> linarith
  · rw [Fintype.sum_bool]
    simp [coin, sign]
    ring

def coin_mean_stmt : Prop := ∀ b, E (coin b) sign = b

theorem coin_mean : coin_mean_stmt := by
  intro b
  unfold E
  rw [Fintype.sum_bool]
  simp [coin, sign]
  ring

def coin_cross_stmt : Prop :=
  ∀ b : ℝ, E (coin 0) (fun y => (1 + b * sign y) * (1 + b * sign y)) = 1 + b^2

theorem coin_cross : coin_cross_stmt := by
  intro b
  unfold E
  rw [Fintype.sum_bool]
  simp [coin, sign]
  ring

def joint {X Y : Type} (p : X → ℝ) (q : Y → ℝ) (z : X × Y) := p z.1 * q z.2

def joint_eval_stmt : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] (p : X → ℝ) (q : Y → ℝ) (f : X × Y → ℝ),
    E (joint p q) f = E p (fun x => E q (fun y => f (x,y)))

theorem joint_eval : joint_eval_stmt := by
  intro X Y i j p q f
  unfold E
  rw [Fintype.sum_prod_type]
  simp only [joint, mul_sum, mul_assoc]

def joint_law_stmt : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] {p : X → ℝ} {q : Y → ℝ},
    Law p → Law q → Law (joint p q)

theorem joint_law : joint_law_stmt := by
  intro X Y i j p q hp hq
  refine ⟨fun z => mul_nonneg (hp.1 z.1) (hq.1 z.2), ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [joint, ← mul_sum, hq.2, mul_one, hp.2]

def independent_stmt : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] (p f : X → ℝ) (q g : Y → ℝ),
    E (joint p q) (fun z => f z.1 * g z.2) = E p f * E q g

theorem independent : independent_stmt := by
  intro X Y i j p f q g
  rw [joint_eval]
  unfold E
  rw [sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro y _
  ring

def first_mean_stmt : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] (p f : X → ℝ) {q : Y → ℝ},
    Law q → E (joint p q) (fun z => f z.1) = E p f

theorem first_mean : first_mean_stmt := by
  intro X Y i j p f q hq
  rw [joint_eval]
  apply identical
  intro x
  exact constant hq (f x)

def second_mean_stmt : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] {p : X → ℝ}, Law p → ∀ (q g : Y → ℝ),
    E (joint p q) (fun z => g z.2) = E q g

theorem second_mean : second_mean_stmt := by
  intro X Y i j p hp q g
  rw [joint_eval]
  exact constant hp (E q g)

def pointed {m : ℕ} (k : Key m) (x : Word m) := uniform _ x * spike k x

def pointed_law_stmt : Prop := ∀ {m : ℕ} (k : Key m), Law (pointed k)

theorem pointed_law : pointed_law_stmt := by
  intro m k
  exact ⟨fun x => mul_nonneg ((uniform_law _).1 x) (spike_nn k x), spike_mean k⟩

def label (u : Bool) : Tag := some (true,u)
def reveal (u : Bool) : Tag := some (false,u)

def shell {m : ℕ} (z : Tag) (p : Body m → ℝ) (o : Signal m) : ℝ :=
  if o.1 = z then p o.2 else 0

def restrict_tag_stmt : Prop :=
  ∀ {m : ℕ} (z : Tag) (p : Body m → ℝ) (f : Signal m → ℝ),
    E (shell z p) f = E p (fun r => f (z,r))

theorem restrict_tag : restrict_tag_stmt := by
  intro m z p f
  unfold E
  rw [Fintype.sum_prod_type, sum_eq_single z]
  · simp [shell]
  · intro t _ ht
    simp [shell, ht]
  · simp

def shell_law_stmt : Prop :=
  ∀ {m : ℕ} (z : Tag) {p : Body m → ℝ}, Law p → Law (shell z p)

theorem shell_law : shell_law_stmt := by
  intro m z p hp
  constructor
  · intro o
    unfold shell
    split
    · exact hp.1 _
    · exact le_rfl
  · have h := (restrict_tag z p (fun _ => 1)).trans (constant hp 1)
    simpa only [E, mul_one] using h

def d : ℝ := 1/64

def Sized (a : ℝ) : Prop := 0 < a ∧ a ≤ 1/128

def bias (a : ℝ) (s : Bool) := 2*a*sign s

def bias_law_stmt : Prop :=
  ∀ {a : ℝ}, Sized a → ∀ s, Law (coin (bias a s)) ∧ Law (coin (bias a s / d))

theorem bias_law : bias_law_stmt := by
  intro a ha s
  obtain ⟨lo, hi⟩ := ha
  constructor
  · apply coin_law <;> cases s <;> norm_num [bias, sign] <;> linarith
  · apply coin_law <;> cases s <;> norm_num [bias, sign, d] <;> linarith

def extra_law_stmt : Prop := ∀ {a : ℝ}, Sized a → Law (coin (2*a))

theorem extra_law : extra_law_stmt := by
  intro a ha
  apply coin_law <;> linarith [ha.1, ha.2]

def base (m : ℕ) (a b : ℝ) : Body m → ℝ :=
  joint (uniform _) (joint (coin b) (coin (2*a)))

def primary {m : ℕ} (a : ℝ) (k : Key m) : Body m → ℝ :=
  joint (pointed k) (joint (coin (bias a k.1)) (coin (2*a)))

def base_law_stmt : Prop :=
  ∀ {m : ℕ} {a b : ℝ}, Sized a → Law (coin b) → Law (base m a b)

theorem base_law : base_law_stmt := by
  intro m a b ha hb
  exact joint_law (uniform_law _) (joint_law hb (extra_law ha))

def blank_law_stmt : Prop := ∀ (m : ℕ) {a : ℝ}, Sized a → Law (base m a 0)

theorem blank_law : blank_law_stmt := by
  intro m a ha
  exact base_law ha (coin_law 0 (by norm_num) (by norm_num))

def primary_law_stmt : Prop :=
  ∀ {m : ℕ} {a : ℝ}, Sized a → ∀ k : Key m, Law (primary a k)

theorem primary_law : primary_law_stmt := by
  intro m a ha k
  exact joint_law (pointed_law k) (joint_law (bias_law ha k.1).1 (extra_law ha))

def aux (m : ℕ) (a : ℝ) (u : Bool) (o : Signal m) :=
  (1-d) * shell none (base m a 0) o + d * shell (reveal u) (base m a (bias a u/d)) o

def data {m : ℕ} (a : ℝ) (i : Model m) : Signal m → ℝ :=
  match i.2 with
  | none => aux m a i.1
  | some k => shell (label i.1) (primary a k)

def aux_eval_stmt : Prop :=
  ∀ {m : ℕ} (a : ℝ) (u : Bool) (f : Signal m → ℝ),
    E (aux m a u) f = (1-d) * E (base m a 0) (fun r => f (none,r)) +
                      d * E (base m a (bias a u/d)) (fun r => f (reveal u,r))

theorem aux_eval : aux_eval_stmt := by
  intro m a u f
  rw [← restrict_tag none (base m a 0) f,
    ← restrict_tag (reveal u) (base m a (bias a u/d)) f]
  unfold E aux
  simp only [add_mul, sum_add_distrib, mul_assoc, mul_sum]

def data_law_stmt : Prop :=
  ∀ {m : ℕ} {a : ℝ}, Sized a → ∀ i : Model m, Law (data a i)

theorem data_law : data_law_stmt := by
  intro m a ha i
  obtain ⟨u, mark⟩ := i
  cases mark
  · change Law (aux m a u)
    have h₀ := blank_law m ha
    have h₁ : Law (base m a (bias a u/d)) := base_law ha (bias_law ha u).2
    constructor
    · intro o
      exact add_nonneg (mul_nonneg (by norm_num [d]) ((shell_law none h₀).1 o))
        (mul_nonneg (by norm_num [d]) ((shell_law (reveal u) h₁).1 o))
    · have h := aux_eval (m := m) a u (fun _ => 1)
      rw [constant h₀, constant h₁] at h
      simp only [E, mul_one] at h
      exact h.trans (by ring)
  · rename_i k
    exact shell_law (label u) (primary_law ha k)

def tagMass {m : ℕ} (p : Signal m → ℝ) (z : Tag) :=
  E p (fun o => if o.1 = z then 1 else 0)

def primary_tag_stmt : Prop :=
  ∀ {m : ℕ} {a : ℝ}, Sized a → ∀ (u : Bool) (k : Key m) (z : Tag),
    tagMass (data a (u,some k)) z = if label u = z then 1 else 0

theorem primary_tag : primary_tag_stmt := by
  intro m a ha u k z
  change E (shell (label u) (primary a k)) _ = _
  rw [restrict_tag]
  exact constant (primary_law ha k) (if label u = z then 1 else 0)

def aux_tag_stmt : Prop :=
  ∀ {m : ℕ} {a : ℝ}, Sized a → ∀ (u : Bool) (z : Tag),
    tagMass (aux m a u) z =
      (1-d) * (if none = z then 1 else 0) + d * (if reveal u = z then 1 else 0)

theorem aux_tag : aux_tag_stmt := by
  intro m a ha u z
  unfold tagMass
  rw [aux_eval]
  change (1-d) * E _ (fun _ : Body m => if (none : Tag) = z then 1 else 0) +
    d * E _ (fun _ : Body m => if reveal u = z then 1 else 0) = _
  rw [constant (blank_law m ha), constant (base_law ha (bias_law ha u).2)]

/-! ## Two readings of exactly the same observation -/

def target {m : ℕ} (hard : Bool) (i : Model m) : Bool :=
  match i.2 with
  | none => i.1
  | some k => if hard then k.1 else i.1

def score {m : ℕ} (hard : Bool) (o : Signal m) : ℝ :=
  match o.1 with
  | some (true,u) => if hard then sign o.2.2.1 else sign u * sign o.2.2.2
  | _ => sign o.2.2.1

def pay {m : ℕ} (hard choice : Bool) (o : Signal m) :=
  (1 + sign choice * score hard o)/2

def binary_pay_stmt : Prop :=
  ∀ {m : ℕ} (hard choice : Bool) (o : Signal m),
    pay hard choice o = 0 ∨ pay hard choice o = 1

theorem binary_pay : binary_pay_stmt := by
  intro m hard choice o
  have hs : score hard o = 1 ∨ score hard o = -1 := by
    have sy : sign o.2.2.1 = 1 ∨ sign o.2.2.1 = -1 := by
      unfold sign
      split <;> simp
    have sw : sign o.2.2.2 = 1 ∨ sign o.2.2.2 = -1 := by
      unfold sign
      split <;> simp
    unfold score
    split
    · rename_i u _
      cases hard
      · cases u <;> rcases sw with h | h <;> norm_num [h, sign]
      · exact sy
    · exact sy
  unfold pay
  rcases hs with h | h <;> rw [h] <;> cases choice <;> norm_num [sign]

def base_Y_stmt : Prop :=
  ∀ {m : ℕ} {a : ℝ}, Sized a → ∀ b : ℝ,
    E (base m a b) (fun r => sign r.2.1) = b

theorem base_Y : base_Y_stmt := by
  intro m a ha b
  exact (second_mean (uniform_law (Word m)) _ (fun z : Bool × Bool => sign z.1)).trans
    ((first_mean _ sign (extra_law ha)).trans (coin_mean _))

def score_aux_stmt : Prop :=
  ∀ {m : ℕ} {a : ℝ}, Sized a → ∀ (hard u : Bool),
    E (aux m a u) (score hard) = bias a u

theorem score_aux : score_aux_stmt := by
  intro m a ha hard u
  rw [aux_eval]
  change (1-d) * E _ (fun r : Body m => sign r.2.1) +
    d * E _ (fun r : Body m => sign r.2.1) = _
  rw [base_Y ha, base_Y ha]
  unfold d
  ring

def score_regular_stmt : Prop :=
  ∀ {m : ℕ} {a : ℝ}, Sized a → ∀ (hard u : Bool) (k : Key m),
    E (shell (label u) (primary a k)) (score hard) = bias a (if hard then k.1 else u)

theorem score_regular : score_regular_stmt := by
  intro m a ha hard u k
  rw [restrict_tag]
  cases hard
  · change E (primary a k) (fun r => sign u * sign r.2.2) = bias a u
    have e : E (primary a k) (fun r => sign r.2.2) = 2*a :=
      (second_mean (pointed_law k) _ (fun z : Bool × Bool => sign z.2)).trans
        ((second_mean (bias_law ha k.1).1 _ sign).trans (coin_mean _))
    have h := linear (primary_law ha k) (fun r => sign r.2.2) 0 (sign u)
    rw [e] at h
    simpa only [zero_add, bias, mul_comm (sign u)] using h
  · change E (primary a k) (fun r => sign r.2.1) = bias a k.1
    exact (second_mean (pointed_law k) _ (fun z : Bool × Bool => sign z.1)).trans
      ((first_mean _ sign (extra_law ha)).trans (coin_mean _))

def expected_score_stmt : Prop :=
  ∀ {m : ℕ} {a : ℝ}, Sized a → ∀ (hard : Bool) (i : Model m),
    E (data a i) (score hard) = bias a (target hard i)

theorem expected_score : expected_score_stmt := by
  intro m a ha hard i
  obtain ⟨u, mark⟩ := i
  cases mark
  · exact score_aux ha hard u
  · rename_i k
    exact score_regular ha hard u k

def payment_mean_stmt : Prop :=
  ∀ {m : ℕ} {a : ℝ}, Sized a → ∀ (hard z : Bool) (i : Model m),
    E (data a i) (pay hard z) = 1/2 + a * sign z * sign (target hard i)

theorem payment_mean : payment_mean_stmt := by
  intro m a ha hard z i
  have h := linear (data_law ha i) (score hard) (1/2) (sign z/2)
  rw [expected_score ha] at h
  refine Eq.trans ?_ (h.trans ?_)
  · apply identical
    intro o
    unfold pay
    ring
  · unfold bias
    ring

def swap {m : ℕ} (i : Model m) : Model m :=
  match i.2 with
  | none => i
  | some k => (k.1, some (i.1,k.2))

def same_rows_stmt : Prop :=
  ∀ {m : ℕ} {a : ℝ}, Sized a →
    Function.Involutive (swap (m := m)) ∧
    ∀ (i : Model m) (z : Bool),
      E (data a (swap i)) (pay false z) = E (data a i) (pay true z)

theorem same_rows : same_rows_stmt := by
  intro m a ha
  constructor
  · rintro ⟨u, mark⟩
    cases mark <;> rfl
  · intro i z
    rw [payment_mean ha, payment_mean ha]
    obtain ⟨u, mark⟩ := i
    cases mark <;> rfl

/-! ## A rule using the first nonblank hint -/

abbrev Rule (m : ℕ) := (t : ℕ) → (Fin t → Signal m) → ℝ

def Valid {m : ℕ} (f : Rule m) : Prop := ∀ t xs, -1 ≤ f t xs ∧ f t xs ≤ 1

def risk {m : ℕ} (hard : Bool) (a : ℝ) (f : Rule m) (i : Model m) (t : ℕ) :=
  a * (1 - sign (target hard i) * E (hist (data a i) t) (f t))

def total {m : ℕ} (hard : Bool) (a : ℝ) (f : Rule m) (i : Model m) (T : ℕ) :=
  ∑ t ∈ range T, risk hard a f i t

def hint (z : Tag) : Option Bool := z.map Prod.snd

def miss {m : ℕ} (b : Bool) (o : Signal m) : ℝ := if hint o.1 = some b then 0 else 1

def guess (m : ℕ) : Rule m :=
  fun t xs => hist (miss false) t xs - hist (miss true) t xs

def miss_range_stmt : Prop :=
  ∀ {m : ℕ} (t : ℕ) (xs : Fin t → Signal m) (b : Bool),
    0 ≤ hist (miss b) t xs ∧ hist (miss b) t xs ≤ 1

theorem miss_range : miss_range_stmt := by
  intro m t xs b
  have hn : ∀ j, 0 ≤ miss b (xs j) := by
    intro j
    unfold miss
    split <;> norm_num
  constructor
  · exact prod_nonneg fun j _ => hn j
  · unfold hist
    apply prod_le_one (fun j _ => hn j)
    intro j _
    unfold miss
    split <;> norm_num

def valid_guess_stmt : Prop := ∀ m, Valid (guess m)

theorem valid_guess : valid_guess_stmt := by
  intro m t xs
  have h := miss_range t xs false
  have g := miss_range t xs true
  unfold guess
  constructor <;> linarith

def absent_stmt : Prop :=
  ∀ {m : ℕ} {a : ℝ}, Sized a → ∀ (i : Model m) (b : Bool),
    E (data a i) (miss b) =
      if i.1 = b then (if i.2 = none then 1-d else 0) else 1

theorem absent : absent_stmt := by
  intro m a ha i b
  obtain ⟨u, mark⟩ := i
  cases mark
  · have h₀ := blank_law m ha
    have h₁ : Law (base m a (bias a u/d)) := base_law ha (bias_law ha u).2
    change E (aux m a u) (miss b) = _
    rw [aux_eval]
    have e₀ : E (base m a 0) (fun r => miss b (none,r)) = 1 := by
      simpa [miss, hint] using constant h₀ 1
    have e₁ : E (base m a (bias a u/d)) (fun r => miss b (reveal u,r)) =
        if u = b then 0 else 1 := by
      simpa [miss, hint, reveal] using constant h₁ (if u = b then 0 else 1)
    rw [e₀, e₁]
    by_cases he : u = b <;> simp [he]
  · rename_i k
    change E (shell (label u) (primary a k)) (miss b) = _
    rw [restrict_tag]
    by_cases he : u = b
    · subst b
      simpa [miss, hint, label] using constant (primary_law ha k) 0
    · simpa [miss, hint, label, he] using constant (primary_law ha k) 1

def guess_mean_stmt : Prop :=
  ∀ {m : ℕ} {a : ℝ}, Sized a → ∀ (i : Model m) (t : ℕ),
    E (hist (data a i) t) (guess m t) =
      (E (data a i) (miss false))^t - (E (data a i) (miss true))^t

theorem guess_mean : guess_mean_stmt := by
  intro m a _ i t
  rw [← factorize, ← factorize]
  unfold E guess
  simp only [mul_sub, sum_sub_distrib]

def easy_round_stmt : Prop :=
  ∀ {m : ℕ} {a : ℝ}, Sized a → ∀ (i : Model m) (t : ℕ),
    risk false a (guess m) i t = a * (if i.2 = none then 1-d else 0)^t

theorem easy_round : easy_round_stmt := by
  intro m a ha i t
  unfold risk
  rw [guess_mean ha, absent ha, absent ha]
  obtain ⟨u, mark⟩ := i
  cases mark <;> cases u <;> simp [target, sign]

def easy_total_stmt : Prop :=
  ∀ {m : ℕ} {a : ℝ}, Sized a → ∀ (T : ℕ) (i : Model m),
    total false a (guess m) i T ≤ 64*a

theorem easy_total : easy_total_stmt := by
  intro m a ha T i
  have h : ∀ n : ℕ, total false a (guess m) i n ≤ 64*a*(1-(1-d)^n) := by
    intro n
    induction n with
    | zero => simp [total]
    | succ n ih =>
      have hbase : (if i.2 = none then 1-d else (0:ℝ)) ≤ 1-d := by
        split <;> norm_num [d]
      have hn : 0 ≤ (if i.2 = none then 1-d else (0:ℝ)) := by
        split <;> norm_num [d]
      unfold total at *
      rw [sum_range_succ, easy_round ha, pow_succ]
      have e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hbase n) ha.1.le
      unfold d at *
      linarith only [ih, e]
  have hz : 0 ≤ 64*a*(1-d)^T :=
    mul_nonneg (by linarith [ha.1]) (pow_nonneg (by norm_num [d]) _)
  linarith [h T]

/-! ## Second moment in a fixed main block -/

def reference (m : ℕ) (a : ℝ) := shell (label true) (base m a 0)

def ref_law_stmt : Prop :=
  ∀ (m : ℕ) {a : ℝ}, Sized a → Law (reference m a)

theorem ref_law : ref_law_stmt := by
  intro m a ha
  exact shell_law _ (blank_law m ha)

def mark {m : ℕ} (a : ℝ) (k : Key m) (o : Signal m) :=
  spike k o.2.1 * (1 + bias a k.1 * sign o.2.2.1)

def mark_density_stmt : Prop :=
  ∀ {m : ℕ} (a : ℝ) (k : Key m) (o : Signal m),
    data a (true,some k) o = reference m a o * mark a k o

theorem mark_density : mark_density_stmt := by
  intro m a k o
  change shell (label true) (primary a k) o = _
  unfold reference shell mark
  split
  · unfold primary base joint pointed coin
    ring
  · rw [zero_mul]

def mark_cross_stmt : Prop :=
  ∀ {m : ℕ} {a : ℝ}, Sized a → ∀ (v : Bool) (i j : Fin m),
    E (reference m a) (fun o => mark a (v,i) o * mark a (v,j) o) =
      (1+4*a^2) * (if i = j then 5/4 else 1)

theorem mark_cross : mark_cross_stmt := by
  intro m a ha v i j
  unfold reference
  rw [restrict_tag]
  let f : Word m → ℝ := fun x => spike (v,i) x * spike (v,j) x
  let g : Bool → ℝ := fun y => (1 + bias a v * sign y) * (1 + bias a v * sign y)
  let h : Bool × Bool → ℝ := fun z => g z.1
  have hf : E (uniform _) f = if i = j then 5/4 else 1 := by
    simpa [f] using spike_pair (v,i) (v,j)
  have hg : E (joint (coin 0) (coin (2*a))) h = 1+4*a^2 := by
    have e : (bias a v)^2 = 4*a^2 := by
      cases v <;> norm_num [bias, sign] <;> ring
    exact (first_mean _ g (extra_law ha)).trans
      ((coin_cross (bias a v)).trans (by rw [e]))
  calc
    _ = E (base m a 0) (fun z => f z.1 * h z.2) := by
      apply identical
      intro z
      simp only [mark, f, g, h]
      ring
    _ = _ := by
      unfold base
      rw [independent, hf, hg, mul_comm]

def product_density_stmt : Prop :=
  ∀ {m : ℕ} (a : ℝ) (k : Key m) (t : ℕ) (f : (Fin t → Signal m) → ℝ),
    E (hist (data a (true, some k)) t) f =
      E (hist (reference m a) t) (fun xs => hist (mark a k) t xs * f xs)

theorem product_density : product_density_stmt := by
  intro m a k t f
  have e : hist (data a (true,some k)) t =
      fun xs => hist (reference m a) t xs * hist (mark a k) t xs := by
    funext xs
    unfold hist
    simp_rw [fun o : Signal m => mark_density a k o]
    rw [prod_mul_distrib]
  rw [e, tilt]

def density_unit_stmt : Prop :=
  ∀ {m : ℕ} {a : ℝ}, Sized a → ∀ (k : Key m) (t : ℕ),
    E (hist (reference m a) t) (hist (mark a k) t) = 1

theorem density_unit : density_unit_stmt := by
  intro m a ha k t
  have h := product_density a k t (fun _ => 1)
  rw [constant (hist_law (data_law ha _) _)] at h
  simpa only [mul_one] using h.symm

def product_cross_stmt : Prop :=
  ∀ {m : ℕ} {a : ℝ}, Sized a → ∀ (t : ℕ) (v : Bool) (i j : Fin m),
    E (hist (reference m a) t)
      (fun xs => hist (mark a (v,i)) t xs * hist (mark a (v,j)) t xs) =
      (1 + 4*a^2)^t * (if i = j then (5/4)^t else 1)

theorem product_cross : product_cross_stmt := by
  intro m a ha t v i j
  have h := factorize (reference m a)
    (fun o => mark a (v,i) o * mark a (v,j) o) t
  rw [mark_cross ha, mul_pow] at h
  have e : ((if i = j then (5:ℝ)/4 else 1)^t) =
      if i = j then (5/4)^t else 1 := by split <;> simp
  rw [e] at h
  have hh : (fun xs => hist (mark a (v,i)) t xs * hist (mark a (v,j)) t xs) =
      hist (fun o => mark a (v,i) o * mark a (v,j) o) t := by
    funext xs
    unfold hist
    rw [prod_mul_distrib]
  rw [hh]
  exact h

def mixture {m : ℕ} (a : ℝ) (v : Bool) (t : ℕ) :=
  weighted (uniform (Fin m)) (fun i => hist (mark a (v,i)) t)

def mixture_mean_stmt : Prop :=
  ∀ {m : ℕ} [NeZero m] {a : ℝ}, Sized a → ∀ v t,
    E (hist (reference m a) t) (mixture a v t) = 1

theorem mixture_mean : mixture_mean_stmt := by
  intro m hm a ha v t
  have h := integrate (uniform (Fin m)) (fun i => hist (mark a (v,i)) t)
    (hist (reference m a) t)
  have hi : ∀ i : Fin m, E (hist (mark a (v,i)) t) (hist (reference m a) t) = 1 := by
    intro i
    have e := density_unit ha (v,i) t
    unfold E at e ⊢
    exact (sum_congr rfl (fun _ _ => mul_comm _ _)).trans e
  simp_rw [hi] at h
  rw [constant (uniform_law _)] at h
  unfold E at h ⊢
  exact (sum_congr rfl (fun _ _ => mul_comm _ _)).trans h

def average_weights_stmt : Prop :=
  ∀ {I X : Type} [Fintype I] [Fintype X] (p : X → ℝ) (q : I → ℝ) (D : I → X → ℝ)
    (f : X → ℝ), E p (fun x => weighted q D x * f x) =
      E q (fun i => E p (fun x => D i x * f x))

theorem average_weights : average_weights_stmt := by
  intro I X s t p q D f
  unfold weighted E
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro x _
  ring

def mixture_power_stmt : Prop :=
  ∀ {m : ℕ} [NeZero m] {a : ℝ}, Sized a → ∀ (t : ℕ) (v : Bool),
    E (hist (reference m a) t) (fun xs => (mixture a v t xs)^2) =
      (1 + 4*a^2)^t * (1 + ((5/4)^t - 1)/(m:ℝ))

theorem mixture_power : mixture_power_stmt := by
  intro m hm a ha t v
  let p := hist (reference m a) t
  let q := uniform (Fin m)
  let D : Fin m → (Fin t → Signal m) → ℝ := fun i => hist (mark a (v,i)) t
  let c := (1+4*a^2)^t
  let B := ((5:ℝ)/4)^t
  have hq := uniform_law (Fin m)
  have hrow : ∀ i : Fin m, E p (fun x => D i x * weighted q D x) =
      c * (1 + (B-1)/(m:ℝ)) := by
    intro i
    rw [show (fun x => D i x * weighted q D x) = fun x => weighted q D x * D i x
      from funext fun _ => mul_comm _ _, average_weights]
    have hinner : ∀ j, E p (fun x => D j x * D i x) =
        c + (if j=i then c*(B-1) else 0) := by
      intro j
      have h := product_cross ha t v j i
      change E p (fun x => D j x * D i x) = c * (if j=i then B else 1) at h
      rw [h]
      split <;> ring
    simp_rw [hinner]
    unfold E
    simp only [mul_add, sum_add_distrib, ← sum_mul, mul_ite, mul_zero,
      sum_ite_eq', mem_univ, if_true]
    change ((∑ j, uniform (Fin m) j)*c + q i * (c*(B-1))) = _
    rw [hq.2]
    unfold q uniform
    rw [Fintype.card_fin]
    ring
  change E p (fun x => (weighted q D x)^2) = _
  have e : (fun x => (weighted q D x)^2) = fun x => weighted q D x * weighted q D x := by
    funext x
    exact sq _
  rw [e, average_weights]
  simp_rw [hrow]
  exact constant hq _

def growth_stmt : Prop :=
  ∀ (t : ℕ) (x : ℝ), 0 ≤ x → (1+x)^t * (1-(t:ℝ)*x) ≤ 1

theorem growth : growth_stmt := by
  intro t x hx
  induction t with
  | zero => norm_num
  | succ t ih =>
    rw [pow_succ, Nat.cast_succ, mul_assoc]
    apply le_trans _ ih
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [mul_nonneg (show 0 ≤ (t:ℝ) by positivity) (sq_nonneg x)]

def Regime (m T : ℕ) (a : ℝ) : Prop :=
  Sized a ∧ 4*(T:ℝ)*a^2 ≤ 1/16 ∧ 32*((5:ℝ)/4)^T ≤ m

def moment_bound_stmt : Prop :=
  ∀ {m T : ℕ} [NeZero m] {a : ℝ}, Regime m T a → ∀ t, t ≤ T → ∀ v,
    E (hist (reference m a) t) (fun xs => (mixture a v t xs)^2) ≤ 11/10

theorem moment_bound : moment_bound_stmt := by
  intro m T hm a hr t ht v
  obtain ⟨ha, hsmall, hbig⟩ := hr
  have h : (t:ℝ) ≤ T := by exact_mod_cast ht
  have hm' : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hx : (t:ℝ) * (4*a^2) ≤ 1/16 := by
    nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg a)]
  have hpow : (1+4*a^2)^t ≤ 16/15 := by
    have g := growth t (4*a^2) (by positivity)
    have e := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (1+4*a^2)^t)
    linarith
  have hfac : 1+(((5:ℝ)/4)^t-1)/m ≤ 33/32 := by
    have h₀ : ((5:ℝ)/4)^t ≤ (5/4)^T := pow_le_pow_right₀ (by norm_num) ht
    have h₁ : (((5:ℝ)/4)^t-1)/m ≤ 1/32 := (div_le_iff₀ hm').2 (by linarith)
    linarith
  rw [mixture_power ha]
  exact (mul_le_mul_of_nonneg_left hfac (by positivity : 0 ≤ (1+4*a^2)^t)).trans
    (by linarith)

def close_test_stmt : Prop :=
  ∀ {X : Type} [Fintype X] {p : X → ℝ}, Law p →
    ∀ (L f : X → ℝ), E p L = 1 → E p (fun x => (L x)^2) ≤ 11/10 →
    (∀ x, -1 ≤ f x ∧ f x ≤ 1) →
    E p (fun x => L x * f x) ≤ E p f + 1/2

theorem close_test : close_test_stmt := by
  intro X inst p hp L f hu h₂ hf
  let R : X → ℝ := fun x => -2 * L x + 1 * (5/4)
  let S : X → ℝ := fun x => 1 * (L x)^2 + 1 * R x
  have hR : E p R = -2*1 + 1*(5/4) := by
    unfold R
    rw [affine p L (fun _ => 5/4), hu, constant hp]
  have hS : E p S ≤ 1/2 := by
    unfold S
    rw [affine, hR]
    linarith
  have top : E p (fun x => 1 * f x + 1 * S x) ≤ E p f + 1/2 := by
    rw [affine]
    linarith
  refine le_trans (monotone_cost hp ?_) top
  intro x
  have h1 : (f x)^2 ≤ 1 := by
    nlinarith [(hf x).1, (hf x).2]
  unfold S R
  nlinarith [sq_nonneg (L x - 1 - f x/2)]

def decision_mean {m : ℕ} (a : ℝ) (v : Bool) (t : ℕ) (f : Rule m) :=
  E (uniform (Fin m)) (fun i => E (hist (data a (true,some (v,i))) t) (f t))

def mixture_decision_stmt : Prop :=
  ∀ {m : ℕ} (a : ℝ) (v : Bool) (t : ℕ) (f : Rule m),
    decision_mean a v t f =
      E (hist (reference m a) t) (fun xs => mixture a v t xs * f t xs)

theorem mixture_decision : mixture_decision_stmt := by
  intro m a v t f
  unfold decision_mean mixture
  rw [average_weights]
  apply identical
  intro i
  exact product_density _ _ _ _

def mean_close_stmt : Prop :=
  ∀ {m T : ℕ} [NeZero m] {a : ℝ}, Regime m T a →
    ∀ (f : Rule m), Valid f → ∀ t, t ≤ T → ∀ v,
    let b := E (hist (reference m a) t) (f t)
    b - 1/2 ≤ decision_mean a v t f ∧ decision_mean a v t f ≤ b + 1/2

theorem mean_close : mean_close_stmt := by
  intro m T hm a hr f hf t ht v
  have hp := hist_law (ref_law m hr.1) t
  have h := close_test hp (mixture a v t) (f t)
    (mixture_mean hr.1 _ _) (moment_bound hr t ht v) (hf t)
  have l := close_test hp (mixture a v t) (fun x => -f t x)
    (mixture_mean hr.1 _ _) (moment_bound hr t ht v)
    (fun x => by constructor <;> linarith [(hf t x).1, (hf t x).2])
  dsimp only
  rw [mixture_decision]
  refine ⟨?_, h⟩
  unfold E at l ⊢
  simp only [mul_neg, sum_neg_distrib] at l
  linarith

def mean_risk_stmt : Prop :=
  ∀ {m : ℕ} [NeZero m] (a : ℝ) (v : Bool) (t : ℕ) (f : Rule m),
    E (uniform (Fin m)) (fun i => risk true a f (true, some (v,i)) t) =
      a*(1-sign v * decision_mean a v t f)

theorem mean_risk : mean_risk_stmt := by
  intro m hm a v t f
  have h := linear (uniform_law (Fin m))
    (fun i => E (hist (data a (true,some (v,i))) t) (f t)) a (-a*sign v)
  refine Eq.trans ?_ (h.trans ?_)
  · apply identical
    intro i
    change a * (1 - sign v * E (hist (data a (true,some (v,i))) t) (f t)) = _
    ring
  · unfold decision_mean
    ring

def average_round_stmt : Prop :=
  ∀ {m T : ℕ} [NeZero m] {a : ℝ}, Regime m T a →
    ∀ (f : Rule m), Valid f → ∀ t, t ≤ T →
    a ≤ E (uniform (Fin m)) (fun i => risk true a f (true, some (true,i)) t) +
        E (uniform (Fin m)) (fun i => risk true a f (true, some (false,i)) t)

theorem average_round : average_round_stmt := by
  intro m T hm a hr f hf t ht
  have h := (mean_close hr f hf t ht true).2
  have l := (mean_close hr f hf t ht false).1
  have bound : decision_mean a true t f - decision_mean a false t f ≤ 1 := by linarith
  rw [mean_risk, mean_risk]
  norm_num [sign]
  linarith [mul_le_mul_of_nonneg_left bound hr.1.1.le]

def time_sum_stmt : Prop :=
  ∀ {m : ℕ} (a : ℝ) (f : Rule m) (v : Bool) (T : ℕ),
    (∑ t ∈ range T, E (uniform (Fin m)) (fun i => risk true a f (true,some (v,i)) t)) =
      E (uniform (Fin m)) (fun i => total true a f (true,some (v,i)) T)

theorem time_sum : time_sum_stmt := by
  intro m a f v T
  unfold E total
  simp only [mul_sum]
  rw [sum_comm]

def hard_total_stmt : Prop :=
  ∀ {m T : ℕ} [NeZero m] {a : ℝ}, Regime m T a →
    ∀ (f : Rule m), Valid f → ∃ i, a * T / 2 ≤ total true a f i T

theorem hard_total : hard_total_stmt := by
  intro m T hm a hr f hf
  have h := sum_le_sum (s := range T)
    (fun t ht => average_round hr f hf t (mem_range.mp ht).le)
  rw [sum_const, card_range, nsmul_eq_mul, sum_add_distrib, time_sum, time_sum] at h
  by_contra! hn
  have avg : ∀ v, E (uniform (Fin m)) (fun i => total true a f (true,some (v,i)) T)
      < a * T / 2 := by
    intro v
    refine lt_of_lt_of_eq ?_ (constant (uniform_law (Fin m)) (a * T / 2))
    unfold E
    apply sum_lt_sum_of_nonempty univ_nonempty
    intro i _
    have hpos : 0 < uniform (Fin m) i := by
      unfold uniform
      positivity
    exact mul_lt_mul_of_pos_left (hn _) hpos
  linarith [avg true, avg false]

def example_regime_stmt : Prop :=
  ∀ T : ℕ, 0 < T → Regime (32*2^T) T (1/(128*Real.sqrt T))

theorem example_regime : example_regime_stmt := by
  intro T ht
  have ht' : (1:ℝ) ≤ T := by exact_mod_cast ht
  have hs : 0 < Real.sqrt T := by positivity
  have hs' : 1 ≤ Real.sqrt T := by
    nlinarith [Real.sq_sqrt (show 0 ≤ (T:ℝ) by positivity)]
  refine ⟨⟨by positivity, ?_⟩, ?_, ?_⟩
  · apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
    linarith
  · rw [div_pow, ← mul_div_assoc, mul_pow, Real.sq_sqrt (by positivity)]
    apply (div_le_iff₀ (by positivity)).2
    linarith
  · push_cast
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) T)
      (by norm_num)

/-! ## Squared Hellinger distance, without a factor of one half -/

def H2 {X : Type} [Fintype X] (p q : X → ℝ) : ℝ :=
  ∑ x, (Real.sqrt (p x) - Real.sqrt (q x))^2

def threshold : ℝ := d * (2-Real.sqrt 2)

def threshold_range_stmt : Prop := 0 < threshold ∧ threshold < 1/64

theorem threshold_range : threshold_range_stmt := by
  unfold threshold_range_stmt threshold d
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hn := Real.sqrt_nonneg 2
  constructor <;> nlinarith

def local_shift_stmt : Prop :=
  ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → -1 ≤ z → z ≤ 1 →
    x*z - y*z ≤ 8 * (Real.sqrt x - Real.sqrt y)^2 + (x+y)/16

theorem local_shift : local_shift_stmt := by
  intro x y z hx hy hz htop
  have ea := Real.sq_sqrt hx
  have eb := Real.sq_sqrt hy
  have u : x-y ≤ 8 * (Real.sqrt x - Real.sqrt y)^2 + (x+y)/16 := by
    nlinarith [sq_nonneg (16*(Real.sqrt x - Real.sqrt y) - (Real.sqrt x + Real.sqrt y)),
      sq_nonneg (Real.sqrt x - Real.sqrt y)]
  have v : y-x ≤ 8 * (Real.sqrt x - Real.sqrt y)^2 + (x+y)/16 := by
    nlinarith [sq_nonneg (16*(Real.sqrt x - Real.sqrt y) + (Real.sqrt x + Real.sqrt y)),
      sq_nonneg (Real.sqrt x - Real.sqrt y)]
  rcases le_total x y with h | h
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1 + z by linarith)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr htop)]

def separation_stmt : Prop :=
  ∀ {X : Type} [Fintype X] {p q : X → ℝ}, Law p → Law q →
    ∀ (f : X → ℝ), (∀ x, -1 ≤ f x ∧ f x ≤ 1) →
    E q f + 1/4 ≤ E p f → threshold ≤ H2 p q

theorem separation : separation_stmt := by
  intro X inst p q hp hq f hf hgap
  have h := sum_le_sum (s := univ) (fun x _ =>
    local_shift (p x) (q x) (f x) (hp.1 x) (hq.1 x) (hf x).1 (hf x).2)
  have hd : ∀ x, (p x + q x)/16 = (p x + q x) * (16:ℝ)⁻¹ :=
    fun _ => div_eq_mul_inv _ _
  simp_rw [hd] at h
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul,
    sum_add_distrib, hp.2, hq.2] at h
  unfold E at hgap
  unfold H2
  linarith [threshold_range.2]

def bar {m : ℕ} (q : Model m → ℝ) (hard : Bool) :=
  E q (fun i => sign (target hard i))

def sameTarget {m : ℕ} (hard s : Bool) (i : Model m) : ℝ :=
  if target hard i = s then 1 else 0

def mass_formula_stmt : Prop :=
  ∀ {m : ℕ} {q : Model m → ℝ}, Law q → ∀ hard s,
    E q (sameTarget hard s) = 1/2 + sign s/2 * bar q hard

theorem mass_formula : mass_formula_stmt := by
  intro m q hq hard s
  refine Eq.trans ?_ (linear hq (fun i => sign (target hard i)) (1/2) (sign s/2))
  apply identical
  intro i
  cases h : target hard i <;> cases s <;> norm_num [sameTarget, h, sign]

def weak_mass_stmt : Prop :=
  ∀ {m : ℕ} {q : Model m → ℝ}, Law q → ∀ hard s,
    sign s * bar q hard ≤ 0 → E q (sameTarget hard s) ≤ 1/2

theorem weak_mass : weak_mass_stmt := by
  intro m q hq hard s h
  rw [mass_formula hq]
  linarith

def u_test {m : ℕ} (u : Bool) (o : Signal m) : ℝ := if o.1 = label u then 1 else 0

def tag_control_stmt : Prop :=
  ∀ {m : ℕ} {a : ℝ}, Sized a → ∀ (u : Bool) (i : Model m),
    E (data a i) (u_test u) ≤ sameTarget false u i

theorem tag_control : tag_control_stmt := by
  intro m a ha u i
  obtain ⟨v, mark⟩ := i
  cases mark
  · change tagMass (aux m a v) (label u) ≤ _
    rw [aux_tag ha]
    rw [if_neg (show (none : Tag) ≠ label u by simp [label]),
      if_neg (show reveal v ≠ label u by simp [reveal, label])]
    unfold sameTarget
    split <;> norm_num
  · rename_i k
    change tagMass (data a (v,some k)) (label u) ≤ _
    rw [primary_tag ha]
    simp [sameTarget, target, label]

def main_easy_stmt : Prop :=
  ∀ {m : ℕ} {a : ℝ}, Sized a → ∀ {q : Model m → ℝ}, Law q →
    ∀ u k, sign u * bar q false ≤ 0 →
    threshold ≤ H2 (data a (u,some k)) (weighted q (data a))

theorem main_easy : main_easy_stmt := by
  intro m a ha q hq u k h
  apply separation (data_law ha _) (weighted_law hq (data_law ha)) (u_test u)
  · intro x
    unfold u_test
    split <;> norm_num
  · rw [integrate]
    have ht := monotone_cost hq (tag_control ha u)
    have he : E (data a (u,some k)) (u_test u) = 1 := by
      change tagMass (data a (u,some k)) (label u) = 1
      rw [primary_tag ha, if_pos rfl]
    linarith [weak_mass hq false u h]

def v_test {m : ℕ} (k : Key m) (o : Signal m) := bit k o.2.1

def v_aux_stmt : Prop :=
  ∀ {m : ℕ} {a : ℝ}, Sized a → ∀ u (k : Key m), E (aux m a u) (v_test k) = 0

theorem v_aux : v_aux_stmt := by
  intro m a ha u k
  have zero_word : ∀ b, Law (coin b) →
      E (base m a b) (fun r => bit k r.1) = 0 := by
    intro b hb
    exact (first_mean (uniform _) (bit k) (joint_law hb (extra_law ha))).trans (fair k)
  rw [aux_eval]
  unfold v_test
  rw [zero_word 0 (coin_law 0 (by norm_num) (by norm_num)),
    zero_word _ (bias_law ha u).2]
  ring

def v_primary_stmt : Prop :=
  ∀ {m : ℕ} {a : ℝ}, Sized a → ∀ u (j k : Key m),
    E (data a (u,some j)) (v_test k) = if j = k then 1/2 else 0

theorem v_primary : v_primary_stmt := by
  intro m a ha u j k
  change E (shell (label u) (primary a j)) (v_test k) = _
  rw [restrict_tag]
  have h := first_mean (pointed j) (bit k)
    (joint_law (bias_law ha j.1).1 (extra_law ha))
  refine h.trans ?_
  unfold pointed
  rw [tilt, spike_response]

def bit_control_stmt : Prop :=
  ∀ {m : ℕ} {a : ℝ}, Sized a → ∀ (k : Key m) (i : Model m),
    E (data a i) (v_test k) ≤ 1/2 * sameTarget true k.1 i

theorem bit_control : bit_control_stmt := by
  intro m a ha k i
  obtain ⟨u, mark⟩ := i
  cases mark
  · change E (aux m a u) (v_test k) ≤ _
    rw [v_aux ha]
    unfold sameTarget
    split <;> norm_num
  · rename_i j
    rw [v_primary ha]
    by_cases h : j = k
    · subst j
      simp [target, sameTarget]
    · rw [if_neg h]
      unfold sameTarget
      split <;> norm_num

def main_hard_stmt : Prop :=
  ∀ {m : ℕ} {a : ℝ}, Sized a → ∀ {q : Model m → ℝ}, Law q →
    ∀ u (k : Key m), sign k.1 * bar q true ≤ 0 →
    threshold ≤ H2 (data a (u,some k)) (weighted q (data a))

theorem main_hard : main_hard_stmt := by
  intro m a ha q hq u k h
  apply separation (data_law ha _) (weighted_law hq (data_law ha)) (v_test k)
  · exact fun x => sign_bound (x.2.1 k)
  · rw [integrate, v_primary ha, if_pos rfl]
    have ht := monotone_cost hq (bit_control ha k)
    have eq : E q (fun i => 1/2 * sameTarget true k.1 i) =
        1/2 * E q (sameTarget true k.1) := by
      simpa only [zero_add] using linear hq (sameTarget true k.1) 0 (1/2)
    rw [eq] at ht
    linarith [weak_mass hq true k.1 h]

/-! ## Exact supporting inequality at the half-and-half auxiliary mixture -/

def rate {m : ℕ} (u : Bool) (c : ℝ) (o : Signal m) :=
  1 * (if o.1 = none then (1:ℝ) else 0) +
    c * (if o.1 = reveal u then (1:ℝ) else 0)

def big {m : ℕ} (u : Bool) : Signal m → ℝ := rate u (Real.sqrt 2)

def small {m : ℕ} (u : Bool) : Signal m → ℝ := rate u (Real.sqrt 2/2)

def residue {m : ℕ} (u : Bool) (p q : Signal m → ℝ) (o : Signal m) :=
  small u o * (Real.sqrt (p o) - big u o * Real.sqrt (q o))^2

def price_stmt : Prop :=
  ∀ {m : ℕ} (p : Signal m → ℝ) (u : Bool) (c : ℝ),
    E p (rate u c) = tagMass p none + c * tagMass p (reveal u)

theorem price : price_stmt := by
  intro m p u c
  unfold rate tagMass
  rw [affine, one_mul]

def price_aux_stmt : Prop :=
  ∀ {m : ℕ} {a : ℝ}, Sized a → ∀ u, E (aux m a u) (small u) = 1-d+Real.sqrt 2/2*d

theorem price_aux : price_aux_stmt := by
  intro m a ha u
  unfold small
  rw [price, aux_tag ha, aux_tag ha]
  simp [reveal]

def slack_nn_stmt : Prop :=
  ∀ {m : ℕ} (u : Bool) (p q : Signal m → ℝ) (o), 0 ≤ residue u p q o

theorem slack_nn : slack_nn_stmt := by
  intro m u p q o
  unfold residue
  apply mul_nonneg _ (sq_nonneg _)
  unfold small rate
  split <;> split <;> positivity

def square_formula_stmt : Prop :=
  ∀ x y b c : ℝ, 0 ≤ x → 0 ≤ y → b*c = 1 →
    (Real.sqrt x - Real.sqrt y)^2 + c*x + b*y =
    x + y + c*(Real.sqrt x - b*Real.sqrt y)^2

theorem square_formula : square_formula_stmt := by
  intro x y b c hx hy h
  have e : c * b^2 = b := by linear_combination b * h
  linear_combination (1-c) * Real.sq_sqrt hx + (1-b) * Real.sq_sqrt hy
    + (2 * Real.sqrt x * Real.sqrt y) * h - (Real.sqrt y)^2 * e

def atom_formula_stmt : Prop :=
  ∀ {m : ℕ} {a : ℝ}, Sized a → ∀ u {q : Signal m → ℝ}, Law q →
    ∀ o, let p := aux m a u
         (Real.sqrt (p o) - Real.sqrt (q o))^2 + p o * small u o + q o * big u o =
           p o + q o + residue u p q o

theorem atom_formula : atom_formula_stmt := by
  intro m a ha u q hq o
  dsimp only
  have hp : 0 ≤ aux m a u o := (data_law ha (u,none)).1 o
  by_cases ho : o.1 = none ∨ o.1 = reveal u
  · have h : big u o * small u o = 1 := by
      rcases ho with h | h
      · simp [big, small, rate, h, reveal]
      · simp [big, small, rate, h, reveal]
        nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    unfold residue
    rw [mul_comm (aux m a u o) (small u o), mul_comm (q o) (big u o)]
    exact square_formula _ _ _ _ hp (hq.1 o) h
  · have h₀ : o.1 ≠ none := fun h => ho (.inl h)
    have h₁ : o.1 ≠ reveal u := fun h => ho (.inr h)
    have ez : aux m a u o = 0 := by simp [aux, shell, h₀, h₁]
    simp [residue, big, small, rate, h₀, h₁, ez, Real.sq_sqrt (hq.1 o)]

def aux_identity_stmt : Prop :=
  ∀ {m : ℕ} {a : ℝ}, Sized a → ∀ u {q : Signal m → ℝ}, Law q →
    H2 (aux m a u) q + (1-d+Real.sqrt 2/2*d) + E q (big u) =
      1 + 1 + ∑ o, residue u (aux m a u) q o

theorem aux_identity : aux_identity_stmt := by
  intro m a ha u q hq
  have hp : Law (aux m a u) := data_law ha (u,none)
  have h := sum_congr (s₁ := univ) rfl (fun o _ => atom_formula ha u hq o)
  simp only [sum_add_distrib, hp.2, hq.2] at h
  rw [← price_aux (m := m) ha u]
  exact h

def rate_control_stmt : Prop :=
  ∀ {m : ℕ} {a : ℝ}, Sized a → ∀ hard u (i : Model m),
    E (data a i) (big u) ≤ 1-d + (Real.sqrt 2*d) * sameTarget hard u i

theorem rate_control : rate_control_stmt := by
  intro m a ha hard u i
  obtain ⟨v, mark⟩ := i
  unfold big
  rw [price]
  cases mark
  · change tagMass (aux m a v) none + Real.sqrt 2 * tagMass (aux m a v) (reveal u) ≤ _
    rw [aux_tag ha, aux_tag ha]
    simp [reveal, sameTarget, target]
  · rename_i k
    rw [primary_tag ha, primary_tag ha]
    rw [if_neg (show label v ≠ (none : Tag) by simp [label]),
      if_neg (show label v ≠ reveal u by simp [reveal, label]), mul_zero, add_zero]
    apply add_nonneg (by norm_num [d])
    apply mul_nonneg (by unfold d; positivity)
    unfold sameTarget
    split <;> norm_num

def aux_weak_stmt : Prop :=
  ∀ {m : ℕ} {a : ℝ}, Sized a → ∀ {q : Model m → ℝ}, Law q →
    ∀ hard u, sign u * bar q hard ≤ 0 →
    threshold ≤ H2 (aux m a u) (weighted q (data a))

theorem aux_weak : aux_weak_stmt := by
  intro m a ha q hq hard u h
  have e := aux_identity ha u (weighted_law hq (data_law ha))
  have hr := sum_nonneg (s := univ)
    (fun o _ => slack_nn u (aux m a u) (weighted q (data a)) o)
  have hprice := monotone_cost hq (rate_control ha hard u)
  rw [linear hq] at hprice
  rw [integrate] at e
  have hbound := mul_le_mul_of_nonneg_left (weak_mass hq hard u h)
    (show 0 ≤ Real.sqrt 2*d by unfold d; positivity)
  unfold threshold
  linarith

def strict_majority_stmt : Prop :=
  ∀ {m : ℕ} {a : ℝ}, Sized a → ∀ {q : Model m → ℝ}, Law q →
    ∀ hard (i : Model m), H2 (data a i) (weighted q (data a)) < threshold →
    0 < sign (target hard i) * bar q hard

theorem strict_majority : strict_majority_stmt := by
  intro m a ha q hq hard i h
  by_contra! hw
  apply h.not_ge
  obtain ⟨u, mark⟩ := i
  cases mark
  · exact aux_weak ha hq hard u hw
  · rename_i k
    cases hard
    · exact main_easy ha hq u k hw
    · exact main_hard ha hq u k hw

def splitPrior (m : ℕ) (i : Model m) : ℝ :=
  (if (true,none) = i then 1/2 else 0) + (if (false,none) = i then 1/2 else 0)

def split_law_stmt : Prop := ∀ m, Law (splitPrior m)

theorem split_law : split_law_stmt := by
  intro m
  constructor
  · intro i
    unfold splitPrior
    split <;> split <;> norm_num
  · unfold splitPrior
    rw [sum_add_distrib]
    norm_num

def blend (m : ℕ) (a : ℝ) := weighted (splitPrior m) (data a)

def blend_eq_stmt : Prop :=
  ∀ {m : ℕ} (a : ℝ) (o : Signal m),
    blend m a o = (aux m a true o + aux m a false o)/2

theorem blend_eq : blend_eq_stmt := by
  intro m a o
  unfold blend weighted E splitPrior
  simp only [add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq, mem_univ, if_true]
  change 1/2 * aux m a true o + 1/2 * aux m a false o = _
  ring

def blend_price_stmt : Prop :=
  ∀ {m : ℕ} {a : ℝ}, Sized a → ∀ u, E (blend m a) (big u) = 1-d+Real.sqrt 2/2*d

theorem blend_price : blend_price_stmt := by
  intro m a ha u
  have h : E (blend m a) (big u) = 1/2 * E (aux m a true) (big u) +
      1/2 * E (aux m a false) (big u) := by
    unfold E
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro o _
    rw [blend_eq]
    ring
  rw [h]
  unfold big
  rw [price, price, aux_tag ha, aux_tag ha, aux_tag ha, aux_tag ha]
  cases u <;> simp [reveal] <;> ring

def ratio_identity_stmt : Prop :=
  ∀ {m : ℕ} (a : ℝ) (u : Bool) (o : Signal m),
    aux m a u o = (big u o)^2 * blend m a o

theorem ratio_identity : ratio_identity_stmt := by
  intro m a u o
  rw [blend_eq]
  by_cases hb : o.1 = none
  · simp [aux, shell, big, rate, hb, reveal]
  by_cases hu : o.1 = reveal u
  · cases u <;> simp [aux, shell, big, rate, hu, reveal, Real.sq_sqrt (by norm_num :
      (0:ℝ) ≤ 2)] <;> ring
  · simp [aux, shell, big, rate, hb, hu]

def residue_zero_stmt : Prop :=
  ∀ {m : ℕ} {a : ℝ}, Sized a → ∀ u (o : Signal m),
    residue u (aux m a u) (blend m a) o = 0

theorem residue_zero : residue_zero_stmt := by
  intro m a _ u o
  have hb : 0 ≤ big u o := by
    unfold big rate
    split <;> split <;> positivity
  unfold residue
  rw [ratio_identity a u o, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hb,
    sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero]

def both_eligible_stmt : Prop :=
  ∀ {m : ℕ} {a : ℝ}, Sized a → ∀ u, H2 (data a (u,none)) (blend m a) = threshold

theorem both_eligible : both_eligible_stmt := by
  intro m a ha u
  have hl : Law (blend m a) := weighted_law (split_law m) (data_law ha)
  have e := aux_identity ha u hl
  rw [blend_price ha, sum_eq_zero (fun o _ => residue_zero ha u o)] at e
  change H2 (aux m a u) (blend m a) = _
  unfold threshold
  linarith

/-! ## Matching bounds with and without an extra reference contender

The radius input r is already squared. A guess is represented by its
mean sign b. In Upper the first constraint is the reference regret.
In Lower the witness must be one of the original models.
-/

def Upper (m : ℕ) (hard : Bool) (a r v : ℝ) : Prop :=
  ∀ q : Model m → ℝ, Law q → ∃ b : ℝ, -1 ≤ b ∧ b ≤ 1 ∧
    a * (|bar q hard| - b * bar q hard) ≤ v ∧
    ∀ i, H2 (data a i) (weighted q (data a)) ≤ r →
      a * (1 - b * sign (target hard i)) ≤ v

def Lower (m : ℕ) (hard : Bool) (a r v : ℝ) : Prop :=
  ∃ q : Model m → ℝ, Law q ∧ ∀ b : ℝ, -1 ≤ b → b ≤ 1 →
    ∃ i, H2 (data a i) (weighted q (data a)) ≤ r ∧
      v ≤ a * (1 - b * sign (target hard i))

def narrow_upper_stmt : Prop :=
  ∀ {m : ℕ} {a : ℝ}, Sized a → ∀ hard r, r < threshold → Upper m hard a r 0

theorem narrow_upper : narrow_upper_stmt := by
  intro m a ha hard r hr q hq
  rcases le_total 0 (bar q hard) with h | h
  · refine ⟨1, by norm_num, le_rfl, ?_, ?_⟩
    · simp [abs_of_nonneg h]
    · intro i hi
      have e := strict_majority ha hq hard i (hi.trans_lt hr)
      cases hs : target hard i <;> rw [hs] at e <;> norm_num [sign] at e ⊢
      linarith
  · refine ⟨-1, le_rfl, by norm_num, ?_, ?_⟩
    · simp [abs_of_nonpos h]
    · intro i hi
      have e := strict_majority ha hq hard i (hi.trans_lt hr)
      cases hs : target hard i <;> rw [hs] at e <;> norm_num [sign] at e ⊢
      linarith

def broad_upper_stmt : Prop :=
  ∀ {m : ℕ} {a : ℝ}, Sized a → ∀ hard r, Upper m hard a r a

theorem broad_upper : broad_upper_stmt := by
  intro m a ha hard r q hq
  have hbar : |bar q hard| ≤ 1 := by
    rw [abs_le]
    constructor
    · exact (constant hq (-1)).symm.le.trans
        (monotone_cost hq (fun i => (sign_bound (target hard i)).1))
    · exact (monotone_cost hq (fun i => (sign_bound (target hard i)).2)).trans
        (constant hq 1).le
  refine ⟨0, by norm_num, by norm_num, ?_, ?_⟩
  · simpa using mul_le_mul_of_nonneg_left hbar ha.1.le
  · intro i _
    simp

def narrow_lower_stmt : Prop :=
  ∀ {m : ℕ} {a : ℝ}, Sized a → ∀ hard r, 0 ≤ r → Lower m hard a r 0

theorem narrow_lower : narrow_lower_stmt := by
  intro m a ha hard r hr
  let i : Model m := (true,none)
  let q : Model m → ℝ := fun j => if i = j then 1 else 0
  have hq : Law q := by
    refine ⟨?_, by simp [q]⟩
    intro j
    unfold q
    split <;> norm_num
  have e : weighted q (data a) = data a i := by
    funext o
    simp [weighted, q, E]
  refine ⟨q,hq,?_⟩
  intro b _ hb
  refine ⟨i, ?_, ?_⟩
  · rw [e]
    simpa [H2] using hr
  · simpa [i, target, sign] using mul_nonneg ha.1.le (sub_nonneg.mpr hb)

def broad_lower_stmt : Prop :=
  ∀ {m : ℕ} {a : ℝ}, Sized a → ∀ hard r, threshold ≤ r → Lower m hard a r a

theorem broad_lower : broad_lower_stmt := by
  intro m a ha hard r hr
  refine ⟨splitPrior m, split_law m, ?_⟩
  intro b _ _
  rcases le_total 0 b with h | h
  · refine ⟨(false,none), (both_eligible ha false).le.trans hr, ?_⟩
    norm_num [sign, target]
    nlinarith [ha.1]
  · refine ⟨(true,none), (both_eligible ha true).le.trans hr, ?_⟩
    norm_num [sign, target]
    nlinarith [ha.1]

def curve (a r : ℝ) := if r < threshold then 0 else a

def exact_curve_stmt : Prop :=
  ∀ {m : ℕ} {a : ℝ}, Sized a → ∀ hard r, 0 ≤ r →
    Upper m hard a r (curve a r) ∧ Lower m hard a r (curve a r)

theorem exact_curve : exact_curve_stmt := by
  intro m a ha hard r hr
  unfold curve
  split
  · rename_i h
    exact ⟨narrow_upper ha hard r h, narrow_lower ha hard r hr⟩
  · rename_i h
    exact ⟨broad_upper ha hard r, broad_lower ha hard r (le_of_not_gt h)⟩

def two_actions_stmt : Prop :=
  ∀ {m T : ℕ} [NeZero m] {a : ℝ}, Regime m T a →
    (∀ i : Model m, Law (data a i)) ∧
    (∀ hard z (o : Signal m), pay hard z o = 0 ∨ pay hard z o = 1) ∧
    (∀ hard z (i : Model m),
      E (data a i) (pay hard z) = 1/2 + a * sign z * sign (target hard i)) ∧
    (Function.Involutive (swap (m := m)) ∧ ∀ (i : Model m) (z : Bool),
      E (data a (swap i)) (pay false z) = E (data a i) (pay true z)) ∧
    (∀ hard r, 0 ≤ r →
      Upper m hard a r (curve a r) ∧ Lower m hard a r (curve a r)) ∧
    (Valid (guess m) ∧ ∀ i, total false a (guess m) i T ≤ 64*a) ∧
    (∀ f : Rule m, Valid f → ∃ i, a*T/2 ≤ total true a f i T)

theorem two_actions : two_actions_stmt := by
  intro m T hm a hr
  exact ⟨data_law hr.1, binary_pay, payment_mean hr.1, same_rows hr.1, exact_curve hr.1,
    ⟨valid_guess m, easy_total hr.1 T⟩, hard_total hr⟩

end

end Guess

-- Public statement comparisons and dependency reports.
example : Guess.identical_stmt := Guess.identical
#print axioms Guess.identical
example : Guess.constant_stmt := Guess.constant
#print axioms Guess.constant
example : Guess.monotone_cost_stmt := Guess.monotone_cost
#print axioms Guess.monotone_cost
example : Guess.affine_stmt := Guess.affine
#print axioms Guess.affine
example : Guess.tilt_stmt := Guess.tilt
#print axioms Guess.tilt
example : Guess.integrate_stmt := Guess.integrate
#print axioms Guess.integrate
example : Guess.weighted_law_stmt := Guess.weighted_law
#print axioms Guess.weighted_law
example : Guess.factorize_stmt := Guess.factorize
#print axioms Guess.factorize
example : Guess.hist_law_stmt := Guess.hist_law
#print axioms Guess.hist_law
example : Guess.sign_sq_stmt := Guess.sign_sq
#print axioms Guess.sign_sq
example : Guess.sign_bound_stmt := Guess.sign_bound
#print axioms Guess.sign_bound
example : Guess.uniform_law_stmt := Guess.uniform_law
#print axioms Guess.uniform_law
example : Guess.flip_involution_stmt := Guess.flip_involution
#print axioms Guess.flip_involution
example : Guess.odd_sum_stmt := Guess.odd_sum
#print axioms Guess.odd_sum
example : Guess.fair_stmt := Guess.fair
#print axioms Guess.fair
example : Guess.orthogonal_stmt := Guess.orthogonal
#print axioms Guess.orthogonal
example : Guess.spike_nn_stmt := Guess.spike_nn
#print axioms Guess.spike_nn
example : Guess.linear_stmt := Guess.linear
#print axioms Guess.linear
example : Guess.spike_mean_stmt := Guess.spike_mean
#print axioms Guess.spike_mean
example : Guess.spike_response_stmt := Guess.spike_response
#print axioms Guess.spike_response
example : Guess.spike_pair_stmt := Guess.spike_pair
#print axioms Guess.spike_pair
example : Guess.coin_law_stmt := Guess.coin_law
#print axioms Guess.coin_law
example : Guess.coin_mean_stmt := Guess.coin_mean
#print axioms Guess.coin_mean
example : Guess.coin_cross_stmt := Guess.coin_cross
#print axioms Guess.coin_cross
example : Guess.joint_eval_stmt := Guess.joint_eval
#print axioms Guess.joint_eval
example : Guess.joint_law_stmt := Guess.joint_law
#print axioms Guess.joint_law
example : Guess.independent_stmt := Guess.independent
#print axioms Guess.independent
example : Guess.first_mean_stmt := Guess.first_mean
#print axioms Guess.first_mean
example : Guess.second_mean_stmt := Guess.second_mean
#print axioms Guess.second_mean
example : Guess.pointed_law_stmt := Guess.pointed_law
#print axioms Guess.pointed_law
example : Guess.restrict_tag_stmt := Guess.restrict_tag
#print axioms Guess.restrict_tag
example : Guess.shell_law_stmt := Guess.shell_law
#print axioms Guess.shell_law
example : Guess.bias_law_stmt := Guess.bias_law
#print axioms Guess.bias_law
example : Guess.extra_law_stmt := Guess.extra_law
#print axioms Guess.extra_law
example : Guess.base_law_stmt := Guess.base_law
#print axioms Guess.base_law
example : Guess.blank_law_stmt := Guess.blank_law
#print axioms Guess.blank_law
example : Guess.primary_law_stmt := Guess.primary_law
#print axioms Guess.primary_law
example : Guess.aux_eval_stmt := Guess.aux_eval
#print axioms Guess.aux_eval
example : Guess.data_law_stmt := Guess.data_law
#print axioms Guess.data_law
example : Guess.primary_tag_stmt := Guess.primary_tag
#print axioms Guess.primary_tag
example : Guess.aux_tag_stmt := Guess.aux_tag
#print axioms Guess.aux_tag
example : Guess.binary_pay_stmt := Guess.binary_pay
#print axioms Guess.binary_pay
example : Guess.base_Y_stmt := Guess.base_Y
#print axioms Guess.base_Y
example : Guess.score_aux_stmt := Guess.score_aux
#print axioms Guess.score_aux
example : Guess.score_regular_stmt := Guess.score_regular
#print axioms Guess.score_regular
example : Guess.expected_score_stmt := Guess.expected_score
#print axioms Guess.expected_score
example : Guess.payment_mean_stmt := Guess.payment_mean
#print axioms Guess.payment_mean
example : Guess.same_rows_stmt := Guess.same_rows
#print axioms Guess.same_rows
example : Guess.miss_range_stmt := Guess.miss_range
#print axioms Guess.miss_range
example : Guess.valid_guess_stmt := Guess.valid_guess
#print axioms Guess.valid_guess
example : Guess.absent_stmt := Guess.absent
#print axioms Guess.absent
example : Guess.guess_mean_stmt := Guess.guess_mean
#print axioms Guess.guess_mean
example : Guess.easy_round_stmt := Guess.easy_round
#print axioms Guess.easy_round
example : Guess.easy_total_stmt := Guess.easy_total
#print axioms Guess.easy_total
example : Guess.ref_law_stmt := Guess.ref_law
#print axioms Guess.ref_law
example : Guess.mark_density_stmt := Guess.mark_density
#print axioms Guess.mark_density
example : Guess.mark_cross_stmt := Guess.mark_cross
#print axioms Guess.mark_cross
example : Guess.product_density_stmt := Guess.product_density
#print axioms Guess.product_density
example : Guess.density_unit_stmt := Guess.density_unit
#print axioms Guess.density_unit
example : Guess.product_cross_stmt := Guess.product_cross
#print axioms Guess.product_cross
example : Guess.mixture_mean_stmt := Guess.mixture_mean
#print axioms Guess.mixture_mean
example : Guess.average_weights_stmt := Guess.average_weights
#print axioms Guess.average_weights
example : Guess.mixture_power_stmt := Guess.mixture_power
#print axioms Guess.mixture_power
example : Guess.growth_stmt := Guess.growth
#print axioms Guess.growth
example : Guess.moment_bound_stmt := Guess.moment_bound
#print axioms Guess.moment_bound
example : Guess.close_test_stmt := Guess.close_test
#print axioms Guess.close_test
example : Guess.mixture_decision_stmt := Guess.mixture_decision
#print axioms Guess.mixture_decision
example : Guess.mean_close_stmt := Guess.mean_close
#print axioms Guess.mean_close
example : Guess.mean_risk_stmt := Guess.mean_risk
#print axioms Guess.mean_risk
example : Guess.average_round_stmt := Guess.average_round
#print axioms Guess.average_round
example : Guess.time_sum_stmt := Guess.time_sum
#print axioms Guess.time_sum
example : Guess.hard_total_stmt := Guess.hard_total
#print axioms Guess.hard_total
example : Guess.example_regime_stmt := Guess.example_regime
#print axioms Guess.example_regime
example : Guess.threshold_range_stmt := Guess.threshold_range
#print axioms Guess.threshold_range
example : Guess.local_shift_stmt := Guess.local_shift
#print axioms Guess.local_shift
example : Guess.separation_stmt := Guess.separation
#print axioms Guess.separation
example : Guess.mass_formula_stmt := Guess.mass_formula
#print axioms Guess.mass_formula
example : Guess.weak_mass_stmt := Guess.weak_mass
#print axioms Guess.weak_mass
example : Guess.tag_control_stmt := Guess.tag_control
#print axioms Guess.tag_control
example : Guess.main_easy_stmt := Guess.main_easy
#print axioms Guess.main_easy
example : Guess.v_aux_stmt := Guess.v_aux
#print axioms Guess.v_aux
example : Guess.v_primary_stmt := Guess.v_primary
#print axioms Guess.v_primary
example : Guess.bit_control_stmt := Guess.bit_control
#print axioms Guess.bit_control
example : Guess.main_hard_stmt := Guess.main_hard
#print axioms Guess.main_hard
example : Guess.price_stmt := Guess.price
#print axioms Guess.price
example : Guess.price_aux_stmt := Guess.price_aux
#print axioms Guess.price_aux
example : Guess.slack_nn_stmt := Guess.slack_nn
#print axioms Guess.slack_nn
example : Guess.square_formula_stmt := Guess.square_formula
#print axioms Guess.square_formula
example : Guess.atom_formula_stmt := Guess.atom_formula
#print axioms Guess.atom_formula
example : Guess.aux_identity_stmt := Guess.aux_identity
#print axioms Guess.aux_identity
example : Guess.rate_control_stmt := Guess.rate_control
#print axioms Guess.rate_control
example : Guess.aux_weak_stmt := Guess.aux_weak
#print axioms Guess.aux_weak
example : Guess.strict_majority_stmt := Guess.strict_majority
#print axioms Guess.strict_majority
example : Guess.split_law_stmt := Guess.split_law
#print axioms Guess.split_law
example : Guess.blend_eq_stmt := Guess.blend_eq
#print axioms Guess.blend_eq
example : Guess.blend_price_stmt := Guess.blend_price
#print axioms Guess.blend_price
example : Guess.ratio_identity_stmt := Guess.ratio_identity
#print axioms Guess.ratio_identity
example : Guess.residue_zero_stmt := Guess.residue_zero
#print axioms Guess.residue_zero
example : Guess.both_eligible_stmt := Guess.both_eligible
#print axioms Guess.both_eligible
example : Guess.narrow_upper_stmt := Guess.narrow_upper
#print axioms Guess.narrow_upper
example : Guess.broad_upper_stmt := Guess.broad_upper
#print axioms Guess.broad_upper
example : Guess.narrow_lower_stmt := Guess.narrow_lower
#print axioms Guess.narrow_lower
example : Guess.broad_lower_stmt := Guess.broad_lower
#print axioms Guess.broad_lower
example : Guess.exact_curve_stmt := Guess.exact_curve
#print axioms Guess.exact_curve
example : Guess.two_actions_stmt := Guess.two_actions
#print axioms Guess.two_actions

import Mathlib.Analysis.SpecialFunctions.Log.Basic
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
# Two responses sampled from one distribution

A duel has an ordered pair of identities and a binary outcome. The played
distribution x need not equal the auxiliary distribution u. The identities
are drawn independently from x and the first wins with probability P i j.
The scale a in the reciprocal correction is the product m h / τ.

We prove the conditional one-step bounds by summing over both identities and
the outcome. The final section treats the separate policy description problem.
-/

open Finset
namespace Duel
noncomputable section

abbrev Vector (d : ℕ) := Fin d → ℝ
abbrev Table (d : ℕ) := Fin d → Vector d
abbrev Event (d : ℕ) := Fin d → Fin d → ℝ → ℝ

structure Law {d} (p : Vector d) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1

structure Game {d} (P : Table d) : Prop where
  nonneg : ∀ i j, 0 ≤ P i j
  flip : ∀ i j, P i j + P j i = 1

def avg {d} (p f : Vector d) : ℝ := ∑ i, p i * f i
def win {d} (P : Table d) (u : Vector d) (i : Fin d) := avg u (P i)
def risk {d} (P : Table d) (u : Vector d) (i : Fin d) := 1-win P u i

def bit (p x y : ℝ) := p*x + (1-p)*y
def expectation {d} (P : Table d) (x : Vector d) (f : Event d) :=
  avg x fun i => avg x fun j => bit (P i j) (f i j 1) (f i j 0)

def avg_const_stmt : Prop :=
  ∀ {d} {p : Vector d}, Law p → ∀ c : ℝ, avg p (fun _ => c) = c

theorem avg_const : avg_const_stmt := by
  intro d p hp c
  unfold avg
  rw [← sum_mul, hp.total, one_mul]

def avg_add_stmt : Prop :=
  ∀ {d} (p f g : Vector d), avg p (fun i => f i + g i) = avg p f + avg p g

theorem avg_add : avg_add_stmt := by
  intro d p f g
  simp only [avg, mul_add, sum_add_distrib]

def avg_sub_stmt : Prop :=
  ∀ {d} (p f g : Vector d), avg p (fun i => f i - g i) = avg p f - avg p g

theorem avg_sub : avg_sub_stmt := by
  intro d p f g
  simp only [avg, mul_sub, sum_sub_distrib]

def avg_scale_stmt : Prop :=
  ∀ {d} (p f : Vector d) (a : ℝ), avg p (fun i => a * f i) = a * avg p f

theorem avg_scale : avg_scale_stmt := by
  intro d p f a
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

def avg_order_stmt : Prop :=
  ∀ {d} {p f g : Vector d}, Law p → (∀ i, f i ≤ g i) → avg p f ≤ avg p g

theorem avg_order : avg_order_stmt := by
  intro d p f g hp h
  exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (hp.nonneg i))

def avg_swap_stmt : Prop :=
  ∀ {n d} (x : Vector n) (y : Vector d) (f : Fin n → Vector d),
    avg x (fun i => avg y (f i)) = avg y (fun j => avg x (fun i => f i j))

theorem avg_swap : avg_swap_stmt := by
  intro n d x y f
  simp only [avg, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  ring

def flip_risk_stmt : Prop :=
  ∀ {d} {P : Table d} {u : Vector d}, Game P → Law u → ∀ i,
    risk P u i = avg u (fun j => P j i)

theorem flip_risk : flip_risk_stmt := by
  intro d P u hP hu i
  have h : (fun j => P j i) = (fun j => 1-P i j) := by
    funext j
    linarith only [hP.flip i j]
  rw [h, avg_sub, avg_const hu]
  rfl

def risk_range_stmt : Prop :=
  ∀ {d} {P : Table d} {u : Vector d}, Game P → Law u → ∀ i, 0 ≤ risk P u i ∧ risk P u i ≤ 1

theorem risk_range : risk_range_stmt := by
  intro d P u hP hu i
  constructor
  · rw [flip_risk hP hu]
    exact sum_nonneg (fun j _ => mul_nonneg (hu.nonneg j) (hP.nonneg j i))
  · have h : 0 ≤ win P u i := by
      unfold win avg
      exact sum_nonneg (fun j _ => mul_nonneg (hu.nonneg j) (hP.nonneg i j))
    unfold risk
    linarith only [h]

def fair_duel_stmt : Prop :=
  ∀ {d} {P : Table d} {u : Vector d}, Game P → Law u → avg u (risk P u) = 1/2

theorem fair_duel : fair_duel_stmt := by
  intro d P u hP hu
  have he : avg u (risk P u) = avg u (win P u) := by
    have h : risk P u = fun i => avg u (fun j => P j i) := funext (flip_risk hP hu)
    rw [h]
    exact (avg_swap u u P).symm
  have hs : avg u (risk P u) = 1 - avg u (win P u) := by
    change avg u (fun i => 1-win P u i) = _
    rw [avg_sub, avg_const hu]
  linarith only [he, hs]

def bit_order_stmt : Prop :=
  ∀ {p x y v w : ℝ}, 0 ≤ p → 0 ≤ 1-p → x ≤ v → y ≤ w → bit p x y ≤ bit p v w

theorem bit_order : bit_order_stmt := by
  intro p x y v w hp hq hx hy
  exact add_le_add (mul_le_mul_of_nonneg_left hx hp) (mul_le_mul_of_nonneg_left hy hq)

def bit_const_stmt : Prop := ∀ p x : ℝ, bit p x x = x

theorem bit_const : bit_const_stmt := by
  intro p x
  unfold bit
  ring

def expected_const_stmt : Prop :=
  ∀ {d} (P : Table d) {x : Vector d}, Law x → ∀ c : ℝ, expectation P x (fun _ _ _ => c) = c

theorem expected_const : expected_const_stmt := by
  intro d P x hx c
  have hb : ∀ p x : ℝ, bit p x x = x := bit_const
  have hc : ∀ t : ℝ, avg x (fun _ => t) = t := avg_const hx
  simp only [expectation, hb, hc]

def expected_order_stmt : Prop :=
  ∀ {d} {P : Table d} {x : Vector d} {f g : Event d}, Game P → Law x →
    (∀ i j b, b = 1 ∨ b = 0 → f i j b ≤ g i j b) → expectation P x f ≤ expectation P x g

theorem expected_order : expected_order_stmt := by
  intro d P x f g hP hx h
  apply avg_order hx
  intro i
  apply avg_order hx
  intro j
  have hc : 0 ≤ 1-P i j := by linarith only [hP.flip i j, hP.nonneg j i]
  exact bit_order (hP.nonneg i j) hc (h i j 1 (Or.inl rfl)) (h i j 0 (Or.inr rfl))

def expected_add_stmt : Prop :=
  ∀ {d} (P : Table d) (x : Vector d) (f g : Event d),
    expectation P x (fun i j b => f i j b + g i j b) = expectation P x f + expectation P x g

theorem expected_add : expected_add_stmt := by
  intro d P x f g
  have he : ∀ p v w c e, bit p (v+c) (w+e) = bit p v w + bit p c e := by
    intros
    unfold bit
    ring
  simp only [expectation, he, avg, mul_add, sum_add_distrib]

def expected_sub_stmt : Prop :=
  ∀ {d} (P : Table d) (x : Vector d) (f g : Event d),
    expectation P x (fun i j b => f i j b - g i j b) = expectation P x f - expectation P x g

theorem expected_sub : expected_sub_stmt := by
  intro d P x f g
  have he : ∀ p v w c e, bit p (v-c) (w-e) = bit p v w - bit p c e := by
    intros
    unfold bit
    ring
  simp only [expectation, he, avg, mul_sub, sum_sub_distrib]

def expected_scale_stmt : Prop :=
  ∀ {d} (P : Table d) (x : Vector d) (f : Event d) (a : ℝ),
    expectation P x (fun i j b => a * f i j b) = a * expectation P x f

theorem expected_scale : expected_scale_stmt := by
  intro d P x f a
  have he : ∀ p v w, bit p (a*v) (a*w) = a*bit p v w := by
    intros
    unfold bit
    ring
  unfold expectation
  simp only [he]
  rw [show (fun i => avg x (fun j => a * bit (P i j) (f i j 1) (f i j 0))) =
      (fun i => a * avg x (fun j => bit (P i j) (f i j 1) (f i j 0))) from
      funext fun i => avg_scale x _ a]
  exact avg_scale x _ a

def expected_sum_stmt : Prop :=
  ∀ {d} (P : Table d) (x : Vector d) (f : Fin d → Event d),
    expectation P x (fun i j b => ∑ k, f k i j b) = ∑ k, expectation P x (f k)

theorem expected_sum : expected_sum_stmt := by
  intro d P x f
  have hs : ∀ (g : Table d), avg x (fun i => ∑ k, g i k) = ∑ k, avg x (fun i => g i k) := by
    intro g
    simp only [avg, mul_sum]
    rw [sum_comm]
  have hb : ∀ (p : ℝ) (v w : Vector d), bit p (∑ k, v k) (∑ k, w k) =
      ∑ k, bit p (v k) (w k) := by
    intro p v w
    simp only [bit, mul_sum, sum_add_distrib]
  simp only [expectation, hb, hs]

def expected_hit_stmt : Prop :=
  ∀ {d} {P : Table d} {x : Vector d}, Game P → ∀ (k : Fin d) (f : Vector d),
    expectation P x (fun i j b => if i = k then (1-b) * f j else 0) =
      x k * avg x (fun j => P j k * f j)

theorem expected_hit : expected_hit_stmt := by
  intro d P x hP k f
  unfold expectation
  change (∑ i, x i * avg x (fun j =>
    bit (P i j) (if i = k then (1-(1:ℝ)) * f j else 0)
      (if i = k then (1-(0:ℝ)) * f j else 0))) = _
  rw [sum_eq_single k]
  · have hc : ∀ j, 1-P k j = P j k := by intro j; linarith only [hP.flip k j]
    simp [bit, hc]
  · intro i _ hi
    simp [hi, bit, avg]
  · intro hk
    exact (hk (mem_univ k)).elim

def ratio {d} (x u : Vector d) (j : Fin d) := u j / x j
def scaleSum {d} (x u : Vector d) := ∑ j, ratio x u j
def mismatch {d} (x u : Vector d) := avg u (ratio x u)
def loss {d} (x u : Vector d) (k : Fin d) : Event d :=
  fun i j b => if i = k then (1-b) * (ratio x u j / x k) else 0

def ratio_eq_stmt : Prop :=
  ∀ {d} {x : Vector d}, (∀ i, 0 < x i) → ∀ (u : Vector d) i, x i * ratio x u i = u i

theorem ratio_eq : ratio_eq_stmt := by
  intro d x hx u i
  exact mul_div_cancel₀ _ (hx i).ne'

def ratio_nonneg_stmt : Prop :=
  ∀ {d} {x u : Vector d}, Law x → Law u → ∀ i, 0 ≤ ratio x u i

theorem ratio_nonneg : ratio_nonneg_stmt := by
  intro d x u hx hu i
  exact div_nonneg (hu.nonneg i) (hx.nonneg i)

def loss_nonneg_stmt : Prop :=
  ∀ {d} {x u : Vector d}, Law x → Law u →
    ∀ k i j b, b = 1 ∨ b = 0 → 0 ≤ loss x u k i j b

theorem loss_nonneg : loss_nonneg_stmt := by
  intro d x u hx hu k i j b hb
  unfold loss
  split
  · have h : 0 ≤ 1-b := by rcases hb with rfl|rfl <;> norm_num
    exact mul_nonneg h (div_nonneg (ratio_nonneg hx hu j) (hx.nonneg k))
  · exact le_rfl

def mismatch_nonneg_stmt : Prop :=
  ∀ {d} {x u : Vector d}, Law x → Law u → 0 ≤ mismatch x u

theorem mismatch_nonneg : mismatch_nonneg_stmt := by
  intro d x u hx hu
  unfold mismatch avg
  exact sum_nonneg (fun i _ => mul_nonneg (hu.nonneg i) (ratio_nonneg hx hu i))

def first_moment_stmt : Prop :=
  ∀ {d} {P : Table d} {x u : Vector d}, Game P → (∀ i, 0 < x i) → Law u →
    ∀ k, expectation P x (loss x u k) = risk P u k

theorem first_moment : first_moment_stmt := by
  intro d P x u hP hx hu k
  unfold loss
  rw [expected_hit hP k (fun j => ratio x u j / x k), flip_risk hP hu]
  unfold avg
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  calc
    _ = (x j * ratio x u j) * P j k := by
      have h := hx k
      field_simp
    _ = _ := by rw [ratio_eq hx]

def second_identity_stmt : Prop :=
  ∀ {d} {P : Table d} {x : Vector d}, Game P → ∀ (u : Vector d) k,
    expectation P x (fun i j b => (loss x u k i j b)^2) =
      x k * avg x (fun j => P j k * (ratio x u j / x k)^2)

theorem second_identity : second_identity_stmt := by
  intro d P x hP u k
  rw [← expected_hit hP k (fun j => (ratio x u j / x k)^2)]
  have h : ∀ i j b, b = 1 ∨ b = 0 → (loss x u k i j b)^2 =
      (if i = k then (1-b) * (ratio x u j / x k)^2 else 0) := by
    intro i j b hb
    by_cases hi : i = k <;> rcases hb with rfl|rfl <;> simp [loss, hi]
  unfold expectation
  have h1 := fun i j => h i j 1 (Or.inl rfl)
  have h0 := fun i j => h i j 0 (Or.inr rfl)
  simp only [h1, h0]

def sum_quotient_stmt : Prop :=
  ∀ {d} (v : Vector d) (b : ℝ), (∑ i, v i) / b = ∑ i, v i / b

theorem sum_quotient : sum_quotient_stmt := by
  intro d v b
  simp only [div_eq_mul_inv, sum_mul]

def weighted_square_stmt : Prop :=
  ∀ {d} {x : Vector d}, (∀ i, 0 < x i) → ∀ (u : Vector d) k,
    x k * avg x (fun j => (ratio x u j / x k)^2) = mismatch x u / x k

theorem weighted_square : weighted_square_stmt := by
  intro d x hx u k
  unfold mismatch avg
  rw [mul_sum, sum_quotient]
  apply sum_congr rfl
  intro j _
  calc
    _ = ((x j * ratio x u j) * ratio x u j)/x k := by
      have h := hx k
      field_simp
    _ = _ := by rw [ratio_eq hx]

def second_moment_stmt : Prop :=
  ∀ {d} {P : Table d} {x : Vector d}, Game P → Law x → (∀ i, 0 < x i) →
    ∀ (u : Vector d) k, expectation P x (fun i j b => (loss x u k i j b)^2) ≤
      mismatch x u / x k

theorem second_moment : second_moment_stmt := by
  intro d P x hP hx hpos u k
  rw [second_identity hP, ← weighted_square hpos]
  apply mul_le_mul_of_nonneg_left _ (hx.nonneg k)
  apply avg_order hx
  intro j
  have h : P j k ≤ 1 := by linarith only [hP.nonneg k j, hP.flip j k]
  exact mul_le_of_le_one_left (sq_nonneg _) h

def tangent_stmt : Prop :=
  ∀ {e y : ℝ}, 0 ≤ e → 0 ≤ y → 1/(1+e*y) ≤ 1-e*y+e^2*y^2

theorem tangent : tangent_stmt := by
  intro e y he hy
  apply (div_le_iff₀ (by positivity : 0 < 1+e*y)).2
  linarith only [mul_nonneg (pow_nonneg he 3) (pow_nonneg hy 3)]

def correction {d} (x u : Vector d) (a : ℝ) (k : Fin d) := 1/(1+a*ratio x u k)
def raw {d} (x u : Vector d) (a e : ℝ) (k : Fin d) : Event d :=
  fun i j b => (u k * correction x u a k) * (1/(1+e*loss x u k i j b))

def correction_range_stmt : Prop :=
  ∀ {d} {x u : Vector d} {a : ℝ}, Law x → Law u → 0 ≤ a →
    ∀ k, 0 ≤ correction x u a k ∧ correction x u a k ≤ 1

theorem correction_range : correction_range_stmt := by
  intro d x u a hx hu ha k
  have h := mul_nonneg ha (ratio_nonneg hx hu k)
  unfold correction
  exact ⟨(one_div_pos.mpr (by linarith)).le, (div_le_iff₀ (by linarith)).2 (by linarith)⟩

def reciprocal_moment_stmt : Prop :=
  ∀ {d} {P : Table d} {x u : Vector d} {e : ℝ}, Game P → Law x → Law u →
    (∀ i, 0 < x i) → 0 ≤ e → ∀ k,
    expectation P x (fun i j b => 1/(1+e*loss x u k i j b)) ≤
      1-e*risk P u k + e^2*(mismatch x u / x k)

theorem reciprocal_moment : reciprocal_moment_stmt := by
  intro d P x u e hP hx hu hpos he k
  calc
    _ ≤ expectation P x (fun i j b =>
          1-e*loss x u k i j b+e^2*(loss x u k i j b)^2) :=
      expected_order hP hx (fun i j b hb => tangent he (loss_nonneg hx hu k i j b hb))
    _ ≤ _ := by
      rw [expected_add, expected_sub, expected_const _ hx, expected_scale,
        first_moment hP hpos hu, expected_scale]
      exact add_le_add_left (mul_le_mul_of_nonneg_left (second_moment hP hx hpos u k)
        (sq_nonneg _)) _

def corrected_tangent_stmt : Prop :=
  ∀ {b c e r v : ℝ}, 0 ≤ b → b ≤ 1/4 → c = 1/(1+b) →
    0 ≤ e → e ≤ 1/4 → r ≤ 1 → 0 ≤ v →
    c * (1-e*r+v) ≤ 1-e*r - (3/5)*b + v

theorem corrected_tangent : corrected_tangent_stmt := by
  intro b c e r v hb hb' hc he he' hr hv
  rw [hc, one_div, inv_mul_eq_div]
  have hp : 0 < 1+b := by linarith
  apply (div_le_iff₀ hp).2
  have h : e*r ≤ 1/4 := (mul_le_of_le_one_right he hr).trans he'
  linarith only [hb, mul_le_mul_of_nonneg_left hb' hb,
    mul_le_mul_of_nonneg_left h hb, mul_nonneg hb hv]

def Cap {d} (x u : Vector d) (a e : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ e ∧ e ≤ 1/4 ∧ (∀ k, a*ratio x u k ≤ 1/4) ∧
    e^2*scaleSum x u ≤ a/4

def local_charge {d} (P : Table d) (x u : Vector d) (a e : ℝ) (k : Fin d) :=
  u k - e*(u k*risk P u k) - (3/5)*a*(u k*ratio x u k) + e^2*mismatch x u*ratio x u k

def loss_coordinate_stmt : Prop :=
  ∀ {d} {P : Table d} {x u : Vector d} {a e : ℝ}, Game P → Law x → Law u →
    (∀ i, 0 < x i) → Cap x u a e → ∀ k,
    expectation P x (raw x u a e k) ≤ local_charge P x u a e k

theorem loss_coordinate : loss_coordinate_stmt := by
  intro d P x u a e hP hx hu hpos hc k
  obtain ⟨ha,he,he',hsmall,_⟩ := hc
  have h := reciprocal_moment hP hx hu hpos he k
  have hv := mul_nonneg (sq_nonneg e)
    (div_nonneg (mismatch_nonneg hx hu) (hx.nonneg k))
  have g := corrected_tangent (mul_nonneg ha (ratio_nonneg hx hu k))
    (hsmall k) (show correction x u a k = 1/(1+a*ratio x u k) by rfl)
    he he' (risk_range hP hu k).2 hv
  unfold raw
  rw [expected_scale P x (fun i j b => 1/(1+e*loss x u k i j b))
    (u k * correction x u a k), mul_assoc]
  calc
    _ ≤ u k * (correction x u a k *
        (1-e*risk P u k + e^2*(mismatch x u / x k))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h
        (correction_range hx hu ha k).1) (hu.nonneg k)
    _ ≤ _ := by
      have h' := mul_le_mul_of_nonneg_left g (hu.nonneg k)
      unfold local_charge
      have heq : e^2*mismatch x u*ratio x u k = u k*(e^2*(mismatch x u/x k)) := by
        unfold ratio
        ring
      rw [heq]
      linarith only [h']

def sum_charge_stmt : Prop :=
  ∀ {d} {P : Table d} {u : Vector d}, Game P → Law u → ∀ (x : Vector d) (a e : ℝ),
    ∑ k, local_charge P x u a e k =
      1-e/2-(3/5)*a*mismatch x u+e^2*mismatch x u*scaleSum x u

theorem sum_charge : sum_charge_stmt := by
  intro d P u hP hu x a e
  have h : ∑ k, u k * risk P u k = 1/2 := fair_duel hP hu
  simp only [local_charge, sum_add_distrib, sum_sub_distrib, ← mul_sum, hu.total, h,
    mismatch, avg, scaleSum]
  ring

/-- Conditional drift for a complete round before the upward rounding.
There is no equilibrium assumption on either input distribution. -/
def loss_budget_stmt : Prop :=
  ∀ {d} {P : Table d} {x u : Vector d} {a e : ℝ},
    Game P → Law x → Law u → (∀ i, 0 < x i) → Cap x u a e →
    expectation P x (fun i j b => ∑ k, raw x u a e k i j b) ≤
      1-e/2-(7/20)*a*mismatch x u

theorem loss_budget : loss_budget_stmt := by
  intro d P x u a e hP hx hu hpos hc
  have h := mul_le_mul_of_nonneg_left hc.2.2.2.2 (mismatch_nonneg hx hu)
  rw [expected_sum]
  calc
    _ ≤ ∑ k, local_charge P x u a e k :=
      sum_le_sum (fun k _ => loss_coordinate hP hx hu hpos hc k)
    _ ≤ _ := by
      rw [sum_charge hP hu]
      linarith only [h]

def grid_budget_stmt : Prop :=
  ∀ {d} {P : Table d} {x u : Vector d} {a e : ℝ},
    Game P → Law x → Law u → (∀ i, 0 < x i) → Cap x u a e →
    ∀ (v : Fin d → Event d) (w : ℝ),
      (∀ k i j b, b = 1 ∨ b = 0 → v k i j b ≤ raw x u a e k i j b + w) →
      expectation P x (fun i j b => ∑ k, v k i j b) ≤ 1-e/2+(d : ℝ)*w

theorem grid_budget : grid_budget_stmt := by
  intro d P x u a e hP hx hu hpos hc v w hv
  have h := loss_budget hP hx hu hpos hc
  have hm := mul_nonneg hc.1 (mismatch_nonneg hx hu)
  calc
    _ ≤ expectation P x (fun i j b => (∑ k, raw x u a e k i j b) + (d : ℝ)*w) := by
      apply expected_order hP hx
      intro i j b hb
      have hs := sum_le_sum (s := univ) (fun k _ => hv k i j b hb)
      simpa only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using hs
    _ ≤ _ := by
      rw [expected_add, expected_const _ hx]
      linarith only [h, hm]

def scalar_growth_stmt : Prop :=
  ∀ {b : ℝ}, 0 ≤ b → ∀ m : ℕ, 1+(m : ℝ)*b ≤ (1+b)^m

theorem scalar_growth : scalar_growth_stmt := by
  intro b hb m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_add, Nat.cast_one, pow_succ]
    have h := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1+b)
    linarith only [h, mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg b)]

def comparator_product_stmt : Prop :=
  ∀ {u z z' w b e l : ℝ} {m : ℕ}, 0 < u → 0 < z → 0 ≤ b → 0 ≤ e → 0 ≤ l →
    z*(1+b) ≤ z' → u/(1+(m : ℝ)*b) * (1/(1+e*l)) ≤ w →
    u/w * (z/z')^m ≤ 1+e*l

theorem comparator_product : comparator_product_stmt := by
  intro u z z' w b e l m hu hz hb he hl hstep hround
  have hz' : 0 < z' := lt_of_lt_of_le (by positivity) hstep
  have hw : 0 < w := lt_of_lt_of_le (by positivity) hround
  have hc : u ≤ (1+e*l)*w*(1+(m : ℝ)*b) := by
    rw [mul_one_div, div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)] at hround
    linarith only [hround]
  rw [div_pow, div_mul_div_comm, div_le_iff₀ (by positivity)]
  have hs := pow_le_pow_left₀ (by positivity) hstep m
  rw [mul_pow] at hs
  have hm := mul_le_mul_of_nonneg_left (scalar_growth hb m) (pow_pos hz m).le
  have hp := mul_le_mul_of_nonneg_left (hm.trans hs) (by positivity : 0 ≤ (1+e*l)*w)
  linarith only [hp, mul_le_mul_of_nonneg_right hc (pow_pos hz m).le]

def inverse_budget_stmt : Prop :=
  ∀ {d} {P : Table d} {x u : Vector d}, Game P → Law x → Law u → (∀ i, 0 < x i) →
    ∀ (k : Fin d) {m : ℕ} {e z z' b : ℝ} (v : Event d),
    0 < u k → 0 < z → 0 ≤ b → 0 ≤ e → z*(1+b) ≤ z' →
    (∀ i j y, y = 1 ∨ y = 0 →
      u k/(1+(m : ℝ)*b) * (1/(1+e*loss x u k i j y)) ≤ v i j y) →
    expectation P x (fun i j y => u k/v i j y * (z/z')^m) ≤ 1+e*risk P u k

theorem inverse_budget : inverse_budget_stmt := by
  intro d P x u hP hx hu hx' k m e z z' b v hk hz hb he hstep hround
  calc
    _ ≤ expectation P x (fun i j y => 1+e*loss x u k i j y) :=
      expected_order hP hx fun i j y hy =>
        comparator_product hk hz hb he (loss_nonneg hx hu k i j y hy)
          hstep (hround i j y hy)
    _ = _ := by
      rw [expected_add, expected_const _ hx, expected_scale, first_moment hP hx' hu]

def floorMass {d} (x u : Vector d) : ℝ :=
  (d : ℝ) + ∑ i, (⌊ratio x u i⌋₊ : ℝ)

def floor_lower_stmt : Prop :=
  ∀ {d} (x u : Vector d), (d : ℝ) ≤ floorMass x u ∧ scaleSum x u ≤ floorMass x u

theorem floor_lower : floor_lower_stmt := by
  intro d x u
  constructor
  · unfold floorMass
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => Nat.cast_nonneg _)
  · have h : ∀ i, ratio x u i ≤ 1 + (⌊ratio x u i⌋₊ : ℝ) := by
      intro i
      linarith only [Nat.lt_floor_add_one (ratio x u i)]
    have hs := sum_le_sum (s := univ) (fun i _ => h i)
    simpa only [scaleSum, floorMass, sum_add_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] using hs

def floor_upper_stmt : Prop :=
  ∀ {d} {x u : Vector d}, Law x → Law u → floorMass x u ≤ (d : ℝ) + scaleSum x u

theorem floor_upper : floor_upper_stmt := by
  intro d x u hx hu
  exact add_le_add_left (sum_le_sum fun i _ => Nat.floor_le (ratio_nonneg hx hu i)) _

def ratio_cap_stmt : Prop :=
  ∀ {d} {x u : Vector d}, Law x → Law u → ∀ i, ratio x u i ≤ floorMass x u

theorem ratio_cap : ratio_cap_stmt := by
  intro d x u hx hu i
  have h : ratio x u i ≤ scaleSum x u :=
    single_le_sum (f := ratio x u) (fun j _ => ratio_nonneg hx hu j) (mem_univ i)
  exact h.trans (floor_lower x u).2

def step (t F : ℝ) := 1/(4*t*F)
def coeff (s t F : ℝ) := s^2 * step t F / t

def step_pos_stmt : Prop :=
  ∀ {t F : ℝ}, 0 < t → 0 < F → 0 < step t F

theorem step_pos : step_pos_stmt := by
  intro t F ht hf
  unfold step
  positivity

def step_identity_stmt : Prop :=
  ∀ {t F : ℝ}, 0 < t → 0 < F → 4*t*F*step t F = 1

theorem step_identity : step_identity_stmt := by
  intro t F ht hf
  unfold step
  field_simp

def matched_step_stmt : Prop :=
  ∀ {t F : ℝ}, 0 < t → 0 < F → ∀ s : ℝ, 4*F*(s*step t F)^2 = coeff s t F

theorem matched_step : matched_step_stmt := by
  intro t F ht hf s
  unfold coeff step
  field_simp

def step_controls_stmt : Prop :=
  ∀ {s t F : ℝ}, 0 < s → s ≤ t → 1 ≤ F →
    s * step t F ≤ 1/4 ∧ coeff s t F * F ≤ 1/4

theorem step_controls : step_controls_stmt := by
  intro s t F hs hst hf
  have ht := hs.trans_le hst
  have hf' : 0 < F := by linarith only [hf]
  constructor
  · unfold step
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith only [hst, mul_le_mul_of_nonneg_left hf ht.le]
  · have h := pow_le_pow_left₀ hs.le hst 2
    unfold coeff step
    field_simp
    linarith only [h]

def valid_cap_stmt : Prop :=
  ∀ {d} {x u : Vector d} {s t : ℝ}, 0 < d → Law x → Law u → 0 < s → s ≤ t →
    Cap x u (coeff s t (floorMass x u)) (s*step t (floorMass x u))

theorem valid_cap : valid_cap_stmt := by
  intro d x u s t hd hx hu hs hst
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from hd)
  have hf := hd'.trans (floor_lower x u).1
  have hf' := zero_lt_one.trans_le hf
  have ht := hs.trans_le hst
  have h := step_pos ht hf'
  have ha : 0 ≤ coeff s t (floorMass x u) := div_nonneg (mul_nonneg (sq_nonneg _) h.le) ht.le
  obtain ⟨hc,hr⟩ := step_controls hs hst hf
  refine ⟨ha, (mul_pos hs h).le, hc, ?_, ?_⟩
  · intro i
    exact (mul_le_mul_of_nonneg_left (ratio_cap hx hu i) ha).trans hr
  · have hg := mul_le_mul_of_nonneg_left (floor_lower x u).2 (sq_nonneg (s*step t (floorMass x u)))
    linarith only [hg, matched_step ht hf' s]

def actual_round_stmt : Prop :=
  ∀ {d} {P : Table d} {x u : Vector d} {s t : ℝ},
    0 < d → Game P → Law x → Law u → (∀ i, 0 < x i) → 0 < s → s ≤ t →
    expectation P x (fun i j b => ∑ k,
      raw x u (coeff s t (floorMass x u)) (s*step t (floorMass x u)) k i j b) ≤
        1-s*step t (floorMass x u)/2

theorem actual_round : actual_round_stmt := by
  intro d P x u s t hd hP hx hu hpos hs hst
  have hc := valid_cap hd hx hu hs hst
  have h := loss_budget hP hx hu hpos hc
  linarith only [h, mul_nonneg hc.1 (mismatch_nonneg hx hu)]

/-! Growth of the masses. -/

def log_inc_stmt : Prop :=
  ∀ {z Z b : ℝ}, 0 < z → 0 ≤ b → b ≤ 1/4 → z*(1+b) ≤ Z →
    (4/5)*b ≤ Real.log Z - Real.log z

theorem log_inc : log_inc_stmt := by
  intro z Z b hz hb hu hg
  have hp : 0 < 1+b := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h
  have hv := mul_le_mul_of_nonneg_left h hp.le
  rw [mul_sub, mul_inv_cancel₀ hp.ne', mul_one] at hv
  have hm : 4/5*b ≤ Real.log (1+b) := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [hv, mul_le_mul_of_nonneg_left hu hb]
  have hlog := Real.log_le_log (mul_pos hz hp) hg
  rw [Real.log_mul hz.ne' hp.ne'] at hlog
  linarith only [hlog, hm]

def coord_growth_stmt : Prop :=
  ∀ {d} {x u z Z : Vector d} {t h : ℝ}, 0 < t → 0 ≤ h →
    Law x → Law u → (∀ i, 0 < z i) →
    (∀ i, h/t*ratio x u i ≤ 1/4) →
    (∀ i, z i*(1+h/t*ratio x u i) ≤ Z i) →
    (4/5)*(h/t)*scaleSum x u ≤ ∑ i, (Real.log (Z i)-Real.log (z i))

theorem coord_growth : coord_growth_stmt := by
  intro d x u z Z t h ht hh hx hu hz hb hstep
  unfold scaleSum
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_assoc]
  exact log_inc (hz i) (mul_nonneg (div_nonneg hh ht.le) (ratio_nonneg hx hu i)) (hb i) (hstep i)

def coordinate_relation_stmt : Prop :=
  ∀ {z h t x u : ℝ}, 0 < z → 0 < t → x = z/t →
    z*(1+h/t*(u/x)) = z+h*u

theorem coordinate_relation : coordinate_relation_stmt := by
  intro z h t x u hz ht he
  rw [he]
  field_simp

def step_clock_stmt : Prop :=
  ∀ {t F : ℝ}, 1 ≤ t → 1 ≤ F → step t F / t ≤ 1/4 ∧
    (4/5)*(step t F/t) * F = 1/(5*t^2)

theorem step_clock : step_clock_stmt := by
  intro t F ht hf
  have ht' := zero_lt_one.trans_le ht
  have hf' := zero_lt_one.trans_le hf
  constructor
  · have h := (step_controls zero_lt_one ht hf).1
    apply (div_le_iff₀ ht').2
    linarith only [h, ht]
  · unfold step
    field_simp

def potential {d} (z : Vector d) (t : ℝ) :=
  (d : ℝ)*Real.log t + ∑ i, Real.log (z i)

def one_tick_stmt : Prop :=
  ∀ {d} {x u z Z : Vector d} {t T : ℝ}, 0 < d → 1 ≤ t → Law x → Law u →
    (∀ i, 0 < z i) → (∀ i, x i = z i/t) →
    (∀ i, z i + step t (floorMass x u)*u i ≤ Z i) →
    t + step t (floorMass x u) ≤ T →
    1/(5*t^2) ≤ potential Z T - potential z t

theorem one_tick : one_tick_stmt := by
  intro d x u z Z t T hd ht hx hu hz he hg hT
  let F := floorMass x u
  let h := step t F
  have ht' := zero_lt_one.trans_le ht
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from hd)
  have hf : 1 ≤ F := hd'.trans (floor_lower x u).1
  have hp : 0 < h := step_pos ht' (zero_lt_one.trans_le hf)
  have hk := div_nonneg hp.le ht'.le
  obtain ⟨hb,hid⟩ := step_clock ht hf
  have hmax : ∀ i, h/t*ratio x u i ≤ 1/4 := by
    have H := (step_controls zero_lt_one ht hf).2
    rw [coeff, one_pow, one_mul] at H
    intro i
    exact (mul_le_mul_of_nonneg_left (ratio_cap hx hu i) hk).trans H
  have hs : ∀ i, z i*(1+h/t*ratio x u i) ≤ Z i := by
    intro i
    unfold ratio
    rw [coordinate_relation (hz i) ht' (he i)]
    exact hg i
  have hc := coord_growth ht' hp.le hx hu hz hmax hs
  rw [sum_sub_distrib] at hc
  have hmass : t*(1+h/t) ≤ T := by
    rw [mul_add, mul_one, mul_div_cancel₀ _ ht'.ne']
    exact hT
  have hl := mul_le_mul_of_nonneg_left (log_inc ht' hk hb hmass) (Nat.cast_nonneg (α := ℝ) d)
  have hh : (4/5)*(h/t)*F ≤ (4/5)*(h/t)*((d : ℝ)+scaleSum x u) :=
    mul_le_mul_of_nonneg_left (floor_upper hx hu) (by positivity)
  change (4/5)*(h/t)*F = 1/(5*t^2) at hid
  unfold potential
  linarith only [hid, hh, hl, hc]

def log_plane_stmt : Prop :=
  ∀ {y b : ℝ}, 0 < b → 0 < y → b*(Real.log y-Real.log b) ≤ y-b

theorem log_plane : log_plane_stmt := by
  intro y b hb hy
  have h := Real.log_le_sub_one_of_pos (div_pos hy hb)
  rw [Real.log_div hy.ne' hb.ne'] at h
  have h' := mul_le_mul_of_nonneg_left h hb.le
  rw [mul_sub b (y/b) 1, mul_div_cancel₀ _ hb.ne', mul_one] at h'
  exact h'

def log_mass_stmt : Prop :=
  ∀ {d} {z : Vector d} {t : ℝ}, 0 < d → 0 < t → (∀ i, 0 < z i) →
    ∑ i, z i = t → ∑ i, Real.log (z i) ≤ (d : ℝ)*Real.log (t/d)

theorem log_mass : log_mass_stmt := by
  intro d z t hd ht hz he
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hb := div_pos ht hd'
  have h := sum_le_sum (s := univ) (fun i _ => log_plane hb (hz i))
  simp only [← mul_sum, sum_sub_distrib, he, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_div_cancel₀ _ hd'.ne'] at h
  apply le_of_mul_le_mul_left _ hb
  linarith only [h]

def start_mass {d : ℕ} (s : ℝ) : Vector d := fun _ => s/d

def end_bound_stmt : Prop :=
  ∀ {d} {z : Vector d} {s t : ℝ}, 0 < d → 0 < s → 0 < t → (∀ i, 0 < z i) →
    ∑ i, z i = t →
    potential z t - potential (start_mass (d := d) s) s ≤ 2*(d : ℝ)*Real.log (t/s)

theorem end_bound : end_bound_stmt := by
  intro d z s t hd hs ht hz he
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have h := log_mass hd ht hz he
  unfold potential start_mass
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Real.log_div hs.ne' hd'.ne',
    Real.log_div ht.ne' hs.ne']
  rw [Real.log_div ht.ne' hd'.ne'] at h
  linarith only [h]

def telescope_steps_stmt : Prop :=
  ∀ (y : ℕ → ℝ) (n : ℕ) (b : ℝ),
    (∀ j, j < n → b ≤ y (j+1)-y j) → (n : ℝ)*b ≤ y n-y 0

theorem telescope_steps : telescope_steps_stmt := by
  intro y n b
  induction n with
  | zero => simp
  | succ n ih =>
    intro h
    have h' := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [h', h n n.lt_succ_self]

def elapsed_stmt : Prop :=
  ∀ {d} (z : ℕ → Vector d) (t : ℕ → ℝ) (n : ℕ),
    0 < d → (∀ j, 0 < t j) → z 0 = start_mass (t 0) →
    (∀ i, 0 < z n i) → ∑ i, z n i = t n →
    (∀ j, j < n → t j ≤ t n) →
    (∀ j, j < n → 1/(5*(t j)^2) ≤ potential (z (j+1)) (t (j+1))-potential (z j) (t j)) →
    (n : ℝ) ≤ 10*d*(t n)^2*Real.log (t n/t 0)

theorem elapsed : elapsed_stmt := by
  intro d z t n hd ht h0 hz he hmax hstep
  have h : (n : ℝ)*(1/(5*(t n)^2)) ≤ potential (z n) (t n)-potential (z 0) (t 0) := by
    refine telescope_steps (fun j => potential (z j) (t j)) n _ ?_
    intro j hj
    have hle := pow_le_pow_left₀ (ht j).le (hmax j hj) 2
    exact (one_div_le_one_div_of_le (mul_pos (by norm_num) (pow_pos (ht j) 2))
      (mul_le_mul_of_nonneg_left hle (by norm_num))).trans (hstep j hj)
  rw [h0, mul_one_div] at h
  have h' := h.trans (end_bound hd (ht 0) (ht n) hz he)
  rw [div_le_iff₀ (mul_pos (by norm_num) (pow_pos (ht n) 2))] at h'
  linarith only [h']

def movement_coordinate_stmt : Prop :=
  ∀ {z Z t T : ℝ}, 0 ≤ z → z ≤ Z → 0 < t → t ≤ T →
    |Z/T-z/t| ≤ (Z-z)/T + z*(1/t-1/T)

theorem movement_coordinate : movement_coordinate_stmt := by
  intro z Z t T hz he ht hl
  have hT := lt_of_lt_of_le ht hl
  have hp := div_nonneg (sub_nonneg.mpr he) hT.le
  have hq := mul_nonneg hz (sub_nonneg.mpr (one_div_le_one_div_of_le ht hl))
  rw [abs_le]
  rw [sub_div] at hp ⊢
  rw [mul_sub, mul_one_div, mul_one_div] at hq ⊢
  constructor <;> linarith only [hp, hq]

def movement_bound_stmt : Prop :=
  ∀ {d} {z Z : Vector d} {t T : ℝ}, (∀ i, 0 ≤ z i) → (∀ i, z i ≤ Z i) →
    0 < t → t ≤ T → ∑ i, z i = t → ∑ i, Z i = T →
    ∑ i, |Z i/T-z i/t| ≤ 2*(Real.log T-Real.log t)

theorem movement_bound : movement_bound_stmt := by
  intro d z Z t T hz he ht hl hs hs'
  have hT := ht.trans_le hl
  have h := sum_le_sum (s := univ) (fun i _ => movement_coordinate (hz i) (he i) ht hl)
  rw [sum_add_distrib, ← sum_quotient, sum_sub_distrib, ← sum_mul, hs, hs'] at h
  have hr : (T-t)/T + t*(1/t-1/T) = 2*(T-t)/T := by
    field_simp
    ring
  rw [hr] at h
  apply h.trans
  apply (div_le_iff₀ hT).2
  linarith only [log_plane hT ht]

/-! Posterior labels on two independent samples from a mixture. -/

def middle {d} (x y : Vector d) : Vector d := fun i => (x i + y i)/2
def tag (a b : ℝ) := a/(a+b)

def tagged_draw_stmt : Prop :=
  ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
    ((a+b)/2)*tag a b = a/2 ∧ ((a+b)/2)*tag b a = b/2

theorem tagged_draw : tagged_draw_stmt := by
  intro a b ha hb
  unfold tag
  rcases (add_nonneg ha hb).eq_or_lt with h|h
  · have l : a = 0 := by linarith
    have r : b = 0 := by linarith
    simp [l,r]
  · rw [add_comm b a]
    constructor <;> field_simp

def tagged_reverse_stmt : Prop :=
  ∀ {a b p q : ℝ}, p+q = 1 →
    (a/2)*(b/2)*p+(b/2)*(a/2)*(1-q)=a*b*p/2

theorem tagged_reverse : tagged_reverse_stmt := by
  intro a b p q h
  rw [show 1-q = p by linarith]
  ring

def tag_pair_stmt : Prop :=
  ∀ {d} {P : Table d} {x y : Vector d}, Game P → Law x → Law y → ∀ i j,
    (middle x y i * tag (x i) (y i)) * (middle x y j * tag (y j) (x j)) * P i j +
    (middle x y j * tag (y j) (x j)) * (middle x y i * tag (x i) (y i)) * (1-P j i)
      = x i*y j*P i j/2

theorem tag_pair : tag_pair_stmt := by
  intro d P x y hP hx hy i j
  unfold middle
  rw [(tagged_draw (hx.nonneg i) (hy.nonneg i)).1, (tagged_draw (hx.nonneg j) (hy.nonneg j)).2]
  exact tagged_reverse (hP.flip i j)

def middle_law_stmt : Prop :=
  ∀ {d} {x y : Vector d}, Law x → Law y → Law (middle x y)

theorem middle_law : middle_law_stmt := by
  intro d x y hx hy
  constructor
  · intro i
    exact div_nonneg (add_nonneg (hx.nonneg i) (hy.nonneg i)) (by norm_num)
  · unfold middle
    rw [← sum_quotient, sum_add_distrib, hx.total, hy.total]
    norm_num

def middle_reward_stmt : Prop :=
  ∀ {d} (P : Table d) (x y : Vector d) (i : Fin d),
    win P (middle x y) i = (win P x i + win P y i)/2

theorem middle_reward : middle_reward_stmt := by
  intro d P x y i
  unfold win avg middle
  rw [← sum_add_distrib, sum_quotient]
  exact sum_congr rfl (fun j _ => by ring)

def middle_gap_stmt : Prop :=
  ∀ {d} {P : Table d} {x y : Vector d} {g : ℝ}, Game P → Law x → Law y →
    (∀ i j, avg x (fun a => 1/2-P a j) - avg y (fun b => 1/2-P i b) ≤ g) →
    ∀ k, win P (middle x y) k - 1/2 ≤ g/2

theorem middle_gap : middle_gap_stmt := by
  intro d P x y g hP hx hy h k
  have hk := h k k
  rw [avg_sub, avg_const hx, ← flip_risk hP hx, avg_sub, avg_const hy] at hk
  rw [middle_reward]
  unfold risk win at hk
  unfold win
  linarith only [hk]

/-! Tests for a hidden superior action, including a pure equilibrium. -/

def planted {d} (a : Fin d) (g : ℝ) : Table d := fun i j =>
  1/2 + (if i = a then g else 0) - (if j = a then g else 0)

def planted_game_stmt : Prop :=
  ∀ {d} (a : Fin d) {g : ℝ}, 0 ≤ g → g ≤ 1/2 → Game (planted a g)

theorem planted_game : planted_game_stmt := by
  intro d a g hg hu
  constructor
  · intro i j
    unfold planted
    split <;> split <;> linarith
  · intro i j
    unfold planted
    ring

def planted_gap_stmt : Prop :=
  ∀ {d} {x : Vector d}, Law x → ∀ a g, win (planted a g) x a - 1/2 = g*(1-x a)

theorem planted_gap : planted_gap_stmt := by
  intro d x hx a g
  unfold win planted
  rw [if_pos rfl, avg_sub, avg_const hx]
  have h : avg x (fun j => if j = a then g else 0) = x a * g := by
    simp [avg, mul_ite]
  rw [h]
  ring

def count_coeff_stmt : Prop :=
  ∀ {M T d g L : ℝ}, 0 ≤ M → 0 < d → 0 ≤ T → M*d ≤ 4*T → 64*g^2*T ≤ d*L →
    3*g^2*M ≤ (3/16)*L

theorem count_coeff : count_coeff_stmt := by
  intro M T d g L _ hd _ h hg
  apply le_of_mul_le_mul_left _ hd
  linarith only [hg, mul_le_mul_of_nonneg_left h (sq_nonneg g)]

def incompatibility_stmt : Prop :=
  ∀ {h L : ℝ}, 0 < L → L/4 ≤ h → h ≤ (3/16)*L → False

theorem incompatibility : incompatibility_stmt := by
  intro h L hp hlo hhi
  linarith

/-! The tester construction. Index testers together, including both
orientations of each row. A row is evaluated against the same target q. -/

def tested {n d} (H : Fin n → Vector d) (q : Vector d) (a : Fin n) (i : Fin d) :=
  1 + (H a i - avg q (H a))/2

def tester_pay {n d} (H : Fin n → Vector d) (q y : Vector d) (b : ℝ) (a : Fin n) :=
  avg y (tested H q a) - b

def variable_pay {n d} (H : Fin n → Vector d) (q : Vector d) (w : Vector n)
    (b : ℝ) (i : Fin d) :=
  b - avg w (fun a => tested H q a i)

def bounded {n d} (H : Fin n → Vector d) := ∀ a i, |H a i| ≤ 1

def test_mean_stmt : Prop :=
  ∀ {n d} {H : Fin n → Vector d} {q : Vector d}, Law q → ∀ a, avg q (tested H q a) = 1

theorem test_mean : test_mean_stmt := by
  intro n d H q hq a
  have he : tested H q a =
      fun i => (1-avg q (H a)/2)+(1/2)*H a i := by
    funext i
    unfold tested
    ring
  rw [he, avg_add, avg_const hq, avg_scale]
  ring

def test_range_stmt : Prop :=
  ∀ {n d} {H : Fin n → Vector d} {q : Vector d},
    Law q → bounded H → ∀ a i, 0 ≤ tested H q a i ∧ tested H q a i ≤ 2

theorem test_range : test_range_stmt := by
  intro n d H q hq hb a i
  have hl : -1 ≤ avg q (H a) := (avg_const hq (-1)).symm.le.trans
    (avg_order hq (fun j => (abs_le.mp (hb a j)).1))
  have hu : avg q (H a) ≤ 1 := (avg_order hq (fun j => (abs_le.mp (hb a j)).2)).trans
    (avg_const hq 1).le
  unfold tested
  obtain ⟨h,h'⟩ := abs_le.mp (hb a i)
  constructor <;> linarith only [hl, hu, h, h']

def variable_mean_stmt : Prop :=
  ∀ {n d} {q : Vector d}, Law q → ∀ (H : Fin n → Vector d) (w : Vector n) (b : ℝ),
    avg q (variable_pay H q w b) = b-∑ a, w a

theorem variable_mean : variable_mean_stmt := by
  intro n d q hq H w b
  unfold variable_pay
  rw [avg_sub, avg_const hq, ← avg_swap w q (tested H q)]
  have ht : (fun i => avg q (tested H q i)) = fun _ => 1 := funext (test_mean (H := H) hq)
  rw [ht]
  simp [avg]

def tester_expression_stmt : Prop :=
  ∀ {n d} (H : Fin n → Vector d) (q y : Vector d) (b v : ℝ),
    ∑ i, y i = v → ∀ a, tester_pay H q y b a = v-b + (avg y (H a)-v*avg q (H a))/2

theorem tester_expression : tester_expression_stmt := by
  intro n d H q y b v hy a
  have he : tested H q a =
      fun i => (1-avg q (H a)/2)+(1/2)*H a i := by
    funext i
    unfold tested
    ring
  rw [tester_pay, he, avg_add, avg_scale]
  have h : ∀ c : ℝ, avg y (fun _ => c) = v*c := by
    intro c
    unfold avg
    rw [← sum_mul, hy]
  rw [h]
  ring

def test_guarantee {n d} (H : Fin n → Vector d) (q y : Vector d)
    (w : Vector n) (b e : ℝ) : Prop :=
  (∀ i, variable_pay H q w b i ≤ 4*e) ∧
  ((∑ a, w a) - (∑ i, y i) ≤ 4*e) ∧ (∀ a, tester_pay H q y b a ≤ 4*e)

def paired {n d} (H : Fin n → Vector d) := ∀ a, ∃ a', ∀ i, H a' i = -H a i

def variable_constraint_stmt : Prop :=
  ∀ {n d} {q y : Vector d} {H : Fin n → Vector d} {w : Vector n} {b e : ℝ},
    Law q → test_guarantee H q y w b e → b-(∑ a, w a) ≤ 4*e

theorem variable_constraint : variable_constraint_stmt := by
  intro n d q y H w b e hq ht
  rw [← variable_mean hq H w b]
  exact (avg_order hq ht.1).trans (avg_const hq (4*e)).le

def mass_constraint_stmt : Prop :=
  ∀ {n d} {q y : Vector d} {H : Fin n → Vector d} {w : Vector n} {b e : ℝ},
    Law q → test_guarantee H q y w b e → (∑ i, y i)+(∑ a, w a)+b = 1 →
    e ≤ 1/48 → 1/4 ≤ ∑ i, y i

theorem mass_constraint : mass_constraint_stmt := by
  intro n d q y H w b e hq ht he hu
  linarith only [he, hu, ht.2.1, variable_constraint hq ht]

def offset_limit_stmt : Prop :=
  ∀ {n d} {q y : Vector d} {H : Fin n → Vector d} {w : Vector n} {b e : ℝ},
    Law q → test_guarantee H q y w b e → ∀ a,
    avg y (H a)-(∑ i, y i)*avg q (H a) ≤ 24*e

theorem offset_limit : offset_limit_stmt := by
  intro n d q y H w b e hq ht a
  have h := ht.2.2 a
  rw [tester_expression H q y b _ rfl] at h
  linarith only [h, variable_constraint hq ht, ht.2.1]

def offset_abs_stmt : Prop :=
  ∀ {n d} {q y : Vector d} {H : Fin n → Vector d} {w : Vector n} {b e : ℝ},
    Law q → paired H → test_guarantee H q y w b e → ∀ a,
    |avg y (H a)-(∑ i, y i)*avg q (H a)| ≤ 24*e

theorem offset_abs : offset_abs_stmt := by
  intro n d q y H w b e hq hp ht a
  obtain ⟨a',hh⟩ := hp a
  have neg : ∀ v, avg v (H a') = -avg v (H a) := by
    intro v
    simp [avg, hh, mul_neg, sum_neg_distrib]
  have h := offset_limit hq ht a'
  rw [neg, neg] at h
  exact abs_le.mpr ⟨by linarith only [h], offset_limit hq ht a⟩

def separated_tests_stmt : Prop :=
  ∀ {n d} {q q' y : Vector d} {H : Fin n → Vector d} {w : Vector n} {b e : ℝ},
    Law q → Law q' → paired H → (∑ i, y i)+(∑ a, w a)+b = 1 →
    0 ≤ e → e ≤ 1/48 → test_guarantee H q y w b e → test_guarantee H q' y w b e →
    ∀ a, |avg q (H a) - avg q' (H a)| ≤ 192*e

theorem separated_tests : separated_tests_stmt := by
  intro n d q q' y H w b e hq hq' hp he hlo hu ht ht' a
  have hm := mass_constraint hq ht he hu
  have hm' : 0 < ∑ i, y i := by linarith only [hm]
  have ha := mul_le_mul_of_nonneg_right hm hlo
  obtain ⟨h₁,h₂⟩ := abs_le.mp (offset_abs hq hp ht a)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (offset_abs hq' hp ht' a)
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ hm' <;> linarith only [ha, h₁, h₂, h₃, h₄]

/-- A non-uniform played policy and a boundary equilibrium in the same game. -/
def exampleX : Vector 2 := fun i => if i = 0 then 1/4 else 3/4
def exampleU : Vector 2 := fun i => if i = 0 then 2/3 else 1/3

def example_inputs_stmt : Prop :=
  Law exampleX ∧ Law exampleU ∧ (∀ i, 0 < exampleX i) ∧
    Game (planted (0 : Fin 2) (1/4))

theorem example_inputs : example_inputs_stmt := by
  refine ⟨⟨?_,?_⟩, ⟨?_,?_⟩, ?_, planted_game _ (by norm_num) (by norm_num)⟩
  · intro i
    fin_cases i <;> norm_num [exampleX]
  · norm_num [Fin.sum_univ_two, exampleX]
  · intro i
    fin_cases i <;> norm_num [exampleU]
  · norm_num [Fin.sum_univ_two, exampleU]
  · intro i
    fin_cases i <;> norm_num [exampleX]

def gap_and_mismatch_stmt : Prop :=
  win (planted (0 : Fin 2) (1/4)) exampleX 0 - 1/2 = 3/16 ∧
    mismatch exampleX exampleU = 52/27

theorem gap_and_mismatch : gap_and_mismatch_stmt := by
  constructor
  · rw [planted_gap example_inputs.1]
    norm_num [exampleX]
  · norm_num [mismatch, avg, ratio, exampleX, exampleU, Fin.sum_univ_two]

def example_round_stmt : Prop :=
  expectation (planted (0 : Fin 2) (1/4)) exampleX
    (fun i j b => ∑ k, raw exampleX exampleU (1/16) (1/16) k i j b) ≤ 31/32

theorem example_round : example_round_stmt := by
  obtain ⟨hx,hu,hp,hP⟩ := example_inputs
  have hc : Cap exampleX exampleU (1/16) (1/16) := by
    refine ⟨by norm_num,by norm_num,by norm_num,?_,?_⟩
    · intro k
      fin_cases k <;> norm_num [ratio, exampleX, exampleU]
    · norm_num [scaleSum, Fin.sum_univ_two, ratio, exampleX, exampleU]
  have h := loss_budget hP hx hu hp hc
  rw [gap_and_mismatch.2] at h
  unfold example_round_stmt
  exact h.trans (by norm_num)

def signs : Fin 2 → Vector 2 := fun i j => if i = j then 1 else -1

def paired_example_stmt : Prop :=
  bounded signs ∧ paired signs ∧
    test_guarantee signs (fun _ => 1/2) (fun _ => 1/6) (fun _ => 1/6) (1/3) 0

theorem paired_example : paired_example_stmt := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    unfold signs
    split <;> norm_num
  · intro i
    fin_cases i
    · refine ⟨1, ?_⟩
      intro j
      fin_cases j <;> norm_num [signs]
    · refine ⟨0, ?_⟩
      intro j
      fin_cases j <;> norm_num [signs]
  · refine ⟨?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num [variable_pay, tested, avg, signs, Fin.sum_univ_two]
    · norm_num [Fin.sum_univ_two]
    · intro a
      fin_cases a <;> norm_num [tester_pay, tested, avg, signs, Fin.sum_univ_two]

def cycle_accuracy_stmt : Prop :=
  ∀ {x y z t e : ℝ}, x+y+z = 1 → 1/2 ≤ t → t ≤ 1 → 0 ≤ e → e ≤ 1/64 →
    y-t*z ≤ 2*e → z-x ≤ 2*e → t*x-y ≤ 2*e →
    1/4 ≤ z ∧ |y/z-t| ≤ 32*e

theorem cycle_accuracy : cycle_accuracy_stmt := by
  intro x y z t e h ht hu he he' a b c
  have h1 := mul_le_mul_of_nonneg_left b (by linarith : 0 ≤ t)
  have h2 := mul_le_mul_of_nonneg_right hu he
  have hy : -8*e ≤ y-t*z := by linarith only [h1, h2, c, he]
  have hz : z-x ≥ -8*e := by
    by_contra hneg
    have hx : 8*e < x-z := by linarith
    linarith only [mul_lt_mul_of_pos_left hx (by linarith : 0 < t),
      mul_le_mul_of_nonneg_right ht he, a, c]
  have hb : 1/4 ≤ z := by
    by_contra hneg
    have h3 := mul_lt_mul_of_pos_left (lt_of_not_ge hneg) (by linarith : 0 < t)
    linarith only [h3, h, hu, he', a, hz, lt_of_not_ge hneg]
  have hp : 0 < z := by linarith
  refine ⟨hb, abs_le.mpr ⟨?_,?_⟩⟩
  · rw [le_sub_iff_add_le, le_div_iff₀ hp]
    linarith only [hy, mul_le_mul_of_nonneg_right hb he]
  · rw [sub_le_iff_le_add, div_le_iff₀ hp]
    linarith only [a, he, mul_le_mul_of_nonneg_right hb he]

end

end Duel

-- Public statement comparisons and dependency reports.
example : Duel.avg_const_stmt := Duel.avg_const
#print axioms Duel.avg_const
example : Duel.avg_add_stmt := Duel.avg_add
#print axioms Duel.avg_add
example : Duel.avg_sub_stmt := Duel.avg_sub
#print axioms Duel.avg_sub
example : Duel.avg_scale_stmt := Duel.avg_scale
#print axioms Duel.avg_scale
example : Duel.avg_order_stmt := Duel.avg_order
#print axioms Duel.avg_order
example : Duel.avg_swap_stmt := Duel.avg_swap
#print axioms Duel.avg_swap
example : Duel.flip_risk_stmt := Duel.flip_risk
#print axioms Duel.flip_risk
example : Duel.risk_range_stmt := Duel.risk_range
#print axioms Duel.risk_range
example : Duel.fair_duel_stmt := Duel.fair_duel
#print axioms Duel.fair_duel
example : Duel.bit_order_stmt := Duel.bit_order
#print axioms Duel.bit_order
example : Duel.bit_const_stmt := Duel.bit_const
#print axioms Duel.bit_const
example : Duel.expected_const_stmt := Duel.expected_const
#print axioms Duel.expected_const
example : Duel.expected_order_stmt := Duel.expected_order
#print axioms Duel.expected_order
example : Duel.expected_add_stmt := Duel.expected_add
#print axioms Duel.expected_add
example : Duel.expected_sub_stmt := Duel.expected_sub
#print axioms Duel.expected_sub
example : Duel.expected_scale_stmt := Duel.expected_scale
#print axioms Duel.expected_scale
example : Duel.expected_sum_stmt := Duel.expected_sum
#print axioms Duel.expected_sum
example : Duel.expected_hit_stmt := Duel.expected_hit
#print axioms Duel.expected_hit
example : Duel.ratio_eq_stmt := Duel.ratio_eq
#print axioms Duel.ratio_eq
example : Duel.ratio_nonneg_stmt := Duel.ratio_nonneg
#print axioms Duel.ratio_nonneg
example : Duel.loss_nonneg_stmt := Duel.loss_nonneg
#print axioms Duel.loss_nonneg
example : Duel.mismatch_nonneg_stmt := Duel.mismatch_nonneg
#print axioms Duel.mismatch_nonneg
example : Duel.first_moment_stmt := Duel.first_moment
#print axioms Duel.first_moment
example : Duel.second_identity_stmt := Duel.second_identity
#print axioms Duel.second_identity
example : Duel.sum_quotient_stmt := Duel.sum_quotient
#print axioms Duel.sum_quotient
example : Duel.weighted_square_stmt := Duel.weighted_square
#print axioms Duel.weighted_square
example : Duel.second_moment_stmt := Duel.second_moment
#print axioms Duel.second_moment
example : Duel.tangent_stmt := Duel.tangent
#print axioms Duel.tangent
example : Duel.correction_range_stmt := Duel.correction_range
#print axioms Duel.correction_range
example : Duel.reciprocal_moment_stmt := Duel.reciprocal_moment
#print axioms Duel.reciprocal_moment
example : Duel.corrected_tangent_stmt := Duel.corrected_tangent
#print axioms Duel.corrected_tangent
example : Duel.loss_coordinate_stmt := Duel.loss_coordinate
#print axioms Duel.loss_coordinate
example : Duel.sum_charge_stmt := Duel.sum_charge
#print axioms Duel.sum_charge
example : Duel.loss_budget_stmt := Duel.loss_budget
#print axioms Duel.loss_budget
example : Duel.grid_budget_stmt := Duel.grid_budget
#print axioms Duel.grid_budget
example : Duel.scalar_growth_stmt := Duel.scalar_growth
#print axioms Duel.scalar_growth
example : Duel.comparator_product_stmt := Duel.comparator_product
#print axioms Duel.comparator_product
example : Duel.inverse_budget_stmt := Duel.inverse_budget
#print axioms Duel.inverse_budget
example : Duel.floor_lower_stmt := Duel.floor_lower
#print axioms Duel.floor_lower
example : Duel.floor_upper_stmt := Duel.floor_upper
#print axioms Duel.floor_upper
example : Duel.ratio_cap_stmt := Duel.ratio_cap
#print axioms Duel.ratio_cap
example : Duel.step_pos_stmt := Duel.step_pos
#print axioms Duel.step_pos
example : Duel.step_identity_stmt := Duel.step_identity
#print axioms Duel.step_identity
example : Duel.matched_step_stmt := Duel.matched_step
#print axioms Duel.matched_step
example : Duel.step_controls_stmt := Duel.step_controls
#print axioms Duel.step_controls
example : Duel.valid_cap_stmt := Duel.valid_cap
#print axioms Duel.valid_cap
example : Duel.actual_round_stmt := Duel.actual_round
#print axioms Duel.actual_round
example : Duel.log_inc_stmt := Duel.log_inc
#print axioms Duel.log_inc
example : Duel.coord_growth_stmt := Duel.coord_growth
#print axioms Duel.coord_growth
example : Duel.coordinate_relation_stmt := Duel.coordinate_relation
#print axioms Duel.coordinate_relation
example : Duel.step_clock_stmt := Duel.step_clock
#print axioms Duel.step_clock
example : Duel.one_tick_stmt := Duel.one_tick
#print axioms Duel.one_tick
example : Duel.log_plane_stmt := Duel.log_plane
#print axioms Duel.log_plane
example : Duel.log_mass_stmt := Duel.log_mass
#print axioms Duel.log_mass
example : Duel.end_bound_stmt := Duel.end_bound
#print axioms Duel.end_bound
example : Duel.telescope_steps_stmt := Duel.telescope_steps
#print axioms Duel.telescope_steps
example : Duel.elapsed_stmt := Duel.elapsed
#print axioms Duel.elapsed
example : Duel.movement_coordinate_stmt := Duel.movement_coordinate
#print axioms Duel.movement_coordinate
example : Duel.movement_bound_stmt := Duel.movement_bound
#print axioms Duel.movement_bound
example : Duel.tagged_draw_stmt := Duel.tagged_draw
#print axioms Duel.tagged_draw
example : Duel.tagged_reverse_stmt := Duel.tagged_reverse
#print axioms Duel.tagged_reverse
example : Duel.tag_pair_stmt := Duel.tag_pair
#print axioms Duel.tag_pair
example : Duel.middle_law_stmt := Duel.middle_law
#print axioms Duel.middle_law
example : Duel.middle_reward_stmt := Duel.middle_reward
#print axioms Duel.middle_reward
example : Duel.middle_gap_stmt := Duel.middle_gap
#print axioms Duel.middle_gap
example : Duel.planted_game_stmt := Duel.planted_game
#print axioms Duel.planted_game
example : Duel.planted_gap_stmt := Duel.planted_gap
#print axioms Duel.planted_gap
example : Duel.count_coeff_stmt := Duel.count_coeff
#print axioms Duel.count_coeff
example : Duel.incompatibility_stmt := Duel.incompatibility
#print axioms Duel.incompatibility
example : Duel.test_mean_stmt := Duel.test_mean
#print axioms Duel.test_mean
example : Duel.test_range_stmt := Duel.test_range
#print axioms Duel.test_range
example : Duel.variable_mean_stmt := Duel.variable_mean
#print axioms Duel.variable_mean
example : Duel.tester_expression_stmt := Duel.tester_expression
#print axioms Duel.tester_expression
example : Duel.variable_constraint_stmt := Duel.variable_constraint
#print axioms Duel.variable_constraint
example : Duel.mass_constraint_stmt := Duel.mass_constraint
#print axioms Duel.mass_constraint
example : Duel.offset_limit_stmt := Duel.offset_limit
#print axioms Duel.offset_limit
example : Duel.offset_abs_stmt := Duel.offset_abs
#print axioms Duel.offset_abs
example : Duel.separated_tests_stmt := Duel.separated_tests
#print axioms Duel.separated_tests
example : Duel.example_inputs_stmt := Duel.example_inputs
#print axioms Duel.example_inputs
example : Duel.gap_and_mismatch_stmt := Duel.gap_and_mismatch
#print axioms Duel.gap_and_mismatch
example : Duel.example_round_stmt := Duel.example_round
#print axioms Duel.example_round
example : Duel.paired_example_stmt := Duel.paired_example
#print axioms Duel.paired_example
example : Duel.cycle_accuracy_stmt := Duel.cycle_accuracy
#print axioms Duel.cycle_accuracy

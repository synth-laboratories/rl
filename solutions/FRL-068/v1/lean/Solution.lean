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

set_option autoImplicit false
namespace FrontierRL.Risk068

open Finset Real
noncomputable section

section

-- Testing a pair of chains from the whole record, with the same starting state.
abbrev Path (α : Type) (n : ℕ) := Fin n → α

def pathWeight {α : Type} (P : α → α → ℝ) :
    (n : ℕ) → α → Path α n → ℝ
  | 0, _, _ => 1
  | n + 1, x, u => P x (u 0) * pathWeight P n (u 0) (Fin.tail u)

theorem pathWeight_cons {α : Type} (P : α → α → ℝ) (n : ℕ) (x y : α) (u : Path α n) :
    pathWeight P (n+1) x (Fin.cons y u) = P x y * pathWeight P n y u := by
  simp only [pathWeight, Fin.cons_zero, Fin.tail_cons]

theorem pathWeight_nonneg {α : Type} {P : α → α → ℝ}
    (hp : ∀ x y, 0 ≤ P x y) (n : ℕ) (x : α) (u : Path α n) :
    0 ≤ pathWeight P n x u := by
  induction n generalizing x with
  | zero => simp [pathWeight]
  | succ n ih =>
    rw [pathWeight]
    exact mul_nonneg (hp _ _) (ih _ _)

variable {α : Type} [Fintype α]

theorem sum_split (n : ℕ) (g : Path α (n+1) → ℝ) :
    ∑ v, g v = ∑ y, ∑ u : Path α n, g (Fin.cons y u) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (n := n) (fun _ => α)) g, Fintype.sum_prod_type]
  rfl

theorem pathWeight_total {P : α → α → ℝ}
    (hp : ∀ x, ∑ y, P x y = 1) (n : ℕ) (x : α) :
    ∑ u, pathWeight P n x u = 1 := by
  induction n generalizing x with
  | zero =>
    change ∑ u : Fin 0 → α, pathWeight P 0 x u = 1
    simp [pathWeight]
  | succ n ih =>
    rw [sum_split]
    simp only [pathWeight_cons, ← mul_sum, ih, mul_one, hp]

def affinity {β : Type} [Fintype β] (p q : β → ℝ) : ℝ :=
  ∑ y, √(p y) * √(q y)

theorem affinity_step (P Q : α → α → ℝ) (hp : ∀ x y, 0 ≤ P x y)
    (hq : ∀ x y, 0 ≤ Q x y) (n : ℕ) (x : α) :
    affinity (pathWeight P (n+1) x) (pathWeight Q (n+1) x) =
    ∑ y, √(P x y) * √(Q x y) * affinity (pathWeight P n y) (pathWeight Q n y) := by
  unfold affinity
  rw [sum_split]
  apply sum_congr rfl
  intro y _
  rw [mul_sum]
  apply sum_congr rfl
  intro u _
  rw [pathWeight_cons, pathWeight_cons, Real.sqrt_mul (hp _ _), Real.sqrt_mul (hq _ _)]
  ring

def cost {β : Type} [Fintype β] (p q : β → ℝ) : ℝ :=
  ∑ y, (√(p y) - √(q y))^2

theorem cost_identity (p q : α → ℝ) (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 ≤ q y)
    (sp : ∑ y, p y = 1) (sq : ∑ y, q y = 1) :
    cost p q = 2 - 2 * affinity p q := by
  calc
    _ = ∑ y, (p y + q y - 2 * (√(p y) * √(q y))) := by
      apply sum_congr rfl
      intro y _
      nlinarith [Real.sq_sqrt (hp y), Real.sq_sqrt (hq y)]
    _ = _ := by
      rw [sum_sub_distrib, sum_add_distrib, sp, sq, ← mul_sum]
      unfold affinity
      ring

theorem affinity_le (p q : α → ℝ) (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 ≤ q y)
    (sp : ∑ y, p y = 1) (sq : ∑ y, q y = 1) : affinity p q ≤ 1 := by
  have h : 0 ≤ cost p q := sum_nonneg (fun _ _ => sq_nonneg _)
  linarith [cost_identity p q hp hq sp sq]

theorem path_cost (P Q : α → α → ℝ) (hp : ∀ x y, 0 ≤ P x y)
    (hq : ∀ x y, 0 ≤ Q x y) (sp : ∀ x, ∑ y, P x y = 1) (sq : ∀ x, ∑ y, Q x y = 1)
    {c : ℝ} (hc : 0 ≤ c) (hc' : ∀ x, cost (P x) (Q x) ≤ c) (n : ℕ) (x : α) :
    cost (pathWeight P n x) (pathWeight Q n x) ≤ n * c := by
  induction n generalizing x with
  | zero => simp [cost, pathWeight]
  | succ n ih =>
    rw [cost_identity _ _ (pathWeight_nonneg hp _ _) (pathWeight_nonneg hq _ _)
      (pathWeight_total sp _ _) (pathWeight_total sq _ _), affinity_step P Q hp hq]
    have row := hc' x
    rw [cost_identity _ _ (hp x) (hq x) (sp x) (sq x)] at row
    have upper := affinity_le _ _ (hp x) (hq x) (sp x) (sq x)
    have lower : affinity (P x) (Q x) * (1 - n * c / 2) ≤
        ∑ y, √(P x y) * √(Q x y) * affinity (pathWeight P n y) (pathWeight Q n y) := by
      unfold affinity
      rw [sum_mul]
      apply sum_le_sum
      intro y _
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h := ih y
      rw [cost_identity _ _ (pathWeight_nonneg hp _ _) (pathWeight_nonneg hq _ _)
        (pathWeight_total sp _ _) (pathWeight_total sq _ _)] at h
      unfold affinity at h
      linarith
    rw [Nat.cast_succ]
    linarith [mul_le_mul_of_nonneg_right upper (show 0 ≤ (n : ℝ) * c by positivity)]

theorem cost_le_chi (p q : α → ℝ) (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 ≤ q y)
    (support : ∀ y, q y = 0 → p y = 0) :
    cost p q ≤ ∑ y, (p y - q y)^2 / q y := by
  apply sum_le_sum
  intro y _
  rcases (hq y).eq_or_lt with h | h
  · simp [support y h.symm, h.symm]
  apply (le_div_iff₀ h).mpr
  calc
    _ ≤ (√(p y) - √(q y))^2 * (√(p y) + √(q y))^2 := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      nlinarith [Real.sq_sqrt (hq y),
        mul_nonneg (Real.sqrt_nonneg (p y)) (Real.sqrt_nonneg (q y))]
    _ = _ := by rw [← mul_pow, mul_comm (_ - _) (_ + _), ← sq_sub_sq, Real.sq_sqrt (hp y), Real.sq_sqrt (hq y)]

theorem overlap_lower (p q : α → ℝ) (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 ≤ q y)
    (sp : ∑ y, p y = 1) :
    1/2 - cost p q ≤ ∑ y, min (p y) (q y) := by
  calc
    _ = ∑ y, (1/2 * p y - (√(p y) - √(q y))^2) := by
      rw [sum_sub_distrib, ← mul_sum, sp, mul_one, cost]
    _ ≤ _ := by
      apply sum_le_sum
      intro y _
      apply le_min
      · linarith [sq_nonneg (√(p y) - √(q y)), hp y]
      · nlinarith [Real.sq_sqrt (hp y), Real.sq_sqrt (hq y),
          sq_nonneg (√(p y) - 2 * √(q y))]

def risk {β : Type} [Fintype β] (p : β → ℝ) (k : ℝ) (f : β → ℝ) : ℝ :=
  ∑ u, p u * |f u - k|

theorem risk_pair (p q : α → ℝ) (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 ≤ q y)
    (sp : ∑ y, p y = 1) (h : cost p q ≤ 1/8) (u v : ℝ) (f : α → ℝ) :
    3/16 * |u-v| ≤ max (risk p u f) (risk q v f) := by
  have hsum : (3/8 : ℝ) * |u-v| ≤ risk p u f + risk q v f := by
    calc
      _ ≤ (∑ y, min (p y) (q y)) * |u-v| :=
        mul_le_mul_of_nonneg_right (by linarith [overlap_lower p q hp hq sp]) (abs_nonneg _)
      _ ≤ _ := by
        unfold risk
        rw [sum_mul, ← sum_add_distrib]
        apply sum_le_sum
        intro y _
        have ha := abs_sub_le u (f y) v
        rw [abs_sub_comm u (f y)] at ha
        apply (mul_le_mul_of_nonneg_left ha (le_min (hp y) (hq y))).trans
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _))
  linarith [le_max_left (risk p u f) (risk q v f), le_max_right (risk p u f) (risk q v f)]

theorem path_testing (P Q : α → α → ℝ) (hp : ∀ x y, 0 ≤ P x y)
    (hq : ∀ x y, 0 ≤ Q x y) (sp : ∀ x, ∑ y, P x y = 1) (sq : ∀ x, ∑ y, Q x y = 1)
    (support : ∀ x y, Q x y = 0 → P x y = 0) {c : ℝ} (hc : 0 ≤ c)
    (row : ∀ x, ∑ y, (P x y - Q x y)^2 / Q x y ≤ c) (n : ℕ) (small : n * c ≤ 1/8)
    (x : α) (u v : ℝ) (f : Path α n → ℝ) :
    3/16 * |u-v| ≤
      max (risk (pathWeight P n x) u f) (risk (pathWeight Q n x) v f) := by
  apply risk_pair _ _ (pathWeight_nonneg hp _ _) (pathWeight_nonneg hq _ _)
    (pathWeight_total sp _ _)
  have oneStep : ∀ z, cost (P z) (Q z) ≤ c := fun z =>
    (cost_le_chi _ _ (hp z) (hq z) (support z)).trans (row z)
  exact (path_cost P Q hp hq sp sq hc oneStep n x).trans small

-- A cover of all state counts 3 + l. First the general certificate used below.
def op (P : α → α → ℝ) (f : α → ℝ) (x : α) : ℝ :=
  ∑ y, P x y * f y

def objective (p f v : α → ℝ) : ℝ :=
  ∑ x, p x * f x * (2 * v x - f x)

def balance (p : α → ℝ) (P : α → α → ℝ) : Prop :=
  ∀ x y, p x * P x y = p y * P y x

def dirichlet (p : α → ℝ) (P : α → α → ℝ) (v : α → ℝ) : ℝ :=
  ∑ x, p x * v x * (v x - op P v x)

theorem stationary_of_balance {p : α → ℝ} {P : α → α → ℝ}
    (hb : balance p P) (h : ∀ x, ∑ y, P x y = 1) (y : α) :
    ∑ x, p x * P x y = p y := by
  simp_rw [fun x => hb x y]
  rw [← mul_sum, h, mul_one]

theorem dirichlet_pairs {p : α → ℝ} {P : α → α → ℝ}
    (hb : balance p P) (h : ∀ x, ∑ y, P x y = 1) (v : α → ℝ) :
    2 * dirichlet p P v = ∑ x, ∑ y, p x * P x y * (v x - v y)^2 := by
  have he : dirichlet p P v = ∑ x, ∑ y, p x * P x y * v x * (v x - v y) := by
    apply sum_congr rfl
    intro x _
    have aux : ∑ y, P x y * (v x - v y) = v x - op P v x := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, h, one_mul, op]
    rw [← aux, mul_sum]
    apply sum_congr rfl
    intro y _
    ring
  have he' := he.trans (sum_comm)
  rw [two_mul]
  exact calc
    _ = _ := congrArg₂ (· + ·) he he'
    _ = _ := by
      dsimp only
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro y _
      rw [hb y x]
      ring

theorem dirichlet_star {p : α → ℝ} {P : α → α → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hP : ∀ x y, 0 ≤ P x y)
    (hb : balance p P) (h : ∀ x, ∑ y, P x y = 1) (z : α) {a : ℝ} (ha : 0 ≤ a)
    (hstar : ∀ x, x ≠ z → a ≤ p x * P x z)
    (v : α → ℝ) (hv : ∑ x, v x = 0) :
    a * ∑ x, (v x)^2 ≤ dirichlet p P v := by
  classical
  let f (x y : α) := if y = z then a * (v x - v z)^2 else 0
  have hsum : ∑ x, ∑ y, f x y = a * ∑ x, (v x - v z)^2 := by
    simp [f, mul_sum]
  have hf : ∑ y, ∑ x, f x y = a * ∑ x, (v x - v z)^2 := sum_comm.trans hsum
  have pair (x y : α) : f x y + f y x ≤ p x * P x y * (v x - v y)^2 := by
    by_cases hy : y = z
    · subst y
      by_cases hx : x = z
      · subst x; simp [f]
      simp only [f, if_pos rfl, if_neg hx, add_zero]
      exact mul_le_mul_of_nonneg_right (hstar x hx) (sq_nonneg _)
    by_cases hx : x = z
    · subst x
      simp only [f, if_neg hy, if_pos rfl, zero_add, hb z y]
      rw [← neg_sub (v z) (v y), neg_sq]
      exact mul_le_mul_of_nonneg_right (hstar y hy) (sq_nonneg _)
    simp only [f, if_neg hx, if_neg hy, add_zero]
    exact mul_nonneg (mul_nonneg (hp _) (hP _ _)) (sq_nonneg _)
  have hs : ∑ x, (v x)^2 ≤ ∑ x, (v x - v z)^2 := by
    have ht : ∑ x, (v x - v z)^2 =
        ∑ x, ((v x)^2 - v x * (2*v z) + (v z)^2) := by
      apply sum_congr rfl
      intro x _
      ring
    rw [ht, sum_add_distrib, sum_sub_distrib, ← sum_mul, hv, zero_mul, sub_zero]
    exact le_add_of_nonneg_right (sum_nonneg (fun _ _ => sq_nonneg _))
  have lb : (∑ x, ∑ y, f x y) + (∑ y, ∑ x, f x y) ≤ 2 * dirichlet p P v := by
    rw [dirichlet_pairs hb h, ← sum_add_distrib]
    apply sum_le_sum
    intro x _
    rw [← sum_add_distrib]
    exact sum_le_sum (fun y _ => pair x y)
  rw [hsum, hf] at lb
  linarith [mul_le_mul_of_nonneg_left hs ha]

-- The first state is the hub, followed by the active pair, then the leaves.
abbrev Space (l : ℕ) := Option (Option (Option (Fin l)))

variable {l : ℕ}

def tab (z p m leaf : ℝ) : Space l → ℝ
  | none => z
  | some none => p
  | some (some none) => m
  | some (some (some _)) => leaf

theorem size (l : ℕ) : Fintype.card (Space l) = l + 3 := by
  simp [Space, Fintype.card_option]

theorem tab_total (l : ℕ) (z p m leaf : ℝ) :
    ∑ i : Space l, tab z p m leaf i = z + (p + (m + l * leaf)) := by
  simp [Space, Fintype.sum_option, tab]

def scale (a : ℝ) (l : ℕ) := 1 + 4 * a * l

def hub (a x : ℝ) (l : ℕ) := (1 - x) / scale a l

def send (a x : ℝ) (l : ℕ) := 4 * a * scale a l * x / (1 - x)

def policy (a q x : ℝ) : Space l → Space l → ℝ
  | none => tab (1 - send a x l - l * (4*a)) (send a x l / 2) (send a x l / 2) (4*a)
  | some none => tab (4*a) (1 - 4*a - q) q 0
  | some (some none) => tab (4*a) q (1 - 4*a - q) 0
  | some (some (some _)) => tab 1 0 0 0

def stat (a x : ℝ) : Space l → ℝ :=
  tab (hub a x l) (x/2) (x/2) (4 * a * hub a x l)

def signal (t : ℝ) : Space l → ℝ := tab 0 t (-t) 0

theorem policy_total (a q x : ℝ) (z : Space l) : ∑ y, policy a q x z y = 1 := by
  rcases z with _ | (_ | (_ | i)) <;> rw [policy, tab_total] <;> ring

theorem stat_total {a : ℝ} (ha : 0 < a) (l : ℕ) (x : ℝ) :
    ∑ y : Space l, stat a x y = 1 := by
  unfold stat
  rw [tab_total]
  have hc : 0 < scale a l := by unfold scale; positivity
  unfold hub
  field_simp
  unfold scale
  ring

theorem hub_send {a x : ℝ} (ha : 0 < a) (hx : x < 1) (l : ℕ) :
    hub a x l * (send a x l / 2) = x / 2 * (4 * a) := by
  have hc : 0 < scale a l := by unfold scale; positivity
  have he := sub_pos.mpr hx
  unfold hub send
  field_simp

theorem reversible {a x : ℝ} (ha : 0 < a) (hx : x < 1) (q : ℝ) (l : ℕ) :
    balance (stat (l := l) a x) (policy a q x) := by
  intro i j
  rcases i with _ | (_ | (_ | i)) <;>
    rcases j with _ | (_ | (_ | j)) <;>
    simp [stat, tab, policy, hub_send ha hx] <;> ring

theorem hub_bounds {a x : ℝ} (ha : 0 < a) (hs : a * (l + 3) ≤ 1/8)
    (hl : 1/2 ≤ x) (hr : x ≤ 5/8) :
    (1:ℝ) ≤ scale a l ∧ scale a l ≤ 3/2 ∧
    1/4 ≤ hub a x l ∧ 4*a ≤ send a x l ∧ send a x l ≤ 10*a ∧
    1/2 ≤ 1 - send a x l - l * (4*a) := by
  have hc : 1 ≤ scale a l := by
    unfold scale
    exact le_add_of_nonneg_right (by positivity)
  have hc' : scale a l ≤ 3/2 := by unfold scale; linarith
  have he : 0 < 1-x := by linarith
  have hb : 1/4 ≤ hub a x l := by
    unfold hub
    apply (le_div_iff₀ (by linarith : 0 < scale a l)).mpr
    linarith
  have h1 : 4*a ≤ send a x l := by
    unfold send
    apply (le_div_iff₀ he).mpr
    have hm : 1 - x ≤ scale a l * x := by
      linarith [mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ x by linarith)]
    rw [mul_assoc (4 * a)]
    exact mul_le_mul_of_nonneg_left hm (by positivity)
  have h2 : send a x l ≤ 10*a := by
    unfold send
    apply (div_le_iff₀ he).mpr
    have hx : scale a l * x ≤ 3/2 * (5/8) :=
      mul_le_mul hc' hr (by linarith) (by norm_num)
    have hh : 4 * (scale a l * x) ≤ 10 * (1 - x) := by linarith
    linarith [mul_le_mul_of_nonneg_left hh ha.le]
  exact ⟨hc,hc',hb,h1,h2,by linarith⟩

theorem admissible_rows {a x q : ℝ} (ha : 0 < a) (hs : a * (l + 3) ≤ 1/8)
    (hl : 1/2 ≤ x) (hr : x ≤ 5/8) (hq : 0 ≤ q) (hq' : q ≤ 1/8) :
    (∀ i j : Space l, 0 ≤ policy a q x i j) ∧
    (∀ i : Space l, 0 < policy a q x i none) ∧
    (∀ i : Space l, 0 < policy a q x none i) := by
  have hb := hub_bounds ha hs hl hr
  have hw : 0 < send a x l := by linarith [hb.2.2.2.1]
  have hz : 0 < 1 - send a x l - l * (4*a) := by linarith [hb.2.2.2.2.2]
  have hl' : 0 ≤ a * l := by positivity
  have hf : 0 ≤ 1 - 4*a - q := by linarith
  refine ⟨?_,?_,?_⟩
  · intro i j
    rcases i with _ | (_ | (_ | i)) <;>
      rcases j with _ | (_ | (_ | j)) <;> simp only [policy, tab] <;> linarith
  · intro i
    rcases i with _ | (_ | (_ | i)) <;> simp only [policy, tab] <;> linarith
  · intro i
    rcases i with _ | (_ | (_ | i)) <;> simp only [policy, tab] <;> linarith

theorem stat_positive {a x : ℝ} (ha : 0 < a) (hs : a * (l + 3) ≤ 1/8)
    (hl : 1/2 ≤ x) (hr : x ≤ 5/8) (i : Space l) : 0 < stat a x i := by
  have hh : 0 < hub a x l := by linarith [(hub_bounds ha hs hl hr).2.2.1]
  have hx : 0 < x := by linarith
  rcases i with _ | (_ | (_ | i)) <;> simp only [stat, tab] <;> positivity

theorem coercive {a x q : ℝ} (ha : 0 < a) (hs : a * (l + 3) ≤ 1/8)
    (hl : 1/2 ≤ x) (hr : x ≤ 5/8) (hq : 0 ≤ q) (hq' : q ≤ 1/8)
    (v : Space l → ℝ) (hv : ∑ i, v i = 0) :
    a * ∑ i, (v i)^2 ≤ dirichlet (stat a x) (policy a q x) v := by
  have hs' := admissible_rows ha hs hl hr hq hq'
  apply dirichlet_star (fun i => (stat_positive ha hs hl hr i).le)
    hs'.1 (reversible ha (by linarith : x < 1) q l) (policy_total a q x) none ha.le _ v hv
  intro i hi
  have hh := (hub_bounds ha hs hl hr).2.2.1
  rcases i with _ | (_ | (_ | i))
  · exact (hi rfl).elim
  all_goals
    simp only [stat, policy, tab]
    linarith [mul_le_mul_of_nonneg_left hl ha.le, mul_le_mul_of_nonneg_left hh ha.le]

theorem signal_sum (l : ℕ) (t : ℝ) : ∑ i : Space l, signal t i = 0 := by
  rw [signal, tab_total]
  ring

theorem signal_centered (l : ℕ) (a x t : ℝ) :
    ∑ i : Space l, stat a x i * signal t i = 0 := by
  simp [Space, stat, signal, Fintype.sum_option, tab]

theorem signal_norm (l : ℕ) (t : ℝ) : ∑ i : Space l, (signal t i)^2 = 2 * t^2 := by
  simp [Space, signal, Fintype.sum_option, tab]
  ring

theorem eigen (a q x t : ℝ) (i : Space l) :
    op (policy a q x) (signal t) i = (1 - (4 * a + 2 * q)) * signal t i := by
  rcases i with _ | (_ | (_ | i)) <;>
    simp [Space, op, policy, signal, Fintype.sum_option, tab] <;> ring

theorem poisson_solution {a q : ℝ} (h : 0 < 4*a + 2*q) (x t : ℝ) (i : Space l) :
    signal (t / (4*a + 2*q)) i - op (policy a q x) (signal (t / (4*a + 2*q))) i =
    signal t i := by
  rw [eigen]
  rcases i with _ | (_ | (_ | i)) <;> simp only [signal, tab] <;> field_simp <;> ring

theorem objective_formula (l : ℕ) (a x t lam : ℝ) :
    objective (stat (l := l) a x) (signal t) (signal (t/lam)) =
      x * t^2 * (2/lam - 1) := by
  simp [Space, objective, stat, signal, Fintype.sum_option, tab]
  ring

theorem policy_support {a y q : ℝ} (ha : 0 < a) (hs : a * (l + 3) ≤ 1/8)
    (hl : 1/2 ≤ y) (hr : y ≤ 5/8) (x : ℝ) (i j : Space l) :
    policy a q y i j = 0 → policy a q x i j = 0 := by
  intro hij
  cases i with
  | none =>
    have hb := hub_bounds ha hs hl hr
    have hw : 0 < send a y l := by linarith [hb.2.2.2.1]
    have hz : 0 < 1 - send a y l - l * (4*a) := by linarith [hb.2.2.2.2.2]
    rcases j with _ | (_ | (_ | j)) <;> simp only [policy, tab] at hij <;> linarith
  | some i =>
    rcases i with _ | (_ | i) <;> exact hij

theorem sender_gap {a δ : ℝ} (ha : 0 < a) (hs : a * (l + 3) ≤ 1/8)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1/8) :
    0 ≤ send a (1/2+δ) l - send a (1/2) l ∧
    send a (1/2+δ) l - send a (1/2) l ≤ 32 * a * δ := by
  have hc : 0 < scale a l := by unfold scale; positivity
  have hc' := (hub_bounds (x := 1/2) ha hs le_rfl (by norm_num)).2.1
  have hi : 0 < 1 - (1/2+δ) := by linarith
  have he : send a (1/2+δ) l - send a (1/2) l =
      8 * a * δ * scale a l / (1 - (1/2+δ)) := by
    unfold send
    rw [eq_div_iff hi.ne', sub_mul, div_mul_cancel₀ _ hi.ne']
    ring
  rw [he]
  refine ⟨by positivity, (div_le_iff₀ hi).mpr ?_⟩
  have h : scale a l ≤ 4 * (1 - (1/2+δ)) := by linarith
  linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 8 * a * δ by positivity)]

theorem sender_cost {a δ : ℝ} (ha : 0 < a) (hs : a * (l + 3) ≤ 1/8)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1/8) (q : ℝ) (i : Space l) :
    ∑ j, (policy a q (1/2) i j - policy a q (1/2+δ) i j)^2 / policy a q (1/2+δ) i j
      ≤ 342*a*δ^2 := by
  cases i with
  | some i =>
    rcases i with _ | (_ | i) <;> simp [policy] <;> positivity
  | none =>
    have hb := hub_bounds (x := 1/2+δ) ha hs (by linarith) (by linarith)
    have hw := hb.2.2.2.1
    have hz := hb.2.2.2.2.2
    have hδ := sender_gap ha hs hd hd'
    have hw' : 0 < send a (1/2+δ) l := by linarith
    have hz' : 0 < 1 - send a (1/2+δ) l - l * (4*a) := by linarith
    let w := send a (1/2+δ) l - send a (1/2) l
    have hw2 : w^2 ≤ (32 * a * δ)^2 := (sq_le_sq₀ hδ.1 (by positivity)).mpr hδ.2
    have hE : w^2 / (1 - send a (1/2+δ) l - l * (4*a)) ≤ 2 * w^2 := by
      apply (div_le_iff₀ hz').mpr
      linarith [mul_le_mul_of_nonneg_left hz (sq_nonneg w)]
    have hA : w^2 / send a (1/2+δ) l ≤ 256 * a * δ^2 := by
      apply (div_le_iff₀ hw').mpr
      linarith [mul_le_mul_of_nonneg_left hw (show 0 ≤ 256 * a * δ^2 by positivity)]
    have ha' : a ≤ 1/24 := by linarith [show 0 ≤ a * l by positivity]
    have hC : 2 * w^2 ≤ 86 * a * δ^2 := by
      linarith [mul_le_mul_of_nonneg_right ha' (show 0 ≤ a * δ^2 by positivity),
        show 0 ≤ a * δ^2 by positivity]
    simp [Space, Fintype.sum_option, policy, tab]
    apply le_trans _ (add_le_add hE hA |>.trans (show 2 * w^2 + 256 * a * δ^2 ≤
      342 * a * δ^2 by linarith))
    apply le_of_eq
    unfold w
    simp only [one_div]
    congr 1
    field_simp
    ring

-- A certificate uses a common hub to express irreducibility and aperiodicity.
-- With positive-in and positive-out edges through z every entry of P^2 is positive.
structure Certificate (P : α → α → ℝ) (p f v : α → ℝ) (z : α) (a B : ℝ) : Prop where
  P_nonneg : ∀ i j, 0 ≤ P i j
  row_sum : ∀ i, ∑ j, P i j = 1
  incoming : ∀ i, 0 < P i z
  outgoing : ∀ i, 0 < P z i
  p_positive : ∀ i, 0 < p i
  p_sum : ∑ i, p i = 1
  stationary : ∀ j, ∑ i, p i * P i j = p j
  reward_bounded : ∀ i, |f i| ≤ 1
  reward_centered : ∑ i, p i * f i = 0
  gap : ∀ u : α → ℝ, ∑ i, u i = 0 → a * ∑ i, (u i)^2 ≤ dirichlet p P u
  centered : ∑ i, v i = 0
  poisson : ∀ i, v i - op P v i = f i
  radius : ∑ i, (v i)^2 ≤ B^2

theorem certificate_square {P : α → α → ℝ} {p f v : α → ℝ} {z : α} {a B : ℝ}
    (hc : Certificate P p f v z a B) (i j : α) : 0 < ∑ k, P i k * P k j := by
  exact lt_of_lt_of_le (mul_pos (hc.incoming i) (hc.outgoing j))
    (single_le_sum (f := fun k => P i k * P k j)
      (fun k _ => mul_nonneg (hc.P_nonneg i k) (hc.P_nonneg k j)) (mem_univ z))

theorem hub_certificate {a x q B t : ℝ} (ha : 0 < a) (hs : a * (l + 3) ≤ 1/8)
    (hl : 1/2 ≤ x) (hr : x ≤ 5/8) (hq : 0 ≤ q) (hq' : q ≤ 1/8)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hV : 2*t ≤ B * (4*a + 2*q)) :
    Certificate (policy (l := l) a q x) (stat a x) (signal t)
      (signal (t / (4*a + 2*q))) none a B := by
  have rows := admissible_rows ha hs hl hr hq hq'
  have hpos : 0 < 4*a + 2*q := by positivity
  refine ⟨rows.1, policy_total a q x, rows.2.1, rows.2.2, stat_positive ha hs hl hr,
    stat_total ha l x, stationary_of_balance (reversible ha (by linarith) q l)
      (policy_total a q x), ?_, signal_centered l a x t, coercive ha hs hl hr hq hq',
      signal_sum l _, poisson_solution hpos x t, ?_⟩
  · intro i
    rcases i with _ | (_ | (_ | i)) <;> simp [signal, tab, abs_of_nonneg ht, ht']
  · rw [signal_norm]
    have hm : 0 ≤ t / (4*a + 2*q) := by positivity
    have hm' : t / (4*a + 2*q) ≤ B/2 :=
      (div_le_iff₀ hpos).mpr (by linarith)
    nlinarith [mul_self_le_mul_self hm hm']

-- The selected dimension, amplitude and perturbation.
def spanCap (a B : ℝ) := max 1 (min B (1/a))
def amplitude (B : ℝ) := min 1 B
def factor (a : ℝ) (n : ℕ) := min 1 (√(1 / (n * a)))
def scaleRisk (a B : ℝ) := spanCap a B * (amplitude B)^2

theorem span_bounds {a B : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hB : 0 < B) :
    1 ≤ spanCap a B ∧ a * spanCap a B ≤ 1 ∧
    0 ≤ amplitude B ∧ amplitude B ≤ 1 ∧ spanCap a B * amplitude B ≤ B := by
  have h : spanCap a B ≤ 1/a := max_le ((le_div_iff₀ ha).mpr (by linarith)) (min_le_right _ _)
  have hu : 0 ≤ amplitude B := le_min zero_le_one hB.le
  refine ⟨le_max_left _ _, ?_, hu, min_le_left _ _, ?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ ha).mp h
  · unfold spanCap
    rcases le_total 1 (min B (1/a)) with hb | hb
    · rw [max_eq_right hb]
      exact (mul_le_of_le_one_right (by linarith) (min_le_left 1 B)).trans (min_le_left B _)
    · rw [max_eq_left hb, one_mul]
      exact min_le_right _ _

theorem at_scale {a B x : ℝ} (ha : 0 < a) (hs : a * (l + 3) ≤ 1/8)
    (hB : 0 < B) (hl : 1/2 ≤ x) (hr : x ≤ 5/8) :
    Certificate (policy (l := l) a (1/(8*spanCap a B)) x)
      (stat a x) (signal (amplitude B/8))
      (signal (amplitude B/8 / (4*a + 2*(1/(8*spanCap a B))))) none a B := by
  have ha' : a ≤ 1 := by linarith [show 0 ≤ a * l by positivity]
  obtain ⟨hd, _, hy, hy', hdy⟩ := span_bounds ha ha' hB
  have hd' : 0 < spanCap a B := by linarith
  apply hub_certificate ha hs hl hr (by positivity) _ (by positivity) (by linarith)
  · have hx : amplitude B / 4 ≤ B * (2 * (1/(8*spanCap a B))) := by
      field_simp
      linarith
    linarith [mul_pos hB ha]
  · exact (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))

theorem factor_bounds {a : ℝ} (ha : 0 < a) (n : ℕ) :
    0 ≤ factor a n / 64 ∧ factor a n / 64 ≤ 1/8 ∧
    n * (342 * a * (factor a n / 64)^2) ≤ 1/8 := by
  have h0 : 0 ≤ factor a n := le_min zero_le_one (Real.sqrt_nonneg _)
  have h1 : factor a n ≤ 1 := min_le_left _ _
  have h2 : (factor a n)^2 ≤ 1 / (n * a) := by
    have h3 := (sq_le_sq₀ h0 (Real.sqrt_nonneg _)).mpr
      (show factor a n ≤ √(1 / (n * a)) from min_le_right _ _)
    rwa [Real.sq_sqrt (by positivity)] at h3
  refine ⟨by linarith, by linarith, ?_⟩
  by_cases hn : n = 0
  · subst n; norm_num
  have hpos : 0 < (n : ℝ) * a := by positivity
  linarith [(le_div_iff₀ hpos).mp h2]

theorem separated {a B : ℝ} (ha : 0 < a) (ha' : a ≤ 1/24) (hB : 0 < B) (n l : ℕ) :
    let t := amplitude B / 8
    let q := 1 / (8 * spanCap a B)
    let v := signal (l := l) (t / (4*a + 2*q))
    scaleRisk a B * factor a n / (64*272) ≤
      |objective (stat a (1/2)) (signal t) v -
       objective (stat a (1/2+factor a n / 64)) (signal t) v| := by
  dsimp only
  rw [objective_formula, objective_formula]
  obtain ⟨hd, had, _, _, _⟩ := span_bounds ha (by linarith) hB
  have hd' : 0 < spanCap a B := by linarith
  have hq : 1 / (8 * spanCap a B) ≤ 1/8 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  let k := 4*a + 2*(1/(8*spanCap a B))
  have hk : 0 < k := by unfold k; positivity
  have hk' : k ≤ 1 := by unfold k; linarith
  have hkd : k * spanCap a B ≤ 17/4 := by
    unfold k
    rw [add_mul, mul_assoc 2]
    have he : 1 / (8 * spanCap a B) * spanCap a B = 1/8 := by field_simp
    rw [he]
    linarith
  have hlow : 4 * spanCap a B / 17 ≤ 2/k - 1 :=
    le_sub_iff_add_le.mpr ((le_div_iff₀ hk).mpr (by linarith))
  have hn := (factor_bounds ha n).1
  apply le_trans _ (neg_le_abs _)
  have aux := mul_le_mul_of_nonneg_left hlow
    (mul_nonneg hn (sq_nonneg (amplitude B / 8)))
  unfold scaleRisk
  unfold k at aux
  linarith

-- Explicit experiments and a risk inequality for every estimator on every record length.
theorem lower_three_or_more (l n : ℕ) {a B : ℝ} (ha : 0 < a)
    (hs : a * (l + 3) ≤ 1/8) (hB : 0 < B) :
    ∃ (P Q : Space l → Space l → ℝ) (p q f v : Space l → ℝ),
      Certificate P p f v none a B ∧ Certificate Q q f v none a B ∧
      ∀ (start : Space l) (estimate : Path (Space l) n → ℝ),
      scaleRisk a B * factor a n / 131072 ≤
        max (risk (pathWeight P n start) (objective p f v) estimate)
            (risk (pathWeight Q n start) (objective q f v) estimate) := by
  let δ := factor a n / 64
  obtain ⟨hd, hd', budget⟩ := factor_bounds ha n
  have hl : 1/2 ≤ 1/2 + δ := by unfold δ; linarith
  have hr : 1/2 + δ ≤ 5/8 := by unfold δ; linarith
  have cp := at_scale ha hs hB (x := 1/2) le_rfl (by norm_num)
  have cq := at_scale ha hs hB hl hr
  refine ⟨_, _, _, _, _, _, cp, cq, ?_⟩
  intro start estimate

  have ha' : a ≤ 1/24 := by linarith [show 0 ≤ a * l by positivity]
  refine le_trans ?_ (path_testing _ _ cp.P_nonneg cq.P_nonneg cp.row_sum cq.row_sum
    (policy_support ha hs hl hr _ ) (by positivity : 0 ≤ 342*a*δ^2)
    (sender_cost ha hs hd hd' _) n budget start _ _ estimate)
  have hgap := separated ha ha' hB n l
  dsimp only at hgap
  unfold δ
  linarith [abs_nonneg (objective (stat (l := l) a (1/2))
    (signal (amplitude B/8)) (signal (amplitude B/8/(4*a+2*(1/(8*spanCap a B))))) -
    objective (stat (l := l) a (1/2+factor a n/64)) (signal (amplitude B/8))
      (signal (amplitude B/8/(4*a+2*(1/(8*spanCap a B))))))]

-- Symmetric two-state witnesses, including the nearly alternating regime.
def flipKernel (q : ℝ) (i j : Bool) := if i = j then 1-q else q
def uniformTwo (_ : Bool) : ℝ := 1/2
def contrast (t : ℝ) (i : Bool) := if i then t else -t

theorem flip_positive {q : ℝ} (hp : 0 < q) (hu : q < 1) (i j : Bool) :
    0 < flipKernel q i j := by
  unfold flipKernel
  split <;> linarith

theorem flip_coercive {a q : ℝ} (ha : a ≤ q) (v : Bool → ℝ) (h : ∑ i, v i = 0) :
    a * ∑ i, (v i)^2 ≤ dirichlet uniformTwo (flipKernel q) v := by
  rw [Fintype.sum_bool] at h
  have he : v false = -(v true) := by linarith
  simp [dirichlet, uniformTwo, op, flipKernel, he]
  linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg (v true))]

theorem flip_objective (q t : ℝ) :
    objective uniformTwo (contrast t) (contrast (t/(2*q))) = t^2*(1/q-1) := by
  simp [objective, uniformTwo, contrast]
  ring

theorem flip_certificate {a q t B : ℝ} (ha : 0 < a) (hl : a ≤ q) (hu : q < 1)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hs : t ≤ q*B) :
    Certificate (flipKernel q) uniformTwo (contrast t) (contrast (t/(2*q))) false a B := by
  have hq := ha.trans_le hl
  have hp := flip_positive hq hu
  refine ⟨fun i j => (hp i j).le, ?_, fun i => hp i _, hp _, fun _ => by
    unfold uniformTwo; norm_num, ?_, ?_, ?_, ?_, flip_coercive hl, ?_, ?_, ?_⟩
  · intro i; cases i <;> simp [flipKernel]
  · norm_num [uniformTwo]
  · intro j; cases j <;> simp [uniformTwo, flipKernel] <;> ring
  · intro i; cases i <;> simp [contrast, abs_of_nonneg ht, ht1]
  · simp [uniformTwo, contrast]
  · simp [contrast]
  · intro i
    cases i <;> simp [contrast, op, flipKernel] <;> field_simp <;> ring
  · have hv : t/(2*q) ≤ B/2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hn : 0 ≤ t/(2*q) := by positivity
    simp [contrast]
    nlinarith [pow_le_pow_left₀ hn hv 2]

def flipBase (a B : ℝ) := max a (1/(4*spanCap a B))
def twoFactor (a B : ℝ) (n : ℕ) :=
  min (1-a) (√((1-a)*spanCap a B/n))

theorem flip_base_bounds {a B : ℝ} (ha : 0 < a) (hu : a < 1) (hb : 0 < B) :
    a ≤ flipBase a B ∧ 3*(1-a)/4 ≤ 1-flipBase a B ∧
    flipBase a B*spanCap a B ≤ 1 ∧ amplitude B/8 ≤ flipBase a B*B := by
  obtain ⟨h1,h2,h3,_,h4⟩ := span_bounds ha hu.le hb
  have hd : 0 < spanCap a B := by linarith
  have he : 1/(4*spanCap a B) ≤ 1/4 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hg : flipBase a B ≤ 1-3*(1-a)/4 := by
    apply max_le <;> linarith
  have hx : flipBase a B ≤ 1/spanCap a B := by
    apply max_le ((le_div_iff₀ hd).mpr h2)
    exact one_div_le_one_div_of_le hd (by linarith)
  refine ⟨le_max_left _ _, by linarith, (le_div_iff₀ hd).mp hx, ?_⟩
  have hf := (div_le_iff₀ (by positivity : 0 < 4*spanCap a B)).mp
    (show 1/(4*spanCap a B) ≤ flipBase a B from le_max_right _ _)
  have hq := ha.trans_le (show a ≤ flipBase a B from le_max_left _ _)
  linarith only [h3, mul_le_mul_of_nonneg_right hf h3, mul_le_mul_of_nonneg_left h4 hq.le]

theorem two_budget {a B : ℝ} (ha : 0 < a) (hu : a < 1) (hb : 0 < B)
    {n : ℕ} (hn : 1 ≤ n) :
    let q := flipBase a B
    let δ := twoFactor a B n/8
    0 ≤ δ ∧ δ ≤ (1-a)/8 ∧ n * (2*q*δ^2/(1-a)) ≤ 1/8 := by
  dsimp only
  obtain ⟨h1,_,_,_,_⟩ := span_bounds ha hu.le hb
  obtain ⟨h2,_,h3,_⟩ := flip_base_bounds ha hu hb
  have hd : 0 < spanCap a B := by linarith
  have hn1 : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : 0 < 1-a := by linarith
  have hq := ha.trans_le h2
  have hf : 0 ≤ twoFactor a B n := le_min he.le (sqrt_nonneg _)
  refine ⟨by positivity, div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num), ?_⟩
  have ht := pow_le_pow_left₀ hf
    (show twoFactor a B n ≤ √((1-a)*spanCap a B/n) from min_le_right _ _) 2
  rw [Real.sq_sqrt (by positivity)] at ht
  rw [← mul_div_assoc, div_le_iff₀ he]
  linarith only [he, mul_le_mul_of_nonneg_left ((le_div_iff₀ hn1).mp ht) hq.le,
    mul_le_mul_of_nonneg_left h3 he.le]

theorem flip_increment {a q δ : ℝ} (ha : 0 < a) (hq : 0 < q)
    (hr : 3*(1-a)/4 ≤ 1-q) (hd : 0 ≤ δ) (hd' : δ ≤ (1-a)/8) :
    q ≤ (1+δ)*q ∧ (1+δ)*q ≤ 2*q ∧ (1-a)/2 ≤ 1-(1+δ)*q := by
  have hl : q ≤ 1 := by linarith
  exact ⟨by nlinarith, by nlinarith [mul_nonneg (by linarith : 0 ≤ 1-δ) hq.le],
    by nlinarith⟩

theorem flip_ratio {q Q δ a : ℝ} (he : a < 1) (hq : 0 < q) (hQ : q ≤ Q)
    (hR : (1-a)/2 ≤ 1-Q) (h : Q = (1+δ)*q) :
    (q-Q)^2/Q + ((1-q)-(1-Q))^2/(1-Q) ≤ 2*q*δ^2/(1-a) := by
  have hb : 0 < 1-Q := by linarith
  have hh := hq.trans_le hQ
  have hx : (q-Q)^2/Q + ((1-q)-(1-Q))^2/(1-Q) =
      q^2*δ^2/(Q*(1-Q)) := by
    field_simp
    rw [h]
    ring
  rw [hx, div_le_div_iff₀ (by positivity) (by linarith : 0 < 1-a)]
  have hy := mul_le_mul hQ hR (by linarith) hh.le
  linarith only [mul_le_mul_of_nonneg_left hy (show 0 ≤ q*δ^2 by positivity)]

theorem flip_chi {q Q δ a : ℝ} (he : a < 1) (hq : 0 < q) (hQ : q ≤ Q)
    (hR : (1-a)/2 ≤ 1-Q) (h : Q = (1+δ)*q) (x : Bool) :
    ∑ y, (flipKernel q x y-flipKernel Q x y)^2 / flipKernel Q x y ≤ 2*q*δ^2/(1-a) := by
  have hf := flip_ratio he hq hQ hR h
  rw [show 1-q-(1-Q) = Q-q by ring] at hf
  cases x <;> simp [flipKernel] <;> linarith only [hf]

theorem two_separation {q Q δ d t : ℝ} (hq : 0 < q) (hQ : q ≤ Q) (hd : 0 ≤ δ)
    (h : Q = (1+δ)*q) (hspan : Q*d ≤ 2) :
    t^2*d*δ/2 ≤
      |objective uniformTwo (contrast t) (contrast (t/(2*q))) -
       objective uniformTwo (contrast t) (contrast (t/(2*Q)))| := by
  have hp := hq.trans_le hQ
  rw [flip_objective, flip_objective]
  apply le_trans _ (le_abs_self _)
  have he : t^2*(1/q-1)-t^2*(1/Q-1) = t^2*δ/Q := by
    field_simp
    rw [h]
    ring
  rw [he, le_div_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_left hspan (show 0 ≤ t^2*δ by positivity)]

theorem lower_two (n : ℕ) (hn : 1 ≤ n) {a B : ℝ} (ha : 0 < a) (hu : a < 1) (hb : 0 < B) :
    ∃ (P Q : Bool → Bool → ℝ) (p f v w : Bool → ℝ),
      Certificate P p f v false a B ∧ Certificate Q p f w false a B ∧
      ∀ (start : Bool) (estimate : Path Bool n → ℝ),
      scaleRisk a B * twoFactor a B n / 8192 ≤
        max (risk (pathWeight P n start) (objective p f v) estimate)
            (risk (pathWeight Q n start) (objective p f w) estimate) := by
  let q := flipBase a B
  let δ := twoFactor a B n/8
  let Q := (1+δ)*q
  let t := amplitude B/8
  obtain ⟨hd,_,ht,ht1,_⟩ := span_bounds ha hu.le hb
  obtain ⟨hl,hr,hspan,htq⟩ := flip_base_bounds ha hu hb
  obtain ⟨he,he',budget⟩ := two_budget ha hu hb hn
  have hq := ha.trans_le hl
  obtain ⟨hQ,h2,hR⟩ := flip_increment ha hq hr he he'
  have hQu : Q < 1 := by change (1-a)/2 ≤ 1-Q at hR; linarith
  have hts : t ≤ Q*B := htq.trans (mul_le_mul_of_nonneg_right hQ hb.le)
  have ht0 : 0 ≤ t := by unfold t; positivity
  have htu : t ≤ 1 := by unfold t; linarith
  have cp := flip_certificate ha hl (by linarith) ht0 htu htq
  have cq := flip_certificate ha (hl.trans hQ) hQu ht0 htu hts
  refine ⟨_, _, _, _, _, _, cp, cq, ?_⟩
  intro start estimate
  have hpos : 0 < Q := hq.trans_le hQ
  have hsupp : ∀ x y, flipKernel Q x y = 0 → flipKernel q x y = 0 :=
    fun x y hy => ((flip_positive hpos hQu x y).ne' hy).elim
  have hc : 0 ≤ 2*q*δ^2/(1-a) :=
    div_nonneg (by unfold q; positivity) (by linarith)
  refine le_trans ?_ (path_testing _ _ cp.P_nonneg cq.P_nonneg cp.row_sum cq.row_sum
    hsupp hc (flip_chi hu hq hQ hR rfl) n budget start _ _ estimate)
  have hd0 : 0 ≤ spanCap a B := by linarith
  have hsc : Q * spanCap a B ≤ 2 :=
    (mul_le_mul_of_nonneg_right h2 hd0).trans (by linarith)
  have hsep := two_separation (t := t) hq hQ he rfl hsc
  have hfac : 0 ≤ twoFactor a B n := by linarith
  change scaleRisk a B * twoFactor a B n / 8192 ≤ 3/16 *
    |objective uniformTwo (contrast t) (contrast (t/(2*q))) -
     objective uniformTwo (contrast t) (contrast (t/(2*Q)))|
  apply le_trans _ (mul_le_mul_of_nonneg_left hsep (by norm_num : (0:ℝ) ≤ 3/16))
  unfold scaleRisk t
  linarith only [show 0 ≤ spanCap a B * (amplitude B)^2 * twoFactor a B n by positivity]

end

section

-- A second family reaches the feasibility boundary in every dimension S ≥ 3.
-- The three equal groups carry an oriented circulation. Leftovers carry none.
abbrev Groups (m l : ℕ) := Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin l

variable {m l : ℕ}

def block (x y z : ℝ) : Groups m l → ℝ
  | .inl _ => x
  | .inr (.inl _) => y
  | .inr (.inr (.inl _)) => z
  | .inr (.inr (.inr _)) => 0

def skew : Groups m l → Groups m l → ℝ
  | .inl _ => block 0 1 (-1)
  | .inr (.inl _) => block (-1) 0 1
  | .inr (.inr (.inl _)) => block 1 (-1) 0
  | .inr (.inr (.inr _)) => block 0 0 0

def sizeG (m l : ℕ) : ℝ := 3*m+l

def cycleP (c : ℝ) (i j : Groups m l) :=
  (1-(if j = i then 1 else 0)+c*skew i j)/(sizeG m l-1)

def flat (_ : Groups m l) : ℝ := 1/sizeG m l

theorem sizeG_card (m l : ℕ) : (Fintype.card (Groups m l) : ℝ) = sizeG m l := by
  simp [Groups, sizeG]
  ring

theorem block_sum (m l : ℕ) (x y z : ℝ) :
    ∑ i : Groups m l, block x y z i = m*(x+y+z) := by
  simp [Fintype.sum_sum_type, block]
  ring

theorem skew_row (i : Groups m l) : ∑ j, skew i j = 0 := by
  rcases i with i | i | i | i <;> simp only [skew, block_sum] <;> ring

theorem skew_sign (i j : Groups m l) : skew i j = -skew j i := by
  rcases i with i | i | i | i <;>
    rcases j with j | j | j | j <;> simp [skew, block]

theorem skew_range (i j : Groups m l) : |skew i j| ≤ 1 := by
  rcases i with i | i | i | i <;>
    rcases j with j | j | j | j <;> simp [skew, block]

theorem skew_col (j : Groups m l) : ∑ i, skew i j = 0 := by
  simp_rw [fun i => skew_sign i j]
  rw [sum_neg_distrib, skew_row, neg_zero]

theorem skew_diag (i : Groups m l) : skew i i = 0 := by
  linarith [skew_sign i i]

theorem size_bounds (hm : 1 ≤ m) (hl : l ≤ 2) :
    3 ≤ sizeG m l ∧ 3*m ≤ sizeG m l ∧ sizeG m l ≤ 5*m := by
  have h1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have h2 : (l:ℝ) ≤ 2 := by exact_mod_cast hl
  unfold sizeG
  refine ⟨?_,?_,?_⟩ <;> linarith [Nat.cast_nonneg (α := ℝ) l]

theorem cycle_rows (hs : 3 ≤ sizeG m l) (c : ℝ) (i : Groups m l) :
    ∑ j, cycleP c i j = 1 := by
  have he : ∑ j : Groups m l, (if j = i then (1:ℝ) else 0) = 1 := by
    rw [sum_ite_eq', if_pos (mem_univ _)]
  unfold cycleP
  simp only [div_eq_mul_inv]
  rw [← sum_mul, ← div_eq_mul_inv, sum_add_distrib, sum_sub_distrib, ← mul_sum, skew_row, he, sum_const,
    card_univ, nsmul_eq_mul, sizeG_card]
  rw [mul_one, mul_zero, add_zero, div_self (by linarith)]

theorem cycle_cols (hs : 3 ≤ sizeG m l) (c : ℝ) (j : Groups m l) :
    ∑ i, cycleP c i j = 1 := by
  have he : ∑ i : Groups m l, (if j = i then (1:ℝ) else 0) = 1 := by
    rw [sum_ite_eq, if_pos (mem_univ _)]
  unfold cycleP
  simp only [div_eq_mul_inv]
  rw [← sum_mul, ← div_eq_mul_inv, sum_add_distrib, sum_sub_distrib, ← mul_sum, skew_col, he, sum_const,
    card_univ, nsmul_eq_mul, sizeG_card]
  rw [mul_one, mul_zero, add_zero, div_self (by linarith)]

theorem cycle_zero (c : ℝ) (i : Groups m l) : cycleP c i i = 0 := by
  rw [cycleP, if_pos rfl, skew_diag]
  ring

theorem cycle_floor {c : ℝ} (hs : 3 ≤ sizeG m l) (hc : 0 ≤ c) (hu : c ≤ 1/2)
    {i j : Groups m l} (hne : i ≠ j) : 1/2/(sizeG m l-1) ≤ cycleP c i j := by
  rw [cycleP, if_neg (Ne.symm hne)]
  apply div_le_div_of_nonneg_right _ (by linarith)
  linarith [mul_le_mul_of_nonneg_left (abs_le.mp (skew_range i j)).1 hc]

theorem cycle_positive {c : ℝ} (hs : 3 ≤ sizeG m l) (hc : 0 ≤ c) (hu : c ≤ 1/2)
    {i j : Groups m l} (hne : i ≠ j) : 0 < cycleP c i j :=
  lt_of_lt_of_le (div_pos (by norm_num) (by linarith)) (cycle_floor hs hc hu hne)

theorem cycle_nonnegative {c : ℝ} (hs : 3 ≤ sizeG m l) (hc : 0 ≤ c) (hu : c ≤ 1/2)
    (i j : Groups m l) : 0 ≤ cycleP c i j := by
  rcases eq_or_ne i j with h | h
  · rw [h, cycle_zero]
  exact (cycle_positive hs hc hu h).le

theorem cycle_square {c : ℝ} (hs : 3 ≤ sizeG m l) (hc : 0 ≤ c) (hu : c ≤ 1/2)
    (i j : Groups m l) : 0 < ∑ k, cycleP c i k * cycleP c k j := by
  have hh : ({i,j} : Finset (Groups m l)).card < (univ : Finset (Groups m l)).card := by
    rw [card_univ]
    have hcard : 3 ≤ Fintype.card (Groups m l) := by
      rw [← sizeG_card] at hs
      exact_mod_cast hs
    have he := card_insert_le i ({j} : Finset (Groups m l))
    rw [card_singleton] at he
    omega
  obtain ⟨k,hk,hne⟩ := exists_mem_notMem_of_card_lt_card hh
  simp only [mem_insert, mem_singleton, not_or] at hne
  have h := cycle_nonnegative hs hc hu
  exact lt_of_lt_of_le (mul_pos (cycle_positive hs hc hu (Ne.symm hne.1))
      (cycle_positive hs hc hu hne.2))
    (single_le_sum (f := fun k => cycleP c i k * cycleP c k j)
      (fun k _ => mul_nonneg (h _ _) (h _ _)) hk)

theorem cycle_stationary (hs : 3 ≤ sizeG m l) (c : ℝ) (j : Groups m l) :
    ∑ i, flat i * cycleP c i j = flat j := by
  unfold flat
  rw [← mul_sum, cycle_cols hs, mul_one]

theorem cycle_op (c : ℝ) (v : Groups m l → ℝ) (hv : ∑ i, v i = 0) (i : Groups m l) :
    op (cycleP c) v i = (-v i + c*(∑ j, skew i j*v j))/(sizeG m l-1) := by
  have he (j : Groups m l) : cycleP c i j * v j =
      (v j-(if j = i then v i else 0)+c*(skew i j*v j))*(sizeG m l-1)⁻¹ := by
    by_cases h : j = i
    · subst j
      rw [cycleP, if_pos rfl, if_pos rfl, div_eq_mul_inv]
      ring
    rw [cycleP, if_neg h, if_neg h, div_eq_mul_inv]
    ring
  unfold op
  simp_rw [he]
  rw [← sum_mul, sum_add_distrib, sum_sub_distrib, hv, sum_ite_eq', if_pos (mem_univ _),
    ← mul_sum, div_eq_mul_inv, zero_sub]

theorem skew_energy (v : Groups m l → ℝ) :
    ∑ i, v i * (∑ j, skew i j * v j) = 0 := by
  let y (i j : Groups m l) := v i * (skew i j * v j)
  have hx (i j : Groups m l) : y i j = -y j i := by
    unfold y; rw [skew_sign i j]; ring
  have hz : ∑ i, ∑ j, y i j = -(∑ i, ∑ j, y i j) := by
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    rw [← sum_neg_distrib]
    exact sum_congr rfl (fun i _ => hx i j)
  unfold y at hz
  simp_rw [mul_sum]
  linarith only [hz]

theorem cycle_gap (hs : 3 ≤ sizeG m l) (c : ℝ)
    (v : Groups m l → ℝ) (hv : ∑ i, v i = 0) :
    dirichlet flat (cycleP c) v = (1/(sizeG m l-1))*∑ i, v i^2 := by
  have hp : 0 < sizeG m l := by linarith
  have hq : 0 < sizeG m l-1 := by linarith
  have he (i : Groups m l) : flat i * v i * (v i - op (cycleP c) v i) =
      (1/(sizeG m l-1))*v i^2 -
        (c/(sizeG m l*(sizeG m l-1))) * (v i*(∑ j, skew i j*v j)) := by
    rw [flat, cycle_op _ _ hv]
    field_simp
    ring
  unfold dirichlet
  simp_rw [he]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, skew_energy, mul_zero, sub_zero]

def wave (t : ℝ) : Groups m l → ℝ := block t (-t) 0
def plane (k z : ℝ) : Groups m l → ℝ := block (k*(1-z)) (k*(-1-z)) (2*k*z)
def turn (m l : ℕ) (c : ℝ) := c*m/sizeG m l
def dilation (S z : ℝ) := (S-1)/(S*(1+3*z^2))

theorem plane_sum (m l : ℕ) (k z : ℝ) : ∑ i : Groups m l, plane k z i = 0 := by
  rw [plane, block_sum]
  ring

theorem wave_sum (m l : ℕ) (t : ℝ) : ∑ i : Groups m l, wave t i = 0 := by
  rw [wave, block_sum]
  ring

theorem plane_norm (m l : ℕ) (k z : ℝ) :
    ∑ i : Groups m l, (plane k z i)^2 = 2*m*(1+3*z^2)*k^2 := by
  simp [Fintype.sum_sum_type, plane, block]
  ring

theorem plane_objective (m l : ℕ) (t k z : ℝ) :
    objective (flat (m := m) (l := l)) (wave t) (plane k z) =
      2*m/sizeG m l*t*(2*k-t) := by
  simp [objective, Fintype.sum_sum_type, flat, wave, plane, block]
  ring

theorem plane_rotate (k z : ℝ) (i : Groups m l) :
    ∑ j, skew i j * plane k z j =
      block (m*(k*(-1-z)-2*k*z)) (m*(2*k*z-k*(1-z)))
        (m*(k*(1-z)-k*(-1-z))) i := by
  rcases i with i | i | i | i <;> simp [Fintype.sum_sum_type, skew, plane, block] <;> ring

theorem plane_solve {c t k z : ℝ} (hs : 3 ≤ sizeG m l)
    (hz : z*sizeG m l = c*m) (hk : sizeG m l*(1+3*z^2)*k = (sizeG m l-1)*t)
    (i : Groups m l) :
    plane k z i - op (cycleP c) (plane k z) i = wave t i := by
  have he : 0 < sizeG m l-1 := by linarith
  rw [cycle_op c _ (plane_sum _ _ _ _), plane_rotate]
  field_simp
  rcases i with i | i | i | i <;> simp only [plane, block, wave]
  · linear_combination hk - k*(1+3*z)*hz
  · linear_combination -hk - k*(1-3*z)*hz
  · linear_combination 2*k*hz
  · ring

structure BoundaryCert {β : Type} [Fintype β] (P : β → β → ℝ)
    (p f v : β → ℝ) (a B : ℝ) : Prop where
  P_nonneg : ∀ i j, 0 ≤ P i j
  row_sum : ∀ i, ∑ j, P i j = 1
  square : ∀ i j, 0 < ∑ k, P i k * P k j
  p_positive : ∀ i, 0 < p i
  p_sum : ∑ i, p i = 1
  stationary : ∀ j, ∑ i, p i * P i j = p j
  reward_bounded : ∀ i, |f i| ≤ 1
  reward_centered : ∑ i, p i * f i = 0
  gap : ∀ u : β → ℝ, ∑ i, u i = 0 → a * ∑ i, (u i)^2 ≤ dirichlet p P u
  centered : ∑ i, v i = 0
  poisson : ∀ i, v i - op P v i = f i
  radius : ∑ i, (v i)^2 ≤ B^2

def wind (c t : ℝ) : Groups m l → ℝ :=
  plane (dilation (sizeG m l) (turn m l c)*t) (turn m l c)

theorem dilation_radius {S : ℝ} (hs : 3 ≤ S) (z : ℝ) :
    (1+3*z^2)*(dilation S z)^2 ≤ 1 := by
  have hp : 0 < S := by linarith
  have hq : 0 < 1+3*z^2 := by positivity
  unfold dilation
  field_simp
  nlinarith [sq_nonneg (S*z)]

theorem cycle_certificate {c a B t : ℝ} (hm : 1 ≤ m) (hl : l ≤ 2)
    (ha : a ≤ 1/(sizeG m l-1)) (ht : 0 ≤ t) (hu : t ≤ 1)
    (htB : sizeG m l*t^2 ≤ B^2) (hc : 0 ≤ c) (hv : c ≤ 1/2) :
    BoundaryCert (cycleP c) flat (wave t) (wind (m := m) (l := l) c t) a B := by
  obtain ⟨hs,h3,_⟩ := size_bounds hm hl
  have hp : 0 < sizeG m l := by linarith
  refine ⟨cycle_nonnegative hs hc hv, cycle_rows hs c, cycle_square hs hc hv,
    fun _ => one_div_pos.mpr hp, ?_, cycle_stationary hs c,
    ?_, ?_, ?_, plane_sum _ _ _ _, ?_, ?_⟩
  · unfold flat
    rw [sum_const, card_univ, nsmul_eq_mul, sizeG_card]
    field_simp
  · intro i
    rcases i with i | i | i | i <;> simp [wave, block, abs_of_nonneg ht, hu]
  · unfold flat
    rw [← mul_sum, wave_sum, mul_zero]
  · intro u h
    rw [cycle_gap hs _ u h]
    exact mul_le_mul_of_nonneg_right ha (sum_nonneg (fun i _ => sq_nonneg _))
  · apply plane_solve hs
    · unfold turn
      field_simp
    · unfold dilation
      have hx : 0 < 1+3*turn m l c^2 := by positivity
      field_simp
  · rw [wind, plane_norm, mul_pow]
    have he := dilation_radius hs (turn m l c)
    have hd : 2*(m:ℝ) ≤ sizeG m l := by linarith [Nat.cast_nonneg (α := ℝ) m]
    linarith only [htB, mul_le_mul_of_nonneg_right hd (sq_nonneg t),
      mul_le_mul_of_nonneg_left he (show 0 ≤ 2*(m:ℝ)*t^2 by positivity)]

theorem cycle_cell {c δ : ℝ} (hs : 3 ≤ sizeG m l) (hc : 0 ≤ c+δ) (hu : c+δ ≤ 1/2)
    (i j : Groups m l) :
    (cycleP c i j-cycleP (c+δ) i j)^2 / cycleP (c+δ) i j ≤ 2*δ^2/(sizeG m l-1) := by
  have hk : 0 < sizeG m l - 1 := by linarith
  rcases eq_or_ne i j with h | h
  · rw [h, cycle_zero, cycle_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), zero_div]
    positivity
  have hp := cycle_positive hs hc hu h
  have he : cycleP c i j - cycleP (c+δ) i j = -(δ*skew i j)/(sizeG m l-1) := by
    unfold cycleP; rw [← sub_div]; ring
  rw [he, div_le_iff₀ hp]
  apply le_trans _ (mul_le_mul_of_nonneg_left (cycle_floor hs hc hu h)
    (by positivity : 0 ≤ 2*δ^2/(sizeG m l-1)))
  have hh := pow_le_pow_left₀ (abs_nonneg _) (skew_range i j) 2
  rw [sq_abs, one_pow] at hh
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg δ)]

theorem cycle_chi {c δ : ℝ} (hs : 3 ≤ sizeG m l) (hc : 0 ≤ c+δ)
    (hu : c+δ ≤ 1/2) (i : Groups m l) :
    ∑ j, (cycleP c i j - cycleP (c+δ) i j)^2 / cycleP (c+δ) i j ≤ 3*δ^2 := by
  refine le_trans (sum_le_sum (fun j _ => cycle_cell hs hc hu i j)) ?_
  rw [sum_const, card_univ, nsmul_eq_mul, sizeG_card, ← mul_div_assoc,
    div_le_iff₀ (by linarith : 0 < sizeG m l - 1)]
  linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg δ)]

theorem cycle_support {c δ : ℝ} (hs : 3 ≤ sizeG m l) (hc : 0 ≤ c+δ)
    (hu : c+δ ≤ 1/2) (i j : Groups m l) :
    cycleP (c+δ) i j = 0 → cycleP c i j = 0 := by
  intro he
  rcases eq_or_ne i j with h | h
  · rw [h, cycle_zero]
  exact ((cycle_positive hs hc hu h).ne' he).elim

theorem turn_bounds (hm : 1 ≤ m) (hl : l ≤ 2) :
    1/5 ≤ (m:ℝ)/sizeG m l ∧ (m:ℝ)/sizeG m l ≤ 1/3 := by
  obtain ⟨hs,h1,h2⟩ := size_bounds hm hl
  have hp : 0 < sizeG m l := by linarith
  exact ⟨(le_div_iff₀ hp).mpr (by linarith), (div_le_iff₀ hp).mpr (by linarith)⟩

theorem reciprocal_change {x δ : ℝ} (hl : 1/5 ≤ x) (hu : x ≤ 1/3)
    (hd : 0 ≤ δ) (hv : δ ≤ 1/8) :
    3*δ/100 ≤ 1/(1+3*(1/4*x)^2)-1/(1+3*((1/4+δ)*x)^2) := by
  let X := 1+3*(1/4*x)^2
  let Y := 1+3*((1/4+δ)*x)^2
  have hx : 0 ≤ x := by linarith
  have h1 : 0 < X := by unfold X; positivity
  have h2 : 0 < Y := by unfold Y; positivity
  have h3 : X ≤ 4/3 := by unfold X; nlinarith
  have h4 : Y ≤ 4/3 := by
    have hp : (1/4+δ)*x ≤ 1/3 := by nlinarith
    unfold Y
    nlinarith [pow_le_pow_left₀ (by positivity) hp 2]
  have h5 := mul_le_mul h3 h4 h2.le (by norm_num)
  have hh : 3*δ/50 ≤ Y-X := by
    unfold X Y
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hl 2) hd,
      sq_nonneg (x*δ)]
  change 3*δ/100 ≤ 1/X-1/Y
  rw [div_sub_div _ _ h1.ne' h2.ne', le_div_iff₀ (mul_pos h1 h2)]
  linarith only [hh, hd, mul_le_mul_of_nonneg_left h5 hd]

theorem dilation_change (hm : 1 ≤ m) (hl : l ≤ 2) {δ : ℝ}
    (hd : 0 ≤ δ) (hv : δ ≤ 1/8) :
    δ/50 ≤ dilation (sizeG m l) (turn m l (1/4)) -
      dilation (sizeG m l) (turn m l (1/4+δ)) := by
  obtain ⟨hs,_,_⟩ := size_bounds hm hl
  obtain ⟨h1,h2⟩ := turn_bounds hm hl
  have hq : 2/3 ≤ (sizeG m l-1)/sizeG m l :=
    (le_div_iff₀ (by linarith)).mpr (by linarith)
  have hp := mul_le_mul hq (reciprocal_change h1 h2 hd hv)
    (by positivity) (by linarith)
  have he (c : ℝ) : dilation (sizeG m l) (turn m l c) =
      (sizeG m l-1)/sizeG m l * (1/(1+3*(c*(m/sizeG m l))^2)) := by
    unfold dilation turn
    rw [div_mul_eq_div_div]
    ring
  rw [he, he]
  linarith only [hp]

theorem cycle_separation (hm : 1 ≤ m) (hl : l ≤ 2) {δ : ℝ}
    (hd : 0 ≤ δ) (hv : δ ≤ 1/8) (t : ℝ) :
    2*δ*t^2/125 ≤
      |objective flat (wave t) (wind (m := m) (l := l) (1/4) t) -
       objective flat (wave t) (wind (m := m) (l := l) (1/4+δ) t)| := by
  have hx := (turn_bounds hm hl).1
  have hh := mul_le_mul hx (dilation_change hm hl hd hv)
    (by positivity) (by linarith)
  apply le_trans _ (le_abs_self _)
  unfold wind
  rw [plane_objective, plane_objective, mul_div_assoc (2:ℝ) (m:ℝ)]
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg t)]

def cycleAmplitude (S B : ℝ) := √(min 1 (B^2/S))
def cycleStep (n : ℕ) := 1/√n/8

theorem cycle_amp_bounds {S B : ℝ} (hs : 3 ≤ S) :
    0 ≤ cycleAmplitude S B ∧ cycleAmplitude S B ≤ 1 ∧
    S*(cycleAmplitude S B)^2 ≤ B^2 ∧ (cycleAmplitude S B)^2 = min 1 (B^2/S) := by
  have hp : 0 < S := by linarith
  have hf : 0 ≤ min 1 (B^2/S) := le_min zero_le_one (by positivity)
  have he : (cycleAmplitude S B)^2 = min 1 (B^2/S) := Real.sq_sqrt hf
  have hl : (cycleAmplitude S B)^2 ≤ 1 := he.trans_le (min_le_left _ _)
  refine ⟨sqrt_nonneg _, by nlinarith, ?_, he⟩
  rw [mul_comm]
  exact (le_div_iff₀ hp).mp (he.trans_le (min_le_right _ _))

theorem cycle_budget {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ cycleStep n ∧ cycleStep n ≤ 1/8 ∧ n*(3*(cycleStep n)^2) ≤ 1/8 := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hs : (√n)^2 = (n:ℝ) := Real.sq_sqrt (by positivity)
  have hp : 1 ≤ √n := by nlinarith [Real.sqrt_nonneg (n:ℝ)]
  have hq : 0 < √n := by linarith
  unfold cycleStep
  refine ⟨by positivity, div_le_div_of_nonneg_right
    ((div_le_iff₀ hq).mpr (by linarith)) (by norm_num), ?_⟩
  field_simp
  nlinarith

theorem cycle_rate {n : ℕ} (hn : 1 ≤ n) (hs : 3 ≤ sizeG m l) (B : ℝ) :
    min 1 (B^2/sizeG m l)/(4096*√n) ≤
      3/16 * (2*cycleStep n*(cycleAmplitude (sizeG m l) B)^2/125) := by
  have he := (cycle_amp_bounds (B := B) hs).2.2.2
  rw [← he, cycleStep]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hq := Real.sqrt_pos.mpr hn'
  field_simp
  nlinarith [sq_nonneg (cycleAmplitude (sizeG m l) B)]

theorem lower_boundary (m l n : ℕ) (hm : 1 ≤ m) (hl : l ≤ 2) (hn : 1 ≤ n)
    {a : ℝ} (ha : a ≤ 1/(sizeG m l-1)) (B : ℝ) :
    ∃ (P Q : Groups m l → Groups m l → ℝ) (p f v w : Groups m l → ℝ),
      BoundaryCert P p f v a B ∧ BoundaryCert Q p f w a B ∧
      ∀ (start : Groups m l) (estimate : Path (Groups m l) n → ℝ),
      min 1 (B^2/sizeG m l)/(4096*√n) ≤
        max (risk (pathWeight P n start) (objective p f v) estimate)
            (risk (pathWeight Q n start) (objective p f w) estimate) := by
  have hs := (size_bounds hm hl).1
  let t := cycleAmplitude (sizeG m l) B
  obtain ⟨ht,ht1,htB,_⟩ := cycle_amp_bounds (B := B) hs
  obtain ⟨hd,hv,hbudget⟩ := cycle_budget hn
  have h0 : 0 ≤ 1/4+cycleStep n := by linarith
  have h1 : 1/4+cycleStep n ≤ 1/2 := by linarith
  have cp := cycle_certificate hm hl ha ht ht1 htB (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
  have cq := cycle_certificate hm hl ha ht ht1 htB h0 h1
  refine ⟨_, _, _, _, _, _, cp, cq, ?_⟩
  intro start estimate
  refine le_trans ?_ (path_testing _ _ cp.P_nonneg cq.P_nonneg cp.row_sum cq.row_sum
    (cycle_support hs h0 h1) (by positivity : 0 ≤ 3*(cycleStep n)^2)
    (cycle_chi hs h0 h1) n hbudget start _ _ estimate)
  exact (cycle_rate hn hs B).trans
    (mul_le_mul_of_nonneg_left (cycle_separation hm hl hd hv t) (by norm_num))

theorem lower_entire_range (S n : ℕ) (hs : 3 ≤ S) (hn : 1 ≤ n)
    {a : ℝ} (ha : a ≤ 1/((S:ℝ)-1)) (B : ℝ) :
    ∃ (m l : ℕ), Fintype.card (Groups m l) = S ∧
      ∃ (P Q : Groups m l → Groups m l → ℝ) (p f v w : Groups m l → ℝ),
        BoundaryCert P p f v a B ∧ BoundaryCert Q p f w a B ∧
        ∀ (start : Groups m l) (estimate : Path (Groups m l) n → ℝ),
        min 1 (B^2/S)/(4096*√n) ≤
          max (risk (pathWeight P n start) (objective p f v) estimate)
              (risk (pathWeight Q n start) (objective p f w) estimate) := by
  let m := S/3
  let l := S%3
  have he : Fintype.card (Groups m l) = S := by
    simp only [Groups, Fintype.card_sum, Fintype.card_fin]
    unfold m l
    omega
  have hq : sizeG m l = (S:ℝ) := by rw [← sizeG_card, he]
  have hk := lower_boundary m l n (by unfold m; omega) (by unfold l; omega) hn
    (a := a) (by rwa [hq]) B
  rw [hq] at hk
  exact ⟨m,l,he,hk⟩

end

section

-- Relate the finite path law above to the limiting variance in the question.
def accumulated {β : Type} (G : β → β → ℝ) : (n : ℕ) → β → Path β n → ℝ
  | 0, _, _ => 0
  | n+1, x, u => G x (u 0) + accumulated G n (u 0) (Fin.tail u)

def startAverage {α : Type} [Fintype α] (P : α → α → ℝ) (n : ℕ) (x : α)
    (f : Path α n → ℝ) := ∑ u, pathWeight P n x u * f u

variable {α : Type} [Fintype α]

def pathAverage (p : α → ℝ) (P : α → α → ℝ) (n : ℕ)
    (F : α → Path α n → ℝ) := ∑ x, p x * startAverage P n x (F x)

theorem start_split (P : α → α → ℝ) (n : ℕ) (x : α) (h : Path α (n+1) → ℝ) :
    startAverage P (n+1) x h =
      ∑ y, P x y * startAverage P n y (fun u => h (Fin.cons y u)) := by
  unfold startAverage
  rw [sum_split]
  simp only [pathWeight_cons, mul_assoc, mul_sum]

theorem start_const {P : α → α → ℝ} (hs : ∀ i, ∑ j, P i j = 1)
    (n : ℕ) (x : α) (c : ℝ) : startAverage P n x (fun _ => c) = c := by
  rw [startAverage, ← sum_mul, pathWeight_total hs, one_mul]

theorem start_add (P : α → α → ℝ) (n : ℕ) (x : α) (f g : Path α n → ℝ) :
    startAverage P n x (fun t => f t+g t) = startAverage P n x f + startAverage P n x g := by
  simp only [startAverage, mul_add, sum_add_distrib]

theorem start_scale (P : α → α → ℝ) (n : ℕ) (x : α) (c : ℝ) (f : Path α n → ℝ) :
    startAverage P n x (fun t => c*f t) = c*startAverage P n x f := by
  simp only [startAverage, mul_sum, mul_left_comm c]

theorem path_const {P : α → α → ℝ} (hs : ∀ i, ∑ j, P i j = 1)
    {p : α → ℝ} (ht : ∑ i, p i = 1) (n : ℕ) (c : ℝ) :
    pathAverage p P n (fun _ _ => c) = c := by
  simp only [pathAverage, start_const hs, ← sum_mul, ht, one_mul]

theorem path_add (p : α → ℝ) (P : α → α → ℝ) (n : ℕ) (f g : α → Path α n → ℝ) :
    pathAverage p P n (fun x t => f x t+g x t) =
      pathAverage p P n f + pathAverage p P n g := by
  simp only [pathAverage, start_add, mul_add, sum_add_distrib]

theorem path_scale (p : α → ℝ) (P : α → α → ℝ) (n : ℕ) (c : ℝ) (f : α → Path α n → ℝ) :
    pathAverage p P n (fun x t => c*f x t) = c*pathAverage p P n f := by
  simp only [pathAverage, start_scale, mul_sum, mul_left_comm c]

theorem path_mono {p : α → ℝ} {P : α → α → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hP : ∀ i j, 0 ≤ P i j)
    (n : ℕ) {f g : α → Path α n → ℝ} (h : ∀ x t, f x t ≤ g x t) :
    pathAverage p P n f ≤ pathAverage p P n g :=
  sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h i t)
      (pathWeight_nonneg hP _ _ _)) (hp i))

theorem stationary_op {p : α → ℝ} {P : α → α → ℝ}
    (hp : ∀ j, ∑ i, p i*P i j = p j) (v : α → ℝ) :
    ∑ i, p i * op P v i = ∑ j, p j * v j := by
  simp only [op, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, hp]

theorem accumulated_start {P : α → α → ℝ} (hs : ∀ i, ∑ j, P i j = 1)
    (G : α → α → ℝ) (n : ℕ) (x : α) :
    startAverage P (n+1) x (accumulated G (n+1) x) =
      op P (G x) x + op P (fun y => startAverage P n y (accumulated G n y)) x := by
  rw [start_split]
  simp only [accumulated, Fin.cons_zero, Fin.tail_cons, start_add, start_const hs,
    op, mul_add, sum_add_distrib]

theorem stationary_center {p f : α → ℝ} {P : α → α → ℝ}
    (hs : ∀ i, ∑ j, P i j = 1) (hp : ∀ j, ∑ i, p i*P i j = p j)
    (hf : ∑ i, p i*f i = 0) (n : ℕ) :
    pathAverage p P n (accumulated (fun i _ => f i) n) = 0 := by
  induction n with
  | zero => simp [pathAverage, accumulated, start_const hs]
  | succ n ih =>
    have he (x : α) : op P (fun _ => f x) x = f x := by
      rw [op, ← sum_mul, hs, one_mul]
    simp only [pathAverage, accumulated_start hs, he, mul_add, sum_add_distrib, hf, zero_add]
    rw [stationary_op hp]
    exact ih

theorem zero_start {P G : α → α → ℝ} (hs : ∀ i, ∑ j, P i j = 1)
    (hg : ∀ i, op P (G i) i = 0) (n : ℕ) (x : α) :
    startAverage P n x (accumulated G n x) = 0 := by
  induction n generalizing x with
  | zero => simp [accumulated, start_const hs]
  | succ n ih =>
    rw [accumulated_start hs, hg]
    simp only [ih, op, mul_zero, sum_const_zero, add_zero]

theorem square_start {P G : α → α → ℝ} (hs : ∀ i, ∑ j, P i j = 1)
    (hg : ∀ i, op P (G i) i = 0) (n : ℕ) (x : α) :
    startAverage P (n+1) x (fun u => (accumulated G (n+1) x u)^2) =
      op P (fun y => (G x y)^2) x +
        op P (fun y => startAverage P n y (fun t => (accumulated G n y t)^2)) x := by
  have he (a b : ℝ) : (a+b)^2 = a^2 + (2*a)*b + b^2 := by ring
  rw [start_split]
  simp only [accumulated, Fin.cons_zero, Fin.tail_cons, he, start_add, start_scale,
    start_const hs, zero_start hs hg, mul_zero, add_zero, op, mul_add, sum_add_distrib]

def innovation (P : α → α → ℝ) (v : α → ℝ) (x y : α) := v y - op P v x

theorem innovation_mean {P : α → α → ℝ} (hs : ∀ i, ∑ j, P i j = 1)
    (v : α → ℝ) (x : α) : op P (innovation P v x) x = 0 := by
  unfold innovation op
  rw [show ∑ j, P x j * (v j - ∑ y, P x y * v y) =
    ∑ j, (P x j * v j - P x j * (∑ y, P x y * v y)) by simp only [mul_sub]]
  rw [sum_sub_distrib, ← sum_mul, hs, one_mul, sub_self]

theorem innovation_square {P : α → α → ℝ} (hs : ∀ i, ∑ j, P i j = 1)
    (v : α → ℝ) (x : α) :
    op P (fun y => (innovation P v x y)^2) x =
      op P (fun y => v y^2) x - (op P v x)^2 := by
  have he (y : α) : P x y * (innovation P v x y)^2 =
      P x y * v y^2 - 2 * (P x y * v y) * op P v x + P x y * (op P v x)^2 := by
    unfold innovation
    ring
  rw [op]
  simp_rw [he]
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, ← mul_sum, hs]
  unfold op
  ring

theorem stationary_objective {p f v : α → ℝ} {P : α → α → ℝ}
    (hs : ∀ i, ∑ j, P i j = 1) (hp : ∀ j, ∑ i, p i*P i j = p j)
    (hv : ∀ i, v i - op P v i = f i) :
    ∑ x, p x*op P (fun y => (innovation P v x y)^2) x = objective p f v := by
  simp only [innovation_square hs, mul_sub, sum_sub_distrib]
  rw [stationary_op hp, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← hv]
  ring

theorem innovation_total {p f v : α → ℝ} {P : α → α → ℝ}
    (hs : ∀ i, ∑ j, P i j = 1) (hp : ∀ j, ∑ i, p i*P i j = p j)
    (hv : ∀ i, v i - op P v i = f i) (n : ℕ) :
    pathAverage p P n (fun i u => (accumulated (innovation P v) n i u)^2) =
      n * objective p f v := by
  induction n with
  | zero => simp [accumulated, pathAverage, start_const hs]
  | succ n ih =>
    simp only [pathAverage, square_start hs (innovation_mean hs v), mul_add, sum_add_distrib]
    rw [stationary_objective hs hp hv, stationary_op hp]
    unfold pathAverage at ih
    rw [ih, Nat.cast_succ]
    ring

def pathEnd {β : Type} : (n : ℕ) → β → Path β n → β
  | 0, i, _ => i
  | n+1, _, u => pathEnd n (u 0) (Fin.tail u)

theorem telescopes {f v : α → ℝ} {P : α → α → ℝ} (hv : ∀ i, v i - op P v i = f i)
    (n : ℕ) (i : α) (u : Path α n) :
    accumulated (fun j _ => f j) n i u - accumulated (innovation P v) n i u =
      v i - v (pathEnd n i u) := by
  induction n generalizing i with
  | zero => simp [accumulated, pathEnd]
  | succ n ih =>
    rw [accumulated, accumulated, pathEnd, innovation]
    linarith only [ih (u 0) (Fin.tail u), hv i]

theorem quadratic_error {a b B η : ℝ} (h : |a-b| ≤ 2*B) (hη : 0 < η) :
    |a^2-b^2| ≤ η*b^2 + 4*B^2*(1+1/η) := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hh
  have hf : (a-b)^2 ≤ 4*B^2 := by linarith
  have hg : η*(a-b)^2 ≤ η*(4*B^2) := mul_le_mul_of_nonneg_left hf hη.le
  rw [abs_sub_le_iff]
  constructor
  · apply le_of_mul_le_mul_left _ hη
    rw [mul_add η, ← mul_assoc η (4*B^2), mul_comm η (4*B^2), mul_assoc (4*B^2),
      mul_add η, mul_one, mul_one_div_cancel hη.ne']
    linarith only [hg, hf, sq_nonneg (a-b-η*b)]
  · apply le_of_mul_le_mul_left _ hη
    rw [mul_add η, ← mul_assoc η (4*B^2), mul_comm η (4*B^2), mul_assoc (4*B^2),
      mul_add η, mul_one, mul_one_div_cancel hη.ne']
    linarith only [hg, hf, mul_nonneg hη.le (sq_nonneg (a-b)), sq_nonneg (a-b+η*b)]

theorem mean_deviation {p : α → ℝ} {P : α → α → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hP : ∀ i j, 0 ≤ P i j)
    (hs : ∀ i, ∑ j, P i j = 1) (ht : ∑ i, p i = 1)
    (n : ℕ) (F G : α → Path α n → ℝ) {η K : ℝ}
    (h : ∀ i u, |F i u-G i u| ≤ η*G i u+K) :
    |pathAverage p P n F-pathAverage p P n G| ≤ η*pathAverage p P n G+K := by
  have hx (i : α) (u : Path α n) : F i u ≤ G i u+(η*G i u+K) :=
    by linarith only [(abs_sub_le_iff.mp (h i u)).1]
  have hy (i : α) (u : Path α n) : G i u ≤ F i u+(η*G i u+K) :=
    by linarith only [(abs_sub_le_iff.mp (h i u)).2]
  have hf := path_mono hp hP n hx
  have hg := path_mono hp hP n hy
  simp only [path_add, path_scale, path_const hs ht] at hf hg
  rw [abs_sub_le_iff]
  constructor <;> linarith

def varianceOfSum (p : α → ℝ) (P : α → α → ℝ) (f : α → ℝ) (n : ℕ) :=
  let s := accumulated (fun i _ => f i) n
  pathAverage p P n (fun i u => (s i u)^2) - (pathAverage p P n s)^2

theorem variance_bound {p f v : α → ℝ} {P : α → α → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hP : ∀ i j, 0 ≤ P i j)
    (hs : ∀ i, ∑ j, P i j = 1) (ht : ∑ i, p i = 1)
    (hπ : ∀ j, ∑ i, p i*P i j = p j)
    (hf : ∑ i, p i*f i = 0) (hv : ∀ i, v i - op P v i = f i)
    {B η : ℝ} (hb : ∑ i, v i^2 ≤ B^2) (hη : 0 < η) (n : ℕ) :
    |varianceOfSum p P f n - n*objective p f v| ≤
      η*(n*objective p f v)+4*B^2*(1+1/η) := by
  have hvB (i : α) : |v i| ≤ |B| := by
    have h1 := (single_le_sum (f := fun j => v j^2)
      (fun j _ => sq_nonneg _) (mem_univ i)).trans hb
    apply abs_le.mpr
    apply abs_le_of_sq_le_sq' _ (abs_nonneg _)
    rw [sq_abs]
    exact h1
  unfold varianceOfSum
  dsimp only
  rw [stationary_center hs hπ hf, zero_pow (by decide : 2 ≠ 0), sub_zero,
    ← innovation_total hs hπ hv]
  apply mean_deviation hp hP hs ht
  intro i u
  have hh : |accumulated (fun j _ => f j) n i u - accumulated (innovation P v) n i u| ≤
      2*|B| := by
    rw [telescopes hv, two_mul]
    exact (abs_sub _ _).trans (add_le_add (hvB i) (hvB _))
  have h := quadratic_error hh hη
  rw [sq_abs] at h
  exact h

theorem target_limit {p f v : α → ℝ} {P : α → α → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hP : ∀ i j, 0 ≤ P i j)
    (hs : ∀ i, ∑ j, P i j = 1) (ht : ∑ i, p i = 1)
    (hπ : ∀ j, ∑ i, p i*P i j = p j)
    (hf : ∑ i, p i*f i = 0) (hv : ∀ i, v i - op P v i = f i)
    {B : ℝ} (hb : ∑ i, v i^2 ≤ B^2) :
    Filter.Tendsto (fun n : ℕ => varianceOfSum p P f n / n)
      Filter.atTop (nhds (objective p f v)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let κ := objective p f v
  let η := ε/(2*(|κ|+1))
  let K := 4*B^2*(1+1/η)
  have hη : 0 < η := by unfold η; positivity
  have hK : 0 ≤ K := by unfold K; positivity
  have he : η*κ ≤ ε/2 := by
    have hg : η * (2*(|κ|+1)) = ε := by unfold η; field_simp
    linarith only [hg, hη, mul_le_mul_of_nonneg_left (le_abs_self κ) hη.le]
  obtain ⟨N,hN⟩ := exists_nat_gt (2*K/ε)
  refine ⟨N, fun n hn => ?_⟩
  have h1 : 2*K/ε < (n:ℝ) := hN.trans_le (by exact_mod_cast hn)
  have hn1 : (0:ℝ) < n := (by positivity : 0 ≤ 2*K/ε).trans_lt h1
  have h2 := (div_lt_iff₀ hε).mp h1
  rw [Real.dist_eq, div_sub' hn1.ne', abs_div, abs_of_pos hn1, div_lt_iff₀ hn1]
  have hg := variance_bound hp hP hs ht hπ hf hv hb hη n
  change |varianceOfSum p P f n - n*κ| ≤ η*(n*κ)+K at hg
  change |varianceOfSum p P f n - n*κ| < _
  linarith only [h2, hg, mul_le_mul_of_nonneg_left he hn1.le]

end

end

-- Target comparisons and dependency checks.
example : ∀ {α : Type} (P : α → α → ℝ) (n : ℕ) (x y : α) (u : Path α n), pathWeight P (n+1) x (Fin.cons y u) = P x y * pathWeight P n y u := FrontierRL.Risk068.pathWeight_cons
#print axioms FrontierRL.Risk068.pathWeight_cons
example : ∀ {α : Type} {P : α → α → ℝ} (_hp : ∀ x y, 0 ≤ P x y) (n : ℕ) (x : α) (u : Path α n), 0 ≤ pathWeight P n x u := FrontierRL.Risk068.pathWeight_nonneg
#print axioms FrontierRL.Risk068.pathWeight_nonneg
example : ∀ {α : Type} [Fintype α], ∀ (n : ℕ) (g : Path α (n+1) → ℝ), ∑ v, g v = ∑ y, ∑ u : Path α n, g (Fin.cons y u) := FrontierRL.Risk068.sum_split
#print axioms FrontierRL.Risk068.sum_split
example : ∀ {α : Type} [Fintype α], ∀ {P : α → α → ℝ} (_hp : ∀ x, ∑ y, P x y = 1) (n : ℕ) (x : α), ∑ u, pathWeight P n x u = 1 := FrontierRL.Risk068.pathWeight_total
#print axioms FrontierRL.Risk068.pathWeight_total
example : ∀ {α : Type} [Fintype α], ∀ (P Q : α → α → ℝ) (_hp : ∀ x y, 0 ≤ P x y) (_hq : ∀ x y, 0 ≤ Q x y) (n : ℕ) (x : α), affinity (pathWeight P (n+1) x) (pathWeight Q (n+1) x) = ∑ y, √(P x y) * √(Q x y) * affinity (pathWeight P n y) (pathWeight Q n y) := FrontierRL.Risk068.affinity_step
#print axioms FrontierRL.Risk068.affinity_step
example : ∀ {α : Type} [Fintype α], ∀ (p q : α → ℝ) (_hp : ∀ y, 0 ≤ p y) (_hq : ∀ y, 0 ≤ q y) (_sp : ∑ y, p y = 1) (_sq : ∑ y, q y = 1), cost p q = 2 - 2 * affinity p q := FrontierRL.Risk068.cost_identity
#print axioms FrontierRL.Risk068.cost_identity
example : ∀ {α : Type} [Fintype α], ∀ (p q : α → ℝ) (_hp : ∀ y, 0 ≤ p y) (_hq : ∀ y, 0 ≤ q y) (_sp : ∑ y, p y = 1) (_sq : ∑ y, q y = 1), affinity p q ≤ 1 := FrontierRL.Risk068.affinity_le
#print axioms FrontierRL.Risk068.affinity_le
example : ∀ {α : Type} [Fintype α], ∀ (P Q : α → α → ℝ) (_hp : ∀ x y, 0 ≤ P x y) (_hq : ∀ x y, 0 ≤ Q x y) (_sp : ∀ x, ∑ y, P x y = 1) (_sq : ∀ x, ∑ y, Q x y = 1) {c : ℝ} (_hc : 0 ≤ c) (_hc' : ∀ x, cost (P x) (Q x) ≤ c) (n : ℕ) (x : α), cost (pathWeight P n x) (pathWeight Q n x) ≤ n * c := FrontierRL.Risk068.path_cost
#print axioms FrontierRL.Risk068.path_cost
example : ∀ {α : Type} [Fintype α], ∀ (p q : α → ℝ) (_hp : ∀ y, 0 ≤ p y) (_hq : ∀ y, 0 ≤ q y) (_support : ∀ y, q y = 0 → p y = 0), cost p q ≤ ∑ y, (p y - q y)^2 / q y := FrontierRL.Risk068.cost_le_chi
#print axioms FrontierRL.Risk068.cost_le_chi
example : ∀ {α : Type} [Fintype α], ∀ (p q : α → ℝ) (_hp : ∀ y, 0 ≤ p y) (_hq : ∀ y, 0 ≤ q y) (_sp : ∑ y, p y = 1), 1/2 - cost p q ≤ ∑ y, min (p y) (q y) := FrontierRL.Risk068.overlap_lower
#print axioms FrontierRL.Risk068.overlap_lower
example : ∀ {α : Type} [Fintype α], ∀ (p q : α → ℝ) (_hp : ∀ y, 0 ≤ p y) (_hq : ∀ y, 0 ≤ q y) (_sp : ∑ y, p y = 1) (_h : cost p q ≤ 1/8) (u v : ℝ) (f : α → ℝ), 3/16 * |u-v| ≤ max (risk p u f) (risk q v f) := FrontierRL.Risk068.risk_pair
#print axioms FrontierRL.Risk068.risk_pair
example : ∀ {α : Type} [Fintype α], ∀ (P Q : α → α → ℝ) (_hp : ∀ x y, 0 ≤ P x y) (_hq : ∀ x y, 0 ≤ Q x y) (_sp : ∀ x, ∑ y, P x y = 1) (_sq : ∀ x, ∑ y, Q x y = 1) (_support : ∀ x y, Q x y = 0 → P x y = 0) {c : ℝ} (_hc : 0 ≤ c) (_row : ∀ x, ∑ y, (P x y - Q x y)^2 / Q x y ≤ c) (n : ℕ) (_small : n * c ≤ 1/8) (x : α) (u v : ℝ) (f : Path α n → ℝ), 3/16 * |u-v| ≤ max (risk (pathWeight P n x) u f) (risk (pathWeight Q n x) v f) := FrontierRL.Risk068.path_testing
#print axioms FrontierRL.Risk068.path_testing
example : ∀ {α : Type} [Fintype α], ∀ {p : α → ℝ} {P : α → α → ℝ} (_hb : balance p P) (_h : ∀ x, ∑ y, P x y = 1) (y : α), ∑ x, p x * P x y = p y := FrontierRL.Risk068.stationary_of_balance
#print axioms FrontierRL.Risk068.stationary_of_balance
example : ∀ {α : Type} [Fintype α], ∀ {p : α → ℝ} {P : α → α → ℝ} (_hb : balance p P) (_h : ∀ x, ∑ y, P x y = 1) (v : α → ℝ), 2 * dirichlet p P v = ∑ x, ∑ y, p x * P x y * (v x - v y)^2 := FrontierRL.Risk068.dirichlet_pairs
#print axioms FrontierRL.Risk068.dirichlet_pairs
example : ∀ {α : Type} [Fintype α], ∀ {p : α → ℝ} {P : α → α → ℝ} (_hp : ∀ x, 0 ≤ p x) (_hP : ∀ x y, 0 ≤ P x y) (_hb : balance p P) (_h : ∀ x, ∑ y, P x y = 1) (z : α) {a : ℝ} (_ha : 0 ≤ a) (_hstar : ∀ x, x ≠ z → a ≤ p x * P x z) (v : α → ℝ) (_hv : ∑ x, v x = 0), a * ∑ x, (v x)^2 ≤ dirichlet p P v := FrontierRL.Risk068.dirichlet_star
#print axioms FrontierRL.Risk068.dirichlet_star
example : ∀ (l : ℕ), Fintype.card (Space l) = l + 3 := FrontierRL.Risk068.size
#print axioms FrontierRL.Risk068.size
example : ∀ (l : ℕ) (z p m leaf : ℝ), ∑ i : Space l, tab z p m leaf i = z + (p + (m + l * leaf)) := FrontierRL.Risk068.tab_total
#print axioms FrontierRL.Risk068.tab_total
example : ∀ {l : ℕ}, ∀ (a q x : ℝ) (z : Space l), ∑ y, policy a q x z y = 1 := FrontierRL.Risk068.policy_total
#print axioms FrontierRL.Risk068.policy_total
example : ∀ {a : ℝ} (_ha : 0 < a) (l : ℕ) (x : ℝ), ∑ y : Space l, stat a x y = 1 := FrontierRL.Risk068.stat_total
#print axioms FrontierRL.Risk068.stat_total
example : ∀ {a x : ℝ} (_ha : 0 < a) (_hx : x < 1) (l : ℕ), hub a x l * (send a x l / 2) = x / 2 * (4 * a) := FrontierRL.Risk068.hub_send
#print axioms FrontierRL.Risk068.hub_send
example : ∀ {a x : ℝ} (_ha : 0 < a) (_hx : x < 1) (q : ℝ) (l : ℕ), balance (stat (l := l) a x) (policy a q x) := FrontierRL.Risk068.reversible
#print axioms FrontierRL.Risk068.reversible
example : ∀ {l : ℕ}, ∀ {a x : ℝ} (_ha : 0 < a) (_hs : a * (l + 3) ≤ 1/8) (_hl : 1/2 ≤ x) (_hr : x ≤ 5/8), (1:ℝ) ≤ scale a l ∧ scale a l ≤ 3/2 ∧ 1/4 ≤ hub a x l ∧ 4*a ≤ send a x l ∧ send a x l ≤ 10*a ∧ 1/2 ≤ 1 - send a x l - l * (4*a) := FrontierRL.Risk068.hub_bounds
#print axioms FrontierRL.Risk068.hub_bounds
example : ∀ {l : ℕ}, ∀ {a x q : ℝ} (_ha : 0 < a) (_hs : a * (l + 3) ≤ 1/8) (_hl : 1/2 ≤ x) (_hr : x ≤ 5/8) (_hq : 0 ≤ q) (_hq' : q ≤ 1/8), (∀ i j : Space l, 0 ≤ policy a q x i j) ∧ (∀ i : Space l, 0 < policy a q x i none) ∧ (∀ i : Space l, 0 < policy a q x none i) := FrontierRL.Risk068.admissible_rows
#print axioms FrontierRL.Risk068.admissible_rows
example : ∀ {l : ℕ}, ∀ {a x : ℝ} (_ha : 0 < a) (_hs : a * (l + 3) ≤ 1/8) (_hl : 1/2 ≤ x) (_hr : x ≤ 5/8) (i : Space l), 0 < stat a x i := FrontierRL.Risk068.stat_positive
#print axioms FrontierRL.Risk068.stat_positive
example : ∀ {l : ℕ}, ∀ {a x q : ℝ} (_ha : 0 < a) (_hs : a * (l + 3) ≤ 1/8) (_hl : 1/2 ≤ x) (_hr : x ≤ 5/8) (_hq : 0 ≤ q) (_hq' : q ≤ 1/8) (v : Space l → ℝ) (_hv : ∑ i, v i = 0), a * ∑ i, (v i)^2 ≤ dirichlet (stat a x) (policy a q x) v := FrontierRL.Risk068.coercive
#print axioms FrontierRL.Risk068.coercive
example : ∀ (l : ℕ) (t : ℝ), ∑ i : Space l, signal t i = 0 := FrontierRL.Risk068.signal_sum
#print axioms FrontierRL.Risk068.signal_sum
example : ∀ (l : ℕ) (a x t : ℝ), ∑ i : Space l, stat a x i * signal t i = 0 := FrontierRL.Risk068.signal_centered
#print axioms FrontierRL.Risk068.signal_centered
example : ∀ (l : ℕ) (t : ℝ), ∑ i : Space l, (signal t i)^2 = 2 * t^2 := FrontierRL.Risk068.signal_norm
#print axioms FrontierRL.Risk068.signal_norm
example : ∀ {l : ℕ}, ∀ (a q x t : ℝ) (i : Space l), op (policy a q x) (signal t) i = (1 - (4 * a + 2 * q)) * signal t i := FrontierRL.Risk068.eigen
#print axioms FrontierRL.Risk068.eigen
example : ∀ {l : ℕ}, ∀ {a q : ℝ} (_h : 0 < 4*a + 2*q) (x t : ℝ) (i : Space l), signal (t / (4*a + 2*q)) i - op (policy a q x) (signal (t / (4*a + 2*q))) i = signal t i := FrontierRL.Risk068.poisson_solution
#print axioms FrontierRL.Risk068.poisson_solution
example : ∀ (l : ℕ) (a x t lam : ℝ), objective (stat (l := l) a x) (signal t) (signal (t/lam)) = x * t^2 * (2/lam - 1) := FrontierRL.Risk068.objective_formula
#print axioms FrontierRL.Risk068.objective_formula
example : ∀ {l : ℕ}, ∀ {a y q : ℝ} (_ha : 0 < a) (_hs : a * (l + 3) ≤ 1/8) (_hl : 1/2 ≤ y) (_hr : y ≤ 5/8) (x : ℝ) (i j : Space l), policy a q y i j = 0 → policy a q x i j = 0 := FrontierRL.Risk068.policy_support
#print axioms FrontierRL.Risk068.policy_support
example : ∀ {l : ℕ}, ∀ {a δ : ℝ} (_ha : 0 < a) (_hs : a * (l + 3) ≤ 1/8) (_hd : 0 ≤ δ) (_hd' : δ ≤ 1/8), 0 ≤ send a (1/2+δ) l - send a (1/2) l ∧ send a (1/2+δ) l - send a (1/2) l ≤ 32 * a * δ := FrontierRL.Risk068.sender_gap
#print axioms FrontierRL.Risk068.sender_gap
example : ∀ {l : ℕ}, ∀ {a δ : ℝ} (_ha : 0 < a) (_hs : a * (l + 3) ≤ 1/8) (_hd : 0 ≤ δ) (_hd' : δ ≤ 1/8) (q : ℝ) (i : Space l), ∑ j, (policy a q (1/2) i j - policy a q (1/2+δ) i j)^2 / policy a q (1/2+δ) i j ≤ 342*a*δ^2 := FrontierRL.Risk068.sender_cost
#print axioms FrontierRL.Risk068.sender_cost
example : ∀ {α : Type} [Fintype α], ∀ {P : α → α → ℝ} {p f v : α → ℝ} {z : α} {a B : ℝ} (_hc : Certificate P p f v z a B) (i j : α), 0 < ∑ k, P i k * P k j := FrontierRL.Risk068.certificate_square
#print axioms FrontierRL.Risk068.certificate_square
example : ∀ {l : ℕ}, ∀ {a x q B t : ℝ} (_ha : 0 < a) (_hs : a * (l + 3) ≤ 1/8) (_hl : 1/2 ≤ x) (_hr : x ≤ 5/8) (_hq : 0 ≤ q) (_hq' : q ≤ 1/8) (_ht : 0 ≤ t) (_ht' : t ≤ 1) (_hV : 2*t ≤ B * (4*a + 2*q)), Certificate (policy (l := l) a q x) (stat a x) (signal t) (signal (t / (4*a + 2*q))) none a B := FrontierRL.Risk068.hub_certificate
#print axioms FrontierRL.Risk068.hub_certificate
example : ∀ {a B : ℝ} (_ha : 0 < a) (_ha' : a ≤ 1) (_hB : 0 < B), 1 ≤ spanCap a B ∧ a * spanCap a B ≤ 1 ∧ 0 ≤ amplitude B ∧ amplitude B ≤ 1 ∧ spanCap a B * amplitude B ≤ B := FrontierRL.Risk068.span_bounds
#print axioms FrontierRL.Risk068.span_bounds
example : ∀ {l : ℕ}, ∀ {a B x : ℝ} (_ha : 0 < a) (_hs : a * (l + 3) ≤ 1/8) (_hB : 0 < B) (_hl : 1/2 ≤ x) (_hr : x ≤ 5/8), Certificate (policy (l := l) a (1/(8*spanCap a B)) x) (stat a x) (signal (amplitude B/8)) (signal (amplitude B/8 / (4*a + 2*(1/(8*spanCap a B))))) none a B := FrontierRL.Risk068.at_scale
#print axioms FrontierRL.Risk068.at_scale
example : ∀ {a : ℝ} (_ha : 0 < a) (n : ℕ), 0 ≤ factor a n / 64 ∧ factor a n / 64 ≤ 1/8 ∧ n * (342 * a * (factor a n / 64)^2) ≤ 1/8 := FrontierRL.Risk068.factor_bounds
#print axioms FrontierRL.Risk068.factor_bounds
example : ∀ {a B : ℝ} (_ha : 0 < a) (_ha' : a ≤ 1/24) (_hB : 0 < B) (n l : ℕ), let t := amplitude B / 8; let q := 1 / (8 * spanCap a B); let v := signal (l := l) (t / (4*a + 2*q)); scaleRisk a B * factor a n / (64*272) ≤ |objective (stat a (1/2)) (signal t) v - objective (stat a (1/2+factor a n / 64)) (signal t) v| := FrontierRL.Risk068.separated
#print axioms FrontierRL.Risk068.separated
example : ∀ (l n : ℕ) {a B : ℝ} (_ha : 0 < a) (_hs : a * (l + 3) ≤ 1/8) (_hB : 0 < B), ∃ (P Q : Space l → Space l → ℝ) (p q f v : Space l → ℝ), Certificate P p f v none a B ∧ Certificate Q q f v none a B ∧ ∀ (start : Space l) (estimate : Path (Space l) n → ℝ), scaleRisk a B * factor a n / 131072 ≤ max (risk (pathWeight P n start) (objective p f v) estimate) (risk (pathWeight Q n start) (objective q f v) estimate) := FrontierRL.Risk068.lower_three_or_more
#print axioms FrontierRL.Risk068.lower_three_or_more
example : ∀ {q : ℝ} (_hp : 0 < q) (_hu : q < 1) (i j : Bool), 0 < flipKernel q i j := FrontierRL.Risk068.flip_positive
#print axioms FrontierRL.Risk068.flip_positive
example : ∀ {a q : ℝ} (_ha : a ≤ q) (v : Bool → ℝ) (_h : ∑ i, v i = 0), a * ∑ i, (v i)^2 ≤ dirichlet uniformTwo (flipKernel q) v := FrontierRL.Risk068.flip_coercive
#print axioms FrontierRL.Risk068.flip_coercive
example : ∀ (q t : ℝ), objective uniformTwo (contrast t) (contrast (t/(2*q))) = t^2*(1/q-1) := FrontierRL.Risk068.flip_objective
#print axioms FrontierRL.Risk068.flip_objective
example : ∀ {a q t B : ℝ} (_ha : 0 < a) (_hl : a ≤ q) (_hu : q < 1) (_ht : 0 ≤ t) (_ht1 : t ≤ 1) (_hs : t ≤ q*B), Certificate (flipKernel q) uniformTwo (contrast t) (contrast (t/(2*q))) false a B := FrontierRL.Risk068.flip_certificate
#print axioms FrontierRL.Risk068.flip_certificate
example : ∀ {a B : ℝ} (_ha : 0 < a) (_hu : a < 1) (_hb : 0 < B), a ≤ flipBase a B ∧ 3*(1-a)/4 ≤ 1-flipBase a B ∧ flipBase a B*spanCap a B ≤ 1 ∧ amplitude B/8 ≤ flipBase a B*B := FrontierRL.Risk068.flip_base_bounds
#print axioms FrontierRL.Risk068.flip_base_bounds
example : ∀ {a B : ℝ} (_ha : 0 < a) (_hu : a < 1) (_hb : 0 < B) {n : ℕ} (_hn : 1 ≤ n), let q := flipBase a B; let δ := twoFactor a B n/8; 0 ≤ δ ∧ δ ≤ (1-a)/8 ∧ n * (2*q*δ^2/(1-a)) ≤ 1/8 := FrontierRL.Risk068.two_budget
#print axioms FrontierRL.Risk068.two_budget
example : ∀ {a q δ : ℝ} (_ha : 0 < a) (_hq : 0 < q) (_hr : 3*(1-a)/4 ≤ 1-q) (_hd : 0 ≤ δ) (_hd' : δ ≤ (1-a)/8), q ≤ (1+δ)*q ∧ (1+δ)*q ≤ 2*q ∧ (1-a)/2 ≤ 1-(1+δ)*q := FrontierRL.Risk068.flip_increment
#print axioms FrontierRL.Risk068.flip_increment
example : ∀ {q Q δ a : ℝ} (_he : a < 1) (_hq : 0 < q) (_hQ : q ≤ Q) (_hR : (1-a)/2 ≤ 1-Q) (_h : Q = (1+δ)*q), (q-Q)^2/Q + ((1-q)-(1-Q))^2/(1-Q) ≤ 2*q*δ^2/(1-a) := FrontierRL.Risk068.flip_ratio
#print axioms FrontierRL.Risk068.flip_ratio
example : ∀ {q Q δ a : ℝ} (_he : a < 1) (_hq : 0 < q) (_hQ : q ≤ Q) (_hR : (1-a)/2 ≤ 1-Q) (_h : Q = (1+δ)*q) (x : Bool), ∑ y, (flipKernel q x y-flipKernel Q x y)^2 / flipKernel Q x y ≤ 2*q*δ^2/(1-a) := FrontierRL.Risk068.flip_chi
#print axioms FrontierRL.Risk068.flip_chi
example : ∀ {q Q δ d t : ℝ} (_hq : 0 < q) (_hQ : q ≤ Q) (_hd : 0 ≤ δ) (_h : Q = (1+δ)*q) (_hspan : Q*d ≤ 2), t^2*d*δ/2 ≤ |objective uniformTwo (contrast t) (contrast (t/(2*q))) - objective uniformTwo (contrast t) (contrast (t/(2*Q)))| := FrontierRL.Risk068.two_separation
#print axioms FrontierRL.Risk068.two_separation
example : ∀ (n : ℕ) (_hn : 1 ≤ n) {a B : ℝ} (_ha : 0 < a) (_hu : a < 1) (_hb : 0 < B), ∃ (P Q : Bool → Bool → ℝ) (p f v w : Bool → ℝ), Certificate P p f v false a B ∧ Certificate Q p f w false a B ∧ ∀ (start : Bool) (estimate : Path Bool n → ℝ), scaleRisk a B * twoFactor a B n / 8192 ≤ max (risk (pathWeight P n start) (objective p f v) estimate) (risk (pathWeight Q n start) (objective p f w) estimate) := FrontierRL.Risk068.lower_two
#print axioms FrontierRL.Risk068.lower_two
example : ∀ (m l : ℕ), (Fintype.card (Groups m l) : ℝ) = sizeG m l := FrontierRL.Risk068.sizeG_card
#print axioms FrontierRL.Risk068.sizeG_card
example : ∀ (m l : ℕ) (x y z : ℝ), ∑ i : Groups m l, block x y z i = m*(x+y+z) := FrontierRL.Risk068.block_sum
#print axioms FrontierRL.Risk068.block_sum
example : ∀ {m l : ℕ}, ∀ (i : Groups m l), ∑ j, skew i j = 0 := FrontierRL.Risk068.skew_row
#print axioms FrontierRL.Risk068.skew_row
example : ∀ {m l : ℕ}, ∀ (i j : Groups m l), skew i j = -skew j i := FrontierRL.Risk068.skew_sign
#print axioms FrontierRL.Risk068.skew_sign
example : ∀ {m l : ℕ}, ∀ (i j : Groups m l), |skew i j| ≤ 1 := FrontierRL.Risk068.skew_range
#print axioms FrontierRL.Risk068.skew_range
example : ∀ {m l : ℕ}, ∀ (j : Groups m l), ∑ i, skew i j = 0 := FrontierRL.Risk068.skew_col
#print axioms FrontierRL.Risk068.skew_col
example : ∀ {m l : ℕ}, ∀ (i : Groups m l), skew i i = 0 := FrontierRL.Risk068.skew_diag
#print axioms FrontierRL.Risk068.skew_diag
example : ∀ {m l : ℕ}, ∀ (_hm : 1 ≤ m) (_hl : l ≤ 2), 3 ≤ sizeG m l ∧ 3*m ≤ sizeG m l ∧ sizeG m l ≤ 5*m := FrontierRL.Risk068.size_bounds
#print axioms FrontierRL.Risk068.size_bounds
example : ∀ {m l : ℕ}, ∀ (_hs : 3 ≤ sizeG m l) (c : ℝ) (i : Groups m l), ∑ j, cycleP c i j = 1 := FrontierRL.Risk068.cycle_rows
#print axioms FrontierRL.Risk068.cycle_rows
example : ∀ {m l : ℕ}, ∀ (_hs : 3 ≤ sizeG m l) (c : ℝ) (j : Groups m l), ∑ i, cycleP c i j = 1 := FrontierRL.Risk068.cycle_cols
#print axioms FrontierRL.Risk068.cycle_cols
example : ∀ {m l : ℕ}, ∀ (c : ℝ) (i : Groups m l), cycleP c i i = 0 := FrontierRL.Risk068.cycle_zero
#print axioms FrontierRL.Risk068.cycle_zero
example : ∀ {m l : ℕ}, ∀ {c : ℝ} (_hs : 3 ≤ sizeG m l) (_hc : 0 ≤ c) (_hu : c ≤ 1/2) {i j : Groups m l} (_hne : i ≠ j), 1/2/(sizeG m l-1) ≤ cycleP c i j := FrontierRL.Risk068.cycle_floor
#print axioms FrontierRL.Risk068.cycle_floor
example : ∀ {m l : ℕ}, ∀ {c : ℝ} (_hs : 3 ≤ sizeG m l) (_hc : 0 ≤ c) (_hu : c ≤ 1/2) {i j : Groups m l} (_hne : i ≠ j), 0 < cycleP c i j := FrontierRL.Risk068.cycle_positive
#print axioms FrontierRL.Risk068.cycle_positive
example : ∀ {m l : ℕ}, ∀ {c : ℝ} (_hs : 3 ≤ sizeG m l) (_hc : 0 ≤ c) (_hu : c ≤ 1/2) (i j : Groups m l), 0 ≤ cycleP c i j := FrontierRL.Risk068.cycle_nonnegative
#print axioms FrontierRL.Risk068.cycle_nonnegative
example : ∀ {m l : ℕ}, ∀ {c : ℝ} (_hs : 3 ≤ sizeG m l) (_hc : 0 ≤ c) (_hu : c ≤ 1/2) (i j : Groups m l), 0 < ∑ k, cycleP c i k * cycleP c k j := FrontierRL.Risk068.cycle_square
#print axioms FrontierRL.Risk068.cycle_square
example : ∀ {m l : ℕ}, ∀ (_hs : 3 ≤ sizeG m l) (c : ℝ) (j : Groups m l), ∑ i, flat i * cycleP c i j = flat j := FrontierRL.Risk068.cycle_stationary
#print axioms FrontierRL.Risk068.cycle_stationary
example : ∀ {m l : ℕ}, ∀ (c : ℝ) (v : Groups m l → ℝ) (_hv : ∑ i, v i = 0) (i : Groups m l), op (cycleP c) v i = (-v i + c*(∑ j, skew i j*v j))/(sizeG m l-1) := FrontierRL.Risk068.cycle_op
#print axioms FrontierRL.Risk068.cycle_op
example : ∀ {m l : ℕ}, ∀ (v : Groups m l → ℝ), ∑ i, v i * (∑ j, skew i j * v j) = 0 := FrontierRL.Risk068.skew_energy
#print axioms FrontierRL.Risk068.skew_energy
example : ∀ {m l : ℕ}, ∀ (_hs : 3 ≤ sizeG m l) (c : ℝ) (v : Groups m l → ℝ) (_hv : ∑ i, v i = 0), dirichlet flat (cycleP c) v = (1/(sizeG m l-1))*∑ i, v i^2 := FrontierRL.Risk068.cycle_gap
#print axioms FrontierRL.Risk068.cycle_gap
example : ∀ (m l : ℕ) (k z : ℝ), ∑ i : Groups m l, plane k z i = 0 := FrontierRL.Risk068.plane_sum
#print axioms FrontierRL.Risk068.plane_sum
example : ∀ (m l : ℕ) (t : ℝ), ∑ i : Groups m l, wave t i = 0 := FrontierRL.Risk068.wave_sum
#print axioms FrontierRL.Risk068.wave_sum
example : ∀ (m l : ℕ) (k z : ℝ), ∑ i : Groups m l, (plane k z i)^2 = 2*m*(1+3*z^2)*k^2 := FrontierRL.Risk068.plane_norm
#print axioms FrontierRL.Risk068.plane_norm
example : ∀ (m l : ℕ) (t k z : ℝ), objective (flat (m := m) (l := l)) (wave t) (plane k z) = 2*m/sizeG m l*t*(2*k-t) := FrontierRL.Risk068.plane_objective
#print axioms FrontierRL.Risk068.plane_objective
example : ∀ {m l : ℕ}, ∀ (k z : ℝ) (i : Groups m l), ∑ j, skew i j * plane k z j = block (m*(k*(-1-z)-2*k*z)) (m*(2*k*z-k*(1-z))) (m*(k*(1-z)-k*(-1-z))) i := FrontierRL.Risk068.plane_rotate
#print axioms FrontierRL.Risk068.plane_rotate
example : ∀ {m l : ℕ}, ∀ {c t k z : ℝ} (_hs : 3 ≤ sizeG m l) (_hz : z*sizeG m l = c*m) (_hk : sizeG m l*(1+3*z^2)*k = (sizeG m l-1)*t) (i : Groups m l), plane k z i - op (cycleP c) (plane k z) i = wave t i := FrontierRL.Risk068.plane_solve
#print axioms FrontierRL.Risk068.plane_solve
example : ∀ {S : ℝ} (_hs : 3 ≤ S) (z : ℝ), (1+3*z^2)*(dilation S z)^2 ≤ 1 := FrontierRL.Risk068.dilation_radius
#print axioms FrontierRL.Risk068.dilation_radius
example : ∀ {m l : ℕ}, ∀ {c a B t : ℝ} (_hm : 1 ≤ m) (_hl : l ≤ 2) (_ha : a ≤ 1/(sizeG m l-1)) (_ht : 0 ≤ t) (_hu : t ≤ 1) (_htB : sizeG m l*t^2 ≤ B^2) (_hc : 0 ≤ c) (_hv : c ≤ 1/2), BoundaryCert (cycleP c) flat (wave t) (wind (m := m) (l := l) c t) a B := FrontierRL.Risk068.cycle_certificate
#print axioms FrontierRL.Risk068.cycle_certificate
example : ∀ {m l : ℕ}, ∀ {c δ : ℝ} (_hs : 3 ≤ sizeG m l) (_hc : 0 ≤ c+δ) (_hu : c+δ ≤ 1/2) (i j : Groups m l), (cycleP c i j-cycleP (c+δ) i j)^2 / cycleP (c+δ) i j ≤ 2*δ^2/(sizeG m l-1) := FrontierRL.Risk068.cycle_cell
#print axioms FrontierRL.Risk068.cycle_cell
example : ∀ {m l : ℕ}, ∀ {c δ : ℝ} (_hs : 3 ≤ sizeG m l) (_hc : 0 ≤ c+δ) (_hu : c+δ ≤ 1/2) (i : Groups m l), ∑ j, (cycleP c i j - cycleP (c+δ) i j)^2 / cycleP (c+δ) i j ≤ 3*δ^2 := FrontierRL.Risk068.cycle_chi
#print axioms FrontierRL.Risk068.cycle_chi
example : ∀ {m l : ℕ}, ∀ {c δ : ℝ} (_hs : 3 ≤ sizeG m l) (_hc : 0 ≤ c+δ) (_hu : c+δ ≤ 1/2) (i j : Groups m l), cycleP (c+δ) i j = 0 → cycleP c i j = 0 := FrontierRL.Risk068.cycle_support
#print axioms FrontierRL.Risk068.cycle_support
example : ∀ {m l : ℕ}, ∀ (_hm : 1 ≤ m) (_hl : l ≤ 2), 1/5 ≤ (m:ℝ)/sizeG m l ∧ (m:ℝ)/sizeG m l ≤ 1/3 := FrontierRL.Risk068.turn_bounds
#print axioms FrontierRL.Risk068.turn_bounds
example : ∀ {x δ : ℝ} (_hl : 1/5 ≤ x) (_hu : x ≤ 1/3) (_hd : 0 ≤ δ) (_hv : δ ≤ 1/8), 3*δ/100 ≤ 1/(1+3*(1/4*x)^2)-1/(1+3*((1/4+δ)*x)^2) := FrontierRL.Risk068.reciprocal_change
#print axioms FrontierRL.Risk068.reciprocal_change
example : ∀ {m l : ℕ}, ∀ (_hm : 1 ≤ m) (_hl : l ≤ 2) {δ : ℝ} (_hd : 0 ≤ δ) (_hv : δ ≤ 1/8), δ/50 ≤ dilation (sizeG m l) (turn m l (1/4)) - dilation (sizeG m l) (turn m l (1/4+δ)) := FrontierRL.Risk068.dilation_change
#print axioms FrontierRL.Risk068.dilation_change
example : ∀ {m l : ℕ}, ∀ (_hm : 1 ≤ m) (_hl : l ≤ 2) {δ : ℝ} (_hd : 0 ≤ δ) (_hv : δ ≤ 1/8) (t : ℝ), 2*δ*t^2/125 ≤ |objective flat (wave t) (wind (m := m) (l := l) (1/4) t) - objective flat (wave t) (wind (m := m) (l := l) (1/4+δ) t)| := FrontierRL.Risk068.cycle_separation
#print axioms FrontierRL.Risk068.cycle_separation
example : ∀ {S B : ℝ} (_hs : 3 ≤ S), 0 ≤ cycleAmplitude S B ∧ cycleAmplitude S B ≤ 1 ∧ S*(cycleAmplitude S B)^2 ≤ B^2 ∧ (cycleAmplitude S B)^2 = min 1 (B^2/S) := FrontierRL.Risk068.cycle_amp_bounds
#print axioms FrontierRL.Risk068.cycle_amp_bounds
example : ∀ {n : ℕ} (_hn : 1 ≤ n), 0 ≤ cycleStep n ∧ cycleStep n ≤ 1/8 ∧ n*(3*(cycleStep n)^2) ≤ 1/8 := FrontierRL.Risk068.cycle_budget
#print axioms FrontierRL.Risk068.cycle_budget
example : ∀ {m l : ℕ}, ∀ {n : ℕ} (_hn : 1 ≤ n) (_hs : 3 ≤ sizeG m l) (B : ℝ), min 1 (B^2/sizeG m l)/(4096*√n) ≤ 3/16 * (2*cycleStep n*(cycleAmplitude (sizeG m l) B)^2/125) := FrontierRL.Risk068.cycle_rate
#print axioms FrontierRL.Risk068.cycle_rate
example : ∀ (m l n : ℕ) (_hm : 1 ≤ m) (_hl : l ≤ 2) (_hn : 1 ≤ n) {a : ℝ} (_ha : a ≤ 1/(sizeG m l-1)) (B : ℝ), ∃ (P Q : Groups m l → Groups m l → ℝ) (p f v w : Groups m l → ℝ), BoundaryCert P p f v a B ∧ BoundaryCert Q p f w a B ∧ ∀ (start : Groups m l) (estimate : Path (Groups m l) n → ℝ), min 1 (B^2/sizeG m l)/(4096*√n) ≤ max (risk (pathWeight P n start) (objective p f v) estimate) (risk (pathWeight Q n start) (objective p f w) estimate) := FrontierRL.Risk068.lower_boundary
#print axioms FrontierRL.Risk068.lower_boundary
example : ∀ (S n : ℕ) (_hs : 3 ≤ S) (_hn : 1 ≤ n) {a : ℝ} (_ha : a ≤ 1/((S:ℝ)-1)) (B : ℝ), ∃ (m l : ℕ), Fintype.card (Groups m l) = S ∧ ∃ (P Q : Groups m l → Groups m l → ℝ) (p f v w : Groups m l → ℝ), BoundaryCert P p f v a B ∧ BoundaryCert Q p f w a B ∧ ∀ (start : Groups m l) (estimate : Path (Groups m l) n → ℝ), min 1 (B^2/S)/(4096*√n) ≤ max (risk (pathWeight P n start) (objective p f v) estimate) (risk (pathWeight Q n start) (objective p f w) estimate) := FrontierRL.Risk068.lower_entire_range
#print axioms FrontierRL.Risk068.lower_entire_range
example : ∀ {α : Type} [Fintype α], ∀ (P : α → α → ℝ) (n : ℕ) (x : α) (h : Path α (n+1) → ℝ), startAverage P (n+1) x h = ∑ y, P x y * startAverage P n y (fun u => h (Fin.cons y u)) := FrontierRL.Risk068.start_split
#print axioms FrontierRL.Risk068.start_split
example : ∀ {α : Type} [Fintype α], ∀ {P : α → α → ℝ} (_hs : ∀ i, ∑ j, P i j = 1) (n : ℕ) (x : α) (c : ℝ), startAverage P n x (fun _ => c) = c := FrontierRL.Risk068.start_const
#print axioms FrontierRL.Risk068.start_const
example : ∀ {α : Type} [Fintype α], ∀ (P : α → α → ℝ) (n : ℕ) (x : α) (f g : Path α n → ℝ), startAverage P n x (fun t => f t+g t) = startAverage P n x f + startAverage P n x g := FrontierRL.Risk068.start_add
#print axioms FrontierRL.Risk068.start_add
example : ∀ {α : Type} [Fintype α], ∀ (P : α → α → ℝ) (n : ℕ) (x : α) (c : ℝ) (f : Path α n → ℝ), startAverage P n x (fun t => c*f t) = c*startAverage P n x f := FrontierRL.Risk068.start_scale
#print axioms FrontierRL.Risk068.start_scale
example : ∀ {α : Type} [Fintype α], ∀ {P : α → α → ℝ} (_hs : ∀ i, ∑ j, P i j = 1) {p : α → ℝ} (_ht : ∑ i, p i = 1) (n : ℕ) (c : ℝ), pathAverage p P n (fun _ _ => c) = c := FrontierRL.Risk068.path_const
#print axioms FrontierRL.Risk068.path_const
example : ∀ {α : Type} [Fintype α], ∀ (p : α → ℝ) (P : α → α → ℝ) (n : ℕ) (f g : α → Path α n → ℝ), pathAverage p P n (fun x t => f x t+g x t) = pathAverage p P n f + pathAverage p P n g := FrontierRL.Risk068.path_add
#print axioms FrontierRL.Risk068.path_add
example : ∀ {α : Type} [Fintype α], ∀ (p : α → ℝ) (P : α → α → ℝ) (n : ℕ) (c : ℝ) (f : α → Path α n → ℝ), pathAverage p P n (fun x t => c*f x t) = c*pathAverage p P n f := FrontierRL.Risk068.path_scale
#print axioms FrontierRL.Risk068.path_scale
example : ∀ {α : Type} [Fintype α], ∀ {p : α → ℝ} {P : α → α → ℝ} (_hp : ∀ i, 0 ≤ p i) (_hP : ∀ i j, 0 ≤ P i j) (n : ℕ) {f g : α → Path α n → ℝ} (_h : ∀ x t, f x t ≤ g x t), pathAverage p P n f ≤ pathAverage p P n g := FrontierRL.Risk068.path_mono
#print axioms FrontierRL.Risk068.path_mono
example : ∀ {α : Type} [Fintype α], ∀ {p : α → ℝ} {P : α → α → ℝ} (_hp : ∀ j, ∑ i, p i*P i j = p j) (v : α → ℝ), ∑ i, p i * op P v i = ∑ j, p j * v j := FrontierRL.Risk068.stationary_op
#print axioms FrontierRL.Risk068.stationary_op
example : ∀ {α : Type} [Fintype α], ∀ {P : α → α → ℝ} (_hs : ∀ i, ∑ j, P i j = 1) (G : α → α → ℝ) (n : ℕ) (x : α), startAverage P (n+1) x (accumulated G (n+1) x) = op P (G x) x + op P (fun y => startAverage P n y (accumulated G n y)) x := FrontierRL.Risk068.accumulated_start
#print axioms FrontierRL.Risk068.accumulated_start
example : ∀ {α : Type} [Fintype α], ∀ {p f : α → ℝ} {P : α → α → ℝ} (_hs : ∀ i, ∑ j, P i j = 1) (_hp : ∀ j, ∑ i, p i*P i j = p j) (_hf : ∑ i, p i*f i = 0) (n : ℕ), pathAverage p P n (accumulated (fun i _ => f i) n) = 0 := FrontierRL.Risk068.stationary_center
#print axioms FrontierRL.Risk068.stationary_center
example : ∀ {α : Type} [Fintype α], ∀ {P G : α → α → ℝ} (_hs : ∀ i, ∑ j, P i j = 1) (_hg : ∀ i, op P (G i) i = 0) (n : ℕ) (x : α), startAverage P n x (accumulated G n x) = 0 := FrontierRL.Risk068.zero_start
#print axioms FrontierRL.Risk068.zero_start
example : ∀ {α : Type} [Fintype α], ∀ {P G : α → α → ℝ} (_hs : ∀ i, ∑ j, P i j = 1) (_hg : ∀ i, op P (G i) i = 0) (n : ℕ) (x : α), startAverage P (n+1) x (fun u => (accumulated G (n+1) x u)^2) = op P (fun y => (G x y)^2) x + op P (fun y => startAverage P n y (fun t => (accumulated G n y t)^2)) x := FrontierRL.Risk068.square_start
#print axioms FrontierRL.Risk068.square_start
example : ∀ {α : Type} [Fintype α], ∀ {P : α → α → ℝ} (_hs : ∀ i, ∑ j, P i j = 1) (v : α → ℝ) (x : α), op P (innovation P v x) x = 0 := FrontierRL.Risk068.innovation_mean
#print axioms FrontierRL.Risk068.innovation_mean
example : ∀ {α : Type} [Fintype α], ∀ {P : α → α → ℝ} (_hs : ∀ i, ∑ j, P i j = 1) (v : α → ℝ) (x : α), op P (fun y => (innovation P v x y)^2) x = op P (fun y => v y^2) x - (op P v x)^2 := FrontierRL.Risk068.innovation_square
#print axioms FrontierRL.Risk068.innovation_square
example : ∀ {α : Type} [Fintype α], ∀ {p f v : α → ℝ} {P : α → α → ℝ} (_hs : ∀ i, ∑ j, P i j = 1) (_hp : ∀ j, ∑ i, p i*P i j = p j) (_hv : ∀ i, v i - op P v i = f i), ∑ x, p x*op P (fun y => (innovation P v x y)^2) x = objective p f v := FrontierRL.Risk068.stationary_objective
#print axioms FrontierRL.Risk068.stationary_objective
example : ∀ {α : Type} [Fintype α], ∀ {p f v : α → ℝ} {P : α → α → ℝ} (_hs : ∀ i, ∑ j, P i j = 1) (_hp : ∀ j, ∑ i, p i*P i j = p j) (_hv : ∀ i, v i - op P v i = f i) (n : ℕ), pathAverage p P n (fun i u => (accumulated (innovation P v) n i u)^2) = n * objective p f v := FrontierRL.Risk068.innovation_total
#print axioms FrontierRL.Risk068.innovation_total
example : ∀ {α : Type} [Fintype α], ∀ {f v : α → ℝ} {P : α → α → ℝ} (_hv : ∀ i, v i - op P v i = f i) (n : ℕ) (i : α) (u : Path α n), accumulated (fun j _ => f j) n i u - accumulated (innovation P v) n i u = v i - v (pathEnd n i u) := FrontierRL.Risk068.telescopes
#print axioms FrontierRL.Risk068.telescopes
example : ∀ {a b B η : ℝ} (_h : |a-b| ≤ 2*B) (_hη : 0 < η), |a^2-b^2| ≤ η*b^2 + 4*B^2*(1+1/η) := FrontierRL.Risk068.quadratic_error
#print axioms FrontierRL.Risk068.quadratic_error
example : ∀ {α : Type} [Fintype α], ∀ {p : α → ℝ} {P : α → α → ℝ} (_hp : ∀ i, 0 ≤ p i) (_hP : ∀ i j, 0 ≤ P i j) (_hs : ∀ i, ∑ j, P i j = 1) (_ht : ∑ i, p i = 1) (n : ℕ) (F G : α → Path α n → ℝ) {η K : ℝ} (_h : ∀ i u, |F i u-G i u| ≤ η*G i u+K), |pathAverage p P n F-pathAverage p P n G| ≤ η*pathAverage p P n G+K := FrontierRL.Risk068.mean_deviation
#print axioms FrontierRL.Risk068.mean_deviation
example : ∀ {α : Type} [Fintype α], ∀ {p f v : α → ℝ} {P : α → α → ℝ} (_hp : ∀ i, 0 ≤ p i) (_hP : ∀ i j, 0 ≤ P i j) (_hs : ∀ i, ∑ j, P i j = 1) (_ht : ∑ i, p i = 1) (_hπ : ∀ j, ∑ i, p i*P i j = p j) (_hf : ∑ i, p i*f i = 0) (_hv : ∀ i, v i - op P v i = f i) {B η : ℝ} (_hb : ∑ i, v i^2 ≤ B^2) (_hη : 0 < η) (n : ℕ), |varianceOfSum p P f n - n*objective p f v| ≤ η*(n*objective p f v)+4*B^2*(1+1/η) := FrontierRL.Risk068.variance_bound
#print axioms FrontierRL.Risk068.variance_bound
example : ∀ {α : Type} [Fintype α], ∀ {p f v : α → ℝ} {P : α → α → ℝ} (_hp : ∀ i, 0 ≤ p i) (_hP : ∀ i j, 0 ≤ P i j) (_hs : ∀ i, ∑ j, P i j = 1) (_ht : ∑ i, p i = 1) (_hπ : ∀ j, ∑ i, p i*P i j = p j) (_hf : ∑ i, p i*f i = 0) (_hv : ∀ i, v i - op P v i = f i) {B : ℝ} (_hb : ∑ i, v i^2 ≤ B^2), Filter.Tendsto (fun n : ℕ => varianceOfSum p P f n / n) Filter.atTop (nhds (objective p f v)) := FrontierRL.Risk068.target_limit
#print axioms FrontierRL.Risk068.target_limit

end FrontierRL.Risk068

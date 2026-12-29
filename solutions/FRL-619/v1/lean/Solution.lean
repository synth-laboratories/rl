import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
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
# Local variance and streaming Q estimation

The finite experiment keeps a random signed action in each context fixed
over every sample. We compute the optimal Q table, average the likelihood
products, bound their second moment, and test estimation in the uniform
context experiment. A separate calculation treats the propagation of
perturbations under a policy and the finite comparison at a tie.
-/

open Finset
namespace StreamQ
noncomputable section

def avg {α : Type} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card α

def avg_const_stmt : Prop :=
  ∀ {α : Type} [Fintype α] [Nonempty α] (b : ℝ), avg (fun _ : α => b) = b

theorem avg_const : avg_const_stmt := by
  intro α inst hn b
  have h : (Fintype.card α : ℝ) ≠ 0 := by positivity
  unfold avg
  rw [sum_const, card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ h

def avg_le_stmt : Prop :=
  ∀ {α : Type} [Fintype α] {f g : α → ℝ}, (∀ x, f x ≤ g x) → avg f ≤ avg g

theorem avg_le : avg_le_stmt := by
  intro α inst f g h
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

def avg_nonneg_stmt : Prop :=
  ∀ {α : Type} [Fintype α] {f : α → ℝ}, (∀ i, 0 ≤ f i) → 0 ≤ avg f

theorem avg_nonneg : avg_nonneg_stmt := by
  intro α inst f h
  exact div_nonneg (sum_nonneg fun i _ => h i) (by positivity)

def avg_add_stmt : Prop :=
  ∀ {α : Type} [Fintype α] (f g : α → ℝ),
    avg (fun x => f x + g x) = avg f + avg g

theorem avg_add : avg_add_stmt := by
  intro α inst f g
  unfold avg
  rw [sum_add_distrib, add_div]

def avg_sub_stmt : Prop :=
  ∀ {α : Type} [Fintype α] (f g : α → ℝ),
    avg (fun x => f x - g x) = avg f - avg g

theorem avg_sub : avg_sub_stmt := by
  intro α inst f g
  unfold avg
  rw [sum_sub_distrib, sub_div]

def avg_mul_stmt : Prop :=
  ∀ {α : Type} [Fintype α] (c : ℝ) (f : α → ℝ),
    avg (fun x => c * f x) = c * avg f

theorem avg_mul : avg_mul_stmt := by
  intro α inst c f
  unfold avg
  rw [← mul_sum, mul_div_assoc]

def avg_right_stmt : Prop :=
  ∀ {α : Type} [Fintype α] (c : ℝ) (f : α → ℝ),
    avg (fun x => f x * c) = avg f * c

theorem avg_right : avg_right_stmt := by
  intro α inst c f
  unfold avg
  rw [← sum_mul, div_mul_eq_mul_div]

def avg_eq_stmt : Prop :=
  ∀ {α : Type} [Fintype α] {f g : α → ℝ}, (∀ x, f x = g x) → avg f = avg g

theorem avg_eq : avg_eq_stmt := by
  intro α inst f g h
  rw [funext h]

def sum_scale_stmt : Prop :=
  ∀ {α : Type} [Fintype α] (f : α → ℝ) (y : ℝ), (∑ i, f i) / y = ∑ i, f i / y

theorem sum_scale : sum_scale_stmt := by
  intro α inst f y
  simp only [div_eq_mul_inv, sum_mul]

def avg_exchange_stmt : Prop :=
  ∀ {α β : Type} [Fintype α] [Fintype β] (f : α → β → ℝ),
    avg (fun x => avg (f x)) = avg (fun y => avg (fun x => f x y))

theorem avg_exchange : avg_exchange_stmt := by
  intro α β a b f
  unfold avg
  rw [← sum_scale, ← sum_scale, sum_comm]
  ring

def avg_pair_stmt : Prop :=
  ∀ {α β : Type} [Fintype α] [Fintype β] (f : α × β → ℝ),
    avg f = avg (fun i => avg (fun j => f (i,j)))

theorem avg_pair : avg_pair_stmt := by
  intro α β a b f
  unfold avg
  rw [Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type, ← sum_scale]
  ring

def avg_bool_stmt : Prop := ∀ f : Bool → ℝ, avg f = (f true + f false) / 2

theorem avg_bool : avg_bool_stmt := by
  intro f
  simp [avg]

def avg_iid_stmt : Prop :=
  ∀ {α : Type} [Fintype α] (n : ℕ) (f : α → ℝ),
    avg (fun a : Fin n → α => ∏ i, f (a i)) = (avg f)^n

theorem avg_iid : avg_iid_stmt := by
  intro α inst n f
  unfold avg
  rw [← Fintype.sum_pow, Fintype.card_pi_const, Nat.cast_pow, div_pow]

def avg_product_stmt : Prop :=
  ∀ {α : Type} [Fintype α] (n : ℕ) (f : Fin n → α → ℝ),
    avg (fun a : Fin n → α => ∏ i, f i (a i)) = ∏ i, avg (f i)

theorem avg_product : avg_product_stmt := by
  intro α inst n f
  unfold avg
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => α) f, Fintype.card_pi_const,
      Nat.cast_pow, prod_div_distrib, prod_const, card_univ, Fintype.card_fin]

def avg_witness_stmt : Prop :=
  ∀ {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ), ∃ i, avg f ≤ f i

theorem avg_witness : avg_witness_stmt := by
  intro α inst hn f
  obtain ⟨i, _, hi⟩ := exists_max_image univ f univ_nonempty
  refine ⟨i, ?_⟩
  exact (avg_le (g := fun _ : α => f i) fun j => hi j (mem_univ _)).trans_eq
    (avg_const (α := α) _)

def avg_diag_stmt : Prop :=
  ∀ {m : ℕ} (i : Fin m) (a b : ℝ),
    avg (fun j : Fin m => if i = j then a else b) =
      b + (a-b)/(m : ℝ)

theorem avg_diag : avg_diag_stmt := by
  intro m i a b
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne'
  have he : (fun j : Fin m => if i = j then a else b) =
      fun j => b + if i = j then a-b else 0 := by
    funext j
    by_cases h : i = j <;> simp [h]
  rw [he]
  unfold avg
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    sum_ite_eq, mem_univ, if_true]
  field_simp

/-! ## A fixed optimal action in every context -/

abbrev Slot (m : ℕ) := Fin m × Bool
abbrev Law (s m : ℕ) := Fin s → Slot m
abbrev Sample (s m : ℕ) := Fin s × Slot m
abbrev History (s m T : ℕ) := Fin T → Sample s m
abbrev Table (s m : ℕ) := Fin s → Bool → Slot m → ℝ

def sg (b : Bool) : ℝ := if b then 1 else -1

def bit (b : Bool) : ℝ := if b then 1 else 0

def spike {m : ℕ} (p : Slot m) (k : Fin m) : ℝ :=
  if p.1 = k then sg p.2 else 0

def hit {m : ℕ} (p q : Slot m) : ℝ := spike p q.1 * sg q.2

def mark {s m : ℕ} (a : ℝ) (θ : Law s m) (o : Sample s m) :=
  1 + 2 * a * hit (θ o.1) o.2

def prob {m : ℕ} (a : ℝ) (p q : Slot m) := 1/2 + a * hit p q

def sg_abs_stmt : Prop := ∀ b, |sg b| = 1

theorem sg_abs : sg_abs_stmt := by
  intro b
  cases b <;> norm_num [sg]

def hit_abs_stmt : Prop := ∀ {m : ℕ} (p q : Slot m), |hit p q| ≤ 1

theorem hit_abs : hit_abs_stmt := by
  intro m p q
  rw [hit, abs_mul, sg_abs, mul_one]
  unfold spike
  split
  · exact (sg_abs _).le
  · norm_num

def hit_one_stmt : Prop := ∀ {m : ℕ} (p q : Slot m), hit p q = 1 ↔ p = q

theorem hit_one : hit_one_stmt := by
  intro m p q
  obtain ⟨j,x⟩ := p
  obtain ⟨k,y⟩ := q
  by_cases h : j = k
  · subst k
    cases x <;> cases y <;> norm_num [hit, spike, sg]
  · simp [hit, spike, h]

def interior_stmt : Prop :=
  ∀ {m : ℕ} (p q : Slot m) (a : ℝ), 0 ≤ a → a ≤ 1/4 →
    1/4 ≤ prob a p q ∧ prob a p q ≤ 3/4

theorem interior : interior_stmt := by
  intro m p q a ha hb
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hit_abs p q)
  unfold prob
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left h₁ ha, hb]
  · nlinarith only [mul_le_mul_of_nonneg_left h₂ ha, hb]

def mark_kernel_stmt : Prop :=
  ∀ {s m : ℕ} (θ : Law s m) (a : ℝ) (j : Fin s) (k : Fin m) (u z : Bool),
    mark a θ (j,k,z) / 2 =
    if u = z then prob a (θ j) (k,u) else 1 - prob a (θ j) (k,u)

theorem mark_kernel : mark_kernel_stmt := by
  intro s m θ a j k u z
  cases u <;> cases z <;> simp [mark, prob, hit, sg] <;> ring

def erase_action_stmt : Prop :=
  ∀ {m : ℕ} [NeZero m] (p : Slot m) (a : ℝ),
    avg (prob a p) = 1/2

theorem erase_action : erase_action_stmt := by
  intro m hm p a
  rw [avg_pair]
  have h : ∀ k, avg (fun b => prob a p (k,b)) = 1/2 := by
    intro k
    rw [avg_bool]
    simp only [prob, hit, sg]
    norm_num
    ring
  simp_rw [h]
  exact avg_const _

def stateVal (a g H : ℝ) (b : Bool) := bit b + g*H*(1/2+a)

def table {s m : ℕ} (a g H : ℝ) (θ : Law s m) : Table s m :=
  fun j b q => bit b + g*prob a (θ j) q + g^2*H*(1/2+a)

def step {s m : ℕ} (a g : ℝ) (θ : Law s m) (v : Fin s → Bool → ℝ) : Table s m :=
  fun j b q => bit b + g * avg (fun j' =>
    (1 - prob a (θ j) q) * v j' false + prob a (θ j) q * v j' true)

def Optimal {s m : ℕ} (θ : Law s m) (a g : ℝ) (v : Fin s → Bool → ℝ) (Q : Table s m) :=
  step a g θ v = Q ∧
  ∀ j b q, Q j b q ≤ v j b ∧ (Q j b q = v j b ↔ q = θ j)

def backup_stmt : Prop :=
  ∀ {s m : ℕ} [NeZero s] (θ : Law s m) (a g H : ℝ),
    step a g θ (fun _ => stateVal a g H) = table a g H θ

theorem backup : backup_stmt := by
  intro s m hs θ a g H
  funext j b q
  unfold step table
  rw [avg_const]
  simp [stateVal, bit]
  ring

def spike_optimum_stmt : Prop :=
  ∀ {s m : ℕ} [NeZero s] (θ : Law s m) (a g H : ℝ),
    0 < a → 0 < g → (1-g)*H = 1 →
    Optimal θ a g (fun _ => stateVal a g H) (table a g H θ)

theorem spike_optimum : spike_optimum_stmt := by
  intro s m hs θ a g H ha hg hh
  refine ⟨backup θ a g H, ?_⟩
  intro j b q
  have diff : stateVal a g H b - table a g H θ j b q =
      g*a*(1-hit (θ j) q) := by
    unfold table stateVal prob
    linear_combination g*(1/2+a)*hh
  have hb := (abs_le.mp (hit_abs (θ j) q)).2
  have hp : 0 < g*a := mul_pos hg ha
  constructor
  · exact sub_nonneg.mp (diff.symm ▸ mul_nonneg hp.le (sub_nonneg.mpr hb))
  constructor
  · intro he
    change table a g H θ j b q = stateVal a g H b at he
    rw [he, sub_self] at diff
    have hz := (mul_eq_zero.mp diff.symm).resolve_left hp.ne'
    exact ((hit_one (θ j) q).mp (sub_eq_zero.mp hz).symm).symm
  · intro he
    subst q
    rw [(hit_one (θ j) (θ j)).mpr rfl, sub_self, mul_zero] at diff
    exact (sub_eq_zero.mp diff).symm

def center (a g H : ℝ) := g/2 + g^2*H*(1/2+a)

def read_center_stmt : Prop :=
  ∀ {s m : ℕ} (θ : Law s m) (a g H : ℝ) (j : Fin s) (k : Fin m),
    (table a g H θ j false (k,true) + table a g H θ j false (k,false))/2 = center a g H

theorem read_center : read_center_stmt := by
  intro s m θ a g H j k
  simp [table, bit, prob, hit, sg, center]
  ring

/-! ## The experiment under the all-fair law -/

def density {s m T : ℕ} (a : ℝ) (θ : Law s m) (p : History s m T) : ℝ :=
  ∏ t, mark a θ (p t)

def mixture {s m T : ℕ} (a : ℝ) (p : History s m T) : ℝ :=
  avg (fun θ => density a θ p)

def mark_nn_stmt : Prop :=
  ∀ {s m : ℕ} (θ : Law s m) (a : ℝ), 0 ≤ a → a ≤ 1/4 →
    ∀ o, 0 ≤ mark a θ o

theorem mark_nn : mark_nn_stmt := by
  intro s m θ a ha hb o
  have h := (interior (θ o.1) o.2 a ha hb).1
  unfold mark
  unfold prob at h
  linarith

def density_nn_stmt : Prop :=
  ∀ {s m T : ℕ} (θ : Law s m) (a : ℝ), 0 ≤ a → a ≤ 1/4 →
    ∀ p : History s m T, 0 ≤ density a θ p

theorem density_nn : density_nn_stmt := by
  intro s m T θ a ha hb p
  exact prod_nonneg fun t _ => mark_nn θ a ha hb (p t)

def mixture_nn_stmt : Prop :=
  ∀ {s m T : ℕ} (a : ℝ), 0 ≤ a → a ≤ 1/4 →
    ∀ p : History s m T, 0 ≤ mixture a p

theorem mixture_nn : mixture_nn_stmt := by
  intro s m T a ha hb p
  exact avg_nonneg fun θ => density_nn θ a ha hb p

def mark_unit_stmt : Prop :=
  ∀ {s m : ℕ} [NeZero s] [NeZero m] (θ : Law s m) (a : ℝ), avg (mark a θ) = 1

theorem mark_unit : mark_unit_stmt := by
  intro s m hs hm θ a
  rw [avg_pair]
  have h : ∀ j, avg (fun q => mark a θ (j,q)) = 1 := by
    intro j
    calc
      _ = avg (fun q => 2 * prob a (θ j) q) := by
        apply avg_eq
        intro q
        unfold mark prob
        ring
      _ = 1 := by rw [avg_mul, erase_action]; norm_num
  simp_rw [h]
  exact avg_const _

def density_unit_stmt : Prop :=
  ∀ {s m : ℕ} [NeZero s] [NeZero m] (T : ℕ) (θ : Law s m) (a : ℝ),
    avg (fun p : History s m T => density a θ p) = 1

theorem density_unit : density_unit_stmt := by
  intro s m hs hm T θ a
  unfold density
  rw [avg_iid, mark_unit, one_pow]

def mixture_unit_stmt : Prop :=
  ∀ (s m T : ℕ) [NeZero s] [NeZero m] (a : ℝ),
    avg (fun p : History s m T => mixture a p) = 1

theorem mixture_unit : mixture_unit_stmt := by
  intro s m T hs hm a
  unfold mixture
  rw [avg_exchange (fun p : History s m T => fun θ => density a θ p)]
  simp_rw [fun θ : Law s m => density_unit T θ a]
  exact avg_const _

def column_diag_stmt : Prop :=
  ∀ {m : ℕ} (p q : Slot m) (k : Fin m),
    spike p k * spike q k = if p.1 = k then hit p q else 0

theorem column_diag : column_diag_stmt := by
  intro m p q k
  by_cases hp : p.1 = k
  · subst k
    by_cases hq : p.1 = q.1
    · simp [hit, spike, hq]
    · simp [hit, spike, hq, Ne.symm hq]
  · simp [spike, hp]

def sign_product_stmt : Prop :=
  ∀ {m : ℕ} (p q : Slot m) (k : Fin m) (a : ℝ),
    avg (fun z => (1 + 2*a*hit p (k,z)) * (1 + 2*a*hit q (k,z))) =
      if p.1 = k then 1 + 4*a^2*hit p q else 1

theorem sign_product : sign_product_stmt := by
  intro m p q k a
  calc
    _ = 1 + 4*a^2*(spike p k * spike q k) := by
      rw [avg_bool]
      simp [hit, sg]
      ring
    _ = _ := by rw [column_diag]; split <;> ring

def row_cross_stmt : Prop :=
  ∀ {m : ℕ} (p q : Slot m) (a : ℝ),
    avg (fun r => (1 + 2*a*hit p r) * (1 + 2*a*hit q r)) =
      1 + 4*a^2/(m:ℝ) * hit p q

theorem row_cross : row_cross_stmt := by
  intro m p q a
  rw [avg_pair]
  simp_rw [fun k : Fin m => sign_product p q k a]
  rw [avg_diag]
  ring

def rate (s m : ℕ) (a : ℝ) := 4*a^2 / ((s:ℝ)*m)

def inner {s m : ℕ} (θ η : Law s m) := ∑ j, hit (θ j) (η j)

def one_cross_stmt : Prop :=
  ∀ {s m : ℕ} [NeZero s] (θ η : Law s m) (a : ℝ),
    avg (fun o => mark a θ o * mark a η o) = 1 + rate s m a * inner θ η

theorem one_cross : one_cross_stmt := by
  intro s m hs θ η a
  rw [avg_pair]
  change avg (fun j => avg (fun r =>
    (1 + 2*a*hit (θ j) r) * (1 + 2*a*hit (η j) r))) = _
  simp_rw [fun j : Fin s => row_cross (θ j) (η j) a]
  rw [avg_add, avg_const, avg_mul]
  unfold avg rate inner
  rw [Fintype.card_fin]
  ring

def density_cross_stmt : Prop :=
  ∀ {s m : ℕ} [NeZero s] (T : ℕ) (θ η : Law s m) (a : ℝ),
    avg (fun p : History s m T => density a θ p * density a η p) =
      (1 + rate s m a * inner θ η)^T

theorem density_cross : density_cross_stmt := by
  intro s m hs T θ η a
  unfold density
  simp_rw [← prod_mul_distrib]
  rw [avg_iid (f := fun o => mark a θ o * mark a η o), one_cross]

def factor (m : ℕ) (h : ℝ) := 1 + (Real.cosh h - 1)/(m:ℝ)

def row_mgf_stmt : Prop :=
  ∀ {m : ℕ} (p : Slot m) (h : ℝ),
    avg (fun q => Real.exp (h * hit p q)) = factor m h

theorem row_mgf : row_mgf_stmt := by
  intro m p h
  rw [avg_pair]
  have e : ∀ k, avg (fun z => Real.exp (h * hit p (k,z))) =
      if p.1 = k then Real.cosh h else 1 := by
    intro k
    rw [avg_bool]
    by_cases hp : p.1 = k
    · cases hx : p.2 <;> simp [hit, spike, sg, hp, hx, Real.cosh_eq]
      ring
    · simp [hit, spike, hp]
  simp_rw [e]
  exact avg_diag p.1 _ _

def prior_mgf_stmt : Prop :=
  ∀ {s m : ℕ} (θ : Law s m) (h : ℝ),
    avg (fun η => Real.exp (h * inner θ η)) = (factor m h)^s

theorem prior_mgf : prior_mgf_stmt := by
  intro s m θ h
  unfold inner
  simp_rw [mul_sum, Real.exp_sum]
  rw [avg_product (f := fun j q => Real.exp (h * hit (θ j) q))]
  simp_rw [fun j : Fin s => row_mgf (θ j) h]
  rw [prod_const, card_univ, Fintype.card_fin]

def power_exp_stmt : Prop :=
  ∀ (n : ℕ) (x : ℝ), 0 ≤ 1+x → (1+x)^n ≤ Real.exp (n*x)

theorem power_exp : power_exp_stmt := by
  intro n x hx
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ hx (by simpa only [add_comm x] using Real.add_one_le_exp x) n

def budget (s m T : ℕ) (a : ℝ) := (T:ℝ) * rate s m a

def cross_bound_stmt : Prop :=
  ∀ {s m : ℕ} [NeZero s] (T : ℕ) (θ η : Law s m) (a : ℝ),
    0 ≤ a → a ≤ 1/4 →
    avg (fun p : History s m T => density a θ p * density a η p) ≤
      Real.exp (budget s m T a * inner θ η)

theorem cross_bound : cross_bound_stmt := by
  intro s m hs T θ η a ha hb
  have h : 0 ≤ 1 + rate s m a * inner θ η := by
    rw [← one_cross]
    exact avg_nonneg fun o => mul_nonneg (mark_nn θ a ha hb o) (mark_nn η a ha hb o)
  rw [density_cross, budget, mul_assoc (T:ℝ)]
  exact power_exp _ _ h

def mix_identity_stmt : Prop :=
  ∀ {s m T : ℕ} (f : History s m T → ℝ) (a : ℝ),
    avg (fun p => mixture a p * f p) =
      avg (fun θ => avg (fun p => density a θ p * f p))

theorem mix_identity : mix_identity_stmt := by
  intro s m T f a
  unfold mixture
  rw [← avg_exchange (fun p θ => density a θ p * f p)]
  apply avg_eq
  intro p
  exact (avg_right (f p) (fun θ => density a θ p)).symm

def mixture_square_stmt : Prop :=
  ∀ (s m T : ℕ) [NeZero s] [NeZero m] (a : ℝ),
    0 ≤ a → a ≤ 1/4 →
    avg (fun p : History s m T => (mixture a p)^2) ≤
      (factor m (budget s m T a))^s

theorem mixture_square : mixture_square_stmt := by
  intro s m T hs hm a ha hb
  simp_rw [sq]
  rw [mix_identity]
  refine (avg_le (g := fun _ : Law s m => (factor m (budget s m T a))^s) ?_).trans_eq
    (avg_const _)
  intro θ
  rw [← prior_mgf θ]
  simp_rw [mul_comm (density a θ _)]
  rw [mix_identity]
  apply avg_le
  intro η
  simp_rw [mul_comm (density a η _)]
  exact cross_bound T θ η a ha hb

def LowInfo (s m T : ℕ) (a : ℝ) : Prop :=
  Real.cosh (budget s m T a) ≤ 1 + (m:ℝ)/(16*s)

def low_half_stmt : Prop :=
  ∀ {s m T : ℕ} {a : ℝ}, LowInfo s m T a → LowInfo s m T (a/2)

theorem low_half : low_half_stmt := by
  intro s m T a h
  unfold LowInfo at *
  apply le_trans _ h
  rw [Real.cosh_le_cosh]
  have e : budget s m T (a/2) = budget s m T a / 4 := by
    unfold budget rate
    ring
  rw [e, abs_div]
  norm_num
  linarith [abs_nonneg (budget s m T a)]

def low_square_stmt : Prop :=
  ∀ {s m T : ℕ} [NeZero s] [NeZero m] {a : ℝ},
    0 ≤ a → a ≤ 1/4 → LowInfo s m T a →
    avg (fun p : History s m T => (mixture a p)^2) ≤ 5/4

theorem low_square : low_square_stmt := by
  intro s m T hs hm a ha hb hi
  let h := budget s m T a
  have hv : 0 ≤ (Real.cosh h - 1)/(m:ℝ) :=
    div_nonneg (sub_nonneg.mpr (Real.one_le_cosh h)) (by positivity)
  have hd : (s:ℝ)*((Real.cosh h - 1)/(m:ℝ)) ≤ 1/16 := by
    have hp : 0 < (s:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne s)
    have hq : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
    have hx : Real.cosh h - 1 ≤ (m:ℝ)/(16*s) := by
      change Real.cosh h ≤ _ at hi
      linarith
    rw [← mul_div_assoc, div_le_iff₀ hq]
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 16*s)] at hx
    linarith
  refine (mixture_square s m T a ha hb).trans ?_
  unfold factor
  refine (power_exp s _ (add_nonneg zero_le_one hv)).trans ?_
  apply (Real.exp_le_exp.mpr hd).trans
  apply (Real.exp_bound_div_one_sub_of_interval (by norm_num : (0 : ℝ) ≤ 1/16)
    (by norm_num)).trans
  norm_num

/-! ## Testing two priors supported on unique-optimum instances -/

def first_moment_stmt : Prop :=
  ∀ {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ),
    avg f = 1 → avg (fun i => (f i)^2) ≤ 5/4 →
    avg (fun i => |f i - 1|) ≤ 1/2

theorem first_moment : first_moment_stmt := by
  intro α inst hn f h₁ h₂
  have hb : ∀ i, |f i - 1| ≤ (f i)^2 - 2*f i + 5/4 := by
    intro i
    have he := sq_nonneg (|f i - 1| - 1/2)
    rw [sub_sq, sq_abs] at he
    linarith
  apply (avg_le hb).trans
  rw [avg_add, avg_const, avg_sub, avg_mul, h₁]
  linarith

def overlap_stmt : Prop :=
  ∀ {α : Type} [Fintype α] [Nonempty α] (f g : α → ℝ),
    avg f = 1 → avg g = 1 →
    avg (fun i => (f i)^2) ≤ 5/4 → avg (fun i => (g i)^2) ≤ 5/4 →
    1/2 ≤ avg (fun i => min (f i) (g i))

theorem overlap : overlap_stmt := by
  intro α inst hn f g hf hg hff hgg
  have h : ∀ i, f i + g i - (|f i - 1| + |g i - 1|) ≤ 2 * min (f i) (g i) := by
    intro i
    rcases le_total (f i) (g i) with hl|hl
    · rw [min_eq_left hl]
      linarith [neg_le_abs (f i - 1), le_abs_self (g i - 1)]
    · rw [min_eq_right hl]
      linarith [neg_le_abs (g i - 1), le_abs_self (f i - 1)]
  have ha := avg_le h
  rw [avg_sub, avg_add, avg_add, hf, hg, avg_mul] at ha
  linarith [first_moment f hf hff, first_moment g hg hgg]

def joint_mass_stmt : Prop :=
  ∀ {s m T : ℕ} [NeZero s] [NeZero m] {a : ℝ},
    0 ≤ a → a ≤ 1/4 → LowInfo s m T a →
    1/2 ≤ avg (fun p : History s m T => min (mixture a p) (mixture (a/2) p))

theorem joint_mass : joint_mass_stmt := by
  intro s m T hs hm a ha hb hi
  exact overlap _ _ (mixture_unit s m T a) (mixture_unit s m T (a/2))
    (low_square ha hb hi) (low_square (by linarith) (by linarith) (low_half hi))

def testing_stmt : Prop :=
  ∀ {α : Type} [Fintype α] (f g x : α → ℝ) (u v : ℝ),
    (∀ i, 0 ≤ f i) → (∀ i, 0 ≤ g i) → v ≤ u →
    1/2 ≤ avg (fun i => min (f i) (g i)) →
    (u-v)/4 ≤ avg (fun i => f i * |x i - u|) ∨
      (u-v)/4 ≤ avg (fun i => g i * |x i - v|)

theorem testing : testing_stmt := by
  intro α inst f g x u v hf hg huv h
  have hb : ∀ i, min (f i) (g i) * (u-v) ≤ f i * |x i-u| + g i * |x i-v| := by
    intro i
    have ht : u-v ≤ |x i-u| + |x i-v| := by
      linarith [neg_le_abs (x i-u), le_abs_self (x i-v)]
    apply (mul_le_mul_of_nonneg_left ht (le_min (hf i) (hg i))).trans
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _))
  have hc := avg_le hb
  rw [avg_right, avg_add] at hc
  apply or_iff_not_imp_left.mpr
  intro hn
  linarith [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr huv)]

def readPair {s m : ℕ} (Q : Table s m) (j : Fin s) (k : Fin m) : ℝ :=
  (Q j false (k,true) + Q j false (k,false)) / 2

def pairLoss {s m : ℕ} (Q R : Table s m) (j : Fin s) (k : Fin m) : ℝ :=
  max |Q j false (k,true) - R j false (k,true)|
    |Q j false (k,false) - R j false (k,false)|

def pair_control_stmt : Prop :=
  ∀ {s m : ℕ} (Q : Table s m) (θ : Law s m) (a g H : ℝ) (j : Fin s) (k : Fin m),
    |readPair Q j k - center a g H| ≤ pairLoss Q (table a g H θ) j k

theorem pair_control : pair_control_stmt := by
  intro s m Q θ a g H j k
  let R := table a g H θ
  let r := pairLoss Q R j k
  have hp : |Q j false (k,true) - R j false (k,true)| ≤ r := le_max_left _ _
  have hn : |Q j false (k,false) - R j false (k,false)| ≤ r := le_max_right _ _
  have he : readPair R j k = center a g H := read_center θ a g H j k
  rw [← he]
  obtain ⟨u,v⟩ := abs_le.mp hp
  obtain ⟨w,x⟩ := abs_le.mp hn
  change |readPair Q j k - readPair R j k| ≤ r
  unfold readPair
  apply abs_le.mpr
  constructor <;> linarith

def seed_control_stmt : Prop :=
  ∀ {α : Type} [Fintype α] (w y r : α → ℝ) (c : ℝ),
    (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
    (∀ i, |y i - c| ≤ r i) →
    |(∑ i, w i * y i) - c| ≤ ∑ i, w i * r i

theorem seed_control : seed_control_stmt := by
  intro α inst w y r c hw hs h
  have he : (∑ i, w i * y i) - c = ∑ i, w i * (y i - c) := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib, ← sum_mul, hs, one_mul]
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [abs_mul, abs_of_nonneg (hw i)]
  exact mul_le_mul_of_nonneg_left (h i) (hw i)

def projected {s m T : ℕ} {α : Type} [Fintype α] (w : α → ℝ)
    (Q : History s m T → α → Table s m) (j : Fin s) (k : Fin m)
    (p : History s m T) := ∑ i, w i * readPair (Q p i) j k

def risk {s m T : ℕ} {α : Type} [Fintype α] (w : α → ℝ)
    (Q : History s m T → α → Table s m) (j : Fin s) (k : Fin m)
    (a g H : ℝ) (θ : Law s m) : ℝ :=
  avg (fun p => density a θ p * ∑ i, w i * pairLoss (Q p i) (table a g H θ) j k)

def risk_lift_stmt : Prop :=
  ∀ {s m T : ℕ} [NeZero m] {α : Type} [Fintype α]
    (w : α → ℝ) (Q : History s m T → α → Table s m)
    (j : Fin s) (k : Fin m) (a g H : ℝ),
    (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 → 0 ≤ a → a ≤ 1/4 →
    ∃ θ : Law s m, avg (fun p =>
      mixture a p * |projected w Q j k p - center a g H|) ≤ risk w Q j k a g H θ

theorem risk_lift : risk_lift_stmt := by
  intro s m T hm α inst w Q j k a g H hw hs ha hb
  let loss (p : History s m T) := |projected w Q j k p - center a g H|
  obtain ⟨θ, ht⟩ := avg_witness fun θ => avg fun p => density a θ p * loss p
  use θ
  rw [mix_identity]
  apply ht.trans
  apply avg_le
  intro p
  apply mul_le_mul_of_nonneg_left _ (density_nn θ a ha hb p)
  exact seed_control w (fun i => readPair (Q p i) j k) _ _ hw hs
    (fun i => pair_control (Q p i) θ a g H j k)

def trajectory_obstruction_stmt : Prop :=
  ∀ {s m T : ℕ} [NeZero s] [NeZero m] {α : Type} [Fintype α]
    (w : α → ℝ) (Q : History s m T → α → Table s m)
    (j : Fin s) (k : Fin m) (a g H : ℝ),
    (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
    0 < g → g < 1 → (1-g)*H = 1 →
    0 < a → a ≤ 1/4 → LowInfo s m T a →
    ∃ b : ℝ, (b = a ∨ b = a/2) ∧ ∃ θ : Law s m,
      Optimal θ b g (fun _ => stateVal b g H) (table b g H θ) ∧
      g^2 * H * a / 8 ≤ risk w Q j k b g H θ

theorem trajectory_obstruction : trajectory_obstruction_stmt := by
  intro s m T hs hm α inst w Q j k a g H hw hw1 hg hgl hh ha hb hi
  have hH : 0 < H := pos_of_mul_pos_right (by rw [hh]; norm_num : 0 < (1-g)*H)
    (sub_nonneg.mpr hgl.le)
  have hc : center a g H - center (a/2) g H = g^2 * H * a / 2 := by
    unfold center
    ring
  have hpos : center (a/2) g H ≤ center a g H := by
    apply sub_nonneg.mp
    rw [hc]
    positivity
  have h := testing (mixture a) (mixture (a/2)) (projected w Q j k)
    _ _ (mixture_nn a ha.le hb) (mixture_nn (a/2) (by linarith) (by linarith))
    hpos (joint_mass ha.le hb hi)
  rw [hc] at h
  rcases h with h|h
  · obtain ⟨θ,hn⟩ := risk_lift w Q j k a g H hw hw1 ha.le hb
    exact ⟨a, Or.inl rfl, θ, spike_optimum θ a g H ha hg hh, by linarith [h.trans hn]⟩
  · obtain ⟨θ,hn⟩ := risk_lift w Q j k (a/2) g H hw hw1 (by linarith) (by linarith)
    exact ⟨a/2, Or.inr rfl, θ, spike_optimum θ _ g H (by positivity) hg hh,
      by linarith [h.trans hn]⟩

/-! ## Local variance at the alternatives

After the first transition the optimal action is always taken. Its bit
mean does not depend on the context. The discounted row therefore has
two tail terms, one for the first step and one for all later steps.
-/

abbrev Pair (s m : ℕ) := Fin s × Bool × Slot m

def atom {s m : ℕ} (θ : Law s m) (z : ℝ) (x : Pair s m) : ℝ :=
  if θ x.1 = x.2.2 then (if x.2.1 then z else 1-z) / (s:ℝ) else 0

def bitMean {s m : ℕ} (θ : Law s m) (a : ℝ) (x : Pair s m) : ℝ :=
  prob a (θ x.1) x.2.2

def tail {s m : ℕ} (θ : Law s m) (a g H : ℝ) (x y : Pair s m) :=
  g * atom θ (bitMean θ a x) y + g^2*H * atom θ (1/2+a) y

def row {s m : ℕ} (θ : Law s m) (a g H : ℝ) (x y : Pair s m) :=
  (if x = y then (1:ℝ) else 0) + tail θ a g H x y

def atom_apply_stmt : Prop :=
  ∀ {s m : ℕ} (θ : Law s m) (z : ℝ) (f : Pair s m → ℝ),
    (∑ y, atom θ z y * f y) =
    avg (fun j => z*f (j,true,θ j) + (1-z)*f (j,false,θ j))

theorem atom_apply : atom_apply_stmt := by
  intro s m θ z f
  unfold avg
  rw [Fintype.card_fin, sum_scale, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp [atom, ite_mul]
  ring

def atom_unit_stmt : Prop :=
  ∀ {s m : ℕ} [NeZero s] (θ : Law s m) (z : ℝ), ∑ y, atom θ z y = 1

theorem atom_unit : atom_unit_stmt := by
  intro s m hs θ z
  have h := atom_apply θ z (fun _ => 1)
  have e : z + (1 - z) = 1 := by ring
  simp only [mul_one, e] at h
  exact h.trans (avg_const _)

def atom_interval_stmt : Prop :=
  ∀ {s m : ℕ} (θ : Law s m) (z : ℝ), 0 ≤ z → z ≤ 1 →
    ∀ y, 0 ≤ atom θ z y ∧ atom θ z y ≤ 1/(s:ℝ)

theorem atom_interval : atom_interval_stmt := by
  intro s m θ z hz hu y
  have hd : 0 ≤ (s:ℝ) := by positivity
  unfold atom
  split
  · split
    · exact ⟨div_nonneg hz hd, div_le_div_of_nonneg_right hu hd⟩
    · exact ⟨div_nonneg (sub_nonneg.mpr hu) hd, div_le_div_of_nonneg_right (by linarith) hd⟩
  · exact ⟨le_rfl, by positivity⟩

def forget_stmt : Prop :=
  ∀ {s m : ℕ} [NeZero s] (θ : Law s m) (a p : ℝ) (z : Pair s m),
    (∑ y, atom θ p y * atom θ (bitMean θ a y) z) = atom θ (1/2+a) z

theorem forget : forget_stmt := by
  intro s m hs θ a p z
  rw [atom_apply]
  have e : ∀ j b, bitMean θ a (j,b,θ j) = 1/2+a := by
    intro j b
    change 1/2 + a * hit (θ j) (θ j) = _
    rw [(hit_one _ _).mpr rfl, mul_one]
  simp_rw [e]
  rw [avg_const]
  ring

def discount_stmt : Prop :=
  ∀ {g H : ℝ}, (1-g)*H = 1 → g + g^2*H = g*H

theorem discount : discount_stmt := by
  intro g H hh
  linear_combination -g*hh

def tail_sum_stmt : Prop :=
  ∀ {s m : ℕ} [NeZero s] (θ : Law s m) (a g H : ℝ) (x : Pair s m),
    (1-g)*H = 1 → ∑ y, tail θ a g H x y = g*H

theorem tail_sum : tail_sum_stmt := by
  intro s m hs θ a g H x hh
  unfold tail
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, atom_unit, atom_unit, mul_one, mul_one]
  exact discount hh

def row_inverse_stmt : Prop :=
  ∀ {s m : ℕ} [NeZero s] (θ : Law s m) (a g H : ℝ) (x z : Pair s m),
    (1-g)*H = 1 →
    row θ a g H x z - g * ∑ y, row θ a g H x y * atom θ (bitMean θ a y) z =
      if x = z then 1 else 0

theorem row_inverse : row_inverse_stmt := by
  intro s m hs θ a g H x z hh
  have e : (∑ y, (if x = y then (1:ℝ) else 0) * atom θ (bitMean θ a y) z) =
      atom θ (bitMean θ a x) z := by simp [ite_mul]
  unfold row tail
  simp_rw [add_mul]
  rw [sum_add_distrib, e, sum_add_distrib]
  simp_rw [mul_assoc g (atom θ _ _), mul_assoc (g^2*H) (atom θ _ _)]
  rw [← mul_sum, ← mul_sum, forget, forget, ← add_mul, discount hh]
  ring

def tail_bound_stmt : Prop :=
  ∀ {s m : ℕ} (θ : Law s m) (a g H : ℝ) (x y : Pair s m),
    0 ≤ a → a ≤ 1/4 → 0 ≤ g → 0 ≤ H → (1-g)*H = 1 →
    0 ≤ tail θ a g H x y ∧ tail θ a g H x y ≤ g*H/(s:ℝ)

theorem tail_bound : tail_bound_stmt := by
  intro s m θ a g H x y ha hb hg hH hh
  have h : 1/4 ≤ bitMean θ a x ∧ bitMean θ a x ≤ 3/4 :=
    interior _ _ a ha hb
  obtain ⟨u,v⟩ := atom_interval θ (bitMean θ a x) (by linarith) (by linarith) y
  obtain ⟨r,t⟩ := atom_interval θ (1/2+a) (by linarith) (by linarith) y
  unfold tail
  refine ⟨by positivity, ?_⟩
  apply (add_le_add (mul_le_mul_of_nonneg_left v hg)
    (mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ g^2*H))).trans_eq
  rw [← add_mul, discount hh]
  ring

def row_square_stmt : Prop :=
  ∀ {s m : ℕ} [NeZero s] (θ : Law s m) (a g H : ℝ) (x : Pair s m),
    0 ≤ a → a ≤ 1/4 → 0 ≤ g → 0 ≤ H → (1-g)*H = 1 →
    ∑ y, (row θ a g H x y)^2 ≤ 1 + (2*g*H + (g*H)^2)/(s:ℝ)

theorem row_square : row_square_stmt := by
  intro s m hs θ a g H x ha hb hg hH hh
  let r := g*H/(s:ℝ)
  have e : ∀ y, (row θ a g H x y)^2 ≤
      (if x = y then 1+2*r else 0) + r * tail θ a g H x y := by
    intro y
    obtain ⟨ht,hu⟩ := tail_bound θ a g H x y ha hb hg hH hh
    change tail θ a g H x y ≤ r at hu
    have hp := mul_le_mul_of_nonneg_right hu ht
    unfold row
    by_cases h : x = y
    · rw [if_pos h, if_pos h]
      nlinarith only [hp, hu]
    · rw [if_neg h, if_neg h]
      nlinarith only [hp]
  apply (sum_le_sum fun y _ => e y).trans_eq
  rw [sum_add_distrib, sum_ite_eq, if_pos (mem_univ x), ← mul_sum, tail_sum θ a g H x hh]
  unfold r
  ring

def weight {s m : ℕ} (θ : Law s m) (a g : ℝ) (y : Pair s m) :=
  4*(s:ℝ)*m * (g^2 * bitMean θ a y * (1-bitMean θ a y))

def marginal {s m : ℕ} (θ : Law s m) (a g H : ℝ) (x : Pair s m) :=
  ∑ y, (row θ a g H x y)^2 * weight θ a g y

def bernoulli_noise_stmt : Prop :=
  ∀ (p g c : ℝ),
    p * (c + g - (c + p*g))^2 + (1-p)*(c-(c + p*g))^2 = g^2 * p * (1-p)

theorem bernoulli_noise : bernoulli_noise_stmt := by
  intro p g c
  ring

def local_variance_stmt : Prop :=
  ∀ {s m : ℕ} [NeZero s] (θ : Law s m) (a g H : ℝ) (x : Pair s m),
    0 ≤ a → a ≤ 1/4 → 0 ≤ g → g ≤ 1 → 0 ≤ H → (1-g)*H = 1 →
    marginal θ a g H x ≤ (s:ℝ)*m * (1 + (2*g*H + (g*H)^2)/(s:ℝ))

theorem local_variance : local_variance_stmt := by
  intro s m hs θ a g H x ha hb hg hgl hH hh
  have e : ∀ y, weight θ a g y ≤ (s:ℝ)*m := by
    intro y
    have hp : 4*(g^2 * bitMean θ a y * (1-bitMean θ a y)) ≤ 1 := by
      have h1 : 4*bitMean θ a y*(1-bitMean θ a y) ≤ 1 := by
        nlinarith [sq_nonneg (2*bitMean θ a y-1)]
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg g)
      nlinarith only [h2, hg, hgl]
    unfold weight
    nlinarith only [mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (s:ℝ)*m)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (row_square θ a g H x ha hb hg hH hh)
    (by positivity : 0 ≤ (s:ℝ)*m))
  rw [mul_sum]
  apply sum_le_sum
  intro y _
  rw [mul_comm ((s:ℝ)*m)]
  exact mul_le_mul_of_nonneg_left (e y) (sq_nonneg _)

/-! ## A finite separation with explicit constants

We use m = s² and H² = s. A logarithm in place of the inverse
hyperbolic cosine gives convenient alternatives for every large T.
-/

def scale (s : ℕ) : ℝ := Real.log (1 + (s:ℝ)/16)

def logDim (s : ℕ) : ℝ := Real.log (8*(s:ℝ)^3)

def amplitude (s T : ℕ) : ℝ := Real.sqrt ((s:ℝ)^3 * scale s / (4*T))

def scale_positive_stmt : Prop :=
  ∀ (s : ℕ) [NeZero s], 0 < scale s

theorem scale_positive : scale_positive_stmt := by
  intro s hs
  apply Real.log_pos
  have h : 0 < (s:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne s)
  linarith

def scale_factor_stmt : Prop :=
  ∀ (s : ℕ), 256 ≤ s → logDim s ≤ 8 * scale s

theorem scale_factor : scale_factor_stmt := by
  intro s hs
  have hu : (256:ℝ) ≤ s := by exact_mod_cast hs
  have hp : 0 < (s:ℝ) := by linarith
  have h₁ : 8*(s:ℝ)^3 ≤ (s:ℝ)^4 := by
    rw [pow_succ (s:ℝ) 3, mul_comm 8]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h₂ : (s:ℝ) ≤ (1+(s:ℝ)/16)^2 := by
    nlinarith only [hu, mul_le_mul_of_nonneg_left hu hp.le]
  have h₃ := Real.log_le_log (by positivity) h₁
  have h₄ := Real.log_le_log hp h₂
  rw [Real.log_pow] at h₃ h₄
  unfold logDim scale
  norm_num at h₃ h₄
  linarith

def amplitude_choice_stmt : Prop :=
  ∀ (s T : ℕ) [NeZero s], 4*(s:ℝ)^3 * scale s ≤ T →
    0 < amplitude s T ∧ amplitude s T ≤ 1/4 ∧
      LowInfo s (s^2) T (amplitude s T) ∧
      4*(T:ℝ)*(amplitude s T)^2 = (s:ℝ)^3 * scale s

theorem amplitude_choice : amplitude_choice_stmt := by
  intro s T hs ht
  have hs' : 0 < (s:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne s)
  have hl := scale_positive s
  have ht' : 0 < (T:ℝ) := lt_of_lt_of_le (by positivity) ht
  have ha : 0 < amplitude s T := by unfold amplitude; positivity
  have e : (amplitude s T)^2 = (s:ℝ)^3 * scale s / (4*T) :=
    Real.sq_sqrt (by positivity)
  have he : budget s (s^2) T (amplitude s T) = scale s := by
    unfold budget rate
    rw [e, Nat.cast_pow]
    field_simp
  refine ⟨ha, ?_, ?_, ?_⟩
  · apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num, (div_le_iff₀ (by positivity)).mpr ?_⟩
    linarith
  · unfold LowInfo
    rw [he, Nat.cast_pow]
    have hE : Real.exp (scale s) = 1+(s:ℝ)/16 := Real.exp_log (by positivity)
    have hh : Real.exp (-scale s) ≤ Real.exp (scale s) :=
      Real.exp_le_exp.mpr (by linarith)
    have heq : (s:ℝ)^2/(16*s) = (s:ℝ)/16 := by field_simp
    rw [Real.cosh_eq, heq]
    linarith
  · rw [e]
    field_simp

def small_variance_stmt : Prop :=
  ∀ {s : ℕ} [NeZero s] (θ : Law s (s^2)) (a g H : ℝ) (x : Pair s (s^2)),
    0 ≤ a → a ≤ 1/4 → 0 ≤ g → g ≤ 1 → 0 ≤ H →
    (1-g)*H = 1 → H^2 = s → marginal θ a g H x ≤ 2*(s:ℝ)^3

theorem small_variance : small_variance_stmt := by
  intro s hs θ a g H x ha hb hg hgl hH hh hsc
  have hp : 0 < (s:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne s)
  have he : g*H = H-1 := by linarith
  have hd : 2*g*H + (g*H)^2 = (s:ℝ)-1 := by
    rw [mul_assoc 2 g H, he, ← hsc]
    ring
  apply (local_variance θ a g H x ha hb hg hgl hH hh).trans
  rw [hd, Nat.cast_pow]
  have hr : ((s:ℝ)-1)/s ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  apply (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1:ℝ)) hr)
    (by positivity : 0 ≤ (s:ℝ)*s^2)).trans_eq
  ring

def explicit_gap_stmt : Prop :=
  ∀ {s T : ℕ} {a g H r v : ℝ}, 256 ≤ s → 1/2 ≤ g → 0 ≤ H →
    H^2 = s → 0 < a → 4*(T:ℝ)*a^2 = (s:ℝ)^3 * scale s →
    g^2*H*a/8 ≤ r → v ≤ 2*(s:ℝ)^3 →
    (s:ℝ)*v*logDim s ≤ 65536*(T:ℝ)*r^2

theorem explicit_gap : explicit_gap_stmt := by
  intro s T a g H r v hs hg hH hsc ha he hr hv
  have hp : (256:ℝ) ≤ s := by exact_mod_cast hs
  have hlog : 0 ≤ logDim s := by
    apply Real.log_nonneg
    have ht : 1 ≤ (s:ℝ)^3 := one_le_pow₀ (by linarith)
    linarith
  have hg' : 1/4 ≤ g^2 := by nlinarith
  have hlow : H*a/32 ≤ r := by
    linarith only [hr, mul_le_mul_of_nonneg_right hg' (mul_nonneg hH ha.le)]
  have hr2 := pow_le_pow_left₀ (by positivity) hlow 2
  calc
    (s:ℝ)*v*logDim s ≤ (s:ℝ)*(2*(s:ℝ)^3)*logDim s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by positivity)) hlog
    _ ≤ (s:ℝ)*(2*(s:ℝ)^3)*(8*scale s) :=
      mul_le_mul_of_nonneg_left (scale_factor s hs) (by positivity)
    _ = 16*(s:ℝ)*((s:ℝ)^3 * scale s) := by ring
    _ = 65536*(T:ℝ)*(H*a/32)^2 := by
      rw [← he, div_pow, mul_pow H a, hsc]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hr2 (by positivity)

def uniform_separation_stmt : Prop :=
  ∀ {s T : ℕ} [NeZero s] {α : Type} [Fintype α]
    (w : α → ℝ) (Q : History s (s^2) T → α → Table s (s^2))
    (j : Fin s) (k : Fin (s^2)) (g H : ℝ),
    (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
    1/2 ≤ g → g < 1 → (1-g)*H = 1 → H^2 = s →
    256 ≤ s → 4*(s:ℝ)^3 * scale s ≤ T →
    ∃ b : ℝ, 0 < b ∧ b ≤ 1/4 ∧ ∃ θ : Law s (s^2),
      Optimal θ b g (fun _ => stateVal b g H) (table b g H θ) ∧
      g^2 * H * amplitude s T / 8 ≤ risk w Q j k b g H θ ∧
      ∀ x : Pair s (s^2), (s:ℝ) * marginal θ b g H x * logDim s ≤
        65536 * (T:ℝ) * (risk w Q j k b g H θ)^2

theorem uniform_separation : uniform_separation_stmt := by
  intro s T hs α inst w Q j k g H hw hw1 hg hgl hh hsc hd ht
  have hg' : 0 < g := by linarith
  have hH : 0 < H := pos_of_mul_pos_right (by rw [hh]; norm_num : 0 < (1-g)*H)
    (sub_nonneg.mpr hgl.le)
  obtain ⟨ha, hb, hi, he⟩ := amplitude_choice s T ht
  obtain ⟨b, hc, θ, ho, hr⟩ := trajectory_obstruction w Q j k _ g H hw hw1 hg'
    hgl hh ha hb hi
  have hi' : 0 < b ∧ b ≤ 1/4 := by rcases hc with h|h <;> constructor <;> linarith
  refine ⟨b, hi'.1, hi'.2, θ, ho, hr, ?_⟩
  intro x
  exact explicit_gap hd hg hH.le hsc ha he hr
    (small_variance θ b g H x hi'.1.le hi'.2 hg'.le hgl.le hH.le hh hsc)

/-! ## Deterministic comparisons for the upper bounds -/

def row_ceiling_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (p x : I → ℝ) (r : ℝ),
    (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → (∀ i, x i ≤ r) →
    ∑ i, p i * x i ≤ r

theorem row_ceiling : row_ceiling_stmt := by
  intro I inst p x r hp h1 h
  calc
    _ ≤ ∑ i, p i * r := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp i)
    _ = _ := by rw [← sum_mul, h1, one_mul]

def sandwich_stmt : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I] (p : I → I → ℝ) (z L E : I → ℝ)
    (g H c : ℝ),
    0 ≤ g → g < 1 → (1-g)*H = 1 →
    (∀ i j, 0 ≤ p i j) → (∀ i, ∑ j, p i j = 1) →
    (∀ i, L i = z i + g * ∑ j, p i j * L j) →
    (∀ i, z i + g * ∑ j, p i j * E j ≤ E i) →
    (∀ i, z i ≤ c) →
    (∀ r, (∀ j, E j ≤ r) → ∀ i, E i ≤ z i + g*r) →
    ∀ i, L i ≤ E i ∧ E i ≤ H*c

theorem sandwich : sandwich_stmt := by
  intro I inst hn p z L E g H c hg hgl hh hp h1 hL hE hz hU i
  obtain ⟨m, _, hm⟩ := exists_max_image univ (fun j => L j - E j) univ_nonempty
  obtain ⟨k, _, hk⟩ := exists_max_image univ E univ_nonempty
  have h := row_ceiling (p m) (fun j => L j - E j) (L m - E m) (hp m) (h1 m)
    (fun j => hm j (mem_univ _))
  simp_rw [mul_sub, sum_sub_distrib] at h
  constructor
  · by_contra hr
    have ht : 0 < L m - E m := lt_of_lt_of_le (sub_pos.mpr (lt_of_not_ge hr))
      (hm i (mem_univ _))
    linarith only [mul_pos (sub_pos.mpr hgl) ht, hL m, hE m, mul_le_mul_of_nonneg_left h hg]
  · apply (hk i (mem_univ _)).trans
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hgl)
    rw [← mul_assoc, hh, one_mul]
    linarith only [hU (E k) (fun j => hk j (mem_univ _)) k, hz k]

def support_gain_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (r b : I → ℝ) (U : Finset I) (H v : ℝ),
    (∀ i, 0 ≤ r i) → (∑ i, r i) = H → 0 ≤ v →
    (∀ i, b i ≤ v) → (∀ i, i ∉ U → r i = 0) →
    (∑ i, (r i * b i)^2) ≤ v^2 →
    (∑ i, r i * b i) ≤ min H (Real.sqrt (U.card:ℝ)) * v

theorem support_gain : support_gain_stmt := by
  intro I inst r b U H v hr hs hv hb hu hq
  rcases le_total H (Real.sqrt (U.card:ℝ)) with he | he
  · rw [min_eq_left he]
    apply (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i) (hr i)).trans_eq
    rw [← sum_mul, hs]
  rw [min_eq_right he]
  have h₁ : (∑ i, r i * b i) = ∑ i ∈ U, r i * b i := by
    symm
    apply sum_subset (subset_univ U)
    intro i _ hi
    rw [hu i hi, zero_mul]
  have h₂ : ∑ i ∈ U, (r i * b i)^2 ≤ v^2 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun i _ _ => sq_nonneg (r i*b i))).trans hq
  have hc := sum_mul_sq_le_sq_mul_sq U (fun _ => (1:ℝ)) (fun i => r i * b i)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hc
  rw [h₁]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact hc.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))

/-! ## Transient bias when a tied comparison has nonzero noise -/

def positive_discrepancy_stmt : Prop :=
  ∀ {I : Type} (P : ℕ → I → I → ℝ) [Fintype I] (d e : ℕ → I → ℝ),
    (∀ i, 0 ≤ d 0 i) → (∀ n i j, 0 ≤ P n i j) → (∀ n i, 0 ≤ e n i) →
    (∀ n i, d (n+1) i = (∑ j, P n i j * d n j) + e n i) →
    ∀ n i, 0 ≤ d n i

theorem positive_discrepancy : positive_discrepancy_stmt := by
  intro I P inst d e hd hp he hu n
  induction n with
  | zero => exact hd
  | succ n ih =>
    intro i
    rw [hu]
    exact add_nonneg (sum_nonneg fun j _ => mul_nonneg (hp n i j) (ih j)) (he n i)

def tie_contrast_stmt : Prop :=
  ∀ (x y u v h : ℝ), u ≤ x → v ≤ y → 0 ≤ h → x - y ≤ h →
    max (u-v) 0 ≤ h + (y-v)

theorem tie_contrast : tie_contrast_stmt := by
  intro x y u v h hu hv hh hxy
  apply max_le <;> linarith

def abel_stmt : Prop :=
  ∀ (w d : ℕ → ℝ), (∀ t, 0 ≤ w t) → (∀ t, w t ≤ w (t+1)) → (∀ t, 0 ≤ d t) →
    ∀ n, (∑ t ∈ range n, w t * (d (t+1) - d t)) ≤ w (n-1) * d n

theorem abel : abel_stmt := by
  intro w d hw hm hd n
  induction n with
  | zero =>
    rw [sum_range_zero]
    exact mul_nonneg (hw _) (hd _)
  | succ n ih =>
    have h : w (n-1) ≤ w n := by
      cases n with
      | zero => exact le_rfl
      | succ k => exact hm k
    rw [sum_range_succ, Nat.succ_sub_one]
    linarith only [ih.trans (mul_le_mul_of_nonneg_right h (hd n))]

def contrast_cost_stmt : Prop :=
  ∀ (D E h u v w : ℕ → ℝ) (c d : ℝ),
    0 ≤ c → (∀ t, 0 ≤ D t) → (∀ t, 0 ≤ w t) → (∀ t, w t ≤ w (t+1)) →
    (∀ t, max (u t-v t) 0 ≤ h t + E t) →
    (∀ t, c*h t ≤ w t * (D (t+1)-D t) + d*D t) →
    ∀ n, c * (∑ t ∈ range n, max (u t-v t) 0) ≤
      w (n-1)*D n + d * (∑ t ∈ range n, D t) + c * (∑ t ∈ range n, E t)

theorem contrast_cost : contrast_cost_stmt := by
  intro D E h u v w c d hc hd hw hm hg ht n
  have h₁ := sum_le_sum (s := range n) (fun t _ => hg t)
  have h₂ := sum_le_sum (s := range n) (fun t _ => ht t)
  rw [sum_add_distrib] at h₁
  rw [← mul_sum, sum_add_distrib, ← mul_sum] at h₂
  linarith only [mul_le_mul_of_nonneg_left h₁ hc, h₂, abel w D hw hm hd n]

/-! ## Distinct visiting frequencies along the two-action chain

The recursion below applies the drift matrix repeatedly. The input at
distance zero can be any stream since returns from the last state cannot
affect the first nonzero coefficient up the chain.
-/

def pass (g d : ℝ) (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => d * (pass g d u n - g*u n)

def signal (g : ℝ) (d u : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => u
  | r+1 => pass g (d r) (signal g d u r)

def pass_zero_stmt : Prop :=
  ∀ (g d : ℝ) (u : ℕ → ℝ) (r : ℕ),
    (∀ n, n < r → u n = 0) → ∀ n, n ≤ r → pass g d u n = 0

theorem pass_zero : pass_zero_stmt := by
  intro g d u r hu n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    have ht : n < r := hn
    rw [pass, ih ht.le, hu n ht]
    ring

def signal_zero_stmt : Prop :=
  ∀ (g : ℝ) (d u : ℕ → ℝ) (r n : ℕ), n < r → signal g d u r n = 0

theorem signal_zero : signal_zero_stmt := by
  intro g d u r
  induction r with
  | zero => intro n hn; exact False.elim (Nat.not_lt_zero n hn)
  | succ r ih =>
    intro n hn
    rw [signal]
    exact pass_zero g (d r) _ r ih n (Nat.lt_succ_iff.mp hn)

def signal_first_stmt : Prop :=
  ∀ (g : ℝ) (d u : ℕ → ℝ) (r : ℕ),
    signal g d u r r = (-g)^r * (∏ k ∈ range r, d k) * u 0

theorem signal_first : signal_first_stmt := by
  intro g d u r
  induction r with
  | zero => simp [signal]
  | succ r ih =>
    rw [signal, pass, pass_zero g (d r) _ r (signal_zero g d u r) r le_rfl,
      ih, pow_succ, prod_range_succ]
    ring

def first_contrast_stmt : Prop :=
  ∀ (g a b : ℝ) (d u : ℕ → ℝ) (r : ℕ), 0 < g → a ≠ b →
    (∀ k, 0 < d k) → u 0 = 1 →
    let y := signal g d u r
    (∀ n, n ≤ r → pass g a y n = pass g b y n) ∧
    pass g a y (r+1) - pass g b y (r+1) =
      (-g)^(r+1) * (a-b) * (∏ k ∈ range r, d k) ∧
    pass g a y (r+1) ≠ pass g b y (r+1)

theorem first_contrast : first_contrast_stmt := by
  intro g a b d u r hg hab hd hu
  dsimp only
  have e : ∀ x n, n ≤ r → pass g x (signal g d u r) n = 0 :=
    fun x => pass_zero g x _ r (signal_zero g d u r)
  have h : pass g a (signal g d u r) (r+1) - pass g b (signal g d u r) (r+1) =
      (-g)^(r+1) * (a-b) * (∏ k ∈ range r, d k) := by
    rw [pass, pass, e a r le_rfl, e b r le_rfl, signal_first, hu, pow_succ]
    ring
  refine ⟨fun n hn => (e a n hn).trans (e b n hn).symm, h, ?_⟩
  apply sub_ne_zero.mp
  rw [h]
  have hp : 0 < ∏ k ∈ range r, d k := prod_pos (fun k _ => hd k)
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hg.ne'))
    (sub_ne_zero.mpr hab)) hp.ne'

end

end StreamQ

-- Public statement comparisons and dependency reports.
example : StreamQ.avg_const_stmt := StreamQ.avg_const
#print axioms StreamQ.avg_const
example : StreamQ.avg_le_stmt := StreamQ.avg_le
#print axioms StreamQ.avg_le
example : StreamQ.avg_nonneg_stmt := StreamQ.avg_nonneg
#print axioms StreamQ.avg_nonneg
example : StreamQ.avg_add_stmt := StreamQ.avg_add
#print axioms StreamQ.avg_add
example : StreamQ.avg_sub_stmt := StreamQ.avg_sub
#print axioms StreamQ.avg_sub
example : StreamQ.avg_mul_stmt := StreamQ.avg_mul
#print axioms StreamQ.avg_mul
example : StreamQ.avg_right_stmt := StreamQ.avg_right
#print axioms StreamQ.avg_right
example : StreamQ.avg_eq_stmt := StreamQ.avg_eq
#print axioms StreamQ.avg_eq
example : StreamQ.sum_scale_stmt := StreamQ.sum_scale
#print axioms StreamQ.sum_scale
example : StreamQ.avg_exchange_stmt := StreamQ.avg_exchange
#print axioms StreamQ.avg_exchange
example : StreamQ.avg_pair_stmt := StreamQ.avg_pair
#print axioms StreamQ.avg_pair
example : StreamQ.avg_bool_stmt := StreamQ.avg_bool
#print axioms StreamQ.avg_bool
example : StreamQ.avg_iid_stmt := StreamQ.avg_iid
#print axioms StreamQ.avg_iid
example : StreamQ.avg_product_stmt := StreamQ.avg_product
#print axioms StreamQ.avg_product
example : StreamQ.avg_witness_stmt := StreamQ.avg_witness
#print axioms StreamQ.avg_witness
example : StreamQ.avg_diag_stmt := StreamQ.avg_diag
#print axioms StreamQ.avg_diag
example : StreamQ.sg_abs_stmt := StreamQ.sg_abs
#print axioms StreamQ.sg_abs
example : StreamQ.hit_abs_stmt := StreamQ.hit_abs
#print axioms StreamQ.hit_abs
example : StreamQ.hit_one_stmt := StreamQ.hit_one
#print axioms StreamQ.hit_one
example : StreamQ.interior_stmt := StreamQ.interior
#print axioms StreamQ.interior
example : StreamQ.mark_kernel_stmt := StreamQ.mark_kernel
#print axioms StreamQ.mark_kernel
example : StreamQ.erase_action_stmt := StreamQ.erase_action
#print axioms StreamQ.erase_action
example : StreamQ.backup_stmt := StreamQ.backup
#print axioms StreamQ.backup
example : StreamQ.spike_optimum_stmt := StreamQ.spike_optimum
#print axioms StreamQ.spike_optimum
example : StreamQ.read_center_stmt := StreamQ.read_center
#print axioms StreamQ.read_center
example : StreamQ.mark_nn_stmt := StreamQ.mark_nn
#print axioms StreamQ.mark_nn
example : StreamQ.density_nn_stmt := StreamQ.density_nn
#print axioms StreamQ.density_nn
example : StreamQ.mixture_nn_stmt := StreamQ.mixture_nn
#print axioms StreamQ.mixture_nn
example : StreamQ.mark_unit_stmt := StreamQ.mark_unit
#print axioms StreamQ.mark_unit
example : StreamQ.density_unit_stmt := StreamQ.density_unit
#print axioms StreamQ.density_unit
example : StreamQ.mixture_unit_stmt := StreamQ.mixture_unit
#print axioms StreamQ.mixture_unit
example : StreamQ.column_diag_stmt := StreamQ.column_diag
#print axioms StreamQ.column_diag
example : StreamQ.sign_product_stmt := StreamQ.sign_product
#print axioms StreamQ.sign_product
example : StreamQ.row_cross_stmt := StreamQ.row_cross
#print axioms StreamQ.row_cross
example : StreamQ.one_cross_stmt := StreamQ.one_cross
#print axioms StreamQ.one_cross
example : StreamQ.density_cross_stmt := StreamQ.density_cross
#print axioms StreamQ.density_cross
example : StreamQ.row_mgf_stmt := StreamQ.row_mgf
#print axioms StreamQ.row_mgf
example : StreamQ.prior_mgf_stmt := StreamQ.prior_mgf
#print axioms StreamQ.prior_mgf
example : StreamQ.power_exp_stmt := StreamQ.power_exp
#print axioms StreamQ.power_exp
example : StreamQ.cross_bound_stmt := StreamQ.cross_bound
#print axioms StreamQ.cross_bound
example : StreamQ.mix_identity_stmt := StreamQ.mix_identity
#print axioms StreamQ.mix_identity
example : StreamQ.mixture_square_stmt := StreamQ.mixture_square
#print axioms StreamQ.mixture_square
example : StreamQ.low_half_stmt := StreamQ.low_half
#print axioms StreamQ.low_half
example : StreamQ.low_square_stmt := StreamQ.low_square
#print axioms StreamQ.low_square
example : StreamQ.first_moment_stmt := StreamQ.first_moment
#print axioms StreamQ.first_moment
example : StreamQ.overlap_stmt := StreamQ.overlap
#print axioms StreamQ.overlap
example : StreamQ.joint_mass_stmt := StreamQ.joint_mass
#print axioms StreamQ.joint_mass
example : StreamQ.testing_stmt := StreamQ.testing
#print axioms StreamQ.testing
example : StreamQ.pair_control_stmt := StreamQ.pair_control
#print axioms StreamQ.pair_control
example : StreamQ.seed_control_stmt := StreamQ.seed_control
#print axioms StreamQ.seed_control
example : StreamQ.risk_lift_stmt := StreamQ.risk_lift
#print axioms StreamQ.risk_lift
example : StreamQ.trajectory_obstruction_stmt := StreamQ.trajectory_obstruction
#print axioms StreamQ.trajectory_obstruction
example : StreamQ.atom_apply_stmt := StreamQ.atom_apply
#print axioms StreamQ.atom_apply
example : StreamQ.atom_unit_stmt := StreamQ.atom_unit
#print axioms StreamQ.atom_unit
example : StreamQ.atom_interval_stmt := StreamQ.atom_interval
#print axioms StreamQ.atom_interval
example : StreamQ.forget_stmt := StreamQ.forget
#print axioms StreamQ.forget
example : StreamQ.discount_stmt := StreamQ.discount
#print axioms StreamQ.discount
example : StreamQ.tail_sum_stmt := StreamQ.tail_sum
#print axioms StreamQ.tail_sum
example : StreamQ.row_inverse_stmt := StreamQ.row_inverse
#print axioms StreamQ.row_inverse
example : StreamQ.tail_bound_stmt := StreamQ.tail_bound
#print axioms StreamQ.tail_bound
example : StreamQ.row_square_stmt := StreamQ.row_square
#print axioms StreamQ.row_square
example : StreamQ.bernoulli_noise_stmt := StreamQ.bernoulli_noise
#print axioms StreamQ.bernoulli_noise
example : StreamQ.local_variance_stmt := StreamQ.local_variance
#print axioms StreamQ.local_variance
example : StreamQ.scale_positive_stmt := StreamQ.scale_positive
#print axioms StreamQ.scale_positive
example : StreamQ.scale_factor_stmt := StreamQ.scale_factor
#print axioms StreamQ.scale_factor
example : StreamQ.amplitude_choice_stmt := StreamQ.amplitude_choice
#print axioms StreamQ.amplitude_choice
example : StreamQ.small_variance_stmt := StreamQ.small_variance
#print axioms StreamQ.small_variance
example : StreamQ.explicit_gap_stmt := StreamQ.explicit_gap
#print axioms StreamQ.explicit_gap
example : StreamQ.uniform_separation_stmt := StreamQ.uniform_separation
#print axioms StreamQ.uniform_separation
example : StreamQ.row_ceiling_stmt := StreamQ.row_ceiling
#print axioms StreamQ.row_ceiling
example : StreamQ.sandwich_stmt := StreamQ.sandwich
#print axioms StreamQ.sandwich
example : StreamQ.support_gain_stmt := StreamQ.support_gain
#print axioms StreamQ.support_gain
example : StreamQ.positive_discrepancy_stmt := StreamQ.positive_discrepancy
#print axioms StreamQ.positive_discrepancy
example : StreamQ.tie_contrast_stmt := StreamQ.tie_contrast
#print axioms StreamQ.tie_contrast
example : StreamQ.abel_stmt := StreamQ.abel
#print axioms StreamQ.abel
example : StreamQ.contrast_cost_stmt := StreamQ.contrast_cost
#print axioms StreamQ.contrast_cost
example : StreamQ.pass_zero_stmt := StreamQ.pass_zero
#print axioms StreamQ.pass_zero
example : StreamQ.signal_zero_stmt := StreamQ.signal_zero
#print axioms StreamQ.signal_zero
example : StreamQ.signal_first_stmt := StreamQ.signal_first
#print axioms StreamQ.signal_first
example : StreamQ.first_contrast_stmt := StreamQ.first_contrast
#print axioms StreamQ.first_contrast

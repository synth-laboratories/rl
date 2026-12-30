import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arm prices for combinatorial semi-bandits of varying sizes

We check the confidence-box decision. Every lower endpoint may
give a candidate action. Every ordered optimum in the box is protected
by one distribution on the list. The proof also covers fractional
challengers in the auxiliary game. The averaging notation and elementary
positive-part inequality are adapted from FRL-646.
-/

namespace VaryingSizes
noncomputable section
open Finset

abbrev Vec (n : ℕ) := Fin n → ℝ
variable {n d m e : ℕ}

structure Law (n : ℕ) where
  mass : Vec n
  nn : ∀ i, 0 ≤ mass i
  total : ∑ i, mass i = 1

def avg (P : Law n) (f : Vec n) : ℝ := ∑ i, P.mass i * f i

def avg_const_stmt : Prop :=
  ∀ {n} (P : Law n) (a : ℝ), avg P (fun _ => a) = a

theorem avg_const : avg_const_stmt := by
  intro n P a
  unfold avg
  rw [← sum_mul, P.total, one_mul]

def avg_mono_stmt : Prop :=
  ∀ {n} (P : Law n) {f g : Vec n}, (∀ i, f i ≤ g i) → avg P f ≤ avg P g

theorem avg_mono : avg_mono_stmt := by
  intro n P f g h
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (P.nn i)

def avg_nn_stmt : Prop :=
  ∀ {n} (P : Law n) {f : Vec n}, (∀ i, 0 ≤ f i) → 0 ≤ avg P f

theorem avg_nn : avg_nn_stmt := by
  intro n P f h
  exact sum_nonneg fun i _ => mul_nonneg (P.nn i) (h i)

def avg_sub_stmt : Prop :=
  ∀ {n} (P : Law n) (f g : Vec n),
    avg P (fun i => f i - g i) = avg P f - avg P g

theorem avg_sub : avg_sub_stmt := by
  intro n P f g
  simp only [avg,mul_sub,sum_sub_distrib]

def avg_scale_stmt : Prop :=
  ∀ {n} (P : Law n) (a : ℝ) (f : Vec n),
    avg P (fun i => a * f i) = a * avg P f

theorem avg_scale : avg_scale_stmt := by
  intro n P a f
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

def avg_swap_stmt : Prop :=
  ∀ {n e} (P : Law n) (f : Fin n → Vec e),
    avg P (fun i => ∑ j, f i j) = ∑ j, avg P (fun i => f i j)

theorem avg_swap : avg_swap_stmt := by
  intro n e P f
  unfold avg
  simp only [mul_sum]
  exact sum_comm

def unit (x : ℝ) := 0 ≤ x ∧ x ≤ 1

def avg_unit_stmt : Prop :=
  ∀ {n} (P : Law n) {f : Vec n}, (∀ i, unit (f i)) → unit (avg P f)

theorem avg_unit : avg_unit_stmt := by
  intro n P f h
  exact ⟨avg_nn P (fun i => (h i).1),
    (avg_mono P (g := fun _ => 1) (fun i => (h i).2)).trans_eq (avg_const P 1)⟩

def unit_mul_stmt : Prop :=
  ∀ {x y : ℝ}, unit x → unit y → unit (x*y)

theorem unit_mul : unit_mul_stmt := by
  intro x y hx hy
  exact ⟨mul_nonneg hx.1 hy.1, (mul_le_of_le_one_right hx.1 hy.2).trans hx.2⟩

def unit_flip_stmt : Prop :=
  ∀ {x : ℝ}, unit x → unit (1-x)

theorem unit_flip : unit_flip_stmt := by
  rintro x ⟨h,g⟩
  constructor <;> linarith

def point (i : Fin n) : Law n :=
  ⟨fun j => if j=i then 1 else 0,
    fun j => by by_cases h : j=i <;> simp [h],by simp⟩

def normalize (z : Vec n) (h : ∀ i, 0 ≤ z i) (ht : 0 < ∑ i, z i) : Law n :=
  ⟨fun i => z i / ∑ j, z j,fun i => div_nonneg (h i) ht.le,by
    simp only [div_eq_mul_inv,← sum_mul,mul_inv_cancel₀ ht.ne']⟩


def add_avg_stmt : Prop :=
  ∀ {n} (P : Law n) (f g : Vec n),
    avg P (fun i => f i + g i) = avg P f + avg P g

theorem add_avg : add_avg_stmt := by
  intro n P f g
  simp only [avg,mul_add,sum_add_distrib]

def avg_factor_stmt : Prop :=
  ∀ {n} (P : Law n) (f : Vec n) (c : ℝ),
    avg P (fun i => f i*c) = avg P f*c

theorem avg_factor : avg_factor_stmt := by
  intro n P f c
  simp only [avg,← mul_assoc,sum_mul]

def grid (P : Law n) (f : Fin n → Vec n) := avg P (fun i => avg P (f i))

def grid_rows_stmt : Prop :=
  ∀ {n} (P : Law n) (v : Vec n), grid P (fun i _ => v i) = avg P v

theorem grid_rows : grid_rows_stmt := by
  intro n P v
  unfold grid
  exact congrArg (avg P) (funext fun i => avg_const P (v i))

def grid_columns_stmt : Prop :=
  ∀ {n} (P : Law n) (v : Vec n), grid P (fun _ j => v j) = avg P v

theorem grid_columns : grid_columns_stmt := by
  intro n P v
  exact avg_const P (avg P v)

def grid_swap_stmt : Prop :=
  ∀ {n} (P : Law n) (f : Fin n → Vec n), grid P (fun i j => f j i) = grid P f

theorem grid_swap : grid_swap_stmt := by
  intro n P f
  unfold grid avg
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

def grid_add_stmt : Prop :=
  ∀ {n} (P : Law n) (f g : Fin n → Vec n),
    grid P (fun i j => f i j + g i j) = grid P f + grid P g

theorem grid_add : grid_add_stmt := by
  intro n P f g
  unfold grid
  simp only [add_avg P]

def grid_sub_stmt : Prop :=
  ∀ {n} (P : Law n) (f g : Fin n → Vec n),
    grid P (fun i j => f i j - g i j) = grid P f - grid P g

theorem grid_sub : grid_sub_stmt := by
  intro n P f g
  unfold grid
  simp only [avg_sub P]

def grid_scale_stmt : Prop :=
  ∀ {n} (P : Law n) (c : ℝ) (f : Fin n → Vec n),
    grid P (fun i j => c*f i j) = c*grid P f

theorem grid_scale : grid_scale_stmt := by
  intro n P c f
  unfold grid
  simp only [avg_scale P c]

def grid_mono_stmt : Prop :=
  ∀ {n} (P : Law n) {f g : Fin n → Vec n},
    (∀ i j, f i j ≤ g i j) → grid P f ≤ grid P g

theorem grid_mono : grid_mono_stmt := by
  intro n P f g h
  exact avg_mono P fun i => avg_mono P (h i)

/-! ## Passing from paired observations to independent draws -/

def dis (x y : ℝ) := x*(1-y)

def dis_range_stmt : Prop :=
  ∀ {x y : ℝ}, unit x → unit y → 0 ≤ dis x y ∧ dis x y ≤ x ∧ dis x y ≤ 1-y

theorem dis_range : dis_range_stmt := by
  intro x y hx hy
  have h := unit_flip hy
  exact ⟨mul_nonneg hx.1 h.1,mul_le_of_le_one_right hx.1 h.2,mul_le_of_le_one_left h.1 hx.2⟩

def scalar_bridge_stmt : Prop :=
  ∀ {p q a b : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ p → b ≤ 1-p → p-q = a-b →
    5*a-b ≤ 9*dis p q

theorem scalar_bridge : scalar_bridge_stmt := by
  intro p q a b ha hb h₁ h₂ h
  have hc := mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)
  have hu : a+b ≤ 1 := by linarith
  have hd := mul_nonneg (show 0 ≤ 4*a+b by positivity) (sub_nonneg.mpr hu)
  have he : q = p-a+b := by linarith
  unfold dis
  rw [he]
  linarith only [hc,hd,sq_nonneg (2*a-b)]

def product_cost_stmt : Prop :=
  ∀ {n} (P : Law n) (x y : Vec n),
    grid P (fun i j => dis (x i) (y j)) = dis (avg P x) (avg P y)

theorem product_cost : product_cost_stmt := by
  intro n P x y
  have h (i : Fin n) :
      avg P (fun j => dis (x i) (y j)) = x i*(1-avg P y) := by
    unfold dis
    rw [avg_scale,avg_sub,avg_const]
  unfold grid
  simp only [h]
  exact avg_factor P x _

def cost_bridge_stmt : Prop :=
  ∀ {n} (P : Law n) (x y : Vec n), (∀ i, unit (x i)) → (∀ i, unit (y i)) →
    5*avg P (fun i => dis (x i) (y i)) - avg P (fun i => dis (y i) (x i)) ≤
      9*grid P (fun i j => dis (x i) (y j))

theorem cost_bridge : cost_bridge_stmt := by
  intro n P x y hx hy
  rw [product_cost]
  refine scalar_bridge (avg_nn P fun i => (dis_range (hx i) (hy i)).1)
    (avg_nn P fun i => (dis_range (hy i) (hx i)).1)
    (avg_mono P fun i => (dis_range (hx i) (hy i)).2.1) ?_ ?_
  · have h := avg_mono P (fun i => (dis_range (hy i) (hx i)).2.2)
    rw [avg_sub,avg_const] at h
    exact h
  rw [← avg_sub,← avg_sub]
  congr 1
  funext i
  unfold dis
  ring

def within (x : Vec d) : Prop := ∀ i, unit (x i)
def dot (c x : Vec d) := ∑ i, c i*x i
def off (c x y : Vec d) := ∑ i, c i*dis (x i) (y i)
def volume (x y : Vec d) := ∑ i, dis (x i) (y i)

def balance_stmt : Prop :=
  ∀ {d} (c x y : Vec d), off c x y - off c y x = dot c x - dot c y

theorem balance : balance_stmt := by
  intro d c x y
  unfold off dot dis
  rw [← sum_sub_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

def off_nn_stmt : Prop :=
  ∀ {d} {c x y : Vec d}, (∀ i, 0 ≤ c i) → within x → within y → 0 ≤ off c x y

theorem off_nn : off_nn_stmt := by
  intro d c x y hc hx hy
  exact sum_nonneg fun i _ => mul_nonneg (hc i) (dis_range (hx i) (hy i)).1

def mass_nn_stmt : Prop :=
  ∀ {d} {x y : Vec d}, within x → within y → 0 ≤ volume x y

theorem mass_nn : mass_nn_stmt := by
  intro d x y hx hy
  exact sum_nonneg fun i _ => (dis_range (hx i) (hy i)).1

def off_avg_stmt : Prop :=
  ∀ {n d} (P : Law n) (w : Vec d) (x y : Fin n → Vec d),
    avg P (fun i => off w (x i) (y i)) =
      ∑ j, w j*avg P (fun i => dis (x i j) (y i j))

theorem off_avg : off_avg_stmt := by
  intro n d P w x y
  unfold off
  rw [avg_swap]
  exact sum_congr rfl fun _ _ => avg_scale P _ _

def off_grid_stmt : Prop :=
  ∀ {n d} (P : Law n) (w : Vec d) (x y : Fin n → Vec d),
    grid P (fun i j => off w (x i) (y j)) =
      ∑ k, w k*grid P (fun i j => dis (x i k) (y j k))

theorem off_grid : off_grid_stmt := by
  intro n d P w x y
  unfold grid off
  have h (i : Fin n) := off_avg P w (fun _ => x i) y
  unfold off at h
  simp only [h]
  rw [avg_swap]
  exact sum_congr rfl fun _ _ => avg_scale P _ _

def width_bridge_stmt : Prop :=
  ∀ {n d} (P : Law n) (w : Vec d) (x y : Fin n → Vec d),
    (∀ i, 0 ≤ w i) → (∀ i, within (x i)) → (∀ i, within (y i)) →
    5*avg P (fun i => off w (x i) (y i)) - avg P (fun i => off w (y i) (x i)) ≤
      9*grid P (fun i j => off w (x i) (y j))

theorem width_bridge : width_bridge_stmt := by
  intro n d P w x y hw hx hy
  rw [off_avg,off_avg,off_grid,mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun j _ => ?_
  have h := cost_bridge P (fun i => x i j) (fun i => y i j) (fun i => hx i j) (fun i => hy i j)
  linarith only [mul_le_mul_of_nonneg_left h (hw j)]

/-! ## The two faces and the fractional tests -/

structure Prices (d : ℕ) where
  L : Vec d
  U : Vec d
  base : ∀ i, 0 ≤ L i
  ordered : ∀ i, L i ≤ U i
  top : ∀ i, U i ≤ 1

def width (C : Prices d) : Vec d := fun i => C.U i-C.L i
def tilted (C : Prices d) (x : Vec d) := dot C.L x - dot (width C) x

def fits (C : Prices d) (s : ℝ) (x : Vec d) :=
  (∀ i, 0 < x i → C.L i ≤ s) ∧ (∀ i, x i < 1 → s ≤ C.U i)

def width_nn_stmt : Prop := ∀ {d} (C : Prices d) (i : Fin d), 0 ≤ width C i

theorem width_nn : width_nn_stmt := by
  intro d C i
  exact sub_nonneg.mpr (C.ordered i)

def upper_cost_stmt : Prop :=
  ∀ {d} (C : Prices d) (x y : Vec d),
    off C.U x y = off C.L x y + off (width C) x y

theorem upper_cost : upper_cost_stmt := by
  intro d C x y
  unfold off width
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

def face_upper_stmt : Prop :=
  ∀ {d} {C : Prices d} {s : ℝ} {x y : Vec d}, fits C s x → within x → within y →
    off C.L x y ≤ s * volume x y

theorem face_upper : face_upper_stmt := by
  intro d C s x y h hx hy
  unfold off volume
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rcases (hx i).1.eq_or_lt with hz|hp
  · simp [dis,← hz]
  exact mul_le_mul_of_nonneg_right (h.1 i hp) (dis_range (hx i) (hy i)).1

def face_lower_stmt : Prop :=
  ∀ {d} {C : Prices d} {s : ℝ} {x y : Vec d}, fits C s x → within x → within y →
    s * volume y x ≤ off C.U y x

theorem face_lower : face_lower_stmt := by
  intro d C s x y h hx hy
  unfold off volume
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rcases (hx i).2.eq_or_lt with he|hp
  · simp [dis,he]
  exact mul_le_mul_of_nonneg_right (h.2 i hp) (dis_range (hy i) (hx i)).1

def gap (C : Prices d) (x y : Vec d) :=
  dot C.L x - dot C.L y + off (width C) x y

def surcharge (C : Prices d) (x y : Vec d) (t : ℝ) :=
  off C.U x y - t * volume x y

def large_volume_stmt : Prop :=
  ∀ {d} {C : Prices d} {x y : Vec d} {t : ℝ}, fits C t y →
    within x → within y → 0 ≤ t → volume y x ≤ volume x y →
    surcharge C x y t ≤ gap C x y

theorem large_volume : large_volume_stmt := by
  intro d C x y t hy hx hu ht h
  have hb := (face_upper hy hu hx).trans (mul_le_mul_of_nonneg_left h ht)
  unfold surcharge gap
  rw [upper_cost,← balance]
  linarith only [hb]

def small_volume_stmt : Prop :=
  ∀ {d} {C : Prices d} {x y : Vec d} {s t : ℝ}, fits C s x → fits C t y →
    within x → within y → volume x y ≤ volume y x →
    surcharge C x y t ≤ off (width C) x y + off (width C) y x

theorem small_volume : small_volume_stmt := by
  intro d C x y s t hs ht hx hy h
  have hu := face_upper hs hx hy
  unfold surcharge
  rw [upper_cost]
  rcases le_total s t with hst|hts
  · linarith only [hu,mul_le_mul_of_nonneg_right hst (mass_nn hx hy),
      off_nn (width_nn C) hy hx]
  have h₁ := face_lower hs hx hy
  rw [upper_cost] at h₁
  have h₂ := face_upper ht hy hx
  linarith only [hu,h₁,h₂,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hts)]

structure Menu (d : ℕ) where
  price : Prices d
  row : Fin d → Vec d
  range_ok : ∀ i, within (row i)

structure Claim (M : Menu d) where
  idx : Fin d
  y : Vec d
  box : within y
  support : fits M.price (M.price.L idx) y
  listed : fits M.price (M.price.L idx) (M.row idx)
  choice : tilted M.price (M.row idx) ≤ tilted M.price y
  check : ∀ i, off M.price.L y (M.row i) ≤ off M.price.U (M.row i) y

variable {M : Menu d}
def ask (M : Menu d) (x : Vec d) (v : Claim M) :=
  gap M.price x v.y + surcharge M.price x v.y (M.price.L v.idx) -
    16 * off (width M.price) x v.y

def rowFee (M : Menu d) (i : Fin d) (v : Claim M) := ask M (M.row i) v
def paired (v : Claim M) := M.row v.idx
def charge (v r : Claim M) := off (width M.price) (paired v) r.y
def revcharge (v r : Claim M) := off (width M.price) r.y (paired v)

def charge_nn_stmt : Prop :=
  ∀ {d} {M : Menu d} (v r : Claim M), 0 ≤ charge v r

theorem charge_nn : charge_nn_stmt := by
  intro d M v r
  exact off_nn (width_nn M.price) (M.range_ok v.idx) r.box

def revcharge_nn_stmt : Prop :=
  ∀ {d} {M : Menu d} (v r : Claim M), 0 ≤ revcharge v r

theorem revcharge_nn : revcharge_nn_stmt := by
  intro d M v r
  exact off_nn (width_nn M.price) r.box (M.range_ok v.idx)

def paired_diff_stmt : Prop :=
  ∀ {d} {M : Menu d} (v : Claim M),
    dot M.price.L (paired v) - dot M.price.L v.y ≤ charge v v - revcharge v v

theorem paired_diff : paired_diff_stmt := by
  intro d M v
  unfold charge revcharge
  rw [balance]
  have h := v.choice
  unfold tilted at h
  unfold paired
  linarith only [h]

def cross_diff_stmt : Prop :=
  ∀ {d} {M : Menu d} (v r : Claim M),
    dot M.price.L r.y - dot M.price.L (paired v) ≤ charge v r

theorem cross_diff : cross_diff_stmt := by
  intro d M v r
  rw [← balance]
  have h := r.check v.idx
  rw [upper_cost] at h
  unfold charge paired
  linarith only [h]

def paired_bound_stmt : Prop :=
  ∀ {d} {M : Menu d} (v : Claim M), revcharge v v ≤ 2*charge v v

theorem paired_bound : paired_bound_stmt := by
  intro d M v
  linarith only [paired_diff v,cross_diff v v]

def paired_gap_stmt : Prop :=
  ∀ {d} {M : Menu d} (v r : Claim M),
    gap M.price (paired v) r.y ≤ charge v r + charge v v + charge r v + charge r r

theorem paired_gap : paired_gap_stmt := by
  intro d M v r
  change dot M.price.L (paired v) - dot M.price.L r.y + charge v r ≤ _
  linarith only [paired_diff v,cross_diff r v,paired_diff r,revcharge_nn v v,revcharge_nn r r]

def two_sizes_stmt : Prop :=
  ∀ {d} {M : Menu d} (v r : Claim M),
    surcharge M.price (paired v) r.y (M.price.L r.idx) ≤
      charge v r + charge v v + charge r v + charge r r + revcharge v r

theorem two_sizes : two_sizes_stmt := by
  intro d M v r
  rcases le_total (volume r.y (paired v)) (volume (paired v) r.y) with h|h
  · have hu := large_volume r.support (M.range_ok v.idx) r.box (M.price.base r.idx) h
    exact (hu.trans (paired_gap v r)).trans (le_add_of_nonneg_right (revcharge_nn v r))
  have hs : surcharge M.price (paired v) r.y (M.price.L r.idx) ≤ charge v r + revcharge v r :=
    small_volume v.listed r.support (M.range_ok v.idx) r.box h
  linarith only [hs,charge_nn v v,charge_nn r v,charge_nn r r]

def forward (P : Law n) (T : Fin n → Claim M) := avg P (fun i => charge (T i) (T i))
def backward (P : Law n) (T : Fin n → Claim M) := avg P (fun i => revcharge (T i) (T i))
def independent (P : Law n) (T : Fin n → Claim M) :=
  grid P (fun i j => charge (T i) (T j))
def flipped (P : Law n) (T : Fin n → Claim M) :=
  grid P (fun i j => revcharge (T i) (T j))

def cost_ratio_stmt : Prop :=
  ∀ {n d} {M : Menu d} (P : Law n) (T : Fin n → Claim M),
    backward P T ≤ 2*forward P T ∧ forward P T ≤ 3*independent P T

theorem cost_ratio : cost_ratio_stmt := by
  intro n d M P T
  have h : backward P T ≤ 2*forward P T := by
    unfold forward
    rw [← avg_scale]
    exact avg_mono P fun i => paired_bound (T i)
  have hu : 5*forward P T - backward P T ≤ 9*independent P T :=
    width_bridge P (width M.price) (fun i => paired (T i)) (fun i => (T i).y)
      (width_nn _) (fun i => M.range_ok (T i).idx) (fun i => (T i).box)
  exact ⟨h,by linarith only [hu,h]⟩

def cost_flip_stmt : Prop :=
  ∀ {n d} {M : Menu d} (P : Law n) (T : Fin n → Claim M),
    independent P T - flipped P T = forward P T - backward P T

theorem cost_flip : cost_flip_stmt := by
  intro n d M P T
  have hb (v r : Claim M) :
      charge v r - revcharge v r =
        dot (width M.price) (paired v) - dot (width M.price) r.y := balance _ _ _
  unfold independent flipped forward backward
  rw [← grid_sub,← avg_sub]
  simp only [hb]
  rw [grid_sub,grid_rows,grid_columns,avg_sub]

def gap_avg_stmt : Prop :=
  ∀ {n d} {M : Menu d} (P : Law n) (T : Fin n → Claim M),
    grid P (fun i j => gap M.price (paired (T i)) (T j).y) ≤ independent P T + forward P T

theorem gap_avg : gap_avg_stmt := by
  intro n d M P T
  have h (v : Claim M) : dot M.price.L (paired v) - dot M.price.L v.y ≤ charge v v :=
    (paired_diff v).trans (sub_le_self _ (revcharge_nn _ _))
  have hu := avg_mono P (fun i => h (T i))
  rw [avg_sub] at hu
  change grid P (fun i j => (dot M.price.L (paired (T i))-dot M.price.L (T j).y) +
    charge (T i) (T j)) ≤ _
  rw [grid_add,grid_sub,grid_rows,grid_columns,add_comm]
  exact add_le_add_left hu _

def extra_avg_stmt : Prop :=
  ∀ {n d} {M : Menu d} (P : Law n) (T : Fin n → Claim M),
    grid P (fun i j => surcharge M.price (paired (T i)) (T j).y (M.price.L (T j).idx)) ≤
      3*(independent P T + forward P T)

theorem extra_avg : extra_avg_stmt := by
  intro n d M P T
  have hs := grid_mono P (fun i j => two_sizes (T i) (T j))
  rw [grid_add,grid_add,grid_add,grid_add,grid_rows,grid_columns,
    grid_swap P (fun i j => charge (T i) (T j))] at hs
  change _ ≤ independent P T + forward P T + independent P T + forward P T + flipped P T at hs
  linarith only [hs,cost_flip P T,(cost_ratio P T).1]

def independent_play_stmt : Prop :=
  ∀ {n d} {M : Menu d} (P : Law n) (T : Fin n → Claim M),
    grid P (fun i j => rowFee M (T i).idx (T j)) ≤ 0

theorem independent_play : independent_play_stmt := by
  intro n d M P T
  change grid P (fun i j => gap M.price (paired (T i)) (T j).y +
    surcharge M.price (paired (T i)) (T j).y (M.price.L (T j).idx) -
    16 * charge (T i) (T j)) ≤ 0
  rw [grid_sub,grid_add,grid_scale]
  change _ - 16*independent P T ≤ 0
  linarith only [gap_avg P T,extra_avg P T,(cost_ratio P T).2]

def pure_reply_stmt : Prop :=
  ∀ {n d} {M : Menu d} (P : Law n) (T : Fin n → Claim M),
    ∃ j : Fin d, avg P (fun i => rowFee M j (T i)) ≤ 0

theorem pure_reply : pure_reply_stmt := by
  intro n d M P T
  by_contra! h
  have hx : ∃ i, 0 < P.mass i := by
    by_contra! hz
    have hu := sum_nonpos (s := univ) (fun i _ => hz i)
    linarith only [hu,P.total]
  obtain ⟨i,hi⟩ := hx
  have hu : 0 < grid P (fun j k => rowFee M (T j).idx (T k)) := by
    unfold grid avg
    refine sum_pos' (s := univ) (fun j _ => mul_nonneg (P.nn j) (h (T j).idx).le) ?_
    exact ⟨i,mem_univ i,mul_pos hi (h _)⟩
  exact hu.not_ge (independent_play P T)

/-! ## The finite game via a minimum of squared violations -/

def weighted_reply_stmt : Prop :=
  ∀ {n d} {M : Menu d} (T : Fin n → Claim M) (_j₀ : Fin d) (z : Vec n),
    (∀ i, 0 ≤ z i) → ∃ r : Fin d, ∑ i, z i * rowFee M r (T i) ≤ 0

theorem weighted_reply : weighted_reply_stmt := by
  intro n d M T j₀ z h
  rcases (sum_nonneg (s := univ) (fun i _ => h i)).eq_or_lt with ht|ht
  · have hz : ∀ i, z i = 0 := by
      intro i
      exact le_antisymm ((single_le_sum (fun j _ => h j) (mem_univ i)).trans_eq ht.symm) (h i)
    exact ⟨j₀,by simp [hz]⟩
  obtain ⟨r,hb⟩ := pure_reply (normalize z h ht) T
  refine ⟨r,?_⟩
  change ∑ i, (z i / (∑ j, z j)) * rowFee M r (T i) ≤ 0 at hb
  have hm : (∑ i, z i * rowFee M r (T i)) / (∑ j, z j) ≤ 0 := by
    rw [div_eq_mul_inv,sum_mul]
    refine le_trans (le_of_eq ?_) hb
    exact sum_congr rfl fun i _ => by ring
  rwa [div_le_iff₀ ht,zero_mul] at hm

def simplex (d : ℕ) : Set (Vec d) :=
  Set.Icc (fun _ => 0) (fun _ => 1) ∩ {z | ∑ j, z j = 1}

def prob_ok_stmt : Prop :=
  ∀ {d} (P : Law d), P.mass ∈ simplex d

theorem prob_ok : prob_ok_stmt := by
  intro d P
  refine ⟨⟨P.nn,?_⟩,P.total⟩
  intro i
  exact (single_le_sum (s := univ) (fun j _ => P.nn j) (mem_univ i)).trans_eq P.total

def compact_laws_stmt : Prop := ∀ d, IsCompact (simplex d)

theorem compact_laws : compact_laws_stmt := by
  intro d
  refine IsCompact.inter_right isCompact_Icc ?_
  exact isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const

def mix (x y : Vec d) (a : ℝ) : Vec d := fun i => (1-a)*x i + a*y i

def in_simplex_stmt : Prop :=
  ∀ {d} {x y : Vec d} {a : ℝ}, x ∈ simplex d → y ∈ simplex d → unit a →
    mix x y a ∈ simplex d

theorem in_simplex : in_simplex_stmt := by
  intro d x y a hx hy ha
  have h := unit_flip ha
  have ht : ∑ j, mix x y a j = 1 := by
    unfold mix
    rw [sum_add_distrib,← mul_sum,← mul_sum,show ∑ i, x i = 1 from hx.2,
      show ∑ i, y i = 1 from hy.2]
    ring
  exact prob_ok ⟨mix x y a,fun i =>
    add_nonneg (mul_nonneg h.1 (hx.1.1 i)) (mul_nonneg ha.1 (hy.1.1 i)),ht⟩

def expected (M : Menu d) (p : Vec d) (v : Claim M) :=
  ∑ j, p j * rowFee M j v

def expected_continuous_stmt : Prop :=
  ∀ {d} {M : Menu d} (v : Claim M), Continuous (fun p => expected M p v)

theorem expected_continuous : expected_continuous_stmt := by
  intro d M v
  exact continuous_finset_sum _ fun j _ => (continuous_apply j).mul continuous_const

def through_stmt : Prop :=
  ∀ {d} {M : Menu d} (p : Vec d) (v : Claim M) (r : Fin d) (a : ℝ),
    expected M (mix p (point r).mass a) v =
      expected M p v + a*(rowFee M r v - expected M p v)

theorem through : through_stmt := by
  intro d M p v r a
  have h : expected M (point r).mass v = rowFee M r v := by
    simp [expected,point]
  calc
    _ = (1-a)*expected M p v + a*expected M (point r).mass v := by
      unfold expected mix
      rw [mul_sum,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [h]; ring

def power (z : Vec n) := ∑ i, (max 0 (z i))^2

def add_step_stmt : Prop :=
  ∀ z x : ℝ, (max 0 (z+x))^2 ≤ (max 0 z)^2 + 2*max 0 z*x + x^2

theorem add_step : add_step_stmt := by
  intro z x
  have hle : z ≤ max 0 z := le_max_right _ _
  rcases le_total (z+x) 0 with h|h
  · rw [max_eq_left h]
    linarith only [sq_nonneg (max 0 z+x)]
  rw [max_eq_right h]
  exact (pow_le_pow_left₀ h (add_le_add_right hle x) 2).trans_eq (by ring)


def potential (M : Menu d) (T : Fin n → Claim M) (p : Vec d) :=
  power (fun j => expected M p (T j))

def potential_continuous_stmt : Prop :=
  ∀ {n d} {M : Menu d} (T : Fin n → Claim M), Continuous (potential M T)

theorem potential_continuous : potential_continuous_stmt := by
  intro n d M T
  unfold potential power
  refine continuous_finset_sum univ fun j _ => ?_
  exact (continuous_const.max (expected_continuous (T j))).pow 2

def score_product_stmt : Prop :=
  ∀ x : ℝ, max 0 x*x = (max 0 x)^2

theorem score_product : score_product_stmt := by
  intro x
  rcases le_total x 0 with h|h
  · rw [max_eq_left h]
    ring
  rw [max_eq_right h]
  ring

def descent_stmt : Prop :=
  ∀ {n} (x y : Vec n) (a : ℝ), 0 ≤ a → ∑ j, max 0 (x j)*y j ≤ 0 →
    power (fun i => x i + a*(y i-x i)) ≤
      power x - 2*a*power x + a^2*(∑ i, (y i-x i)^2)

theorem descent : descent_stmt := by
  intro n x y a ha h
  have hb (i : Fin n) :
      (max 0 (x i+a*(y i-x i)))^2 ≤ (max 0 (x i))^2 +
        2*a*(max 0 (x i)*y i) - 2*a*(max 0 (x i))^2 + a^2*(y i-x i)^2 := by
    apply (add_step (x i) (a*(y i-x i))).trans_eq
    linear_combination (-2*a) * score_product (x i)
  have hc := sum_le_sum (s := univ) (fun i _ => hb i)
  rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at hc
  unfold power
  linarith only [hc,mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*a by positivity) h]

def step_choice_stmt : Prop :=
  ∀ {E D : ℝ}, 0 < E → 0 ≤ D →
    ∃ a, unit a ∧ E - 2*a*E + a^2*D < E

theorem step_choice : step_choice_stmt := by
  intro E D h hD
  let a := E/(E+D+1)
  have hp : 0 < E+D+1 := by positivity
  have ha : 0 < a := div_pos h hp
  have hb : a ≤ 1 := (div_le_one hp).mpr (by linarith)
  have he : a*(E+D+1) = E := div_mul_cancel₀ _ hp.ne'
  have hc : a*D < 2*E := by linarith only [he,ha,h,mul_pos ha h]
  exact ⟨a,⟨ha.le,hb⟩,by linarith only [mul_lt_mul_of_pos_left hc ha]⟩

def minimum_zero_stmt : Prop :=
  ∀ {n d} {M : Menu d} (T : Fin n → Claim M) (_j₀ : Fin d) {p : Vec d},
    p ∈ simplex d → IsMinOn (potential M T) (simplex d) p →
      potential M T p ≤ 0

theorem minimum_zero : minimum_zero_stmt := by
  intro n d M T j₀ p hp hmin
  by_contra! h
  let x : Vec n := fun i => expected M p (T i)
  obtain ⟨r,hr⟩ := weighted_reply T j₀ (fun i => max 0 (x i)) (fun i => le_max_left _ _)
  let y : Vec n := fun i => rowFee M r (T i)
  have hd : 0 ≤ ∑ i, (y i-x i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨a,ha,hδ⟩ := step_choice h hd
  have ht : potential M T p ≤ potential M T (mix p (point r).mass a) :=
    hmin (in_simplex hp (prob_ok (point r)) ha)
  have he : potential M T (mix p (point r).mass a) = power (fun i => x i+a*(y i-x i)) := by
    unfold potential
    exact congrArg power (funext fun i => through p (T i) r a)
  rw [he] at ht
  exact (lt_irrefl _ : ¬ potential M T p < potential M T p)
    ((ht.trans (descent x y a ha.1 hr)).trans_lt hδ)

def list_law_stmt : Prop :=
  ∀ {n d} {M : Menu d} (T : Fin n → Claim M) (_j₀ : Fin d),
    ∃ p ∈ simplex d, ∀ i, expected M p (T i) ≤ 0

theorem list_law : list_law_stmt := by
  intro n d M T j₀
  obtain ⟨p,hp,hm⟩ := (compact_laws d).exists_isMinOn ⟨_,prob_ok (point j₀)⟩
    (potential_continuous T).continuousOn
  have hs := minimum_zero T j₀ hp hm
  refine ⟨p,hp,fun i => ?_⟩
  have hh : (max 0 (expected M p (T i)))^2 ≤ potential M T p :=
    single_le_sum (s := univ) (f := fun j => (max 0 (expected M p (T j)))^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)
  by_contra! h
  have hx : 0 < max 0 (expected M p (T i)) := lt_of_lt_of_le h (le_max_right _ _)
  exact (hh.trans hs).not_gt (pow_pos hx _)

def accepts (M : Menu d) (v : Claim M) : Set (Vec d) :=
  {p | expected M p v ≤ 0}

def accepts_closed_stmt : Prop :=
  ∀ {d} {M : Menu d} (v : Claim M), IsClosed (accepts M v)

theorem accepts_closed : accepts_closed_stmt := by
  intro d M v
  exact isClosed_le (expected_continuous v) continuous_const

def threshold_game_stmt : Prop :=
  ∀ {d} (M : Menu d) (_j₀ : Fin d), ∃ P : Law d,
    ∀ v : Claim M, avg P (fun i => rowFee M i v) ≤ 0

theorem threshold_game : threshold_game_stmt := by
  intro d M j₀
  classical
  have ht : (simplex d ∩ ⋂ v, accepts M v).Nonempty := by
    refine (compact_laws d).inter_iInter_nonempty (accepts M) (fun v => accepts_closed v) ?_
    intro s
    let f := Fintype.equivFin ↥s
    let T : Fin (Fintype.card ↥s) → Claim M := fun i => (f.symm i).val
    obtain ⟨p,hp,h⟩ := list_law T j₀
    refine ⟨p,hp,Set.mem_iInter.mpr fun v => Set.mem_iInter.mpr fun hv => ?_⟩
    have h' := h (f ⟨v,hv⟩)
    simp only [T,Equiv.symm_apply_apply] at h'
    exact h'
  obtain ⟨p,hp,h⟩ := ht
  exact ⟨⟨p,hp.1.1,hp.2⟩,fun v => Set.mem_iInter.mp h v⟩

/-! ## Generating rows and inserting a true optimum -/

structure Family (d : ℕ) where
  acts : Finset (Vec d)
  any : acts.Nonempty
  binary : ∀ x ∈ acts, ∀ i, x i = 0 ∨ x i = 1
  nonempty : ∀ x ∈ acts, ∃ i, x i = 1

def binary_box_stmt : Prop :=
  ∀ {d} (A : Family d) {x : Vec d}, x ∈ A.acts → within x

theorem binary_box : binary_box_stmt := by
  intro d A x hx i
  rcases A.binary x hx i with h|h <;> simp [unit,h]

def selected (A : Family d) (C : Prices d) (r : Fin d → Vec d) :=
  (∀ i, r i ∈ A.acts) ∧
    ∀ i, ∀ x ∈ A.acts, fits C (C.L i) x →
      fits C (C.L i) (r i) ∧ tilted C (r i) ≤ tilted C x

def choose_row_stmt : Prop :=
  ∀ {d} (A : Family d) (C : Prices d) (i : Fin d),
    ∃ y ∈ A.acts, ∀ x ∈ A.acts, fits C (C.L i) x →
      fits C (C.L i) y ∧ tilted C y ≤ tilted C x

theorem choose_row : choose_row_stmt := by
  intro d A C i
  classical
  let s := A.acts.filter (fits C (C.L i))
  by_cases h : s.Nonempty
  · obtain ⟨y,hy,hmin⟩ := s.exists_min_image (tilted C) h
    obtain ⟨hm,hf⟩ := mem_filter.mp hy
    exact ⟨y,hm,fun x hx hg => ⟨hf,hmin x (mem_filter.mpr ⟨hx,hg⟩)⟩⟩
  obtain ⟨y,hy⟩ := A.any
  exact ⟨y,hy,fun x hx hg => (h ⟨x,mem_filter.mpr ⟨hx,hg⟩⟩).elim⟩

def choose_list_stmt : Prop :=
  ∀ {d} (A : Family d) (C : Prices d), ∃ r, selected A C r

theorem choose_list : choose_list_stmt := by
  intro d A C
  let r := fun i => Classical.choose (choose_row A C i)
  exact ⟨r,fun i => (Classical.choose_spec (choose_row A C i)).1,
    fun i => (Classical.choose_spec (choose_row A C i)).2⟩

structure Ordered (A : Family d) (C : Prices d) where
  μ : Vec d
  b : Vec d
  τ : ℝ
  belongs : b ∈ A.acts
  inside : ∀ i, C.L i ≤ μ i ∧ μ i ≤ C.U i
  best : ∀ x ∈ A.acts, dot μ b ≤ dot μ x
  low : ∀ i, b i = 1 → μ i ≤ τ
  high : ∀ i, b i = 0 → τ < μ i

variable {A : Family d} {C : Prices d}

def offer_stmt : Prop :=
  ∀ {d} {A : Family d} {C : Prices d} (v : Ordered A C),
    ∃ j, C.L j ≤ v.τ ∧ fits C (C.L j) v.b

theorem offer : offer_stmt := by
  intro d A C v
  classical
  let s := univ.filter (fun i => v.b i = 1)
  obtain ⟨i,hi⟩ := A.nonempty v.b v.belongs
  have hn : s.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨j,hj,hmax⟩ := s.exists_max_image C.L hn
  have ht := (v.inside j).1.trans (v.low j (mem_filter.mp hj).2)
  refine ⟨j,ht,fun k hk => ?_,fun k hk => ?_⟩
  · have hb := (A.binary _ v.belongs k).resolve_left hk.ne'
    exact hmax k (mem_filter.mpr ⟨mem_univ _,hb⟩)
  have hb := (A.binary _ v.belongs k).resolve_right hk.ne
  exact (ht.trans (v.high k hb).le).trans (v.inside k).2

def compare_off_stmt : Prop :=
  ∀ {d} {x y c b : Vec d}, within x → within y → (∀ i, c i ≤ b i) →
    off c x y ≤ off b x y

theorem compare_off : compare_off_stmt := by
  intro d x y c b hx hy h
  exact sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (h i) (dis_range (hx i) (hy i)).1

def ordered_check_stmt : Prop :=
  ∀ {d} {A : Family d} {C : Prices d} (v : Ordered A C) {x : Vec d}, x ∈ A.acts →
    off C.L v.b x ≤ off C.U x v.b

theorem ordered_check : ordered_check_stmt := by
  intro d A C v x hx
  have hb := binary_box A v.belongs
  have hu := binary_box A hx
  have h₁ := compare_off hb hu (fun i => (v.inside i).1)
  have h₂ := compare_off hu hb (fun i => (v.inside i).2)
  linarith only [h₁,h₂,balance v.μ v.b x,v.best x hx]

def insert_optimum_stmt : Prop :=
  ∀ {d} {A : Family d} (M : Menu d) (v : Ordered A M.price),
    selected A M.price M.row →
    ∃ r : Claim M, r.y = v.b ∧ M.price.L r.idx ≤ v.τ

theorem insert_optimum : insert_optimum_stmt := by
  intro d A M v h
  obtain ⟨j,ht,hf⟩ := offer v
  obtain ⟨hl,hc⟩ := h.2 j v.b v.belongs hf
  refine ⟨⟨j,v.b,binary_box A v.belongs,hf,hl,hc,fun i =>
    ordered_check v (h.1 i)⟩,rfl,ht⟩

def risk (v : Ordered A C) (x : Vec d) :=
  dot v.μ x - dot v.μ v.b + (off v.μ x v.b - v.τ * volume x v.b)

def risk_bound_stmt : Prop :=
  ∀ {d} {A : Family d} {M : Menu d} (v : Ordered A M.price) (r : Claim M),
    r.y = v.b → M.price.L r.idx ≤ v.τ → ∀ i,
    risk v (M.row i) - 16*off (width M.price) (M.row i) v.b ≤ rowFee M i r

theorem risk_bound : risk_bound_stmt := by
  intro d A M v r he ht i
  have hx := M.range_ok i
  have hb := binary_box A v.belongs
  have hu := compare_off hx hb (fun j => (v.inside j).2)
  have hl := compare_off hb hx (fun j => (v.inside j).1)
  have hm := mul_le_mul_of_nonneg_right ht (mass_nn hx hb)
  unfold risk rowFee ask gap surcharge
  rw [he]
  linarith only [hu,hl,hm,balance v.μ (M.row i) v.b,balance M.price.L (M.row i) v.b,
    upper_cost M.price (M.row i) v.b]

def ordered_prices_stmt : Prop :=
  ∀ {d} (A : Family d) (C : Prices d),
    ∃ r, selected A C r ∧ ∃ P : Law d, ∀ v : Ordered A C,
      avg P (fun i => risk v (r i)) ≤ 16 * avg P (fun i => off (width C) (r i) v.b)

theorem ordered_prices : ordered_prices_stmt := by
  intro d A C
  obtain ⟨x,hx⟩ := A.any
  obtain ⟨j,_⟩ := A.nonempty x hx
  obtain ⟨r,hr⟩ := choose_list A C
  let M : Menu d := ⟨C,r,fun i => binary_box A (hr.1 i)⟩
  obtain ⟨P,hP⟩ := threshold_game M j
  refine ⟨r,hr,P,fun v => ?_⟩
  obtain ⟨c,he,ht⟩ := insert_optimum (A := A) M v hr
  have hu := (avg_mono P (risk_bound (M := M) v c he ht)).trans (hP c)
  rw [avg_sub,avg_scale] at hu
  exact sub_nonpos.mp hu

/-! ## The two paths. A sequential test with no restrictions on internal randomization -/

def penalty (a b : ℝ) := a*(Real.log a-Real.log b)-a+b
def ticket (a b r : ℝ) := a*Real.log r - b*(r-1)

def mass_test_stmt : Prop :=
  ∀ {a b r : ℝ}, 0 < a → 0 < b → 0 < r → ticket a b r ≤ penalty a b

theorem mass_test : mass_test_stmt := by
  intro a b r ha hb hr
  have h := Real.log_le_sub_one_of_pos (div_pos (mul_pos hb hr) ha)
  rw [Real.log_div (mul_pos hb hr).ne' ha.ne',Real.log_mul hb.ne' hr.ne'] at h
  have h₁ := mul_le_mul_of_nonneg_right h ha.le
  rw [sub_mul (b*r/a) 1 a,div_mul_cancel₀ _ ha.ne'] at h₁
  unfold ticket penalty
  linarith only [h₁]

def penalty_nn_stmt : Prop :=
  ∀ {a b : ℝ}, 0 < a → 0 < b → 0 ≤ penalty a b

theorem penalty_nn : penalty_nn_stmt := by
  intro a b ha hb
  simpa [ticket] using (mass_test ha hb zero_lt_one)

def plus (u : ℝ) := 1/2+u
def minus (u : ℝ) := 1/2-u
def small (u : ℝ) := 0 < u ∧ u ≤ 1/4

def signs_stmt : Prop :=
  ∀ {u}, small u → 0 < plus u ∧ 0 < minus u ∧
    1 - plus u = minus u ∧ 1 - minus u = plus u

theorem signs : signs_stmt := by
  rintro u ⟨hu,h⟩
  unfold plus minus
  constructor
  · positivity
  exact ⟨by linarith,by ring,by ring⟩

def flip_cost_stmt : Prop :=
  ∀ {u : ℝ}, small u →
    (plus u - minus u)*(Real.log (plus u)-Real.log (minus u)) ≤ 16*u^2

theorem flip_cost : flip_cost_stmt := by
  intro u h
  obtain ⟨hp,hq,_⟩ := signs h
  have hl := Real.log_le_sub_one_of_pos (div_pos hp hq)
  rw [Real.log_div hp.ne' hq.ne'] at hl
  have hh : plus u/minus u ≤ 8*u+1 := by
    rw [div_le_iff₀ hq]
    unfold plus minus
    nlinarith only [mul_nonneg h.1.le (sub_nonneg.mpr h.2)]
  have he : plus u-minus u = 2*u := by unfold plus minus; ring
  rw [he]
  have hlog : Real.log (plus u)-Real.log (minus u) ≤ 8*u := by linarith only [hh,hl]
  linarith only [mul_le_mul_of_nonneg_left hlog h.1.le]

def split_identity_stmt : Prop :=
  ∀ {a b p q : ℝ}, 0 < a → 0 < b → 0 < p → 0 < q → p+q = 1 →
    penalty (a*p) (b*q) + penalty (a*q) (b*p) =
      penalty a b + a*((p-q)*(Real.log p-Real.log q))

theorem split_identity : split_identity_stmt := by
  intro a b p q ha hb hp hq h
  unfold penalty
  rw [Real.log_mul ha.ne' hp.ne',Real.log_mul hb.ne' hq.ne',
    Real.log_mul ha.ne' hq.ne',Real.log_mul hb.ne' hp.ne']
  linear_combination (a*(Real.log a-Real.log b)-a+b)*h

def split_cost_stmt : Prop :=
  ∀ {a b u : ℝ}, 0 < a → 0 < b → small u →
    penalty (a*plus u) (b*minus u) + penalty (a*minus u) (b*plus u) ≤
      penalty a b + a*(16*u^2)

theorem split_cost : split_cost_stmt := by
  intro a b u ha hb h
  obtain ⟨hp,hq,_⟩ := signs h
  have he : plus u+minus u = 1 := by unfold plus minus; ring
  rw [split_identity ha hb hp hq he]
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (flip_cost h) ha.le)

/-- The long path is deterministic. The short path reveals one Bernoulli loss.
The coefficient is the current chance of choosing the short path. -/
inductive Plan : ℕ → Type
  | stop : Plan 0
  | move {n : ℕ} (z : ℝ) (hz : unit z) (rest hit miss : Plan n) : Plan (n+1)

def choose (z x y : ℝ) := (1-z)*x+z*y

def choose_le_stmt : Prop :=
  ∀ {z x y a b : ℝ}, unit z → x ≤ a → y ≤ b → choose z x y ≤ choose z a b

theorem choose_le : choose_le_stmt := by
  intro z x y a b hz hx hy
  exact add_le_add (mul_le_mul_of_nonneg_left hx (unit_flip hz).1)
    (mul_le_mul_of_nonneg_left hy hz.1)

def tries (p : ℝ) : {n : ℕ} → Plan n → ℝ
  | _, .stop => 0
  | _, .move z _ rest hit miss =>
    choose z (tries p rest) (1+p*tries p hit+(1-p)*tries p miss)

def tries_bound_stmt : Prop :=
  ∀ {p : ℝ}, unit p → ∀ {n} (R : Plan n), 0 ≤ tries p R ∧ tries p R ≤ n

theorem tries_bound : tries_bound_stmt := by
  intro p hp n R
  induction R with
  | stop => simp [tries]
  | @move n z hz rest hit miss h₀ h₁ h₂ =>
    have hc := choose_le hz h₀.1
      (add_nonneg (add_nonneg zero_le_one (mul_nonneg hp.1 h₁.1))
        (mul_nonneg (unit_flip hp).1 h₂.1))
    have h : 1+p*tries p hit+(1-p)*tries p miss ≤ (n:ℝ)+1 := by
      linarith only [mul_le_mul_of_nonneg_left h₁.2 hp.1,
        mul_le_mul_of_nonneg_left h₂.2 (unit_flip hp).1]
    rw [tries,Nat.cast_succ]
    exact ⟨by simpa [choose] using hc,
      (choose_le hz (show tries p rest ≤ (n:ℝ)+1 by linarith only [h₀.2]) h).trans_eq
        (by unfold choose; ring)⟩

def evidence (a b r u t x y : ℝ) :=
  ticket (a*(t-x)) (b*(t-y)) r - t*(16*u^2)*a*x

def evidence_mix_stmt : Prop :=
  ∀ (a b r u t z x y x' y' : ℝ),
    evidence a b r u t (choose z x x') (choose z y y') =
      choose z (evidence a b r u t x y) (evidence a b r u t x' y')

theorem evidence_mix : evidence_mix_stmt := by
  intro a b r u t z x y x' y'
  unfold evidence ticket choose
  ring

def skip_test_stmt : Prop :=
  ∀ {a b r u t x y : ℝ}, 0 < a → 0 < b → 0 < r → 0 ≤ x →
    evidence a b r u t x y ≤ t*penalty a b →
    evidence a b r u (t+1) x y ≤ (t+1)*penalty a b

theorem skip_test : skip_test_stmt := by
  intro a b r u t x y ha hb hr hx h
  have ht := mass_test ha hb hr
  have he : evidence a b r u (t+1) x y =
      evidence a b r u t x y + ticket a b r - (16*u^2)*a*x := by
    unfold evidence ticket
    ring
  rw [he]
  linarith only [ht,h,show 0 ≤ 16*u^2*a*x by positivity]

def played_identity_stmt : Prop :=
  ∀ (a b r u t x y v w : ℝ),
    evidence a b r u (t+1)
        (1+plus u*x+(1-plus u)*v) (1+minus u*y+(1-minus u)*w) =
      evidence (a*plus u) (b*minus u) r u t x y +
      evidence (a*minus u) (b*plus u) r u t v w -
      t*(a*(16*u^2)) - 16*u^2*a*(1+plus u*x+minus u*v)

theorem played_identity : played_identity_stmt := by
  intro a b r u t x y v w
  unfold evidence ticket plus minus
  ring

def played_test_stmt : Prop :=
  ∀ {a b r u t x y v w : ℝ}, 0 < a → 0 < b → small u → 0 ≤ t → 0 ≤ x → 0 ≤ v →
    evidence (a*plus u) (b*minus u) r u t x y ≤ t*penalty (a*plus u) (b*minus u) →
    evidence (a*minus u) (b*plus u) r u t v w ≤ t*penalty (a*minus u) (b*plus u) →
    evidence a b r u (t+1)
        (1+plus u*x+(1-plus u)*v) (1+minus u*y+(1-minus u)*w) ≤ (t+1)*penalty a b

theorem played_test : played_test_stmt := by
  intro a b r u t x y v w ha hb hu ht hx hv h₁ h₂
  obtain ⟨hp,hq,_⟩ := signs hu
  have hl : 0 ≤ 16*u^2*a*(1+plus u*x+minus u*v) := by positivity
  rw [played_identity]
  linarith only [hl,h₁,h₂,penalty_nn ha hb,mul_le_mul_of_nonneg_left (split_cost ha hb hu) ht]

def sequential_test_stmt : Prop :=
  ∀ {u r : ℝ}, small u → 0 < r → ∀ {n} (R : Plan n) {a b : ℝ}, 0 < a → 0 < b →
    evidence a b r u n (tries (plus u) R) (tries (minus u) R) ≤ n*penalty a b

theorem sequential_test : sequential_test_stmt := by
  intro u r hu hr n R
  obtain ⟨hp,hq,he,_⟩ := signs hu
  have hv : unit (plus u) := ⟨hp.le,by linarith only [he,hq]⟩
  induction R with
  | stop =>
    intro a b ha hb
    simp [evidence,ticket,tries]
  | @move n z hz rest hit miss h₀ h₁ h₂ =>
    intro a b ha hb
    have hs := skip_test ha hb hr (tries_bound hv rest).1 (h₀ ha hb)
    have ht := played_test ha hb hu (Nat.cast_nonneg n) (tries_bound hv hit).1
      (tries_bound hv miss).1 (h₁ (mul_pos ha hp) (mul_pos hb hq))
      (h₂ (mul_pos ha hq) (mul_pos hb hp))
    rw [Nat.cast_succ,tries,tries,evidence_mix]
    exact (choose_le hz hs ht).trans_eq (by unfold choose; ring)

def experiment_stmt : Prop :=
  ∀ {u r : ℝ}, small u → 0 < r → ∀ {n} (R : Plan n),
    (n-tries (plus u) R)*Real.log r - (n-tries (minus u) R)*(r-1) ≤
      n*(16*u^2)*tries (plus u) R

theorem experiment : experiment_stmt := by
  intro u r hu hr n R
  have h := sequential_test hu hr R zero_lt_one zero_lt_one
  simp only [evidence,ticket,penalty,Real.log_one,sub_self,one_mul,mul_zero,mul_one,
    zero_sub,neg_add_cancel] at h
  exact sub_nonpos.mp h

/-! ## Incompatibility on arbitrarily large fourth-power horizons -/

def high_cutoff_stmt : Prop :=
  ∀ (C K : ℝ) {u : ℝ}, 0 < u → ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧
    1 ≤ (m:ℝ) ∧ 4 ≤ Real.log m ∧ 8*C ≤ u*m ∧ K ≤ u*m

theorem high_cutoff : high_cutoff_stmt := by
  intro C K u hu N
  obtain ⟨m,h⟩ := exists_nat_gt
    (max (max (N:ℝ) 1) (max (Real.exp 4) (max (8*C/u) (K/u))))
  rw [max_lt_iff,max_lt_iff,max_lt_iff,max_lt_iff] at h
  have he := Real.log_le_log (Real.exp_pos 4) h.2.1.le
  rw [Real.log_exp] at he
  have hc := (div_le_iff₀ hu).mp h.2.2.1.le
  have hk := (div_le_iff₀ hu).mp h.2.2.2.le
  have hn : (N:ℝ) ≤ m := h.1.1.le
  exact ⟨m,by exact_mod_cast hn,h.1.2.le,he,by linarith only [hc],by linarith only [hk]⟩

def rare_pulls_stmt : Prop :=
  ∀ {m u C x : ℝ}, 1 ≤ m → 0 < u → 0 ≤ C → 8*C ≤ u*m →
    u*x ≤ C*Real.log (m^4) → 2*x ≤ m^4

theorem rare_pulls : rare_pulls_stmt := by
  intro m u C x hm hu hc h h₁
  have hp : 0 < m := by linarith
  have hl := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp) hc
  have h₂ := mul_le_mul_of_nonneg_right h hp.le
  have h₃ : m^2 ≤ m^4 := by
    have hq : 1 ≤ m^2 := by nlinarith
    nlinarith only [mul_nonneg (sq_nonneg m) (sub_nonneg.mpr hq)]
  rw [Real.log_pow] at h₁
  norm_num at h₁
  apply le_of_mul_le_mul_left _ hu
  linarith only [hc,h₁,h₂,hl,mul_le_mul_of_nonneg_left h₃ hu.le]

def alternative_cost_stmt : Prop :=
  ∀ {m u K y : ℝ}, 1 ≤ m → 0 < u → K ≤ u*m → y ≤ m^4 →
    u*(m^4-y) ≤ K*m^2 → (m^4-y)*(m-1) ≤ m^4

theorem alternative_cost : alternative_cost_stmt := by
  intro m u K y hm hu hk hy h
  have hp : 0 < m := by linarith
  have hg := mul_le_mul_of_nonneg_right hk (sq_nonneg m)
  have hl : m^4-y ≤ m^3 := by
    apply le_of_mul_le_mul_left _ hu
    linarith only [h,hg]
  linarith only [mul_le_mul_of_nonneg_right hl hp.le,hy]

def clash_stmt : Prop :=
  ∀ {m u C K x y : ℝ}, 1 ≤ m → 4 ≤ Real.log m → 0 < u →
    0 ≤ C → 256*C*u < 1 → 8*C ≤ u*m → K ≤ u*m → y ≤ m^4 →
    (m^4-x)*Real.log m - (m^4-y)*(m-1) ≤ m^4*(16*u^2)*x →
    C*Real.log (m^4) < u*x ∨ K*m^2 < u*(m^4-y)

theorem clash : clash_stmt := by
  intro m u C K x y hm hl hu hc hsm h₁ h₂ hy h
  by_contra! ht
  have hp : 0 < m := by linarith
  have hh : 0 < Real.log m := by linarith
  have hs := rare_pulls hm hu hc h₁ ht.1
  have ha := alternative_cost hm hu h₂ hy ht.2
  have hq : Real.log m ≤ 64*u^2*x := by
    apply le_of_mul_le_mul_left _ (pow_pos hp 4)
    linarith only [h,ha,mul_le_mul_of_nonneg_right hs hh.le,
      mul_le_mul_of_nonneg_left hl (pow_nonneg hp.le 4)]
  have hx := ht.1
  rw [Real.log_pow] at hx
  norm_num at hx
  linarith only [hq,mul_le_mul_of_nonneg_left hx hu.le,mul_lt_mul_of_pos_right hsm hh]

def two_routes_stmt : Prop :=
  ∀ C K : ℝ, 0 ≤ C → 0 ≤ K →
    ∃ u, small u ∧ 1/4 ≤ plus u - 1/4 ∧
      ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ 1 ≤ m ∧ ∀ R : Plan (m^4),
        C*Real.log ((m:ℝ)^4) < u*tries (plus u) R ∨
          K*(m:ℝ)^2 < u*((m:ℝ)^4-tries (minus u) R)

theorem two_routes : two_routes_stmt := by
  intro C K hc _hk
  let u := 1/(512*(1+C))
  have hd : 0 < 512*(1+C) := by positivity
  have hu : 0 < u := by unfold u; positivity
  have he : 512*(1+C)*u = 1 := mul_div_cancel₀ _ hd.ne'
  have hsm : 256*C*u < 1 := by linarith only [he,hu]
  have hs : small u := ⟨hu,by linarith only [he,mul_nonneg hc hu.le]⟩
  refine ⟨u,hs,by unfold plus; linarith only [hu],fun N => ?_⟩
  obtain ⟨m,hn,hm,hl,h₁,h₂⟩ := high_cutoff C K hu N
  have hp : (0:ℝ) < m := by linarith
  refine ⟨m,hn,by exact_mod_cast hm,fun R => ?_⟩
  have hb : unit (minus u) := ⟨(signs hs).2.1.le,by unfold minus; linarith only [hu]⟩
  have ht := (tries_bound hb R).2
  have hx := experiment hs hp R
  rw [Nat.cast_pow] at ht hx
  exact clash hm hl hu hc hsm h₁ h₂ ht hx

/-! ## A confidence box containing a strict two-path optimum -/

def longPath : Vec 3 := fun i => if i=0 then 0 else 1
def shortPath : Vec 3 := fun i => if i=0 then 1 else 0
def network : Family 3 where
  acts := {longPath,shortPath}
  any := ⟨longPath,by simp⟩
  binary := by
    intro x hx i
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · unfold longPath
      split <;> simp
    · unfold shortPath
      split <;> simp
  nonempty := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact ⟨1,by norm_num [longPath]⟩
    exact ⟨0,by norm_num [shortPath]⟩

def means : Vec 3 := fun i => if i=0 then 9/16 else 1/4

def narrow : Prices 3 where
  L := fun i => means i-1/512
  U := fun i => means i+1/512
  base i := by unfold means; split <;> norm_num
  ordered i := by linarith
  top i := by unfold means; split <;> norm_num

def witness : Ordered network narrow where
  μ := means
  b := longPath
  τ := 1/4
  belongs := by simp [network]
  inside i := by simp only [narrow]; constructor <;> linarith
  best := by
    intro x hx
    simp only [network,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact le_rfl
    norm_num [dot,Fin.sum_univ_succ,longPath,shortPath,means]
  low := by
    intro i hi
    by_cases h : i=0
    · simp [longPath,h] at hi
    simp [means,h]
  high := by
    intro i hi
    by_cases h : i=0
    · norm_num [means,h]
    simp [longPath,h] at hi

def witness_cost_stmt : Prop :=
  dot means shortPath - dot means longPath = 1/16 ∧
    risk witness shortPath = 3/8 ∧
    16*off (width narrow) shortPath longPath = 1/16 ∧
    risk witness longPath = 0 ∧ 16*off (width narrow) longPath longPath = 0

theorem witness_cost : witness_cost_stmt := by
  norm_num [witness_cost_stmt,risk,witness,narrow,width,dot,volume,off,dis,
    Fin.sum_univ_succ,longPath,shortPath,means]

def witness_forces_stmt : Prop :=
  ∀ {z : ℝ}, unit z →
    choose z (risk witness longPath) (risk witness shortPath) ≤
      16*choose z (off (width narrow) longPath longPath) (off (width narrow) shortPath longPath) →
    z = 0

theorem witness_forces : witness_forces_stmt := by
  intro z hz h
  obtain ⟨_,h₁,h₂,h₃,h₄⟩ := witness_cost
  unfold choose at h
  rw [h₃,h₁] at h
  linarith only [h,congrArg (fun r : ℝ => z*r) h₂,congrArg (fun r : ℝ => (1-z)*r) h₄,hz.1]

end

end VaryingSizes

-- Public statement comparisons and dependency reports.
example : VaryingSizes.avg_const_stmt := VaryingSizes.avg_const
#print axioms VaryingSizes.avg_const
example : VaryingSizes.avg_mono_stmt := VaryingSizes.avg_mono
#print axioms VaryingSizes.avg_mono
example : VaryingSizes.avg_nn_stmt := VaryingSizes.avg_nn
#print axioms VaryingSizes.avg_nn
example : VaryingSizes.avg_sub_stmt := VaryingSizes.avg_sub
#print axioms VaryingSizes.avg_sub
example : VaryingSizes.avg_scale_stmt := VaryingSizes.avg_scale
#print axioms VaryingSizes.avg_scale
example : VaryingSizes.avg_swap_stmt := VaryingSizes.avg_swap
#print axioms VaryingSizes.avg_swap
example : VaryingSizes.avg_unit_stmt := VaryingSizes.avg_unit
#print axioms VaryingSizes.avg_unit
example : VaryingSizes.unit_mul_stmt := VaryingSizes.unit_mul
#print axioms VaryingSizes.unit_mul
example : VaryingSizes.unit_flip_stmt := VaryingSizes.unit_flip
#print axioms VaryingSizes.unit_flip
example : VaryingSizes.add_avg_stmt := VaryingSizes.add_avg
#print axioms VaryingSizes.add_avg
example : VaryingSizes.avg_factor_stmt := VaryingSizes.avg_factor
#print axioms VaryingSizes.avg_factor
example : VaryingSizes.grid_rows_stmt := VaryingSizes.grid_rows
#print axioms VaryingSizes.grid_rows
example : VaryingSizes.grid_columns_stmt := VaryingSizes.grid_columns
#print axioms VaryingSizes.grid_columns
example : VaryingSizes.grid_swap_stmt := VaryingSizes.grid_swap
#print axioms VaryingSizes.grid_swap
example : VaryingSizes.grid_add_stmt := VaryingSizes.grid_add
#print axioms VaryingSizes.grid_add
example : VaryingSizes.grid_sub_stmt := VaryingSizes.grid_sub
#print axioms VaryingSizes.grid_sub
example : VaryingSizes.grid_scale_stmt := VaryingSizes.grid_scale
#print axioms VaryingSizes.grid_scale
example : VaryingSizes.grid_mono_stmt := VaryingSizes.grid_mono
#print axioms VaryingSizes.grid_mono
example : VaryingSizes.dis_range_stmt := VaryingSizes.dis_range
#print axioms VaryingSizes.dis_range
example : VaryingSizes.scalar_bridge_stmt := VaryingSizes.scalar_bridge
#print axioms VaryingSizes.scalar_bridge
example : VaryingSizes.product_cost_stmt := VaryingSizes.product_cost
#print axioms VaryingSizes.product_cost
example : VaryingSizes.cost_bridge_stmt := VaryingSizes.cost_bridge
#print axioms VaryingSizes.cost_bridge
example : VaryingSizes.balance_stmt := VaryingSizes.balance
#print axioms VaryingSizes.balance
example : VaryingSizes.off_nn_stmt := VaryingSizes.off_nn
#print axioms VaryingSizes.off_nn
example : VaryingSizes.mass_nn_stmt := VaryingSizes.mass_nn
#print axioms VaryingSizes.mass_nn
example : VaryingSizes.off_avg_stmt := VaryingSizes.off_avg
#print axioms VaryingSizes.off_avg
example : VaryingSizes.off_grid_stmt := VaryingSizes.off_grid
#print axioms VaryingSizes.off_grid
example : VaryingSizes.width_bridge_stmt := VaryingSizes.width_bridge
#print axioms VaryingSizes.width_bridge
example : VaryingSizes.width_nn_stmt := VaryingSizes.width_nn
#print axioms VaryingSizes.width_nn
example : VaryingSizes.upper_cost_stmt := VaryingSizes.upper_cost
#print axioms VaryingSizes.upper_cost
example : VaryingSizes.face_upper_stmt := VaryingSizes.face_upper
#print axioms VaryingSizes.face_upper
example : VaryingSizes.face_lower_stmt := VaryingSizes.face_lower
#print axioms VaryingSizes.face_lower
example : VaryingSizes.large_volume_stmt := VaryingSizes.large_volume
#print axioms VaryingSizes.large_volume
example : VaryingSizes.small_volume_stmt := VaryingSizes.small_volume
#print axioms VaryingSizes.small_volume
example : VaryingSizes.charge_nn_stmt := VaryingSizes.charge_nn
#print axioms VaryingSizes.charge_nn
example : VaryingSizes.revcharge_nn_stmt := VaryingSizes.revcharge_nn
#print axioms VaryingSizes.revcharge_nn
example : VaryingSizes.paired_diff_stmt := VaryingSizes.paired_diff
#print axioms VaryingSizes.paired_diff
example : VaryingSizes.cross_diff_stmt := VaryingSizes.cross_diff
#print axioms VaryingSizes.cross_diff
example : VaryingSizes.paired_bound_stmt := VaryingSizes.paired_bound
#print axioms VaryingSizes.paired_bound
example : VaryingSizes.paired_gap_stmt := VaryingSizes.paired_gap
#print axioms VaryingSizes.paired_gap
example : VaryingSizes.two_sizes_stmt := VaryingSizes.two_sizes
#print axioms VaryingSizes.two_sizes
example : VaryingSizes.cost_ratio_stmt := VaryingSizes.cost_ratio
#print axioms VaryingSizes.cost_ratio
example : VaryingSizes.cost_flip_stmt := VaryingSizes.cost_flip
#print axioms VaryingSizes.cost_flip
example : VaryingSizes.gap_avg_stmt := VaryingSizes.gap_avg
#print axioms VaryingSizes.gap_avg
example : VaryingSizes.extra_avg_stmt := VaryingSizes.extra_avg
#print axioms VaryingSizes.extra_avg
example : VaryingSizes.independent_play_stmt := VaryingSizes.independent_play
#print axioms VaryingSizes.independent_play
example : VaryingSizes.pure_reply_stmt := VaryingSizes.pure_reply
#print axioms VaryingSizes.pure_reply
example : VaryingSizes.weighted_reply_stmt := VaryingSizes.weighted_reply
#print axioms VaryingSizes.weighted_reply
example : VaryingSizes.prob_ok_stmt := VaryingSizes.prob_ok
#print axioms VaryingSizes.prob_ok
example : VaryingSizes.compact_laws_stmt := VaryingSizes.compact_laws
#print axioms VaryingSizes.compact_laws
example : VaryingSizes.in_simplex_stmt := VaryingSizes.in_simplex
#print axioms VaryingSizes.in_simplex
example : VaryingSizes.expected_continuous_stmt := VaryingSizes.expected_continuous
#print axioms VaryingSizes.expected_continuous
example : VaryingSizes.through_stmt := VaryingSizes.through
#print axioms VaryingSizes.through
example : VaryingSizes.add_step_stmt := VaryingSizes.add_step
#print axioms VaryingSizes.add_step
example : VaryingSizes.potential_continuous_stmt := VaryingSizes.potential_continuous
#print axioms VaryingSizes.potential_continuous
example : VaryingSizes.score_product_stmt := VaryingSizes.score_product
#print axioms VaryingSizes.score_product
example : VaryingSizes.descent_stmt := VaryingSizes.descent
#print axioms VaryingSizes.descent
example : VaryingSizes.step_choice_stmt := VaryingSizes.step_choice
#print axioms VaryingSizes.step_choice
example : VaryingSizes.minimum_zero_stmt := VaryingSizes.minimum_zero
#print axioms VaryingSizes.minimum_zero
example : VaryingSizes.list_law_stmt := VaryingSizes.list_law
#print axioms VaryingSizes.list_law
example : VaryingSizes.accepts_closed_stmt := VaryingSizes.accepts_closed
#print axioms VaryingSizes.accepts_closed
example : VaryingSizes.threshold_game_stmt := VaryingSizes.threshold_game
#print axioms VaryingSizes.threshold_game
example : VaryingSizes.binary_box_stmt := VaryingSizes.binary_box
#print axioms VaryingSizes.binary_box
example : VaryingSizes.choose_row_stmt := VaryingSizes.choose_row
#print axioms VaryingSizes.choose_row
example : VaryingSizes.choose_list_stmt := VaryingSizes.choose_list
#print axioms VaryingSizes.choose_list
example : VaryingSizes.offer_stmt := VaryingSizes.offer
#print axioms VaryingSizes.offer
example : VaryingSizes.compare_off_stmt := VaryingSizes.compare_off
#print axioms VaryingSizes.compare_off
example : VaryingSizes.ordered_check_stmt := VaryingSizes.ordered_check
#print axioms VaryingSizes.ordered_check
example : VaryingSizes.insert_optimum_stmt := VaryingSizes.insert_optimum
#print axioms VaryingSizes.insert_optimum
example : VaryingSizes.risk_bound_stmt := VaryingSizes.risk_bound
#print axioms VaryingSizes.risk_bound
example : VaryingSizes.ordered_prices_stmt := VaryingSizes.ordered_prices
#print axioms VaryingSizes.ordered_prices
example : VaryingSizes.mass_test_stmt := VaryingSizes.mass_test
#print axioms VaryingSizes.mass_test
example : VaryingSizes.penalty_nn_stmt := VaryingSizes.penalty_nn
#print axioms VaryingSizes.penalty_nn
example : VaryingSizes.signs_stmt := VaryingSizes.signs
#print axioms VaryingSizes.signs
example : VaryingSizes.flip_cost_stmt := VaryingSizes.flip_cost
#print axioms VaryingSizes.flip_cost
example : VaryingSizes.split_identity_stmt := VaryingSizes.split_identity
#print axioms VaryingSizes.split_identity
example : VaryingSizes.split_cost_stmt := VaryingSizes.split_cost
#print axioms VaryingSizes.split_cost
example : VaryingSizes.choose_le_stmt := VaryingSizes.choose_le
#print axioms VaryingSizes.choose_le
example : VaryingSizes.tries_bound_stmt := VaryingSizes.tries_bound
#print axioms VaryingSizes.tries_bound
example : VaryingSizes.evidence_mix_stmt := VaryingSizes.evidence_mix
#print axioms VaryingSizes.evidence_mix
example : VaryingSizes.skip_test_stmt := VaryingSizes.skip_test
#print axioms VaryingSizes.skip_test
example : VaryingSizes.played_identity_stmt := VaryingSizes.played_identity
#print axioms VaryingSizes.played_identity
example : VaryingSizes.played_test_stmt := VaryingSizes.played_test
#print axioms VaryingSizes.played_test
example : VaryingSizes.sequential_test_stmt := VaryingSizes.sequential_test
#print axioms VaryingSizes.sequential_test
example : VaryingSizes.experiment_stmt := VaryingSizes.experiment
#print axioms VaryingSizes.experiment
example : VaryingSizes.high_cutoff_stmt := VaryingSizes.high_cutoff
#print axioms VaryingSizes.high_cutoff
example : VaryingSizes.rare_pulls_stmt := VaryingSizes.rare_pulls
#print axioms VaryingSizes.rare_pulls
example : VaryingSizes.alternative_cost_stmt := VaryingSizes.alternative_cost
#print axioms VaryingSizes.alternative_cost
example : VaryingSizes.clash_stmt := VaryingSizes.clash
#print axioms VaryingSizes.clash
example : VaryingSizes.two_routes_stmt := VaryingSizes.two_routes
#print axioms VaryingSizes.two_routes
example : VaryingSizes.witness_cost_stmt := VaryingSizes.witness_cost
#print axioms VaryingSizes.witness_cost
example : VaryingSizes.witness_forces_stmt := VaryingSizes.witness_forces
#print axioms VaryingSizes.witness_forces

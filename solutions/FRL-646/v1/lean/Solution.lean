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
# Information from successful service

One latent parameter controls both the desired use of an edge and
the probability that it serves a job. A fresh service coin reveals
information about their product. We bound the loss of a posterior
response and remove the prior. A compactness argument extends the result
to all feasible allocations and all service probabilities at once.
-/

namespace SuccessPricing
noncomputable section
open Finset

abbrev Vec (n : ℕ) := Fin n → ℝ
variable {n e k : ℕ}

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

structure Edge (n : ℕ) where
  use : Vec n
  rate : Vec n
  capacity : ∀ i, unit (use i)
  prob : ∀ i, unit (rate i)

def mass (X : Edge n) (i : Fin n) := X.use i * X.rate i

def mark (X : Edge n) (i : Fin n) := mass X i * X.rate i

def alloc (P : Law n) (X : Edge n) := avg P X.use
def freq (P : Law n) (X : Edge n) := avg P X.rate
def value (P : Law n) (X : Edge n) := avg P (mass X)
def hit (P : Law n) (X : Edge n) := avg P (mark X)
def onYes (P : Law n) (X : Edge n) := hit P X / freq P X

def onNo (P : Law n) (X : Edge n) :=
  (value P X-hit P X) / (1-freq P X)

def mass_unit_stmt : Prop :=
  ∀ {n} (X : Edge n) (i : Fin n), unit (mass X i)

theorem mass_unit : mass_unit_stmt := by
  intro n X i
  exact unit_mul (X.capacity i) (X.prob i)

def alloc_unit_stmt : Prop :=
  ∀ {n} (P : Law n) (X : Edge n), unit (alloc P X)

theorem alloc_unit : alloc_unit_stmt := by
  intro n P X
  exact avg_unit P X.capacity

def freq_unit_stmt : Prop :=
  ∀ {n} (P : Law n) (X : Edge n), unit (freq P X)

theorem freq_unit : freq_unit_stmt := by
  intro n P X
  exact avg_unit P X.prob

def value_unit_stmt : Prop :=
  ∀ {n} (P : Law n) (X : Edge n), unit (value P X)

theorem value_unit : value_unit_stmt := by
  intro n P X
  exact avg_unit P (mass_unit X)

/-! ## The two conditional means, including impossible outcomes -/

def missing_bounds_stmt : Prop :=
  ∀ {n} (P : Law n) (X : Edge n),
    0 ≤ value P X-hit P X ∧ value P X-hit P X ≤ 1-freq P X

theorem missing_bounds : missing_bounds_stmt := by
  intro n P X
  have h (i : Fin n) :
      0 ≤ mass X i - mark X i ∧ mass X i - mark X i ≤ 1-X.rate i := by
    have ha := mass_unit X i
    have hb := unit_flip (X.prob i)
    have he : mass X i - mark X i = mass X i * (1-X.rate i) := by
      unfold mark
      ring
    rw [he]
    exact ⟨mul_nonneg ha.1 hb.1, mul_le_of_le_one_left hb.1 ha.2⟩
  unfold value hit freq
  rw [← avg_sub]
  refine ⟨avg_nn P (fun i => (h i).1),?_⟩
  have hs := avg_mono P (f := fun i => mass X i - mark X i)
    (g := fun i => 1-X.rate i) (fun i => (h i).2)
  rwa [avg_sub P (fun _ => 1) X.rate,avg_const] at hs

def hit_bounds_stmt : Prop :=
  ∀ {n} (P : Law n) (X : Edge n), 0 ≤ hit P X ∧ hit P X ≤ freq P X

theorem hit_bounds : hit_bounds_stmt := by
  intro n P X
  exact ⟨avg_nn P (fun i => mul_nonneg (mass_unit X i).1 (X.prob i).1),
    avg_mono P (fun i => mul_le_of_le_one_left (X.prob i).1 (mass_unit X i).2)⟩

def posterior_stmt : Prop :=
  ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → unit (a/b) ∧ b*(a/b)=a

theorem posterior : posterior_stmt := by
  intro a b ha hb
  rcases (ha.trans hb).eq_or_lt with h|h
  · have hz : a = 0 := by linarith
    rw [hz,zero_div,mul_zero]
    exact ⟨⟨le_rfl,zero_le_one⟩,rfl⟩
  exact ⟨⟨div_nonneg ha h.le, (div_le_one h).2 hb⟩, mul_div_cancel₀ a h.ne'⟩

def yes_spec_stmt : Prop :=
  ∀ {n} (P : Law n) (X : Edge n),
    unit (onYes P X) ∧ freq P X * onYes P X = hit P X

theorem yes_spec : yes_spec_stmt := by
  intro n P X
  exact posterior (hit_bounds P X).1 (hit_bounds P X).2

def no_spec_stmt : Prop :=
  ∀ {n} (P : Law n) (X : Edge n),
    unit (onNo P X) ∧ (1-freq P X)*onNo P X = value P X-hit P X

theorem no_spec : no_spec_stmt := by
  intro n P X
  exact posterior (missing_bounds P X).1 (missing_bounds P X).2

def posterior_mix_stmt : Prop :=
  ∀ {n} (P : Law n) (X : Edge n),
    freq P X * onYes P X + (1-freq P X)*onNo P X = value P X

theorem posterior_mix : posterior_mix_stmt := by
  intro n P X
  rw [(yes_spec P X).2,(no_spec P X).2]
  ring

def below_alloc_stmt : Prop :=
  ∀ {n} (P : Law n) (X : Edge n), value P X ≤ alloc P X

theorem below_alloc : below_alloc_stmt := by
  intro n P X
  exact avg_mono P (fun i => mul_le_of_le_one_right (X.capacity i).1 (X.prob i).2)

def moment_square_stmt : Prop :=
  ∀ {n} (P : Law n) (X : Edge n) (q r : ℝ),
    0 ≤ q^2*hit P X - 2*q*r*value P X + r^2*alloc P X

theorem moment_square : moment_square_stmt := by
  intro n P X q r
  have aux : 0 ≤ avg P (fun i => X.use i*(q*X.rate i-r)^2) :=
    avg_nn P (fun i => mul_nonneg (X.capacity i).1 (sq_nonneg _))
  refine aux.trans_eq ?_
  unfold hit value alloc avg
  rw [mul_sum,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro i _
  unfold mark mass
  ring

def second_moment_stmt : Prop :=
  ∀ {n} (P : Law n) (X : Edge n), value P X ^ 2 ≤ alloc P X * hit P X

theorem second_moment : second_moment_stmt := by
  intro n P X
  rcases (alloc_unit P X).1.eq_or_lt with h|h
  · have hz := le_antisymm ((below_alloc P X).trans_eq h.symm) (value_unit P X).1
    rw [hz,← h]
    norm_num
  have aux := moment_square P X (alloc P X) (value P X)
  apply le_of_mul_le_mul_left _ h
  linarith only [aux]

def success_moment_stmt : Prop :=
  ∀ {n} (P : Law n) (X : Edge n),
    value P X ^ 2 ≤ (alloc P X * freq P X) * onYes P X

theorem success_moment : success_moment_stmt := by
  intro n P X
  rw [mul_assoc,(yes_spec P X).2]
  exact second_moment P X

/-! ## Posterior variation and the service shortfall -/

def variation_stmt : Prop :=
  ∀ {ν m u v p : ℝ}, 0 ≤ m → 0 ≤ u → 0 ≤ v → ν*u + (1-ν)*v = m →
    2*Real.sqrt m*(p*(Real.sqrt m-ν*Real.sqrt u-(1-ν)*Real.sqrt v)) =
    p*ν*(Real.sqrt u-Real.sqrt m)^2 + p*(1-ν)*(Real.sqrt v-Real.sqrt m)^2

theorem variation : variation_stmt := by
  intro ν m u v p hm hu hv h
  have hm' := Real.sq_sqrt hm
  have hu' := Real.sq_sqrt hu
  have hv' := Real.sq_sqrt hv
  linear_combination p*hm' - p*ν*hu' - p*(1-ν)*hv' - p*h

def root_short_stmt : Prop :=
  ∀ {m u y : ℝ}, 0 ≤ m → 0 ≤ u → 0 ≤ y → m^2 ≤ y*u →
    m-y ≤ 2*Real.sqrt y*(Real.sqrt u - Real.sqrt m)

theorem root_short : root_short_stmt := by
  intro m u y hm hu hy h
  have hr : m ≤ Real.sqrt y * Real.sqrt u := by
    rw [← Real.sqrt_mul hy]
    exact (Real.sqrt_sq hm).symm.trans_le (Real.sqrt_le_sqrt h)
  have hq := sq_nonneg (Real.sqrt m - Real.sqrt y)
  nlinarith only [hr,hq,Real.sq_sqrt hm,Real.sq_sqrt hy]

def root_square_stmt : Prop :=
  ∀ {m u y : ℝ}, 0 ≤ m → 0 ≤ u → 0 ≤ y → m^2 ≤ y*u →
    (max 0 (m-y))^2 ≤ 4*y*(Real.sqrt u - Real.sqrt m)^2

theorem root_square : root_square_stmt := by
  intro m u y hm hu hy h
  rcases le_total m y with hmy|hmy
  · rw [max_eq_left (sub_nonpos.mpr hmy),zero_pow (by decide : (2:ℕ) ≠ 0)]
    positivity
  have hd := sub_nonneg.mpr hmy
  rw [max_eq_right hd]
  refine (pow_le_pow_left₀ hd (root_short hm hu hy h) 2).trans_eq ?_
  rw [mul_pow,mul_pow,Real.sq_sqrt hy]
  ring

def info (P : Law n) (X : Edge n) :=
  alloc P X * (Real.sqrt (value P X) - freq P X*Real.sqrt (onYes P X) -
    (1-freq P X)*Real.sqrt (onNo P X))

def short (P : Law n) (X : Edge n) := value P X - alloc P X * freq P X

def variation_law_stmt : Prop :=
  ∀ {n} (P : Law n) (X : Edge n),
    2*Real.sqrt (value P X) * info P X =
      alloc P X*freq P X*(Real.sqrt (onYes P X) - Real.sqrt (value P X))^2 +
      alloc P X*(1-freq P X)*(Real.sqrt (onNo P X) - Real.sqrt (value P X))^2

theorem variation_law : variation_law_stmt := by
  intro n P X
  exact variation (p := alloc P X) (value_unit P X).1 (yes_spec P X).1.1
    (no_spec P X).1.1 (posterior_mix P X)

def short_square_stmt : Prop :=
  ∀ {n} (P : Law n) (X : Edge n),
    (max 0 (short P X))^2 ≤ 8*Real.sqrt (value P X)*info P X

theorem short_square : short_square_stmt := by
  intro n P X
  have ha := (alloc_unit P X).1
  have hb := freq_unit P X
  have hc := root_square (value_unit P X).1 (yes_spec P X).1.1
    (mul_nonneg ha hb.1) (success_moment P X)
  have hd := mul_nonneg (mul_nonneg ha (unit_flip hb).1)
    (sq_nonneg (Real.sqrt (onNo P X)-Real.sqrt (value P X)))
  unfold short
  linarith only [hc,hd,variation_law P X]

def no_value_stmt : Prop :=
  ∀ {n} (P : Law n) (X : Edge n), value P X = 0 → info P X = 0

theorem no_value : no_value_stmt := by
  intro n P X hz
  have ht := le_antisymm (show hit P X ≤ 0 by
    linarith only [(missing_bounds P X).1,hz]) (hit_bounds P X).1
  simp only [info,onYes,onNo,ht,hz,sub_zero,zero_div,Real.sqrt_zero,mul_zero]

def info_nn_stmt : Prop :=
  ∀ {n} (P : Law n) (X : Edge n), 0 ≤ info P X

theorem info_nn : info_nn_stmt := by
  intro n P X
  rcases (value_unit P X).1.eq_or_lt with h|h
  · exact (no_value P X h.symm).symm.le
  have hp : 0 < 8*Real.sqrt (value P X) := by positivity
  have hb := (sq_nonneg _).trans (short_square P X)
  apply le_of_mul_le_mul_left _ hp
  rwa [mul_zero]

def young_stmt : Prop :=
  ∀ {z v J t : ℝ} (w : ℝ), 0 < v → 0 < t → z^2 ≤ 8*v*J →
    w*z ≤ t*J + 2*v*w^2/t

theorem young : young_stmt := by
  intro z v J t w hv ht h
  rw [add_comm, ← sub_le_iff_le_add, le_div_iff₀ ht]
  have hs := mul_le_mul_of_nonneg_left h (sq_nonneg t)
  apply le_of_mul_le_mul_left _ hv
  nlinarith only [hs,sq_nonneg (t*z-4*v*w)]

def price_bound_stmt : Prop :=
  ∀ {n} (P : Law n) (X : Edge n) {w t : ℝ}, 0 ≤ w → 0 < t →
    w*short P X ≤ t*info P X + 2*Real.sqrt (value P X)*w^2/t

theorem price_bound : price_bound_stmt := by
  intro n P X w t hw ht
  rcases (value_unit P X).1.eq_or_lt with h|h
  · have hn := mul_nonneg (alloc_unit P X).1 (freq_unit P X).1
    have hl : short P X ≤ 0 := by unfold short; linarith only [h,hn]
    exact (mul_nonpos_of_nonneg_of_nonpos hw hl).trans
      (add_nonneg (mul_nonneg ht.le (info_nn P X)) (by positivity))
  exact (mul_le_mul_of_nonneg_left (le_max_right 0 (short P X)) hw).trans
    (young w (Real.sqrt_pos.2 h) ht (short_square P X))

/-! ## A bounded potential update -/

def tangent (b s : ℝ) := b*s + 1/(4*b)
def valid (B b : ℝ) := 1/2 ≤ b ∧ b ≤ B
def deviation (b s : ℝ) := tangent b s - Real.sqrt s

def tangent_gap_stmt : Prop :=
  ∀ {s b : ℝ}, 0 ≤ s → 0 < b →
    4*b*deviation b s = (2*b*Real.sqrt s-1)^2

theorem tangent_gap : tangent_gap_stmt := by
  intro s b hs hb
  unfold deviation tangent
  rw [mul_sub,mul_add,mul_div_cancel₀ 1 (by positivity : 4*b ≠ 0)]
  linear_combination -4*b^2*(Real.sq_sqrt hs)

def deviation_nn_stmt : Prop :=
  ∀ {s b : ℝ}, 0 ≤ s → 0 < b → 0 ≤ deviation b s

theorem deviation_nn : deviation_nn_stmt := by
  intro s b hs hb
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*b)
  rw [mul_zero,tangent_gap hs hb]
  exact sq_nonneg _

def best_stmt : Prop :=
  ∀ {s B : ℝ}, unit s → 1/2 ≤ B →
    ∃ b, valid B b ∧ deviation b s ≤ 1/(4*B)

theorem best : best_stmt := by
  intro s B hs hB
  have hb : 0 < B := by linarith
  have hu := Real.sqrt_nonneg s
  have hv : Real.sqrt s ≤ 1 := by
    exact (Real.sqrt_le_sqrt hs.2).trans_eq Real.sqrt_one
  rcases le_total (2*B*Real.sqrt s) 1 with h|h
  · refine ⟨B,⟨hB,le_rfl⟩,?_⟩
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*B)
    rw [tangent_gap hs.1 hb,mul_div_cancel₀ 1 (by positivity : 4*B ≠ 0)]
    have hh : 0 ≤ 2*B*Real.sqrt s := by positivity
    nlinarith only [mul_nonneg hh (sub_nonneg.mpr h),hh]
  have hu' : 0 < Real.sqrt s := by
    by_contra! he
    have hq := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*B by positivity) he
    linarith
  let b := 1/(2*Real.sqrt s)
  have hp : 0 < b := by unfold b; positivity
  refine ⟨b,⟨?_,?_⟩,?_⟩
  · unfold b
    rw [le_div_iff₀ (by positivity : 0 < 2*Real.sqrt s)]
    linarith only [hv]
  · unfold b
    rw [div_le_iff₀ (by positivity : 0 < 2*Real.sqrt s)]
    linarith only [h]
  have he : 2*b*Real.sqrt s = 1 := by
    unfold b
    field_simp
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*b)
  rw [tangent_gap hs.1 hp,he,sub_self]
  exact (by norm_num : (0:ℝ)^2 = 0).trans_le (by positivity)

structure Play where
  p : ℝ
  yes : ℝ
  no : ℝ

def allowed (B : ℝ) (r : Play) :=
  unit r.p ∧ valid B r.yes ∧ valid B r.no

def movement (b : ℝ) (r : Play) (s u : ℝ) :=
  r.p*(u*tangent r.yes s + (1-u)*tangent r.no s - tangent b s)

def movement_avg_stmt : Prop :=
  ∀ {n} (P : Law n) (X : Edge n) (b : ℝ) (r : Play),
    avg P (fun i => movement b r (mass X i) (X.rate i)) =
    r.p*(freq P X*tangent r.yes (onYes P X) +
      (1-freq P X)*tangent r.no (onNo P X) - tangent b (value P X))

theorem movement_avg : movement_avg_stmt := by
  intro n P X b r
  let f (u s m h : ℝ) := r.p*((r.yes-r.no)*h + (r.no-b)*m +
    u/(4*r.yes) - u/(4*r.no) + s/(4*r.no) - s/(4*b))
  calc
    _ = f (freq P X) 1 (value P X) (hit P X) := by
      rw [← P.total]
      unfold f freq value hit avg
      simp only [mul_sum,div_eq_mul_inv,sum_mul,← sum_sub_distrib,← sum_add_distrib]
      refine sum_congr rfl ?_
      intro i _
      unfold movement tangent mark
      ring
    _ = _ := by
      unfold f tangent
      have h := (yes_spec P X).2
      have g := (no_spec P X).2
      linear_combination -r.p*r.yes*h - r.p*r.no*g

def clipped_movement_stmt : Prop :=
  ∀ {n} (P : Law n) (X : Edge n) {b B : ℝ},
    0 < b → 1/2 ≤ B →
      ∃ r, allowed B r ∧ r.p = alloc P X ∧
        avg P (fun i => movement b r (mass X i) (X.rate i)) + info P X ≤ 1/(4*B)

theorem clipped_movement : clipped_movement_stmt := by
  intro n P X b B hb hB
  obtain ⟨y,hy,hy'⟩ := best (yes_spec P X).1 hB
  obtain ⟨z,hz,hz'⟩ := best (no_spec P X).1 hB
  refine ⟨⟨alloc P X,y,z⟩,⟨alloc_unit P X,hy,hz⟩,rfl,?_⟩
  rw [movement_avg]
  have a := alloc_unit P X
  have r := freq_unit P X
  have c := mul_le_mul_of_nonneg_left hy' (mul_nonneg a.1 r.1)
  have d := mul_le_mul_of_nonneg_left hz' (mul_nonneg a.1 (unit_flip r).1)
  have e' := mul_nonneg a.1 (deviation_nn (value_unit P X).1 hb)
  have hpos : 0 < B := by linarith
  have u := mul_le_of_le_one_left (by positivity : 0 ≤ 1/(4*B)) a.2
  unfold deviation at c d e'
  simp only [info]
  linarith only [c,d,e',u]

/-! ## Pricing an edge -/

structure Param where
  w : ℝ
  d : ℝ
  u : ℝ
  β : ℝ
  a : ℝ
  b : ℝ
  B : ℝ
  weight : 0 ≤ w
  degree : 1 ≤ d
  scale : 0 < u
  price : 0 < β
  root : 0 < a
  norm : a^2 = d*u
  current : valid B b
  large : β*a*d ≤ B*u

def positive_params_stmt : Prop :=
  ∀ c : Param, 0 < c.d ∧ 0 < c.b ∧ 1/2 ≤ c.B ∧ 0 < c.B ∧ 0 < c.β*c.a

theorem positive_params : positive_params_stmt := by
  intro c
  have hd := c.degree
  have hu := c.current.1
  have hB := hu.trans c.current.2
  exact ⟨by linarith,by linarith,hB,by linarith,mul_pos c.price c.root⟩

def root_price_stmt : Prop :=
  ∀ (c : Param) (m : ℝ), 0 ≤ m →
    2*Real.sqrt m*c.w^2/(c.β*c.a) ≤ c.w^2/c.β * (1/c.d + m/c.u)

theorem root_price : root_price_stmt := by
  intro c m hm
  have hd := (positive_params c).1
  have hu := c.scale
  have ha := c.root
  have hb := c.price
  have h : 2*Real.sqrt m/c.a ≤ 1/c.d + m/c.u := by
    field_simp
    apply le_of_mul_le_mul_left _ ha
    have hsq := sq_nonneg (c.d*Real.sqrt m - c.a)
    rw [sub_sq,mul_pow,Real.sq_sqrt hm,c.norm] at hsq
    have h1 := congrArg (fun x => c.u*x) c.norm
    have h2 := congrArg (fun x => c.d*m*x) c.norm
    linarith only [mul_le_mul_of_nonneg_left hsq hu.le,h1,h2]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h
    (show 0 ≤ c.w^2/c.β by positivity))
  ring

def cap_price_stmt : Prop :=
  ∀ (c : Param), c.β*c.a*(1/(4*c.B)) ≤ c.u/(4*c.d)

theorem cap_price : cap_price_stmt := by
  intro c
  have hd := (positive_params c).1
  have hB := (positive_params c).2.2.2.1
  field_simp
  linarith only [c.large]

def fee (c : Param) (r : Play) (s μ : ℝ) :=
  c.w*(s-r.p*μ) + c.β*c.a*movement c.b r s μ -
    c.w^2/c.β*(1/c.d+s/c.u) - c.u/(4*c.d)

def avg_add_stmt : Prop :=
  ∀ {n} (P : Law n) (f g : Vec n),
    avg P (fun i => f i + g i) = avg P f + avg P g

theorem avg_add : avg_add_stmt := by
  intro n P f g
  simp only [avg,mul_add,sum_add_distrib]

def avg_div_stmt : Prop :=
  ∀ {n} (P : Law n) (f : Vec n) (a : ℝ),
    avg P (fun i => f i/a) = avg P f/a

theorem avg_div : avg_div_stmt := by
  intro n P f a
  unfold avg
  rw [div_eq_mul_inv,sum_mul]
  exact sum_congr rfl fun i _ => by ring

def avg_fee_stmt : Prop :=
  ∀ {n} (P : Law n) (X : Edge n) (c : Param) (r : Play), r.p = alloc P X →
    avg P (fun i => fee c r (mass X i) (X.rate i)) =
    c.w * short P X + c.β*c.a * avg P (fun i => movement c.b r (mass X i) (X.rate i)) -
      c.w^2/c.β*(1/c.d + value P X/c.u) - c.u/(4*c.d)

theorem avg_fee : avg_fee_stmt := by
  intro n P X c r h
  unfold fee
  rw [avg_sub,avg_sub,avg_add,avg_scale,avg_sub,avg_scale,
    avg_scale,avg_scale,avg_add,avg_const,avg_div,avg_const,h]
  rfl

def price_edge_stmt : Prop :=
  ∀ {n} (P : Law n) (X : Edge n) (c : Param),
    ∃ r, allowed c.B r ∧ r.p = alloc P X ∧
      avg P (fun i => fee c r (mass X i) (X.rate i)) ≤ 0

theorem price_edge : price_edge_stmt := by
  intro n P X c
  obtain ⟨_,hb,hB,_,ht⟩ := positive_params c
  obtain ⟨r,ha,hp,hm⟩ := clipped_movement P X hb hB
  refine ⟨r,ha,hp,?_⟩
  rw [avg_fee P X c r hp]
  linarith only [price_bound P X c.weight ht,root_price c _ (value_unit P X).1,
    mul_le_mul_of_nonneg_left hm ht.le,cap_price c]

/-! ## A common feasible response to a prior -/

structure Board (n e k : ℕ) where
  edges : Fin e → Edge n
  cost : Fin e → Param
  row : Fin k → Vec e
  capacity : ∀ (i : Fin n) (l : Fin k), ∑ j, row l j * (edges j).use i ≤ 1

abbrev Move (e : ℕ) := Fin e → Play

def legal (D : Board n e k) (r : Move e) :=
  (∀ j, allowed (D.cost j).B (r j)) ∧ (∀ l, ∑ j, D.row l j * (r j).p ≤ 1)

def pay (D : Board n e k) (r : Move e) (i : Fin n) :=
  ∑ j, fee (D.cost j) (r j) (mass (D.edges j) i) ((D.edges j).rate i)

def prior_capacity_stmt : Prop :=
  ∀ {n e k} (D : Board n e k) (P : Law n) (l : Fin k),
    ∑ j, D.row l j * alloc P (D.edges j) ≤ 1

theorem prior_capacity : prior_capacity_stmt := by
  intro n e k D P l
  have h := avg_mono P (f := fun i => ∑ j, D.row l j * (D.edges j).use i)
    (g := fun _ => 1) (fun i => D.capacity i l)
  rw [avg_const,avg_swap] at h
  refine le_trans (le_of_eq ?_) h
  exact sum_congr rfl fun j _ => (avg_scale P (D.row l j) (D.edges j).use).symm

def bayes_response_stmt : Prop :=
  ∀ {n e k} (D : Board n e k) (P : Law n),
    ∃ r, legal D r ∧ avg P (pay D r) ≤ 0

theorem bayes_response : bayes_response_stmt := by
  intro n e k D P
  have h (j : Fin e) := price_edge P (D.edges j) (D.cost j)
  choose r hr using h
  refine ⟨r,⟨fun j => (hr j).1,?_⟩,?_⟩
  · intro l
    simp only [fun j => (hr j).2.1]
    exact prior_capacity D P l
  unfold pay
  rw [avg_swap]
  exact sum_nonpos (fun j _ => (hr j).2.2)

def point (i : Fin n) : Law n :=
  ⟨fun j => if j=i then 1 else 0,
    fun j => by by_cases h : j=i <;> simp [h],by simp⟩

def normalize (z : Vec n) (h : ∀ i, 0 ≤ z i) (ht : 0 < ∑ i, z i) : Law n :=
  ⟨fun i => z i / ∑ j, z j,fun i => div_nonneg (h i) ht.le,by
    simp only [div_eq_mul_inv,← sum_mul,mul_inv_cancel₀ ht.ne']⟩

def weighted_response_stmt : Prop :=
  ∀ {n e k} (D : Board n e k) (_i₀ : Fin n) (z : Vec n),
    (∀ i, 0 ≤ z i) → ∃ r, legal D r ∧ ∑ i, z i * pay D r i ≤ 0

theorem weighted_response : weighted_response_stmt := by
  intro n e k D i₀ z h
  rcases (sum_nonneg (s := univ) (fun i _ => h i)).eq_or_lt with ht|ht
  · have hz : ∀ i, z i = 0 := by
      intro i
      exact le_antisymm ((single_le_sum (fun j _ => h j) (mem_univ i)).trans_eq ht.symm) (h i)
    obtain ⟨r,hr,_⟩ := bayes_response D (point i₀)
    exact ⟨r,hr,by simp [hz]⟩
  obtain ⟨r,hr,hb⟩ := bayes_response D (normalize z h ht)
  refine ⟨r,hr,?_⟩
  change ∑ i, (z i / (∑ j, z j)) * pay D r i ≤ 0 at hb
  have hm : (∑ i, z i * pay D r i) / (∑ i, z i) ≤ 0 := by
    rw [div_eq_mul_inv,sum_mul]
    refine le_trans (le_of_eq ?_) hb
    exact sum_congr rfl fun i _ => by ring
  rwa [div_le_iff₀ ht,zero_mul] at hm

/-! ## Bounds uniform over legal choices -/

def tangent_bounds_stmt : Prop :=
  ∀ {B b s : ℝ}, valid B b → unit s →
    0 ≤ tangent b s ∧ tangent b s ≤ B+1

theorem tangent_bounds : tangent_bounds_stmt := by
  rintro B b s ⟨hl,hu⟩ ⟨hs,ht⟩
  have hb : 0 < b := by linarith
  unfold tangent
  refine ⟨by positivity,add_le_add ((mul_le_of_le_one_right hb.le ht).trans hu) ?_⟩
  rw [div_le_iff₀ (by positivity : 0 < 4*b)]
  linarith

def movement_bounds_stmt : Prop :=
  ∀ {B b s μ : ℝ} {r : Play}, allowed B r → valid B b → unit s → unit μ →
    |movement b r s μ| ≤ B+1

theorem movement_bounds : movement_bounds_stmt := by
  rintro B b s μ r ⟨hp,hy,hn⟩ hb hs hμ
  have hc := tangent_bounds hb hs
  have hu := tangent_bounds hy hs
  have hv := tangent_bounds hn hs
  have h :
      0 ≤ μ*tangent r.yes s + (1-μ)*tangent r.no s ∧
      μ*tangent r.yes s + (1-μ)*tangent r.no s ≤ B+1 := by
    refine ⟨add_nonneg (mul_nonneg hμ.1 hu.1) (mul_nonneg (unit_flip hμ).1 hv.1),?_⟩
    linarith only [mul_le_mul_of_nonneg_left hu.2 hμ.1,
      mul_le_mul_of_nonneg_left hv.2 (unit_flip hμ).1]
  unfold movement
  rw [abs_mul,abs_of_nonneg hp.1]
  refine (mul_le_of_le_one_left (abs_nonneg _) hp.2).trans ?_
  rw [abs_le]
  constructor <;> linarith only [hc.1,hc.2,h.1,h.2]

def limit (c : Param) :=
  c.w + c.β*c.a*(c.B+1) + c.w^2/c.β*(1/c.d+1/c.u) + c.u/(4*c.d)

def fee_bound_stmt : Prop :=
  ∀ (c : Param) {r : Play} {s μ : ℝ}, allowed c.B r → unit s → unit μ →
    |fee c r s μ| ≤ limit c

theorem fee_bound : fee_bound_stmt := by
  intro c r s μ h hs hμ
  obtain ⟨hd,_,_,hB,ht⟩ := positive_params c
  have hu := c.scale
  have hb := c.price
  have hw := c.weight
  have hr := unit_mul h.1 hμ
  have hm := abs_le.mp (movement_bounds h c.current hs hμ)
  have h₁ := mul_le_mul_of_nonneg_left hm.1 ht.le
  have h₂ := mul_le_mul_of_nonneg_left hm.2 ht.le
  have h₃ := mul_le_mul_of_nonneg_left
    (show -1 ≤ s-r.p*μ by linarith only [hs.1,hr.2]) hw
  have h₄ := mul_le_mul_of_nonneg_left
    (show s-r.p*μ ≤ 1 by linarith only [hs.2,hr.1]) hw
  have hp : 0 ≤ c.w^2/c.β := by positivity
  have h₅ := mul_le_mul_of_nonneg_left
    (add_le_add_right (div_le_div_of_nonneg_right hs.2 hu.le) (1/c.d)) hp
  have hz := hs.1
  have h₆ : 0 ≤ c.w^2/c.β*(1/c.d+s/c.u) := by positivity
  have h₇ : 0 ≤ c.u/(4*c.d) := by positivity
  unfold fee limit
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇]

def budget (D : Board n e k) := ∑ j, limit (D.cost j)

def pay_bound_stmt : Prop :=
  ∀ {n e k} (D : Board n e k) {r : Move e}, legal D r →
    ∀ i, |pay D r i| ≤ budget D

theorem pay_bound : pay_bound_stmt := by
  intro n e k D r h i
  unfold pay budget
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ =>
    fee_bound _ (h.1 j) (mass_unit (D.edges j) i) ((D.edges j).prob i))

def allowance (D : Board n e k) := ∑ _i : Fin n, budget D ^ 2

def square_budget_stmt : Prop :=
  ∀ {n e k} (D : Board n e k) {r : Move e}, legal D r →
    ∑ i, pay D r i ^ 2 ≤ allowance D

theorem square_budget : square_budget_stmt := by
  intro n e k D r h
  refine sum_le_sum fun i _ => ?_
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (pay_bound D h i) 2

/-! ## A finite construction independent of the hidden index -/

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

def next_power_stmt : Prop :=
  ∀ {n e k} (D : Board n e k) (_i₀ : Fin n) (z : Vec n),
    ∃ r, legal D r ∧ power (fun i => z i + pay D r i) ≤ power z + allowance D

theorem next_power : next_power_stmt := by
  intro n e k D i₀ z
  obtain ⟨r,hr,hw⟩ := weighted_response D i₀ (fun i => max 0 (z i))
    (fun _ => le_max_left _ _)
  refine ⟨r,hr,?_⟩
  have h (i : Fin n) :
      (max 0 (z i+pay D r i))^2 ≤
        (max 0 (z i))^2 + 2*(max 0 (z i)*pay D r i) + pay D r i^2 := by
    rw [← mul_assoc]
    exact add_step _ _
  have ha := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at ha
  unfold power
  linarith only [ha,hw,square_budget D hr]

abbrev ListOfMoves (e : ℕ) := ℕ → Move e

def score (D : Board n e k) (R : ListOfMoves e) (T : ℕ) (i : Fin n) :=
  ∑ t ∈ range T, pay D (R t) i

def extend (R : ListOfMoves e) (T : ℕ) (r : Move e) (t : ℕ) :=
  if t = T then r else R t

def extend_score_stmt : Prop :=
  ∀ {n e k} (D : Board n e k) (R : ListOfMoves e) (T : ℕ) (r : Move e),
    score D (extend R T r) (T+1) = fun i => score D R T i + pay D r i

theorem extend_score : extend_score_stmt := by
  intro n e k D R T r
  funext i
  unfold score
  rw [sum_range_succ]
  have hh : extend R T r T = r := if_pos rfl
  rw [hh]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  unfold extend
  rw [if_neg (mem_range.mp ht).ne]

def finite_time_stmt : Prop :=
  ∀ {n e k} (D : Board n e k) (_i₀ : Fin n) (T : ℕ),
    ∃ R, (∀ t, legal D (R t)) ∧ power (score D R T) ≤ T * allowance D

theorem finite_time : finite_time_stmt := by
  intro n e k D i₀ T
  induction T with
  | zero =>
    obtain ⟨r,hr,_⟩ := bayes_response D (point i₀)
    exact ⟨fun _ => r,fun _ => hr,by simp [power,score]⟩
  | succ T ih =>
    obtain ⟨R,hR,hp⟩ := ih
    obtain ⟨r,hr,hn⟩ := next_power D i₀ (score D R T)
    refine ⟨extend R T r,?_,?_⟩
    · intro t
      unfold extend
      split
      · exact hr
      · exact hR t
    rw [extend_score,Nat.cast_succ,add_mul,one_mul]
    exact hn.trans (add_le_add_right hp _)

def score_sq_stmt : Prop :=
  ∀ {n} (z : Vec n) (i : Fin n), (max 0 (z i))^2 ≤ power z

theorem score_sq : score_sq_stmt := by
  intro n z i
  exact single_le_sum (f := fun j => (max 0 (z j))^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)

def uniform_slot_stmt : Prop :=
  ∀ {n e k} (D : Board n e k) (_i₀ : Fin n) (δ : ℝ), 0 < δ →
    ∃ (T : ℕ) (R : ListOfMoves e), 0 < T ∧ (∀ t, legal D (R t)) ∧
      ∀ i, (∑ t ∈ range T, pay D (R t) i) / T ≤ δ

theorem uniform_slot : uniform_slot_stmt := by
  intro n e k D i₀ δ hδ
  have hn : 0 ≤ allowance D := sum_nonneg (fun _ _ => sq_nonneg _)
  obtain ⟨T,hT⟩ := exists_nat_gt (allowance D / δ^2)
  have ht : 0 < (T : ℝ) := lt_of_le_of_lt (by positivity) hT
  obtain ⟨R,hR,hp⟩ := finite_time D i₀ T
  refine ⟨T,R,by exact_mod_cast ht,hR,?_⟩
  intro i
  rw [div_le_iff₀ ht]
  refine (le_max_right 0 (score D R T i)).trans ?_
  have hb := (score_sq _ i).trans hp
  have hc := mul_lt_mul_of_pos_left
    ((div_lt_iff₀ (by positivity : 0 < δ^2)).mp hT) ht
  have hd := hb.trans_lt hc
  by_contra! h
  have he := mul_pos hδ ht
  nlinarith only [hd,pow_le_pow_left₀ he.le h.le 2]

/-! ## One shared server, two candidate allocations -/

def both : Law 2 :=
  ⟨fun _ => 1/2,fun _ => by norm_num,by norm_num [Fin.sum_univ_two]⟩

def pair (j : Fin 2) : Edge 2 where
  use i := if i=j then 1 else 0
  rate i := if i=j then 3/4 else 1/4
  capacity _ := by split <;> constructor <;> norm_num
  prob _ := by split <;> constructor <;> norm_num

def prices : Param where
  w := 4
  d := 1
  u := 1
  β := 256
  a := 1
  b := 1/2
  B := 256
  weight := by norm_num
  degree := by norm_num
  scale := by norm_num
  price := by norm_num
  root := by norm_num
  norm := by norm_num
  current := by norm_num [valid]
  large := by norm_num

def exampleBoard : Board 2 2 1 where
  edges := pair
  cost := fun _ => prices
  row := fun _ _ => 1
  capacity := by
    intro i _
    fin_cases i <;> norm_num [Fin.sum_univ_two,pair]

def numerical_stmt : Prop :=
  ∀ j, alloc both (pair j) = 1/2 ∧ freq both (pair j) = 1/2 ∧
    value both (pair j) = 3/8 ∧ short both (pair j) = 1/8 ∧
    onYes both (pair j) = 9/16 ∧ onNo both (pair j) = 3/16

theorem numerical : numerical_stmt := by
  intro j
  fin_cases j <;>
    norm_num [alloc,freq,value,short,onYes,onNo,hit,mark,mass,avg,
      both,pair,Fin.sum_univ_two]

def example_response_stmt : Prop :=
  ∃ (T : ℕ) (R : ListOfMoves 2), 0 < T ∧ (∀ t, legal exampleBoard (R t)) ∧
    ∀ i, (∑ t ∈ range T, pay exampleBoard (R t) i) / T ≤ 1/10

theorem example_response : example_response_stmt := by
  exact uniform_slot exampleBoard 0 (1/10) (by norm_num)

def unchanged (r : Move 2) := ∀ j, (r j).yes = 1/2 ∧ (r j).no = 1/2

def inactive_cost_stmt : Prop :=
  ∀ r, unchanged r →
    pay exampleBoard r 0 + pay exampleBoard r 1 =
      5 - 11/32 - 4*((r 0).p+(r 1).p)

theorem inactive_cost : inactive_cost_stmt := by
  intro r h
  norm_num [pay,fee,exampleBoard,prices,pair,mass,movement,
    (h 0).1,(h 0).2,(h 1).1,(h 1).2,Fin.sum_univ_two]
  ring

def update_required_stmt : Prop :=
  ∀ (T : ℕ) (R : ListOfMoves 2), 0 < T → (∀ t, legal exampleBoard (R t)) →
    (∀ i, (∑ t ∈ range T, pay exampleBoard (R t) i) / T ≤ 1/10) →
    ∃ t ∈ range T, ¬ unchanged (R t)

theorem update_required : update_required_stmt := by
  intro T R ht hR hp
  by_contra! he
  have h (t : ℕ) (ht' : t ∈ range T) :
      21/32 ≤ pay exampleBoard (R t) 0 + pay exampleBoard (R t) 1 := by
    rw [inactive_cost _ (he t ht')]
    have hr := (hR t).2 0
    simp only [exampleBoard,Fin.sum_univ_two,one_mul] at hr
    linarith
  have hs := sum_le_sum h
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at hs
  have hu : 0 < (T : ℝ) := by exact_mod_cast ht
  linarith only [hs,hu,(div_le_iff₀ hu).mp (hp 0),(div_le_iff₀ hu).mp (hp 1)]

/-! ## Compressing a distribution on moves into one decision

We average each proposed update with weights proportional to the
probability of using its edge. Even when the edge is never used the
next two lemmas give a legal decision and the requisite identity.
-/

def pool (P : Law n) (p b : Vec n) : ℝ :=
  if 0 < avg P p then avg P (fun i => b i*p i) / avg P p else 1/2

def pool_moment_stmt : Prop :=
  ∀ {n} (P : Law n) {p b : Vec n} {B : ℝ}, 1/2 ≤ B →
    (∀ i, 0 ≤ p i) → (∀ i, valid B (b i)) →
    valid B (pool P p b) ∧ pool P p b * avg P p = avg P (fun i => b i*p i)

theorem pool_moment : pool_moment_stmt := by
  intro n P p b B hB hp hb
  have hl := avg_mono P (f := fun i => 1/2*p i) (g := fun i => b i*p i)
    (fun i => mul_le_mul_of_nonneg_right (hb i).1 (hp i))
  have hu := avg_mono P (f := fun i => b i*p i) (g := fun i => B*p i)
    (fun i => mul_le_mul_of_nonneg_right (hb i).2 (hp i))
  rw [avg_scale] at hl hu
  unfold pool
  split
  next h =>
    exact ⟨⟨(le_div_iff₀ h).mpr hl,(div_le_iff₀ h).mpr hu⟩,div_mul_cancel₀ _ h.ne'⟩
  next h =>
    have hz := le_antisymm (not_lt.mp h) (avg_nn P hp)
    rw [hz,mul_zero] at hl hu
    rw [hz,mul_zero]
    exact ⟨⟨le_rfl,hB⟩,le_antisymm hl hu⟩

def support (c s b : ℝ) := (s-1/(4*c^2))*b + 1/(2*c)

def supporting_line_stmt : Prop :=
  ∀ {c b : ℝ} (s : ℝ), 0 < c → 0 < b →
    support c s c = tangent c s ∧ support c s b ≤ tangent b s

theorem supporting_line : supporting_line_stmt := by
  intro c b s hc hb
  unfold support tangent
  constructor
  · field_simp
    ring
  have h : b*s+1/(4*b) - ((s-1/(4*c^2))*b+1/(2*c)) = (b-c)^2/(4*b*c^2) := by
    field_simp
    ring
  exact sub_nonneg.mp (h.symm ▸ (show 0 ≤ (b-c)^2/(4*b*c^2) by positivity))

def pool_jensen_stmt : Prop :=
  ∀ {n} (P : Law n) {p b : Vec n} {B : ℝ} (s : ℝ), 1/2 ≤ B →
    (∀ i, 0 ≤ p i) → (∀ i, valid B (b i)) →
    tangent (pool P p b) s * avg P p ≤ avg P (fun i => tangent (b i) s*p i)

theorem pool_jensen : pool_jensen_stmt := by
  intro n P p b B s hB hp hb
  obtain ⟨hc,hm⟩ := pool_moment P hB hp hb
  have ht : 0 < pool P p b := by linarith only [hc.1]
  have hs (i : Fin n) := (supporting_line s ht (show 0 < b i by linarith only [(hb i).1])).2
  refine le_trans (le_of_eq ?_) (avg_mono P
    (f := fun i => support (pool P p b) s (b i)*p i)
    (fun i => mul_le_mul_of_nonneg_right (hs i) (hp i)))
  rw [← (supporting_line s ht ht).1]
  unfold support
  simp only [add_mul,mul_assoc,hm]
  rw [avg_add,avg_scale,avg_scale]

def collapse (P : Law n) (R : Fin n → Play) : Play where
  p := avg P (fun i => (R i).p)
  yes := pool P (fun i => (R i).p) (fun i => (R i).yes)
  no := pool P (fun i => (R i).p) (fun i => (R i).no)

def collapse_allowed_stmt : Prop :=
  ∀ {n} (P : Law n) {R : Fin n → Play} {B : ℝ}, 1/2 ≤ B →
    (∀ i, allowed B (R i)) → allowed B (collapse P R)

theorem collapse_allowed : collapse_allowed_stmt := by
  intro n P R B hB h
  have hp := fun i => (h i).1.1
  exact ⟨avg_unit P (fun i => (h i).1),
    (pool_moment P hB hp (fun i => (h i).2.1)).1,
    (pool_moment P hB hp (fun i => (h i).2.2)).1⟩

def movement_split_stmt : Prop :=
  ∀ {n} (P : Law n) (R : Fin n → Play) (b s μ : ℝ),
    avg P (fun i => movement b (R i) s μ) =
      μ * avg P (fun i => tangent (R i).yes s * (R i).p) +
      (1-μ) * avg P (fun i => tangent (R i).no s * (R i).p) -
      tangent b s * avg P (fun i => (R i).p)

theorem movement_split : movement_split_stmt := by
  intro n P R b s μ
  unfold avg
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold movement
  ring

def collapse_movement_stmt : Prop :=
  ∀ {n} (P : Law n) {R : Fin n → Play} {B : ℝ} (b s : ℝ) {μ : ℝ},
    unit μ → 1/2 ≤ B → (∀ i, allowed B (R i)) →
    movement b (collapse P R) s μ ≤ avg P (fun i => movement b (R i) s μ)

theorem collapse_movement : collapse_movement_stmt := by
  intro n P R B b s μ hμ hB h
  have hp := fun i => (h i).1.1
  have hy := pool_jensen P s hB hp (fun i => (h i).2.1)
  have hn := pool_jensen P s hB hp (fun i => (h i).2.2)
  rw [movement_split]
  simp only [movement,collapse]
  linarith only [mul_le_mul_of_nonneg_left hy hμ.1,
    mul_le_mul_of_nonneg_left hn (unit_flip hμ).1]

def collapse_fee_stmt : Prop :=
  ∀ {n} (P : Law n) {R : Fin n → Play} (c : Param) (s : ℝ) {μ : ℝ}, unit μ →
    (∀ i, allowed c.B (R i)) → fee c (collapse P R) s μ ≤ avg P (fun i => fee c (R i) s μ)

theorem collapse_fee : collapse_fee_stmt := by
  intro n P R c s μ hμ h
  have ht := positive_params c
  have ha := collapse_movement P c.b s hμ ht.2.2.1 h
  have hp : avg P (fun i => (R i).p*μ) = (collapse P R).p*μ := by
    simp only [avg,collapse,mul_assoc,sum_mul]
  unfold fee
  rw [avg_sub,avg_sub,avg_add,avg_scale,avg_sub,hp,avg_const,avg_scale,avg_const,avg_const]
  linarith only [mul_le_mul_of_nonneg_left ha ht.2.2.2.2.le]

def combine (P : Law n) (R : Fin n → Move e) : Move e :=
  fun j => collapse P (fun i => R i j)

def combine_legal_stmt : Prop :=
  ∀ {n e k m} (D : Board n e k) (P : Law m) (R : Fin m → Move e),
    (∀ t, legal D (R t)) → legal D (combine P R)

theorem combine_legal : combine_legal_stmt := by
  intro n e k m D P R h
  constructor
  · intro j
    exact collapse_allowed P (positive_params (D.cost j)).2.2.1 (fun t => (h t).1 j)
  intro l
  have hu := avg_mono P (f := fun t => ∑ j, D.row l j * (R t j).p)
    (g := fun _ => 1) (fun t => (h t).2 l)
  rw [avg_const,avg_swap] at hu
  refine le_trans (le_of_eq ?_) hu
  exact sum_congr rfl fun j _ => (avg_scale P (D.row l j) (fun t => (R t j).p)).symm

def combine_pay_stmt : Prop :=
  ∀ {n e k m} (D : Board n e k) (P : Law m) (R : Fin m → Move e),
    (∀ t, legal D (R t)) → ∀ i, pay D (combine P R) i ≤ avg P (fun t => pay D (R t) i)

theorem combine_pay : combine_pay_stmt := by
  intro n e k m D P R h i
  unfold pay
  rw [avg_swap]
  exact sum_le_sum fun j _ => collapse_fee P (D.cost j) _ ((D.edges j).prob i)
    (fun t => (h t).1 j)

def equalMass (T : ℕ) (h : 0 < T) : Law T where
  mass _ := 1/T
  nn _ := by positivity
  total := by
    have ht : (T : ℝ) ≠ 0 := by exact_mod_cast h.ne'
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_div_cancel₀ 1 ht

def average_range_stmt : Prop :=
  ∀ {T : ℕ} (h : 0 < T) (f : ℕ → ℝ),
    avg (equalMass T h) (fun i => f i) = (∑ t ∈ range T, f t) / T

theorem average_range : average_range_stmt := by
  intro T h f
  unfold avg
  rw [← Fin.sum_univ_eq_sum_range f T,div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simp only [equalMass,one_div,mul_comm]

def finite_slot_stmt : Prop :=
  ∀ {n e k} (D : Board n e k) (_i₀ : Fin n) (δ : ℝ), 0 < δ →
    ∃ r, legal D r ∧ ∀ i, pay D r i ≤ δ

theorem finite_slot : finite_slot_stmt := by
  intro n e k D i₀ δ hδ
  obtain ⟨T,R,ht,hl,hp⟩ := uniform_slot D i₀ δ hδ
  let P := equalMass T ht
  let V : Fin T → Move e := fun i => R i
  have hv : ∀ t, legal D (V t) := fun t => hl t
  refine ⟨combine P V,combine_legal D P V hv,fun i => (combine_pay D P V hv i).trans ?_⟩
  exact (average_range ht (fun t => pay D (R t) i)).trans_le (hp i)

/-! ## From finite lists to arbitrary feasible service means -/

structure Network (e k : ℕ) where
  row : Fin k → Vec e
  cost : Fin e → Param

def feasible (D : Network e k) (x : Vec e) :=
  ∀ l, ∑ j, D.row l j*x j ≤ 1

def permitted (D : Network e k) (r : Move e) :=
  (∀ j, allowed (D.cost j).B (r j)) ∧ feasible D (fun j => (r j).p)

structure Test (D : Network e k) where
  x : Vec e
  μ : Vec e
  uses : ∀ j, unit (x j)
  probs : ∀ j, unit (μ j)
  fits : feasible D x

def trial (D : Network e k) (r : Move e) (A : Test D) :=
  ∑ j, fee (D.cost j) (r j) (A.x j*A.μ j) (A.μ j)

def restrict (D : Network e k) (A : Fin n → Test D) : Board n e k where
  row := D.row
  cost := D.cost
  edges j := ⟨fun i => (A i).x j, fun i => (A i).μ j,
    fun i => (A i).uses j, fun i => (A i).probs j⟩
  capacity i := (A i).fits

def waitMove (e : ℕ) : Move e := fun _ => ⟨0,1/2,1/2⟩

def wait_permitted_stmt : Prop :=
  ∀ {e k} (D : Network e k), permitted D (waitMove e)

theorem wait_permitted : wait_permitted_stmt := by
  intro e k D
  refine ⟨fun j => ?_,fun l => ?_⟩
  · have h : valid (D.cost j).B (1/2) :=
      ⟨le_rfl,(positive_params (D.cost j)).2.2.1⟩
    exact ⟨⟨le_rfl,zero_le_one⟩,h,h⟩
  simp [waitMove]

abbrev Check (D : Network e k) := Test D × { δ : ℝ // 0 < δ }

def simultaneous_stmt : Prop :=
  ∀ {e k} (D : Network e k) (s : Finset (Check D)),
    ∃ r, permitted D r ∧ ∀ c ∈ s, trial D r c.1 ≤ c.2.val

theorem simultaneous : simultaneous_stmt := by
  intro e k D s
  classical
  rcases s.eq_empty_or_nonempty with h|h
  · exact ⟨waitMove e,wait_permitted D,by simp [h]⟩
  obtain ⟨c,hc,hmin⟩ := s.exists_min_image (fun v => v.2.val) h
  let f := Fintype.equivFin ↥s
  let A : Fin (Fintype.card ↥s) → Test D := fun i => (f.symm i).val.1
  obtain ⟨r,hr,hp⟩ := finite_slot (restrict D A) (f ⟨c,hc⟩) c.2.val c.2.property
  refine ⟨r,hr,?_⟩
  intro v hv
  have hx : trial D r (A (f ⟨v,hv⟩)) ≤ c.2.val := hp (f ⟨v,hv⟩)
  simp only [A,Equiv.symm_apply_apply] at hx
  exact hx.trans (hmin v hv)

abbrev Space (e : ℕ) := Fin e → ℝ × ℝ × ℝ

def domain (D : Network e k) : Set (Space e) :=
  Set.Icc (fun _ => (0,1/2,1/2)) (fun j => (1,(D.cost j).B,(D.cost j).B)) ∩
    {z | feasible D (fun j => (z j).1)}

def encode (r : Move e) : Space e := fun j => ((r j).p,(r j).yes,(r j).no)

def decode (z : Space e) : Move e :=
  fun j => ⟨(z j).1,max (1/2) (z j).2.1,max (1/2) (z j).2.2⟩

def encode_ok_stmt : Prop :=
  ∀ {e k} (D : Network e k) {r : Move e}, permitted D r →
    encode r ∈ domain D ∧ decode (encode r) = r

theorem encode_ok : encode_ok_stmt := by
  intro e k D r h
  refine ⟨⟨⟨?_,?_⟩,h.2⟩,?_⟩
  · intro j
    obtain ⟨hp,hy,hn⟩ := h.1 j
    exact ⟨hp.1,hy.1,hn.1⟩
  · intro j
    obtain ⟨hp,hy,hn⟩ := h.1 j
    exact ⟨hp.2,hy.2,hn.2⟩
  funext j
  obtain ⟨_,hy,hn⟩ := h.1 j
  simp only [decode,encode,max_eq_right hy.1,max_eq_right hn.1]

def decode_ok_stmt : Prop :=
  ∀ {e k} (D : Network e k) {z : Space e}, z ∈ domain D → permitted D (decode z)

theorem decode_ok : decode_ok_stmt := by
  intro e k D z h
  refine ⟨fun j => ?_,h.2⟩
  have hl := h.1.1 j
  have hu := h.1.2 j
  have hy : 1/2 ≤ (z j).2.1 := hl.2.1
  have hn : 1/2 ≤ (z j).2.2 := hl.2.2
  simp only [decode,allowed,max_eq_right hy,max_eq_right hn]
  exact ⟨⟨hl.1,hu.1⟩,⟨hy,hu.2.1⟩,⟨hn,hu.2.2⟩⟩

def compact_domain_stmt : Prop :=
  ∀ {e k} (D : Network e k), IsCompact (domain D)

theorem compact_domain : compact_domain_stmt := by
  intro e k D
  refine IsCompact.inter_right isCompact_Icc ?_
  unfold feasible
  rw [Set.setOf_forall]
  refine isClosed_iInter fun l => isClosed_le ?_ continuous_const
  exact continuous_finset_sum _ fun j _ =>
    continuous_const.mul (continuous_apply j).fst

def tangent_continuous_stmt : Prop :=
  ∀ {e} (f : Space e → ℝ) (s : ℝ), Continuous f → (∀ z, 0 < f z) →
    Continuous (fun z => tangent (f z) s)

theorem tangent_continuous : tangent_continuous_stmt := by
  intro e f s hf hp
  exact (hf.mul continuous_const).add
    (continuous_const.div₀ (continuous_const.mul hf)
      (fun z => mul_ne_zero (by norm_num : (4:ℝ) ≠ 0) (hp z).ne'))

def fee_continuous_stmt : Prop :=
  ∀ {e} (j : Fin e) (c : Param) (s μ : ℝ),
    Continuous (fun z : Space e => fee c (decode z j) s μ)

theorem fee_continuous : fee_continuous_stmt := by
  intro e j c s μ
  have hp : Continuous (fun z : Space e => (decode z j).p) :=
    (continuous_apply j).fst
  have hy : Continuous (fun z : Space e => (decode z j).yes) :=
    continuous_const.max (continuous_apply j).snd.fst
  have hn : Continuous (fun z : Space e => (decode z j).no) :=
    continuous_const.max (continuous_apply j).snd.snd
  have h₁ := tangent_continuous _ s hy (fun _ =>
    lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (le_max_left _ _))
  have h₀ := tangent_continuous _ s hn (fun _ =>
    lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (le_max_left _ _))
  have hm : Continuous (fun z : Space e => movement c.b (decode z j) s μ) :=
    hp.mul (((continuous_const.mul h₁).add (continuous_const.mul h₀)).sub continuous_const)
  exact (((continuous_const.mul (continuous_const.sub (hp.mul continuous_const))).add
    (continuous_const.mul hm)).sub continuous_const).sub continuous_const

def passes (D : Network e k) (c : Check D) : Set (Space e) :=
  {z | trial D (decode z) c.1 ≤ c.2.val}

def closed_test_stmt : Prop :=
  ∀ {e k} (D : Network e k) (c : Check D), IsClosed (passes D c)

theorem closed_test : closed_test_stmt := by
  intro e k D c
  refine isClosed_le ?_ continuous_const
  exact continuous_finset_sum _ fun j _ =>
    fee_continuous j (D.cost j) (c.1.x j*c.1.μ j) (c.1.μ j)

def pass_all_stmt : Prop :=
  ∀ {e k} (D : Network e k), (domain D ∩ ⋂ c, passes D c).Nonempty

theorem pass_all : pass_all_stmt := by
  intro e k D
  refine (compact_domain D).inter_iInter_nonempty (passes D) (closed_test D) ?_
  intro s
  obtain ⟨r,hr,h⟩ := simultaneous D s
  obtain ⟨hd,he⟩ := encode_ok D hr
  refine ⟨encode r,hd,Set.mem_iInter.mpr fun c => Set.mem_iInter.mpr fun hc => ?_⟩
  change trial D (decode (encode r)) c.1 ≤ c.2.val
  rw [he]
  exact h c hc

def exact_slot_stmt : Prop :=
  ∀ {e k} (D : Network e k),
    ∃ r, permitted D r ∧ ∀ A : Test D, trial D r A ≤ 0

theorem exact_slot : exact_slot_stmt := by
  intro e k D
  obtain ⟨z,hz,ht⟩ := pass_all D
  refine ⟨decode z,decode_ok D hz,?_⟩
  intro A
  by_contra! h
  have hx : trial D (decode z) A ≤ trial D (decode z) A/2 :=
    Set.mem_iInter.mp ht (A,⟨_,half_pos h⟩)
  linarith

end

end SuccessPricing

-- Public statement comparisons and dependency reports.
example : SuccessPricing.avg_const_stmt := SuccessPricing.avg_const
#print axioms SuccessPricing.avg_const
example : SuccessPricing.avg_mono_stmt := SuccessPricing.avg_mono
#print axioms SuccessPricing.avg_mono
example : SuccessPricing.avg_nn_stmt := SuccessPricing.avg_nn
#print axioms SuccessPricing.avg_nn
example : SuccessPricing.avg_sub_stmt := SuccessPricing.avg_sub
#print axioms SuccessPricing.avg_sub
example : SuccessPricing.avg_scale_stmt := SuccessPricing.avg_scale
#print axioms SuccessPricing.avg_scale
example : SuccessPricing.avg_swap_stmt := SuccessPricing.avg_swap
#print axioms SuccessPricing.avg_swap
example : SuccessPricing.avg_unit_stmt := SuccessPricing.avg_unit
#print axioms SuccessPricing.avg_unit
example : SuccessPricing.unit_mul_stmt := SuccessPricing.unit_mul
#print axioms SuccessPricing.unit_mul
example : SuccessPricing.unit_flip_stmt := SuccessPricing.unit_flip
#print axioms SuccessPricing.unit_flip
example : SuccessPricing.mass_unit_stmt := SuccessPricing.mass_unit
#print axioms SuccessPricing.mass_unit
example : SuccessPricing.alloc_unit_stmt := SuccessPricing.alloc_unit
#print axioms SuccessPricing.alloc_unit
example : SuccessPricing.freq_unit_stmt := SuccessPricing.freq_unit
#print axioms SuccessPricing.freq_unit
example : SuccessPricing.value_unit_stmt := SuccessPricing.value_unit
#print axioms SuccessPricing.value_unit
example : SuccessPricing.missing_bounds_stmt := SuccessPricing.missing_bounds
#print axioms SuccessPricing.missing_bounds
example : SuccessPricing.hit_bounds_stmt := SuccessPricing.hit_bounds
#print axioms SuccessPricing.hit_bounds
example : SuccessPricing.posterior_stmt := SuccessPricing.posterior
#print axioms SuccessPricing.posterior
example : SuccessPricing.yes_spec_stmt := SuccessPricing.yes_spec
#print axioms SuccessPricing.yes_spec
example : SuccessPricing.no_spec_stmt := SuccessPricing.no_spec
#print axioms SuccessPricing.no_spec
example : SuccessPricing.posterior_mix_stmt := SuccessPricing.posterior_mix
#print axioms SuccessPricing.posterior_mix
example : SuccessPricing.below_alloc_stmt := SuccessPricing.below_alloc
#print axioms SuccessPricing.below_alloc
example : SuccessPricing.moment_square_stmt := SuccessPricing.moment_square
#print axioms SuccessPricing.moment_square
example : SuccessPricing.second_moment_stmt := SuccessPricing.second_moment
#print axioms SuccessPricing.second_moment
example : SuccessPricing.success_moment_stmt := SuccessPricing.success_moment
#print axioms SuccessPricing.success_moment
example : SuccessPricing.variation_stmt := SuccessPricing.variation
#print axioms SuccessPricing.variation
example : SuccessPricing.root_short_stmt := SuccessPricing.root_short
#print axioms SuccessPricing.root_short
example : SuccessPricing.root_square_stmt := SuccessPricing.root_square
#print axioms SuccessPricing.root_square
example : SuccessPricing.variation_law_stmt := SuccessPricing.variation_law
#print axioms SuccessPricing.variation_law
example : SuccessPricing.short_square_stmt := SuccessPricing.short_square
#print axioms SuccessPricing.short_square
example : SuccessPricing.no_value_stmt := SuccessPricing.no_value
#print axioms SuccessPricing.no_value
example : SuccessPricing.info_nn_stmt := SuccessPricing.info_nn
#print axioms SuccessPricing.info_nn
example : SuccessPricing.young_stmt := SuccessPricing.young
#print axioms SuccessPricing.young
example : SuccessPricing.price_bound_stmt := SuccessPricing.price_bound
#print axioms SuccessPricing.price_bound
example : SuccessPricing.tangent_gap_stmt := SuccessPricing.tangent_gap
#print axioms SuccessPricing.tangent_gap
example : SuccessPricing.deviation_nn_stmt := SuccessPricing.deviation_nn
#print axioms SuccessPricing.deviation_nn
example : SuccessPricing.best_stmt := SuccessPricing.best
#print axioms SuccessPricing.best
example : SuccessPricing.movement_avg_stmt := SuccessPricing.movement_avg
#print axioms SuccessPricing.movement_avg
example : SuccessPricing.clipped_movement_stmt := SuccessPricing.clipped_movement
#print axioms SuccessPricing.clipped_movement
example : SuccessPricing.positive_params_stmt := SuccessPricing.positive_params
#print axioms SuccessPricing.positive_params
example : SuccessPricing.root_price_stmt := SuccessPricing.root_price
#print axioms SuccessPricing.root_price
example : SuccessPricing.cap_price_stmt := SuccessPricing.cap_price
#print axioms SuccessPricing.cap_price
example : SuccessPricing.avg_add_stmt := SuccessPricing.avg_add
#print axioms SuccessPricing.avg_add
example : SuccessPricing.avg_div_stmt := SuccessPricing.avg_div
#print axioms SuccessPricing.avg_div
example : SuccessPricing.avg_fee_stmt := SuccessPricing.avg_fee
#print axioms SuccessPricing.avg_fee
example : SuccessPricing.price_edge_stmt := SuccessPricing.price_edge
#print axioms SuccessPricing.price_edge
example : SuccessPricing.prior_capacity_stmt := SuccessPricing.prior_capacity
#print axioms SuccessPricing.prior_capacity
example : SuccessPricing.bayes_response_stmt := SuccessPricing.bayes_response
#print axioms SuccessPricing.bayes_response
example : SuccessPricing.weighted_response_stmt := SuccessPricing.weighted_response
#print axioms SuccessPricing.weighted_response
example : SuccessPricing.tangent_bounds_stmt := SuccessPricing.tangent_bounds
#print axioms SuccessPricing.tangent_bounds
example : SuccessPricing.movement_bounds_stmt := SuccessPricing.movement_bounds
#print axioms SuccessPricing.movement_bounds
example : SuccessPricing.fee_bound_stmt := SuccessPricing.fee_bound
#print axioms SuccessPricing.fee_bound
example : SuccessPricing.pay_bound_stmt := SuccessPricing.pay_bound
#print axioms SuccessPricing.pay_bound
example : SuccessPricing.square_budget_stmt := SuccessPricing.square_budget
#print axioms SuccessPricing.square_budget
example : SuccessPricing.add_step_stmt := SuccessPricing.add_step
#print axioms SuccessPricing.add_step
example : SuccessPricing.next_power_stmt := SuccessPricing.next_power
#print axioms SuccessPricing.next_power
example : SuccessPricing.extend_score_stmt := SuccessPricing.extend_score
#print axioms SuccessPricing.extend_score
example : SuccessPricing.finite_time_stmt := SuccessPricing.finite_time
#print axioms SuccessPricing.finite_time
example : SuccessPricing.score_sq_stmt := SuccessPricing.score_sq
#print axioms SuccessPricing.score_sq
example : SuccessPricing.uniform_slot_stmt := SuccessPricing.uniform_slot
#print axioms SuccessPricing.uniform_slot
example : SuccessPricing.numerical_stmt := SuccessPricing.numerical
#print axioms SuccessPricing.numerical
example : SuccessPricing.example_response_stmt := SuccessPricing.example_response
#print axioms SuccessPricing.example_response
example : SuccessPricing.inactive_cost_stmt := SuccessPricing.inactive_cost
#print axioms SuccessPricing.inactive_cost
example : SuccessPricing.update_required_stmt := SuccessPricing.update_required
#print axioms SuccessPricing.update_required
example : SuccessPricing.pool_moment_stmt := SuccessPricing.pool_moment
#print axioms SuccessPricing.pool_moment
example : SuccessPricing.supporting_line_stmt := SuccessPricing.supporting_line
#print axioms SuccessPricing.supporting_line
example : SuccessPricing.pool_jensen_stmt := SuccessPricing.pool_jensen
#print axioms SuccessPricing.pool_jensen
example : SuccessPricing.collapse_allowed_stmt := SuccessPricing.collapse_allowed
#print axioms SuccessPricing.collapse_allowed
example : SuccessPricing.movement_split_stmt := SuccessPricing.movement_split
#print axioms SuccessPricing.movement_split
example : SuccessPricing.collapse_movement_stmt := SuccessPricing.collapse_movement
#print axioms SuccessPricing.collapse_movement
example : SuccessPricing.collapse_fee_stmt := SuccessPricing.collapse_fee
#print axioms SuccessPricing.collapse_fee
example : SuccessPricing.combine_legal_stmt := SuccessPricing.combine_legal
#print axioms SuccessPricing.combine_legal
example : SuccessPricing.combine_pay_stmt := SuccessPricing.combine_pay
#print axioms SuccessPricing.combine_pay
example : SuccessPricing.average_range_stmt := SuccessPricing.average_range
#print axioms SuccessPricing.average_range
example : SuccessPricing.finite_slot_stmt := SuccessPricing.finite_slot
#print axioms SuccessPricing.finite_slot
example : SuccessPricing.wait_permitted_stmt := SuccessPricing.wait_permitted
#print axioms SuccessPricing.wait_permitted
example : SuccessPricing.simultaneous_stmt := SuccessPricing.simultaneous
#print axioms SuccessPricing.simultaneous
example : SuccessPricing.encode_ok_stmt := SuccessPricing.encode_ok
#print axioms SuccessPricing.encode_ok
example : SuccessPricing.decode_ok_stmt := SuccessPricing.decode_ok
#print axioms SuccessPricing.decode_ok
example : SuccessPricing.compact_domain_stmt := SuccessPricing.compact_domain
#print axioms SuccessPricing.compact_domain
example : SuccessPricing.tangent_continuous_stmt := SuccessPricing.tangent_continuous
#print axioms SuccessPricing.tangent_continuous
example : SuccessPricing.fee_continuous_stmt := SuccessPricing.fee_continuous
#print axioms SuccessPricing.fee_continuous
example : SuccessPricing.closed_test_stmt := SuccessPricing.closed_test
#print axioms SuccessPricing.closed_test
example : SuccessPricing.pass_all_stmt := SuccessPricing.pass_all
#print axioms SuccessPricing.pass_all
example : SuccessPricing.exact_slot_stmt := SuccessPricing.exact_slot
#print axioms SuccessPricing.exact_slot

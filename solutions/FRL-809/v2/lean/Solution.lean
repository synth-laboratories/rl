import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push
import Mathlib.Tactic.GCongr

/-!
# Exact conic projections on a finite history tree

The time index i here is the paper's r minus its terminal value r₀.
It increases toward the initial state. The previous iterate has time i+1.
The recursion constructs one pair of scalar coordinates and one latest
label component before the order of the tasks is chosen.
-/

open Finset Filter Topology
open scoped RealInnerProductSpace BigOperators

namespace ConicHistories
noncomputable section

structure Clock where
  N : ℝ
  start : ℝ
  npos : 0 < N
  spos : 0 ≤ start
  cap : ℕ
  horizon : start + cap ≤ N

def age (c : Clock) (i : ℕ) := (c.start + i)/c.N
def height (c : Clock) (i : ℕ) := age c i + (age c i)^2/2
def slope (c : Clock) (i : ℕ) := 1 + (c.start + i + 1/2)/c.N

def height_step_stmt : Prop :=
  ∀ (c : Clock) (i : ℕ), (height c (i+1) - height c i)*c.N = slope c i

theorem height_step : height_step_stmt := by
  intro c i
  unfold height age slope
  have h := c.npos
  push_cast
  field_simp
  ring

def slope_floor_stmt : Prop := ∀ (c : Clock) (i : ℕ), 1 ≤ slope c i

theorem slope_floor : slope_floor_stmt := by
  intro c i
  unfold slope
  have h := c.spos
  have hn := c.npos
  exact le_add_of_nonneg_right (by positivity)

def slope_range_stmt : Prop :=
  ∀ (c : Clock) (i : ℕ), i < c.cap →
    1 ≤ slope c i ∧ slope c i ≤ 2 ∧ 0 ≤ height c i ∧ height c i ≤ 3/2

theorem slope_range : slope_range_stmt := by
  intro c i hi
  have hc : (i:ℝ)+1 ≤ (c.cap:ℝ) := by exact_mod_cast hi
  have hs := c.spos
  have hn := c.npos
  have ha : 0 ≤ age c i := by unfold age; positivity
  have hb : age c i ≤ 1 := (div_le_one hn).mpr (by linarith only [c.horizon, hc])
  refine ⟨slope_floor c i, ?_, ?_, ?_⟩
  · unfold slope
    have h : (c.start + i + 1/2)/c.N ≤ 1 :=
      (div_le_one hn).mpr (by linarith only [c.horizon, hc])
    linarith only [h]
  · unfold height; positivity
  · unfold height; nlinarith only [ha, hb]

-- b is the self product of the prescribed background step and state.
structure Parameters where
  c : Clock
  b : ℕ → ℝ
  first : ℝ
  buffer : ℝ
  first_pos : 0 < first
  buffer_pos : 0 < buffer
  room : ∀ i < c.cap, b i + 4 ≤ first^2

structure Accumulator where
  v : ℝ
  sq : ℝ

def shift (p : Parameters) (i : ℕ) (a : Accumulator) : ℝ :=
  (a.sq - p.b i - slope p.c i * height p.c i) / a.v

def sequence (p : Parameters) : ℕ → Accumulator
  | 0 => ⟨p.buffer, p.first^2⟩
  | i+1 =>
    let a := sequence p i
    let e := shift p i a
    let d := slope p.c i
    let n := p.c.N
    ⟨a.v + e/n, a.sq + 2/n*(d^2+e^2+d/(2*n))⟩

def drift (p : Parameters) (i : ℕ) := (sequence p i).v
def eta (p : Parameters) (i : ℕ) := shift p i (sequence p i)
def amp (p : Parameters) (i : ℕ) := Real.sqrt (sequence p i).sq

def drift_step_stmt : Prop :=
  ∀ (p : Parameters) (i : ℕ),
    drift p (i+1) = drift p i + eta p i / p.c.N

theorem drift_step : drift_step_stmt := by
  intro p i
  rfl

lemma sq_step (p : Parameters) (i : ℕ) :
    (sequence p (i+1)).sq = (sequence p i).sq + 2/p.c.N *
    ((slope p.c i)^2 + (eta p i)^2 + slope p.c i/(2*p.c.N)) := rfl

def tag_floor_stmt : Prop :=
  ∀ (p : Parameters) (i : ℕ), p.first^2 ≤ (sequence p i).sq

theorem tag_floor : tag_floor_stmt := by
  intro p i
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    have hd : 0 < slope p.c i := lt_of_lt_of_le zero_lt_one (slope_floor _ _)
    have hn := p.c.npos
    rw [sq_step]
    exact ih.trans (le_add_of_nonneg_right (by positivity))

def tag_square_stmt : Prop :=
  ∀ (p : Parameters) (i : ℕ), amp p i ^ 2 = (sequence p i).sq

theorem tag_square : tag_square_stmt := by
  intro p i
  exact Real.sq_sqrt ((sq_nonneg p.first).trans (tag_floor p i))

def tag_floor_root_stmt : Prop := ∀ (p : Parameters) (i : ℕ), p.first ≤ amp p i

theorem tag_floor_root : tag_floor_root_stmt := by
  intro p i
  have h : 0 ≤ amp p i := Real.sqrt_nonneg _
  nlinarith only [h, p.first_pos, tag_square p i, tag_floor p i]

def tag_step_stmt : Prop :=
  ∀ (p : Parameters) (i : ℕ),
    (amp p (i+1)^2-amp p i^2)*p.c.N =
      2*(slope p.c i^2 + eta p i^2 + slope p.c i/(2*p.c.N))

theorem tag_step : tag_step_stmt := by
  intro p i
  rw [tag_square, tag_square, sq_step]
  have h := p.c.npos
  field_simp
  ring

lemma numerator_pos (p : Parameters) (i : ℕ) (hi : i < p.c.cap) :
    1 ≤ (sequence p i).sq - p.b i - slope p.c i * height p.c i := by
  obtain ⟨_,hu,hl,hv⟩ := slope_range p.c i hi
  nlinarith only [mul_le_mul_of_nonneg_right hu hl, hv, tag_floor p i, p.room i hi]

def buffer_floor_stmt : Prop :=
  ∀ (p : Parameters) (i : ℕ), i ≤ p.c.cap → p.buffer ≤ drift p i

theorem buffer_floor : buffer_floor_stmt := by
  intro p i
  induction i with
  | zero => exact fun _ => le_rfl
  | succ i ih =>
    intro hi
    have ho := ih (Nat.le_of_succ_le hi)
    have hn : 0 < eta p i :=
      div_pos (zero_lt_one.trans_le (numerator_pos p i hi)) (p.buffer_pos.trans_le ho)
    rw [drift_step]
    exact ho.trans (le_add_of_nonneg_right (div_pos hn p.c.npos).le)

def shift_equation_stmt : Prop :=
  ∀ (p : Parameters) (i : ℕ), i < p.c.cap →
    0 < eta p i ∧ p.b i + slope p.c i*height p.c i + eta p i*drift p i - amp p i^2 = 0

theorem shift_equation : shift_equation_stmt := by
  intro p i hi
  have hv := p.buffer_pos.trans_le (buffer_floor p i hi.le)
  have he : eta p i = ((sequence p i).sq - p.b i - slope p.c i*height p.c i)/drift p i := rfl
  rw [he, div_mul_cancel₀ _ hv.ne', tag_square]
  exact ⟨div_pos (zero_lt_one.trans_le (numerator_pos p i hi)) hv, by ring⟩

/-! Control the inner product for two histories ending in a common
label. The oriented correction below handles both directions in time. -/

def stepCross (p : Parameters) (r i : ℕ) :=
  (eta p r - eta p i) * eta p i / p.c.N

def residual (p : Parameters) (r s : ℕ) :=
  ∑ i ∈ Finset.Ico (min r s) (max r s), |stepCross p r i|

def tagCost (p : Parameters) (r s : ℕ) := (amp p s - amp p r)^2 / 2

def comparison (p : Parameters) (r s : ℕ) :=
  slope p.c r * (height p.c s - height p.c r) + eta p r * (drift p s - drift p r) -
    amp p r * (amp p s - amp p r)

def credit (p : Parameters) (r s : ℕ) :=
  ((s:ℝ) - (r:ℝ))^2/(2*p.c.N^2)

def compensated (p : Parameters) (r s : ℕ) :=
  comparison p r s + credit p r s - tagCost p r s

def offset_step_stmt : Prop :=
  ∀ (p : Parameters) (r i : ℕ),
    compensated p r (i+1) - compensated p r i =
      (slope p.c i - 1) * ((r:ℝ)-i-1/2)/p.c.N^2 + stepCross p r i

theorem offset_step : offset_step_stmt := by
  intro p r i
  have hn := p.c.npos
  have dh : height p.c (i+1) = height p.c i + slope p.c i / p.c.N := by
    rw [← sub_eq_iff_eq_add', eq_div_iff hn.ne', height_step]
  have da : amp p (i+1)^2 = amp p i^2 +
      2*(slope p.c i^2+eta p i^2+slope p.c i/(2*p.c.N))/p.c.N := by
    rw [← sub_eq_iff_eq_add', eq_div_iff hn.ne', tag_step]
  have ds : slope p.c r = slope p.c i + ((r:ℝ)-i)/p.c.N := by
    unfold slope
    ring
  unfold compensated comparison credit tagCost stepCross
  rw [dh, drift_step, ds, Nat.cast_succ]
  linear_combination (norm := (field_simp; ring)) -da/2

def offset_backward_stmt : Prop :=
  ∀ (p : Parameters) (r s : ℕ), r ≤ s → compensated p r s ≤ residual p r s

theorem offset_backward : offset_backward_stmt := by
  intro p r s h
  have hs : ∀ i ∈ Finset.Ico r s, compensated p r (i+1) - compensated p r i ≤
      |stepCross p r i| := by
    intro i hi
    rw [offset_step]
    have hir : (r:ℝ) ≤ i := by exact_mod_cast (Finset.mem_Ico.mp hi).1
    have he := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (slope_floor p.c i))
      (show (r:ℝ)-i-1/2 ≤ 0 by linarith)
    exact (add_le_of_nonpos_left (div_nonpos_of_nonpos_of_nonneg he
      (sq_nonneg p.c.N))).trans (le_abs_self _)
  have hsum := Finset.sum_le_sum hs
  rw [Finset.sum_Ico_sub _ h] at hsum
  have hs0 : compensated p r r = 0 := by
    simp [compensated, comparison, credit, tagCost]
  rw [hs0, sub_zero] at hsum
  simpa only [residual, min_eq_left h, max_eq_right h] using hsum

def offset_forward_stmt : Prop :=
  ∀ (p : Parameters) (r s : ℕ), s ≤ r → compensated p r s ≤ residual p r s

theorem offset_forward : offset_forward_stmt := by
  intro p r s h
  have hs : ∀ i ∈ Finset.Ico s r, -|stepCross p r i| ≤
      compensated p r (i+1) - compensated p r i := by
    intro i hi
    rw [offset_step]
    have hir : (i:ℝ)+1 ≤ r := by exact_mod_cast (Finset.mem_Ico.mp hi).2
    have he := mul_nonneg (sub_nonneg.mpr (slope_floor p.c i))
      (show 0 ≤ (r:ℝ)-i-1/2 by linarith)
    exact (neg_abs_le _).trans (le_add_of_nonneg_left (div_nonneg he (sq_nonneg p.c.N)))
  have hsum := Finset.sum_le_sum hs
  rw [Finset.sum_Ico_sub _ h, Finset.sum_neg_distrib] at hsum
  have hs0 : compensated p r r = 0 := by
    simp [compensated, comparison, credit, tagCost]
  rw [hs0, zero_sub, neg_le_neg_iff] at hsum
  simpa only [residual, min_eq_right h, max_eq_left h] using hsum

def both_directions_stmt : Prop :=
  ∀ (p : Parameters) (r s : ℕ),
    comparison p r s ≤ residual p r s + tagCost p r s - credit p r s

theorem both_directions : both_directions_stmt := by
  intro p r s
  have hs : compensated p r s ≤ residual p r s := by
    rcases le_total r s with h|h
    · exact offset_backward p r s h
    · exact offset_forward p r s h
  unfold compensated at hs
  linarith only [hs]

def strict_credit_stmt : Prop :=
  ∀ (p : Parameters) (r s : ℕ), r ≠ s → 0 < credit p r s

theorem strict_credit : strict_credit_stmt := by
  intro p r s h
  have ht : (s:ℝ) ≠ r := by exact_mod_cast Ne.symm h
  exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ht))
    (mul_pos (by norm_num) (sq_pos_of_pos p.c.npos))

def no_offset_at_tie_stmt : Prop :=
  ∀ (p : Parameters) (r : ℕ), comparison p r r = 0 ∧ residual p r r = 0 ∧
    tagCost p r r = 0 ∧ credit p r r = 0

theorem no_offset_at_tie : no_offset_at_tie_stmt := by
  intro p r
  simp [comparison, residual, tagCost, credit]

/-! Work in an actual finite-dimensional Euclidean direct sum. -/
section Geometry

abbrev Vec (I : Type) := EuclideanSpace ℝ I
abbrev Extra (I J : Type) := I ⊕ (Fin 2 ⊕ J)

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

def extend (x : Vec I) (u v a : ℝ) (j : J) : Vec (Extra I J) :=
  WithLp.toLp 2 (Sum.elim (fun i => x i)
    (Sum.elim (fun i : Fin 2 => if i = 0 then u else v)
       (fun k => if k = j then a else 0)))

def extend_inner_stmt : Prop :=
  ∀ (B L : Type) [Fintype B] [Fintype L] [DecidableEq L]
    (x y : Vec B) (u v a h t b : ℝ) (j k : L),
    ⟪extend x u v a j,extend y h t b k⟫ =
      ⟪x,y⟫ + u*h + v*t + (if j = k then a*b else 0)

theorem extend_inner : extend_inner_stmt := by
  intro B L _ _ _ x y u v a h t b j k
  have ht : (∑ i : L, (if i = k then b else 0) * (if i = j then a else 0)) =
      if j = k then a*b else 0 := by
    rw [Finset.sum_eq_single j]
    · simp only [ite_true]
      split <;> ring
    · intro i _ hi
      simp [hi]
    · simp
  rw [PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fin.sum_univ_two, PiLp.inner_apply x y]
  simp only [extend, PiLp.toLp_apply, Sum.elim_inl, Sum.elim_inr,
    RCLike.inner_apply, conj_trivial, ht]
  norm_num
  ring

def lifted (p : Parameters) (z : Vec I) (j : J) (r : ℕ) : Vec (Extra I J) :=
  extend z (Real.sqrt p.c.N * height p.c r) (Real.sqrt p.c.N * drift p r) (amp p r) j

def lifted_inner_stmt : Prop :=
  ∀ (B L : Type) [Fintype B] [Fintype L] [DecidableEq L]
    (p : Parameters) (x y : Vec B) (j k : L) (r s : ℕ),
    ⟪lifted p x j r,lifted p y k s⟫ = ⟪x,y⟫ +
      p.c.N * (height p.c r * height p.c s + drift p r * drift p s) +
      (if j = k then amp p r * amp p s else 0)

theorem lifted_inner : lifted_inner_stmt := by
  intro B L _ _ _ p x y j k r s
  unfold lifted
  rw [extend_inner B L]
  have hn := Real.sq_sqrt p.c.npos.le
  linear_combination (height p.c r * height p.c s + drift p r * drift p s) * hn

def lifted_size_stmt : Prop :=
  ∀ (B L : Type) [Fintype B] [Fintype L] [DecidableEq L]
    (p : Parameters) (x : Vec B) (j : L) (r : ℕ),
    ‖lifted p x j r‖^2 = ‖x‖^2 +
      p.c.N * (height p.c r ^2 + drift p r ^2) + amp p r ^2

theorem lifted_size : lifted_size_stmt := by
  intro B L _ _ _ p x j r
  rw [← real_inner_self_eq_norm_sq, lifted_inner B L, if_pos rfl, real_inner_self_eq_norm_sq]
  ring

def jump (p : Parameters) (x₀ x : Vec I) (j₀ j : J) (r : ℕ) :=
  lifted p x₀ j₀ (r+1) - lifted p x j r

def jump_cross_stmt : Prop :=
  ∀ (B L : Type) [Fintype B] [Fintype L] [DecidableEq L]
    (p : Parameters) (x₀ x y : Vec B) (j₀ j k : L) (r s : ℕ),
    ⟪jump p x₀ x j₀ j r,lifted p y k s⟫ =
      ⟪x₀-x,y⟫ + slope p.c r * height p.c s + eta p r * drift p s +
        (if j₀ = k then amp p (r+1) * amp p s else 0) -
        (if j = k then amp p r * amp p s else 0)

theorem jump_cross : jump_cross_stmt := by
  intro B L _ _ _ p x₀ x y j₀ j k r s
  have hn : (drift p (r+1) - drift p r)*p.c.N = eta p r := by
    rw [drift_step, add_sub_cancel_left, div_mul_cancel₀ _ p.c.npos.ne']
  unfold jump
  rw [inner_sub_left,lifted_inner B L,lifted_inner B L,inner_sub_left]
  linear_combination height p.c s * (height_step p.c r) + drift p s * hn

def exact_self_stmt : Prop :=
  ∀ (B L : Type) [Fintype B] [Fintype L] [DecidableEq L]
    (p : Parameters) (x₀ x : Vec B) (j₀ j : L) (r : ℕ),
    r < p.c.cap → j₀ ≠ j → ⟪x₀-x,x⟫ = p.b r →
    ⟪jump p x₀ x j₀ j r,lifted p x j r⟫ = 0

theorem exact_self : exact_self_stmt := by
  intro B L _ _ _ p x₀ x j₀ j r hr hj hx
  rw [jump_cross B L, if_neg hj, if_pos rfl, hx, add_zero, ← sq]
  exact (shift_equation p r hr).2

def same_label_stmt : Prop :=
  ∀ (B L : Type) [Fintype B] [Fintype L] [DecidableEq L]
    (p : Parameters) (x₀ x y : Vec B) (j₀ j : L) (r s : ℕ), j₀ ≠ j →
    ⟪jump p x₀ x j₀ j r,lifted p y j s - lifted p x j r⟫ =
        ⟪x₀-x,y-x⟫ + comparison p r s

theorem same_label : same_label_stmt := by
  intro B L _ _ _ p x₀ x y j₀ j r s hj
  rw [inner_sub_right, jump_cross B L, jump_cross B L, inner_sub_right]
  simp only [if_neg hj, if_true, comparison]
  ring

def different_label_stmt : Prop :=
  ∀ (B L : Type) [Fintype B] [Fintype L] [DecidableEq L]
    (p : Parameters) (x₀ x y : Vec B) (j₀ j k : L) (r : ℕ),
    j₀ ≠ j → j ≠ k →
    ⟪x₀-x,y-x⟫ + amp p r ^2 ≤
      ⟪jump p x₀ x j₀ j r,lifted p y k r - lifted p x j r⟫

theorem different_label : different_label_stmt := by
  intro B L _ _ _ p x₀ x y j₀ j k r hj hk
  have hn := p.first_pos.trans_le (tag_floor_root p r)
  have hn' := p.first_pos.trans_le (tag_floor_root p (r+1))
  have hv : 0 ≤ if j₀ = k then amp p (r+1) * amp p r else 0 := by
    split
    · exact (mul_pos hn' hn).le
    · exact le_rfl
  rw [inner_sub_right, inner_sub_right, jump_cross B L, jump_cross B L,
    if_neg hk, if_neg hj, if_pos rfl]
  linarith only [hv]

def jump_size_stmt : Prop :=
  ∀ (B L : Type) [Fintype B] [Fintype L] [DecidableEq L]
    (p : Parameters) (x₀ x : Vec B) (j₀ j : L) (r : ℕ), j₀ ≠ j →
    ‖jump p x₀ x j₀ j r‖^2 = ‖x₀-x‖^2 + (slope p.c r^2 + eta p r^2)/p.c.N +
      amp p r^2 + amp p (r+1)^2

theorem jump_size : jump_size_stmt := by
  intro B L _ _ _ p x₀ x j₀ j r hj
  have hn := p.c.npos
  have d : height p.c (r+1) = height p.c r + slope p.c r/p.c.N := by
    rw [← sub_eq_iff_eq_add', eq_div_iff hn.ne', height_step]
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq (x₀-x)]
  unfold jump
  simp only [inner_sub_left,inner_sub_right,lifted_inner B L,if_true,if_neg hj,
    if_neg (Ne.symm hj),d,drift_step p r]
  field_simp
  ring

end Geometry

/-! Finite intersections of closed homogeneous halfspaces, with
distance minimization checked directly against every competitor. -/
section Planes

variable {B W J : Type} [Fintype B]

def planes (g : W → Vec B) (last : W → J) (j : J) : Set (Vec B) :=
  {z | ∀ w, last w = j → ⟪g w,z⟫ ≤ 0}

def homogeneous_stmt : Prop :=
  ∀ (B W J : Type) [Fintype B] (g : W → Vec B) (last : W → J) (j : J),
    0 ∈ planes g last j ∧
      ∀ x ∈ planes g last j, ∀ y ∈ planes g last j, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
        a • x + b • y ∈ planes g last j

theorem homogeneous : homogeneous_stmt := by
  intro B W J _ g last j
  constructor
  · intro w _
    rw [inner_zero_right]
  · intro x hx y hy a b ha hb w hw
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hx w hw))
      (mul_nonpos_of_nonneg_of_nonpos hb (hy w hw))

def closed_planes_stmt : Prop :=
  ∀ (B W J : Type) [Fintype B] (g : W → Vec B) (last : W → J) (j : J),
    IsClosed (planes g last j)

theorem closed_planes : closed_planes_stmt := by
  intro B W J _ g last j
  have he : planes g last j =
      ⋂ w : W, ⋂ _ : last w = j, {z | ⟪g w,z⟫ ≤ 0} := by
    ext x
    simp only [planes, Set.mem_setOf_eq, Set.mem_iInter]
  rw [he]
  apply isClosed_iInter
  intro w
  apply isClosed_iInter
  intro _
  exact isClosed_le (continuous_const.inner continuous_id) continuous_const

def convex_planes_stmt : Prop :=
  ∀ (B W J : Type) [Fintype B] (g : W → Vec B) (last : W → J) (j : J),
    Convex ℝ (planes g last j)

theorem convex_planes : convex_planes_stmt := by
  intro B W J _ g last j x hx y hy a b ha hb _
  exact (homogeneous B W J g last j).2 x hx y hy a b ha hb

def nearest (C : Set (Vec B)) (x y : Vec B) : Prop :=
  y ∈ C ∧ ∀ z ∈ C, ‖x-y‖ ≤ ‖x-z‖ ∧ (‖x-y‖ = ‖x-z‖ → y = z)

def min_distance_stmt : Prop :=
  ∀ (B : Type) [Fintype B] (C : Set (Vec B)) (x y : Vec B),
    y ∈ C → (∀ z ∈ C, ⟪x-y,z-y⟫ ≤ 0) → nearest C x y

theorem min_distance : min_distance_stmt := by
  intro B _ C x y hy hv
  refine ⟨hy, ?_⟩
  intro z hz
  have he : ‖x-z‖^2 = ‖x-y‖^2 - 2*⟪x-y,z-y⟫ + ‖z-y‖^2 := by
    rw [← norm_sub_sq_real, sub_sub_sub_cancel_right]
  constructor
  · nlinarith only [he, hv z hz, sq_nonneg ‖z-y‖, norm_nonneg (x-z)]
  · intro ht
    have h : ‖z-y‖ = 0 := by
      rw [ht] at he
      nlinarith only [he, hv z hz, norm_nonneg (z-y)]
    exact (sub_eq_zero.mp (norm_eq_zero.mp h)).symm

def scaled_projection_stmt : Prop :=
  ∀ (B W J : Type) [Fintype B] (g : W → Vec B) (last : W → J) (w : W)
    (x y : Vec B) (t : ℝ), 0 ≤ t → g w = x-y →
    ⟪g w,y⟫ = 0 → y ∈ planes g last (last w) →
    nearest (planes g last (last w)) (t • x) (t • y)

theorem scaled_projection : scaled_projection_stmt := by
  intro B W J _ g last w x y t ht hg he hy
  apply min_distance
  · intro v hv
    rw [real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos ht (hy v hv)
  · intro z hz
    rw [← smul_sub, ← hg, real_inner_smul_left, inner_sub_right,
      real_inner_smul_right, he, mul_zero, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos ht (hz w rfl)

def violated_plane_stmt : Prop :=
  ∀ (B W J : Type) [Fintype B] (g : W → Vec B) (last : W → J) (w : W)
    (y : Vec B) (t b : ℝ), 0 ≤ t → b ≤ ⟪g w,y⟫ →
    ∀ z ∈ planes g last (last w), t*b ≤ ‖g w‖ * ‖t • y-z‖

theorem violated_plane : violated_plane_stmt := by
  intro B W J _ g last w y t b ht hb z hz
  have hc := real_inner_le_norm (g w) (t • y-z)
  rw [inner_sub_right, real_inner_smul_right] at hc
  linarith only [hc,hz w rfl,mul_le_mul_of_nonneg_left hb ht]

end Planes

/-! A node is either the root or the endpoint of a history. Each edge
specifies the node one step earlier, its endpoint, and the last-task label
of each node. No inner product of lifted states is part of these data. -/
section Branches

structure Display (I J V W : Type) [Fintype I] where
  p : Parameters
  z : V → Vec I
  label : V → J
  time : V → ℕ
  src : W → V
  dst : W → V
  earlier : ∀ w, time (src w) = time (dst w) + 1
  changed : ∀ w, label (src w) ≠ label (dst w)
  valid : ∀ w, time (dst w) < p.c.cap
  self : ∀ w, ⟪z (src w)-z (dst w),z (dst w)⟫ = p.b (time (dst w))

variable {I J V W : Type} [Fintype I] [Fintype J] [DecidableEq J]
variable (D : Display I J V W)

def lastTask (w : W) := D.label (D.dst w)
def remaining (w : W) := D.time (D.dst w)
def state (v : V) := lifted D.p (D.z v) (D.label v) (D.time v)
def normal (w : W) := state D (D.src w) - state D (D.dst w)
def face (j : J) := planes (normal D) (lastTask D) j
def distanceGain (w v : W) :=
  ⟪D.z (D.src w)-D.z (D.dst w),D.z (D.dst v)-D.z (D.dst w)⟫

lemma normal_jump (w : W) :
    normal D w = jump D.p (D.z (D.src w)) (D.z (D.dst w))
      (D.label (D.src w)) (lastTask D w) (remaining D w) := by
  unfold normal state
  rw [D.earlier]
  rfl

def contact_stmt : Prop :=
  ∀ (I J V W : Type) [Fintype I] [Fintype J] [DecidableEq J]
    (D : Display I J V W) (w : W), ⟪normal D w,state D (D.dst w)⟫ = 0

theorem contact : contact_stmt := by
  intro I J V W _ _ _ D w
  rw [normal_jump]
  exact exact_self I J D.p _ _ _ _ _ (D.valid w) (D.changed w) (D.self w)

def shared_task_stmt : Prop :=
  ∀ (I J V W : Type) [Fintype I] [Fintype J] [DecidableEq J]
    (D : Display I J V W) (w v : W), lastTask D w = lastTask D v →
    ⟪normal D w,state D (D.dst v)⟫ =
      distanceGain D w v + comparison D.p (remaining D w) (remaining D v)

theorem shared_task : shared_task_stmt := by
  intro I J V W _ _ _ D w v ht
  have hh : state D (D.dst v) =
      lifted D.p (D.z (D.dst v)) (lastTask D w) (remaining D v) := by
    rw [ht]; rfl
  rw [← sub_zero ⟪normal D w,state D (D.dst v)⟫, ← contact I J V W D w,
      ← inner_sub_right, hh, normal_jump]
  exact same_label I J D.p _ _ _ _ _ _ _ (D.changed w)

def crossed_task_stmt : Prop :=
  ∀ (I J V W : Type) [Fintype I] [Fintype J] [DecidableEq J]
    (D : Display I J V W) (w v : W), lastTask D w ≠ lastTask D v →
    remaining D w = remaining D v →
    distanceGain D w v + amp D.p (remaining D w)^2 ≤ ⟪normal D w,state D (D.dst v)⟫

theorem crossed_task : crossed_task_stmt := by
  intro I J V W _ _ _ D w v ht hr
  have hh : state D (D.dst v) =
      lifted D.p (D.z (D.dst v)) (lastTask D v) (remaining D w) := by
    rw [hr]; rfl
  rw [← sub_zero ⟪normal D w,state D (D.dst v)⟫, ← contact I J V W D w,
      ← inner_sub_right, hh, normal_jump]
  exact different_label I J D.p _ _ _ _ _ _ _ (D.changed w) ht

-- The estimates for the original coordinates and the two scalar errors
-- can be verified separately. Gap can be zero at ties.
structure Estimates (gap : ℕ → ℕ → ℝ) : Prop where
  background : ∀ w v, lastTask D w = lastTask D v →
    distanceGain D w v ≤ -gap (remaining D w) (remaining D v)
  noise : ∀ r < D.p.c.cap, ∀ s < D.p.c.cap,
    residual D.p r s ≤ credit D.p r s / 2 + gap r s / 2
  tags : ∀ r < D.p.c.cap, ∀ s < D.p.c.cap,
    tagCost D.p r s ≤ credit D.p r s / 2 + gap r s / 2

def contains_node_stmt : Prop :=
  ∀ (I J V W : Type) [Fintype I] [Fintype J] [DecidableEq J]
    (D : Display I J V W) (gap : ℕ → ℕ → ℝ), Estimates D gap →
    ∀ v : W, state D (D.dst v) ∈ face D (lastTask D v)

theorem contains_node : contains_node_stmt := by
  intro I J V W _ _ _ D gap h v w hw
  rw [shared_task I J V W D w v hw]
  have hw' : remaining D w < D.p.c.cap := D.valid w
  have hv' : remaining D v < D.p.c.cap := D.valid v
  linarith only [both_directions D.p (remaining D w) (remaining D v),
    h.background w v hw, h.noise _ hw' _ hv', h.tags _ hw' _ hv']

def projects_stmt : Prop :=
  ∀ (I J V W : Type) [Fintype I] [Fintype J] [DecidableEq J]
    (D : Display I J V W) (gap : ℕ → ℕ → ℝ), Estimates D gap →
    ∀ (t : ℝ), 0 ≤ t → ∀ w : W, nearest (face D (lastTask D w))
      (t • state D (D.src w)) (t • state D (D.dst w))

theorem projects : projects_stmt := by
  intro I J V W _ _ _ D gap h t ht w
  exact scaled_projection (Extra I J) W J (normal D) (lastTask D) w _ _ t ht rfl
    (contact I J V W D w) (contains_node I J V W D gap h w)

end Branches

/-! Quantitative error after normalizing the initial vector. -/
section LastStep

variable {I J V W : Type} [Fintype I] [Fintype J] [DecidableEq J]
variable (D : Display I J V W)

def startSize (o : V) := ‖D.z o‖^2 +
    D.p.c.N * (height D.p.c (D.time o)^2 + drift D.p (D.time o)^2) +
      amp D.p (D.time o)^2

def normalSize (w : W) :=
  let i := remaining D w
  ‖D.z (D.src w)-D.z (D.dst w)‖^2 +
    (slope D.p.c i^2 + eta D.p i^2)/D.p.c.N + amp D.p i^2 + amp D.p (i+1)^2

def start_identity_stmt : Prop :=
  ∀ (I J V W : Type) [Fintype I] [Fintype J] [DecidableEq J]
    (D : Display I J V W) (o : V), ‖state D o‖^2 = startSize D o ∧ 0 < ‖state D o‖

theorem start_identity : start_identity_stmt := by
  intro I J V W _ _ _ D o
  have hn : ‖state D o‖^2 = startSize D o := lifted_size I J _ _ _ _
  have hu : 0 < startSize D o := by
    have hp := D.p.first_pos.trans_le (tag_floor_root D.p (D.time o))
    have hc := D.p.c.npos
    unfold startSize
    positivity
  exact ⟨hn,by nlinarith only [hn,hu,norm_nonneg (state D o)]⟩

def normal_identity_stmt : Prop :=
  ∀ (I J V W : Type) [Fintype I] [Fintype J] [DecidableEq J]
    (D : Display I J V W) (w : W), ‖normal D w‖^2 = normalSize D w

theorem normal_identity : normal_identity_stmt := by
  intro I J V W _ _ _ D w
  rw [normal_jump]
  exact jump_size I J D.p _ _ _ _ _ (D.changed w)

def fromRoot (o v : V) := ‖state D o‖⁻¹ • state D v

def unit_start_stmt : Prop :=
  ∀ (I J V W : Type) [Fintype I] [Fintype J] [DecidableEq J]
    (D : Display I J V W) (o : V), ‖fromRoot D o o‖ = 1

theorem unit_start : unit_start_stmt := by
  intro I J V W _ _ _ D o
  have h := (start_identity I J V W D o).2
  rw [fromRoot, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h), inv_mul_cancel₀ h.ne']

def path_projection_stmt : Prop :=
  ∀ (I J V W : Type) [Fintype I] [Fintype J] [DecidableEq J]
    (D : Display I J V W) (gap : ℕ → ℕ → ℝ), Estimates D gap →
    ∀ o : V, ‖fromRoot D o o‖ = 1 ∧
      ∀ w : W, nearest (face D (lastTask D w)) (fromRoot D o (D.src w))
        (fromRoot D o (D.dst w))

theorem path_projection : path_projection_stmt := by
  intro I J V W _ _ _ D gap h o
  exact ⟨unit_start I J V W D o, projects I J V W D gap h _
    (inv_nonneg.mpr (norm_nonneg (state D o)))⟩

def scaled_error_stmt : Prop :=
  ∀ (I J V W : Type) [Fintype I] [Fintype J] [DecidableEq J]
    (D : Display I J V W) (o : V) (w v : W) (b : ℝ), lastTask D w ≠ lastTask D v →
    remaining D w = remaining D v →
    b ≤ distanceGain D w v + amp D.p (remaining D w)^2 →
    ∀ z ∈ face D (lastTask D w),
      b ≤ ‖state D o‖ * ‖normal D w‖ * ‖fromRoot D o (D.dst v)-z‖

theorem scaled_error : scaled_error_stmt := by
  intro I J V W _ _ _ D o w v b hj hr hb z hz
  have hn := (start_identity I J V W D o).2
  have ht := violated_plane (Extra I J) W J (normal D) (lastTask D) w _ _
    b (inv_pos.mpr hn).le (hb.trans (crossed_task I J V W D w v hj hr)) z hz
  rw [mul_assoc]
  exact (inv_mul_le_iff₀ hn).mp ht

def squared_error_stmt : Prop :=
  ∀ (I J V W : Type) [Fintype I] [Fintype J] [DecidableEq J]
    (D : Display I J V W) (o : V) (w v : W) (b : ℝ), lastTask D w ≠ lastTask D v →
    remaining D w = remaining D v → 0 ≤ b →
    b ≤ distanceGain D w v + amp D.p (remaining D w)^2 →
    ∀ z ∈ face D (lastTask D w),
      b^2 ≤ startSize D o * normalSize D w * ‖fromRoot D o (D.dst v)-z‖^2

theorem squared_error : squared_error_stmt := by
  intro I J V W _ _ _ D o w v b hj hr hb hh z hz
  have hu := pow_le_pow_left₀ hb (scaled_error I J V W D o w v b hj hr hh z hz) 2
  rwa [mul_pow, mul_pow, (start_identity I J V W D o).1, normal_identity I J V W D w] at hu

-- L is the logarithm and N the clock length. Any point of the target
-- cone, including its nearest point, must satisfy this estimate.
def logarithmic_gap_stmt : Prop :=
  ∀ (I J V W : Type) [Fintype I] [Fintype J] [DecidableEq J]
    (D : Display I J V W) (o : V) (w v : W) (L a c : ℝ),
    lastTask D w ≠ lastTask D v → remaining D w = 0 → remaining D v = 0 →
    0 < L → 0 < a → 0 < c →
    startSize D o ≤ c * D.p.c.N →
    normalSize D w ≤ c * L^2 →
    a * L^2 ≤ distanceGain D w v →
    ∀ z ∈ face D (lastTask D w),
      (a/c)^2 * L^2 / D.p.c.N ≤ ‖fromRoot D o (D.dst v)-z‖^2

theorem logarithmic_gap : logarithmic_gap_stmt := by
  intro I J V W _ _ _ D o w v L a c hj hw hv hL ha hc hs hg hd z hz
  have hn := D.p.c.npos
  have hm : 0 ≤ normalSize D w := by
    rw [← normal_identity I J V W D w]
    exact sq_nonneg _
  have h := squared_error I J V W D o w v _ hj (hw.trans hv.symm)
    (mul_nonneg ha.le (sq_nonneg L)) (hd.trans (le_add_of_nonneg_right (sq_nonneg _))) z hz
  have hh := h.trans (mul_le_mul_of_nonneg_right (mul_le_mul hs hg hm
    (mul_pos hc hn).le) (sq_nonneg _))
  rw [div_le_iff₀ hn, div_pow, div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hc)]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hL)
  linarith only [hh]

end LastStep

/-! Independent quadratic result. A finite identity controls every
truncation of the centered waiting-time perturbation. No independent
geometric waiting-time interpretation of the word weights is needed. -/
section Waiting

def ramp (K j : ℕ) : ℝ := ((j+1-K:ℕ):ℝ)

def diffRamp (K j : ℕ) (q : ℝ) := ramp K j - q*ramp K (j+1)

-- j counts the copies of the mean matrix before the next label.
def leftRamp (K j : ℕ) : ℝ := ((j-K:ℕ):ℝ)
def kink (K j : ℕ) : ℝ := if j+1 = K then 1 else 0

def ramp_accounting_stmt : Prop :=
  ∀ (K j : ℕ), 1 ≤ K →
    2*ramp K j-ramp K (j+1) = leftRamp K j - kink K j ∧
    (j:ℝ)+1 ≤ leftRamp K j + (K+1:ℝ)

theorem ramp_accounting : ramp_accounting_stmt := by
  intro K j hK
  unfold ramp leftRamp kink
  by_cases ha : j+1 < K
  · rw [if_neg ha.ne, Nat.sub_eq_zero_of_le ha.le, Nat.sub_eq_zero_of_le ha,
      Nat.sub_eq_zero_of_le (by omega : j ≤ K), Nat.cast_zero]
    have hu : (j:ℝ)+1 < K := by exact_mod_cast ha
    constructor <;> linarith
  by_cases he : j+1 = K
  · subst K
    rw [if_pos rfl, Nat.sub_self, Nat.add_sub_cancel_left,
        Nat.sub_eq_zero_of_le (Nat.le_succ j), Nat.cast_zero, Nat.cast_one, Nat.cast_succ]
    constructor <;> linarith
  have hb : K ≤ j := by omega
  rw [if_neg he, Nat.cast_sub (by omega : K ≤ j+1), Nat.cast_sub (by omega : K ≤ j+1+1),
      Nat.cast_sub hb]
  push_cast
  constructor <;> linarith

def balance (q x y : ℝ) (K j : ℕ) :=
  q^j * ((y+(1-q)*ramp K j*x)^2 + q*(if K ≤ j+1 then 1 else q^(K-(j+1)))*x^2)

def balance_succ_stmt : Prop :=
  ∀ (q x y : ℝ) (K j : ℕ), balance q x y K j - balance q x y K (j+1) =
    (1-q)*q^j*(y+diffRamp K j q*x)^2

theorem balance_succ : balance_succ_stmt := by
  intro q x y K j
  unfold balance diffRamp
  by_cases h : K ≤ j+1
  · have he : ramp K (j+1) = ramp K j+1 := by
      unfold ramp
      rw [Nat.cast_sub (by omega : K ≤ j+1+1), Nat.cast_sub h]
      push_cast
      ring
    rw [if_pos h, if_pos (by omega : K ≤ j+1+1), he, pow_succ]
    ring
  have h1 : ramp K j = 0 := by
    simp only [ramp, Nat.sub_eq_zero_of_le (by omega : j+1 ≤ K), Nat.cast_zero]
  have h2 : ramp K (j+1) = 0 := by
    simp only [ramp, Nat.sub_eq_zero_of_le (by omega : j+1+1 ≤ K), Nat.cast_zero]
  have h3 : (if K ≤ j+1+1 then (1:ℝ) else q^(K-(j+1+1))) = q^(K-(j+1+1)) := by
    split
    · rw [Nat.sub_eq_zero_of_le (by omega : K ≤ j+1+1), pow_zero]
    · rfl
  rw [if_neg h, h3, h1, h2, show K-(j+1) = K-(j+1+1)+1 by omega, pow_succ, pow_succ]
  ring

def singleton_energy_stmt : Prop :=
  ∀ (q x y : ℝ) (K n : ℕ), 0 ≤ q → q ≤ 1 → 1 ≤ K →
    ∑ j ∈ Finset.range n, (1-q)*q^j*(y+diffRamp K j q*x)^2 ≤ y^2 + q^K*x^2

theorem singleton_energy : singleton_energy_stmt := by
  intro q x y K n hq _ hk
  have hn : 0 ≤ balance q x y K n := by
    unfold balance
    split <;> positivity
  have h0 : balance q x y K 0 = y^2 + q^K*x^2 := by
    have he : (if K ≤ 0+1 then (1:ℝ) else q^(K-(0+1))) = q^(K-(0+1)) := by
      split
      · rw [Nat.sub_eq_zero_of_le (by omega : K ≤ 0+1), pow_zero]
      · rfl
    unfold balance ramp
    rw [he, Nat.sub_eq_zero_of_le hk, Nat.cast_zero, pow_zero,
        ← pow_succ', Nat.sub_add_cancel hk]
    ring
  simp_rw [← balance_succ q x y K]
  rw [Finset.sum_range_sub', h0]
  exact sub_le_self _ hn

def cutoff_center_stmt : Prop :=
  ∀ (q : ℝ) (K n : ℕ), 1 ≤ K →
    ∑ j ∈ Finset.range n, (1-q)*q^j*diffRamp K j q =
      -(1-q)*q^n*ramp K n

theorem cutoff_center : cutoff_center_stmt := by
  intro q K n hk
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, ramp, Nat.sub_eq_zero_of_le hk, Nat.cast_zero,
      mul_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    unfold diffRamp
    ring

def cutoff_second_stmt : Prop :=
  ∀ (q : ℝ) (K n : ℕ), 1 ≤ K →
    ∑ j ∈ Finset.range n, (1-q)*q^j*(diffRamp K j q)^2 =
      q^K - balance q 1 0 K n

theorem cutoff_second : cutoff_second_stmt := by
  intro q K n hk
  have h : ∑ j ∈ Finset.range n, (1-q)*q^j*(0+diffRamp K j q*1)^2 =
      balance q 1 0 K 0 - balance q 1 0 K n := by
    simp_rw [← balance_succ q 1 0 K, Finset.sum_range_sub']
  have e : (if K ≤ 0+1 then (1:ℝ) else q^(K-(0+1))) = q^(K-(0+1)) := by
    split
    · rw [Nat.sub_eq_zero_of_le (by omega : K ≤ 0+1), pow_zero]
    · rfl
  have hb : balance q 1 0 K 0 = q^K := by
    unfold balance ramp
    rw [e, Nat.sub_eq_zero_of_le hk, Nat.cast_zero, pow_zero,
        ← pow_succ', Nat.sub_add_cancel hk]
    ring
  simpa only [mul_one,zero_add,hb] using h

end Waiting

/-! Diagonalize only the symmetric mean update. Each label may mix all
coordinates. They need only the defect identity summed over labels. -/
section Operators

def squareSum {I : Type} [Fintype I] (x : I → ℝ) := ∑ i, x i ^ 2

structure Frame (I L : Type) [Fintype I] [Fintype L] where
  m : I → ℝ
  stable : ∀ i, m i ^ 2 ≤ 1
  label : L → (I → ℝ) →ₗ[ℝ] (I → ℝ)
  defect : ∀ x, (∑ v, squareSum (label v x)) = ∑ i, (1-m i^2) * (x i)^2

variable {I L : Type} [Fintype I] [Fintype L]
variable (F : Frame I L)

def beforeLabel (j : ℕ) (x : I → ℝ) := fun i => F.m i ^ j * x i

def block (v : L) (j : ℕ) (x : I → ℝ) := F.label v (beforeLabel F j x)

def change (K : ℕ) (v : L) (j : ℕ) (x : I → ℝ) :=
  ramp K j • block F v j x - ramp K (j+1) • block F v (j+2) x

def coupled (K : ℕ) (v : L) (j : ℕ) (x y : I → ℝ) :=
  block F v j y + change F K v j x

def factor_label_stmt : Prop :=
  ∀ (I L : Type) [Fintype I] [Fintype L] (F : Frame I L)
    (K : ℕ) (v : L) (j : ℕ) (x y : I → ℝ), coupled F K v j x y =
      F.label v (fun i => F.m i ^ j * (y i + diffRamp K j (F.m i ^ 2) * x i))

theorem factor_label : factor_label_stmt := by
  intro I L _ _ F K v j x y
  unfold coupled change block
  rw [← map_smul, ← map_smul, ← map_sub, ← map_add]
  congr 1
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, beforeLabel, diffRamp,
    pow_add]
  ring

def energy_slice_stmt : Prop :=
  ∀ (I L : Type) [Fintype I] [Fintype L] (F : Frame I L)
    (K j : ℕ) (x y : I → ℝ), (∑ v, squareSum (coupled F K v j x y)) =
      ∑ i, (1-F.m i^2)*(F.m i^2)^j*(y i+diffRamp K j (F.m i^2)*x i)^2

theorem energy_slice : energy_slice_stmt := by
  intro I L _ _ F K j x y
  simp_rw [factor_label I L, F.defect]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_pow, ← pow_mul, Nat.mul_comm j 2, pow_mul, mul_assoc]

def block_energy_stmt : Prop :=
  ∀ (I L : Type) [Fintype I] [Fintype L] (F : Frame I L)
    (K n : ℕ) (x y : I → ℝ), 1 ≤ K →
    (∑ j ∈ Finset.range n, ∑ v, squareSum (coupled F K v j x y)) ≤
      squareSum y + squareSum x

theorem block_energy : block_energy_stmt := by
  intro I L _ _ F K n x y hk
  simp_rw [energy_slice I L]
  unfold squareSum
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h := singleton_energy _ (x i) (y i) K n (sq_nonneg (F.m i)) (F.stable i) hk
  exact h.trans (add_le_add le_rfl (mul_le_of_le_one_left (sq_nonneg _)
    (pow_le_one₀ (sq_nonneg _) (F.stable i))))

def passive_energy_stmt : Prop :=
  ∀ (I L : Type) [Fintype I] [Fintype L] (F : Frame I L)
    (n : ℕ) (x : I → ℝ),
    (∑ j ∈ Finset.range n, ∑ v, squareSum (block F v j x)) ≤ squareSum x

theorem passive_energy : passive_energy_stmt := by
  intro I L _ _ F n x
  have hz : squareSum (0:I → ℝ) = 0 := by simp [squareSum]
  have hb : ∀ j v, coupled F 1 v j 0 x = block F v j x := by
    intro j v
    have hv : ∀ t, beforeLabel F t 0 = 0 := by
      intro t
      ext i
      simp [beforeLabel]
    simp only [coupled, change, block, hv, map_zero, smul_zero, sub_self, add_zero]
  simpa only [hb,hz,add_zero] using block_energy I L F 1 n 0 x (by norm_num)

end Operators

/-! Uniform finite bounds before passing to the full collection of
words. d is a block-depth cutoff and n is a length cutoff per block.
A terminal label is included on the edge where it occurs. -/
section Prefix

variable {I L : Type} [Fintype I] [Fintype L]
variable (F : Frame I L) (go : L → Bool) (n : ℕ)

def visits : ℕ → (I → ℝ) → ℝ
  | 0, _ => 0
  | d+1, x => squareSum x + ∑ j ∈ Finset.range n, ∑ v : L,
      if go v then visits d (block F v j x) else 0

def completed : ℕ → (I → ℝ) → ℝ
  | 0, _ => 0
  | d+1, x => ∑ j ∈ Finset.range n, ∑ v : L,
      if go v then completed d (block F v j x) else squareSum (block F v j x)

def marks : ℕ → (I → ℝ) → ℝ
  | 0, _ => 0
  | d+1, x => completed F go n (d+1) x + ∑ j ∈ Finset.range n, ∑ v : L,
      if go v then marks d (block F v j x) else 0

def markedEnergy (K : ℕ) : ℕ → (I → ℝ) → (I → ℝ) → ℝ
  | 0, _, _ => 0
  | d+1, x, y => ∑ j ∈ Finset.range n, ∑ v : L,
      if go v then markedEnergy K d (block F v j x) (coupled F K v j x y)
      else squareSum (coupled F K v j x y)

lemma squareSumNonneg (x : I → ℝ) : 0 ≤ squareSum x :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

def terminal_capacity_stmt : Prop :=
  ∀ (I L : Type) [Fintype I] [Fintype L] (F : Frame I L)
    (go : L → Bool) (n d : ℕ) (x : I → ℝ),
    completed F go n d x ≤ squareSum x

theorem terminal_capacity : terminal_capacity_stmt := by
  intro I L _ _ F go n d x
  induction d generalizing x with
  | zero => exact squareSumNonneg x
  | succ d ih =>
    rw [completed]
    apply le_trans _ (passive_energy I L F n x)
    apply Finset.sum_le_sum
    intro j _
    apply Finset.sum_le_sum
    intro v _
    split
    · exact ih _
    · exact le_rfl

def charge_prefixes_stmt : Prop :=
  ∀ (I L : Type) [Fintype I] [Fintype L] (F : Frame I L)
    (go : L → Bool) (n d : ℕ) (x : I → ℝ),
    marks F go n d x ≤ visits F go n d x

theorem charge_prefixes : charge_prefixes_stmt := by
  intro I L _ _ F go n d x
  induction d generalizing x with
  | zero => exact le_rfl
  | succ d ih =>
    rw [marks, visits]
    apply add_le_add (terminal_capacity I L F go n (d+1) x)
    apply Finset.sum_le_sum
    intro j _
    apply Finset.sum_le_sum
    intro v _
    split
    · exact ih _
    · exact le_rfl

def coupled_capacity_stmt : Prop :=
  ∀ (I L : Type) [Fintype I] [Fintype L] (F : Frame I L)
    (go : L → Bool) (n d K : ℕ) (x y : I → ℝ), 1 ≤ K →
    markedEnergy F go n K d x y ≤ squareSum y + visits F go n d x

theorem coupled_capacity : coupled_capacity_stmt := by
  intro I L _ _ F go n d K x y hk
  induction d generalizing x y with
  | zero => simpa only [markedEnergy, visits, add_zero] using squareSumNonneg y
  | succ d ih =>
    rw [markedEnergy, visits, ← add_assoc]
    apply le_trans _ (add_le_add (block_energy I L F K n x y hk) le_rfl)
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro v _
    split
    · exact ih _ _
    · exact (add_zero _).symm.le

def completed_variation_stmt : Prop :=
  ∀ (I L : Type) [Fintype I] [Fintype L] (F : Frame I L)
    (go : L → Bool) (n d K : ℕ) (x : I → ℝ), 1 ≤ K →
    markedEnergy F go n K d x 0 ≤ visits F go n d x

theorem completed_variation : completed_variation_stmt := by
  intro I L _ _ F go n d K x hk
  have hz : squareSum (0:I → ℝ) = 0 := by simp [squareSum]
  simpa only [hz,zero_add] using coupled_capacity I L F go n d K x 0 hk

end Prefix

/-! A countable family of words with a finite row at each time. A mark
has a block index. Increasing its length preserves that index and allows
the shorter word to be recovered. No assumption on time differences of
weighted norms appears here. -/
section Words

structure Rows (W : Type) where
  row : ℕ → Finset W
  indices : W → Finset ℕ
  lag : W → ℕ → ℕ
  stretch : W → ℕ → W
  elapsed : ∀ t w, w ∈ row t → (∑ i ∈ indices w, (lag w i + 1)) = t
  longer : ∀ t w, w ∈ row t → ∀ i ∈ indices w, stretch w i ∈ row (t+2)
  retains : ∀ w, ∀ i ∈ indices w, i ∈ indices (stretch w i)
  added : ∀ w, ∀ i ∈ indices w, lag (stretch w i) i = lag w i + 2
  reverse : ∀ w v i, i ∈ indices w → i ∈ indices v → stretch w i = stretch v i → w = v

variable {I W : Type} [Fintype I] (A : Rows W) (z : W → I → ℝ)

def weighted (K : ℕ) (w : W) :=
  ∑ i ∈ A.indices w, leftRamp K (A.lag w i) * squareSum (z w)

def toll (K : ℕ) (w : W) :=
  ∑ i ∈ A.indices w, kink K (A.lag w i) * squareSum (z w)

def stretched (K : ℕ) (w : W) :=
  ∑ i ∈ A.indices w, ramp K (A.lag w i+1) * squareSum (z (A.stretch w i))

def variation (K : ℕ) (w : W) (a : I) :=
  ∑ i ∈ A.indices w, (ramp K (A.lag w i) * z w a -
    ramp K (A.lag w i+1) * z (A.stretch w i) a)

def pairSum (f g : I → ℝ) := ∑ a, f a * g a

def change_inequality_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (K j : ℕ) (z v : I → ℝ), 1 ≤ K →
    leftRamp K j * squareSum z ≤ ramp K (j+1) * squareSum v + kink K j * squareSum z +
      2 * pairSum z (fun a => ramp K j * z a - ramp K (j+1) * v a)

theorem change_inequality : change_inequality_stmt := by
  intro I _ K j z v hk
  unfold squareSum pairSum
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  have hq : 0 ≤ ramp K (j+1) := by unfold ramp; positivity
  linarith only [congrArg (fun y : ℝ => y * z a ^2) (ramp_accounting K j hk).1,
    mul_nonneg hq (sq_nonneg (z a - v a))]

def one_word_stmt : Prop :=
  ∀ (I W : Type) [Fintype I] (A : Rows W) (z : W → I → ℝ) (K : ℕ) (w : W), 1 ≤ K →
    weighted A z K w ≤ stretched A z K w + toll A z K w + 2 * pairSum (z w) (variation A z K w)

theorem one_word : one_word_stmt := by
  intro I W _ A z K w hk
  unfold weighted stretched toll
  have hh : pairSum (z w) (variation A z K w) =
      ∑ i ∈ A.indices w, pairSum (z w) (fun a =>
      ramp K (A.lag w i) * z w a - ramp K (A.lag w i+1) * z (A.stretch w i) a) := by
    unfold pairSum variation
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hh, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => change_inequality I K _ _ _ hk

def markedRows (t : ℕ) := (A.row t).sigma A.indices
def moveMark (p : Σ _ : W, ℕ) : Σ _ : W, ℕ := ⟨A.stretch p.1 p.2,p.2⟩

def mark_image_stmt : Prop :=
  ∀ (W : Type) (A : Rows W) (t : ℕ),
    Set.InjOn (moveMark A) ↑(markedRows A t) ∧
      ∀ p ∈ markedRows A t, moveMark A p ∈ markedRows A (t+2)

theorem mark_image : mark_image_stmt := by
  intro W A t
  constructor
  · rintro ⟨w,i⟩ hw ⟨v,j⟩ hv he
    have he' : i = j := congrArg (fun p : Σ _ : W, ℕ => p.2) he
    subst j
    have h := A.reverse w v i (Finset.mem_sigma.mp hw).2 (Finset.mem_sigma.mp hv).2
      (congrArg Sigma.fst he)
    rw [h]
  · rintro ⟨w,i⟩ hp
    obtain ⟨hw,hi⟩ := Finset.mem_sigma.mp hp
    exact Finset.mem_sigma.mpr ⟨A.longer t w hw i hi, A.retains w i hi⟩

def pTime (t : ℕ) := ∑ w ∈ A.row t, squareSum (z w)
def blockTime (t : ℕ) := ∑ w ∈ A.row t, ((A.indices w).card:ℝ) * squareSum (z w)
def unpaid (K t : ℕ) := ∑ w ∈ A.row t, weighted A z K w
def charge (K t : ℕ) := ∑ w ∈ A.row t, toll A z K w
def spent (K t : ℕ) := ∑ w ∈ A.row t, squareSum (variation A z K w)

def stretch_budget_stmt : Prop :=
  ∀ (I W : Type) [Fintype I] (A : Rows W) (z : W → I → ℝ) (K t : ℕ),
    (∑ w ∈ A.row t, stretched A z K w) ≤ unpaid A z K (t+2)

theorem stretch_budget : stretch_budget_stmt := by
  classical
  intro I W _ A z K t
  let h : (Σ _ : W, ℕ) → ℝ :=
    fun p => leftRamp K (A.lag p.1 p.2) * squareSum (z p.1)
  obtain ⟨hi,he⟩ := mark_image W A t
  have hs : (markedRows A t).image (moveMark A) ⊆ markedRows A (t+2) := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact he q hq
  have hu : ∑ p ∈ (markedRows A t).image (moveMark A), h p ≤
      ∑ p ∈ markedRows A (t+2), h p := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hs
    intro p _ _
    exact mul_nonneg (Nat.cast_nonneg _) (squareSumNonneg _)
  rw [Finset.sum_image hi, markedRows, markedRows, Finset.sum_sigma, Finset.sum_sigma] at hu
  apply le_trans _ hu
  apply Finset.sum_le_sum
  intro w _
  apply Finset.sum_le_sum
  intro i hi'
  simp only [h, moveMark, A.added w i hi', ramp, leftRamp, le_refl]

def word_time_stmt : Prop :=
  ∀ (I W : Type) [Fintype I] (A : Rows W) (z : W → I → ℝ) (K t : ℕ),
    0 ≤ unpaid A z K t ∧ unpaid A z K t ≤ (t:ℝ)*pTime A z t ∧
    (t:ℝ)*pTime A z t ≤ unpaid A z K t + ((K:ℝ)+1)*blockTime A z t

theorem word_time : word_time_stmt := by
  intro I W _ A z K t
  have hb : ∀ w ∈ A.row t,
      (t:ℝ)*squareSum (z w) = ∑ i ∈ A.indices w, ((A.lag w i:ℝ)+1)*squareSum (z w) := by
    intro w hw
    rw [← Finset.sum_mul, ← A.elapsed t w hw]
    push_cast
    rfl
  refine ⟨Finset.sum_nonneg (fun w _ => Finset.sum_nonneg fun i _ =>
    mul_nonneg (Nat.cast_nonneg _) (squareSumNonneg (z w))), ?_, ?_⟩
  · rw [pTime, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro w hw
    rw [hb w hw]
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_right _ (squareSumNonneg _)
    unfold leftRamp
    exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (le_add_of_nonneg_right zero_le_one)
  · rw [pTime, blockTime, Finset.mul_sum, Finset.mul_sum, unpaid, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro w hw
    rw [hb w hw, weighted]
    have he : ((K:ℝ)+1)*((A.indices w).card * squareSum (z w)) =
        ∑ _i ∈ A.indices w, ((K:ℝ)+1)*squareSum (z w) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    rw [he, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (squareSumNonneg _)
    unfold leftRamp
    exact_mod_cast (show A.lag w i + 1 ≤ A.lag w i - K + (K+1) by omega)

def coordinate_penalty_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (x y : I → ℝ) (a : ℝ),
    a * (2 * pairSum x y) ≤ squareSum x + a^2 * squareSum y

theorem coordinate_penalty : coordinate_penalty_stmt := by
  intro I _ x y a
  unfold squareSum pairSum
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  linarith only [sq_nonneg (x i - a*y i)]

def row_drift_stmt : Prop :=
  ∀ (I W : Type) [Fintype I] (A : Rows W) (z : W → I → ℝ) (K t : ℕ) (a : ℝ),
    1 ≤ K → 0 ≤ a → a*unpaid A z K t ≤ a*unpaid A z K (t+2) +
      (a*charge A z K t + pTime A z t + a^2*spent A z K t)

theorem row_drift : row_drift_stmt := by
  intro I W _ A z K t a hk ha
  have hv : ∀ w ∈ A.row t, a*weighted A z K w ≤
      a*stretched A z K w + a*toll A z K w + squareSum (z w) +
      a^2*squareSum (variation A z K w) := by
    intro w _
    linarith only [mul_le_mul_of_nonneg_left (one_word I W A z K w hk) ha,
      coordinate_penalty I (z w) (variation A z K w) a]
  have hs := Finset.sum_le_sum hv
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  unfold unpaid charge pTime spent
  have hg := mul_le_mul_of_nonneg_left (stretch_budget I W A z K t) ha
  unfold unpaid at hg
  linarith only [hs,hg]

end Words

/-! Control an arbitrary fixed time by summing on its parity class. We
choose the cutoff on each finite segment, so the mass budgets below
refer only to finite truncations. -/
section TimeBudgets

def totalCost (f : ℕ → ℝ) (T n : ℕ) := ∑ i ∈ Finset.range n, f (T+2*i)

def small_slice_stmt : Prop :=
  ∀ (p : ℕ → ℝ) (T : ℕ) (B c : ℝ), (∀ i, 0 ≤ p i) →
    (∀ n, totalCost p T n ≤ B) →
    (∀ n : ℕ, c ≤ ((T:ℝ)+2*n)*p (T+2*n)) → c ≤ 0

theorem small_slice : small_slice_stmt := by
  intro p T B c hp hb hc
  by_contra! hpos
  let S := totalCost p T
  have hS : BddAbove (Set.range S) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨n,rfl⟩
    exact hb n
  have hm : Monotone S := by
    intro n m hn
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
      (fun i _ _ => hp _)
  obtain ⟨N,hN⟩ := exists_lt_of_lt_ciSup (f := S)
    (sub_lt_self (⨆ i, S i) (show 0 < c/5 by positivity))
  let m := N+T+1
  have hlarge : T ≤ m := by unfold m; omega
  have hnonzero : 0 < (m:ℝ) := by unfold m; positivity
  have hnext : ∑ j ∈ Finset.range m, p (T+2*(m+j)) < c/5 := by
    have hle := le_ciSup hS (m+m)
    have hge := hN.trans_le (hm (show N ≤ m by unfold m; omega))
    unfold S totalCost at hle
    rw [Finset.sum_range_add] at hle
    change (⨆ i, S i) - c/5 < ∑ i ∈ Finset.range m, p (T+2*i) at hge
    change _ ≤ ⨆ i, S i at hle
    linarith only [hle,hge]
  have hx : ∀ j ∈ Finset.range m, c ≤ 5*(m:ℝ)*p (T+2*(m+j)) := by
    intro j hj
    apply (hc (m+j)).trans
    apply mul_le_mul_of_nonneg_right _ (hp _)
    push_cast
    have hu : (T:ℝ) ≤ m := by exact_mod_cast hlarge
    have hv : (j:ℝ) < m := by exact_mod_cast Finset.mem_range.mp hj
    linarith only [hu,hv]
  have hh := Finset.sum_le_sum hx
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at hh
  linarith only [hh, mul_lt_mul_of_pos_left hnext hnonzero]

def cheap_column_stmt : Prop :=
  ∀ (f : ℕ → ℝ) (L : ℕ) (U : ℝ), 0 < L →
    (∑ j ∈ Finset.range L, f (j+1)) ≤ U →
    ∃ K, 1 ≤ K ∧ K ≤ L ∧ f K ≤ U/(L:ℝ)

theorem cheap_column : cheap_column_stmt := by
  intro f L U hL hb
  by_contra! hn
  have hp : 0 < (L:ℝ) := by exact_mod_cast hL
  have hh : ∑ _j ∈ Finset.range L, U/(L:ℝ) < ∑ j ∈ Finset.range L, f (j+1) := by
    apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hL.ne')
    intro j hj
    exact hn (j+1) (Nat.succ_pos j) (Finset.mem_range.mp hj)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hp.ne'] at hh
  exact (not_lt_of_ge hb) hh

def finite_telescope_stmt : Prop :=
  ∀ (P R : ℕ → ℝ) (T n : ℕ), (∀ t, P t ≤ P (t+2) + R t) →
    P T ≤ P (T+2*n) + totalCost R T n

theorem finite_telescope : finite_telescope_stmt := by
  intro P R T n h
  induction n with
  | zero => simp [totalCost]
  | succ n ih =>
    unfold totalCost at ih ⊢
    rw [Finset.sum_range_succ, Nat.mul_succ, ← Nat.add_assoc]
    linarith only [ih, h (T+2*n)]

variable {I W : Type} [Fintype I] (A : Rows W) (z : W → I → ℝ)

def summed_toll_stmt : Prop :=
  ∀ (I W : Type) [Fintype I] (A : Rows W) (z : W → I → ℝ) (L T n : ℕ),
    ∑ j ∈ Finset.range L, totalCost (charge A z (j+1)) T n ≤ totalCost (blockTime A z) T n

theorem summed_toll : summed_toll_stmt := by
  intro I W _ A z L T n
  unfold totalCost
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro m _
  unfold charge blockTime
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro w _
  unfold toll
  rw [Finset.sum_comm]
  have h : ∀ i ∈ A.indices w, ∑ j ∈ Finset.range L,
      kink (j+1) (A.lag w i) * squareSum (z w) ≤ squareSum (z w) := by
    intro i _
    have hmem : 0 ≤ squareSum (z w) := squareSumNonneg _
    by_cases hj : A.lag w i ∈ Finset.range L
    · rw [Finset.sum_eq_single_of_mem (A.lag w i) hj]
      · simp [kink]
      · intro j _ hne
        simp [kink,Ne.symm hne]
    · have he : ∀ j ∈ Finset.range L, kink (j+1) (A.lag w i)*squareSum (z w) = 0 := by
        intro j h
        have hn : A.lag w i ≠ j := fun h' => hj (h' ▸ h)
        simp [kink,hn]
      rw [Finset.sum_eq_zero he]
      exact hmem
  simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum h

def row_positive_stmt : Prop :=
  ∀ (I W : Type) [Fintype I] (A : Rows W) (z : W → I → ℝ) (t : ℕ),
    0 ≤ pTime A z t ∧ 0 ≤ blockTime A z t

theorem row_positive : row_positive_stmt := by
  intro I W _ A z t
  exact ⟨Finset.sum_nonneg fun _ _ => squareSumNonneg _,
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (squareSumNonneg _)⟩

-- R is a budget on squared mass, U on the squared mass of unfinished
-- prefixes. A different K is allowed at each finite cutoff n.
def truncated_time_stmt : Prop :=
  ∀ (I W : Type) [Fintype I] (A : Rows W) (z : W → I → ℝ) (T n L : ℕ) (a R U : ℝ),
    0 < L → 0 ≤ a →
    totalCost (pTime A z) T n ≤ R →
    totalCost (blockTime A z) T n ≤ U →
    (∀ K, 1 ≤ K → K ≤ L → totalCost (spent A z K) T n ≤ U) →
    a*T*pTime A z T ≤ a*((T:ℝ)+2*n)*pTime A z (T+2*n) +
      (R + a^2*U + a*(U/(L:ℝ)) + a*(L+1:ℝ)*blockTime A z T)

theorem truncated_time : truncated_time_stmt := by
  intro I W _ A z T n L a R U hL ha hp hb hq
  obtain ⟨K,hk,hu,hs⟩ := cheap_column (fun K => totalCost (charge A z K) T n) L U hL
    ((summed_toll I W A z L T n).trans hb)
  have h := finite_telescope (fun t => a*unpaid A z K t)
      (fun t => a*charge A z K t+pTime A z t+a^2*spent A z K t) T n
      (fun t => row_drift I W A z K t a hk ha)
  have htail := mul_le_mul_of_nonneg_left (word_time I W A z K (T+2*n)).2.1 ha
  have hhead := mul_le_mul_of_nonneg_left (word_time I W A z K T).2.2 ha
  have hprice := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (show (K:ℝ) ≤ L by exact_mod_cast hu)
      (row_positive I W A z T).2) ha
  have hweights := mul_le_mul_of_nonneg_left hs ha
  have henergy := mul_le_mul_of_nonneg_left (hq K hk hu) (sq_nonneg a)
  unfold totalCost at h hp hweights henergy
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  push_cast at htail
  linarith only [h, htail, hhead, hprice, hp, hweights, henergy]

def fixed_time_stmt : Prop :=
  ∀ (I W : Type) [Fintype I] (A : Rows W) (z : W → I → ℝ) (T L : ℕ) (a R U : ℝ),
    0 < L → 0 < a →
    (∀ n, totalCost (pTime A z) T n ≤ R) →
    (∀ n, totalCost (blockTime A z) T n ≤ U) →
    (∀ n K, 1 ≤ K → K ≤ L → totalCost (spent A z K) T n ≤ U) →
    a*T*pTime A z T ≤ R + a^2*U + a*(U/(L:ℝ)) + a*(L+1:ℝ)*blockTime A z T

theorem fixed_time : fixed_time_stmt := by
  intro I W _ A z T L a R U hL ha hp hb hq
  let M := R + a^2*U + a*(U/(L:ℝ)) + a*(L+1:ℝ)*blockTime A z T
  let c := (a*T*pTime A z T-M)/a
  have hh : ∀ n : ℕ, c ≤ ((T:ℝ)+2*n)*pTime A z (T+2*n) := by
    intro n
    dsimp only [c,M]
    rw [div_le_iff₀ ha]
    linarith only [truncated_time I W A z T n L a R U hL ha.le (hp n) (hb n) (hq n)]
  have hs := small_slice (pTime A z) T R c (fun t => (row_positive I W A z t).1) hp hh
  unfold c at hs
  rw [div_le_iff₀ ha, zero_mul] at hs
  exact sub_nonpos.mp hs

end TimeBudgets

section Stability

def choose_threshold_stmt : Prop :=
  ∀ a : ℝ, 0 < a → a^2 < 2 →
    ∃ L : ℕ, 0 < L ∧ 1 ≤ a*L ∧ a*((L:ℝ)+1)*(2*(2-a^2)) ≤ 12

theorem choose_threshold : choose_threshold_stmt := by
  intro a ha hsq
  by_cases h : 1 ≤ a
  · refine ⟨1, Nat.one_pos, by simpa using h, ?_⟩
    have hu : a ≤ 2 := by nlinarith only [hsq]
    have he : 2-a^2 ≤ 1 := by nlinarith only [h]
    norm_num
    linarith only [mul_le_mul_of_nonneg_left he ha.le, hu]
  let n := ⌊1/a⌋₊ + 1
  have ht : 1/a ≤ (n:ℝ) := by
    unfold n
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have hn : (n:ℝ) ≤ 1/a + 1 := by
    unfold n
    push_cast
    exact add_le_add (Nat.floor_le (by positivity)) le_rfl
  have hv := (div_le_iff₀ ha).mp ht
  have hw := mul_le_mul_of_nonneg_left hn ha.le
  rw [mul_add, mul_div_cancel₀ _ ha.ne', mul_one] at hw
  have hpos : 0 ≤ a*((n:ℝ)+1) := by positivity
  refine ⟨n,Nat.succ_pos _, by rwa [mul_comm], ?_⟩
  linarith only [mul_nonneg hpos (sq_nonneg a),hw,h]

def stability_factor_stmt : Prop :=
  ∀ (a R U h : ℝ) (L : ℕ),
    0 < a → 0 ≤ R → 0 ≤ U → 0 < L →
    1 ≤ a*L → a*((L:ℝ)+1)*(2*(2-a^2)) ≤ 12 →
    a^2*U ≤ 2*R → h ≤ 2*(2-a^2)*R →
    R + a^2*U + a*(U/(L:ℝ)) + a*((L:ℝ)+1)*h ≤ 17*R

theorem stability_factor : stability_factor_stmt := by
  intro a R U h L ha hr hu hl hc hb he hh
  have ht : U/(L:ℝ) ≤ a*U := by
    rw [div_le_iff₀ (by exact_mod_cast hl : (0:ℝ) < L)]
    linarith only [mul_le_mul_of_nonneg_right hc hu]
  have hv := mul_le_mul_of_nonneg_left hh
    (show 0 ≤ a*((L:ℝ)+1) by positivity)
  linarith only [mul_le_mul_of_nonneg_left ht ha.le,hv,he,mul_le_mul_of_nonneg_right hb hr]

def three_halves_stmt : Prop :=
  ∀ (I W : Type) [Fintype I] (A : Rows W) (z : W → I → ℝ) (T : ℕ) (δ R U : ℝ),
    0 < δ → δ < 2 → 0 ≤ R → 0 ≤ U → δ*U ≤ 2*R →
    blockTime A z T ≤ 2*(2-δ)*R →
    (∀ n, totalCost (pTime A z) T n ≤ R) →
    (∀ n, totalCost (blockTime A z) T n ≤ U) →
    (∀ n K, 1 ≤ K → totalCost (spent A z K) T n ≤ U) →
    Real.sqrt δ*T*pTime A z T ≤ 17*R

theorem three_halves : three_halves_stmt := by
  intro I W _ A z T δ R U hd h2 hr hu he hh hp hb hg
  have ha := Real.sqrt_pos.mpr hd
  have hs := Real.sq_sqrt hd.le
  obtain ⟨L,hl,hc,hf⟩ := choose_threshold _ ha (hs.trans_lt h2)
  apply (fixed_time I W A z T L _ R U hl ha hp hb (fun n K h _ => hg n K h)).trans
  exact stability_factor _ _ _ _ L ha hr hu hl hc hf (by rwa [hs]) (by rwa [hs])

def quadratic_rate_stmt : Prop :=
  ∀ (I W : Type) [Fintype I] (A : Rows W) (z : W → I → ℝ) (T : ℕ) (δ η V R U : ℝ),
    0 < T → 0 < η → 0 < δ → δ < 2 → 0 ≤ R → 0 ≤ U → δ*U ≤ 2*R →
    pTime A z T = 2*η*δ*V →
    blockTime A z T ≤ 2*(2-δ)*R →
    (∀ n, totalCost (pTime A z) T n ≤ R) →
    (∀ n, totalCost (blockTime A z) T n ≤ U) →
    (∀ n K, 1 ≤ K → totalCost (spent A z K) T n ≤ U) →
    V ≤ 17*R / (2*η*(δ*Real.sqrt δ)*T)

theorem quadratic_rate : quadratic_rate_stmt := by
  intro I W _ A z T δ η V R U ht ha hd h2 hr hu he hv hh hp hb hg
  have h := three_halves I W A z T δ R U hd h2 hr hu he hh hp hb hg
  rw [hv] at h
  rw [le_div_iff₀ (by positivity)]
  linarith only [h]

end Stability

/-! Smooth interpolation. The support inequality includes the gradient
remainder at inverse smoothness α. For a prescribed finite family of
values we construct the tangent maximum and minimize its quadratic
regularization exactly at every observation. -/
section Envelopes

variable {I W J : Type} [Fintype I]

structure Samples (I W J : Type) [Fintype I] where
  α : ℝ
  positive : 0 < α
  label : W → J
  anchor : W → Vec I
  grad : W → Vec I
  value : W → ℝ
  base : ∀ w, 0 ≤ value w
  origin : ∀ w, value w ≤ ⟪grad w,anchor w⟫
  affine : ∀ w v, label w = label v →
      ⟪grad w,anchor v-anchor w⟫ ≤ value v-value w

variable (P : Samples I W J)

def samplePoint (w : W) := P.anchor w + P.α • P.grad w
def updated (w : W) := samplePoint P w - P.grad w
def planeValue (w : W) (x : Vec I) := P.value w + ⟪P.grad w,x-P.anchor w⟫

variable [Fintype W] [DecidableEq J]

def heights (j : J) (z : Vec I) :=
  insert (0:ℝ) (Finset.univ.image (fun w => if P.label w = j then planeValue P w z else 0))

lemma have_base (j : J) (z : Vec I) : (heights P j z).Nonempty :=
  ⟨0, Finset.mem_insert_self _ _⟩

def tangentMax (j : J) (z : Vec I) := (heights P j z).max' (have_base P j z)

def support_value_stmt : Prop :=
  ∀ (I W J : Type) [Fintype I] [Fintype W] [DecidableEq J] (P : Samples I W J)
    (w : W) (z : Vec I), planeValue P w z ≤ tangentMax P (P.label w) z

theorem support_value : support_value_stmt := by
  intro I W J _ _ _ P w z
  apply Finset.le_max'
  apply Finset.mem_insert_of_mem
  exact Finset.mem_image.mpr ⟨w, Finset.mem_univ _, by simp⟩

def max_nonnegative_stmt : Prop :=
  ∀ (I W J : Type) [Fintype I] [Fintype W] [DecidableEq J] (P : Samples I W J)
    (j : J) (z : Vec I), 0 ≤ tangentMax P j z

theorem max_nonnegative : max_nonnegative_stmt := by
  intro I W J _ _ _ P j z
  exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)

lemma tangent_upper (j : J) (z : Vec I) (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ w, P.label w = j → planeValue P w z ≤ a) : tangentMax P j z ≤ a := by
  apply Finset.max'_le
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl|hv
  · exact ha
  obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hv
  split
  · exact h _ (by assumption)
  · exact ha

def origin_zero_stmt : Prop :=
  ∀ (I W J : Type) [Fintype I] [Fintype W] [DecidableEq J] (P : Samples I W J)
    (j : J), tangentMax P j 0 = 0

theorem origin_zero : origin_zero_stmt := by
  intro I W J _ _ _ P j
  refine le_antisymm (tangent_upper P j 0 0 le_rfl ?_) (max_nonnegative I W J P j 0)
  intro w _
  rw [planeValue, zero_sub,inner_neg_right, ← sub_eq_add_neg]
  exact sub_nonpos.mpr (P.origin w)

def active_plane_stmt : Prop :=
  ∀ (I W J : Type) [Fintype I] [Fintype W] [DecidableEq J] (P : Samples I W J)
    (w : W), tangentMax P (P.label w) (P.anchor w) = P.value w

theorem active_plane : active_plane_stmt := by
  intro I W J _ _ _ P w
  refine le_antisymm (tangent_upper P _ _ _ (P.base w) ?_) ?_
  · intro v hv
    unfold planeValue
    linarith only [P.affine v w hv]
  · simpa only [planeValue, sub_self, inner_zero_right, add_zero] using
      support_value I W J P w (P.anchor w)

def energyAt (j : J) (x z : Vec I) := tangentMax P j z + ‖x-z‖^2 / (2*P.α)
def envelope (j : J) (x : Vec I) := sInf (Set.range (energyAt P j x))
def sampleLoss (w : W) := P.value w + P.α/2 * ‖P.grad w‖^2

lemma energy_nonnegative (j : J) (x z : Vec I) : 0 ≤ energyAt P j x z :=
  add_nonneg (max_nonnegative I W J P j z)
    (div_nonneg (sq_nonneg _) (mul_pos (by norm_num) P.positive).le)

lemma envelope_le (j : J) (x z : Vec I) : envelope P j x ≤ energyAt P j x z := by
  have h : BddBelow (Set.range (energyAt P j x)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y,rfl⟩
    exact energy_nonnegative P j x y
  exact csInf_le h ⟨z,rfl⟩

def minimum_zero_stmt : Prop :=
  ∀ (I W J : Type) [Fintype I] [Fintype W] [DecidableEq J] (P : Samples I W J)
    (j : J) (x : Vec I), envelope P j 0 = 0 ∧ 0 ≤ envelope P j x

theorem minimum_zero : minimum_zero_stmt := by
  intro I W J _ _ _ P j x
  have h : ∀ y, 0 ≤ envelope P j y := by
    intro y
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨z,rfl⟩
    exact energy_nonnegative P j y z
  have hu := envelope_le P j 0 0
  rw [energyAt, origin_zero I W J,sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0),
      zero_div, add_zero] at hu
  exact ⟨hu.antisymm (h _),h x⟩

def complete_square_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (x g : Vec I) (a : ℝ), 0 < a →
    ‖x-a • g‖^2 / (2*a) = ‖x‖^2 / (2*a) - ⟪g,x⟫ + a/2*‖g‖^2

theorem complete_square : complete_square_stmt := by
  intro I _ x g a ha
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos ha,
    real_inner_comm g x]
  field_simp

def plane_decomposition_stmt : Prop :=
  ∀ (I W J : Type) [Fintype I] [Fintype W] [DecidableEq J] (P : Samples I W J)
    (w : W) (x z : Vec I),
    sampleLoss P w + ⟪P.grad w,x-samplePoint P w⟫ +
      ‖x-z-P.α • P.grad w‖^2/(2*P.α) =
        planeValue P w z + ‖x-z‖^2/(2*P.α)

theorem plane_decomposition : plane_decomposition_stmt := by
  intro I W J _ _ _ P w x z
  rw [complete_square I _ _ _ P.positive]
  unfold sampleLoss samplePoint planeValue
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  ring

def envelope_bounds_stmt : Prop :=
  ∀ (I W J : Type) [Fintype I] [Fintype W] [DecidableEq J] (P : Samples I W J)
    (w : W) (x : Vec I),
    let line := sampleLoss P w + ⟪P.grad w,x-samplePoint P w⟫
    line ≤ envelope P (P.label w) x ∧
      envelope P (P.label w) x ≤ line + ‖x-samplePoint P w‖^2/(2*P.α)

theorem envelope_bounds : envelope_bounds_stmt := by
  intro I W J _ _ _ P w x
  constructor
  · apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨z,rfl⟩
    have h := plane_decomposition I W J P w x z
    have hn := div_nonneg (sq_nonneg ‖x-z-P.α • P.grad w‖)
      (mul_pos (by norm_num : (0:ℝ)<2) P.positive).le
    unfold energyAt
    linarith only [h, hn, support_value I W J P w z]
  · apply (envelope_le P _ x (P.anchor w)).trans
    have h := plane_decomposition I W J P w x (P.anchor w)
    rw [planeValue, sub_self, inner_zero_right, add_zero, sub_sub] at h
    rw [energyAt, active_plane I W J]
    exact h.symm.le

def attained_update_stmt : Prop :=
  ∀ (I W J : Type) [Fintype I] [Fintype W] [DecidableEq J] (P : Samples I W J)
    (w : W),
    envelope P (P.label w) (samplePoint P w) = sampleLoss P w ∧
    (∀ z, energyAt P (P.label w) (samplePoint P w) (P.anchor w) +
      ‖P.anchor w-z‖^2/(2*P.α) ≤ energyAt P (P.label w) (samplePoint P w) z)

theorem attained_update : attained_update_stmt := by
  intro I W J _ _ _ P w
  constructor
  · obtain ⟨hl,hu⟩ := envelope_bounds I W J P w (samplePoint P w)
    simp only [sub_self,inner_zero_right,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_div,
      add_zero] at hl hu
    exact hu.antisymm hl
  · intro z
    have he : ∀ y, samplePoint P w - y - P.α • P.grad w = P.anchor w-y := by
      intro y
      unfold samplePoint
      rw [add_sub_right_comm,add_sub_cancel_right]
    have h := plane_decomposition I W J P w (samplePoint P w) z
    have h' := plane_decomposition I W J P w (samplePoint P w) (P.anchor w)
    rw [he z] at h
    rw [he, sub_self (P.anchor w), norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div,
      planeValue, sub_self (P.anchor w),inner_zero_right,add_zero] at h'
    unfold energyAt
    rw [active_plane I W J]
    linarith only [h, h', support_value I W J P w z]

-- This quantitative remainder gives the derivative at each required
-- sample point without choosing any other minimizers.
def derivative_bound_stmt : Prop :=
  ∀ (I W J : Type) [Fintype I] [Fintype W] [DecidableEq J] (P : Samples I W J)
    (w : W) (u : Vec I),
    |envelope P (P.label w) (samplePoint P w + u) -
        envelope P (P.label w) (samplePoint P w) - ⟪P.grad w,u⟫| ≤ ‖u‖^2/(2*P.α)

theorem derivative_bound : derivative_bound_stmt := by
  intro I W J _ _ _ P w u
  obtain ⟨hl,hu⟩ := envelope_bounds I W J P w (samplePoint P w + u)
  rw [add_sub_cancel_left] at hl hu
  rw [(attained_update I W J P w).1, abs_of_nonneg (by linarith only [hl])]
  linarith only [hu]

end Envelopes

/-! Deterministic inequalities underlying averaged deletion. After
rescaling by the stepsize each update uses a unit step, and the inverse
smoothness constant here is α. -/
section Smooth

structure Objective (I : Type) [Fintype I] where
  α : ℝ
  positive : 0 < α
  f : Vec I → ℝ
  grad : Vec I → Vec I
  minValue : f 0 = 0
  centered : grad 0 = 0
  tangent : ∀ x y, f x + ⟪grad x,y-x⟫ ≤ f y
  smooth : ∀ x y, f y ≤ f x + ⟪grad x,y-x⟫ + ‖y-x‖^2/(2*α)

variable {I : Type} [Fintype I] (F : Objective I)

def update (x : Vec I) := x - F.grad x

def strengthened_tangent_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (F : Objective I) (x y : Vec I),
    F.f x + ⟪F.grad x,y-x⟫ + F.α/2 * ‖F.grad y-F.grad x‖^2 ≤ F.f y

theorem strengthened_tangent : strengthened_tangent_stmt := by
  intro I _ F x y
  let v := F.grad y - F.grad x
  let z := y - F.α • v
  have hd : z-y = -(F.α • v) := by unfold z; rw [sub_right_comm, sub_self,zero_sub]
  have hn : ‖z-y‖^2/(2*F.α) = F.α/2 * ‖v‖^2 := by
    have hp := F.positive
    rw [hd, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hp]
    field_simp
  have hh := F.smooth y z
  rw [hn,hd,inner_neg_right,real_inner_smul_right] at hh
  have hs := F.tangent x z
  have he : z-x = (y-x) - F.α • v := sub_right_comm _ _ _
  rw [he,inner_sub_right,real_inner_smul_right] at hs
  have hv : ⟪F.grad y,v⟫-⟪F.grad x,v⟫ = ‖v‖^2 := by
    rw [← inner_sub_left]
    exact real_inner_self_eq_norm_sq _
  change F.f x + ⟪F.grad x,y-x⟫ + F.α/2 * ‖v‖^2 ≤ F.f y
  linarith only [hh,hs,congrArg (fun a => F.α*a) hv]

def root_bounds_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (F : Objective I) (x : Vec I),
    F.α/2 * ‖F.grad x‖^2 ≤ F.f x ∧ F.f x + F.α/2 * ‖F.grad x‖^2 ≤ ⟪F.grad x,x⟫

theorem root_bounds : root_bounds_stmt := by
  intro I _ F x
  have h := strengthened_tangent I F x 0
  rw [F.minValue,F.centered, zero_sub, zero_sub, inner_neg_right, norm_neg] at h
  refine ⟨?_, by linarith only [h]⟩
  simpa only [F.minValue, F.centered, inner_zero_left, sub_zero, zero_add] using
    strengthened_tangent I F 0 x

def mean_contracts_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (F : Objective I) (x y : Vec I),
    ‖update F x-update F y‖^2 + (2*F.α-1) * ‖F.grad x-F.grad y‖^2 ≤ ‖x-y‖^2

theorem mean_contracts : mean_contracts_stmt := by
  intro I _ F x y
  have hx := strengthened_tangent I F y x
  have hy := strengthened_tangent I F x y
  rw [← neg_sub x y, inner_neg_right, norm_sub_rev] at hy
  have he : update F x - update F y = (x-y)-(F.grad x-F.grad y) := sub_sub_sub_comm _ _ _ _
  rw [he, norm_sub_sq_real, real_inner_comm, inner_sub_left]
  linarith only [hx,hy]

def origin_progress_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (F : Objective I) (x : Vec I),
    ‖update F x‖^2 + 2*F.f x + (F.α-1) * ‖F.grad x‖^2 ≤ ‖x‖^2

theorem origin_progress : origin_progress_stmt := by
  intro I _ F x
  rw [update, norm_sub_sq_real, real_inner_comm]
  linarith only [(root_bounds I F x).2]

def descent_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (F : Objective I) (x : Vec I),
    ‖update F x‖^2 + 2 * min 1 (2 - 1/F.α) * F.f x ≤ ‖x‖^2

theorem descent : descent_stmt := by
  intro I _ F x
  have hp := F.positive
  have h := origin_progress I F x
  by_cases hα : 1 ≤ F.α
  · have he : 1 ≤ 2 - 1/F.α := by linarith only [(div_le_one hp).mpr hα]
    rw [min_eq_left he]
    linarith only [h,mul_nonneg (sub_nonneg.mpr hα) (sq_nonneg ‖F.grad x‖)]
  have hx := le_of_not_ge hα
  have he : 2 - 1/F.α ≤ 1 := by
    have hu : 1 ≤ 1/F.α := (one_le_div hp).mpr hx
    linarith only [hu]
  rw [min_eq_right he]
  have ht := mul_le_mul_of_nonneg_left (root_bounds I F x).1 (sub_nonneg.mpr hx)
  field_simp
  linarith only [ht,mul_le_mul_of_nonneg_left h hp.le]

def step_distance_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (F : Objective I) (x y : Vec I),
    ‖update F x-y‖^2 + 2*F.f x ≤ ‖x-y‖^2 + ‖F.grad x‖^2 + 2*F.f y

theorem step_distance : step_distance_stmt := by
  intro I _ F x y
  have h := F.tangent x y
  rw [← neg_sub x y,inner_neg_right] at h
  rw [update,sub_right_comm,norm_sub_sq_real,real_inner_comm]
  linarith only [h]

def step_variation_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (F : Objective I) (x : Vec I), ‖update F x‖^2 + (2*F.α-1)*‖F.grad x‖^2 ≤ ‖x‖^2

theorem step_variation : step_variation_stmt := by
  intro I _ F x
  have h : update F 0 = 0 := by rw [update,F.centered,sub_zero]
  simpa only [h,F.centered,sub_zero] using mean_contracts I F x 0

def gradient_change_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (F : Objective I) (x y : Vec I), F.α * ‖F.grad x-F.grad y‖ ≤ ‖x-y‖

theorem gradient_change : gradient_change_stmt := by
  intro I _ F x y
  have h := mean_contracts I F x y
  have he : update F x - update F y = (x-y)-(F.grad x-F.grad y) := sub_sub_sub_comm _ _ _ _
  rw [he,norm_sub_sq_real] at h
  by_cases hz : ‖F.grad x-F.grad y‖ = 0
  · rw [hz,mul_zero]
    exact norm_nonneg _
  have hp : 0 < ‖F.grad x-F.grad y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
  apply le_of_mul_le_mul_right _ hp
  linarith only [h,real_inner_le_norm (x-y) (F.grad x-F.grad y)]

def path_evolution_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (F : ℕ → Objective I) (x y : ℕ → Vec I) (n : ℕ),
    (∀ i < n, x (i+1) = update (F i) (x i)) →
    (∀ i < n, y (i+1) = update (F i) (y i)) →
    ‖x n - y n‖^2 + (∑ i ∈ Finset.range n,
      (2*(F i).α-1) * ‖(F i).grad (x i)-(F i).grad (y i)‖^2) ≤ ‖x 0-y 0‖^2

theorem path_evolution : path_evolution_stmt := by
  intro I _ F x y n hx hy
  have h : ∀ i ∈ Finset.range n, (2*(F i).α-1) * ‖(F i).grad (x i)-(F i).grad (y i)‖^2 ≤
      ‖x i-y i‖^2-‖x (i+1)-y (i+1)‖^2 := by
    intro i hi
    rw [hx i (Finset.mem_range.mp hi), hy i (Finset.mem_range.mp hi)]
    linarith only [mean_contracts I (F i) (x i) (y i)]
  have ht := Finset.sum_le_sum h
  rw [Finset.sum_range_sub' (fun i => ‖x i-y i‖^2)] at ht
  linarith only [ht]

end Smooth

/-! Affine supports for the unit-margin construction. Signs below
account for the strictly negative intercepts at the prescribed states. -/
section Classification

structure Planes (I W J : Type) [Fintype I] where
  fromState : W → Vec I
  point : W → Vec I
  task : W → J

variable {I W J : Type} [Fintype I] (X : Planes I W J)

def direction (w : W) := X.fromState w - X.point w
def intercept (w : W) := ⟪direction X w,X.point w⟫
def feature (w : W) := (intercept X w)⁻¹ • direction X w
def violation (w : W) (x : Vec I) := ⟪direction X w,x-X.point w⟫
def hinge (w : W) (x : Vec I) := max 0 (1-⟪feature X w,x⟫)
def marginSet (j : J) := {z | ∀ w, X.task w = j → 1 ≤ ⟪feature X w,z⟫}
def supports (X : Planes I W J) :=
  (∀ w, intercept X w < 0) ∧ ∀ v w, X.task w = X.task v → violation X w (X.point v) ≤ 0

def unit_halfspace_stmt : Prop :=
  ∀ (I W J : Type) [Fintype I] (X : Planes I W J) (w : W) (x : Vec I), intercept X w < 0 →
    (1 ≤ ⟪feature X w,x⟫ ↔ violation X w x ≤ 0)

theorem unit_halfspace : unit_halfspace_stmt := by
  intro I W J _ X w x ht
  rw [feature, real_inner_smul_left, ← div_eq_inv_mul, le_div_iff_of_neg ht,
    one_mul, violation, inner_sub_right, sub_nonpos]
  rfl

def task_feasible_stmt : Prop :=
  ∀ (I W J : Type) [Fintype I] (X : Planes I W J), supports X → ∀ w, X.point w ∈ marginSet X (X.task w)

theorem task_feasible : task_feasible_stmt := by
  intro I W J _ X h w v hv
  exact (unit_halfspace I W J X v _ (h.1 v)).mpr (h.2 w v hv)

def common_classifier_stmt : Prop :=
  ∀ (I W J : Type) [Fintype I] (X : Planes I W J) (y : Vec I), (∀ w, intercept X w < 0) →
    (∀ w, violation X w y ≤ 0) → (∀ j, y ∈ marginSet X j)

theorem common_classifier : common_classifier_stmt := by
  intro I W J _ X y h hi j w _
  exact (unit_halfspace I W J X w y (h w)).mpr (hi w)

def margin_projection_stmt : Prop :=
  ∀ (I W J : Type) [Fintype I] (X : Planes I W J), supports X →
    ∀ w, nearest (marginSet X (X.task w)) (X.fromState w) (X.point w)

theorem margin_projection : margin_projection_stmt := by
  intro I W J _ X h w
  apply min_distance I _ _ _ (task_feasible I W J X h w)
  intro z hz
  exact (unit_halfspace I W J X w z (h.1 w)).mp (hz w rfl)

def unit_feature_stmt : Prop :=
  ∀ (I W J : Type) [Fintype I] (X : Planes I W J) (w : W), intercept X w < 0 →
    (‖feature X w‖ ≤ 1 ↔ ‖direction X w‖ ≤ -intercept X w)

theorem unit_feature : unit_feature_stmt := by
  intro I W J _ X w ht
  rw [feature, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_neg ht, inv_mul_le_iff₀
    (neg_pos.mpr ht), mul_one]

def hinge_gap_stmt : Prop :=
  ∀ (I W J : Type) [Fintype I] (X : Planes I W J) (w : W) (x : Vec I), intercept X w < 0 →
    hinge X w x = max 0 (violation X w x/(-intercept X w))

theorem hinge_gap : hinge_gap_stmt := by
  intro I W J _ X w x ht
  unfold hinge
  rw [feature, real_inner_smul_left,violation,inner_sub_right]
  congr 1
  have hn : intercept X w ≠ 0 := ht.ne
  change 1 - (intercept X w)⁻¹ * ⟪direction X w,x⟫ =
    (⟪direction X w,x⟫ - intercept X w) / (-intercept X w)
  field_simp
  ring

def hinge_distance_stmt : Prop :=
  ∀ (I W J : Type) [Fintype I] (X : Planes I W J) (w : W) (x y : Vec I), 1 ≤ ⟪feature X w,y⟫ →
    ‖feature X w‖ ≤ 1 → hinge X w x ≤ ‖x-y‖

theorem hinge_distance : hinge_distance_stmt := by
  intro I W J _ X w x y hy he
  apply max_le (norm_nonneg _)
  have h := (real_inner_le_norm (feature X w) (y-x)).trans
    (mul_le_of_le_one_left (norm_nonneg _) he)
  rw [inner_sub_right,norm_sub_rev] at h
  linarith only [h,hy]

def amplified_hinge_stmt : Prop :=
  ∀ (I W J : Type) [Fintype I] (X : Planes I W J) (w : W) (x : Vec I) (c L : ℝ),
    intercept X w < 0 → 0 < c → 0 < L →
    -intercept X w ≤ c*L → L^2 ≤ violation X w x → L/c ≤ hinge X w x

theorem amplified_hinge : amplified_hinge_stmt := by
  intro I W J _ X w x c L hi hc hl hb hv
  rw [hinge_gap I W J _ _ _ hi]
  apply le_trans _ (le_max_right _ _)
  rw [div_le_div_iff₀ hc (neg_pos.mpr hi)]
  linarith only [mul_le_mul_of_nonneg_left hb hl.le, mul_le_mul_of_nonneg_right hv hc.le]

def subset_hinge_stmt : Prop :=
  ∀ (I W J : Type) [Fintype I] (X : Planes I W J) (f t : Finset W) (x : Vec I) (u : ℝ),
    t ⊆ f → 0 ≤ u → (∀ w ∈ t, u ≤ hinge X w x) →
    (t.card:ℝ)*u^2 ≤ ∑ w ∈ f, hinge X w x^2

theorem subset_hinge : subset_hinge_stmt := by
  intro I W J _ X f t x u ht hu hh
  have h : ∑ _w ∈ t, u^2 ≤ ∑ w ∈ t, hinge X w x^2 :=
    Finset.sum_le_sum fun w hw => pow_le_pow_left₀ hu (hh w hw) 2
  rw [Finset.sum_const,nsmul_eq_mul] at h
  exact h.trans (Finset.sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => sq_nonneg _))

def extra_samples_stmt : Prop :=
  ∀ (I W J : Type) [Fintype I] (X : Planes I W J) (w : W) (x y : Vec I) (d : ℝ), 1 ≤ d →
    1 ≤ ⟪feature X w,y⟫ → ⟪feature X w,x⟫ ≤ 0 →
    1 ≤ ⟪d • feature X w,y⟫ ∧ hinge X w x ≤ max 0 (1-⟪d • feature X w,x⟫)

theorem extra_samples : extra_samples_stmt := by
  intro I W J _ X w x y d hd hy hx
  rw [real_inner_smul_left,real_inner_smul_left]
  have hs := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hd) hx
  refine ⟨one_le_mul_of_one_le_of_one_le hd hy, max_le_max le_rfl ?_⟩
  linarith only [hs]

-- The scalar and marker contributions for the first two depths in (25).
def initial_marker_stmt : Prop :=
  ∀ a z z' d e : ℝ, 4 ≤ a → -(a^2) ≤ z → -(a^2) ≤ z' →
    d ≤ a^2/8 → e ≤ a-1 →
    0 ≤ z+20*a*(a/4)+a*(1-a) ∧ 0 ≤ z'+20*a*(a/4)-a^2 ∧
    d+(a/4)^2-(a/2)*(a-a/2)-(a-1) ≤ 0 ∧ e-(a-1) ≤ 0 ∧
    -(a/2)*(a-a/2)+1 ≤ 0

theorem initial_marker : initial_marker_stmt := by
  intro a z z' d e ha hz hz' hd he
  refine ⟨?_,?_,?_,?_,?_⟩ <;> nlinarith

end Classification

/-! A finite witness to the support conditions. The two tasks have
opposite original coordinates. They share an actual starting point
and have different closest points. -/
section Example

def exampleClock : Clock where
  N := 1
  start := 0
  npos := by norm_num
  spos := le_rfl
  cap := 1
  horizon := by norm_num

def exampleParameters : Parameters where
  c := exampleClock
  b := fun _ => -1
  first := 2
  buffer := 1
  first_pos := by norm_num
  buffer_pos := by norm_num
  room := by intro i _; norm_num

def unitAxis : Vec (Fin 1) := WithLp.toLp 2 (fun _ => 1)

lemma axis_norm : ⟪unitAxis,unitAxis⟫ = 1 := by
  simp [unitAxis,PiLp.inner_apply]

def baseCoordinate : Option Bool → Vec (Fin 1)
  | none => 0
  | some false => unitAxis
  | some true => -unitAxis

def demo : Display (Fin 1) (Option Bool) (Option Bool) Bool where
  p := exampleParameters
  z := baseCoordinate
  label := id
  time := fun v => if v = none then 1 else 0
  src := fun _ => none
  dst := some
  earlier := by intro w; simp
  changed := by intro w; simp
  valid := by intro w; simp [exampleParameters,exampleClock]
  self := by
    intro w
    cases w <;> simp [baseCoordinate,exampleParameters,inner_neg_left,inner_neg_right,axis_norm]

def demo_bounds_stmt : Prop :=
  Estimates demo (fun _ _ => 0) ∧ distanceGain demo false true = 2

theorem demo_bounds : demo_bounds_stmt := by
  constructor
  · constructor
    · intro w v hv
      have hw : w = v := Option.some.inj hv
      subst v
      simp [distanceGain]
    · intro r hr s hs
      have er : r = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hr)
      have es : s = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hs)
      rw [er,es]
      simp [residual,credit]
    · intro r hr s hs
      have er : r = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hr)
      have es : s = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hs)
      rw [er,es]
      simp [tagCost,credit]
  · change ⟪(0:Vec (Fin 1))-unitAxis,-unitAxis-unitAxis⟫ = 2
    rw [zero_sub,inner_neg_left,inner_sub_right,inner_neg_right,axis_norm]
    norm_num

def two_actual_projections_stmt : Prop :=
  let o := (none : Option Bool)
  ‖fromRoot demo o o‖ = 1 ∧
    (∀ w, nearest (face demo (some w)) (fromRoot demo o o) (fromRoot demo o (some w))) ∧
    ∀ z ∈ face demo (some false), 0 < ‖fromRoot demo o (some true)-z‖^2

theorem two_actual_projections : two_actual_projections_stmt := by
  have h := path_projection (Fin 1) (Option Bool) (Option Bool) Bool demo _
    demo_bounds.1 none
  refine ⟨h.1,h.2,?_⟩
  intro z hz
  have hj : lastTask demo false ≠ lastTask demo true := by
    change some false ≠ some true
    decide
  have he : remaining demo false = remaining demo true := by
    simp [remaining,demo]
  have hi : 2 ≤ distanceGain demo false true + amp demo.p (remaining demo false)^2 := by
    rw [demo_bounds.2]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hs := squared_error (Fin 1) (Option Bool) (Option Bool) Bool demo none false true
    2 hj he (by norm_num) hi z hz
  by_contra! hn
  have hv := hn.antisymm (sq_nonneg _)
  change (2:ℝ)^2 ≤ startSize demo none * normalSize demo false *
    ‖fromRoot demo none (some true)-z‖^2 at hs
  rw [hv,mul_zero] at hs
  norm_num at hs

end Example

/-! A deterministic deletion index for an exchangeable finite ensemble.
An exchange of two future labels acts on the underlying sample space.
Only its action on the fixed prefix and the task now tested is needed.
All shifts are chosen after averaging over samples. -/
section Deletion

structure Ensemble (I W : Type) [Fintype I] [Fintype W] where
  weight : W → ℝ
  pos : ∀ w, 0 ≤ weight w
  total : (∑ w, weight w) = 1
  count : ℕ
  task : W → ℕ → Objective I
  state : W → ℕ → Vec I
  advances : ∀ w t, t < count → state w (t+1) = update (task w t) (state w t)
  swap : ∀ a t, a ≤ t → t < count → ∃ e : W ≃ W, ∀ w,
    weight (e w) = weight w ∧ state (e w) a = state w a ∧ task (e w) a = task w t

variable {I W : Type} [Fintype I] [Fintype W] (E : Ensemble I W)

def powerAt (t : ℕ) := ∑ w, E.weight w * ‖(E.task w t).grad (E.state w t)‖^2

def heldLoss (a t : ℕ) := ∑ w, E.weight w * (E.task w t).f (E.state w a)

def distAt (a t : ℕ) := ∑ w, E.weight w * ‖E.state w t-E.state w a‖^2

def lagBudget := ∑ t ∈ Finset.range E.count, (powerAt E t + 2*heldLoss E t t)

def held_equal_stmt : Prop :=
  ∀ (I W : Type) [Fintype I] [Fintype W] (E : Ensemble I W) (a t : ℕ), a ≤ t →
    t < E.count → heldLoss E a t = heldLoss E a a

theorem held_equal : held_equal_stmt := by
  intro I W _ _ E a t ha ht
  obtain ⟨e,he⟩ := E.swap a t ha ht
  unfold heldLoss
  apply Fintype.sum_equiv e
  intro w
  rw [(he w).1,(he w).2.1,(he w).2.2]

def one_lag_stmt : Prop :=
  ∀ (I W : Type) [Fintype I] [Fintype W] (E : Ensemble I W) (a t : ℕ), a ≤ t →
    t < E.count → distAt E a (t+1) ≤ distAt E a t + powerAt E t + 2*heldLoss E a a

theorem one_lag : one_lag_stmt := by
  intro I W _ _ E a t ha ht
  rw [← held_equal I W E a t ha ht]
  unfold distAt powerAt heldLoss
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro w _
  rw [E.advances w t ht]
  let F := E.task w t
  let x := E.state w t
  let y := E.state w a
  have hv := (root_bounds I F x).1
  have hp : 0 ≤ F.f x := (mul_nonneg (half_pos F.positive).le (sq_nonneg _)).trans hv
  have hu := mul_le_mul_of_nonneg_left (step_distance I F x y) (E.pos w)
  change E.weight w * ‖update F x-y‖^2 ≤ E.weight w * ‖x-y‖^2 +
    E.weight w * ‖F.grad x‖^2 + 2*(E.weight w * F.f y)
  linarith only [hu,mul_nonneg (E.pos w) hp]

def lag_block_stmt : Prop :=
  ∀ (I W : Type) [Fintype I] [Fintype W] (E : Ensemble I W) (a h : ℕ),
    a+h ≤ E.count →
    distAt E a (a+h) ≤ (∑ i ∈ Finset.range h, powerAt E (a+i)) + h*(2*heldLoss E a a)

theorem lag_block : lag_block_stmt := by
  intro I W _ _ E a h hh
  induction h with
  | zero => simp [distAt]
  | succ h ih =>
    rw [Finset.sum_range_succ, ← Nat.add_assoc]
    push_cast
    have hs := one_lag I W E a (a+h) (by omega) (by omega)
    linarith only [ih (by omega),hs]

def slide_sum_stmt : Prop :=
  ∀ (u : ℕ → ℝ) (n m j : ℕ), (∀ t, 0 ≤ u t) → j+n ≤ m →
    (∑ i ∈ Finset.range n, u (i+j)) ≤ ∑ i ∈ Finset.range m, u i

theorem slide_sum : slide_sum_stmt := by
  intro u n m j hu hn
  have h : ∑ i ∈ Finset.range (j+n), u i ≤ ∑ i ∈ Finset.range m, u i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) (fun i _ _ => hu i)
  rw [Finset.sum_range_add] at h
  simp_rw [Nat.add_comm _ j]
  exact (le_add_of_nonneg_left (Finset.sum_nonneg (fun i _ => hu i))).trans h

def deletion_total_stmt : Prop :=
  ∀ (I W : Type) [Fintype I] [Fintype W] (E : Ensemble I W) (n h : ℕ),
    0 < h → n+h ≤ E.count+1 →
    ∑ a ∈ Finset.range n, distAt E a (a+h) ≤ h*lagBudget E

theorem deletion_total : deletion_total_stmt := by
  intro I W _ _ E n h hh hn
  have hl : ∀ a, 0 ≤ 2*heldLoss E a a := by
    intro a
    apply mul_nonneg (by norm_num)
    apply Finset.sum_nonneg
    intro w _
    apply mul_nonneg (E.pos w)
    let F := E.task w a
    have hv := (root_bounds I F (E.state w a)).1
    exact (mul_nonneg (half_pos F.positive).le (sq_nonneg _)).trans hv
  have hp : ∀ i, 0 ≤ powerAt E i := fun i =>
    Finset.sum_nonneg fun w _ => mul_nonneg (E.pos w) (sq_nonneg _)
  have ht := Finset.sum_le_sum (s := Finset.range n) (fun a ha =>
    lag_block I W E a h (by have := Finset.mem_range.mp ha; omega))
  refine ht.trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_comm, ← Finset.mul_sum]
  unfold lagBudget
  rw [Finset.sum_add_distrib, mul_add]
  apply add_le_add
  · have he := Finset.sum_le_sum (s := Finset.range h) (fun i hi =>
      slide_sum (powerAt E) n E.count i hp (by have := Finset.mem_range.mp hi; omega))
    rwa [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at he
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : n ≤ E.count))
      (fun i _ _ => hl i)

def deterministic_start_stmt : Prop :=
  ∀ (I W : Type) [Fintype I] [Fintype W] (E : Ensemble I W) (q h : ℕ),
    0 < h → h ≤ q → q ≤ E.count →
    ∃ a, a+h ≤ q ∧ distAt E a (a+h) ≤ h*lagBudget E / ((q-h+1:ℕ):ℝ)

theorem deterministic_start : deterministic_start_stmt := by
  intro I W _ _ E q h hh hq hm
  let f := fun i : ℕ => distAt E (i-1) ((i-1)+h)
  have he : (∑ j ∈ Finset.range (q-h+1), f (j+1)) ≤ h*lagBudget E := by
    simpa only [f,Nat.add_sub_cancel] using
      deletion_total I W E (q-h+1) h hh (by omega)
  obtain ⟨K,hk,hu,hc⟩ := cheap_column f (q-h+1) (h*lagBudget E) (by omega) he
  exact ⟨K-1,by omega,hc⟩

def after_delete (w : W) (a h : ℕ) : ℕ → Vec I
  | 0 => E.state w a
  | i+1 => update (E.task w (a+h+i)) (after_delete w a h i)

def suffix_energy_stmt : Prop :=
  ∀ (I W : Type) [Fintype I] [Fintype W] (E : Ensemble I W) (w : W) (a h n : ℕ),
    a+h+n ≤ E.count →
    ‖E.state w (a+h+n) - after_delete E w a h n‖^2 +
    (∑ i ∈ Finset.range n, (2*(E.task w (a+h+i)).α-1) *
     ‖(E.task w (a+h+i)).grad (E.state w (a+h+i)) -
      (E.task w (a+h+i)).grad (after_delete E w a h i)‖^2) ≤
    ‖E.state w (a+h) - E.state w a‖^2

theorem suffix_energy : suffix_energy_stmt := by
  intro I W _ _ E w a h n hn
  refine path_evolution I (fun i => E.task w (a+h+i)) (fun i => E.state w (a+h+i))
    (after_delete E w a h) n ?_ ?_
  · intro i hi
    exact E.advances w (a+h+i) (by omega)
  · intro i _
    rw [after_delete]

def per_step_budget_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (F : Objective I) (x : Vec I) (τ : ℝ),
    0 < τ → τ ≤ 1 → τ ≤ 2*F.α-1 →
    τ*(‖F.grad x‖^2 + 2*F.f x) ≤ 2*(‖x‖^2 - ‖update F x‖^2)

theorem per_step_budget : per_step_budget_stmt := by
  intro I _ F x τ hp hc ht
  have h1 : τ ≤ min 1 (2-1/F.α) := by
    refine le_min hc ?_
    apply le_sub_comm.mp
    rw [div_le_iff₀ F.positive]
    by_cases hα : F.α ≤ 1
    · linarith only [ht,mul_nonneg hp.le (sub_nonneg.mpr hα)]
    · linarith only [hα, mul_nonneg (sub_nonneg.mpr hc) F.positive.le]
  have h2 := mul_le_mul_of_nonneg_right ht (sq_nonneg ‖F.grad x‖)
  have h3 := mul_le_mul_of_nonneg_right h1
    ((mul_nonneg (half_pos F.positive).le (sq_nonneg _)).trans (root_bounds I F x).1)
  linarith only [h2,h3,step_variation I F x,descent I F x]

def stableFor (τ : ℝ) :=
  ∀ w i, i < E.count → τ ≤ 2*(E.task w i).α-1

def initialMass := ∑ w, E.weight w * ‖E.state w 0‖^2

def lag_budget_stmt : Prop :=
  ∀ (I W : Type) [Fintype I] [Fintype W] (E : Ensemble I W)
    (τ : ℝ), 0 < τ → τ ≤ 1 → stableFor E τ → τ * lagBudget E ≤ 2 * initialMass E

theorem lag_budget : lag_budget_stmt := by
  intro I W _ _ E τ hp hc ht
  have hw : ∀ w, τ*(∑ i ∈ Finset.range E.count,
      (‖(E.task w i).grad (E.state w i)‖^2+2*(E.task w i).f (E.state w i))) ≤
        2*‖E.state w 0‖^2 := by
    intro w
    have hs := Finset.sum_le_sum (s := Finset.range E.count) (fun i hi =>
      per_step_budget I (E.task w i) (E.state w i) τ hp hc (ht w i (Finset.mem_range.mp hi)))
    rw [← Finset.mul_sum,← Finset.mul_sum] at hs
    have he : (∑ i ∈ Finset.range E.count,
        (‖E.state w i‖^2 - ‖update (E.task w i) (E.state w i)‖^2)) =
        ‖E.state w 0‖^2 - ‖E.state w E.count‖^2 := by
      rw [← Finset.sum_range_sub' (fun i => ‖E.state w i‖^2)]
      apply Finset.sum_congr rfl
      intro i hi
      rw [E.advances w i (Finset.mem_range.mp hi)]
    rw [he] at hs
    linarith only [hs,sq_nonneg ‖E.state w E.count‖]
  unfold lagBudget initialMass powerAt heldLoss
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro w _
  have hd := mul_le_mul_of_nonneg_left (hw w) (E.pos w)
  rw [← Finset.mul_sum]
  refine le_trans ?_ (hd.trans_eq (by ring))
  rw [mul_left_comm (E.weight w),Finset.mul_sum (a := E.weight w)]
  apply mul_le_mul_of_nonneg_left _ hp.le
  apply le_of_eq
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

def delete_bound_stmt : Prop :=
  ∀ (I W : Type) [Fintype I] [Fintype W] (E : Ensemble I W)
    (q h : ℕ) (τ : ℝ), 0 < τ → τ ≤ 1 → stableFor E τ →
    0 < h → h ≤ q → q ≤ E.count →
    ∃ a, a+h ≤ q ∧ ∀ n, a+h+n ≤ E.count →
      τ*((q-h+1:ℕ):ℝ) * (∑ w, E.weight w *
        ‖E.state w (a+h+n)-after_delete E w a h n‖^2) ≤ 2*h*initialMass E

theorem delete_bound : delete_bound_stmt := by
  intro I W _ _ E q h τ hp hc ht hh hq hm
  obtain ⟨a,ha,hd⟩ := deterministic_start I W E q h hh hq hm
  refine ⟨a,ha,?_⟩
  intro n hn
  have hu : ∑ w, E.weight w * ‖E.state w (a+h+n)-after_delete E w a h n‖^2 ≤
      distAt E a (a+h) := by
    apply Finset.sum_le_sum
    intro w _
    apply mul_le_mul_of_nonneg_left _ (E.pos w)
    apply le_trans _ (suffix_energy I W E w a h n hn)
    apply le_add_of_nonneg_right
    refine Finset.sum_nonneg ?_
    intro i hi
    have hi' := Finset.mem_range.mp hi
    exact mul_nonneg (hp.le.trans (ht w _ (by omega))) (sq_nonneg _)
  have hj := (le_div_iff₀ (by positivity : (0:ℝ) < (↑(q-h+1:ℕ)))).mp (hu.trans hd)
  linarith only [mul_le_mul_of_nonneg_left hj hp.le,
    mul_le_mul_of_nonneg_left (lag_budget I W E τ hp hc ht) (Nat.cast_nonneg (α := ℝ) h)]

end Deletion

end

end ConicHistories

-- Public statement comparisons and dependency reports.
example : ConicHistories.height_step_stmt := ConicHistories.height_step
#print axioms ConicHistories.height_step
example : ConicHistories.slope_floor_stmt := ConicHistories.slope_floor
#print axioms ConicHistories.slope_floor
example : ConicHistories.slope_range_stmt := ConicHistories.slope_range
#print axioms ConicHistories.slope_range
example : ConicHistories.drift_step_stmt := ConicHistories.drift_step
#print axioms ConicHistories.drift_step
example : ConicHistories.tag_floor_stmt := ConicHistories.tag_floor
#print axioms ConicHistories.tag_floor
example : ConicHistories.tag_square_stmt := ConicHistories.tag_square
#print axioms ConicHistories.tag_square
example : ConicHistories.tag_floor_root_stmt := ConicHistories.tag_floor_root
#print axioms ConicHistories.tag_floor_root
example : ConicHistories.tag_step_stmt := ConicHistories.tag_step
#print axioms ConicHistories.tag_step
example : ConicHistories.buffer_floor_stmt := ConicHistories.buffer_floor
#print axioms ConicHistories.buffer_floor
example : ConicHistories.shift_equation_stmt := ConicHistories.shift_equation
#print axioms ConicHistories.shift_equation
example : ConicHistories.offset_step_stmt := ConicHistories.offset_step
#print axioms ConicHistories.offset_step
example : ConicHistories.offset_backward_stmt := ConicHistories.offset_backward
#print axioms ConicHistories.offset_backward
example : ConicHistories.offset_forward_stmt := ConicHistories.offset_forward
#print axioms ConicHistories.offset_forward
example : ConicHistories.both_directions_stmt := ConicHistories.both_directions
#print axioms ConicHistories.both_directions
example : ConicHistories.strict_credit_stmt := ConicHistories.strict_credit
#print axioms ConicHistories.strict_credit
example : ConicHistories.no_offset_at_tie_stmt := ConicHistories.no_offset_at_tie
#print axioms ConicHistories.no_offset_at_tie
example : ConicHistories.extend_inner_stmt := ConicHistories.extend_inner
#print axioms ConicHistories.extend_inner
example : ConicHistories.lifted_inner_stmt := ConicHistories.lifted_inner
#print axioms ConicHistories.lifted_inner
example : ConicHistories.lifted_size_stmt := ConicHistories.lifted_size
#print axioms ConicHistories.lifted_size
example : ConicHistories.jump_cross_stmt := ConicHistories.jump_cross
#print axioms ConicHistories.jump_cross
example : ConicHistories.exact_self_stmt := ConicHistories.exact_self
#print axioms ConicHistories.exact_self
example : ConicHistories.same_label_stmt := ConicHistories.same_label
#print axioms ConicHistories.same_label
example : ConicHistories.different_label_stmt := ConicHistories.different_label
#print axioms ConicHistories.different_label
example : ConicHistories.jump_size_stmt := ConicHistories.jump_size
#print axioms ConicHistories.jump_size
example : ConicHistories.homogeneous_stmt := ConicHistories.homogeneous
#print axioms ConicHistories.homogeneous
example : ConicHistories.closed_planes_stmt := ConicHistories.closed_planes
#print axioms ConicHistories.closed_planes
example : ConicHistories.convex_planes_stmt := ConicHistories.convex_planes
#print axioms ConicHistories.convex_planes
example : ConicHistories.min_distance_stmt := ConicHistories.min_distance
#print axioms ConicHistories.min_distance
example : ConicHistories.scaled_projection_stmt := ConicHistories.scaled_projection
#print axioms ConicHistories.scaled_projection
example : ConicHistories.violated_plane_stmt := ConicHistories.violated_plane
#print axioms ConicHistories.violated_plane
example : ConicHistories.contact_stmt := ConicHistories.contact
#print axioms ConicHistories.contact
example : ConicHistories.shared_task_stmt := ConicHistories.shared_task
#print axioms ConicHistories.shared_task
example : ConicHistories.crossed_task_stmt := ConicHistories.crossed_task
#print axioms ConicHistories.crossed_task
example : ConicHistories.contains_node_stmt := ConicHistories.contains_node
#print axioms ConicHistories.contains_node
example : ConicHistories.projects_stmt := ConicHistories.projects
#print axioms ConicHistories.projects
example : ConicHistories.start_identity_stmt := ConicHistories.start_identity
#print axioms ConicHistories.start_identity
example : ConicHistories.normal_identity_stmt := ConicHistories.normal_identity
#print axioms ConicHistories.normal_identity
example : ConicHistories.unit_start_stmt := ConicHistories.unit_start
#print axioms ConicHistories.unit_start
example : ConicHistories.path_projection_stmt := ConicHistories.path_projection
#print axioms ConicHistories.path_projection
example : ConicHistories.scaled_error_stmt := ConicHistories.scaled_error
#print axioms ConicHistories.scaled_error
example : ConicHistories.squared_error_stmt := ConicHistories.squared_error
#print axioms ConicHistories.squared_error
example : ConicHistories.logarithmic_gap_stmt := ConicHistories.logarithmic_gap
#print axioms ConicHistories.logarithmic_gap
example : ConicHistories.ramp_accounting_stmt := ConicHistories.ramp_accounting
#print axioms ConicHistories.ramp_accounting
example : ConicHistories.balance_succ_stmt := ConicHistories.balance_succ
#print axioms ConicHistories.balance_succ
example : ConicHistories.singleton_energy_stmt := ConicHistories.singleton_energy
#print axioms ConicHistories.singleton_energy
example : ConicHistories.cutoff_center_stmt := ConicHistories.cutoff_center
#print axioms ConicHistories.cutoff_center
example : ConicHistories.cutoff_second_stmt := ConicHistories.cutoff_second
#print axioms ConicHistories.cutoff_second
example : ConicHistories.factor_label_stmt := ConicHistories.factor_label
#print axioms ConicHistories.factor_label
example : ConicHistories.energy_slice_stmt := ConicHistories.energy_slice
#print axioms ConicHistories.energy_slice
example : ConicHistories.block_energy_stmt := ConicHistories.block_energy
#print axioms ConicHistories.block_energy
example : ConicHistories.passive_energy_stmt := ConicHistories.passive_energy
#print axioms ConicHistories.passive_energy
example : ConicHistories.terminal_capacity_stmt := ConicHistories.terminal_capacity
#print axioms ConicHistories.terminal_capacity
example : ConicHistories.charge_prefixes_stmt := ConicHistories.charge_prefixes
#print axioms ConicHistories.charge_prefixes
example : ConicHistories.coupled_capacity_stmt := ConicHistories.coupled_capacity
#print axioms ConicHistories.coupled_capacity
example : ConicHistories.completed_variation_stmt := ConicHistories.completed_variation
#print axioms ConicHistories.completed_variation
example : ConicHistories.change_inequality_stmt := ConicHistories.change_inequality
#print axioms ConicHistories.change_inequality
example : ConicHistories.one_word_stmt := ConicHistories.one_word
#print axioms ConicHistories.one_word
example : ConicHistories.mark_image_stmt := ConicHistories.mark_image
#print axioms ConicHistories.mark_image
example : ConicHistories.stretch_budget_stmt := ConicHistories.stretch_budget
#print axioms ConicHistories.stretch_budget
example : ConicHistories.word_time_stmt := ConicHistories.word_time
#print axioms ConicHistories.word_time
example : ConicHistories.coordinate_penalty_stmt := ConicHistories.coordinate_penalty
#print axioms ConicHistories.coordinate_penalty
example : ConicHistories.row_drift_stmt := ConicHistories.row_drift
#print axioms ConicHistories.row_drift
example : ConicHistories.small_slice_stmt := ConicHistories.small_slice
#print axioms ConicHistories.small_slice
example : ConicHistories.cheap_column_stmt := ConicHistories.cheap_column
#print axioms ConicHistories.cheap_column
example : ConicHistories.finite_telescope_stmt := ConicHistories.finite_telescope
#print axioms ConicHistories.finite_telescope
example : ConicHistories.summed_toll_stmt := ConicHistories.summed_toll
#print axioms ConicHistories.summed_toll
example : ConicHistories.row_positive_stmt := ConicHistories.row_positive
#print axioms ConicHistories.row_positive
example : ConicHistories.truncated_time_stmt := ConicHistories.truncated_time
#print axioms ConicHistories.truncated_time
example : ConicHistories.fixed_time_stmt := ConicHistories.fixed_time
#print axioms ConicHistories.fixed_time
example : ConicHistories.choose_threshold_stmt := ConicHistories.choose_threshold
#print axioms ConicHistories.choose_threshold
example : ConicHistories.stability_factor_stmt := ConicHistories.stability_factor
#print axioms ConicHistories.stability_factor
example : ConicHistories.three_halves_stmt := ConicHistories.three_halves
#print axioms ConicHistories.three_halves
example : ConicHistories.quadratic_rate_stmt := ConicHistories.quadratic_rate
#print axioms ConicHistories.quadratic_rate
example : ConicHistories.support_value_stmt := ConicHistories.support_value
#print axioms ConicHistories.support_value
example : ConicHistories.max_nonnegative_stmt := ConicHistories.max_nonnegative
#print axioms ConicHistories.max_nonnegative
example : ConicHistories.origin_zero_stmt := ConicHistories.origin_zero
#print axioms ConicHistories.origin_zero
example : ConicHistories.active_plane_stmt := ConicHistories.active_plane
#print axioms ConicHistories.active_plane
example : ConicHistories.minimum_zero_stmt := ConicHistories.minimum_zero
#print axioms ConicHistories.minimum_zero
example : ConicHistories.complete_square_stmt := ConicHistories.complete_square
#print axioms ConicHistories.complete_square
example : ConicHistories.plane_decomposition_stmt := ConicHistories.plane_decomposition
#print axioms ConicHistories.plane_decomposition
example : ConicHistories.envelope_bounds_stmt := ConicHistories.envelope_bounds
#print axioms ConicHistories.envelope_bounds
example : ConicHistories.attained_update_stmt := ConicHistories.attained_update
#print axioms ConicHistories.attained_update
example : ConicHistories.derivative_bound_stmt := ConicHistories.derivative_bound
#print axioms ConicHistories.derivative_bound
example : ConicHistories.strengthened_tangent_stmt := ConicHistories.strengthened_tangent
#print axioms ConicHistories.strengthened_tangent
example : ConicHistories.root_bounds_stmt := ConicHistories.root_bounds
#print axioms ConicHistories.root_bounds
example : ConicHistories.mean_contracts_stmt := ConicHistories.mean_contracts
#print axioms ConicHistories.mean_contracts
example : ConicHistories.origin_progress_stmt := ConicHistories.origin_progress
#print axioms ConicHistories.origin_progress
example : ConicHistories.descent_stmt := ConicHistories.descent
#print axioms ConicHistories.descent
example : ConicHistories.step_distance_stmt := ConicHistories.step_distance
#print axioms ConicHistories.step_distance
example : ConicHistories.step_variation_stmt := ConicHistories.step_variation
#print axioms ConicHistories.step_variation
example : ConicHistories.gradient_change_stmt := ConicHistories.gradient_change
#print axioms ConicHistories.gradient_change
example : ConicHistories.path_evolution_stmt := ConicHistories.path_evolution
#print axioms ConicHistories.path_evolution
example : ConicHistories.unit_halfspace_stmt := ConicHistories.unit_halfspace
#print axioms ConicHistories.unit_halfspace
example : ConicHistories.task_feasible_stmt := ConicHistories.task_feasible
#print axioms ConicHistories.task_feasible
example : ConicHistories.common_classifier_stmt := ConicHistories.common_classifier
#print axioms ConicHistories.common_classifier
example : ConicHistories.margin_projection_stmt := ConicHistories.margin_projection
#print axioms ConicHistories.margin_projection
example : ConicHistories.unit_feature_stmt := ConicHistories.unit_feature
#print axioms ConicHistories.unit_feature
example : ConicHistories.hinge_gap_stmt := ConicHistories.hinge_gap
#print axioms ConicHistories.hinge_gap
example : ConicHistories.hinge_distance_stmt := ConicHistories.hinge_distance
#print axioms ConicHistories.hinge_distance
example : ConicHistories.amplified_hinge_stmt := ConicHistories.amplified_hinge
#print axioms ConicHistories.amplified_hinge
example : ConicHistories.subset_hinge_stmt := ConicHistories.subset_hinge
#print axioms ConicHistories.subset_hinge
example : ConicHistories.extra_samples_stmt := ConicHistories.extra_samples
#print axioms ConicHistories.extra_samples
example : ConicHistories.initial_marker_stmt := ConicHistories.initial_marker
#print axioms ConicHistories.initial_marker
example : ConicHistories.demo_bounds_stmt := ConicHistories.demo_bounds
#print axioms ConicHistories.demo_bounds
example : ConicHistories.two_actual_projections_stmt := ConicHistories.two_actual_projections
#print axioms ConicHistories.two_actual_projections
example : ConicHistories.held_equal_stmt := ConicHistories.held_equal
#print axioms ConicHistories.held_equal
example : ConicHistories.one_lag_stmt := ConicHistories.one_lag
#print axioms ConicHistories.one_lag
example : ConicHistories.lag_block_stmt := ConicHistories.lag_block
#print axioms ConicHistories.lag_block
example : ConicHistories.slide_sum_stmt := ConicHistories.slide_sum
#print axioms ConicHistories.slide_sum
example : ConicHistories.deletion_total_stmt := ConicHistories.deletion_total
#print axioms ConicHistories.deletion_total
example : ConicHistories.deterministic_start_stmt := ConicHistories.deterministic_start
#print axioms ConicHistories.deterministic_start
example : ConicHistories.suffix_energy_stmt := ConicHistories.suffix_energy
#print axioms ConicHistories.suffix_energy
example : ConicHistories.per_step_budget_stmt := ConicHistories.per_step_budget
#print axioms ConicHistories.per_step_budget
example : ConicHistories.lag_budget_stmt := ConicHistories.lag_budget
#print axioms ConicHistories.lag_budget
example : ConicHistories.delete_bound_stmt := ConicHistories.delete_bound
#print axioms ConicHistories.delete_bound

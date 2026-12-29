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
# Learning with changing episode starts

The rows in a layer are indexed by assigned episodes, padded after absorption.
The transport matrix sends a current visit to the preceding stage of visits.
Its rows need not have unit mass. An empty row represents a cold start.
The two update inequalities are separate. The chosen lower score need not
maximize the lower table, and upper and lower estimates may cross.

We bound energy without calibration. Given one-sided value comparisons,
we also bound the excess of observed gaps on any subset of episodes.
The sampling and concentration arguments are in the manuscript.
-/

open Finset
namespace MovingStarts
noncomputable section

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Fin n → Vec n

def dot {n} (p x : Vec n) := ∑ j, p j * x j
def energy {n} (x : Vec n) := ∑ i, x i ^ 2

structure Flow {n} (p : Mat n) (r : ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ p i j
  outflow : ∀ i, ∑ j, p i j ≤ 1
  inflow : ∀ j, ∑ i, p i j ≤ r

structure Layer (n : ℕ) where
  upper : Vec n
  lower : Vec n
  greedy : Vec n
  base : Vec n
  bonus : Vec n
  link : Mat n
  optimal : Vec n
  chosen : Vec n

def width {n} (a : Layer n) : Vec n := fun i => max 0 (a.upper i - a.lower i)
def gap {n} (a : Layer n) : Vec n := fun i => a.optimal i - a.chosen i

structure Backup {n} (a b : Layer n) (r : ℝ) : Prop where
  valid : Flow a.link r
  zero : ∀ i, 0 ≤ a.bonus i
  select : ∀ i, a.greedy i = a.upper i
  compare : ∀ i, a.lower i ≤ a.base i
  top : ∀ i, a.upper i ≤ dot (a.link i) b.greedy + a.bonus i
  bottom : ∀ i, dot (a.link i) b.base - a.bonus i ≤ a.lower i

structure Calibrated {n} (a : Layer n) (W : ℝ) : Prop where
  optimistic : ∀ i, a.optimal i ≤ a.upper i + 4*W
  pessimistic : ∀ i, a.lower i ≤ a.chosen i + 2*W

def dot_shift_stmt : Prop :=
  ∀ {n} (p x y : Vec n), dot p x - dot p y = dot p (fun j => x j - y j)

theorem dot_shift : dot_shift_stmt := by
  intro n p x y
  simp only [dot, mul_sub, sum_sub_distrib]

def dot_mono_stmt : Prop :=
  ∀ {n} {p x y : Vec n}, (∀ j, 0 ≤ p j) → (∀ j, x j ≤ y j) → dot p x ≤ dot p y

theorem dot_mono : dot_mono_stmt := by
  intro n p x y hp hxy
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hxy j) (hp j)

def dot_positive_stmt : Prop :=
  ∀ {n} {p x : Vec n}, (∀ j, 0 ≤ p j) → (∀ j, 0 ≤ x j) → 0 ≤ dot p x

theorem dot_positive : dot_positive_stmt := by
  intro n p x hp hx
  exact sum_nonneg fun j _ => mul_nonneg (hp j) (hx j)

def row_square_stmt : Prop :=
  ∀ {n} {p : Vec n}, (∀ j, 0 ≤ p j) → (∑ j, p j) ≤ 1 →
    ∀ x : Vec n, dot p x ^ 2 ≤ dot p (fun j => x j ^ 2)

theorem row_square : row_square_stmt := by
  intro n p hp hs x
  unfold dot
  have hc := sum_sq_le_sum_mul_sum_of_sq_eq_mul (r := fun j => p j * x j)
    (f := p) (g := fun j => p j * x j ^ 2) univ (fun j _ => hp j)
    (fun j _ => mul_nonneg (hp j) (sq_nonneg _)) (fun j _ => by ring)
  exact hc.trans (mul_le_of_le_one_left
    (sum_nonneg fun j _ => mul_nonneg (hp j) (sq_nonneg _)) hs)

def column_sum_stmt : Prop :=
  ∀ {n} (p : Mat n) (x : Vec n),
    (∑ i, dot (p i) x) = ∑ j, (∑ i, p i j) * x j

theorem column_sum : column_sum_stmt := by
  intro n p x
  unfold dot
  rw [sum_comm]
  simp only [sum_mul]

def transport_stmt : Prop :=
  ∀ {n} {p : Mat n} {r : ℝ}, Flow p r → ∀ x : Vec n,
    energy (fun i => dot (p i) x) ≤ r * energy x

theorem transport : transport_stmt := by
  intro n p r hp x
  calc
    _ ≤ ∑ i, dot (p i) (fun j => x j ^ 2) :=
      sum_le_sum fun i _ => row_square (hp.nonneg i) (hp.outflow i) x
    _ = ∑ j, (∑ i, p i j) * x j ^ 2 := column_sum p _
    _ ≤ ∑ j, r * x j ^ 2 :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hp.inflow j) (sq_nonneg _)
    _ = _ := (mul_sum univ _ _).symm

def width_nonnegative_stmt : Prop :=
  ∀ {n} (a : Layer n) i, 0 ≤ width a i

theorem width_nonnegative : width_nonnegative_stmt := by
  intro n a i
  exact le_max_left _ _

def state_width_stmt : Prop :=
  ∀ {n} {a b : Layer n} {r}, Backup a b r →
    ∀ i, a.greedy i - a.base i ≤ width a i

theorem state_width : state_width_stmt := by
  intro n a b r hb i
  rw [hb.select i]
  exact (sub_le_sub_left (hb.compare i) _).trans (le_max_right _ _)

def link_width_stmt : Prop :=
  ∀ {n} {a b : Layer n} {r}, Backup a b r →
    (∀ j, b.greedy j - b.base j ≤ width b j) →
    ∀ i, width a i ≤ dot (a.link i) (width b) + 2*a.bonus i

theorem link_width : link_width_stmt := by
  intro n a b r ha hnext i
  have h0 := dot_positive (ha.valid.nonneg i) (width_nonnegative b)
  have hsub : dot (a.link i) b.greedy - dot (a.link i) b.base ≤
      dot (a.link i) (width b) := by
    rw [dot_shift]
    exact dot_mono (ha.valid.nonneg i) hnext
  apply max_le
  · linarith [ha.zero i]
  · linarith [ha.top i, ha.bottom i]

def perturb_stmt : Prop :=
  ∀ {H b w t : ℝ}, 0 < H → 0 ≤ w → w ≤ t + 2*b →
    w ^ 2 ≤ (1+1/H)*t^2 + 4*(1+H)*b^2

theorem perturb : perturb_stmt := by
  intro H b w t hp hw hs
  have h := pow_le_pow_left₀ hw hs 2
  refine h.trans ?_
  have hz : H * ((1 + 1/H) * t^2 + 4*(1+H)*b^2 - (t+2*b)^2) =
      (t - 2*H*b)^2 := by
    field_simp
    ring
  apply le_of_mul_le_mul_left _ hp
  linarith only [hz, sq_nonneg (t - 2*H*b)]

def rate (H : ℕ) : ℝ := 1+1/(H : ℝ)

def rate_one_stmt : Prop := ∀ H, 1 ≤ rate H

theorem rate_one : rate_one_stmt := by
  intro H
  unfold rate
  exact le_add_of_nonneg_right (by positivity)

def rate_ok_stmt : Prop := ∀ H, 0 ≤ rate H

theorem rate_ok : rate_ok_stmt := by
  intro H
  exact le_trans zero_le_one (rate_one H)

def layer_bound_stmt : Prop :=
  ∀ {n H : ℕ} {a b : Layer n}, 0 < H → Backup a b (rate H) →
    (∀ j, b.greedy j - b.base j ≤ width b j) →
    energy (width a) ≤ rate H ^ 2 * energy (width b) +
      4*(1+(H : ℝ))*energy a.bonus

theorem layer_bound : layer_bound_stmt := by
  intro n H a b hH ha hb
  have hp : (0 : ℝ) < H := by exact_mod_cast hH
  let t : Vec n := fun i => dot (a.link i) (width b)
  have ht : energy t ≤ rate H * energy (width b) := transport ha.valid _
  calc
    _ ≤ ∑ i, (rate H * (t i)^2 + 4*(1+(H : ℝ))*a.bonus i^2) :=
      sum_le_sum fun i _ => perturb hp (width_nonnegative a i) (link_width ha hb i)
    _ = rate H * energy t + 4*(1+(H : ℝ))*energy a.bonus := by
      simp only [energy, sum_add_distrib, mul_sum]
    _ ≤ rate H * (rate H * energy (width b)) + 4*(1+(H : ℝ))*energy a.bonus :=
      add_le_add (mul_le_mul_of_nonneg_left ht (rate_ok H)) le_rfl
    _ = _ := by ring

def rate_horizon_stmt : Prop :=
  ∀ {H : ℕ}, 0 < H → (rate H ^ 2) ^ H ≤ Real.exp 2

theorem rate_horizon : rate_horizon_stmt := by
  intro H hh
  have hp : (0 : ℝ) < H := by exact_mod_cast hh
  have hr : rate H ≤ Real.exp (1/(H : ℝ)) := by
    unfold rate
    rw [add_comm]
    exact Real.add_one_le_exp _
  calc
    _ ≤ (Real.exp (1/(H : ℝ)) ^ 2) ^ H :=
      pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (rate_ok H) hr 2) H
    _ = Real.exp 2 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, ← Real.exp_nat_mul,
        show (H : ℝ)*(1/H) = 1 by field_simp, sq, ← Real.exp_add]
      norm_num

def propagate_stmt : Prop :=
  ∀ {H : ℕ} {c K : ℝ} {e : ℕ → ℝ}, 1 ≤ c → 0 ≤ K → e H = 0 →
    (∀ i, i < H → e i ≤ c*e (i+1) + K) →
    ∀ m i : ℕ, i + m = H → e i ≤ (m : ℝ) * c^m * K

theorem propagate : propagate_stmt := by
  intro H c K e hc hK hend hstep m
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  induction m with
  | zero =>
    intro i hi
    rw [Nat.add_zero] at hi
    subst i
    simp [hend]
  | succ m ih =>
    intro i hi
    have ha : i+1+m = H := by omega
    have hb := mul_le_mul_of_nonneg_left (ih (i+1) ha) hc0
    have hp := mul_le_mul_of_nonneg_right (one_le_pow₀ hc (n := m+1)) hK
    refine (hstep i (by omega)).trans ?_
    rw [Nat.cast_succ]
    rw [pow_succ] at hp ⊢
    linarith only [hp, hb]

def total_energy (n H : ℕ) (a : ℕ → Layer n) :=
  ∑ h ∈ range H, energy (width (a h))

def cap (H : ℕ) (K : ℝ) :=
  (H : ℝ)^2 * Real.exp 2 * (4*(1+H)*K)

structure Trace {n} (H : ℕ) (a : ℕ → Layer n) (K : ℝ) : Prop where
  positive : 0 < H
  nonneg : 0 ≤ K
  tail : ∀ i, (a H).upper i = (a H).lower i
  settled : ∀ i, (a H).greedy i = (a H).base i
  step : ∀ h, h < H → Backup (a h) (a (h+1)) (rate H)
  cost : ∀ h, h < H → energy (a h).bonus ≤ K

def terminal_width_stmt : Prop :=
  ∀ {n H} {a : ℕ → Layer n} {K}, Trace H a K → energy (width (a H)) = 0

theorem terminal_width : terminal_width_stmt := by
  intro n H a K ht
  simp [energy, width, ht.tail]

def any_width_stmt : Prop :=
  ∀ {n H} {a : ℕ → Layer n} {K}, Trace H a K →
    ∀ h, h ≤ H → ∀ i, (a h).greedy i - (a h).base i ≤ width (a h) i

theorem any_width : any_width_stmt := by
  intro n H a K ht h hh i
  rcases hh.eq_or_lt with he | hl
  · subst h
    rw [ht.settled, sub_self]
    exact width_nonnegative _ _
  · exact state_width (ht.step h hl) i

def energy_step_stmt : Prop :=
  ∀ {n H} {a : ℕ → Layer n} {K}, Trace H a K → ∀ h, h < H →
    energy (width (a h)) ≤ rate H ^ 2 * energy (width (a (h+1))) +
      4*(1+(H : ℝ))*K

theorem energy_step : energy_step_stmt := by
  intro n H a K ht h hh
  exact (layer_bound ht.positive (ht.step h hh) (any_width ht (h+1) hh)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (ht.cost h hh) (by positivity)))

def energy_uniform_stmt : Prop :=
  ∀ {n H} {a : ℕ → Layer n} {K}, Trace H a K → ∀ h, h < H →
    energy (width (a h)) ≤ (H : ℝ)*Real.exp 2*(4*(1+H)*K)

theorem energy_uniform : energy_uniform_stmt := by
  intro n H a K ht h hh
  have hc : 1 ≤ rate H ^ 2 := one_le_pow₀ (rate_one H)
  have hk := ht.nonneg
  have hK : 0 ≤ 4*(1+(H : ℝ))*K := by positivity
  have hx := propagate (e := fun i => energy (width (a i))) hc hK (terminal_width ht)
    (energy_step ht) (H-h) h (by omega)
  have hp : (rate H ^ 2) ^ (H-h) ≤ Real.exp 2 :=
    (pow_le_pow_right₀ hc (Nat.sub_le H h)).trans (rate_horizon ht.positive)
  have hs : ((H-h : ℕ) : ℝ) ≤ H := by exact_mod_cast Nat.sub_le H h
  exact hx.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hs hp (by positivity) (by positivity)) hK)

def energy_all_stmt : Prop :=
  ∀ {n H} {a : ℕ → Layer n} {K}, Trace H a K → total_energy n H a ≤ cap H K

theorem energy_all : energy_all_stmt := by
  intro n H a K ht
  calc
    _ ≤ ∑ _h ∈ range H, (H : ℝ)*Real.exp 2*(4*(1+(H : ℝ))*K) :=
      sum_le_sum fun h hh => energy_uniform ht h (mem_range.mp hh)
    _ = _ := by
      rw [sum_const, card_range, nsmul_eq_mul]
      unfold cap
      ring

def calibrated_gap_stmt : Prop :=
  ∀ {n} {a : Layer n} {W}, Calibrated a W →
    ∀ i, gap a i - 6*W ≤ width a i

theorem calibrated_gap : calibrated_gap_stmt := by
  intro n a W ha i
  unfold gap width
  refine le_trans ?_ (le_max_right _ _)
  linarith only [ha.optimistic i, ha.pessimistic i]

def subset_cs_stmt : Prop :=
  ∀ {n} (I : Finset (Fin n)) (x : Vec n),
    (∑ i ∈ I, x i)^2 ≤ (I.card : ℝ) * energy x

theorem subset_cs : subset_cs_stmt := by
  intro n I x
  have h := sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℝ)) x
  simp only [one_pow, one_mul, sum_const, nsmul_eq_mul, mul_one] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact sum_le_sum_of_subset_of_nonneg (subset_univ I) (fun i _ _ => sq_nonneg _)

def stages_cs_stmt : Prop :=
  ∀ (H : ℕ) (x : ℕ → ℝ), (∑ h ∈ range H, x h)^2 ≤
    (H : ℝ) * ∑ h ∈ range H, x h ^ 2

theorem stages_cs : stages_cs_stmt := by
  intro H x
  simpa only [one_pow, one_mul, sum_const, nsmul_eq_mul, mul_one, card_range] using
    sum_mul_sq_le_sq_mul_sq (range H) (fun _ => (1 : ℝ)) x

def excess {n} (H : ℕ) (a : ℕ → Layer n) (W : ℝ) (I : Finset (Fin n)) :=
  max 0 (∑ h ∈ range H, ∑ i ∈ I, (gap (a h) i - 6*W))

def subset_width {n} (H : ℕ) (a : ℕ → Layer n) (I : Finset (Fin n)) :=
  ∑ h ∈ range H, ∑ i ∈ I, width (a h) i

def observed_stmt : Prop :=
  ∀ {n H} {a : ℕ → Layer n} {W}, (∀ h, h < H → Calibrated (a h) W) →
    ∀ I : Finset (Fin n), excess H a W I ≤ subset_width H a I

theorem observed : observed_stmt := by
  intro n H a W hw I
  apply max_le
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => width_nonnegative _ _
  · exact sum_le_sum fun h hh => sum_le_sum fun i _ =>
      calibrated_gap (hw h (mem_range.mp hh)) i

def subset_bound_stmt : Prop :=
  ∀ {n} (a : ℕ → Layer n) (H : ℕ) (I : Finset (Fin n)),
    subset_width H a I ^ 2 ≤ (H : ℝ) * I.card * total_energy n H a

theorem subset_bound : subset_bound_stmt := by
  intro n a H I
  calc
    _ ≤ (H : ℝ) * ∑ h ∈ range H, (∑ i ∈ I, width (a h) i)^2 :=
      stages_cs H (fun h => ∑ i ∈ I, width (a h) i)
    _ ≤ (H : ℝ) * ∑ h ∈ range H, (I.card : ℝ) * energy (width (a h)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun h _ => subset_cs I (width (a h)))
        (Nat.cast_nonneg _)
    _ = _ := by simp only [total_energy, mul_assoc, mul_sum]

/-- No calibration is required for energy. The gap conclusion uses only
one-sided calibration and is simultaneous over all subsets of the trace. -/
def width_budget_stmt : Prop :=
  ∀ {n H} {a : ℕ → Layer n} {K}, Trace H a K →
    total_energy n H a ≤ cap H K ∧
    ∀ W : ℝ, (∀ h, h < H → Calibrated (a h) W) →
      ∀ I : Finset (Fin n),
        excess H a W I ^ 2 ≤ (H : ℝ) * I.card * cap H K

theorem width_budget : width_budget_stmt := by
  intro n H a K ht
  refine ⟨energy_all ht, ?_⟩
  intro W hcal I
  have h0 : 0 ≤ excess H a W I := le_max_left _ _
  exact (pow_le_pow_left₀ h0 (observed hcal I) 2).trans
    ((subset_bound a H I).trans (mul_le_mul_of_nonneg_left (energy_all ht) (by positivity)))

/-! ## Realizing the flow with repeated uniform stages -/

abbrev Groups (n : ℕ) := Fin n → Finset (Fin n)

def used {n} (p : Groups n) (j : Fin n) := univ.filter fun i => j ∈ p i

def equalWeight {n} (p : Groups n) : Mat n :=
  fun i j => if j ∈ p i then 1 / ((p i).card : ℝ) else 0

structure Stages {n} (p : Groups n) (size : Fin n → ℕ) (r : ℝ) : Prop where
  positive : ∀ j, 0 < size j
  shared : ∀ i j, j ∈ p i → (p i).card = size j
  limit : ∀ j, ((used p j).card : ℝ) ≤ r * size j

def uniform_out_stmt : Prop :=
  ∀ {n} (p : Groups n) i, ∑ j, equalWeight p i j ≤ 1

theorem uniform_out : uniform_out_stmt := by
  intro n p i
  unfold equalWeight
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  by_cases h : (p i).card = 0
  · simp [h]
  · have hn : ((p i).card : ℝ) ≠ 0 := by exact_mod_cast h
    rw [one_div, mul_inv_cancel₀ hn]

def uniform_in_stmt : Prop :=
  ∀ {n} {p : Groups n} {size r}, Stages p size r →
    ∀ j, ∑ i, equalWeight p i j = ((used p j).card : ℝ) / size j

theorem uniform_in : uniform_in_stmt := by
  intro n p size r hs j
  calc
    _ = ∑ i, if j ∈ p i then 1 / (size j : ℝ) else 0 := by
      refine sum_congr rfl ?_
      intro i _
      by_cases h : j ∈ p i
      · simp only [equalWeight, if_pos h, hs.shared i j h]
      · simp only [equalWeight, if_neg h]
    _ = _ := by
      simp only [← sum_filter, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, used]

def stage_flow_stmt : Prop :=
  ∀ {n} {p : Groups n} {size r}, Stages p size r → Flow (equalWeight p) r

theorem stage_flow : stage_flow_stmt := by
  intro n p size r hs
  refine ⟨?_, uniform_out p, ?_⟩
  · intro i j
    unfold equalWeight
    split
    · positivity
    · exact le_rfl
  · intro j
    have hj : (0 : ℝ) < size j := by exact_mod_cast hs.positive j
    rw [uniform_in hs j]
    exact (div_le_iff₀ hj).mpr (hs.limit j)

def repeated_stage_stmt : Prop :=
  ∀ {n} {p : Groups n} {size r}, Stages p size r →
    ∀ x : Vec n, (∑ i, (dot (equalWeight p i) x)^2) ≤ r * energy x

theorem repeated_stage : repeated_stage_stmt := by
  intro n p size r hs x
  exact transport (stage_flow hs) x

/-! ## Width and reference changes at a successor -/

def prior (H : ℕ) (u l : ℝ) := 1/(H : ℝ) < max 0 (u-l)

def drop_stmt : Prop :=
  ∀ {H : ℕ} {u l v R W : ℝ}, 0 < H → W ≤ 1/(H : ℝ) →
    prior H u l → l ≤ v+W → v-3*W ≤ R →
    u - R ≤ 5*(H : ℝ)*(max 0 (u-l))^2

theorem drop : drop_stmt := by
  intro H u l v R W hH hw hd hl hr
  have h0 : (0 : ℝ) < H := by exact_mod_cast hH
  unfold prior at hd
  have he : 0 ≤ max 0 (u-l) := le_max_left _ _
  have hp := (div_lt_iff₀ h0).mp hd
  have hx := mul_le_mul_of_nonneg_left hp.le he
  linarith only [hl, hr, hw, hd, hx, le_max_right (0 : ℝ) (u-l)]

def settled_close_stmt : Prop :=
  ∀ {u l v w x t : ℝ}, u-l ≤ t → l ≤ v+w → v-3*w ≤ x → x ≤ u →
    |x-u| ≤ t+4*w

theorem settled_close : settled_close_stmt := by
  intro u l v w x t he hl hx hu
  rw [abs_of_nonpos (sub_nonpos.mpr hu)]
  linarith

def dot_scale_stmt : Prop :=
  ∀ {n} (p x : Vec n) (c : ℝ), dot p (fun j => c*x j) = c * dot p x

theorem dot_scale : dot_scale_stmt := by
  intro n p x c
  unfold dot
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

def ref_change_stmt : Prop :=
  ∀ {n} {H : ℕ} {u l v R F p : Vec n} {W : ℝ}, 0 < H →
    W ≤ 1/(H : ℝ) → (∀ j, 0 ≤ p j) →
    (∀ j, l j ≤ v j+W) → (∀ j, v j-3*W ≤ F j) →
    (∀ j, R j = F j ∨ (R j = u j ∧ prior H (u j) (l j))) →
    dot p R - dot p F ≤
      5*(H : ℝ)*dot p (fun j => (max 0 (u j-l j))^2)

theorem ref_change : ref_change_stmt := by
  intro n H u l v R F p W hh hw hp hl hf hd
  rw [dot_shift, ← dot_scale]
  apply dot_mono hp
  intro j
  rcases hd j with he | ⟨he, ha⟩
  · rw [he, sub_self]
    positivity
  · rw [he]
    exact drop hh hw ha (hl j) (hf j)

def dot_const_stmt : Prop :=
  ∀ {n} {p : Vec n}, (∑ i, p i) = 1 → ∀ c : ℝ, dot p (fun _ => c) = c

theorem dot_const : dot_const_stmt := by
  intro n p hp c
  unfold dot
  rw [← sum_mul, hp, one_mul]

def shifted_dot_stmt : Prop :=
  ∀ {n} {p : Vec n}, (∑ i, p i) = 1 → ∀ (x : Vec n) (c : ℝ),
    dot p (fun j => x j - c) = dot p x - c

theorem shifted_dot : shifted_dot_stmt := by
  intro n p hp x c
  rw [← dot_shift p x (fun _ => c), dot_const hp]

/-! ## Correction from two blocks of visits -/

structure Law {n} (p : Vec n) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1

def box {n} (x : Vec n) := ∀ i, 0 ≤ x i ∧ x i ≤ 1
def dist {n} (p q : Vec n) := ∑ i, |p i - q i|
def blend {n} (t : ℝ) (p q : Vec n) : Vec n := fun i => (1-t)*p i + t*q i

def drift_stmt : Prop :=
  ∀ {n} {p q x : Vec n} {w}, dist p q ≤ w → box x →
    |dot p x - dot q x| ≤ w

theorem drift : drift_stmt := by
  intro n p q x w hd hx
  unfold dot
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ hd)
  refine sum_le_sum ?_
  intro i _
  rw [← sub_mul, abs_mul, abs_of_nonneg (hx i).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (hx i).2

def average_le_stmt : Prop :=
  ∀ {n} {p x : Vec n} {c}, Law p → (∀ j, x j ≤ c) → dot p x ≤ c

theorem average_le : average_le_stmt := by
  intro n p x c hp hx
  exact (dot_mono (y := fun _ => c) hp.nonneg hx).trans_eq (dot_const hp.total c)

def le_average_stmt : Prop :=
  ∀ {n} {p x : Vec n} {c}, Law p → (∀ j, c ≤ x j) → c ≤ dot p x

theorem le_average : le_average_stmt := by
  intro n p x c hp hx
  exact (dot_const hp.total c).symm.le.trans
    (dot_mono (x := fun _ => c) hp.nonneg hx)

def blended_stmt : Prop :=
  ∀ {n} (t : ℝ) (p q x : Vec n),
    dot (blend t p q) x = (1-t)*dot p x + t*dot q x

theorem blended : blended_stmt := by
  intro n t p q x
  simp only [dot, blend, add_mul, mul_assoc, sum_add_distrib, mul_sum]

def blend_law_stmt : Prop :=
  ∀ {n} {p q : Vec n} {t}, Law p → Law q → 0 ≤ t → t ≤ 1 → Law (blend t p q)

theorem blend_law : blend_law_stmt := by
  intro n p q t hp hq ht hh
  constructor
  · intro i
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hh) (hp.nonneg i))
      (mul_nonneg ht (hq.nonneg i))
  · simp only [blend, sum_add_distrib, ← mul_sum, hp.total, hq.total]
    ring

def earlier_stmt : Prop :=
  ∀ {n} {p q a : Vec n}, Law p → Law q →
    (∀ i j, 0 < p i → 0 < q j → a j ≤ a i) → dot q a ≤ dot p a

theorem earlier : earlier_stmt := by
  intro n p q a hp hq ho
  have single : ∀ i, 0 < p i → dot q a ≤ a i := by
    intro i hi
    refine le_trans ?_ (dot_const hq.total (a i)).le
    refine sum_le_sum ?_
    intro j _
    rcases (hq.nonneg j).eq_or_lt with hj | hj
    · simp [← hj]
    · exact mul_le_mul_of_nonneg_left (ho i j hi hj) hj.le
  refine le_trans (dot_const hp.total (dot q a)).symm.le ?_
  refine sum_le_sum ?_
  intro i _
  rcases (hp.nonneg i).eq_or_lt with hi | hi
  · simp [← hi]
  · exact mul_le_mul_of_nonneg_left (single i hi) hi.le

def prediction {n m} (P R : Fin n → Vec m) : Vec n := fun i => dot (P i) (R i)
def frozen {n m} (p : Vec m) (R : Fin n → Vec m) : Vec n := fun i => dot p (R i)

structure Block {n m} (P R : Fin n → Vec m) (p : Vec m)
    (o b : Vec n) (t w : ℝ) : Prop where
  left : Law o
  recent : Law b
  lo : 0 ≤ t
  hi : t ≤ 1
  kernel : Law p
  laws : ∀ i, Law (P i)
  change : ∀ i, dist (P i) p ≤ w
  bounded : ∀ i, box (R i)
  monotone : ∀ i j, 0 < o i → 0 < b j → ∀ s, R j s ≤ R i s

def correction {n m} (P R : Fin n → Vec m) (o b : Vec n) (t : ℝ) :=
  dot (blend t o b) (prediction P R) - dot b (prediction P R)

def average_change_stmt : Prop :=
  ∀ {n m} {P R : Fin n → Vec m} {p : Vec m} {z : Vec n} {w},
    Law z → (∀ i, dist (P i) p ≤ w) → (∀ i, box (R i)) →
    |dot z (prediction P R) - dot z (frozen p R)| ≤ w

theorem average_change : average_change_stmt := by
  intro n m P R p z w hz hw hb
  rw [dot_shift, abs_le]
  have hx : ∀ i, |prediction P R i - frozen p R i| ≤ w :=
    fun i => drift (hw i) (hb i)
  exact ⟨le_average hz (fun i => (abs_le.mp (hx i)).1),
    average_le hz (fun i => (abs_le.mp (hx i)).2)⟩

def correction_lower_stmt : Prop :=
  ∀ {n m} {P R : Fin n → Vec m} {p : Vec m} {o b : Vec n} {t w},
    Block P R p o b t w → -2*w ≤ correction P R o b t

theorem correction_lower : correction_lower_stmt := by
  intro n m P R p o b t w h
  have hold : dot b (frozen p R) ≤ dot o (frozen p R) := by
    apply earlier h.left h.recent
    intro i j hi hj
    exact dot_mono h.kernel.nonneg (h.monotone i j hi hj)
  have hh : dot b (frozen p R) ≤ dot (blend t o b) (frozen p R) := by
    rw [blended]
    linarith only [mul_le_mul_of_nonneg_left hold (sub_nonneg.mpr h.hi)]
  have a := blend_law h.left h.recent h.lo h.hi
  have h₁ := abs_le.mp (average_change a h.change h.bounded)
  have h₂ := abs_le.mp (average_change h.recent h.change h.bounded)
  unfold correction
  linarith only [h₁.1, h₂.2, hh]

def ref_error_stmt : Prop :=
  ∀ {n} {R F P p : Vec n} {w d : ℝ}, Law P → box F → dist P p ≤ w →
    (∀ j, F j ≤ R j) → dot P R - dot P F ≤ d →
    dot p F - w ≤ dot P R ∧ dot P R - d ≤ dot p F + w

theorem ref_error : ref_error_stmt := by
  intro n R F P p w d hp hf hd hl hu
  have h := abs_le.mp (drift hd hf)
  have hm := dot_mono hp.nonneg hl
  constructor <;> linarith only [h.1, h.2, hm, hu]

def correction_upper_stmt : Prop :=
  ∀ {n m} {P R : Fin n → Vec m} {p F : Vec m} {o b d : Vec n} {t w},
    Block P R p o b t w → box F → (∀ i s, F s ≤ R i s) →
    (∀ i, dot (P i) (R i) - dot (P i) F ≤ d i) →
    correction P R o b t ≤ 2*w + dot (blend t o b) d

theorem correction_upper : correction_upper_stmt := by
  intro n m P R p F o b d t w h hf hl hu
  have hpoint := fun i => ref_error (h.laws i) hf (h.change i) (hl i) (hu i)
  have h₁ : dot p F - w ≤ dot b (prediction P R) :=
    le_average h.recent fun i => (hpoint i).1
  have h₂ : dot (blend t o b) (prediction P R) - dot (blend t o b) d ≤ dot p F + w := by
    rw [dot_shift]
    exact average_le (blend_law h.left h.recent h.lo h.hi) fun i => (hpoint i).2
  unfold correction
  linarith only [h₁, h₂]

/-! ## Centered backup and the layer drift charge -/

def prediction_difference_stmt : Prop :=
  ∀ {n m} (P U R : Fin n → Vec m) (b : Vec n),
    dot b (prediction P (fun i s => U i s - R i s)) =
      dot b (prediction P U) - dot b (prediction P R)

theorem prediction_difference : prediction_difference_stmt := by
  intro n m P U R b
  rw [dot_shift]
  apply congrArg (dot b)
  funext i
  exact (dot_shift (P i) (U i) (R i)).symm

def splitMean {n m} (P U R : Fin n → Vec m) (o b : Vec n) (t : ℝ) :=
  dot (blend t o b) (prediction P R) +
    dot b (prediction P (fun i s => U i s - R i s))

def split_identity_stmt : Prop :=
  ∀ {n m} (P U R : Fin n → Vec m) (o b : Vec n) (t : ℝ),
    splitMean P U R o b t = dot b (prediction P U) + correction P R o b t

theorem split_identity : split_identity_stmt := by
  intro n m P U R o b t
  unfold splitMean correction
  rw [prediction_difference]
  ring

def centered {n m} (P U : Fin n → Vec m) (v : Vec m) (tail : ℝ) : Vec n :=
  fun i => dot (P i) (fun s => U i s - v s + 3*tail)

def center_visit_stmt : Prop :=
  ∀ {n} {p : Vec n}, Law p → ∀ (u v : Vec n) (z : ℝ),
    dot p (fun s => u s - v s + 3*z) =
      dot p u - dot p v + 3*z

theorem center_visit : center_visit_stmt := by
  intro n p hp u v z
  have h := shifted_dot hp.total (fun j => u j - v j) (-(3*z))
  simp only [sub_neg_eq_add] at h
  rw [dot_shift]
  exact h

def center_comparison_stmt : Prop :=
  ∀ {n m} {P R : Fin n → Vec m} {p v : Vec m} {o b : Vec n} {t w},
    Block P R p o b t w → box v →
    ∀ (U : Fin n → Vec m) (tail : ℝ),
      |dot b (prediction P U) - dot b (centered P U v tail) -
        (dot p v - 3*tail)| ≤ w

theorem center_comparison : center_comparison_stmt := by
  intro n m P R p v o b t w h hv U tail
  have he : ∀ i, |prediction P U i - centered P U v tail i - (dot p v - 3*tail)| ≤ w := by
    intro i
    unfold prediction centered
    rw [center_visit (h.laws i)]
    have hc : dot (P i) (U i) - (dot (P i) (U i) - dot (P i) v + 3*tail) -
        (dot p v - 3*tail) = dot (P i) v - dot p v := by ring
    rw [hc]
    exact drift (h.change i) hv
  rw [dot_shift, ← shifted_dot h.recent.total, abs_le]
  exact ⟨le_average h.recent (fun i => (abs_le.mp (he i)).1),
    average_le h.recent (fun i => (abs_le.mp (he i)).2)⟩

def local_drift_stmt : Prop :=
  ∀ {n m} {P R : Fin n → Vec m} {p v F : Vec m} {o b d : Vec n} {t w},
    Block P R p o b t w → box v → box F → (∀ i s, F s ≤ R i s) →
    (∀ i, dot (P i) (R i) - dot (P i) F ≤ d i) →
    ∀ (U : Fin n → Vec m) (tail : ℝ),
      let residual := splitMean P U R o b t - dot p v + 3*(w+tail)
      dot b (centered P U v tail) ≤ residual ∧
      residual ≤ dot b (centered P U v tail) + 6*w + dot (blend t o b) d

theorem local_drift : local_drift_stmt := by
  intro n m P R p v F o b d t w h hv hf hl hu U tail
  dsimp only
  rw [split_identity]
  have hc := abs_le.mp (center_comparison h hv U tail)
  have h₁ := correction_lower h
  have h₂ := correction_upper h hf hl hu
  constructor <;> linarith only [hc.1, hc.2, h₁, h₂]

/-! ## Accumulating the discounted charges for missed tests -/

def discount (h w : ℝ) := min 1 (6*h*w)

def discount_sq_stmt : Prop :=
  ∀ {h w : ℝ}, 0 ≤ h → 0 ≤ w → discount h w ^ 2 ≤ 6*h*w

theorem discount_sq : discount_sq_stmt := by
  intro h w hh hw
  have hn : 0 ≤ discount h w := le_min zero_le_one (by positivity)
  have h₁ : discount h w ≤ 1 := min_le_left _ _
  have h₂ : discount h w ≤ 6*h*w := min_le_right _ _
  rw [sq]
  exact (mul_le_of_le_one_right hn h₁).trans h₂

def cost_sum_stmt : Prop :=
  ∀ {n} (h : ℝ) (w z : Vec n), 0 ≤ h → (∀ j, 0 ≤ w j) →
    (∑ j, z j * discount h (w j)) ^ 2 ≤ energy z * (6*h*∑ j, w j)

theorem cost_sum : cost_sum_stmt := by
  intro n h w z hh hw
  have hs := sum_mul_sq_le_sq_mul_sq univ z (fun j => discount h (w j))
  refine hs.trans (mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun j _ => sq_nonneg _))
  rw [mul_sum]
  exact sum_le_sum fun j _ => discount_sq hh (hw j)

def epoch_cost_stmt : Prop :=
  ∀ {n} {h m D b : ℝ} {w z : Vec n}, 0 ≤ h → 0 ≤ m → 0 ≤ b →
    (∀ j, 0 ≤ w j) → (∑ j, w j) ≤ 2*D → energy z ≤ 3*m*b →
    (∑ j, z j * discount h (w j))^2 ≤ 36*m*b*h*D

theorem epoch_cost : epoch_cost_stmt := by
  intro n h m D b w z hh hm hb hw hs he
  have ht : 0 ≤ ∑ j, w j := sum_nonneg fun i _ => hw i
  calc
    _ ≤ energy z * (6*h*∑ j, w j) := cost_sum h w z hh hw
    _ ≤ (3*m*b)*(6*h*(2*D)) :=
      mul_le_mul he (mul_le_mul_of_nonneg_left hs (by positivity))
        (by positivity) (by positivity)
    _ = _ := by ring

def small_burst_stmt : Prop :=
  ∀ {h x y s z : ℝ}, 0 ≤ h → 0 ≤ x → 0 ≤ y →
    s^2 ≤ y*x*h^4 → z^2 ≤ h^4*x^2*s^2 →
    2*z ≤ x*y + x^2*h^8

theorem small_burst : small_burst_stmt := by
  intro h x y s z hh hx hy hs he
  have ht : z^2 ≤ (x*y)*(x^2*h^8) := by
    refine he.trans ?_
    have hi := mul_le_mul_of_nonneg_left hs (show 0 ≤ h^4*x^2 by positivity)
    linarith only [hi]
  have hr : 0 ≤ x*y + x^2*h^8 := by positivity
  refine le_of_sq_le_sq ?_ hr
  linarith only [ht, sq_nonneg (x*y-x^2*h^8)]

/-! ## Two stages with a fully loaded column -/

def parentGrid : Groups 5 := fun i => if i.val < 2 then ∅ else {0, 1}

def grid_stages_stmt : Prop := Stages parentGrid (fun _ => 2) (rate 2)

theorem grid_stages : grid_stages_stmt := by
  refine ⟨fun _ => by decide, ?_, ?_⟩
  · intro i j hj
    unfold parentGrid at hj ⊢
    split at hj
    · exact (notMem_empty _ hj).elim
    · rename_i hn
      rw [if_neg hn]
      decide
  · intro j
    have hc : (used parentGrid j).card ≤ 3 := by
      fin_cases j <;> decide
    have hs : ((used parentGrid j).card : ℝ) ≤ 3 := by exact_mod_cast hc
    refine hs.trans ?_
    norm_num [rate]

def grid_row_stmt : Prop :=
  ∀ i : Fin 5, dot (equalWeight parentGrid i) (fun _ => 1) =
    if i.val < 2 then 0 else 1

theorem grid_row : grid_row_stmt := by
  intro i
  simp only [dot, mul_one, equalWeight]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  by_cases h : i.val < 2
  · simp [parentGrid, h]
  · norm_num [parentGrid, h]

def grid_cost_stmt : Prop :=
  energy (fun i => dot (equalWeight parentGrid i) (fun _ => (1 : ℝ))) = 3

theorem grid_cost : grid_cost_stmt := by
  unfold grid_cost_stmt energy
  have g : ∀ i : Fin 5, dot (equalWeight parentGrid i) (fun _ => 1) =
      if i.val < 2 then 0 else 1 := grid_row
  simp_rw [g]
  norm_num [Fin.sum_univ_succ, Fin.val_succ]

def zero_flow_stmt : Prop :=
  ∀ {n : ℕ} {r : ℝ}, 0 ≤ r → Flow (fun _ _ => 0 : Mat n) r

theorem zero_flow : zero_flow_stmt := by
  intro n r hr
  exact ⟨fun _ _ => le_rfl, fun _ => by simp, fun _ => by simpa using hr⟩

def cold : Layer 5 :=
  ⟨fun _ => 1, fun _ => 0, fun _ => 1, fun _ => 0, fun _ => 1, fun _ _ => 0,
    fun _ => 1, fun _ => 0⟩

def finished : Layer 5 :=
  ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ _ => 0,
    fun _ => 0, fun _ => 0⟩

def start : Layer 5 :=
  { cold with
    link := equalWeight parentGrid
    chosen := fun _ => 1
    bonus := fun i => if i.val < 2 then 1 else 0 }

def exampleTrace : ℕ → Layer 5
  | 0 => start
  | 1 => cold
  | _ => finished

def cold_backup_stmt : Prop := Backup cold finished (rate 2)

theorem cold_backup : cold_backup_stmt := by
  refine ⟨zero_flow (rate_ok 2), fun _ => zero_le_one, fun _ => rfl, fun _ => le_rfl, ?_, ?_⟩
  · intro i
    simp [cold, finished, dot]
  · intro i
    simp [cold, finished, dot]

def start_backup_stmt : Prop := Backup start cold (rate 2)

theorem start_backup : start_backup_stmt := by
  refine ⟨stage_flow grid_stages, ?_, fun _ => rfl, fun _ => le_rfl, ?_, ?_⟩
  · intro i
    change 0 ≤ if i.val < 2 then (1 : ℝ) else 0
    split <;> norm_num
  · intro i
    change (1 : ℝ) ≤ dot (equalWeight parentGrid i) (fun _ => 1) +
      (if i.val < 2 then 1 else 0)
    rw [grid_row]
    split <;> norm_num
  · intro i
    change dot (equalWeight parentGrid i) (fun _ => 0) -
      (if i.val < 2 then 1 else 0) ≤ 0
    split <;> norm_num [dot]

def grid_trace_stmt : Prop := Trace 2 exampleTrace 5

theorem grid_trace : grid_trace_stmt := by
  refine ⟨by decide, by norm_num, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · intro h hh
    rcases (show h = 0 ∨ h = 1 by omega) with h₀ | h₁
    · subst h
      exact start_backup
    · subst h
      exact cold_backup
  · intro h hh
    rcases (show h = 0 ∨ h = 1 by omega) with h₀ | h₁
    · subst h
      change (∑ i : Fin 5, (if i.val < 2 then (1:ℝ) else 0)^2) ≤ 5
      calc
        _ ≤ ∑ _i : Fin 5, (1:ℝ) := by
          refine sum_le_sum fun i _ => ?_
          split <;> norm_num
        _ = _ := by norm_num
    · subst h
      norm_num [exampleTrace, energy, cold, Fin.sum_univ_succ]

def grid_calibrated_stmt : Prop := ∀ h, h < 2 → Calibrated (exampleTrace h) 0

theorem grid_calibrated : grid_calibrated_stmt := by
  intro h hh
  rcases (show h = 0 ∨ h = 1 by omega) with h₀ | h₁
  · subst h
    constructor <;> intro i <;> norm_num [exampleTrace, start, cold]
  · subst h
    constructor <;> intro i <;> norm_num [exampleTrace, cold]

def example_budget_stmt : Prop :=
  total_energy 5 2 exampleTrace = 10 ∧ excess 2 exampleTrace 0 univ = 5 ∧
  (∀ I, excess 2 exampleTrace 0 I ^ 2 ≤ (2 : ℝ) * I.card * cap 2 5)

theorem example_budget : example_budget_stmt := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [total_energy, width, energy, exampleTrace, start, cold, sum_range_succ]
  · norm_num [excess, gap, exampleTrace, start, cold, sum_range_succ]
  · simpa only [Nat.cast_ofNat] using
      (width_budget grid_trace).2 0 grid_calibrated

/-! ## A one-bit observation and a rare transition -/

def stopMass (r p : ℝ) (remaining : ℕ) :=
  1 / ((remaining : ℝ)+1)*r + (1-1/((remaining : ℝ)+1))*p

def normalize_remaining_stmt : Prop :=
  ∀ (k : ℕ) (r p : ℝ),
    ((k : ℝ)+1) * stopMass r p k = r + (k : ℝ)*p

theorem normalize_remaining : normalize_remaining_stmt := by
  intro k r p
  unfold stopMass
  have h : (k : ℝ)+1 ≠ 0 := by positivity
  field_simp
  ring

def value_step_stmt : Prop :=
  ∀ {n} (k : ℕ) (p x : Vec n) (r : ℝ),
    ((k : ℝ)+1) * stopMass r (dot p x) k =
      r + dot p (fun j => (k : ℝ)*x j)

theorem value_step : value_step_stmt := by
  intro n k p x r
  rw [normalize_remaining, dot_scale]

def optionValue (p g c : ℝ) := p*g+(1-p)*c

def reach_cost_stmt : Prop :=
  ∀ {H r c e : ℝ} (p : ℝ), H/2 ≤ r → c ≤ r/4 → 0 ≤ e →
    3*H*e/8 ≤ optionValue (p+e) r c - optionValue p r c

theorem reach_cost : reach_cost_stmt := by
  intro H r c e p h1 h2 he
  have hh : 3*H/8 ≤ r-c := by linarith
  unfold optionValue
  linarith only [mul_le_mul_of_nonneg_left hh he]

def wrong_plays_stmt : Prop :=
  ∀ {N reaches correct extra : ℝ}, 3*N/4 ≤ reaches →
    correct ≤ N/2 + extra → extra ≤ N/8 → N/8 ≤ reaches - correct

theorem wrong_plays : wrong_plays_stmt := by
  intro N reaches correct extra h1 h2 h3
  linarith

def wrong_sum_stmt : Prop :=
  ∀ {n} {r c e : Vec n} {N : ℝ},
    (∀ i, 3*(N/n)/4 ≤ r i) → (∀ i, c i ≤ (N/n)/2 + e i) →
    (∀ i, e i ≤ (N/n)/8) → 0 < n → N/8 ≤ ∑ i, (r i-c i)

theorem wrong_sum : wrong_sum_stmt := by
  intro n r c e N hr hc he hn
  have hp : (n : ℝ) ≠ 0 := by positivity
  calc
    _ = ∑ _i : Fin n, (N/n)/8 := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    _ ≤ _ := sum_le_sum fun i _ => wrong_plays (hr i) (hc i) (he i)

end

end MovingStarts

-- Public statement comparisons and dependency reports.
example : MovingStarts.dot_shift_stmt := MovingStarts.dot_shift
#print axioms MovingStarts.dot_shift
example : MovingStarts.dot_mono_stmt := MovingStarts.dot_mono
#print axioms MovingStarts.dot_mono
example : MovingStarts.dot_positive_stmt := MovingStarts.dot_positive
#print axioms MovingStarts.dot_positive
example : MovingStarts.row_square_stmt := MovingStarts.row_square
#print axioms MovingStarts.row_square
example : MovingStarts.column_sum_stmt := MovingStarts.column_sum
#print axioms MovingStarts.column_sum
example : MovingStarts.transport_stmt := MovingStarts.transport
#print axioms MovingStarts.transport
example : MovingStarts.width_nonnegative_stmt := MovingStarts.width_nonnegative
#print axioms MovingStarts.width_nonnegative
example : MovingStarts.state_width_stmt := MovingStarts.state_width
#print axioms MovingStarts.state_width
example : MovingStarts.link_width_stmt := MovingStarts.link_width
#print axioms MovingStarts.link_width
example : MovingStarts.perturb_stmt := MovingStarts.perturb
#print axioms MovingStarts.perturb
example : MovingStarts.rate_one_stmt := MovingStarts.rate_one
#print axioms MovingStarts.rate_one
example : MovingStarts.rate_ok_stmt := MovingStarts.rate_ok
#print axioms MovingStarts.rate_ok
example : MovingStarts.layer_bound_stmt := MovingStarts.layer_bound
#print axioms MovingStarts.layer_bound
example : MovingStarts.rate_horizon_stmt := MovingStarts.rate_horizon
#print axioms MovingStarts.rate_horizon
example : MovingStarts.propagate_stmt := MovingStarts.propagate
#print axioms MovingStarts.propagate
example : MovingStarts.terminal_width_stmt := MovingStarts.terminal_width
#print axioms MovingStarts.terminal_width
example : MovingStarts.any_width_stmt := MovingStarts.any_width
#print axioms MovingStarts.any_width
example : MovingStarts.energy_step_stmt := MovingStarts.energy_step
#print axioms MovingStarts.energy_step
example : MovingStarts.energy_uniform_stmt := MovingStarts.energy_uniform
#print axioms MovingStarts.energy_uniform
example : MovingStarts.energy_all_stmt := MovingStarts.energy_all
#print axioms MovingStarts.energy_all
example : MovingStarts.calibrated_gap_stmt := MovingStarts.calibrated_gap
#print axioms MovingStarts.calibrated_gap
example : MovingStarts.subset_cs_stmt := MovingStarts.subset_cs
#print axioms MovingStarts.subset_cs
example : MovingStarts.stages_cs_stmt := MovingStarts.stages_cs
#print axioms MovingStarts.stages_cs
example : MovingStarts.observed_stmt := MovingStarts.observed
#print axioms MovingStarts.observed
example : MovingStarts.subset_bound_stmt := MovingStarts.subset_bound
#print axioms MovingStarts.subset_bound
example : MovingStarts.width_budget_stmt := MovingStarts.width_budget
#print axioms MovingStarts.width_budget
example : MovingStarts.uniform_out_stmt := MovingStarts.uniform_out
#print axioms MovingStarts.uniform_out
example : MovingStarts.uniform_in_stmt := MovingStarts.uniform_in
#print axioms MovingStarts.uniform_in
example : MovingStarts.stage_flow_stmt := MovingStarts.stage_flow
#print axioms MovingStarts.stage_flow
example : MovingStarts.repeated_stage_stmt := MovingStarts.repeated_stage
#print axioms MovingStarts.repeated_stage
example : MovingStarts.drop_stmt := MovingStarts.drop
#print axioms MovingStarts.drop
example : MovingStarts.settled_close_stmt := MovingStarts.settled_close
#print axioms MovingStarts.settled_close
example : MovingStarts.dot_scale_stmt := MovingStarts.dot_scale
#print axioms MovingStarts.dot_scale
example : MovingStarts.ref_change_stmt := MovingStarts.ref_change
#print axioms MovingStarts.ref_change
example : MovingStarts.dot_const_stmt := MovingStarts.dot_const
#print axioms MovingStarts.dot_const
example : MovingStarts.shifted_dot_stmt := MovingStarts.shifted_dot
#print axioms MovingStarts.shifted_dot
example : MovingStarts.drift_stmt := MovingStarts.drift
#print axioms MovingStarts.drift
example : MovingStarts.average_le_stmt := MovingStarts.average_le
#print axioms MovingStarts.average_le
example : MovingStarts.le_average_stmt := MovingStarts.le_average
#print axioms MovingStarts.le_average
example : MovingStarts.blended_stmt := MovingStarts.blended
#print axioms MovingStarts.blended
example : MovingStarts.blend_law_stmt := MovingStarts.blend_law
#print axioms MovingStarts.blend_law
example : MovingStarts.earlier_stmt := MovingStarts.earlier
#print axioms MovingStarts.earlier
example : MovingStarts.average_change_stmt := MovingStarts.average_change
#print axioms MovingStarts.average_change
example : MovingStarts.correction_lower_stmt := MovingStarts.correction_lower
#print axioms MovingStarts.correction_lower
example : MovingStarts.ref_error_stmt := MovingStarts.ref_error
#print axioms MovingStarts.ref_error
example : MovingStarts.correction_upper_stmt := MovingStarts.correction_upper
#print axioms MovingStarts.correction_upper
example : MovingStarts.prediction_difference_stmt := MovingStarts.prediction_difference
#print axioms MovingStarts.prediction_difference
example : MovingStarts.split_identity_stmt := MovingStarts.split_identity
#print axioms MovingStarts.split_identity
example : MovingStarts.center_visit_stmt := MovingStarts.center_visit
#print axioms MovingStarts.center_visit
example : MovingStarts.center_comparison_stmt := MovingStarts.center_comparison
#print axioms MovingStarts.center_comparison
example : MovingStarts.local_drift_stmt := MovingStarts.local_drift
#print axioms MovingStarts.local_drift
example : MovingStarts.discount_sq_stmt := MovingStarts.discount_sq
#print axioms MovingStarts.discount_sq
example : MovingStarts.cost_sum_stmt := MovingStarts.cost_sum
#print axioms MovingStarts.cost_sum
example : MovingStarts.epoch_cost_stmt := MovingStarts.epoch_cost
#print axioms MovingStarts.epoch_cost
example : MovingStarts.small_burst_stmt := MovingStarts.small_burst
#print axioms MovingStarts.small_burst
example : MovingStarts.grid_stages_stmt := MovingStarts.grid_stages
#print axioms MovingStarts.grid_stages
example : MovingStarts.grid_row_stmt := MovingStarts.grid_row
#print axioms MovingStarts.grid_row
example : MovingStarts.grid_cost_stmt := MovingStarts.grid_cost
#print axioms MovingStarts.grid_cost
example : MovingStarts.zero_flow_stmt := MovingStarts.zero_flow
#print axioms MovingStarts.zero_flow
example : MovingStarts.cold_backup_stmt := MovingStarts.cold_backup
#print axioms MovingStarts.cold_backup
example : MovingStarts.start_backup_stmt := MovingStarts.start_backup
#print axioms MovingStarts.start_backup
example : MovingStarts.grid_trace_stmt := MovingStarts.grid_trace
#print axioms MovingStarts.grid_trace
example : MovingStarts.grid_calibrated_stmt := MovingStarts.grid_calibrated
#print axioms MovingStarts.grid_calibrated
example : MovingStarts.example_budget_stmt := MovingStarts.example_budget
#print axioms MovingStarts.example_budget
example : MovingStarts.normalize_remaining_stmt := MovingStarts.normalize_remaining
#print axioms MovingStarts.normalize_remaining
example : MovingStarts.value_step_stmt := MovingStarts.value_step
#print axioms MovingStarts.value_step
example : MovingStarts.reach_cost_stmt := MovingStarts.reach_cost
#print axioms MovingStarts.reach_cost
example : MovingStarts.wrong_plays_stmt := MovingStarts.wrong_plays
#print axioms MovingStarts.wrong_plays
example : MovingStarts.wrong_sum_stmt := MovingStarts.wrong_sum
#print axioms MovingStarts.wrong_sum

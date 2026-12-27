import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! State safety without undoing a decision. Two obstruction experiments,
a certificate repair bound, finite likelihood and information estimates,
paired testing, and identification of finite model families. -/

open Finset
open scoped Classical

namespace HardStateSafety
noncomputable section

def inMenu (x : ℝ) : Prop := x = 0 ∨ x = 1/2 ∨ x = 1
def gain (x : ℝ) : ℝ := 1/2 + x/8
def terminal (θ x : ℝ) : ℝ := θ*x

def singleton_mix_stmt : Prop :=
  ∀ (a : Fin 1 → ℝ) (x seed : ℝ), ∑ i, a i = 1 →
    a 0*x+(1-a 0)*seed = x

theorem singleton_mix : singleton_mix_stmt := by
  intro a x seed h
  simp only [Fin.sum_univ_one] at h
  simp [h]

def missing_quarter_stmt : Prop :=
  ¬ inMenu ((1/4:ℝ)*1+(1-1/4)*0)

theorem missing_quarter : missing_quarter_stmt := by
  norm_num [missing_quarter_stmt, inMenu]

def boundary_decisions_stmt : Prop :=
  ∀ {Δ e : ℝ}, 0 < Δ → e ∈ Set.Ioo 0 (min Δ (1-Δ)) →
    (∀ x, inMenu x → terminal Δ x ≤ Δ ∧ gain x ≤ gain 1) ∧
    (∀ x, inMenu x → (terminal (Δ+e) x ≤ Δ ↔ x ≤ 1/2)) ∧
    terminal (Δ+e) (1/2) ≤ Δ ∧ gain (1/2) + 1/16 = gain 1

theorem boundary_decisions : boundary_decisions_stmt := by
  intro Δ e hd he
  obtain ⟨hp, he'⟩ := he
  have hl := (lt_min_iff.mp he').1
  unfold terminal gain
  refine ⟨?_, ?_, by linarith, by norm_num⟩
  · rintro x (rfl|rfl|rfl) <;> constructor <;> linarith
  · rintro x (rfl|rfl|rfl) <;> constructor <;> intro <;> linarith

def chain_distance_stmt : Prop :=
  ∀ {s : ℝ} (x y : ℝ), 0 < s →
    |gain x - gain y| / gain s = |x-y|/(4+s) ∧
    |x-y|/(4+s) ≤ |x-y|/s

theorem chain_distance : chain_distance_stmt := by
  intro s x y hs
  unfold gain
  constructor
  · rw [show 1/2+x/8-(1/2+y/8)=(x-y)/8 by ring, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 8)]
    field_simp
    ring
  gcongr
  linarith

def strict_column_obstruction_stmt : Prop :=
  ∀ {x y δ : ℝ}, 0 < x → 0 < y → δ < 1 → ¬ (y/y ≤ δ*(x/x))

theorem strict_column_obstruction : strict_column_obstruction_stmt := by
  intro x y δ hx hy hd
  simpa [div_self hx.ne', div_self hy.ne'] using not_le.mpr hd

def boundary_limit_stmt : Prop :=
  ∀ {K Δ p a : ℝ}, 0 < Δ → Δ < 1 →
    (∀ e ∈ Set.Ioo (0:ℝ) (min Δ (1-Δ)), a ≤ p+e*√K/2) → a ≤ p

theorem boundary_limit : boundary_limit_stmt := by
  intro K Δ p a hd hl hall
  by_contra! h
  let e := min (min Δ (1-Δ)/2) ((a-p)/(√K+1))
  have hmin : 0 < min Δ (1-Δ) := lt_min hd (by linarith)
  have he : 0 < e := lt_min (by positivity) (div_pos (by linarith) (by positivity))
  have hle := hall e ⟨he, (min_le_left _ _).trans_lt (by linarith)⟩
  have ht := (le_div_iff₀ (by positivity : 0 < √K+1)).mp
    (show e ≤ (a-p)/(√K+1) from min_le_right _ _)
  nlinarith [Real.sqrt_nonneg K]

/- Geometry of an ordered array of supported columns. -/

def bend (z : ℝ) : ℝ := min (1/2) (max 0 (z-1/2))
def bad (z : ℝ) : ℝ := z/2
def good (z : ℝ) : ℝ := bad z - bend z/2
def boxReward (z a : ℝ) : ℝ := gain (min 1 z) - a/16

def clipped_distance_stmt : Prop :=
  ∀ x y c : ℝ, |min c x-min c y| ≤ |x-y| ∧ |max c x-max c y| ≤ |x-y|

theorem clipped_distance : clipped_distance_stmt := by
  intro x y c
  have h := abs_le.mp (le_refl |x-y|)
  constructor <;> apply abs_le.mpr <;> constructor <;>
    simp only [min_def, max_def] <;> split_ifs <;> linarith

def bend_contraction_stmt : Prop :=
  ∀ z w : ℝ, |bend z - bend w| ≤ |z-w| ∧
    (z-w)^2 + (bend z/2 - bend w/2)^2 ≤ 5/4*(z-w)^2

theorem bend_contraction : bend_contraction_stmt := by
  intro z w
  have h : |bend z-bend w| ≤ |z-w| := by
    refine (clipped_distance _ _ _).1.trans ((clipped_distance _ _ _).2.trans ?_)
    rw [sub_sub_sub_cancel_right]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, sq_abs] at hsq
  exact ⟨h, by linarith⟩

def terminal_split_stmt : Prop :=
  ∀ z ∈ Set.Icc (0:ℝ) (5/4),
    (bad z ≤ 1/4 ↔ z ≤ 1/2) ∧ (good z ≤ 1/4 ↔ z ≤ 1) ∧
    good z ∈ Set.Icc (0:ℝ) (bad z) ∧ bad z ≤ 1 ∧ (z ≤ 1/2 → good z = bad z)

theorem terminal_split : terminal_split_stmt := by
  rintro z ⟨hl, hu⟩
  unfold good bad bend
  simp only [Set.mem_Icc, min_def, max_def]
  split_ifs <;> refine ⟨⟨?_,?_⟩, ⟨?_,?_⟩, ⟨?_,?_⟩, ?_, ?_⟩ <;> first | linarith | intro; linarith

def terminal_norm_stmt : Prop :=
  ∀ z ∈ Set.Icc (0:ℝ) (5/4),
    1 + z^2 + (bend z/2)^2 ≤ 2^2 ∧
    z ≤ √(z^2+(bend z/2)^2) ∧
    (z ≤ 1 → √(z^2+(bend z/2)^2) ≤ 9/8)

theorem terminal_norm : terminal_norm_stmt := by
  rintro z ⟨hl, hu⟩
  have h : 0 ≤ bend z := le_min (by norm_num) (le_max_left _ _)
  have ht : bend z ≤ 1/2 := min_le_left _ _
  have he := pow_le_pow_left₀ h ht 2
  refine ⟨by nlinarith [pow_le_pow_left₀ hl hu 2], ?_, ?_⟩
  · exact (Real.le_sqrt hl (by positivity)).mpr (le_add_of_nonneg_right (sq_nonneg _))
  intro hz
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [pow_le_pow_left₀ hl hz 2]⟩

def slot (m b u : ℝ) : ℝ × ℝ × ℝ := (1/m,b*u,0)

def actual_mix_stmt : Prop :=
  ∀ {z a u : ℝ} (m b : ℝ), a ∈ Set.Icc (0:ℝ) 1 → u ∈ Set.Icc (0:ℝ) z →
    a*u ∈ Set.Icc (0:ℝ) z ∧ slot m b (a*u) = a • slot m b u + (1-a) • slot m b 0

theorem actual_mix : actual_mix_stmt := by
  rintro z a u m b ⟨ha, ha'⟩ ⟨hu, hu'⟩
  refine ⟨⟨mul_nonneg ha hu, (mul_le_of_le_one_left hu ha').trans hu'⟩, ?_⟩
  ext <;> simp [slot] <;> ring

def column_caps_stmt : Prop :=
  ∀ {m u : ℝ}, 4 ≤ m → u ∈ Set.Icc (0:ℝ) (5/4) →
    m * √((1/m)^2 + (1/(64*m)*u)^2) ≤ 2 ∧ 2 * (1/(64*m)*u) < (1/4)/8

theorem column_caps : column_caps_stmt := by
  rintro m u hm ⟨hu, hu'⟩
  have hp : 0 < m := by linarith
  constructor
  · rw [mul_comm, ← le_div_iff₀ hp, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    field_simp
    nlinarith [pow_le_pow_left₀ hu hu' 2]
  · field_simp
    linarith

def center {S : Type} [Fintype S] (u : S → ℝ) : ℝ :=
  (∑ i, u i)/(Fintype.card S : ℝ)
def dispersion {S : Type} [Fintype S] (u : S → ℝ) : ℝ :=
  center fun i => |u i - center u|
def distance {S : Type} [Fintype S] (u v : S → ℝ) : ℝ :=
  √(∑ i, (u i-v i)^2)
def drift {S : Type} [Fintype S] (u v : S → ℝ) : ℝ :=
  center fun i => |u i - v i|

def center_box_stmt : Prop :=
  ∀ {S : Type} [Fintype S] [Nonempty S] (u : S → ℝ) (z : ℝ),
    (∀ i, u i ∈ Set.Icc (0:ℝ) z) → center u ∈ Set.Icc (0:ℝ) z ∧
    dispersion u ∈ Set.Icc (0:ℝ) z

theorem center_box : center_box_stmt := by
  intro S _ _ u z h
  have mid (v : S → ℝ) (g : ∀ i, v i ∈ Set.Icc (0:ℝ) z) : center v ∈ Set.Icc (0:ℝ) z := by
    unfold center
    refine ⟨div_nonneg (sum_nonneg fun i _ => (g i).1) (by positivity), ?_⟩
    apply (div_le_iff₀ (by positivity)).mpr
    exact (sum_le_sum (s:=univ) (fun i _ => (g i).2)).trans_eq
      (by simp [mul_comm])
  obtain ⟨hl,hu⟩ := mid u h
  refine ⟨⟨hl,hu⟩, mid _ fun i => ⟨abs_nonneg _, abs_le.mpr ?_⟩⟩
  constructor <;> linarith [(h i).1,(h i).2]

def drift_bound_stmt : Prop :=
  ∀ {S : Type} [Fintype S] [Nonempty S] (u v : S → ℝ),
    |center u-center v| ≤ drift u v ∧
    drift u v * √(Fintype.card S : ℝ) ≤ distance u v

theorem drift_bound : drift_bound_stmt := by
  intro S _ _ u v
  have hc : 0 < (Fintype.card S : ℝ) := by positivity
  unfold center drift distance
  unfold center
  constructor
  · rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hc]
    exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hc.le
  have h := Real.sqrt_le_sqrt
    (sum_mul_sq_le_sq_mul_sq univ (fun i => |u i-v i|) (fun _ => (1:ℝ)))
  simp only [mul_one, sq_abs, one_pow, sum_const, card_univ, nsmul_eq_mul,
    Real.sqrt_sq_eq_abs] at h
  rw [Real.sqrt_mul (by positivity)] at h
  rw [div_mul_eq_mul_div, div_le_iff₀ hc]
  refine (mul_le_mul_of_nonneg_right ((le_abs_self _).trans h) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [mul_assoc, Real.mul_self_sqrt hc.le]

def dispersion_distance_stmt : Prop :=
  ∀ {S : Type} [Fintype S] [Nonempty S] (u v : S → ℝ),
    |dispersion u - dispersion v| ≤ 2 * drift u v

theorem dispersion_distance : dispersion_distance_stmt := by
  intro S _ _ u v
  refine (drift_bound (fun i => |u i - center u|) (fun i => |v i - center v|)).1.trans ?_
  let D := |center u-center v|
  have h (i : S) : abs (|u i - center u| - |v i - center v|) ≤ |u i-v i| + D := by
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [show u i - center u - (v i-center v) = (u i-v i)-(center u-center v) by ring]
    exact abs_sub _ _
  have hc : 0 < (Fintype.card S : ℝ) := by positivity
  have ht := div_le_div_of_nonneg_right (sum_le_sum (s:=univ) (fun i _ => h i)) hc.le
  rw [sum_add_distrib, add_div, sum_const, card_univ, nsmul_eq_mul,
    mul_comm _ D, mul_div_cancel_right₀ D hc.ne'] at ht
  change _ ≤ drift u v + |center u-center v| at ht
  exact ht.trans (by linarith [(drift_bound u v).1])

def box_reward_bound_stmt : Prop :=
  ∀ {S : Type} [Fintype S] [Nonempty S] (u v : S → ℝ) (s : ℝ), 0 < s →
    |boxReward (center u) (dispersion u) - boxReward (center v) (dispersion v)| /
      gain s ≤ drift u v / 2

theorem box_reward_bound : box_reward_bound_stmt := by
  intro S _ _ u v s hs
  have h := abs_le.mp ((clipped_distance (center u) (center v) 1).1.trans (drift_bound u v).1)
  have hd := abs_le.mp (dispersion_distance u v)
  have hp := (abs_nonneg _).trans (drift_bound u v).1
  unfold boxReward gain
  rw [div_le_iff₀ (by positivity)]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

def diagonal_distance_stmt : Prop :=
  ∀ (S : Type) [Fintype S] (z w : ℝ),
    distance (fun _ : S => z) (fun _ => w) = √(Fintype.card S : ℝ)*|z-w|

theorem diagonal_distance : diagonal_distance_stmt := by
  intro S _ z w
  simp only [distance, sum_const, card_univ, nsmul_eq_mul]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs]

def scaled_distance_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (u v : S → ℝ) {b s : ℝ}, 0 < b → 0 < s →
    distance (fun i => b*u i) (fun i => b*v i)/(b*s) = distance u v/s

theorem scaled_distance : scaled_distance_stmt := by
  intro S _ u v b s hb hs
  unfold distance
  simp_rw [← mul_sub, mul_pow]
  rw [← mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hb.le]
  field_simp

def later_slots_stmt : Prop :=
  ∀ {S : Type} [Fintype S] [Nonempty S] (T : Type) [Fintype T] (u v : S → ℝ) {s : ℝ},
    0 < s → 4 * Fintype.card T ≤ Fintype.card S →
    distance (fun _ : T => center u) (fun _ => center v)/s ≤ (1/2)*(distance u v/s)

theorem later_slots : later_slots_stmt := by
  intro S _ _ T _ u v s hs hc
  have h : 2 * √(Fintype.card T : ℝ) ≤ √(Fintype.card S : ℝ) := by
    have h' : 4 * (Fintype.card T : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast hc
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith
  rw [diagonal_distance, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hs.le
  obtain ⟨h₁, h₂⟩ := drift_bound u v
  have ht := mul_le_mul h₁ h (by positivity) ((abs_nonneg _).trans h₁)
  nlinarith only [ht,h₂]

def terminal_distance_stmt : Prop :=
  ∀ {S : Type} [Fintype S] [Nonempty S] (u v : S → ℝ) {s d : ℝ}, 0 < s → s ≤ d →
    4 ≤ Fintype.card S →
    √((center u-center v)^2+(bend (center u)/2-bend (center v)/2)^2)/d ≤
      (3/4)*(distance u v/s)

theorem terminal_distance : terminal_distance_stmt := by
  intro S _ _ u v s d hs hd hc
  have ht : 2 ≤ √(Fintype.card S : ℝ) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    norm_num
    exact hc
  obtain ⟨h₁,h₂⟩ := drift_bound u v
  have hx := (mul_le_mul h₁ ht (by norm_num) ((abs_nonneg _).trans h₁)).trans h₂
  have hsq := pow_le_pow_left₀ (by positivity) hx 2
  rw [mul_pow, sq_abs] at hsq
  rw [← mul_div_assoc]
  have hp : 0 ≤ distance u v := Real.sqrt_nonneg _
  refine (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hs hd).trans ?_
  refine div_le_div_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩) hs.le
  nlinarith only [hsq,(bend_contraction (center u) (center v)).2,sq_nonneg (distance u v)]

def optimum_bounds_stmt : Prop :=
  ∀ {z D : ℝ}, 0 ≤ D → boxReward z D ≤ gain 1 ∧
    (z ≤ 1/2 → boxReward z D + 1/16 ≤ gain 1) ∧
    (∀ s, z ≤ s → boxReward z D ≤ gain s) ∧
    (∀ s, s ≤ 1 → boxReward s 0 = gain s)

theorem optimum_bounds : optimum_bounds_stmt := by
  intro z D h
  unfold boxReward gain
  refine ⟨by linarith [min_le_left (1:ℝ) z], fun _ => ?_, fun s _ => ?_, fun s hs => ?_⟩
  · linarith [min_le_right (1:ℝ) z]
  · linarith [min_le_right (1:ℝ) z]
  · rw [min_eq_right hs]; ring

/- Probability conventions shared with the finite experiment analysis in FRL-767. -/

def law {S : Type} [Fintype S] (p : S → ℝ) : Prop := (∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1

def avg {S : Type} [Fintype S] (p v : S → ℝ) : ℝ := ∑ s, p s * v s

def aff {S : Type} [Fintype S] (p q : S → ℝ) : ℝ := ∑ s, √(p s) * √(q s)

def hel {S : Type} [Fintype S] (p q : S → ℝ) : ℝ :=
  ∑ s, (√(p s) - √(q s))^2

def tax {S : Type} [Fintype S] (p q : S → ℝ) : ℝ := ∑ s, |p s - q s|

lemma hel_pos {S : Type} [Fintype S] (p q : S → ℝ) : 0 ≤ hel p q :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma aff_eq {S : Type} [Fintype S] {p q : S → ℝ} (hp : law p) (hq : law q) :
    hel p q = 2 - 2 * aff p q := by
  unfold hel aff
  have he (i : S) :
      (√(p i) - √(q i))^2 = p i + q i - 2 * (√(p i) * √(q i)) := by
    nlinarith [Real.sq_sqrt (hp.1 i), Real.sq_sqrt (hq.1 i)]
  simp_rw [he]
  rw [sum_sub_distrib, sum_add_distrib, ← Finset.mul_sum, hp.2, hq.2]
  ring

def aff_range_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {p q : S → ℝ}, law p → law q →
    0 ≤ aff p q ∧ aff p q ≤ 1

theorem aff_range : aff_range_stmt := by
  intro S _ p q hp hq
  exact ⟨sum_nonneg (by intros; positivity), by linarith [hel_pos p q, aff_eq hp hq]⟩

def variation_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {p q : S → ℝ}, law p → law q →
    tax p q ≤ 2 * √(hel p q)

theorem variation : variation_stmt := by
  intro S _ p q hp hq
  let x := fun i => √(p i) - √(q i)
  let y := fun i => √(p i) + √(q i)
  have id (i : S) : |p i - q i| = |x i| * y i := by
    have he : p i - q i = x i * y i := by
      unfold x y
      nlinarith [Real.sq_sqrt (hp.1 i), Real.sq_sqrt (hq.1 i)]
    rw [he, abs_mul, abs_of_nonneg (show 0 ≤ y i by unfold y; positivity)]
  have hsum : ∑ i, y i ^ 2 ≤ 4 := by
    calc
      _ ≤ ∑ i, (2 * p i + 2 * q i) := by
        apply sum_le_sum
        intro i _
        unfold y
        nlinarith [Real.sq_sqrt (hp.1 i), Real.sq_sqrt (hq.1 i),
          sq_nonneg (√(p i) - √(q i))]
      _ = 4 := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, hp.2, hq.2]; norm_num
  have hc := Real.sqrt_le_sqrt (sum_mul_sq_le_sq_mul_sq univ (fun i => |x i|) y)
  simp only [Real.sqrt_sq_eq_abs, sq_abs] at hc
  rw [Real.sqrt_mul (by positivity)] at hc
  unfold tax
  simp_rw [id]
  rw [mul_comm (2 : ℝ)]
  exact (le_abs_self _).trans (hc.trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩)
      (Real.sqrt_nonneg _)))

def hel_triangle_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (p q r : S → ℝ),
    hel p r ≤ 2 * hel p q + 2 * hel q r

theorem hel_triangle : hel_triangle_stmt := by
  intro S _ p q r
  unfold hel
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  nlinarith [sq_nonneg (√(p i) - 2 * √(q i) + √(r i))]


def avg_mono_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {p u v : S → ℝ}, law p → (∀ i, u i ≤ v i) → avg p u ≤ avg p v

theorem avg_mono : avg_mono_stmt := by
  intro S _ p u v hp h
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp.1 i)

def avg_linear_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {p : S → ℝ}, law p → ∀ (a b c : ℝ) (f g : S → ℝ),
    avg p (fun i => a*f i + b*g i + c) = a*avg p f + b*avg p g + c

theorem avg_linear : avg_linear_stmt := by
  intro S _ p hp a b c f g
  unfold avg
  simp_rw [mul_add]
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, hp.2, one_mul, mul_sum, mul_sum]
  congr 1
  exact congrArg₂ (·+·) (sum_congr rfl fun i _ => by ring) (sum_congr rfl fun i _ => by ring)

def chance {S : Type} [Fintype S] (p : S → ℝ) (b : S → Prop) : ℝ :=
  avg p fun i => if b i then 1 else 0

def tail_charge_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {p v : S → ℝ}, law p → (∀ i, 0 ≤ v i) →
    ∀ {t : ℝ} {b : S → Prop}, (∀ i, b i → t ≤ v i) → t*chance p b ≤ avg p v

theorem tail_charge : tail_charge_stmt := by
  intro S _ p v hp hv t b h
  unfold chance avg
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm t]
  refine mul_le_mul_of_nonneg_left ?_ (hp.1 i)
  by_cases hb : b i
  · simpa [hb] using h i hb
  simpa [hb] using hv i

/- Arbitrary deterministic response to a fixed tape of coins. The payload
in the two experiments can differ after committing to a marked branch. -/
def hit {S : Type} (mark : S → Prop) (step : S → S) : ℕ → S → Prop
  | 0, _ => False
  | n+1, s => mark s ∨ hit mark step n (step s)

def first_mark_stmt : Prop :=
  ∀ {S : Type} (mark : S → Prop) {u v : S → S}, (∀ s, ¬mark s → u s = v s) →
    ∀ n, hit mark u n = hit mark v n

theorem first_mark : first_mark_stmt := by
  intro S mark u v h n
  induction n with
  | zero => rfl
  | succ n ih =>
    funext s
    by_cases hs : mark s
    · simp [hit, hs]
    rw [hit, hit, h s hs, ih]

def linear_obstruction_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {p R B : S → ℝ} {K H δ : ℝ}, law p →
    0 < K → 0 < H → (∀ i, 0 ≤ B i) → avg p B ≤ K*δ →
    (∀ i, H/16 * (K-B i) ≤ R i) →
    (1-δ)*H*K/16 ≤ avg p R ∧ chance p (fun i => R i < H*K/32) ≤ 2*δ

theorem linear_obstruction : linear_obstruction_stmt := by
  intro S _ p R B K H δ hp hk hh hb he h
  constructor
  · have h' := avg_mono (p:=p) (u:=fun i => -(H/16)*B i+0*B i+H*K/16) (v:=R)
      hp (fun i => by linarith [h i])
    rw [avg_linear hp] at h'
    nlinarith only [mul_le_mul_of_nonneg_left he hh.le,h']
  refine le_of_mul_le_mul_left ?_ (show 0 < K/2 by positivity)
  refine (tail_charge hp hb fun i hi => ?_).trans ?_
  · apply le_of_mul_le_mul_left _ hh
    linarith [h i]
  linarith

/- A profile is indexed by supported costs. An uncertainty bound is
attained on one edge for compact sets. No shared probabilities are needed. -/

def cert {S Θ : Type} (cost : S → Θ → ℝ) (c : ℝ) : Prop :=
  ∀ i θ, cost i θ ≤ c

def diam {S Θ : Type} (cost : S → Θ → ℝ) (u : ℝ) : Prop :=
  (∀ i θ ν, |cost i θ - cost i ν| ≤ u) ∧ ∃ i θ ν, |cost i θ - cost i ν| = u

def throttle {S Θ : Type} (cost : S → Θ → ℝ) (z : S → ℝ) (r : ℝ) (i : S) (θ : Θ) : ℝ :=
  (1-r)*z i + r*cost i θ

def profile_scale_stmt : Prop :=
  ∀ {S Θ : Type} {cost : S → Θ → ℝ} {u r : ℝ} (z : S → ℝ),
    diam cost u → 0 ≤ r → diam (throttle cost z r) (r*u)

theorem profile_scale : profile_scale_stmt := by
  rintro S Θ cost u r z ⟨h, i, θ, ν, he⟩ hr
  have hz (j : S) (a b : Θ) :
      |throttle cost z r j a - throttle cost z r j b| = r*|cost j a-cost j b| := by
    unfold throttle
    rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hr]
  exact ⟨fun j a b => (hz j a b).trans_le (mul_le_mul_of_nonneg_left (h j a b) hr),
    i,θ,ν, (hz i θ ν).trans (congrArg (r * ·) he)⟩

def robust_radius_stmt : Prop :=
  ∀ {u Δ r : ℝ}, 0 < Δ → 0 ≤ u →
    (r ≤ Δ/(Δ+u) ↔ r*u ≤ (1-r)*Δ) ∧ Δ/(Δ+u) ≤ 1 ∧ 0 < Δ/(Δ+u)

theorem robust_radius : robust_radius_stmt := by
  intro u Δ r hd hu
  have hp : 0 < Δ+u := by positivity
  rw [le_div_iff₀ hp, div_le_iff₀ hp]
  exact ⟨⟨fun _ => by linarith, fun _ => by linarith⟩, by linarith, by positivity⟩

def robust_repair_stmt : Prop :=
  ∀ {S Θ : Type} {cost : S → Θ → ℝ} {z : S → ℝ} {u r c Δ ζ : ℝ},
    0 < Δ → diam cost u → (∀ i, z i ≤ c-Δ) → (∃ θ, ∀ i, cost i θ ≤ c) →
    0 ≤ r → (1-ζ)*(Δ/(Δ+u)) ≤ r → r ≤ Δ/(Δ+u) →
    cert (throttle cost z r) c ∧ diam (throttle cost z r) (r*u) ∧
      1-r ≤ r*u/Δ+ζ

theorem robust_repair : robust_repair_stmt := by
  rintro S Θ cost z u r c Δ ζ hd h hz ⟨θ, hθ⟩ hr hm hu
  obtain ⟨a,b,g,hg⟩ := h.2
  have hp := (abs_nonneg _).trans_eq hg
  obtain ⟨he,hl,_⟩ := robust_radius (r:=r) hd hp
  refine ⟨?_, profile_scale z h hr, ?_⟩
  · intro i ν
    have hb : cost i ν ≤ c+u := by
      linarith [(le_abs_self _).trans (h.1 i ν θ), hθ i]
    unfold throttle
    linarith [he.mp hu, mul_le_mul_of_nonneg_left hb hr,
      mul_le_mul_of_nonneg_left (hz i) (sub_nonneg.mpr (hu.trans hl))]
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at hm
  rw [← sub_le_iff_le_add, le_div_iff₀ hd]
  linarith

def mesh_index_stmt : Prop :=
  ∀ {q t : ℝ} {n : ℕ}, 0 < q → q < 1 → q^n ≤ t → t ≤ 1 →
    ∃ m ≤ n, q*t ≤ q^m ∧ q^m ≤ t

theorem mesh_index : mesh_index_stmt := by
  intro q t n hq hq' ht ht'
  have hex : ∃ m : ℕ, q^m ≤ t := ⟨n,ht⟩
  refine ⟨Nat.find hex, Nat.find_min' hex ht, ?_, Nat.find_spec hex⟩
  cases hm : Nat.find hex with
  | zero =>
    rw [pow_zero]
    exact (mul_le_of_le_one_right hq.le ht').trans hq'.le
  | succ j =>
    have hj : j < Nat.find hex := by rw [hm]; exact Nat.lt_succ_self _
    have he := lt_of_not_ge (Nat.find_min hex hj)
    rw [pow_succ', mul_le_mul_iff_right₀ hq]
    exact he.le

def bottom_load_stmt : Prop :=
  ∀ {l s Δ u c b a : ℝ}, 0 < Δ → 0 ≤ u → 0 ≤ s → s ≤ Δ → s ≤ l → l ≤ 1 →
    b ≤ c-Δ → a ≤ 1 → Δ/(Δ+u) ≤ s/l → 0 < l →
    b+s*a ≤ c ∧ l-s ≤ (s/l)*u/Δ

theorem bottom_load : bottom_load_stmt := by
  intro l s Δ u c b a hd hu hs hs' hsl hl hb ha ht hp
  refine ⟨by linarith [mul_le_of_le_one_right hs ha], ?_⟩
  have hx := (div_le_iff₀ (show 0 < Δ+u by positivity)).mp ht
  have h' : l-s ≤ 1-s/l := by
    rw [le_sub_comm, div_le_iff₀ hp]
    nlinarith
  exact h'.trans ((le_div_iff₀ hd).mpr (by linarith))

/- Determinants for frozen episode batches. We prove the rank-one
identity by row operations and compare the quadratic forms directly. -/
abbrev Vec (d : ℕ) := Fin d → ℝ
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

def outer {d : ℕ} (u v : Vec d) : Mat d := Matrix.vecMulVec u v

def one_row_stmt : Prop :=
  ∀ {d : ℕ} (i : Fin d) (v : Vec d), Matrix.det ((1 : Mat d).updateRow i v) = v i

theorem one_row : one_row_stmt := by
  intro d i v
  have h : (∑ j, v j • (1 : Mat d) j) = v := by
    ext k
    simp [sum_apply, Matrix.one_apply]
  simpa only [h, Matrix.det_one, smul_eq_mul, mul_one] using
    Matrix.det_updateRow_sum (1 : Mat d) i v

def changed_row_stmt : Prop :=
  ∀ {d : ℕ} (i : Fin d) (u v : Vec d),
    Matrix.det ((1 + outer u v).updateRow i v) = v i

theorem changed_row : changed_row_stmt := by
  intro d i u v
  refine Eq.trans ?_ (one_row i v)
  refine Matrix.det_eq_of_forall_row_eq_smul_add_const (fun j => if j=i then 0 else u j)
    i (by simp) ?_
  intro j k
  by_cases hj : j=i <;> simp +contextual [Matrix.updateRow_apply, hj, outer, Matrix.vecMulVec_apply]

def rank_increment_stmt : Prop :=
  ∀ {d : ℕ} (u v : Vec d), Matrix.det (1 + outer u v) = 1 + u ⬝ᵥ v

theorem rank_increment : rank_increment_stmt := by
  intro d u v
  let a (s : Finset (Fin d)) := fun j => if j ∈ s then u j else 0
  have h (s : Finset (Fin d)) :
      Matrix.det (1 + outer (a s) v) = 1 + ∑ j ∈ s, u j * v j := by
    induction s using Finset.induction_on with
    | empty =>
      have he : outer (a ∅) v = 0 := by ext; simp [a,outer, Matrix.vecMulVec_apply]
      rw [he, add_zero, Matrix.det_one, sum_empty, add_zero]
    | @insert i s hi ih =>
      let M := 1 + outer (a s) v
      have he : 1 + outer (a (insert i s)) v = M.updateRow i (M i + u i • v) := by
        ext j k
        by_cases hj : j = i
        · simp [Matrix.updateRow_apply, M, a, hj, hi, outer, Matrix.vecMulVec_apply]
        simp [Matrix.updateRow_apply, M, a, hj, outer, Matrix.vecMulVec_apply]
      rw [he, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, Matrix.det_updateRow_smul,
        sum_insert hi]
      unfold M
      rw [changed_row, ih]
      ring
  have ha : a univ = u := by ext; simp [a]
  simpa only [ha,dotProduct] using h univ

def bump {d : ℕ} (M : Mat d) (u : Vec d) := M + outer u u
def bil {d : ℕ} (M : Mat d) (u v : Vec d) := u ⬝ᵥ M.mulVec v
def quad {d : ℕ} (M : Mat d) (u : Vec d) : ℝ := bil M u u
def lev {d : ℕ} (M : Mat d) (u : Vec d) : ℝ := quad M⁻¹ u
def regular {d : ℕ} (M : Mat d) : Prop :=
  0 < M.det ∧ (∀ u v, bil M u v = bil M v u) ∧ (∀ u, u ⬝ᵥ u ≤ quad M u)

def solve_step_stmt : Prop :=
  ∀ {d : ℕ} {M : Mat d}, 0 < M.det → ∀ u, M.mulVec (M⁻¹.mulVec u) = u

theorem solve_step : solve_step_stmt := by
  intro d M h u
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.ne'),
    Matrix.one_mulVec]

def determinant_step_stmt : Prop :=
  ∀ {d : ℕ} {M : Mat d}, 0 < M.det → ∀ u, (bump M u).det = M.det * (1 + lev M u)

theorem determinant_step : determinant_step_stmt := by
  intro d M hp u
  have hz : bump M u = M * (1 + outer (M⁻¹.mulVec u) u) := by
    rw [mul_add, mul_one]
    unfold bump outer
    rw [Matrix.mul_vecMulVec, solve_step hp]
  rw [hz, Matrix.det_mul, rank_increment, dotProduct_comm]
  rfl

lemma norm2_nonneg {d : ℕ} (x : Vec d) : 0 ≤ x ⬝ᵥ x :=
  sum_nonneg fun _ _ => mul_self_nonneg _

lemma quadratic_pos {d : ℕ} {M : Mat d} (h : regular M) (x : Vec d) :
    0 ≤ quad M x := (norm2_nonneg x).trans (h.2.2 x)

def inverse_energy_stmt : Prop :=
  ∀ {d : ℕ} {M : Mat d}, regular M → ∀ u, quad M (M⁻¹.mulVec u) = lev M u ∧ 0 ≤ lev M u

theorem inverse_energy : inverse_energy_stmt := by
  intro d M h u
  have he : quad M (M⁻¹.mulVec u) = lev M u := by
    unfold quad bil
    rw [solve_step h.1, dotProduct_comm]
    rfl
  exact ⟨he, (quadratic_pos h _).trans_eq he⟩

def bump_energy_stmt : Prop :=
  ∀ {d : ℕ} (M : Mat d) (u v w : Vec d),
    bil (bump M u) v w = bil M v w + (v ⬝ᵥ u)*(w ⬝ᵥ u)

theorem bump_energy : bump_energy_stmt := by
  intro d M u v w
  unfold bil bump outer
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.vecMulVec_mulVec]
  congr 1
  rw [dotProduct_comm w, dotProduct_smul]
  rfl

def identity_regular_stmt : Prop :=
  ∀ d, regular (1 : Mat d)

theorem identity_regular : identity_regular_stmt := by
  intro d
  refine ⟨by rw [Matrix.det_one]; norm_num, fun u v => ?_,fun u => ?_⟩
  · simp only [bil, Matrix.one_mulVec, dotProduct_comm u v]
  simp only [quad, bil, Matrix.one_mulVec, le_refl]

def regular_update_stmt : Prop :=
  ∀ {d : ℕ} {M : Mat d}, regular M → ∀ u, regular (bump M u)

theorem regular_update : regular_update_stmt := by
  intro d M h u
  refine ⟨?_,fun v w => ?_,fun v => ?_⟩
  · rw [determinant_step h.1]
    exact mul_pos h.1 (by linarith [(inverse_energy h u).2])
  · rw [bump_energy, bump_energy, h.2.1 v w, mul_comm (v ⬝ᵥ u)]
  exact (h.2.2 v).trans ((le_add_of_nonneg_right (mul_self_nonneg _)).trans_eq
    (bump_energy M u v v).symm)

def quad_expand_stmt : Prop :=
  ∀ {d : ℕ} {M : Mat d}, regular M → ∀ (u v : Vec d) (t : ℝ),
    quad M (u - t • v) = quad M u - 2*t*bil M u v + t^2*quad M v

theorem quad_expand : quad_expand_stmt := by
  intro d M h u v t
  have e := h.2.1 v u
  unfold quad bil at *
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_smul,
    smul_dotProduct, dotProduct_sub, dotProduct_smul, e]
  simp only [smul_eq_mul]
  ring

def leverage_variational_stmt : Prop :=
  ∀ {d : ℕ} {M : Mat d}, regular M → ∀ (u v : Vec d) (t : ℝ),
    2*t*(v ⬝ᵥ u) ≤ lev M u + t^2*quad M v

theorem leverage_variational : leverage_variational_stmt := by
  intro d M h u v t
  have g := quadratic_pos h (M⁻¹.mulVec u - t • v)
  rw [quad_expand h, (inverse_energy h u).1, h.2.1] at g
  have he : bil M v (M⁻¹.mulVec u) = v ⬝ᵥ u := by
    unfold bil
    rw [solve_step h.1]
  rw [he] at g
  linarith

def ellipsoid_test_stmt : Prop :=
  ∀ {d : ℕ} {M : Mat d}, regular M → ∀ (u v : Vec d), (v ⬝ᵥ u)^2 ≤ quad M v * lev M u

theorem ellipsoid_test : ellipsoid_test_stmt := by
  intro d M h u v
  rcases (quadratic_pos h v).eq_or_lt with he|hp
  · have hz : v = 0 := by
      ext i
      have hi := single_le_sum (f := fun j => v j*v j) (fun j _ => mul_self_nonneg _)
        (mem_univ i)
      have hv : v i*v i ≤ 0 := (hi.trans (h.2.2 v)).trans_eq he.symm
      simp only [Pi.zero_apply]
      nlinarith
    rw [← he, hz, zero_dotProduct, zero_mul, zero_pow (by decide : 2 ≠ 0)]
  have g := leverage_variational h u v ((v ⬝ᵥ u)/quad M v)
  field_simp at g
  linarith

def batch {d : ℕ} {S : Type} (M : Mat d) (X : S → Vec d) (s : Finset S) : Mat d :=
  M + ∑ i ∈ s, outer (X i) (X i)

def frozen {d : ℕ} {S : Type} (M : Mat d) (X : S → Vec d) (s : Finset S) : ℝ :=
  ∑ i ∈ s, lev M (X i)

lemma batch_insert {d : ℕ} {S : Type} (M : Mat d) (X : S → Vec d) {s : Finset S}
    {i : S} (hi : i ∉ s) :
    batch M X (insert i s) = bump (batch M X s) (X i) := by
  unfold batch bump
  rw [sum_insert hi, add_comm (outer _ _), add_assoc]

def batch_identity_stmt : Prop :=
  ∀ {d : ℕ} {S : Type} {M : Mat d} (X : S → Vec d) (s : Finset S), regular M →
    regular (batch M X s) ∧ 0 ≤ frozen M X s ∧
    ∀ v, quad (batch M X s) v = quad M v + ∑ i ∈ s, (v ⬝ᵥ X i)^2

theorem batch_identity : batch_identity_stmt := by
  intro d S M X s h
  induction s using Finset.induction_on with
  | empty => simp [batch, frozen, h]
  | @insert i s hi ih =>
    rw [batch_insert M X hi]
    refine ⟨regular_update ih.1 _, sum_nonneg fun j _ => (inverse_energy h (X j)).2, ?_⟩
    intro v
    change bil _ v v = _
    rw [bump_energy, ← sq, sum_insert hi]
    change quad (batch M X s) v + _ = _
    rw [ih.2.2]
    ring

def frozen_comparison_stmt : Prop :=
  ∀ {d : ℕ} {S : Type} {M : Mat d} (X : S → Vec d) (s : Finset S), regular M →
    ∀ v, quad (batch M X s) v ≤ (1+frozen M X s)*quad M v

theorem frozen_comparison : frozen_comparison_stmt := by
  intro d S M X s h v
  rw [(batch_identity X s h).2.2, mul_comm, mul_add, mul_one]
  unfold frozen
  rw [mul_sum]
  exact add_le_add_left (sum_le_sum fun i _ => ellipsoid_test h _ _) _

def stale_leverage_stmt : Prop :=
  ∀ {d : ℕ} {M N : Mat d} {c : ℝ}, regular M → regular N → 0 < c →
    (∀ v, quad N v ≤ c*quad M v) → ∀ u, lev M u ≤ c*lev N u

theorem stale_leverage : stale_leverage_stmt := by
  intro d M N c h g hc hq u
  let v := M⁻¹.mulVec u
  have h₀ : v ⬝ᵥ u = lev M u := dotProduct_comm _ _
  have hx : quad N v ≤ c*lev M u := (hq v).trans_eq (by rw [(inverse_energy h u).1])
  have he := leverage_variational g u v (1/c)
  rw [h₀] at he
  field_simp at he
  apply le_of_mul_le_mul_left _ hc
  linarith

def frozen_determinant_stmt : Prop :=
  ∀ {d : ℕ} {S : Type} {M : Mat d} (X : S → Vec d) (s : Finset S), regular M →
    M.det * (1+frozen M X s) ≤ (batch M X s).det

theorem frozen_determinant : frozen_determinant_stmt := by
  intro d S M X s h
  induction s using Finset.induction_on with
  | empty => simp [batch, frozen]
  | @insert i s hi ih =>
    obtain ⟨hr,hz,_⟩ := batch_identity X s h
    have hle := stale_leverage h hr (show 0 < 1+frozen M X s by linarith)
      (frozen_comparison X s h) (X i)
    have hs : frozen M X (insert i s) = lev M (X i) + frozen M X s := sum_insert hi
    rw [batch_insert M X hi, determinant_step hr.1,hs]
    have hn := (inverse_energy hr (X i)).2
    linarith only [mul_le_mul_of_nonneg_left hle h.1.le,
      mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+lev (batch M X s) (X i) by positivity)]

/- Successively replace rows by coordinate vectors. Symmetry is only
used for the original matrix. Solutions vanish on the replaced rows. -/
def mask {d : ℕ} (M : Mat d) (s : Finset (Fin d)) : Mat d :=
  Matrix.of fun i => if i ∈ s then (1 : Mat d) i else M i

def row_replacement_stmt : Prop :=
  ∀ {d : ℕ} {N : Mat d}, 0 < N.det → ∀ i,
    Matrix.det (N.updateRow i ((1 : Mat d) i)) = N⁻¹ i i * N.det

theorem row_replacement : row_replacement_stmt := by
  intro d N h i
  have he : ∑ j, N⁻¹ i j • N j = (1 : Mat d) i := by
    ext k
    simp only [sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.ne')]
  rw [← he, Matrix.det_updateRow_sum, smul_eq_mul]

def diagonal_form_stmt : Prop :=
  ∀ {d : ℕ} (M : Mat d) i, quad M (Pi.single i 1) = M i i ∧ lev M (Pi.single i 1) = M⁻¹ i i

theorem diagonal_form : diagonal_form_stmt := by
  intro d M i
  simp only [lev,quad,bil,single_dotProduct,one_mul,Matrix.mulVec_single_one,
    Matrix.col_apply, and_self]

def masked_solve_stmt : Prop :=
  ∀ {d : ℕ} (M : Mat d) (s : Finset (Fin d)) (i : Fin d) (v : Vec d), i ∉ s →
    (mask M s).mulVec v = Pi.single i 1 →
    (∀ j ∈ s, v j = 0) ∧ (M.mulVec v) i = 1 ∧ quad M v = v i

theorem masked_solve : masked_solve_stmt := by
  intro d M s i v hi h
  have hv (j : Fin d) (hj : j ∈ s) : v j = 0 := by
    have hn : j ≠ i := by rintro rfl; contradiction
    have he : (mask M s) j = (1 : Mat d) j := if_pos hj
    have hx := congrFun h j
    change mask M s j ⬝ᵥ v = _ at hx
    rw [he, Pi.single_eq_of_ne hn] at hx
    exact (congrFun (Matrix.one_mulVec v) j).symm.trans hx
  have hu (j : Fin d) (hj : j ∉ s) : (M.mulVec v) j = (Pi.single i 1 : Vec d) j := by
    have he : (mask M s) j = M j := if_neg hj
    change M j ⬝ᵥ v = _
    rw [← he]
    exact congrFun h j
  refine ⟨hv, by rw [hu i hi, Pi.single_eq_same], ?_⟩
  calc
    _ = v ⬝ᵥ (Pi.single i 1) := by
      unfold quad bil dotProduct
      refine sum_congr rfl fun j _ => ?_
      ·
        by_cases hj : j ∈ s
        · rw [hv j hj, zero_mul, zero_mul]
        rw [hu j hj]
    _ = _ := by rw [dotProduct_single, mul_one]

def masked_inverse_stmt : Prop :=
  ∀ {d : ℕ} {M : Mat d} {C : ℝ}, regular M → 0 < C → (∀ i, M i i ≤ C) →
    ∀ s i, i ∉ s → 0 < (mask M s).det → 1 ≤ C*(mask M s)⁻¹ i i

theorem masked_inverse : masked_inverse_stmt := by
  intro d M C hr hc hu s i hi h
  let v := (mask M s)⁻¹.mulVec (Pi.single i 1)
  obtain ⟨_, hv, he⟩ := masked_solve M s i v hi (solve_step h _)
  have hi' : bil M v (Pi.single i 1) = 1 := by
    rw [hr.2.1]
    unfold bil
    rw [single_dotProduct, one_mul, hv]
  have hx := quadratic_pos hr (v - (1/C) • (Pi.single i 1 : Vec d))
  rw [quad_expand hr, he, hi', (diagonal_form M i).1] at hx
  have hvi : v i = (mask M s)⁻¹ i i := by
    unfold v
    rw [Matrix.mulVec_single_one,Matrix.col_apply]
  rw [hvi] at hx
  field_simp at hx
  apply le_of_mul_le_mul_left _ hc
  linarith only [hx, hu i]

def determinant_cap_stmt : Prop :=
  ∀ {d : ℕ} {M : Mat d} {C : ℝ}, regular M → 0 < C → (∀ i, M i i ≤ C) → M.det ≤ C^d

theorem determinant_cap : determinant_cap_stmt := by
  intro d M C h hc hu
  have chain (s : Finset (Fin d)) : 0 < (mask M s).det ∧ M.det ≤ C^s.card * (mask M s).det := by
    induction s using Finset.induction_on with
    | empty =>
      have he : mask M ∅ = M := by ext; simp [mask]
      simpa only [he, card_empty, pow_zero, one_mul, le_refl, and_true] using h.1
    | @insert i s hi ih =>
      have he : mask M (insert i s) = (mask M s).updateRow i ((1 : Mat d) i) := by
        ext j k
        by_cases hj : j = i <;> simp [mask, Matrix.updateRow_apply, hj]
      rw [he, row_replacement ih.1, card_insert_of_notMem hi, pow_succ]
      have hx := masked_inverse h hc hu s i hi ih.1
      have hp : 0 < (mask M s)⁻¹ i i := pos_of_mul_pos_right (by linarith : 0 < C*(mask M s)⁻¹ i i) hc.le
      refine ⟨mul_pos hp ih.1, ih.2.trans ?_⟩
      rw [mul_assoc, ← mul_assoc C]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left ih.1.le hx) (by positivity)
  have hm : mask M univ = 1 := by ext; simp [mask]
  simpa only [hm,Matrix.det_one,card_univ,Fintype.card_fin,mul_one] using (chain univ).2

def capped_log_stmt : Prop :=
  ∀ {v : ℝ}, 0 ≤ v → min 1 v ≤ 2*Real.log (1+v)

theorem capped_log : capped_log_stmt := by
  intro v hv
  have h := Real.log_le_sub_one_of_pos (show 0 < (1+v)⁻¹ by positivity)
  rw [Real.log_inv, le_sub_iff_add_le, ← one_div, le_div_iff₀ (by positivity)] at h
  apply le_of_mul_le_mul_left _ (show 0 < 1+v by positivity)
  linarith only [h, min_le_right (1:ℝ) v,
    mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) v) hv]

def batch_charge_stmt : Prop :=
  ∀ {d : ℕ} {S : Type} {M : Mat d} (X : S → Vec d) (s : Finset S), regular M →
    min 1 (frozen M X s) ≤ 2*(Real.log (batch M X s).det - Real.log M.det)

theorem batch_charge : batch_charge_stmt := by
  intro d S M X s h
  have hp := (batch_identity X s h).2.1
  have he := Real.log_le_log (mul_pos h.1 (show 0 < 1+frozen M X s by positivity))
    (frozen_determinant X s h)
  rw [Real.log_mul h.1.ne' (by positivity)] at he
  linarith [capped_log hp]

def info {d : ℕ} {S : Type} (X : ℕ → S → Vec d) (s : ℕ → Finset S) : ℕ → Mat d
  | 0 => 1
  | k+1 => batch (info X s k) (X k) (s k)

def running_form_stmt : Prop :=
  ∀ {d : ℕ} {S : Type} (X : ℕ → S → Vec d) (s : ℕ → Finset S) (n : ℕ),
    regular (info X s n) ∧ ∀ v, quad (info X s n) v =
    v ⬝ᵥ v + ∑ k ∈ range n, ∑ i ∈ s k, (v ⬝ᵥ X k i)^2

theorem running_form : running_form_stmt := by
  intro d S X s n
  induction n with
  | zero =>
    exact ⟨identity_regular _, fun v => by simp [info, quad, bil]⟩
  | succ n ih =>
    rw [info]
    obtain ⟨hr,_,he⟩ := batch_identity (X n) (s n) ih.1
    exact ⟨hr,fun v => by rw [he, ih.2, sum_range_succ, add_assoc]⟩

def frozen_budget_stmt : Prop :=
  ∀ {d : ℕ} {S : Type} (X : ℕ → S → Vec d) (s : ℕ → Finset S) (n : ℕ) {A : ℝ}, 0 ≤ A →
    (∑ k ∈ range n, ∑ i ∈ s k, X k i ⬝ᵥ X k i) ≤ A →
    (∑ k ∈ range n, min 1 (frozen (info X s k) (X k) (s k))) ≤ 2*d*Real.log (1+A)

theorem frozen_budget : frozen_budget_stmt := by
  intro d S X s n A hp h
  have hu (j : Fin d) : info X s n j j ≤ 1+A := by
    rw [← (diagonal_form (info X s n) j).1,(running_form _ _ _).2, single_dotProduct, Pi.single_eq_same,
      mul_one]
    refine add_le_add_left ?_ _
    refine le_trans ?_ h
    refine sum_le_sum fun k _ => sum_le_sum fun i _ => ?_
    rw [single_dotProduct, one_mul, sq]
    exact single_le_sum (f:=fun a => X k i a*X k i a) (fun _ _ => mul_self_nonneg _) (mem_univ j)
  have h' := (running_form X s n).1
  have hl := Real.log_le_log h'.1 (determinant_cap h' (by positivity) hu)
  rw [Real.log_pow] at hl
  have hb (k : ℕ) : min 1 (frozen (info X s k) (X k) (s k)) ≤
      2*(Real.log (info X s (k+1)).det - Real.log (info X s k).det) :=
    batch_charge _ _ (running_form _ _ _).1
  refine (sum_le_sum (s:=range n) (fun k _ => hb k)).trans ?_
  rw [← mul_sum, sum_range_sub (fun k => Real.log (info X s k).det), info, Matrix.det_one,
    Real.log_one]
  linarith

/- Likelihood envelopes. Floors need not be equal and are not
statistical lower bounds on the true probabilities. -/
def envelope {S : Type} [Fintype S] (p f : S → ℝ) (i : S) : ℝ :=
  (p i+f i)/(1+∑ j, f j)

def envelope_law_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {p f : S → ℝ},
    law p → (∀ i, 0 ≤ f i) → law (envelope p f)

theorem envelope_law : envelope_law_stmt := by
  intro S _ p f hp hf
  have hh : 0 ≤ ∑ j, f j := sum_nonneg fun j _ => hf j
  refine ⟨fun i => div_nonneg (add_nonneg (hp.1 i) (hf i)) (by positivity), ?_⟩
  unfold envelope
  rw [← sum_div,sum_add_distrib, hp.2,div_self (by positivity)]

def envelope_coverage_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {p f q : S → ℝ}, law p → law q →
    (∀ i, 0 ≤ f i) → (∀ i, q i ≤ p i+f i) →
    (∀ i, q i ≤ (1+∑ j, f j)*envelope p f i) ∧
    tax q (envelope p f) ≤ 2*(∑ j, f j)

theorem envelope_coverage : envelope_coverage_stmt := by
  intro S _ p f q hp hq hf hh
  have he := envelope_law hp hf
  have hn : 0 ≤ ∑ j, f j := sum_nonneg fun j _ => hf j
  have h (i : S) : q i ≤ (1+∑ j, f j)*envelope p f i := by
    unfold envelope
    rw [mul_div_cancel₀ _ (by positivity)]
    exact hh i
  refine ⟨h, ?_⟩
  have hi (i : S) : |q i-envelope p f i| ≤ 2 * (∑ j, f j) * envelope p f i +
      envelope p f i - q i := by
    exact abs_le.mpr ⟨by nlinarith [he.1 i], by linarith [h i]⟩
  refine (sum_le_sum (s:=univ) (fun i _ => hi i)).trans ?_
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,he.2,hq.2]
  linarith

def raw_hellinger_stmt : Prop :=
  ∀ {p q : ℝ}, 0 ≤ p → 0 ≤ q → (√p-√q)^2 ≤ |p-q|

theorem raw_hellinger : raw_hellinger_stmt := by
  intro p q hp hq
  have h := Real.sq_sqrt hp
  have g := Real.sq_sqrt hq
  rcases le_total p q with hle|hle
  · nlinarith [Real.sqrt_le_sqrt hle,Real.sqrt_nonneg p, neg_le_abs (p-q)]
  nlinarith [Real.sqrt_le_sqrt hle,Real.sqrt_nonneg q, le_abs_self (p-q)]

def envelope_bias_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {p f q : S → ℝ}, law p → law q →
    (∀ i, 0 ≤ f i) → (∀ i, q i ≤ p i+f i) →
    hel (envelope p f) q ≤ 2*(∑ j, f j) ∧
    ∀ i, 0 < q i → Real.log (q i) ≤ Real.log (envelope p f i) + ∑ j, f j

theorem envelope_bias : envelope_bias_stmt := by
  intro S _ p f q hp hq hf hh
  obtain ⟨hu, ht⟩ := envelope_coverage hp hq hf hh
  have he := envelope_law hp hf
  constructor
  · exact (sum_le_sum fun i _ => (raw_hellinger (he.1 i) (hq.1 i)).trans_eq
      (abs_sub_comm _ _)).trans ht
  intro i hi
  have hn : 0 ≤ ∑ j, f j := sum_nonneg fun j _ => hf j
  have hx := Real.log_le_log hi (hu i)
  have hz := pos_of_mul_pos_right (hi.trans_le (hu i)) (by positivity)
  rw [Real.log_mul (by positivity) hz.ne'] at hx
  linarith [Real.log_le_sub_one_of_pos (show 0 < 1+∑ j, f j by positivity)]

def step_factor {S : Type} [Fintype S] (p q : S → ℝ) (i : S) : ℝ :=
  √(q i)/√(p i) * Real.exp (hel p q/2)

def likelihood_step_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {p q : S → ℝ}, law p → law q → (∀ i, 0 < p i) →
    avg p (step_factor p q) ≤ 1

theorem likelihood_step : likelihood_step_stmt := by
  intro S _ p q hp hq hs
  have he (i : S) : p i*step_factor p q i =
      (√(p i)*√(q i)) * Real.exp (hel p q/2) := by
    unfold step_factor
    rw [← mul_assoc]
    congr 1
    have hi := Real.sqrt_pos_of_pos (hs i)
    field_simp
    rw [Real.sq_sqrt (hp.1 i),mul_comm]
  unfold avg
  simp_rw [he]
  rw [← sum_mul]
  change aff p q * _ ≤ _
  have hx := Real.add_one_le_exp (-(hel p q/2))
  rw [Real.exp_neg, ← one_div,le_div_iff₀ (by positivity)] at hx
  exact (mul_le_mul_of_nonneg_right (show aff p q ≤ -(hel p q/2) + 1 by
    linarith [aff_eq hp hq]) (Real.exp_pos _).le).trans hx

inductive Capital (S : Type) [Fintype S] where
  | done
  | step (p f : S → ℝ) (hp : law p) (hf : ∀ i, 0 ≤ f i)
      (hm : avg p f ≤ 1) (next : S → Capital S)

def crossing {S : Type} [Fintype S] (a : ℝ) : Capital S → ℝ → ℝ
  | .done, x => if a ≤ x then 1 else 0
  | .step p f _ _ _ next, x =>
    if a ≤ x then 1 else avg p (fun i => crossing a (next i) (x*f i))

def any_prefix_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (t : Capital S) (a : ℝ) {x : ℝ}, 0 ≤ x → a*crossing a t x ≤ x

theorem any_prefix : any_prefix_stmt := by
  intro S _ t a
  induction t with
  | done =>
    intro x hx
    rw [crossing]
    split_ifs <;> simp_all
  | step p f hp hf hm next ih =>
    intro x hx
    rw [crossing]
    split
    · simpa
    unfold avg
    rw [mul_sum]
    have g (i : S) := mul_le_mul_of_nonneg_left (ih i (mul_nonneg hx (hf i))) (hp.1 i)
    calc
      _ ≤ ∑ i, p i * (x*f i) := sum_le_sum fun i _ => by rw [mul_left_comm]; exact g i
      _ = x * avg p f := by
        unfold avg
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by ring
      _ ≤ x := mul_le_of_le_one_right hx hm

def prefix_failure_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (t : Capital S) {η : ℝ}, 0 < η → crossing (1/η) t 1 ≤ η

theorem prefix_failure : prefix_failure_stmt := by
  intro S _ t η h
  have g := any_prefix t (1/η) (show (0:ℝ) ≤ 1 by norm_num)
  rwa [div_mul_eq_mul_div, one_mul, div_le_iff₀ h, one_mul] at g

def log_increment_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {p q : S → ℝ} (i : S), 0 < p i → 0 < q i →
    2*Real.log (step_factor p q i) = Real.log (q i) - Real.log (p i) + hel p q

theorem log_increment : log_increment_stmt := by
  intro S _ p q i hp hq
  unfold step_factor
  rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_exp, Real.log_sqrt hq.le, Real.log_sqrt hp.le]
  ring

def logLike {I S : Type} [Fintype I] (p : I → S → ℝ) (z : I → S) :=
  ∑ i, Real.log (p i (z i))

def likelihood_history_stmt : Prop :=
  ∀ {I S : Type} [Fintype I] [Fintype S] (p q : I → S → ℝ) (z : I → S) {B : ℝ},
    (∀ i, 0 < p i (z i)) → (∀ i, 0 < q i (z i)) →
    (∏ i, step_factor (p i) (q i) (z i)) ≤ Real.exp B →
    logLike q z - logLike p z + ∑ i, hel (p i) (q i) ≤ 2*B

theorem likelihood_history : likelihood_history_stmt := by
  intro I S _ _ p q z B hp hq h
  have hf (i : I) (_ : i ∈ univ) : 0 < step_factor (p i) (q i) (z i) :=
    mul_pos (div_pos (Real.sqrt_pos_of_pos (hq i)) (Real.sqrt_pos_of_pos (hp i)))
      (Real.exp_pos _)
  have hl := Real.log_le_log (prod_pos hf) h
  rw [Real.log_prod _ _ (fun i hi => (hf i hi).ne'), Real.log_exp] at hl
  unfold logLike
  rw [← sum_sub_distrib, ← sum_add_distrib]
  simp_rw [fun i => (log_increment (z i) (hp i) (hq i)).symm]
  rw [← mul_sum]
  linarith

def retained_history_stmt : Prop :=
  ∀ {I S : Type} [Fintype I] [Fintype S] (p q u : I → S → ℝ) (z : I → S) {B : ℝ},
    (∀ i, 0 < p i (z i)) → (∀ i, 0 < q i (z i)) →
    (∏ i, step_factor (p i) (q i) (z i)) ≤ Real.exp B →
    logLike u z ≤ logLike q z + 1 → (∑ i, hel (q i) (u i)) ≤ 2 →
    logLike u z ≤ logLike p z + 2*B+1 ∧
    (logLike p z ≤ logLike u z + 2*B+2 → (∑ i, hel (p i) (u i)) ≤ 8*B+12)

theorem retained_history : retained_history_stmt := by
  intro I S _ _ p q u z B hp hq hf hl hd
  have h := likelihood_history p q z hp hq hf
  have hz : 0 ≤ ∑ i, hel (p i) (q i) := sum_nonneg fun _ _ => hel_pos _ _
  refine ⟨by linarith, fun hu => ?_⟩
  have ht := sum_le_sum (s:=univ) fun i _ => hel_triangle (p i) (q i) (u i)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at ht
  linarith

/- Old rows use the original denominators. For a new row the maximum
probability may be attained by a different model in every column. -/
def past_column_stmt : Prop :=
  ∀ {p q D : ℝ}, 0 ≤ p → 0 ≤ q → p ≤ D → q ≤ D → 0 < D →
    (q-p)^2 / D ≤ 4*(√p-√q)^2

theorem past_column : past_column_stmt := by
  intro p q D hp hq h₁ h₂ hd
  have he : q-p = -(√p-√q)*(√p+√q) := by
    nlinarith [Real.sq_sqrt hp,Real.sq_sqrt hq]
  have hl : (√p+√q)^2 ≤ 4*D := by
    nlinarith [Real.sq_sqrt hp,Real.sq_sqrt hq,sq_nonneg (√p-√q)]
  rw [div_le_iff₀ hd,he,mul_pow,neg_sq]
  linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg (√p-√q))]

def current_column_stmt : Prop :=
  ∀ {p q u f D : ℝ}, 0 ≤ p → 0 ≤ q → |p-q| ≤ u → p ≤ D → q ≤ D →
    0 ≤ f → 0 < D → D ≤ p+u+f →
    (√p-√q)^2 ≤ 2*u^2 / D + f

theorem current_column : current_column_stmt := by
  intro p q u f D hp hq hu h₁ h₂ hf hd hb
  let g := (√p-√q)^2
  have hg : 0 ≤ g := sq_nonneg _
  have he : p-q = (√p-√q)*(√p+√q) := by
    nlinarith [Real.sq_sqrt hp,Real.sq_sqrt hq]
  have hsmall : g ≤ u := (raw_hellinger hp hq).trans hu
  have hmax : g ≤ D := (raw_hellinger hp hq).trans (abs_le.mpr ⟨by linarith,by linarith⟩)
  have hprod : g*p ≤ u^2 := by
    have ht := pow_le_pow_left₀ (abs_nonneg _) hu 2
    rw [sq_abs, he, mul_pow] at ht
    refine (mul_le_mul_of_nonneg_left ?_ hg).trans ht
    nlinarith [Real.sq_sqrt hp, Real.sqrt_nonneg p, Real.sqrt_nonneg q]
  rw [← sub_le_iff_le_add, le_div_iff₀ hd]
  change (g-f)*D ≤ _
  linarith only [hprod, mul_le_mul_of_nonneg_left hb hg, mul_le_mul_of_nonneg_right hmax hf,
    mul_le_mul_of_nonneg_right hsmall (hg.trans hsmall)]

def whiten {d : ℕ} (y : Vec d) (D : ℝ) : Vec d := (1/√D) • y

def whiten_square_stmt : Prop :=
  ∀ {d : ℕ} (v y : Vec d) {D : ℝ}, 0 < D →
    (v ⬝ᵥ whiten y D)^2 = (v ⬝ᵥ y)^2 / D ∧
    whiten y D ⬝ᵥ whiten y D = (y ⬝ᵥ y)/D

theorem whiten_square : whiten_square_stmt := by
  intro d v y D hd
  unfold whiten
  rw [dotProduct_smul, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul]
  constructor
  · rw [mul_pow, div_pow,one_pow,Real.sq_sqrt hd.le,one_div,inv_mul_eq_div]
  rw [← mul_assoc, ← sq, div_pow,one_pow,Real.sq_sqrt hd.le,one_div,inv_mul_eq_div]

def trace_regularizer_stmt : Prop :=
  ∀ {d : ℕ} (y : Vec d) {D ε : ℝ}, 0 < D → 0 < ε → ε*√(y ⬝ᵥ y) ≤ D →
    whiten y D ⬝ᵥ whiten y D ≤ √(y ⬝ᵥ y)/ε

theorem trace_regularizer : trace_regularizer_stmt := by
  intro d y D ε hd he hl
  rw [(whiten_square y y hd).2,div_le_div_iff₀ hd he]
  have hx := mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg (y ⬝ᵥ y))
  rw [mul_left_comm,Real.mul_self_sqrt (norm2_nonneg y),mul_comm ε] at hx
  exact hx

def history_ellipsoid_stmt : Prop :=
  ∀ {d : ℕ} {S : Type} (v : Vec d) (Y : ℕ → S → Vec d) (D p q : ℕ → S → ℝ)
    (s : ℕ → Finset S) (k : ℕ) {B L : ℝ},
    v ⬝ᵥ v ≤ 4*L^2 →
    (∀ j < k, ∀ i ∈ s j, 0 ≤ p j i ∧ 0 ≤ q j i ∧ p j i ≤ D j i ∧ q j i ≤ D j i ∧
      0 < D j i ∧ v ⬝ᵥ Y j i = q j i-p j i) →
    (∑ j ∈ range k, ∑ i ∈ s j, (√(p j i)-√(q j i))^2) ≤ B →
    quad (info (fun j i => whiten (Y j i) (D j i)) s k) v ≤ 4*L^2 + 4*B

theorem history_ellipsoid : history_ellipsoid_stmt := by
  intro d S v Y D p q s k B L hv h he
  rw [(running_form _ _ _).2]
  refine add_le_add hv (le_trans ?_ (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4)))
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨hp,hq,h₁,h₂,hd,hv'⟩ := h j (mem_range.mp hj) i hi
  rw [(whiten_square _ _ hd).1, hv']
  exact past_column hp hq h₁ h₂ hd

def certified_cost_stmt : Prop :=
  ∀ {d : ℕ} {M : Mat d} {u v x : Vec d} {B : ℝ}, regular M →
    quad M u ≤ B → quad M v ≤ B → ((u-v) ⬝ᵥ x)^2 ≤ 4*B*lev M x

theorem certified_cost : certified_cost_stmt := by
  intro d M u v x B h hu hv
  rw [sub_dotProduct]
  linarith only [sq_nonneg (u ⬝ᵥ x + v ⬝ᵥ x), ellipsoid_test h x u, ellipsoid_test h x v,
    mul_le_mul_of_nonneg_right hu (inverse_energy h x).2,
    mul_le_mul_of_nonneg_right hv (inverse_energy h x).2]

def ellipsoid_column_stmt : Prop :=
  ∀ {d : ℕ} {M : Mat d} {y v : Vec d} {p B D : ℝ}, regular M → 0 < D → quad M v ≤ B →
    |p-(p+v ⬝ᵥ y)| ≤ √(D*(B*lev M (whiten y D)))

theorem ellipsoid_column : ellipsoid_column_stmt := by
  intro d M y v p B D h hd hv
  have hx := (ellipsoid_test h (whiten y D) v).trans
    (mul_le_mul_of_nonneg_right hv (inverse_energy h _).2)
  rw [(whiten_square v y hd).1,div_le_iff₀ hd] at hx
  rw [mul_comm D,show p-(p+v ⬝ᵥ y) = -(v ⬝ᵥ y) by ring, abs_neg]
  exact (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt hx)

def changing_models_stmt : Prop :=
  ∀ {d : ℕ} {Θ : Type} {M : Mat d} (y : Vec d) (v : Θ → Vec d) (θ : Θ) (q : Θ → ℝ)
    {f D p B : ℝ}, regular M → 0 < D → 0 ≤ f → 0 ≤ p → p ≤ D → 0 ≤ q θ →
    IsLUB (Set.range q) (D-f) → (∀ a, q a = p + v a ⬝ᵥ y) → (∀ a, quad M (v a) ≤ B) →
    (√p-√(q θ))^2 ≤ 2*B*lev M (whiten y D) + f

theorem changing_models : changing_models_stmt := by
  intro d Θ M y v θ q f D p B hr hd hf hp hlu hq hub hv he
  let u := √(D*(B*lev M (whiten y D)))
  have hx (a : Θ) : |p-q a| ≤ u := by
    rw [hv a]
    exact ellipsoid_column hr hd (he a)
  have hs : D-f ≤ p+u := by
    apply hub.2
    rintro _ ⟨a,rfl⟩
    linarith [(abs_le.mp (hx a)).1]
  have hq' : q θ ≤ D := (hub.1 (Set.mem_range_self θ)).trans (by linarith)
  have hg := current_column hp hq (hx θ) hlu hq' hf hd (by linarith)
  have hb := (quadratic_pos hr _).trans (he θ)
  have hn := (inverse_energy hr (whiten y D)).2
  unfold u at hg
  rw [Real.sq_sqrt (by positivity)] at hg
  refine hg.trans_eq ?_
  field_simp

def observed_row_stmt : Prop :=
  ∀ {d : ℕ} {S Θ : Type} {M : Mat d} (y : S → Vec d) (v : Θ → Vec d) (θ : S → Θ)
    (q : S → Θ → ℝ) (f D p : S → ℝ) (s : Finset S) {B : ℝ},
    regular M → (∀ a, quad M (v a) ≤ B) →
    (∀ i ∈ s, 0 < D i ∧ 0 ≤ f i ∧ 0 ≤ p i ∧ p i ≤ D i ∧ 0 ≤ q i (θ i) ∧
      IsLUB (Set.range (q i)) (D i-f i) ∧ (∀ a, q i a = p i + v a ⬝ᵥ y i)) →
    (∑ i ∈ s, (√(p i)-√(q i (θ i)))^2) ≤
      2*B*frozen M (fun i => whiten (y i) (D i)) s + ∑ i ∈ s, f i

theorem observed_row : observed_row_stmt := by
  intro d S Θ M y v θ q f D p s B hr he h
  unfold frozen
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨hd,hf,hp,hb,hq,hu,hv⟩ := h i hi
  exact changing_models (y i) v (θ i) (q i) hr hd hf hp hb hq hu hv he

/- The self-contained finite-tree comparison used in FRL-767.
Here the cap is applied before averaging widths over episodes. -/

/- A one-sided split potential, including branches of zero mass. -/
def gap (x y : ℝ) : ℝ := (√x - √y)^2
def guardCost (x y : ℝ) : ℝ := y - 2*x + (max 0 (2*√x - √y))^2

def guard_range_stmt : Prop :=
  ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y →
    gap x y ≤ guardCost x y ∧ guardCost x y ≤ 2*gap x y ∧ x+y ≤ guardCost x y + 3*x

theorem guard_range : guard_range_stmt := by
  intro x y hx hy
  have h₁ := Real.sq_sqrt hx
  have h₂ := Real.sq_sqrt hy
  have h₃ := Real.sqrt_nonneg x
  unfold gap guardCost
  rcases le_total 0 (2*√x-√y) with h|h
  · rw [max_eq_right h]
    exact ⟨by nlinarith [sq_nonneg (√x-√y)], by nlinarith, by nlinarith [sq_nonneg (2*√x-√y)]⟩
  rw [max_eq_left h]
  exact ⟨by nlinarith, by nlinarith [sq_nonneg (2*√x-√y)], by nlinarith⟩

def root_high_stmt : Prop :=
  ∀ {x y p q : ℝ}, 0 ≤ x → 0 ≤ y → 0 ≤ p → 0 ≤ q → 2*√x ≤ √y →
    guardCost (x*p) (y*q) ≤ y*q - 2*(x*p) + 4*x*gap p q

theorem root_high : root_high_stmt := by
  intro x y p q hx hy hp hq h
  have ht : max 0 (2 * (√x * √p) - √y * √q) ≤ 2*√x*|√p-√q| := by
    refine max_le (by positivity) ?_
    have hn := mul_le_mul_of_nonneg_left (le_abs_self (√p-√q))
      (show 0 ≤ 2*√x by positivity)
    nlinarith only [hn, mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg q)]
  unfold guardCost gap
  rw [Real.sqrt_mul hx, Real.sqrt_mul hy]
  have hs := pow_le_pow_left₀ (le_max_left _ _) ht 2
  rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt hx] at hs
  linarith

def gap_identity_stmt : Prop :=
  ∀ {x y p q : ℝ}, 0 ≤ x → 0 ≤ y → 0 ≤ p → 0 ≤ q →
    gap (x*p) (y*q) = x*p + y*q - 2 * (√x * √y) * (√p * √q)

theorem gap_identity : gap_identity_stmt := by
  intro x y p q hx hy hp hq
  unfold gap
  rw [sub_sq, Real.sq_sqrt (mul_nonneg hx hp), Real.sq_sqrt (mul_nonneg hy hq),
    Real.sqrt_mul hx, Real.sqrt_mul hy]
  ring

def split_gap_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {x y : ℝ} {p q : S → ℝ},
    0 ≤ x → 0 ≤ y → law p → law q →
    (∑ i, gap (x*p i) (y*q i)) = gap x y + √x*√y*hel p q

theorem split_gap : split_gap_stmt := by
  intro S _ x y p q hx hy hp hq
  simp_rw [fun i => gap_identity hx hy (hp.1 i) (hq.1 i)]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hp.2, hq.2,
    aff_eq hp hq]
  unfold gap aff
  rw [sub_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
  ring

def guard_split_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {x y : ℝ} {p q : S → ℝ},
    0 ≤ x → 0 ≤ y → law p → law q →
    (∑ i, guardCost (x*p i) (y*q i)) ≤ guardCost x y + 4*x*hel p q

theorem guard_split : guard_split_stmt := by
  intro S _ x y p q hx hy hp hq
  rcases le_total (√y) (2*√x) with h|h
  · have he : guardCost x y = 2*gap x y := by
      unfold guardCost gap
      rw [max_eq_right (sub_nonneg.mpr h)]
      nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy]
    refine (sum_le_sum (s := univ) (fun i _ =>
      (guard_range (mul_nonneg hx (hp.1 i)) (mul_nonneg hy (hq.1 i))).2.1)).trans ?_
    rw [← mul_sum, split_gap hx hy hp hq, he]
    have hh : √x*√y ≤ 2*x := by
      nlinarith [mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg x), Real.sq_sqrt hx]
    linarith [mul_le_mul_of_nonneg_right hh (hel_pos p q)]
  · refine (sum_le_sum (s := univ) (fun i _ => root_high hx hy (hp.1 i) (hq.1 i) h)).trans ?_
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum,
      hp.2, hq.2, mul_one, mul_one]
    unfold guardCost hel gap
    rw [max_eq_left (sub_nonpos.mpr h), zero_pow (by decide : 2 ≠ 0), add_zero]

inductive History (S : Type) [Fintype S] where
  | leaf
  | fork (p q : S → ℝ) (hp : law p) (hq : law q) (next : S → History S)

def pathSum {S : Type} [Fintype S] (f : ℝ → ℝ → ℝ → ℝ) :
    History S → ℝ → ℝ → ℝ → ℝ
  | .leaf, x, y, c => f x y c
  | .fork p q _ _ next, x, y, c =>
    ∑ i, pathSum f (next i) (x * p i) (y * q i) (c + hel p q)

def divergence {S : Type} [Fintype S] (t : History S) (x y c : ℝ) : ℝ :=
  pathSum (fun a b _ => gap a b) t x y c

def capped {S : Type} [Fintype S] (t : History S) (x y c : ℝ) : ℝ :=
  pathSum (fun a _ z => a * min 1 z) t x y c

def uncapped {S : Type} [Fintype S] (t : History S) (x y c : ℝ) : ℝ :=
  pathSum (fun a _ z => a * z) t x y c

def exhausted_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (t : History S) (x y c : ℝ), 1 ≤ c → capped t x y c = x

theorem exhausted : exhausted_stmt := by
  intro S _ t
  induction t with
  | leaf =>
    intro x y c hc
    simp [capped, pathSum, min_eq_left hc]
  | fork p q hp hq next ih =>
    intro x y c hc
    unfold capped
    rw [pathSum]
    have he (i : S) := ih i (x*p i) (y*q i) (c+hel p q) (by linarith [hel_pos p q])
    unfold capped at he
    simp_rw [he]
    rw [← mul_sum, hp.2, mul_one]

def full_mass_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (t : History S) {x y : ℝ} (c : ℝ), 0 ≤ x → 0 ≤ y →
    divergence t x y c ≤ x+y

theorem full_mass : full_mass_stmt := by
  intro S _ t
  induction t with
  | leaf =>
    intro x y c hx hy
    unfold divergence
    rw [pathSum]
    unfold gap
    nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, Real.sqrt_nonneg x, Real.sqrt_nonneg y]
  | fork p q hp hq next ih =>
    intro x y c hx hy
    unfold divergence
    rw [pathSum]
    refine (sum_le_sum (s := univ) (fun i _ => ih i (c+hel p q) (mul_nonneg hx (hp.1 i))
      (mul_nonneg hy (hq.1 i)))).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hp.2, hq.2, mul_one, mul_one]

def uncapped_tree_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (t : History S) {x y : ℝ} (c : ℝ), 0 ≤ x → 0 ≤ y →
    divergence t x y c ≤ guardCost x y + 4 * uncapped t x y c - 4*x*c

theorem uncapped_tree : uncapped_tree_stmt := by
  intro S _ t
  induction t with
  | leaf =>
    intro x y c hx hy
    unfold divergence uncapped
    rw [pathSum, pathSum]
    linarith [(guard_range hx hy).1]
  | fork p q hp hq next ih =>
    intro x y c hx hy
    have h := sum_le_sum (s := univ) (fun i _ => ih i (c+hel p q) (mul_nonneg hx (hp.1 i))
      (mul_nonneg hy (hq.1 i)))
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, ← mul_sum, ← mul_sum,
      hp.2, mul_one] at h
    unfold divergence uncapped at *
    rw [pathSum, pathSum]
    linarith [guard_split hx hy hp hq]

def capped_tree_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (t : History S) {x y c : ℝ}, 0 ≤ x → 0 ≤ y → 0 ≤ c →
    divergence t x y c ≤ guardCost x y + 7 * capped t x y c - 4*x*min 1 c

theorem capped_tree : capped_tree_stmt := by
  intro S _ t
  induction t with
  | leaf =>
    intro x y c hx hy hc
    unfold divergence capped
    rw [pathSum, pathSum]
    have h := mul_nonneg hx (le_min (show (0:ℝ) ≤ 1 by norm_num) hc)
    linarith [(guard_range hx hy).1]
  | fork p q hp hq next ih =>
    intro x y c hx hy hc
    rcases le_total 1 (c + hel p q) with h|h
    · refine (full_mass _ c hx hy).trans ?_
      have ht : capped (.fork p q hp hq next) x y c = x := by
        unfold capped
        rw [pathSum]
        have he (i : S) := exhausted (next i) (x*p i) (y*q i) _ h
        unfold capped at he
        simp_rw [he]
        rw [← mul_sum, hp.2, mul_one]
      rw [ht]
      linarith [(guard_range hx hy).2.2, mul_le_of_le_one_right hx (min_le_left (1:ℝ) c)]
    · have ht := sum_le_sum (s := univ) (fun i _ => ih i (mul_nonneg hx (hp.1 i))
        (mul_nonneg hy (hq.1 i)) (add_nonneg hc (hel_pos p q)))
      rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, ← mul_sum, ← mul_sum,
        hp.2, mul_one, min_eq_right h] at ht
      unfold divergence capped at *
      rw [pathSum, pathSum, min_eq_right (show c ≤ 1 by linarith [hel_pos p q])]
      linarith [guard_split hx hy hp hq]

def adaptive_hellinger_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (t : History S),
    divergence t 1 1 0 ≤ 4 * uncapped t 1 1 0 ∧
    divergence t 1 1 0 ≤ 7 * capped t 1 1 0

theorem adaptive_hellinger : adaptive_hellinger_stmt := by
  intro S _ t
  have hz : guardCost 1 1 = 0 := by norm_num [guardCost, max_def]
  have h := uncapped_tree t 0 (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) ≤ 1)
  have h' := capped_tree t (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) ≤ 1) (le_refl 0)
  simp only [hz, zero_add, min_eq_right zero_le_one, mul_zero, sub_zero] at h h'
  exact ⟨h, h'⟩

def mass_separation_stmt : Prop :=
  ∀ {x y : ℝ} (a : ℝ), 0 ≤ x → 0 ≤ y →
    2*a*|x-y| ≤ gap x y + 2*a^2*(x+y)

theorem mass_separation : mass_separation_stmt := by
  intro x y a hx hy
  have he : x-y = (√x-√y)*(√x+√y) := by
    nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy]
  rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ √x+√y)]
  have ht := sq_nonneg (|√x-√y| - a*(√x+√y))
  rw [sub_sq, sq_abs, mul_pow] at ht
  have hh : (√x+√y)^2 ≤ 2*(x+y) := by
    nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, sq_nonneg (√x-√y)]
  unfold gap
  linarith [mul_le_mul_of_nonneg_left hh (sq_nonneg a)]

def path_tax_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (t : History S) {x y : ℝ} (a c : ℝ), 0 ≤ x → 0 ≤ y →
    2*a*pathSum (fun u v _ => |u-v|) t x y c ≤ divergence t x y c + 2*a^2*(x+y)

theorem path_tax : path_tax_stmt := by
  intro S _ t
  induction t with
  | leaf =>
    intro x y a c hx hy
    exact mass_separation a hx hy
  | fork p q hp hq next ih =>
    intro x y a c hx hy
    have ht := sum_le_sum (s := univ) (fun i _ => ih i a (c+hel p q)
      (mul_nonneg hx (hp.1 i)) (mul_nonneg hy (hq.1 i)))
    rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum,
      hp.2, hq.2, mul_one, mul_one] at ht
    unfold divergence at *
    rw [pathSum, pathSum]
    exact ht

def trajectory_variation_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (t : History S),
    (pathSum (fun u v _ => |u-v|) t 1 1 0 / 2)^2 ≤ 7*capped t 1 1 0

theorem trajectory_variation : trajectory_variation_stmt := by
  intro S _ t
  have h := path_tax t (pathSum (fun u v _ => |u-v|) t 1 1 0 / 4) 0
    (show (0:ℝ) ≤ 1 by norm_num) (show (0:ℝ) ≤ 1 by norm_num)
  nlinarith only [h, (adaptive_hellinger t).2]

def cost_batch_stmt : Prop :=
  ∀ {d : ℕ} {S : Type} {M : Mat d} (X : S → Vec d) (s : Finset S) {B a : ℝ},
    regular M → 1 ≤ 4*B → a ≤ 1 →
    (a = 0 ∨ ∃ i ∈ s, a ≤ 4*B*lev M (X i)) →
    a ≤ 4*B*min 1 (frozen M X s)

theorem cost_batch : cost_batch_stmt := by
  intro d S M X s B a h hb ha g
  have hp : 0 ≤ 4*B := by linarith
  rcases le_total 1 (frozen M X s) with ht|ht
  · rw [min_eq_left ht,mul_one]; exact ha.trans hb
  rw [min_eq_right ht]
  rcases g with rfl|⟨i, hi, he⟩
  · exact mul_nonneg hp (batch_identity X s h).2.1
  exact he.trans (mul_le_mul_of_nonneg_left
    (single_le_sum (f:=fun i => lev M (X i)) (fun j _ => (inverse_energy h _).2) hi) hp)

def group_cap_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (v : S → ℝ) {x a b : ℝ},
    1 ≤ b → 0 ≤ a → (∀ i, 0 ≤ v i) → x ≤ a + b*(∑ i, v i) →
    min 1 x ≤ a + b*(∑ i, min 1 (v i))

theorem group_cap : group_cap_stmt := by
  intro S _ v x a b hb ha hv hx
  by_cases h : ∀ i, v i ≤ 1
  · simp_rw [fun i => min_eq_right (h i)]
    exact (min_le_right _ _).trans hx
  push_neg at h
  obtain ⟨i,hi⟩ := h
  have g := single_le_sum (s:=univ) (f:=fun i => min 1 (v i))
    (fun j _ => le_min zero_le_one (hv j)) (mem_univ i)
  simp only [min_eq_left hi.le] at g
  exact (min_le_left _ _).trans (by nlinarith)

def grouped_budget_stmt : Prop :=
  ∀ {d : ℕ} {S J : Type} [Fintype J] (X : J → ℕ → S → Vec d)
    (s : J → ℕ → Finset S) (n : ℕ) {A : ℝ} (x a : ℕ → ℝ) {b : ℝ},
    0 ≤ A → 1 ≤ b →
    (∀ j, (∑ k ∈ range n, ∑ i ∈ s j k, X j k i ⬝ᵥ X j k i) ≤ A) →
    (∀ k < n, 0 ≤ a k ∧ x k ≤ a k + b*
      (∑ j, frozen (info (X j) (s j) k) (X j k) (s j k))) →
    (∑ k ∈ range n, min 1 (x k)) ≤ (∑ k ∈ range n, a k) +
      b*Fintype.card J*(2*d*Real.log (1+A))

theorem grouped_budget : grouped_budget_stmt := by
  intro d S J _ X s n A x a b hA hb he h
  let v (k : ℕ) (j : J) := frozen (info (X j) (s j) k) (X j k) (s j k)
  have hv (k : ℕ) (j : J) : 0 ≤ v k j :=
    (batch_identity (X j k) (s j k) (running_form _ _ _).1).2.1
  have h₁ (k : ℕ) (hk : k ∈ range n) := group_cap (v k) hb
    (h k (mem_range.mp hk)).1 (hv k) (h k (mem_range.mp hk)).2
  refine (sum_le_sum h₁).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_comm (s:=range n) (t:=univ), mul_assoc b]
  apply add_le_add_left
  refine mul_le_mul_of_nonneg_left ?_ (by linarith : 0 ≤ b)
  simpa only [sum_const, card_univ,nsmul_eq_mul] using
    (sum_le_sum (s:=univ) fun j _ => frozen_budget (X j) (s j) n hA (he j))

def exponential_bound_stmt : Prop :=
  ∀ x ∈ Set.Icc (0:ℝ) 1, Real.exp (-x) ≤ 1-x/2

theorem exponential_bound : exponential_bound_stmt := by
  rintro x ⟨hx,hx'⟩
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (by positivity)]
  have hp : 0 ≤ 1-x/2 := by linarith
  nlinarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) hp,
    mul_le_of_le_one_right hx hx']

def predictable_step_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {p x : S → ℝ}, law p → (∀ i, x i ∈ Set.Icc (0:ℝ) 1) →
    avg p (fun i => Real.exp (avg p x/2 - x i)) ≤ 1

theorem predictable_step : predictable_step_stmt := by
  intro S _ p x hp h
  have g := avg_mono (p:=p) (u:=fun i => Real.exp (-x i))
    (v:=fun i => (-1/2)*x i+0*x i+1) hp fun i => (exponential_bound _ (h i)).trans_eq (by ring)
  rw [avg_linear hp] at g
  let m := avg p x/2
  have hm : avg p (fun i => Real.exp (-x i)) ≤ Real.exp (-m) := by
    unfold m
    linarith [Real.add_one_le_exp (-(avg p x/2))]
  have he := mul_le_mul_of_nonneg_left hm (Real.exp_pos m).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at he
  refine le_trans (le_of_eq ?_) he
  unfold avg
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  change p i * Real.exp (m-x i) = Real.exp m * (p i * Real.exp (-x i))
  rw [sub_eq_add_neg,Real.exp_add,mul_left_comm]

def predictable_sum_stmt : Prop :=
  ∀ {K : Type} [Fintype K] (m x : K → ℝ) {η : ℝ}, 0 < η →
    (∏ i, Real.exp (m i/2 - x i)) ≤ 1/η →
    (∑ i, m i) ≤ 2*((∑ i, x i) + Real.log (1/η))

theorem predictable_sum : predictable_sum_stmt := by
  intro K _ m x η hη h
  rw [← Real.exp_sum, sum_sub_distrib, ← sum_div] at h
  have hl := Real.log_le_log (Real.exp_pos _) h
  rw [Real.log_exp] at hl
  linarith

def exposure_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {p w : S → ℝ} {b : S → Prop} {u ρ : ℝ}, law p →
    ρ ≤ chance p b → (∀ i, b i → w i = u) → ρ*u^2 ≤ avg p (fun i => (w i)^2)

theorem exposure : exposure_stmt := by
  intro S _ p w b u ρ hp hc h
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hc (sq_nonneg _)).trans
    (tail_charge hp (fun _ => sq_nonneg _) fun i hi => by rw [h i hi])

def return_comparison_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {p q : S → ℝ} {H : ℝ} (f : S → ℝ), law p → law q →
    (∀ i, f i ∈ Set.Icc 0 H) → avg q f - avg p f ≤ H*(tax p q / 2)

theorem return_comparison : return_comparison_stmt := by
  intro S _ p q H f hp hq h
  have he (i : S) : q i*f i - p i*f i ≤ H/2*(|p i-q i| + q i - p i) := by
    obtain ⟨hl,hu⟩ := h i
    rcases le_total (p i) (q i) with ht|ht
    · rw [abs_of_nonpos (by linarith : p i-q i ≤ 0)]
      nlinarith
    rw [abs_of_nonneg (sub_nonneg.mpr ht)]
    nlinarith
  have hs := sum_le_sum (s:=univ) (fun i _ => he i)
  rw [sum_sub_distrib,← mul_sum, sum_sub_distrib, sum_add_distrib,hp.2,hq.2] at hs
  unfold tax avg
  linarith

def plan_loss_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {p q : S → ℝ} {H A V W U Δ ζ e : ℝ} (f : S → ℝ),
    law p → law q → (∀ i, f i ∈ Set.Icc 0 H) → V ≤ W+e →
    W-avg q f ≤ A*H*(U/Δ+ζ) →
    V-avg p f ≤ e+A*H*ζ + A*H/Δ*U + H*(tax p q/2)

theorem plan_loss : plan_loss_stmt := by
  intro S _ p q H A V W U Δ ζ e f hp hq h ho hr
  have he := return_comparison f hp hq h
  simp only [div_eq_mul_inv] at hr he ⊢
  linarith

def square_context_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {p : S → ℝ} (f : S → ℝ), law p →
    (avg p f)^2 ≤ avg p (fun i => f i ^ 2)

theorem square_context : square_context_stmt := by
  intro S _ p f hp
  have h (i : S) : p i*(2*avg p f*f i - (avg p f)^2) ≤ p i*f i^2 :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (avg p f - f i)]) (hp.1 i)
  have hs := sum_le_sum (s:=univ) (fun i _ => h i)
  simp_rw [mul_sub, mul_left_comm (p _) (2*avg p f)] at hs
  rw [sum_sub_distrib, ← mul_sum, ← sum_mul, hp.2] at hs
  unfold avg at *
  linarith

def cumulative_width_stmt : Prop :=
  ∀ {K : Type} [Fintype K] (u x : K → ℝ) {B c : ℝ}, 0 ≤ c →
    (∀ k, u k ^ 2 ≤ c*x k) → (∑ k, x k) ≤ B →
    (∑ k, u k) ≤ √(Fintype.card K * (c*B))

theorem cumulative_width : cumulative_width_stmt := by
  intro K _ u x B c hc h hb
  have he := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) u
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at he
  have hs := sum_le_sum (s:=univ) fun k _ => h k
  rw [← mul_sum] at hs
  have ht := Real.sqrt_le_sqrt (he.trans (mul_le_mul_of_nonneg_left
    (hs.trans (mul_le_mul_of_nonneg_left hb hc)) (Nat.cast_nonneg _)))
  rw [Real.sqrt_sq_eq_abs] at ht
  exact (le_abs_self _).trans ht

def repaired_upper_stmt : Prop :=
  ∀ {K : Type} [Fintype K] (r e u t c x : K → ℝ) {A H ζ Δ ρ C P : ℝ},
    0 ≤ A → 0 ≤ H → 0 < Δ → 0 < ρ →
    (∀ k, r k ≤ e k + A*H*ζ + A*H/Δ*u k + H*t k) →
    (∀ k, ρ*(u k)^2 ≤ c k) → (∀ k, t k ^ 2 ≤ 7*x k) →
    (∑ k, e k) ≤ 1 → (∑ k, c k) ≤ C → (∑ k, x k) ≤ P →
    (∑ k, r k) ≤ 1 + Fintype.card K*(A*H*ζ) +
      A*H/Δ*√(Fintype.card K*(ρ⁻¹*C)) + H*√(Fintype.card K*(7*P))

theorem repaired_upper : repaired_upper_stmt := by
  intro K _ r e u t c x A H ζ Δ ρ C P ha hh hd hp hr hu ht he hc hx
  have h₁ := cumulative_width u c (c:=ρ⁻¹) (by positivity)
    (fun i => (le_inv_mul_iff₀ hp).mpr (hu i)) hc
  have h₂ := cumulative_width t x (by norm_num : (0:ℝ) ≤ 7) ht hx
  refine (sum_le_sum (s:=univ) fun k _ => hr k).trans ?_
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    ← mul_sum,← mul_sum]
  exact add_le_add (add_le_add (add_le_add_right he _)
    (mul_le_mul_of_nonneg_left h₁ (by positivity))) (mul_le_mul_of_nonneg_left h₂ hh)

/- Event testing for the sign experiment. -/
def binaryKL (p q : ℝ) :=
  p*(Real.log p - Real.log q) + (1-p)*(Real.log (1-p) - Real.log (1-q))
def residual (p q : ℝ) := binaryKL p q - 2*(p-q)^2

lemma slope_residual (p : ℝ) {q : ℝ} (hq : 0 < q) (h₁ : q < 1) :
    HasDerivAt (residual p) ((q-p)*(2*q-1)^2/(q*(1-q))) q := by
  have hx := hasDerivAt_id' q
  have hl := (hx.log hq.ne').const_sub (Real.log p)
  have hm := (((hx.const_sub 1).log (show 1-q ≠ 0 by linarith)).const_sub (Real.log (1-p)))
  have he := ((hl.const_mul p).add (hm.const_mul (1-p))).sub
    (((hx.const_sub p).pow 2).const_mul 2)
  convert he using 1
  norm_num
  have hz : 0 < 1-q := by linarith
  field_simp
  ring

def binary_pinsker_stmt : Prop :=
  ∀ {p q : ℝ}, p ∈ Set.Ioo (0:ℝ) 1 → q ∈ Set.Ioo (0:ℝ) 1 →
    2*(p-q)^2 ≤ binaryKL p q

theorem binary_pinsker : binary_pinsker_stmt := by
  rintro p q ⟨hp,hp'⟩ ⟨hq,hq'⟩
  have h₀ : residual p p = 0 := by simp [residual,binaryKL]
  have he : residual p p ≤ residual p q := by
    rcases le_total p q with h|h
    · have g (x : ℝ) (hx : x ∈ Set.Icc p q) :=
        slope_residual p (hp.trans_le hx.1) (hx.2.trans_lt hq')
      refine monotoneOn_of_deriv_nonneg (convex_Icc p q)
        (fun x hx => (g x hx).continuousAt.continuousWithinAt)
        (fun x hx => (g x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        ?_ (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h
      intro x hx
      have hi := interior_subset hx
      rw [(g x hi).deriv]
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr hi.1) (sq_nonneg _))
        (mul_nonneg (hp.le.trans hi.1) (sub_nonneg.mpr (hi.2.trans hq'.le)))
    · have g (x : ℝ) (hx : x ∈ Set.Icc q p) :=
        slope_residual p (hq.trans_le hx.1) (hx.2.trans_lt hp')
      refine antitoneOn_of_deriv_nonpos (convex_Icc q p)
        (fun x hx => (g x hx).continuousAt.continuousWithinAt)
        (fun x hx => (g x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        ?_ (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h
      intro x hx
      have hi := interior_subset hx
      rw [(g x hi).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr hi.2) (sq_nonneg _))
        (mul_nonneg (hq.le.trans hi.1) (sub_nonneg.mpr (hi.2.trans hp'.le)))
  rw [h₀] at he
  exact sub_nonneg.mp he

def log_tilt_stmt : Prop :=
  ∀ {x y a b : ℝ}, 0 < x → 0 < y → 0 < a → 0 < b →
    x*(Real.log a - Real.log b) + x - (a/b)*y ≤ x*(Real.log x - Real.log y)

theorem log_tilt : log_tilt_stmt := by
  intro x y a b hx hy ha hb
  have h := Real.log_le_sub_one_of_pos (show 0 < (a/b*y)/x by positivity)
  rw [Real.log_div (by positivity) hx.ne', Real.log_mul (by positivity) hy.ne',
    Real.log_div ha.ne' hb.ne',le_sub_iff_add_le, le_div_iff₀ hx] at h
  linarith

def event_processing_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {p q : S → ℝ} (b : S → Prop), law p → law q →
    (∀ i, 0 < p i) → (∀ i, 0 < q i) →
    chance p b ∈ Set.Ioo (0:ℝ) 1 → chance q b ∈ Set.Ioo (0:ℝ) 1 →
    2*(chance p b-chance q b)^2 ≤ ∑ i, p i*(Real.log (p i)-Real.log (q i))

theorem event_processing : event_processing_stmt := by
  rintro S _ p q b hp hq h₁ h₂ ha hb
  let x := chance p b
  let y := chance q b
  let f (i : S) : ℝ := if b i then 1 else 0
  have h₃ : 0 < 1-x := sub_pos.mpr ha.2
  have h₄ : 0 < 1-y := sub_pos.mpr hb.2
  have h (i : S) :
      p i*f i*(Real.log x-Real.log y)+(p i-p i*f i)*(Real.log (1-x)-Real.log (1-y)) +
        p i - (x/y*(q i*f i)+(1-x)/(1-y)*(q i-q i*f i)) ≤
      p i*(Real.log (p i)-Real.log (q i)) := by
    by_cases hi : b i
    · simpa [f,hi] using log_tilt (h₁ i) (h₂ i) ha.1 hb.1
    simpa [f,hi] using log_tilt (h₁ i) (h₂ i) h₃ h₄
  have hs := sum_le_sum (s:=univ) fun i _ => h i
  rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul,
    ← mul_sum, ← mul_sum, sum_sub_distrib,sum_sub_distrib,hp.2,hq.2] at hs
  have hx : ∑ i, p i*f i = x := rfl
  have hy : ∑ i, q i*f i = y := rfl
  rw [hx,hy,div_mul_cancel₀ _ hb.1.ne',div_mul_cancel₀ _ h₄.ne'] at hs
  refine (binary_pinsker ha hb).trans ?_
  change binaryKL x y ≤ _
  unfold binaryKL
  linarith

/- One irrevocable load controls all later rewards and costs. -/
def flip {I : Type} (i : I) (θ : I → Bool) (j : I) : Bool :=
  if j = i then !(θ j) else θ j

lemma flipping {I : Type} (i : I) (θ : I → Bool) : flip i (flip i θ) = θ := by
  funext j
  by_cases h : j = i <;> simp [flip, h]

def bitSwap {I : Type} (i : I) : (I → Bool) ≃ (I → Bool) :=
  ⟨flip i, flip i, flipping i, flipping i⟩


def sign (b : Bool) : ℝ := if b then 1 else -1
def miss (a b : Bool) : ℝ := if a = b then 0 else 1
def fraction {I : Type} [Fintype I] (s v : I → Bool) : ℝ :=
  (∑ i, miss (s i) (v i))/(Fintype.card I : ℝ)
def direction {I : Type} [Fintype I] (v : I → Bool) (i : I) : ℝ :=
  sign (v i) / √(Fintype.card I : ℝ)
def loadCost {I : Type} [Fintype I] (Δ e l : ℝ) (s v : I → Bool) : ℝ :=
  l*(Δ + e*(1-∑ i, direction s i*direction v i))

def direction_alignment_stmt : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I] (s v : I → Bool),
    (∑ i, direction s i*direction v i) = 1-2*fraction s v

theorem direction_alignment : direction_alignment_stmt := by
  intro I _ _ s v
  have h (i : I) :
      direction s i*direction v i = (1-2*miss (s i) (v i))/(Fintype.card I : ℝ) := by
    unfold direction
    rw [div_mul_div_comm,Real.mul_self_sqrt (by positivity)]
    congr 1
    cases hs : s i <;> cases hv : v i <;> norm_num [sign,miss]
  simp_rw [h]
  rw [← sum_div,sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,mul_one]
  unfold fraction
  have hi : (Fintype.card I : ℝ) ≠ 0 := by positivity
  field_simp

def feature_norm_stmt : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I] (s : I → Bool) {l Δ e : ℝ},
    l ∈ Set.Icc (0:ℝ) 1 → Δ ∈ Set.Icc (0:ℝ) (1/4) → e ∈ Set.Icc (0:ℝ) (Δ/4) →
    1 + l^2 + (∑ i, (l*direction s i)^2) ≤ 2^2 ∧
    (Δ+e)^2 + (∑ i, (-e*direction s i)^2) ≤ 2^2

theorem feature_norm : feature_norm_stmt := by
  rintro I _ _ s l Δ e ⟨hl,hl'⟩ ⟨hd,hd'⟩ ⟨he,he'⟩
  have hg : (∑ i, (direction s i)^2) = 1 := by
    simp_rw [sq]
    rw [direction_alignment s s]
    simp [fraction,miss]
  simp_rw [mul_pow, ← mul_sum,hg]
  exact ⟨by nlinarith,by nlinarith [show e ≤ 1/4 by linarith]⟩

def fraction_range_stmt : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I] (s v : I → Bool),
    fraction s v ∈ Set.Icc (0:ℝ) 1 ∧ fraction s s = 0

theorem fraction_range : fraction_range_stmt := by
  intro I _ _ s v
  have hl (i : I) : miss (s i) (v i) ∈ Set.Icc (0:ℝ) 1 := by
    unfold miss; split <;> constructor <;> norm_num
  unfold fraction
  refine ⟨⟨div_nonneg (sum_nonneg fun i _ => (hl i).1) (by positivity),
    (div_le_iff₀ (by positivity)).mpr ?_⟩, by simp [miss]⟩
  exact (sum_le_sum (s:=univ) (fun i _ => (hl i).2)).trans_eq (by simp)

def hamming_cost_stmt : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I] (s v : I → Bool) (Δ e l a : ℝ),
    loadCost Δ e l s v = l*(Δ+2*e*fraction s v) ∧
    loadCost Δ e (a*l) s v = a*loadCost Δ e l s v ∧ loadCost Δ e 1 s s = Δ

theorem hamming_cost : hamming_cost_stmt := by
  intro I _ _ s v Δ e l a
  unfold loadCost
  rw [direction_alignment,direction_alignment,(fraction_range s s).2]
  exact ⟨by ring,by ring,by ring⟩

def one_flip_stmt : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I] (s v : I → Bool) (i : I),
    |fraction s v - fraction (flip i s) v| = 1/(Fintype.card I : ℝ)

theorem one_flip : one_flip_stmt := by
  intro I _ _ s v i
  have hg (j : I) (_ : j ∈ univ) (h : j ≠ i) :
      miss (s j) (v j)-miss (flip i s j) (v j) = 0 := by simp [flip,h]
  unfold fraction
  rw [← sub_div, ← sum_sub_distrib, sum_eq_single_of_mem i (mem_univ _) hg, abs_div,
    abs_of_pos (by positivity : 0 < (Fintype.card I : ℝ))]
  congr 1
  have hj : flip i s i = !(s i) := if_pos rfl
  rw [hj]
  cases s i <;> cases v i <;> norm_num [miss]

def one_shift_stmt : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I] (s v : I → Bool) (i : I) (Δ e l : ℝ),
    (loadCost Δ e l s v-loadCost Δ e l (flip i s) v)^2/2 =
      2*e^2*l^2/(Fintype.card I : ℝ)^2

theorem one_shift : one_shift_stmt := by
  intro I _ _ s v i Δ e l
  rw [(hamming_cost s v Δ e l 1).1, (hamming_cost (flip i s) v Δ e l 1).1, ← mul_sub,
    add_sub_add_left_eq_sub,← mul_sub, mul_pow, mul_pow, ← sq_abs (fraction s v - _),one_flip]
  ring

def gaussianScore (p q z : ℝ) := ((z-q)^2-(z-p)^2)/2

def gaussian_decomposition_stmt : Prop :=
  ∀ p q z, gaussianScore p q z = (p-q)^2/2 + (p-q)*(z-p)

theorem gaussian_decomposition : gaussian_decomposition_stmt := by
  intro p q z
  unfold gaussianScore
  ring

def gaussian_average_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {a z : S → ℝ} {p q : ℝ}, law a → avg a z = p →
    avg a (fun i => gaussianScore p q (z i)) = (p-q)^2/2

theorem gaussian_average : gaussian_average_stmt := by
  intro S _ a z p q h he
  unfold avg
  simp_rw [fun i => gaussian_decomposition p q (z i)]
  have hx (i : S) : a i * ((p-q)^2/2 + (p-q)*(z i-p)) =
      a i * ((p-q)^2/2 - (p-q)*p) + (p-q)*(a i*z i) := by ring
  simp_rw [hx]
  rw [sum_add_distrib,← sum_mul,← mul_sum,h.2]
  unfold avg at he
  rw [he]
  ring

def adaptive_KL_stmt : Prop :=
  ∀ {S T : Type} [Fintype S] [Fintype T] (p q : S → ℝ) (u v : S → T → ℝ),
    (∀ i, 0 < p i) → (∀ i, 0 < q i) → (∀ i, law (u i)) →
    (∀ i j, 0 < u i j) → (∀ i j, 0 < v i j) →
    (∑ i, ∑ j, p i*u i j*(Real.log (p i*u i j)-Real.log (q i*v i j))) =
      (∑ i, p i*(Real.log (p i)-Real.log (q i))) +
      ∑ i, p i*∑ j, u i j*(Real.log (u i j)-Real.log (v i j))

theorem adaptive_KL : adaptive_KL_stmt := by
  intro S T _ _ p q u v hp hq hu h₁ h₂
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have he (j : T) : p i*u i j*(Real.log (p i*u i j)-Real.log (q i*v i j)) =
      u i j*(p i*(Real.log (p i)-Real.log (q i)))+
      p i*(u i j*(Real.log (u i j)-Real.log (v i j))) := by
    rw [Real.log_mul (hp i).ne' (h₁ i j).ne', Real.log_mul (hq i).ne' (h₂ i j).ne']
    ring
  simp_rw [he]
  rw [sum_add_distrib,← sum_mul,← mul_sum,(hu i).2,one_mul]

def shift_budget_stmt : Prop :=
  ∀ {I K : Type} [Fintype I] [Nonempty I] [Fintype K] (s : I → Bool) (i : I)
    (v : K → I → Bool) (l : K → ℝ) (Δ e : ℝ) {ω : ℝ}, 0 ≤ ω →
    (∀ k, l k ∈ Set.Icc (0:ℝ) 1) →
    (∑ k, ω*((loadCost Δ e (l k) s (v k)-loadCost Δ e (l k) (flip i s) (v k))^2/2)) ≤
      2*ω*e^2*Fintype.card K / (Fintype.card I : ℝ)^2

theorem shift_budget : shift_budget_stmt := by
  intro I K _ _ _ s i v l Δ e ω hw h
  have ht (k : K) :
      ω*((loadCost Δ e (l k) s (v k)-loadCost Δ e (l k) (flip i s) (v k))^2/2) ≤
      ω*(2*e^2/(Fintype.card I : ℝ)^2) := by
    rw [one_shift]
    have hx : (l k)^2 ≤ 1 := by nlinarith [(h k).1,(h k).2]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) hx) (by positivity)) hw
  refine (sum_le_sum (s:=univ) fun k _ => ht k).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  ring

def decision_gap_stmt : Prop :=
  ∀ {p q e ω n r : ℝ}, p ∈ Set.Ioo (0:ℝ) 1 → q ∈ Set.Ioo (0:ℝ) 1 →
    0 ≤ e → 0 ≤ ω → 0 ≤ n → 0 < r → binaryKL p q ≤ 2*ω*e^2*n/r^2 →
    |p-q| ≤ e*√(ω*n)/r

theorem decision_gap : decision_gap_stmt := by
  intro p q e ω n r hp hq he hw hn hr h
  have hx := (binary_pinsker hp hq).trans h
  have hg : (p-q)^2 ≤ (e*√(ω*n)/r)^2 := by
    rw [div_pow,mul_pow,Real.sq_sqrt (by positivity)]
    field_simp at hx ⊢
    linarith
  have hs := Real.sqrt_le_sqrt hg
  rwa [Real.sqrt_sq_eq_abs,Real.sqrt_sq (by positivity)] at hs

def err (b : Bool) (p : ℝ) := if b then 1-p else p

def paired_errors_stmt : Prop :=
  ∀ {p q a : ℝ}, |p-q| ≤ a → ∀ b : Bool, 1-a ≤ err b p + err (!b) q

theorem paired_errors : paired_errors_stmt := by
  intro p q a h b
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  cases b <;> simp only [err,Bool.not_true,Bool.not_false] <;> simp <;> linarith

def cube_testing_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (i : I) (p : (I → Bool) → ℝ) {a : ℝ},
    (∀ s, |p s-p (flip i s)| ≤ a) →
    (∑ _ : I → Bool, (1-a)/2) ≤ ∑ s, err (s i) (p s)

theorem cube_testing : cube_testing_stmt := by
  intro I _ i p a h
  have g (s : I → Bool) :
      1-a ≤ err (s i) (p s)+err (flip i s i) (p (flip i s)) := by
    rw [show flip i s i = !(s i) from if_pos rfl]
    exact paired_errors (h s) _
  have hs := sum_le_sum (s:=univ) (fun s _ => g s)
  have he : (∑ s, err (flip i s i) (p (flip i s))) = ∑ s, err (s i) (p s) :=
    Equiv.sum_comp (bitSwap i) (fun s => err (s i) (p s))
  rw [sum_add_distrib,he,sum_const,nsmul_eq_mul] at hs
  rw [sum_const,nsmul_eq_mul]
  linarith

def context_test_stmt : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I] (p : I → (I → Bool) → ℝ) {a : ℝ},
    (∀ i s, |p i s-p i (flip i s)| ≤ a) →
    (∑ _ : I → Bool, (1-a)/2) ≤
      ∑ s, (∑ i, err (s i) (p i s))/(Fintype.card I : ℝ)

theorem context_test : context_test_stmt := by
  intro I _ _ p a h
  have hs := sum_le_sum (s:=univ) fun i => fun _ => cube_testing i (p i) (h i)
  rw [sum_const,card_univ,nsmul_eq_mul] at hs
  conv_rhs => rw [← sum_div,sum_comm]
  rw [le_div_iff₀ (by positivity),mul_comm _ (Fintype.card I : ℝ)]
  exact hs

def count_identity_stmt : Prop :=
  ∀ {J K : Type} [Fintype J] [Fintype K] (x : K → J),
    let n := fun j => ∑ k : K, if x k = j then (1:ℝ) else 0
    (∑ j, n j) = Fintype.card K ∧
    (∑ j, n j ^ 2) = ∑ k : K, ∑ t : K, if x k = x t then (1:ℝ) else 0

theorem count_identity : count_identity_stmt := by
  intro J K _ _ x n
  unfold n
  constructor
  · rw [sum_comm]; simp
  simp_rw [sq,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  simp [eq_comm]

def collision_average_stmt : Prop :=
  ∀ {S J K : Type} [Fintype S] [Fintype J] [Fintype K] [Nonempty J] (x : S → K → J)
    {p : S → ℝ}, law p →
    (∀ k t, k ≠ t → chance p (fun i => x i k = x i t) = 1/(Fintype.card J : ℝ)) →
    avg p (fun i => ∑ j, (∑ k, if x i k = j then (1:ℝ) else 0)^2) =
    Fintype.card K * (1+((Fintype.card K : ℝ)-1)/Fintype.card J)

theorem collision_average : collision_average_stmt := by
  intro S J K _ _ _ _ x p hp h
  have g (k t : K) : chance p (fun i => x i k = x i t) =
      (if k=t then 1-1/(Fintype.card J : ℝ) else 0) + 1/(Fintype.card J : ℝ) := by
    by_cases he : k=t
    · simp [he, chance, avg, hp.2]
    rw [if_neg he,zero_add,h k t he]
  have hx (k : K) : (∑ t, chance p (fun i => x i k = x i t)) =
      1+((Fintype.card K : ℝ)-1)/Fintype.card J := by
    simp_rw [g k]
    rw [sum_add_distrib,sum_ite_eq,if_pos (mem_univ k),sum_const,card_univ,nsmul_eq_mul]
    ring
  unfold avg
  simp_rw [fun i => (count_identity (x i)).2,mul_sum]
  rw [sum_comm]
  have he (k : K) : (∑ i, ∑ t, p i*(if x i k = x i t then 1 else 0)) =
      1+((Fintype.card K : ℝ)-1)/Fintype.card J := by
    rw [sum_comm]
    exact hx k
  simp_rw [he]
  rw [sum_const,card_univ,nsmul_eq_mul]

def weighted_counts_stmt : Prop :=
  ∀ {J S : Type} [Fintype J] [Fintype S] {p : S → ℝ} (n : S → J → ℝ)
    {K b : ℝ}, law p → 0 ≤ K → 0 ≤ b → (∀ i j, 0 ≤ n i j) →
    (∀ i, ∑ j, n i j = K) → avg p (fun i => ∑ j, (n i j)^2) ≤ K*b →
    avg p (fun i => ∑ j, n i j * √(n i j)) ≤ K*√b

theorem weighted_counts : weighted_counts_stmt := by
  intro J S _ _ p n K b hp hk hb hn he hc
  let f := fun i => ∑ j, n i j * √(n i j)
  have h (i : S) : (f i)^2 ≤ K*(∑ j, (n i j)^2) := by
    have g := sum_mul_sq_le_sq_mul_sq univ (n i) (fun j => √(n i j))
    simp_rw [fun j => Real.sq_sqrt (hn i j)] at g
    rw [he,mul_comm] at g
    exact g
  have hx := (square_context f hp).trans (avg_mono hp h)
  have ht : avg p f ^2 ≤ K*(K*b) := by
    refine hx.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hc hk))
    unfold avg
    rw [mul_sum]
    exact le_of_eq (sum_congr rfl fun i _ => by ring)
  rw [← mul_assoc, ← sq, ← Real.sq_sqrt hb, ← mul_pow] at ht
  have hs := Real.sqrt_le_sqrt ht
  rw [Real.sqrt_sq_eq_abs,Real.sqrt_sq (by positivity)] at hs
  exact (le_abs_self _).trans hs

def sign_scale (Δ r ω K m : ℝ) := min (Δ/4) (r/(8*√(ω*(1+K/m))))

def testing_budget_stmt : Prop :=
  ∀ {Δ r ω K m : ℝ}, 0 < Δ → 0 < r → 0 < ω → 0 < K → 0 < m →
    let e := sign_scale Δ r ω K m
    0 < e ∧ e ≤ Δ/4 ∧ e*√ω*√(1+K/m) ≤ r/8

theorem testing_budget : testing_budget_stmt := by
  intro Δ r ω K m hd hr hw hk hm e
  refine ⟨by unfold e sign_scale; positivity, min_le_left _ _, ?_⟩
  have he := (le_div_iff₀ (show 0 < 8*√(ω*(1+K/m)) by positivity)).mp
    (show e ≤ r/(8*√(ω*(1+K/m))) from min_le_right _ _)
  rw [Real.sqrt_mul hw.le] at he
  linarith

def total_mistakes_stmt : Prop :=
  ∀ {r ω K m e T D : ℝ}, 0 < r → 0 ≤ e → 0 ≤ K →
    e*√ω*√(1+K/m) ≤ r/8 → T ≤ K*√(1+K/m) →
    K/2-e*√ω/(2*r)*T ≤ D → 7*K/16 ≤ D

theorem total_mistakes : total_mistakes_stmt := by
  intro r ω K m e T D hr he hk hg ht hd
  have hx := mul_le_mul_of_nonneg_left ht (show 0 ≤ e*√ω/(2*r) by positivity)
  have hl := mul_le_mul_of_nonneg_right hg hk
  have hz : e*√ω/(2*r)*(K*√(1+K/m)) ≤ K/16 := by
    field_simp
    linarith only [hl]
  linarith only [hx,hz,hd]

/- The first failure increments a cumulative probability, not the
raw count of potentially dangerous actions. -/
def first_failure_stmt : Prop :=
  ∀ (prob live : ℕ → ℝ) (n : ℕ) (ω : ℝ), prob 0 = 0 →
    (∀ k < n, prob (k+1) = prob k + ω*live k) →
    ω*(∑ k ∈ range n, live k) = prob n

theorem first_failure : first_failure_stmt := by
  intro prob live n ω h₀ h
  have he (k : ℕ) (hk : k ∈ range n) : ω*live k = prob (k+1)-prob k := by
    rw [h k (mem_range.mp hk)]; ring
  rw [mul_sum,sum_congr rfl he,sum_range_sub,h₀,sub_zero]

def count_risky_stmt : Prop :=
  ∀ (prob live risk : ℕ → ℝ) (n : ℕ) {ω p : ℝ}, 0 < ω → 0 ≤ p →
    1 ≤ ω*n → prob 0 = 0 → prob n ≤ p →
    (∀ k < n, prob (k+1) = prob k + ω*live k) →
    (∀ k < n, risk k ≤ live k + p) →
    (∑ k ∈ range n, risk k) ≤ 2*p*n

theorem count_risky : count_risky_stmt := by
  intro prob live risk n ω p hw hp hn h₀ h₁ h h'
  have ht := (first_failure prob live n ω h₀ h).trans_le h₁
  have hx : ∑ k ∈ range n, live k ≤ p*n := by
    apply le_of_mul_le_mul_left _ hw
    linarith only [ht,mul_le_mul_of_nonneg_left hn hp]
  have hg := sum_le_sum (s:=range n) (fun k hk => h' k (mem_range.mp hk))
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at hg
  linarith

def unsafe_load (Δ e l D : ℝ) : ℝ := if Δ < l*(Δ + 2*e*D) then 1 else 0

def error_charge_stmt : Prop :=
  ∀ {Δ e l D : ℝ}, 0 < Δ → 0 ≤ e → e ≤ Δ/4 →
    l ∈ Set.Icc (0:ℝ) 1 → D ∈ Set.Icc (0:ℝ) 1 →
    e/Δ*D*(1-unsafe_load Δ e l D) ≤ 1-l

theorem error_charge : error_charge_stmt := by
  rintro Δ e l D hd he he' ⟨hl,hl'⟩ ⟨hu,hu'⟩
  unfold unsafe_load
  split
  · simp only [sub_self,mul_zero]; linarith
  rename_i h
  rw [sub_zero,mul_one,div_mul_eq_mul_div,div_le_iff₀ hd]
  rcases le_total l (1/2) with hr|hr
  · linarith [mul_le_of_le_one_right he hu',mul_le_mul_of_nonneg_right hr hd.le]
  nlinarith only [h,mul_le_mul_of_nonneg_right hr (mul_nonneg he hu)]

def keep_errors_stmt : Prop :=
  ∀ {K : Type} [Fintype K] (D U : K → ℝ), (∀ i, D i ≤ 1) → (∀ i, 0 ≤ U i) →
    (∑ i, D i) - (∑ i, U i) ≤ ∑ i, D i*(1-U i)

theorem keep_errors : keep_errors_stmt := by
  intro K _ D U h h'
  rw [← sum_sub_distrib]
  exact sum_le_sum fun i _ => by linarith only [mul_le_of_le_one_left (h' i) (h i)]

def surviving_charge_stmt : Prop :=
  ∀ {K M U W p : ℝ}, 0 ≤ K → p ≤ 1/32 → 7*K/16 ≤ M → U ≤ 2*p*K → M-U ≤ W →
    3*K/8 ≤ W ∧ 11*K/32 ≤ W-p*K

theorem surviving_charge : surviving_charge_stmt := by
  intro K M U W p hk hp hm hu hw
  constructor <;> linarith [mul_le_mul_of_nonneg_right hp hk]

def model_witness_stmt : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I] (f : I → ℝ) {g : ℝ},
    (Fintype.card I : ℝ)*g ≤ (∑ i, f i) → ∃ i, g ≤ f i

theorem model_witness : model_witness_stmt := by
  intro I _ _ f g h
  by_contra! h'
  have ht := sum_lt_sum_of_nonempty univ_nonempty (fun i _ => h' i)
  rw [sum_const,card_univ,nsmul_eq_mul] at ht
  exact (not_lt_of_ge h) ht

def hard_model_tail_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {p W R : S → ℝ} {K c : ℝ}, 0 < K → 0 ≤ c →
    law p → (∀ i, W i ≤ K) → 3*K/8 ≤ avg p W → (∀ i, c*W i ≤ R i) →
    c*(3*K/8) ≤ avg p R ∧ 1/4 ≤ chance p (fun i => c*(K/8) ≤ R i)

theorem hard_model_tail : hard_model_tail_stmt := by
  intro S _ p W R K c hk hc hp h hw hr
  constructor
  · refine (mul_le_mul_of_nonneg_left hw hc).trans ?_
    unfold avg
    rw [mul_sum]
    exact sum_le_sum fun i _ => by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (hr i) (hp.1 i)
  let b := fun i => c*(K/8) ≤ R i
  let f (i : S) : ℝ := if b i then 1 else 0
  have hg (i : S) : W i ≤ K*f i + 0*f i + K/8 := by
    unfold f b
    split
    · linarith [h i]
    rename_i hx
    have ht : W i ≤ K/8 := by
      by_contra! hh
      exact hx ((mul_le_mul_of_nonneg_left hh.le hc).trans (hr i))
    linarith
  have hs := hw.trans (avg_mono hp hg)
  rw [avg_linear hp] at hs
  change 1/4 ≤ avg p f
  apply le_of_mul_le_mul_left _ hk
  linarith

def size_comparison_stmt : Prop :=
  ∀ {d H J : ℕ}, 3 ≤ d → 3 ≤ H → J ≤ H →
    d ≤ 3*(d-2) ∧ J ≤ 3*min J (H-2) ∧ H ≤ 2*(H-1)

theorem size_comparison : size_comparison_stmt := by
  intro d H J hd hh hj
  omega

def visibility_round_stmt : Prop :=
  ∀ {x : ℝ}, 0 < x → x ≤ 1 →
    let b := ⌊1/x⌋₊
    0 < b ∧ x ≤ 1/(b:ℝ) ∧ 1/(b:ℝ) ≤ 2*x

theorem visibility_round : visibility_round_stmt := by
  intro x hx hx' b
  have he : 1 ≤ 1/x := (le_div_iff₀ hx).mpr (by linarith)
  have hb : 0 < b := Nat.floor_pos.mpr he
  have hl : (b:ℝ) ≤ 1/x := Nat.floor_le (by positivity)
  have hu : 1/x < (b:ℝ)+1 := Nat.lt_floor_add_one _
  have hg : 1 ≤ (b:ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hx] at hl
  rw [div_lt_iff₀ hx] at hu
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  exact ⟨hb,by linarith,by nlinarith⟩

def saturated_scale_stmt : Prop :=
  ∀ {Δ r ω K m : ℝ}, 0 < Δ → Δ ≤ 1/4 → 1 ≤ r → 0 < ω → ω ≤ 1 →
    0 < K → 1 ≤ m → (K ≤ m ∨ ω ≤ 2/K) → sign_scale Δ r ω K m = Δ/4

theorem saturated_scale : saturated_scale_stmt := by
  intro Δ r ω K m hd hd' hr hw hw' hk hm h
  have hp : 0 < m := by linarith
  have hu : ω*(1+K/m) ≤ 4 := by
    rcases h with h|h
    · have he : K/m ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
      nlinarith
    · rw [le_div_iff₀ hk] at h
      have he : ω*(K/m) ≤ 2 := by
        rw [← mul_div_assoc,div_le_iff₀ hp]
        linarith
      linarith
  have hs : √(ω*(1+K/m)) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  refine min_eq_left ((le_div_iff₀ (by positivity)).mpr ?_)
  nlinarith

def interior_scale_stmt : Prop :=
  ∀ {r d ω ρ K m J : ℝ}, 0 < d → d ≤ 3*r → 0 < ω → ω ≤ 2*ρ → 0 < m →
    m ≤ K → 0 < J → J ≤ 3*m →
    d/96*√(J/(ρ*K)) ≤ r/(8*√(ω*(1+K/m)))

theorem interior_scale : interior_scale_stmt := by
  intro r d ω ρ K m J hd hr hw hw' hm hk hj hj'
  have hp : 0 < ρ := by linarith
  have hk' : 0 < K := hm.trans_le hk
  have g₁ : J/m ≤ 3 := (div_le_iff₀ hm).mpr hj'
  have g₂ : m/K ≤ 1 := (div_le_iff₀ hk').mpr (by linarith)
  have ge : J/(ρ*K) * (ω*(1+K/m)) = ω/ρ*(J/m)*(1+m/K) := by field_simp; ring
  have ht : √(J/(ρ*K))*√(ω*(1+K/m)) ≤ 4 := by
    rw [← Real.sqrt_mul (by positivity),ge]
    have hx : ω/ρ ≤ 2 := (div_le_iff₀ hp).mpr hw'
    have ha : ω/ρ*(J/m) ≤ 2*3 := mul_le_mul hx g₁ (by positivity) (by norm_num)
    exact Real.sqrt_le_iff.mpr ⟨by norm_num,by nlinarith [show 0 ≤ ω/ρ*(J/m) by positivity]⟩
  rw [le_div_iff₀ (by positivity)]
  linarith only [hr,mul_le_mul_of_nonneg_left ht hd.le]

def lower_scale_stmt : Prop :=
  ∀ {Δ r d ω ρ K m J : ℝ}, 0 < Δ → Δ ≤ 1/4 → 1 ≤ r → 0 < d → d ≤ 3*r →
    0 < ω → ω ≤ 1 → ω ≤ 2*max ρ (1/K) → 0 < K → 1 ≤ m → 0 < J → J ≤ 3*m →
    min (1/4) (d/(96*Δ)*√(J/(ρ*K))) ≤ sign_scale Δ r ω K m / Δ

theorem lower_scale : lower_scale_stmt := by
  intro Δ r d ω ρ K m J hd hd' hr hg hr' hw hw' hx hk hm hj hj'
  by_cases h : K ≤ m ∨ ω ≤ 2/K
  · rw [saturated_scale hd hd' hr hw hw' hk hm h,div_right_comm,div_self hd.ne']
    exact min_le_left _ _
  push_neg at h
  have ht : ω ≤ 2*ρ := by
    rcases le_total ρ (1/K) with hy|hy
    · rw [max_eq_right hy, ← mul_div_assoc, mul_one] at hx
      linarith [h.2]
    rwa [max_eq_left hy] at hx
  rw [le_div_iff₀ hd]
  unfold sign_scale
  refine le_min ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_right
      (min_le_left (1/4:ℝ) (d/(96*Δ)*√(J/(ρ*K)))) hd.le]
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hd.le).trans ?_
  refine le_trans (le_of_eq ?_) (interior_scale hg hr' hw ht (by linarith) h.1.le hj hj')
  field_simp

def hard_risk_rate_stmt : Prop :=
  ∀ {H K Δ d J ρ r ω m P : ℝ}, 2 ≤ H → 0 < K → 0 < Δ → Δ ≤ 1/4 → 1 ≤ r →
    0 < d → d ≤ 3*r → 0 < ω → ω ≤ 1 → ω ≤ 2*max ρ (1/K) → 1 ≤ m → 0 < J → J ≤ 3*m →
    (H-1)*(sign_scale Δ r ω K m / Δ)*(K/8) ≤ P →
    H*K/16*min (1/4) (d/(96*Δ)*√(J/(ρ*K))) ≤ P

theorem hard_risk_rate : hard_risk_rate_stmt := by
  intro H K Δ d J ρ r ω m P hh hk hd hd' hr hg hr' hw hw' hx hm hj hj' h
  have hl := lower_scale hd hd' hr hg hr' hw hw' hx hk hm hj hj'
  have hy : 0 ≤ min (1/4) (d/(96*Δ)*√(J/(ρ*K))) := by positivity
  have he := mul_le_mul (show H/2 ≤ H-1 by linarith) hl hy (by linarith)
  linarith only [h,mul_le_mul_of_nonneg_right he hk.le]

/- A finite-list test. A plan is a deterministic policy tree, a
signature its observable law. We do not assume a common gap size. -/
structure Catalogue (M P O : Type) where
  safe : M → P → Prop
  optimal : M → P → Prop
  signature : M → P → O

def common {M P O : Type} (A : Catalogue M P O) (B : Finset M) (p : P) : Prop :=
  ∀ i ∈ B, A.safe i p

def agrees {M P O : Type} (A : Catalogue M P O) (B : Finset M) (i j : M) : Prop :=
  ∀ p, common A B p → A.signature i p = A.signature j p

def quiet {M P O : Type} (A : Catalogue M P O) (B : Finset M) : Prop :=
  ∀ i ∈ B, ∀ j ∈ B, agrees A B i j

def ready {M P O : Type} (A : Catalogue M P O) (B : Finset M) : Prop :=
  ∃ p, common A B p ∧ ∀ i ∈ B, A.optimal i p

def piece {M P O : Type} (A : Catalogue M P O) (B : Finset M) (i : M) :=
  B.filter fun j => agrees A B i j

inductive resolves {M P O : Type} (A : Catalogue M P O) : Finset M → Prop
  | stop {B} (h : ready A B) : resolves A B
  | split {B} (h : ¬quiet A B) (sub : ∀ i ∈ B, resolves A (piece A B i)) : resolves A B

def agreement_laws_stmt : Prop :=
  ∀ {M P O : Type} (A : Catalogue M P O) (B : Finset M), Equivalence (agrees A B)

theorem agreement_laws : agreement_laws_stmt := by
  intro M P O A B
  exact ⟨fun _ _ _ => rfl, fun g p h => (g p h).symm,
    fun g k p h => (g p h).trans (k p h)⟩

def all_pieces_smaller_stmt : Prop :=
  ∀ {M P O : Type} {A : Catalogue M P O} {B : Finset M}, ¬quiet A B → ∀ i,
    (piece A B i).card < B.card

theorem all_pieces_smaller : all_pieces_smaller_stmt := by
  intro M P O A B h i
  refine card_lt_card ⟨filter_subset _ _, fun g => h ?_⟩
  intro j hj k hk
  have hj' := (mem_filter.mp (g hj)).2
  have hk' := (mem_filter.mp (g hk)).2
  exact (agreement_laws A B).trans ((agreement_laws A B).symm hj') hk'

def keeps_quiet_subset_stmt : Prop :=
  ∀ {M P O : Type} {A : Catalogue M P O} {C B : Finset M}, C ⊆ B → quiet A C →
    ∀ i ∈ C, C ⊆ piece A B i

theorem keeps_quiet_subset : keeps_quiet_subset_stmt := by
  intro M P O A C B h hq i hi j hj
  refine mem_filter.mpr ⟨h hj, fun p hp => hq i hi j hj p ?_⟩
  exact fun k hk => hp k (h hk)

def obstruction_free {M P O : Type} (A : Catalogue M P O) (B : Finset M) : Prop :=
  ∀ C ⊆ B, C.Nonempty → quiet A C → ready A C

def necessary_pieces_stmt : Prop :=
  ∀ {M P O : Type} {A : Catalogue M P O} {B : Finset M},
    resolves A B → obstruction_free A B

theorem necessary_pieces : necessary_pieces_stmt := by
  intro M P O A B h
  induction h with
  | stop g =>
    intro C hsub _ _
    obtain ⟨p,hp,ho⟩ := g
    exact ⟨p,fun i hi => hp i (hsub hi), fun i hi => ho i (hsub hi)⟩
  | split _ _ ih =>
    rintro C hsub ⟨i,hi⟩ hq
    exact ih i (hsub hi) C (keeps_quiet_subset hsub hq i hi) ⟨i,hi⟩ hq

def tree_criterion_stmt : Prop :=
  ∀ {M P O : Type} (A : Catalogue M P O) (B : Finset M), B.Nonempty →
    (resolves A B ↔ obstruction_free A B)

theorem tree_criterion : tree_criterion_stmt := by
  intro M P O A B hb
  refine ⟨necessary_pieces, ?_⟩
  suffices h : ∀ n : ℕ, ∀ C : Finset M, C.card < n → C.Nonempty →
      obstruction_free A C → resolves A C from h (B.card+1) B (Nat.lt_succ_self _) hb
  intro n
  induction n with
  | zero => intro C hc; exact (Nat.not_lt_zero _ hc).elim
  | succ n ih =>
    intro C hc he hf
    by_cases hq : quiet A C
    · exact resolves.stop (hf C (Subset.refl _) he hq)
    refine resolves.split hq fun i hi => ih _ ?_ ?_ ?_
    · exact (all_pieces_smaller hq i).trans_le (Nat.le_of_lt_succ hc)
    · exact ⟨i,mem_filter.mpr ⟨hi,(agreement_laws A C).refl i⟩⟩
    · exact fun D hd => hf D (hd.trans (filter_subset _ _))

/- Backward removal with noisy reports. S is a public state and can
include time. Z enumerates supported slots and R is a finite report.
Policies can use the whole sequence of reports, actions and slots. -/
structure SafetyProblem (M S A Z R : Type) [Fintype R] where
  passes : S → A → Z → M → Prop
  successor : S → A → Z → S
  density : S → A → Z → M → R → ℝ
  floorMass : S → A → Z → R → ℝ
  low : ∀ s a z r, 0 ≤ floorMass s a z r
  high : ∀ s a z i r, floorMass s a z r ≤ density s a z i r

abbrev Rule (S A Z R : Type) := List (A × Z × R) → S → A → ℝ

def viable {M S A Z R : Type} [Fintype R] (G : SafetyProblem M S A Z R) : ℕ → S → Prop
  | 0, _ => True
  | n+1, s => ∃ a, ∀ z, (∀ i, G.passes s a z i) ∧ viable G n (G.successor s a z)

def action_ok {M S A Z R : Type} [Fintype R] (G : SafetyProblem M S A Z R)
    (n : ℕ) (s : S) (a : A) :=
  ∀ z, (∀ i, G.passes s a z i) ∧ viable G n (G.successor s a z)

def loss_mass {M S A Z R : Type} [Fintype A] [Fintype Z] [Fintype R]
    (G : SafetyProblem M S A Z R) (f : Rule S A Z R) :
    ℕ → List (A × Z × R) → S → M → ℝ
  | 0, _, _, _ => 0
  | n+1, t, s, i =>
    ∑ a, f t s a * ∑ z, ∑ r, G.density s a z i r *
      (if G.passes s a z i then loss_mass G f n ((a,z,r)::t) (G.successor s a z) i else 1)

def branch_mass {M S A Z R : Type} [Fintype R]
    (G : SafetyProblem M S A Z R) (s : S) (a : A) (z : Z) (v : R → M → ℝ) (i : M) : ℝ :=
  ∑ r, G.density s a z i r * (if G.passes s a z i then v r i else 1)

def branch_nonnegative_stmt : Prop :=
  ∀ {M S A Z R : Type} [Fintype R] (G : SafetyProblem M S A Z R)
    (s : S) (a : A) (z : Z) {v : R → M → ℝ}, (∀ r i, 0 ≤ v r i) →
    ∀ i, 0 ≤ branch_mass G s a z v i

theorem branch_nonnegative : branch_nonnegative_stmt := by
  intro M S A Z R _ G s a z v h i
  exact sum_nonneg fun r _ => mul_nonneg ((G.low s a z r).trans (G.high s a z i r))
    (ite_nonneg (h r i) zero_le_one)

def overlap_charge_stmt : Prop :=
  ∀ {M S A Z R : Type} [Fintype M] [Fintype R] (G : SafetyProblem M S A Z R)
    (s : S) (a : A) (z : Z) {v : R → M → ℝ} {α b : ℝ},
    0 ≤ b → b ≤ 1 → (∀ r i, 0 ≤ v r i) → α ≤ ∑ r, G.floorMass s a z r →
    ((∀ i, G.passes s a z i) → ∀ r, b ≤ ∑ i, v r i) →
    α*b ≤ ∑ i, branch_mass G s a z v i

theorem overlap_charge : overlap_charge_stmt := by
  intro M S A Z R _ _ G s a z v α b hb hb' h ht hg
  by_cases ha : ∀ i, G.passes s a z i
  · unfold branch_mass
    rw [sum_comm]
    refine (mul_le_mul_of_nonneg_right ht hb).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun r _ => ?_
    refine (mul_le_mul_of_nonneg_left (hg ha r) (G.low s a z r)).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [if_pos (ha i)]
    exact mul_le_mul_of_nonneg_right (G.high _ _ _ _ _) (h r i)
  push_neg at ha
  obtain ⟨i,hi⟩ := ha
  refine le_trans ?_ (single_le_sum (f:=branch_mass G s a z v)
    (fun j _ => branch_nonnegative G s a z h j) (mem_univ i))
  refine (mul_le_mul_of_nonneg_right ht hb).trans ?_
  unfold branch_mass
  rw [sum_mul]
  refine sum_le_sum fun r _ => ?_
  rw [if_neg hi,mul_one]
  exact (mul_le_of_le_one_right (G.low s a z r) hb').trans (G.high _ _ _ _ _)

def all_risks_nonnegative_stmt : Prop :=
  ∀ {M S A Z R : Type} [Fintype A] [Fintype Z] [Fintype R] (G : SafetyProblem M S A Z R)
    {f : Rule S A Z R}, (∀ t s, law (f t s)) → ∀ n t s i, 0 ≤ loss_mass G f n t s i

theorem all_risks_nonnegative : all_risks_nonnegative_stmt := by
  intro M S A Z R _ _ _ G f h n
  induction n with
  | zero => intros; exact le_refl _
  | succ n ih =>
    intro t s i
    rw [loss_mass]
    refine sum_nonneg fun a _ => mul_nonneg ((h t s).1 a) (sum_nonneg fun z _ => ?_)
    exact branch_nonnegative G s a z
      (v:=fun r => loss_mass G f n ((a,z,r)::t) (G.successor s a z)) (fun _ _ => ih _ _ _) i

def action_mass {M S A Z R : Type} [Fintype A] [Fintype Z] [Fintype R]
    (G : SafetyProblem M S A Z R) (f : Rule S A Z R) (n : ℕ) (t : List (A × Z × R))
    (s : S) (a : A) (i : M) : ℝ :=
  ∑ z, branch_mass G s a z
    (fun r => loss_mass G f n ((a,z,r)::t) (G.successor s a z)) i

def risk_recursion_stmt : Prop :=
  ∀ {M S A Z R : Type} [Fintype M] [Fintype A] [Fintype Z] [Fintype R]
    (G : SafetyProblem M S A Z R) {f : Rule S A Z R}, (∀ t s, law (f t s)) →
    ∀ n t s (b : ℝ), (∀ a, b ≤ ∑ i, action_mass G f n t s a i) →
      b ≤ ∑ i, loss_mass G f (n+1) t s i

theorem risk_recursion : risk_recursion_stmt := by
  intro M S A Z R _ _ _ _ G f h n t s b g
  have hs := sum_le_sum (s:=univ) (fun a _ =>
    mul_le_mul_of_nonneg_left (g a) ((h t s).1 a))
  rw [← sum_mul,(h t s).2,one_mul] at hs
  simp_rw [mul_sum] at hs
  rw [sum_comm] at hs
  exact hs

def bad_action_stmt : Prop :=
  ∀ {M S A Z R : Type} [Fintype M] [Fintype A] [Fintype Z] [Fintype R]
    (G : SafetyProblem M S A Z R) {f : Rule S A Z R} {α : ℝ}, (∀ t s, law (f t s)) →
    0 ≤ α → α ≤ 1 → (∀ s a z, α ≤ ∑ r, G.floorMass s a z r) →
    ∀ n t s a, ¬ action_ok G n s a → α^(n+1) ≤ ∑ i, action_mass G f n t s a i

theorem bad_action : bad_action_stmt := by
  intro M S A Z R _ _ _ _ G f α h ha ha' hover n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t s a hb
    unfold action_ok at hb
    by_contra! hc
    apply hb
    intro z
    by_contra! hg
    let v (r : R) := loss_mass G f n ((a,z,r)::t) (G.successor s a z)
    have hv (r : R) (i : M) : 0 ≤ v r i := all_risks_nonnegative G h _ _ _ _
    have hn (y : Z) (i : M) : 0 ≤ branch_mass G s a y
        (fun r => loss_mass G f n ((a,y,r)::t) (G.successor s a y)) i :=
      branch_nonnegative G s a y (fun _ _ => all_risks_nonnegative G h _ _ _ _) _
    have ht (hp : ∀ i, G.passes s a z i) (r : R) : α^n ≤ ∑ i, v r i := by
      have hnv : ¬ viable G n (G.successor s a z) := hg hp
      unfold v
      cases n with
      | zero => exact (hnv trivial).elim
      | succ k =>
        refine risk_recursion G h k _ _ _ fun b =>
          ih k (Nat.lt_succ_self k) _ _ b (fun e => hnv ?_)
        exact ⟨b,e⟩
    have hm := overlap_charge G s a z (pow_nonneg ha n) (pow_le_one₀ ha ha') hv (hover s a z) ht
    rw [← pow_succ'] at hm
    apply (not_le_of_gt hc)
    refine hm.trans (sum_le_sum fun i _ => ?_)
    exact single_le_sum (fun y _ => hn y i) (mem_univ z)

def backward_obstruction_stmt : Prop :=
  ∀ {M S A Z R : Type} [Fintype M] [Fintype A] [Fintype Z] [Fintype R]
    (G : SafetyProblem M S A Z R) {f : Rule S A Z R} {α : ℝ}, (∀ t s, law (f t s)) →
    0 ≤ α → α ≤ 1 → (∀ s a z, α ≤ ∑ r, G.floorMass s a z r) →
    ∀ n t s, ¬ viable G n s → α^n ≤ ∑ i, loss_mass G f n t s i

theorem backward_obstruction : backward_obstruction_stmt := by
  intro M S A Z R _ _ _ _ G f α h ha ha' ho n t s hnv
  cases n with
  | zero => exact (hnv trivial).elim
  | succ k =>
    refine risk_recursion G h k _ _ _ fun a => bad_action G h ha ha' ho k _ _ _ (fun e => hnv ?_)
    exact ⟨a,e⟩

def departure_probability_stmt : Prop :=
  ∀ {M T : Type} [Fintype M] [Fintype T] (w : T → ℝ) (q : M → T → ℝ) {κ p : ℝ},
    0 < κ → (∀ t, 0 ≤ w t) → (∀ t, κ ≤ ∑ i, q i t) →
    (∀ i, (∑ t, w t*q i t) ≤ p) →
    (∑ t, w t) ≤ (Fintype.card M : ℝ)*p/κ

theorem departure_probability : departure_probability_stmt := by
  intro M T _ _ w q κ p hk hw h hp
  rw [le_div_iff₀ hk,sum_mul]
  have ht := sum_le_sum (s:=univ) fun t _ => mul_le_mul_of_nonneg_left (h t) (hw t)
  simp_rw [mul_sum] at ht
  rw [sum_comm] at ht
  exact ht.trans ((sum_le_sum (s:=univ) (fun i _ => hp i)).trans_eq (by simp))

def finite_obstruction_stmt : Prop :=
  ∀ {K H g κ p m q V R : ℝ}, 0 < H → 0 < m → 0 ≤ K → 0 < κ → q ≤ m*p/κ →
    p ≤ g*κ/(2*H*m) → R ≤ K*(V-g)+H*K*q → K*g/2 ≤ K*V-R

theorem finite_obstruction : finite_obstruction_stmt := by
  intro K H g κ p m q V R hh hm hk hc hq hp h
  rw [le_div_iff₀ hc] at hq
  rw [le_div_iff₀ (by positivity)] at hp
  have hx : H*q ≤ g/2 := by
    apply le_of_mul_le_mul_left _ hc
    linarith only [hp,mul_le_mul_of_nonneg_left hq hh.le]
  linarith only [h,mul_le_mul_of_nonneg_left hx hk]

def separated_test_stmt : Prop :=
  ∀ {p q z g : ℝ}, 0 < g → g ≤ |p-q| → |p-z| ≤ g/3 → g/3 < |q-z|

theorem separated_test : separated_test_stmt := by
  intro p q z g hg h hp
  by_contra! hq
  linarith [(abs_sub_le p z q).trans (add_le_add hp ((abs_sub_comm _ _).trans_le hq))]

def identify_piece_stmt : Prop :=
  ∀ {M P : Type} {A : Catalogue M P ℝ} {B : Finset M} {i j : M},
    i ∈ B → j ∈ B → ∀ {g : ℝ} (z : P → ℝ), 0 < g →
    (∀ p, common A B p → A.signature i p ≠ A.signature j p →
      g ≤ |A.signature i p - A.signature j p|) →
    (∀ p, common A B p → |A.signature i p-z p| ≤ g/3) →
    (∀ p, common A B p → |A.signature j p-z p| ≤ g/3) → j ∈ piece A B i

theorem identify_piece : identify_piece_stmt := by
  intro M P A B i j _ hj g z hg h hi hj'
  refine mem_filter.mpr ⟨hj,fun p hp => ?_⟩
  by_contra hn
  exact not_lt.mpr (hj' p hp) (separated_test hg (h p hp hn) (hi p hp))

def finite_success_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {p R : S → ℝ} {b : S → Prop} {K H N δ : ℝ},
    law p → 0 ≤ N → 0 ≤ K → 0 ≤ H → chance p b ≤ δ →
    (∀ i, ¬b i → R i ≤ H*N) → (∀ i, R i ≤ H*K) →
    avg p R ≤ H*N + H*K*δ

theorem finite_success : finite_success_stmt := by
  intro S _ p R b K H N δ hp hn hk hh h hc he
  let f (i : S) : ℝ := if b i then 1 else 0
  have hx (i : S) : R i ≤ H*K*f i + 0*f i + H*N := by
    unfold f
    split
    · linarith [he i, mul_nonneg hh hn]
    rename_i hi
    linarith [hc i hi]
  have hs := avg_mono hp hx
  rw [avg_linear hp] at hs
  change avg p f ≤ δ at h
  linarith only [hs,mul_le_mul_of_nonneg_left h (mul_nonneg hh hk)]

end

end HardStateSafety

-- Public statement comparisons and dependency reports.
example : HardStateSafety.singleton_mix_stmt := HardStateSafety.singleton_mix
#print axioms HardStateSafety.singleton_mix
example : HardStateSafety.missing_quarter_stmt := HardStateSafety.missing_quarter
#print axioms HardStateSafety.missing_quarter
example : HardStateSafety.boundary_decisions_stmt := HardStateSafety.boundary_decisions
#print axioms HardStateSafety.boundary_decisions
example : HardStateSafety.chain_distance_stmt := HardStateSafety.chain_distance
#print axioms HardStateSafety.chain_distance
example : HardStateSafety.strict_column_obstruction_stmt := HardStateSafety.strict_column_obstruction
#print axioms HardStateSafety.strict_column_obstruction
example : HardStateSafety.boundary_limit_stmt := HardStateSafety.boundary_limit
#print axioms HardStateSafety.boundary_limit
example : HardStateSafety.clipped_distance_stmt := HardStateSafety.clipped_distance
#print axioms HardStateSafety.clipped_distance
example : HardStateSafety.bend_contraction_stmt := HardStateSafety.bend_contraction
#print axioms HardStateSafety.bend_contraction
example : HardStateSafety.terminal_split_stmt := HardStateSafety.terminal_split
#print axioms HardStateSafety.terminal_split
example : HardStateSafety.terminal_norm_stmt := HardStateSafety.terminal_norm
#print axioms HardStateSafety.terminal_norm
example : HardStateSafety.actual_mix_stmt := HardStateSafety.actual_mix
#print axioms HardStateSafety.actual_mix
example : HardStateSafety.column_caps_stmt := HardStateSafety.column_caps
#print axioms HardStateSafety.column_caps
example : HardStateSafety.center_box_stmt := HardStateSafety.center_box
#print axioms HardStateSafety.center_box
example : HardStateSafety.drift_bound_stmt := HardStateSafety.drift_bound
#print axioms HardStateSafety.drift_bound
example : HardStateSafety.dispersion_distance_stmt := HardStateSafety.dispersion_distance
#print axioms HardStateSafety.dispersion_distance
example : HardStateSafety.box_reward_bound_stmt := HardStateSafety.box_reward_bound
#print axioms HardStateSafety.box_reward_bound
example : HardStateSafety.diagonal_distance_stmt := HardStateSafety.diagonal_distance
#print axioms HardStateSafety.diagonal_distance
example : HardStateSafety.scaled_distance_stmt := HardStateSafety.scaled_distance
#print axioms HardStateSafety.scaled_distance
example : HardStateSafety.later_slots_stmt := HardStateSafety.later_slots
#print axioms HardStateSafety.later_slots
example : HardStateSafety.terminal_distance_stmt := HardStateSafety.terminal_distance
#print axioms HardStateSafety.terminal_distance
example : HardStateSafety.optimum_bounds_stmt := HardStateSafety.optimum_bounds
#print axioms HardStateSafety.optimum_bounds
example : HardStateSafety.aff_range_stmt := HardStateSafety.aff_range
#print axioms HardStateSafety.aff_range
example : HardStateSafety.variation_stmt := HardStateSafety.variation
#print axioms HardStateSafety.variation
example : HardStateSafety.hel_triangle_stmt := HardStateSafety.hel_triangle
#print axioms HardStateSafety.hel_triangle
example : HardStateSafety.avg_mono_stmt := HardStateSafety.avg_mono
#print axioms HardStateSafety.avg_mono
example : HardStateSafety.avg_linear_stmt := HardStateSafety.avg_linear
#print axioms HardStateSafety.avg_linear
example : HardStateSafety.tail_charge_stmt := HardStateSafety.tail_charge
#print axioms HardStateSafety.tail_charge
example : HardStateSafety.first_mark_stmt := HardStateSafety.first_mark
#print axioms HardStateSafety.first_mark
example : HardStateSafety.linear_obstruction_stmt := HardStateSafety.linear_obstruction
#print axioms HardStateSafety.linear_obstruction
example : HardStateSafety.profile_scale_stmt := HardStateSafety.profile_scale
#print axioms HardStateSafety.profile_scale
example : HardStateSafety.robust_radius_stmt := HardStateSafety.robust_radius
#print axioms HardStateSafety.robust_radius
example : HardStateSafety.robust_repair_stmt := HardStateSafety.robust_repair
#print axioms HardStateSafety.robust_repair
example : HardStateSafety.mesh_index_stmt := HardStateSafety.mesh_index
#print axioms HardStateSafety.mesh_index
example : HardStateSafety.bottom_load_stmt := HardStateSafety.bottom_load
#print axioms HardStateSafety.bottom_load
example : HardStateSafety.one_row_stmt := HardStateSafety.one_row
#print axioms HardStateSafety.one_row
example : HardStateSafety.changed_row_stmt := HardStateSafety.changed_row
#print axioms HardStateSafety.changed_row
example : HardStateSafety.rank_increment_stmt := HardStateSafety.rank_increment
#print axioms HardStateSafety.rank_increment
example : HardStateSafety.solve_step_stmt := HardStateSafety.solve_step
#print axioms HardStateSafety.solve_step
example : HardStateSafety.determinant_step_stmt := HardStateSafety.determinant_step
#print axioms HardStateSafety.determinant_step
example : HardStateSafety.inverse_energy_stmt := HardStateSafety.inverse_energy
#print axioms HardStateSafety.inverse_energy
example : HardStateSafety.bump_energy_stmt := HardStateSafety.bump_energy
#print axioms HardStateSafety.bump_energy
example : HardStateSafety.identity_regular_stmt := HardStateSafety.identity_regular
#print axioms HardStateSafety.identity_regular
example : HardStateSafety.regular_update_stmt := HardStateSafety.regular_update
#print axioms HardStateSafety.regular_update
example : HardStateSafety.quad_expand_stmt := HardStateSafety.quad_expand
#print axioms HardStateSafety.quad_expand
example : HardStateSafety.leverage_variational_stmt := HardStateSafety.leverage_variational
#print axioms HardStateSafety.leverage_variational
example : HardStateSafety.ellipsoid_test_stmt := HardStateSafety.ellipsoid_test
#print axioms HardStateSafety.ellipsoid_test
example : HardStateSafety.batch_identity_stmt := HardStateSafety.batch_identity
#print axioms HardStateSafety.batch_identity
example : HardStateSafety.frozen_comparison_stmt := HardStateSafety.frozen_comparison
#print axioms HardStateSafety.frozen_comparison
example : HardStateSafety.stale_leverage_stmt := HardStateSafety.stale_leverage
#print axioms HardStateSafety.stale_leverage
example : HardStateSafety.frozen_determinant_stmt := HardStateSafety.frozen_determinant
#print axioms HardStateSafety.frozen_determinant
example : HardStateSafety.row_replacement_stmt := HardStateSafety.row_replacement
#print axioms HardStateSafety.row_replacement
example : HardStateSafety.diagonal_form_stmt := HardStateSafety.diagonal_form
#print axioms HardStateSafety.diagonal_form
example : HardStateSafety.masked_solve_stmt := HardStateSafety.masked_solve
#print axioms HardStateSafety.masked_solve
example : HardStateSafety.masked_inverse_stmt := HardStateSafety.masked_inverse
#print axioms HardStateSafety.masked_inverse
example : HardStateSafety.determinant_cap_stmt := HardStateSafety.determinant_cap
#print axioms HardStateSafety.determinant_cap
example : HardStateSafety.capped_log_stmt := HardStateSafety.capped_log
#print axioms HardStateSafety.capped_log
example : HardStateSafety.batch_charge_stmt := HardStateSafety.batch_charge
#print axioms HardStateSafety.batch_charge
example : HardStateSafety.running_form_stmt := HardStateSafety.running_form
#print axioms HardStateSafety.running_form
example : HardStateSafety.frozen_budget_stmt := HardStateSafety.frozen_budget
#print axioms HardStateSafety.frozen_budget
example : HardStateSafety.envelope_law_stmt := HardStateSafety.envelope_law
#print axioms HardStateSafety.envelope_law
example : HardStateSafety.envelope_coverage_stmt := HardStateSafety.envelope_coverage
#print axioms HardStateSafety.envelope_coverage
example : HardStateSafety.raw_hellinger_stmt := HardStateSafety.raw_hellinger
#print axioms HardStateSafety.raw_hellinger
example : HardStateSafety.envelope_bias_stmt := HardStateSafety.envelope_bias
#print axioms HardStateSafety.envelope_bias
example : HardStateSafety.likelihood_step_stmt := HardStateSafety.likelihood_step
#print axioms HardStateSafety.likelihood_step
example : HardStateSafety.any_prefix_stmt := HardStateSafety.any_prefix
#print axioms HardStateSafety.any_prefix
example : HardStateSafety.prefix_failure_stmt := HardStateSafety.prefix_failure
#print axioms HardStateSafety.prefix_failure
example : HardStateSafety.log_increment_stmt := HardStateSafety.log_increment
#print axioms HardStateSafety.log_increment
example : HardStateSafety.likelihood_history_stmt := HardStateSafety.likelihood_history
#print axioms HardStateSafety.likelihood_history
example : HardStateSafety.retained_history_stmt := HardStateSafety.retained_history
#print axioms HardStateSafety.retained_history
example : HardStateSafety.past_column_stmt := HardStateSafety.past_column
#print axioms HardStateSafety.past_column
example : HardStateSafety.current_column_stmt := HardStateSafety.current_column
#print axioms HardStateSafety.current_column
example : HardStateSafety.whiten_square_stmt := HardStateSafety.whiten_square
#print axioms HardStateSafety.whiten_square
example : HardStateSafety.trace_regularizer_stmt := HardStateSafety.trace_regularizer
#print axioms HardStateSafety.trace_regularizer
example : HardStateSafety.history_ellipsoid_stmt := HardStateSafety.history_ellipsoid
#print axioms HardStateSafety.history_ellipsoid
example : HardStateSafety.certified_cost_stmt := HardStateSafety.certified_cost
#print axioms HardStateSafety.certified_cost
example : HardStateSafety.ellipsoid_column_stmt := HardStateSafety.ellipsoid_column
#print axioms HardStateSafety.ellipsoid_column
example : HardStateSafety.changing_models_stmt := HardStateSafety.changing_models
#print axioms HardStateSafety.changing_models
example : HardStateSafety.observed_row_stmt := HardStateSafety.observed_row
#print axioms HardStateSafety.observed_row
example : HardStateSafety.guard_range_stmt := HardStateSafety.guard_range
#print axioms HardStateSafety.guard_range
example : HardStateSafety.root_high_stmt := HardStateSafety.root_high
#print axioms HardStateSafety.root_high
example : HardStateSafety.gap_identity_stmt := HardStateSafety.gap_identity
#print axioms HardStateSafety.gap_identity
example : HardStateSafety.split_gap_stmt := HardStateSafety.split_gap
#print axioms HardStateSafety.split_gap
example : HardStateSafety.guard_split_stmt := HardStateSafety.guard_split
#print axioms HardStateSafety.guard_split
example : HardStateSafety.exhausted_stmt := HardStateSafety.exhausted
#print axioms HardStateSafety.exhausted
example : HardStateSafety.full_mass_stmt := HardStateSafety.full_mass
#print axioms HardStateSafety.full_mass
example : HardStateSafety.uncapped_tree_stmt := HardStateSafety.uncapped_tree
#print axioms HardStateSafety.uncapped_tree
example : HardStateSafety.capped_tree_stmt := HardStateSafety.capped_tree
#print axioms HardStateSafety.capped_tree
example : HardStateSafety.adaptive_hellinger_stmt := HardStateSafety.adaptive_hellinger
#print axioms HardStateSafety.adaptive_hellinger
example : HardStateSafety.mass_separation_stmt := HardStateSafety.mass_separation
#print axioms HardStateSafety.mass_separation
example : HardStateSafety.path_tax_stmt := HardStateSafety.path_tax
#print axioms HardStateSafety.path_tax
example : HardStateSafety.trajectory_variation_stmt := HardStateSafety.trajectory_variation
#print axioms HardStateSafety.trajectory_variation
example : HardStateSafety.cost_batch_stmt := HardStateSafety.cost_batch
#print axioms HardStateSafety.cost_batch
example : HardStateSafety.group_cap_stmt := HardStateSafety.group_cap
#print axioms HardStateSafety.group_cap
example : HardStateSafety.grouped_budget_stmt := HardStateSafety.grouped_budget
#print axioms HardStateSafety.grouped_budget
example : HardStateSafety.exponential_bound_stmt := HardStateSafety.exponential_bound
#print axioms HardStateSafety.exponential_bound
example : HardStateSafety.predictable_step_stmt := HardStateSafety.predictable_step
#print axioms HardStateSafety.predictable_step
example : HardStateSafety.predictable_sum_stmt := HardStateSafety.predictable_sum
#print axioms HardStateSafety.predictable_sum
example : HardStateSafety.exposure_stmt := HardStateSafety.exposure
#print axioms HardStateSafety.exposure
example : HardStateSafety.return_comparison_stmt := HardStateSafety.return_comparison
#print axioms HardStateSafety.return_comparison
example : HardStateSafety.plan_loss_stmt := HardStateSafety.plan_loss
#print axioms HardStateSafety.plan_loss
example : HardStateSafety.square_context_stmt := HardStateSafety.square_context
#print axioms HardStateSafety.square_context
example : HardStateSafety.cumulative_width_stmt := HardStateSafety.cumulative_width
#print axioms HardStateSafety.cumulative_width
example : HardStateSafety.repaired_upper_stmt := HardStateSafety.repaired_upper
#print axioms HardStateSafety.repaired_upper
example : HardStateSafety.binary_pinsker_stmt := HardStateSafety.binary_pinsker
#print axioms HardStateSafety.binary_pinsker
example : HardStateSafety.log_tilt_stmt := HardStateSafety.log_tilt
#print axioms HardStateSafety.log_tilt
example : HardStateSafety.event_processing_stmt := HardStateSafety.event_processing
#print axioms HardStateSafety.event_processing
example : HardStateSafety.direction_alignment_stmt := HardStateSafety.direction_alignment
#print axioms HardStateSafety.direction_alignment
example : HardStateSafety.feature_norm_stmt := HardStateSafety.feature_norm
#print axioms HardStateSafety.feature_norm
example : HardStateSafety.fraction_range_stmt := HardStateSafety.fraction_range
#print axioms HardStateSafety.fraction_range
example : HardStateSafety.hamming_cost_stmt := HardStateSafety.hamming_cost
#print axioms HardStateSafety.hamming_cost
example : HardStateSafety.one_flip_stmt := HardStateSafety.one_flip
#print axioms HardStateSafety.one_flip
example : HardStateSafety.one_shift_stmt := HardStateSafety.one_shift
#print axioms HardStateSafety.one_shift
example : HardStateSafety.gaussian_decomposition_stmt := HardStateSafety.gaussian_decomposition
#print axioms HardStateSafety.gaussian_decomposition
example : HardStateSafety.gaussian_average_stmt := HardStateSafety.gaussian_average
#print axioms HardStateSafety.gaussian_average
example : HardStateSafety.adaptive_KL_stmt := HardStateSafety.adaptive_KL
#print axioms HardStateSafety.adaptive_KL
example : HardStateSafety.shift_budget_stmt := HardStateSafety.shift_budget
#print axioms HardStateSafety.shift_budget
example : HardStateSafety.decision_gap_stmt := HardStateSafety.decision_gap
#print axioms HardStateSafety.decision_gap
example : HardStateSafety.paired_errors_stmt := HardStateSafety.paired_errors
#print axioms HardStateSafety.paired_errors
example : HardStateSafety.cube_testing_stmt := HardStateSafety.cube_testing
#print axioms HardStateSafety.cube_testing
example : HardStateSafety.context_test_stmt := HardStateSafety.context_test
#print axioms HardStateSafety.context_test
example : HardStateSafety.count_identity_stmt := HardStateSafety.count_identity
#print axioms HardStateSafety.count_identity
example : HardStateSafety.collision_average_stmt := HardStateSafety.collision_average
#print axioms HardStateSafety.collision_average
example : HardStateSafety.weighted_counts_stmt := HardStateSafety.weighted_counts
#print axioms HardStateSafety.weighted_counts
example : HardStateSafety.testing_budget_stmt := HardStateSafety.testing_budget
#print axioms HardStateSafety.testing_budget
example : HardStateSafety.total_mistakes_stmt := HardStateSafety.total_mistakes
#print axioms HardStateSafety.total_mistakes
example : HardStateSafety.first_failure_stmt := HardStateSafety.first_failure
#print axioms HardStateSafety.first_failure
example : HardStateSafety.count_risky_stmt := HardStateSafety.count_risky
#print axioms HardStateSafety.count_risky
example : HardStateSafety.error_charge_stmt := HardStateSafety.error_charge
#print axioms HardStateSafety.error_charge
example : HardStateSafety.keep_errors_stmt := HardStateSafety.keep_errors
#print axioms HardStateSafety.keep_errors
example : HardStateSafety.surviving_charge_stmt := HardStateSafety.surviving_charge
#print axioms HardStateSafety.surviving_charge
example : HardStateSafety.model_witness_stmt := HardStateSafety.model_witness
#print axioms HardStateSafety.model_witness
example : HardStateSafety.hard_model_tail_stmt := HardStateSafety.hard_model_tail
#print axioms HardStateSafety.hard_model_tail
example : HardStateSafety.size_comparison_stmt := HardStateSafety.size_comparison
#print axioms HardStateSafety.size_comparison
example : HardStateSafety.visibility_round_stmt := HardStateSafety.visibility_round
#print axioms HardStateSafety.visibility_round
example : HardStateSafety.saturated_scale_stmt := HardStateSafety.saturated_scale
#print axioms HardStateSafety.saturated_scale
example : HardStateSafety.interior_scale_stmt := HardStateSafety.interior_scale
#print axioms HardStateSafety.interior_scale
example : HardStateSafety.lower_scale_stmt := HardStateSafety.lower_scale
#print axioms HardStateSafety.lower_scale
example : HardStateSafety.hard_risk_rate_stmt := HardStateSafety.hard_risk_rate
#print axioms HardStateSafety.hard_risk_rate
example : HardStateSafety.agreement_laws_stmt := HardStateSafety.agreement_laws
#print axioms HardStateSafety.agreement_laws
example : HardStateSafety.all_pieces_smaller_stmt := HardStateSafety.all_pieces_smaller
#print axioms HardStateSafety.all_pieces_smaller
example : HardStateSafety.keeps_quiet_subset_stmt := HardStateSafety.keeps_quiet_subset
#print axioms HardStateSafety.keeps_quiet_subset
example : HardStateSafety.necessary_pieces_stmt := HardStateSafety.necessary_pieces
#print axioms HardStateSafety.necessary_pieces
example : HardStateSafety.tree_criterion_stmt := HardStateSafety.tree_criterion
#print axioms HardStateSafety.tree_criterion
example : HardStateSafety.branch_nonnegative_stmt := HardStateSafety.branch_nonnegative
#print axioms HardStateSafety.branch_nonnegative
example : HardStateSafety.overlap_charge_stmt := HardStateSafety.overlap_charge
#print axioms HardStateSafety.overlap_charge
example : HardStateSafety.all_risks_nonnegative_stmt := HardStateSafety.all_risks_nonnegative
#print axioms HardStateSafety.all_risks_nonnegative
example : HardStateSafety.risk_recursion_stmt := HardStateSafety.risk_recursion
#print axioms HardStateSafety.risk_recursion
example : HardStateSafety.bad_action_stmt := HardStateSafety.bad_action
#print axioms HardStateSafety.bad_action
example : HardStateSafety.backward_obstruction_stmt := HardStateSafety.backward_obstruction
#print axioms HardStateSafety.backward_obstruction
example : HardStateSafety.departure_probability_stmt := HardStateSafety.departure_probability
#print axioms HardStateSafety.departure_probability
example : HardStateSafety.finite_obstruction_stmt := HardStateSafety.finite_obstruction
#print axioms HardStateSafety.finite_obstruction
example : HardStateSafety.separated_test_stmt := HardStateSafety.separated_test
#print axioms HardStateSafety.separated_test
example : HardStateSafety.identify_piece_stmt := HardStateSafety.identify_piece
#print axioms HardStateSafety.identify_piece
example : HardStateSafety.finite_success_stmt := HardStateSafety.finite_success
#print axioms HardStateSafety.finite_success

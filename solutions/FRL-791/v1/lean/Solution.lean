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

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.IntervalCases

/-! Curved traps and loss of plasticity. Finite updates, moment bounds,
    stopped path inequalities, prediction transfer and interventions. -/

open Finset
open scoped Classical

namespace Plasticity
noncomputable section

structure Grid where
  x : ℝ
  y : ℝ
  z : ℝ
  w : ℝ

namespace Grid

def det (A : Grid) := A.x * A.w - A.y * A.z
def energy (A : Grid) := A.x^2 + A.y^2 + A.z^2 + A.w^2
def swap (A : Grid) : Grid := ⟨A.x,A.z,A.y,A.w⟩
def coef (A : Grid) := 1 - A.energy / 8
def Cone (A : Grid) : Prop :=
  0 ≤ A.x ∧ 0 ≤ A.y ∧ 0 ≤ A.z ∧ 0 ≤ A.w ∧
  4*A.z ≤ A.x ∧ 4*A.w ≤ A.y ∧ 4*A.y ≤ A.x ∧ 4*A.w ≤ A.z

def Basin (A : Grid) : Prop := A.Cone ∧ 1/2 ≤ A.x ∧ A.energy ≤ 1
def shape (t : ℝ) := 1 / (8 * (1 + t^2))
def left (A : Grid) (t : ℝ) : Grid :=
  let c := A.coef
  let h := shape t
  ⟨c*A.x+h*(A.x+t*A.z), c*A.y+h*(A.y+t*A.w),
   c*A.z+t*h*(A.x+t*A.z), c*A.w+t*h*(A.y+t*A.w)⟩

def step (A : Grid) (b : Bool) (t : ℝ) : Grid :=
  if b then A.left t else (A.swap.left t).swap

def gap (A : Grid) := |A.det| / A.x^2

end Grid

open Grid

def gram_unattainable_stmt : Prop :=
  ∀ A : Grid, A.det = 0 →
    1 ≤ (A.x^2+A.y^2-1)^2 + 2*(A.x*A.z+A.y*A.w)^2 + (A.z^2+A.w^2-1)^2

theorem gram_unattainable : gram_unattainable_stmt := by
  intro A h
  have eq :
      (A.x^2+A.y^2-1)^2 + 2*(A.x*A.z+A.y*A.w)^2 + (A.z^2+A.w^2-1)^2 =
      1 + (A.energy-1)^2 - 2*A.det^2 := by
    unfold det energy
    ring
  rw [eq, h]
  nlinarith [sq_nonneg (A.energy-1)]

def transpose_symmetry_stmt : Prop :=
  ∀ A : Grid, A.swap.Basin ↔ A.Basin

theorem transpose_symmetry : transpose_symmetry_stmt := by
  intro A
  have e : A.swap.energy = A.energy := by unfold swap energy; dsimp; ring
  rw [Basin, e]
  simp only [Basin, Cone, swap]
  exact ⟨fun ⟨⟨a,b,c,d,f,g,h,i⟩,r⟩ => ⟨⟨a,c,b,d,h,i,f,g⟩,r⟩,
    fun ⟨⟨a,b,c,d,f,g,h,i⟩,r⟩ => ⟨⟨a,c,b,d,h,i,f,g⟩,r⟩⟩

lemma slope_den (t : ℝ) : 0 < 1 + t^2 := by positivity

lemma shape_eq (t : ℝ) : shape t * (1 + t^2) = 1/8 := by
  have := slope_den t
  unfold shape
  field_simp

def left_det_stmt : Prop :=
  ∀ (A : Grid) (t : ℝ), (A.left t).det = A.coef * (A.coef+1/8)*A.det

theorem left_det : left_det_stmt := by
  intro A t
  change (A.left t).det = A.coef * (A.coef+1/8)*A.det
  unfold det left
  dsimp
  linear_combination A.coef * (A.x*A.w-A.y*A.z) * shape_eq t

def mixed_batch_stmt : Prop :=
  ∀ t : ℝ, t ≠ 0 →
    let A : Grid := ⟨1,0,0,0⟩
    let B := A.left t
    let M : Grid := ⟨B.x,(B.y+B.z)/2,(B.y+B.z)/2,B.w⟩
    A.det = 0 ∧ B.det = 0 ∧ M.det < 0

theorem mixed_batch : mixed_batch_stmt := by
  intro t h
  dsimp
  refine ⟨by simp [det], ?_, ?_⟩
  · rw [left_det]
    simp [det]
  · have k : 0 < shape t := by unfold shape; positivity
    simp only [det, left]
    convert neg_lt_zero.mpr (sq_pos_of_ne_zero
      (show t * shape t / 2 ≠ 0 by positivity)) using 1
    ring

open Grid

lemma energy_ge (A : Grid) : 0 ≤ A.energy := by unfold energy; positivity

lemma coef_bounds (A : Grid) (h : A.Basin) : 7/8 ≤ A.coef ∧ A.coef ≤ 1 := by
  unfold coef
  constructor <;> linarith [h.2.2, energy_ge A]

def cone_energy_stmt : Prop :=
  ∀ A : Grid, A.Cone → A.energy ≤ (17/16)^2*A.x^2

theorem cone_energy : cone_energy_stmt := by
  intro A h
  obtain ⟨_,b,c,d,f,g,k,_⟩ := h
  have y : (4*A.y)^2 ≤ A.x^2 := by gcongr
  have z : (4*A.z)^2 ≤ A.x^2 := by gcongr
  have w : (4*A.w)^2 ≤ A.y^2 := by gcongr
  unfold energy
  linarith

def left_cone_stmt : Prop :=
  ∀ (A : Grid) (t : ℝ), A.Basin → 0 ≤ t → t ≤ 1/4 → (A.left t).Cone

theorem left_cone : left_cone_stmt := by
  intro A t h ht hu
  have c : 0 ≤ A.coef := by linarith [(coef_bounds A h).1]
  have k : 0 ≤ shape t := by unfold shape; positivity
  obtain ⟨a,b,d,e,f,g,j,l⟩ := h.1
  have s : 4*t ≤ 1 := by linarith
  have m : 4*(A.y+t*A.w) ≤ A.x+t*A.z := by nlinarith
  simp only [Cone, left]
  refine ⟨by positivity, by positivity, by positivity, by positivity, ?_, ?_, ?_, ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left f c,
      mul_le_mul_of_nonneg_right s (show 0 ≤ shape t * (A.x+t*A.z) by positivity)]
  · linarith only [mul_le_mul_of_nonneg_left g c,
      mul_le_mul_of_nonneg_right s (show 0 ≤ shape t * (A.y+t*A.w) by positivity)]
  · linarith only [mul_le_mul_of_nonneg_left j c, mul_le_mul_of_nonneg_left m k]
  · linarith only [mul_le_mul_of_nonneg_left l c, mul_le_mul_of_nonneg_left m (mul_nonneg ht k)]

def gram_residual_stmt : Prop :=
  ∀ (A : Grid) (t : ℝ), (A.coef+1/8)^2 * A.energy - (A.left t).energy =
    (2*A.coef+1/8) * shape t * ((t*A.x-A.z)^2 + (t*A.y-A.w)^2)

theorem gram_residual : gram_residual_stmt := by
  intro A t
  simp only [energy, left]
  generalize A.coef = c
  have := slope_den t
  unfold shape
  field_simp
  ring

def left_energy_stmt : Prop :=
  ∀ (A : Grid) (t : ℝ), A.Basin → (A.left t).energy ≤ 1

theorem left_energy : left_energy_stmt := by
  intro A t h
  have c : 0 < A.coef := by linarith [(coef_bounds A h).1]
  have k : 0 < shape t := by unfold shape; positivity
  have h₁ := gram_residual A t
  have h₂ : (A.left t).energy ≤ (A.coef+1/8)^2 * A.energy :=
    sub_nonneg.mp (by rw [h₁]; positivity)
  apply h₂.trans
  have en := energy_ge A
  have up := h.2.2
  have v : A.coef+1/8 ≤ 1+(1-A.energy)/8 := by unfold coef; linarith
  calc
    _ ≤ (1+(1-A.energy)/8)^2 * A.energy := by gcongr
    _ = 1 - (1-A.energy) * (64 - 17*A.energy + A.energy^2) / 64 := by ring
    _ ≤ 1 := by
      have p : 0 ≤ 64 - 17*A.energy + A.energy^2 := by nlinarith
      exact sub_le_self _ (div_nonneg (mul_nonneg (by linarith) p) (by norm_num))

def gram_anchor_stmt : Prop :=
  ∀ (A : Grid) (t : ℝ), A.Basin → 0 ≤ t → t ≤ 1/4 →
    1/2 ≤ (A.coef+2/17)*A.x ∧ (A.coef+2/17)*A.x ≤ (A.left t).x

theorem gram_anchor : gram_anchor_stmt := by
  intro A t h ht hu
  have h₀ := h.2.1
  have h₁ := h.2.2
  have h₂ : A.x ≤ 1 := by
    unfold energy at h₁
    nlinarith [sq_nonneg A.y, sq_nonneg A.z, sq_nonneg A.w]
  constructor
  · have h₃ := mul_le_mul_of_nonneg_right (cone_energy A h.1) h.1.1
    unfold coef
    have f : 0 ≤ (A.x-1/2)*(1+2/17-(17/16)^2*(A.x^2+A.x/2+1/4)/8) := by
      apply mul_nonneg (by linarith)
      nlinarith
    linarith
  · have he : 2/17 ≤ shape t := by
      unfold shape
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith
    have hz := h.1.2.2.1
    simp only [left]
    linarith [mul_le_mul_of_nonneg_right he h.1.1,
      show 0 ≤ shape t * t * A.z from mul_nonneg (mul_nonneg (by linarith) ht) hz]

open Grid

lemma gram_rate {c : ℝ} (h : 7/8 ≤ c) (u : c ≤ 1) :
    c * (c+1/8) ≤ (23/25) * (c+2/17)^2 := by
  nlinarith

def gram_step_left_stmt : Prop :=
  ∀ (A : Grid) (t : ℝ), A.Basin → 0 ≤ t → t ≤ 1/4 →
    (A.left t).Basin ∧ (A.left t).gap ≤ (23/25)*A.gap ∧
    ((A.left t).det = 0 ↔ A.det = 0)

theorem gram_step_left : gram_step_left_stmt := by
  intro A t ha ht hu
  obtain ⟨hp,hq⟩ := gram_anchor A t ha ht hu
  obtain ⟨hl,hh⟩ := coef_bounds A ha
  have hc : 0 < A.coef := by linarith
  have hd : 0 < A.coef + 1/8 := by positivity
  have hx : 0 < A.x := by linarith [ha.2.1]
  have hlx : 0 < (A.left t).x := by linarith
  refine ⟨⟨left_cone A t ha ht hu, hp.trans hq, left_energy A t ha⟩, ?_, ?_⟩
  · unfold gap
    rw [left_det, abs_mul, abs_of_pos (mul_pos hc hd), ← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    calc
      _ ≤ (23/25)*(A.coef+2/17)^2 * |A.det| * A.x^2 := by
        gcongr ?_ * _ * _
        exact gram_rate hl hh
      _ = (23/25)*|A.det| * ((A.coef+2/17)*A.x)^2 := by ring
      _ ≤ _ := by gcongr
  · rw [left_det]
    exact mul_eq_zero.trans (or_iff_right (mul_pos hc hd).ne')

lemma swap_gap (A : Grid) : A.swap.det = A.det ∧ A.swap.gap = A.gap := by
  have eq : A.swap.det = A.det := by simp only [det, swap]; ring
  exact ⟨eq, by rw [gap, eq]; rfl⟩

def gram_step_stmt : Prop :=
  ∀ (A : Grid) (b : Bool) (t : ℝ), A.Basin → 0 ≤ t → t ≤ 1/4 →
    (A.step b t).Basin ∧ (A.step b t).gap ≤ (23/25)*A.gap ∧
    ((A.step b t).det = 0 ↔ A.det = 0)

theorem gram_step : gram_step_stmt := by
  intro A b t ha ht hu
  cases b
  · obtain ⟨hf,hg,hk⟩ := gram_step_left A.swap t ((transpose_symmetry A).mpr ha) ht hu
    rw [(swap_gap A).1] at hk
    rw [(swap_gap A).2] at hg
    change (A.swap.left t).swap.Basin ∧ (A.swap.left t).swap.gap ≤ _ ∧
      ((A.swap.left t).swap.det = 0 ↔ _)
    rw [transpose_symmetry, (swap_gap _).2, (swap_gap _).1]
    exact ⟨hf,hg,hk⟩
  · exact gram_step_left A t ha ht hu

def gram_path_stmt : Prop :=
  ∀ (A : ℕ → Grid) (b : ℕ → Bool) (t : ℕ → ℝ), (A 0).Basin →
    (∀ i, 0 ≤ t i ∧ t i ≤ 1/4) → (∀ i, A (i+1) = (A i).step (b i) (t i)) →
    ∀ n, (A n).Basin ∧ (A n).gap ≤ (23/25)^n * (A 0).gap ∧
      ((A n).det = 0 ↔ (A 0).det = 0)

theorem gram_path : gram_path_stmt := by
  intro A b t h₀ ht hstep n
  induction n with
  | zero => exact ⟨h₀, by simp, Iff.rfl⟩
  | succ n ih =>
    obtain ⟨hf,hg,hk⟩ := gram_step (A n) (b n) (t n) ih.1 (ht n).1 (ht n).2
    rw [hstep n, pow_succ', mul_assoc]
    exact ⟨hf, hg.trans (mul_le_mul_of_nonneg_left ih.2.1 (by norm_num)), hk.trans ih.2.2⟩

def rank_completion_stmt : Prop :=
  ∀ A : Grid, A.Basin → ∃ B : Grid, B.det = 0 ∧ 0 < B.x ∧
    B.x = A.x ∧ B.y = A.y ∧ B.z = A.z ∧ |B.w-A.w| ≤ A.gap

theorem rank_completion : rank_completion_stmt := by
  intro A h
  have hx : 0 < A.x := by linarith [h.2.1]
  have hh : A.x ≤ 1 := by
    have he := h.2.2
    unfold energy at he
    nlinarith [sq_nonneg A.y, sq_nonneg A.z, sq_nonneg A.w]
  refine ⟨⟨A.x,A.y,A.z,A.y*A.z/A.x⟩, ?_, hx, rfl, rfl, rfl, ?_⟩
  · simp only [det]
    field_simp
    ring
  · change |A.y*A.z/A.x - A.w| ≤ _
    have hz : A.y*A.z/A.x - A.w = -A.det/A.x := by unfold det; field_simp; ring
    rw [hz, abs_div, abs_neg, abs_of_pos hx, gap]
    gcongr
    nlinarith

open Grid

def gram_initial_stmt : Prop :=
  ∃ A : Grid, A.Basin ∧ A.det ≠ 0 ∧ A.energy < 1 ∧ 1/2 < A.x ∧
    0 < A.w ∧ 4*A.w < A.y ∧ 4*A.w < A.z ∧ 4*A.z < A.x ∧ 4*A.y < A.x

theorem gram_initial : gram_initial_stmt := by
  refine ⟨⟨63/100,12/100,14/100,11/1000⟩, ?_⟩
  norm_num [Basin,Cone,energy,det]

def gram_spans_stmt : Prop :=
  ∀ a b c d e : ℝ,
    (∀ s t : ℝ, 0 ≤ s → s ≤ 1/4 → 0 ≤ t → t ≤ 1/4 →
      let A : Grid := ⟨1,0,0,0⟩
      let B := (A.left s).step false t
      a*B.x+b*B.y+c*B.z+d*B.w = e) →
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0

theorem gram_spans : gram_spans_stmt := by
  intro a b c d e h
  have i := h 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have j := h 0 (1/4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have k := h 0 (1/8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l := h (1/4) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have m := h (1/4) (1/4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [step, left, coef, energy, shape, swap] at i j k l m
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith only [i,j,k,l,m]

def adam_failure_stmt : Prop :=
  ∀ h : ℝ, 0 < h → h ≤ 1 →
    let B : Grid := ⟨1-h*2/(|2|+1),2-h*1/(|1|+1),2-h*4/(|4|+1),4-h*2/(|2|+1)⟩
    B.det = -11*h/15+2*h^2/45 ∧ B.det < 0

theorem adam_failure : adam_failure_stmt := by
  intro h hl hu
  norm_num [det]
  constructor
  · ring
  · nlinarith

def gate_update_stmt : Prop :=
  ∀ e a b r p s u v : ℝ, e = a*b - 1 →
    let da := r*(p+s)+u
    let db := r*(p-s)+v
    (a-da)*(b-db)-1 =
      e - 2*r*p - (a-1)*r*(p-s) - (b-1)*r*(p+s) - a*v - b*u + da*db

theorem gate_update : gate_update_stmt := by
  intro e a b r p s u v h
  rw [h]
  dsimp
  ring

def gate_schur_stmt : Prop :=
  ∀ (r b : ℝ), 0 ≤ b → b < 1 →
    let a := 1-2*r*(1-b)
    let c := -2*r*b
    (a*b-c*(1-b) = b) ∧
    (|a+b| < 1+b ↔ 0 < r ∧ r < (1+b)/(1-b))

theorem gate_schur : gate_schur_stmt := by
  intro r b _ hb
  dsimp
  refine ⟨by ring, ?_⟩
  have hd : 0 < 1-b := by linarith
  rw [abs_lt, lt_div_iff₀ hd, ← mul_pos_iff_of_pos_right hd]
  constructor <;> intro h <;> constructor <;> nlinarith [h.1,h.2]

def corrected_mix_stmt : Prop :=
  ∀ (b m x : ℝ) (t : ℕ), 0 ≤ b → b < 1 →
    let w := b*(1-b^t)/(1-b^(t+1))
    0 ≤ w ∧ w ≤ b ∧ (b*((1-b^t)*m)+(1-b)*x)/(1-b^(t+1)) = w*m + (1-w)*x

theorem corrected_mix : corrected_mix_stmt := by
  intro b m x t hb hu
  dsimp
  have hi : b^t ≤ 1 := pow_le_one₀ hb hu.le
  have hp : 0 < 1-b^(t+1) := sub_pos.mpr (pow_lt_one₀ hb hu (by omega))
  have hl : 1-b^t ≤ 1-b^(t+1) := by rw [pow_succ]; nlinarith [pow_nonneg hb t]
  refine ⟨div_nonneg (mul_nonneg hb (sub_nonneg.mpr hi)) hp.le, ?_, ?_⟩
  · exact (div_le_iff₀ hp).mpr (mul_le_mul_of_nonneg_left hl hb)
  · field_simp
    rw [pow_succ]
    ring

def adamRay {I : Type} (x y : I → ℝ) (t : ℝ) : I → ℝ :=
  fun i => y i / (1 + t * |x i|)

def blockPart {I : Type} (x y : I → ℝ) (d : ℝ) : I → ℝ :=
  fun i => if |x i| = d then y i else 0

def eliminate {I : Type} (x y : I → ℝ) (b u : ℝ) : I → ℝ :=
  fun i => y i * ((b - |x i|) / (1+u*|x i|))

def separate_scales_stmt : Prop :=
  ∀ {I : Type} (x y : I → ℝ) (T : Submodule ℝ (I → ℝ)) (b h : ℝ), 0 < h →
    (∀ t : ℝ, 0 < t → t < h → adamRay x y t ∈ T) →
    ∀ t : ℝ, 0 < t → t < h/2 → adamRay x (eliminate x y b (h/2)) t ∈ T

theorem separate_scales : separate_scales_stmt := by
  intro I x y T b h hp hR t ht hq
  have hu : 0 < h/2 := by linarith
  have hv : t - h/2 ≠ 0 := by linarith
  have eq :
      adamRay x (eliminate x y b (h/2)) t =
        (1/(t-h/2)) • ((1+t*b) • adamRay x y t - (1+h/2*b) • adamRay x y (h/2)) := by
    funext i
    simp only [adamRay, eliminate, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    have hs : 0 < 1+t*|x i| := by positivity
    have hw : 0 < 1+h/2*|x i| := by positivity
    rw [one_div, ← div_eq_inv_mul, eq_div_iff hv]
    field_simp
    ring
  rw [eq]
  exact T.smul_mem _ (T.sub_mem (T.smul_mem _ (hR t ht (by linarith)))
    (T.smul_mem _ (hR _ hu (by linarith))))

lemma peel {I : Type} (x : I → ℝ) (T : Submodule ℝ (I → ℝ)) (d : ℝ) (hd : 0 ≤ d)
    (S : Finset ℝ) (hS : d ∉ S) :
    ∀ (y : I → ℝ) (h : ℝ), 0 < h → (∀ i, y i ≠ 0 → |x i| ≠ d → |x i| ∈ S) →
    (∀ t : ℝ, 0 < t → t < h → adamRay x y t ∈ T) → blockPart x y d ∈ T := by
  induction S using Finset.induction_on with
  | empty =>
    intro y h hp hy hR
    have eq : blockPart x y d = (1+h/2*d) • adamRay x y (h/2) := by
      funext i
      simp only [blockPart, Pi.smul_apply, adamRay, smul_eq_mul]
      split
      next hi =>
        rw [hi]
        have : 0 < 1+h/2*d := by positivity
        field_simp
      next hi =>
        have : y i = 0 := by
          by_contra hne
          exact notMem_empty _ (hy i hne hi)
        simp [this]
    rw [eq]
    exact T.smul_mem _ (hR _ (by linarith) (by linarith))
  | @insert b S _ ih =>
    intro y h hp hy hR
    have hb : b ≠ d := by
      intro hbd
      exact hS (mem_insert.mpr (Or.inl hbd.symm))
    have hu : 0 < 1+h/2*d := by positivity
    have he : blockPart x y d =
        ((1+h/2*d)/(b-d)) • blockPart x (eliminate x y b (h/2)) d := by
      funext i
      simp only [blockPart, eliminate, Pi.smul_apply, smul_eq_mul]
      split
      next hi =>
        have : b-d ≠ 0 := sub_ne_zero.mpr hb
        rw [hi]
        field_simp
      next => simp
    rw [he]
    apply T.smul_mem
    apply ih (fun hk => hS (mem_insert_of_mem hk)) _ (h/2) (by positivity) _
      (separate_scales x y T b h hp hR)
    intro i hi hn
    have hnz : y i ≠ 0 := by intro hz; simp [eliminate, hz] at hi
    rcases mem_insert.mp (hy i hnz hn) with hi' | hi'
    · simp [eliminate, hi'] at hi
    · exact hi'

def adam_block_necessity_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (x : I → ℝ) (T : Submodule ℝ (I → ℝ)) (h ε : ℝ),
    0 < h → 0 < ε →
    (∀ t : ℝ, 0 < t → t < h → (fun i => (t*x i) / (|t*x i|+ε)) ∈ T) →
    ∀ d : ℝ, 0 < d → (fun i => if |x i| = d then x i / d else (0:ℝ)) ∈ T

theorem adam_block_necessity : adam_block_necessity_stmt := by
  intro I _ x T h ε hp hε hR d hd
  have ray : ∀ t : ℝ, 0 < t → t < h/ε → adamRay x x t ∈ T := by
    intro t ht hu
    have e : adamRay x x t =
        (1/t) • (fun i => (t*ε*x i)/(|t*ε*x i|+ε)) := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, adamRay, abs_mul, abs_of_pos ht, abs_of_pos hε]
      have hs : 0 < 1+t*|x i| := by positivity
      have he : 0 < t*ε*|x i|+ε := by positivity
      field_simp
      ring
    rw [e]
    exact T.smul_mem _ (hR _ (by positivity) ((lt_div_iff₀ hε).mp hu))
  have key := peel x T d hd.le ((univ.image (fun i => |x i|)).erase d)
    (notMem_erase _ _) x (h/ε) (by positivity)
    (fun i _ hn => mem_erase.mpr ⟨hn, mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩) ray
  convert T.smul_mem (1/d) key using 1
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, blockPart]
  split <;> ring

section Head

variable {D M : Type} [Fintype M]

def HeadRank (H : Type) [Fintype H] (Q K : Matrix D M ℝ) : Prop :=
  ∃ (U : Matrix D H ℝ) (X Y : Matrix H M ℝ), Q = U * X ∧ K = U * Y

def query (Q K : Matrix D M ℝ) (C : Matrix M M ℝ) := Q - K*C.transpose
def key (Q K : Matrix D M ℝ) (C : Matrix M M ℝ) := K - Q*C

def attention_closure_stmt : Prop :=
  ∀ {D M H : Type} [Fintype M] [Fintype H] (Q K : Matrix D M ℝ) (C : Matrix M M ℝ), HeadRank H Q K →
    HeadRank H (query Q K C) (key Q K C)

theorem attention_closure : attention_closure_stmt := by
  intro D M H _ _ Q K C h
  obtain ⟨U,X,Y,rfl,rfl⟩ := h
  refine ⟨U,query X Y C,key X Y C,?_,?_⟩
  · rw [query, query, Matrix.mul_sub, Matrix.mul_assoc]
  · rw [key, key, Matrix.mul_sub, Matrix.mul_assoc]

def head_inverse_stmt : Prop :=
  ∀ {D M : Type} [Fintype M] [DecidableEq M] (Q K : Matrix D M ℝ) (C X Y : Matrix M M ℝ),
    (1-C*C.transpose)*X = 1 → (1-C.transpose*C)*Y = 1 →
    (query Q K C + key Q K C * C.transpose)*X = Q ∧
    (key Q K C + query Q K C * C)*Y = K

theorem head_inverse : head_inverse_stmt := by
  intro D M _ _ Q K C X Y hX hY
  constructor
  · calc
      _ = (Q*(1-C*C.transpose))*X := by
        simp only [query, key, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one,
          Matrix.mul_assoc]
        abel
      _ = Q := by rw [Matrix.mul_assoc,hX,Matrix.mul_one]
  · calc
      _ = (K*(1-C.transpose*C))*Y := by
        simp only [query, key, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one,
          Matrix.mul_assoc]
        abel
      _ = K := by rw [Matrix.mul_assoc,hY,Matrix.mul_one]

def attention_invariance_stmt : Prop :=
  ∀ {D M H : Type} [Fintype M] [Fintype H] [DecidableEq M] (Q K : Matrix D M ℝ) (C X Y : Matrix M M ℝ),
    (1-C*C.transpose)*X = 1 → (1-C.transpose*C)*Y = 1 →
    (HeadRank H (query Q K C) (key Q K C) ↔ HeadRank H Q K)

theorem attention_invariance : attention_invariance_stmt := by
  intro D M H _ _ inst Q K C X Y hx hy
  constructor
  · rintro ⟨U,A,B,h₁,h₂⟩
    obtain ⟨u,v⟩ := head_inverse Q K C X Y hx hy
    rw [h₁,h₂] at u v
    refine ⟨U,(A+B*C.transpose)*X,(B+A*C)*Y,?_,?_⟩
    · rw [← Matrix.mul_assoc,Matrix.mul_add,← Matrix.mul_assoc,u]
    · rw [← Matrix.mul_assoc,Matrix.mul_add,← Matrix.mul_assoc,v]
  · exact attention_closure Q K C

def attention_product_stmt : Prop :=
  ∀ {D M H : Type} [Fintype M] [Fintype H] [Fintype D] (Q K : Matrix D M ℝ), HeadRank H Q K →
    ∃ (A : Matrix M H ℝ) (B : Matrix H M ℝ), Q.transpose * K = A*B

theorem attention_product : attention_product_stmt := by
  intro D M H _ _ _ Q K h
  obtain ⟨U,X,Y,_,hK⟩ := h
  exact ⟨Q.transpose * U, Y, by rw [hK, Matrix.mul_assoc]⟩

end Head

def plus_minus_step_stmt : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module ℝ E] (q k : E) (η g : ℝ),
    let q' := q - (η*g) • k
    let k' := k - (η*g) • q
    q'+k' = (1-η*g) • (q+k) ∧ q'-k' = (1+η*g) • (q-k)

theorem plus_minus_step : plus_minus_step_stmt := by
  intro E _ _ q k η g
  dsimp
  rw [sub_smul,add_smul,one_smul,one_smul,smul_add,smul_sub]
  constructor <;> abel

def sig (x : ℝ) := Real.exp x / (1 + Real.exp x)
def slope (x : ℝ) := Real.exp x / (1 + Real.exp x)^2
def smallSlope := Real.exp (-1) / (1 + Real.exp 1)^2
def score (r s : ℝ) := (r^2 - s^2)/2
def bias (r s : ℝ) := sig (score r s) - 1/2
def signal (r s y : ℝ) := sig (score r s) - y
def fac (η y : ℝ) := 1 + η*(y-1/2)
def grow (η y r s : ℝ) := 1-η*signal r s y
def drop (η y r s : ℝ) := 1+η*signal r s y

def sigmoid_deriv_stmt : Prop :=
  ∀ x : ℝ, HasDerivAt sig (slope x) x

theorem sigmoid_deriv : sigmoid_deriv_stmt := by
  intro x
  have h := (Real.hasDerivAt_exp x).div ((Real.hasDerivAt_exp x).const_add 1)
    (show (1:ℝ) + Real.exp x ≠ 0 by positivity)
  have eq : Real.exp x * (1+Real.exp x) - Real.exp x*Real.exp x = Real.exp x := by ring
  rw [eq] at h
  exact h

def sigmoid_bounds_stmt : Prop :=
  ∀ x : ℝ, 0 < sig x ∧ sig x < 1 ∧ 0 < slope x ∧ slope x ≤ 1/4 ∧
    (-1 ≤ x → x ≤ 1 → smallSlope ≤ slope x)

theorem sigmoid_bounds : sigmoid_bounds_stmt := by
  intro x
  have h : 0 < 1 + Real.exp x := by positivity
  unfold sig slope smallSlope
  refine ⟨by positivity,(div_lt_one h).mpr (by linarith),by positivity,?_,?_⟩
  · apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [sq_nonneg (Real.exp x-1)]
  · intro hi hj
    gcongr

lemma small_pos : 0 < smallSlope := by unfold smallSlope; positivity

lemma sig_MVT {x y : ℝ} (h : x < y) :
    ∃ c, (x < c ∧ c < y) ∧ sig y - sig x = slope c * (y-x) := by
  obtain ⟨c,d,e⟩ := exists_hasDerivAt_eq_slope sig slope h
    (fun z _ => (sigmoid_deriv z).continuousAt.continuousWithinAt)
    (fun z _ => sigmoid_deriv z)
  exact ⟨c,d,((eq_div_iff (by linarith : y-x ≠ 0)).mp e).symm⟩

def sigmoid_secant_stmt : Prop :=
  ∀ x y : ℝ, ∃ c, 0 < c ∧ c ≤ 1/4 ∧ sig x - sig y = c*(x-y) ∧
    (-1 ≤ x → x ≤ 1 → -1 ≤ y → y ≤ 1 → smallSlope ≤ c)

theorem sigmoid_secant : sigmoid_secant_stmt := by
  intro x y
  rcases lt_trichotomy x y with h|h|h
  · obtain ⟨c,⟨l,u⟩,e⟩ := sig_MVT h
    obtain ⟨_,_,p,q,r⟩ := sigmoid_bounds c
    exact ⟨slope c,p,q,by linarith,fun a _ _ b => r (by linarith) (by linarith)⟩
  · obtain ⟨_,_,p,q,r⟩ := sigmoid_bounds x
    exact ⟨slope x,p,q,by rw [h];ring,fun a b _ _ => r a b⟩
  · obtain ⟨c,⟨l,u⟩,e⟩ := sig_MVT h
    obtain ⟨_,_,p,q,r⟩ := sigmoid_bounds c
    exact ⟨slope c,p,q,e,fun _ a b _ => r (by linarith) (by linarith)⟩

lemma sig_zero : sig 0 = 1/2 := by norm_num [sig]

def sigmoid_mono_stmt : Prop := StrictMono sig

theorem sigmoid_mono : sigmoid_mono_stmt := by
  intro x y h
  obtain ⟨c,hc,_,he,_⟩ := sigmoid_secant y x
  exact sub_pos.mp (he.symm ▸ mul_pos hc (sub_pos.mpr h) : 0 < sig y - sig x)

def bias_limits_stmt : Prop :=
  ∀ r s : ℝ, -(s^2)/8 ≤ bias r s ∧ bias r s ≤ r^2/8 ∧
    (s^2 ≤ r^2 → 0 ≤ bias r s) ∧ (r^2 ≤ s^2 → bias r s ≤ 0)

theorem bias_limits : bias_limits_stmt := by
  intro r s
  obtain ⟨c,hc,hu,e,_⟩ := sigmoid_secant (score r s) 0
  unfold bias
  rw [← sig_zero,e]
  unfold score
  refine ⟨?_,?_,?_,?_⟩
  · nlinarith [mul_nonneg hc.le (sq_nonneg r),mul_le_mul_of_nonneg_right hu (sq_nonneg s)]
  · nlinarith [mul_nonneg hc.le (sq_nonneg s),mul_le_mul_of_nonneg_right hu (sq_nonneg r)]
  · intro h
    exact mul_nonneg hc.le (by linarith)
  · intro h
    exact mul_nonpos_of_nonneg_of_nonpos hc.le (by linarith)

def Rate (η : ℝ) : Prop := 0 < η ∧ η ≤ 1/2
def Label (y : ℝ) : Prop := 0 ≤ y ∧ y ≤ 1

def factor_bounds_stmt : Prop :=
  ∀ η y r s : ℝ, Rate η → Label y →
    -1 ≤ signal r s y ∧ signal r s y ≤ 1 ∧
    1/2 ≤ grow η y r s ∧ grow η y r s ≤ 1+η ∧
    1/2 ≤ drop η y r s ∧ drop η y r s ≤ 1+η ∧ 3/4 ≤ fac η y ∧ fac η y ≤ 5/4

theorem factor_bounds : factor_bounds_stmt := by
  intro η y r s hη hy
  obtain ⟨p,q,_⟩ := sigmoid_bounds (score r s)
  have lo : -1 ≤ signal r s y := by unfold signal; linarith [hy.2]
  have hi : signal r s y ≤ 1 := by unfold signal; linarith [hy.1]
  refine ⟨lo,hi,?_⟩
  unfold grow drop fac
  obtain ⟨a,b⟩ := hη
  obtain ⟨u,v⟩ := hy
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> nlinarith

lemma factors {η y : ℝ} (hη : Rate η) (hy : Label y) (r s : ℝ) :
    0 < grow η y r s ∧ 0 < drop η y r s ∧ 0 < fac η y := by
  obtain ⟨_,_,a,_,b,_,c,_⟩ := factor_bounds η y r s hη hy
  exact ⟨by linarith, by linarith, by linarith⟩

def diagonal_identities_stmt : Prop :=
  ∀ η y r s : ℝ,
    grow η y r s = fac η y - η * bias r s ∧
    drop η y r s = fac η (1-y) + η * bias r s ∧
    grow η y r s*r * (drop η y r s*s) = (1-η^2*signal r s y^2)*(r*s) ∧
    score (grow η y r s*r) (drop η y r s*s) =
      score r s - η*signal r s y*(r^2+s^2-η*signal r s y*score r s)

theorem diagonal_identities : diagonal_identities_stmt := by
  intro η y r s
  unfold grow drop fac bias signal score
  refine ⟨?_,?_,?_,?_⟩ <;> ring

def pair_shrinks_stmt : Prop :=
  ∀ η y r s : ℝ, Rate η → Label y → 0 ≤ r → 0 ≤ s →
    0 ≤ grow η y r s*r ∧ 0 ≤ drop η y r s*s ∧
    grow η y r s*r * (drop η y r s*s) ≤ r*s

theorem pair_shrinks : pair_shrinks_stmt := by
  intro η y r s hη hy hr hs
  obtain ⟨p,q,_⟩ := factors hη hy r s
  refine ⟨by positivity, by positivity, ?_⟩
  rw [(diagonal_identities η y r s).2.2.1, sub_mul, one_mul]
  exact sub_le_self _ (by positivity)

def Trajectory (η : ℝ) (Y R S : ℕ → ℝ) : Prop :=
  0 ≤ R 0 ∧ 0 ≤ S 0 ∧ ∀ n, Label (Y n) ∧
    R (n+1) = grow η (Y n) (R n) (S n) * R n ∧
    S (n+1) = drop η (Y n) (R n) (S n) * S n

def trajectory_bounds_stmt : Prop :=
  ∀ (η : ℝ) (Y R S : ℕ → ℝ), Rate η → Trajectory η Y R S →
    ∀ n, 0 ≤ R n ∧ 0 ≤ S n ∧ R n*S n ≤ R 0*S 0 ∧
      (R n = 0 ↔ R 0 = 0) ∧ (S n = 0 ↔ S 0 = 0)

theorem trajectory_bounds : trajectory_bounds_stmt := by
  intro η Y R S h hT n
  induction n with
  | zero => exact ⟨hT.1,hT.2.1,le_rfl,Iff.rfl,Iff.rfl⟩
  | succ n ih =>
    obtain ⟨hy,hr,hs⟩ := hT.2.2 n
    obtain ⟨p,q,m⟩ := pair_shrinks η (Y n) (R n) (S n) h hy ih.1 ih.2.1
    obtain ⟨u,v,_⟩ := factors h hy (R n) (S n)
    rw [hr,hs]
    exact ⟨p,q,m.trans ih.2.2.1,
      (mul_eq_zero.trans (or_iff_right u.ne')).trans ih.2.2.2.1,
      (mul_eq_zero.trans (or_iff_right v.ne')).trans ih.2.2.2.2⟩

def repeat_or_alternate_stmt : Prop :=
  ∀ η y : ℝ, Rate η → Label y → 1/2 < y →
    1 < (fac η y)^2 ∧ 0 < fac η y * fac η (1-y) ∧ fac η y * fac η (1-y) < 1

theorem repeat_or_alternate : repeat_or_alternate_stmt := by
  intro η y h hy hj
  have h₁ := (factors h hy 0 0).2.2
  have hl : Label (1-y) := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have h₂ := (factors h hl 0 0).2.2
  have h₃ : 0 < η*(y-1/2) := mul_pos h.1 (by linarith)
  refine ⟨?_,mul_pos h₁ h₂,?_⟩
  · unfold fac
    nlinarith
  · unfold fac
    nlinarith [sq_pos_of_pos h₃]

structure Law (I : Type) [Fintype I] where
  p : I → ℝ
  nonneg : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1

section Average
variable {I : Type} [Fintype I]

def avg (P : Law I) (X : I → ℝ) := ∑ i, P.p i * X i

lemma avg_const (P : Law I) (x : ℝ) : avg P (fun _ => x) = x := by
  rw [avg, ← sum_mul, P.total, one_mul]

lemma avg_mono {P : Law I} {X Y : I → ℝ} (h : ∀ i, X i ≤ Y i) : avg P X ≤ avg P Y :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (P.nonneg i)

lemma avg_add (P : Law I) (X Y : I → ℝ) :
    avg P (fun i => X i + Y i) = avg P X + avg P Y := by
  simp only [avg, mul_add, sum_add_distrib]

lemma avg_sub (P : Law I) (X Y : I → ℝ) :
    avg P (fun i => X i - Y i) = avg P X - avg P Y := by
  simp only [avg, mul_sub, sum_sub_distrib]

lemma avg_scale (P : Law I) (X : I → ℝ) (c : ℝ) :
    avg P (fun i => c * X i) = c * avg P X := by
  simp only [avg, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma avg_mul (P : Law I) (X : I → ℝ) (c : ℝ) :
    avg P (fun i => X i * c) = avg P X * c := by
  simp only [avg, sum_mul, mul_assoc]

lemma avg_positive {P : Law I} {X : I → ℝ} (h : ∀ i, 0 < X i) : 0 < avg P X := by
  have ex : ∃ i, 0 < P.p i := by
    by_contra! h
    have e : ∑ i, P.p i ≤ 0 := sum_nonpos (fun i _ => h i)
    linarith [P.total]
  obtain ⟨i,hi⟩ := ex
  exact sum_pos' (fun j _ => mul_nonneg (P.nonneg j) (h j).le)
    ⟨i,mem_univ _, mul_pos hi (h i)⟩

def moment (P : Law I) (X : I → ℝ) (a : ℝ) := avg P (fun i => X i ^ a)
def drift (P : Law I) (X : I → ℝ) := avg P (fun i => Real.log (X i))

lemma moment_deriv (P : Law I) (X : I → ℝ) (h : ∀ i, 0 < X i) :
    HasDerivAt (moment P X) (drift P X) 0 := by
  have D : ∀ i ∈ (univ : Finset I), HasDerivAt
      (fun t : ℝ => P.p i * X i ^ t) (P.p i * Real.log (X i)) 0 := by
    intro i _
    simp_rw [Real.rpow_def_of_pos (h i)]
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul (Real.log (X i))).exp.const_mul (P.p i))
  convert HasDerivAt.sum D using 1
  funext t
  simp only [moment,avg,sum_apply]

lemma moment_small (P : Law I) (X : I → ℝ) (h : ∀ i, 0 < X i) (hd : drift P X < 0) :
    ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), moment P X t < 1 := by
  have hz : moment P X 0 = 1 := by simp [moment,avg,P.total]
  have u := (moment_deriv P X h).tendsto_slope_zero_right.eventually_lt_const hd
  filter_upwards [self_mem_nhdsWithin, u] with t ht hq
  have hp : 0 < t := ht
  simp only [zero_add,hz,smul_eq_mul] at hq
  by_contra! hbad
  exact (not_le.mpr hq) (mul_nonneg (by positivity) (by linarith))

end Average

def small_moments_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (P : Law I) (X Y : I → ℝ),
    (∀ i, 0 < X i) → (∀ i, 0 < Y i) → drift P X < 0 → drift P Y < 0 →
    ∃ a q : ℝ, 0 < a ∧ a < 1 ∧ 0 < q ∧ q < 1 ∧
      moment P X a ≤ q ∧ moment P Y a ≤ q

theorem small_moments : small_moments_stmt := by
  intro I _ P X Y h k u v
  have e : ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < t ∧ t < 1 :=
    Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨a,⟨l,r⟩,m,n⟩ := (e.and ((moment_small P X h u).and (moment_small P Y k v))).exists
  have p : 0 < moment P X a := avg_positive fun i => Real.rpow_pos_of_pos (h i) _
  exact ⟨a,_,l,r,lt_max_of_lt_left p,max_lt m n,le_max_left _ _,le_max_right _ _⟩

lemma power_slope {x y a : ℝ} (hx : 0 < x) (h : x < y) :
    ∃ c, (x < c ∧ c < y) ∧ y^a-x^a = a * c^(a-1)*(y-x) := by
  have diff : ∀ z : ℝ, 0 < z → HasDerivAt (fun w : ℝ => w^a) (a * z^(a-1)) z := by
    intro z hz
    simpa using (hasDerivAt_id' z).rpow_const (p:=a) (Or.inl hz.ne')
  obtain ⟨z,hz,e⟩ := exists_hasDerivAt_eq_slope (fun w : ℝ => w^a)
    (fun w => a*w^(a-1)) h
    (fun u hu => (diff u (hx.trans_le hu.1)).continuousAt.continuousWithinAt)
    (fun u hu => diff u (hx.trans hu.1))
  exact ⟨z,hz,((eq_div_iff (sub_ne_zero.mpr h.ne')).mp e).symm⟩

def power_tangent_stmt : Prop :=
  ∀ a x w : ℝ, 0 < a → a ≤ 1 → 0 < x → 0 < x+w →
    (x+w)^a ≤ x^a + (a*w)*x^(a-1)

theorem power_tangent : power_tangent_stmt := by
  intro a x w ha hu hx hp
  have hm : a-1 ≤ 0 := by linarith
  rcases lt_trichotomy 0 w with h|h|h
  · obtain ⟨c,⟨l,_⟩,e⟩ := power_slope (a:=a) hx (by linarith : x < x+w)
    have v := Real.rpow_le_rpow_of_nonpos hx l.le hm
    linarith only [e,mul_le_mul_of_nonneg_left v (mul_pos ha h).le]
  · simp [← h]
  · obtain ⟨c,⟨l,u⟩,e⟩ := power_slope (a:=a) hp (by linarith : x+w < x)
    have v := Real.rpow_le_rpow_of_nonpos (hp.trans l) u.le hm
    linarith only [e,mul_le_mul_of_nonpos_left v (mul_neg_of_pos_of_neg ha h).le]

def weighted_drift_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (P : Law I) (X : I → ℝ) (a q r w : ℝ),
    0 < a → a ≤ 1 → 0 ≤ r → (∀ i, 0 < X i) → (∀ i, 0 < X i+w) →
    moment P X a ≤ q →
    avg P (fun i => ((X i+w)*r)^a / moment P X (a-1)) ≤
      q*(r^a / moment P X (a-1)) + a*w*r^a

theorem weighted_drift : weighted_drift_stmt := by
  intro I _ P X a q r w ha hu hr hx hp hm
  have hb : 0 < moment P X (a-1) := avg_positive fun i => Real.rpow_pos_of_pos (hx i) _
  have hz : 0 ≤ r^a := Real.rpow_nonneg hr _
  calc
    _ ≤ avg P (fun i => (X i^a+(a*w)*X i^(a-1)) * (r^a / moment P X (a-1))) := by
      apply avg_mono
      intro i
      rw [Real.mul_rpow (hp i).le hr,mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (power_tangent a (X i) w ha hu (hx i) (hp i))
        (div_nonneg hz hb.le)
    _ = (moment P X a + (a*w)*moment P X (a-1)) * (r^a / moment P X (a-1)) := by
      rw [avg_mul,avg_add,avg_scale]
      rfl
    _ ≤ (q + (a*w)*moment P X (a-1)) * (r^a / moment P X (a-1)) :=
      mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hz hb.le)
    _ = _ := by field_simp

def stabilizing_bias_stmt : Prop :=
  ∀ r s a : ℝ, 0 ≤ r → 0 ≤ s → 0 < a → 0 ≤ bias r s * (r^a-s^a)

theorem stabilizing_bias : stabilizing_bias_stmt := by
  intro r s a hr hs ha
  obtain ⟨_,_,pos,neg⟩ := bias_limits r s
  rcases le_total s r with h|h
  · exact mul_nonneg (pos (by gcongr)) (sub_nonneg.mpr (Real.rpow_le_rpow hs h ha.le))
  · exact mul_nonneg_of_nonpos_of_nonpos (neg (by gcongr))
      (sub_nonpos.mpr (Real.rpow_le_rpow hr h ha.le))

def lift {I : Type} (η : ℝ) (Y : I → ℝ) := fun i => fac η (Y i)
def sink {I : Type} (η : ℝ) (Y : I → ℝ) := fun i => fac η (1-Y i)

def potential {I : Type} [Fintype I] (P : Law I) (Y : I → ℝ) (η a r s : ℝ) :=
  r^a / moment P (lift η Y) (a-1) + s^a / moment P (sink η Y) (a-1)

lemma minus_label {y : ℝ} (h : Label y) : Label (1-y) :=
  ⟨by linarith [h.2], by linarith [h.1]⟩

def global_contraction_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (P : Law I) (Y : I → ℝ) (η : ℝ), Rate η →
    (∀ i, Label (Y i)) → drift P (lift η Y) < 0 → drift P (sink η Y) < 0 →
    ∃ a q : ℝ, 0 < a ∧ a < 1 ∧ 0 < q ∧ q < 1 ∧ ∀ r s : ℝ, 0 ≤ r → 0 ≤ s →
      avg P (fun i => potential P Y η a (grow η (Y i) r s*r) (drop η (Y i) r s*s))
        ≤ q * potential P Y η a r s

theorem global_contraction : global_contraction_stmt := by
  intro I _ P Y η hη hy hp hm
  have pos : ∀ i, 0 < lift η Y i := fun i => (factors hη (hy i) 0 0).2.2
  have neg : ∀ i, 0 < sink η Y i := fun i => (factors hη (minus_label (hy i)) 0 0).2.2
  obtain ⟨a,q,ha,hu,hq,hv,hl,hs⟩ := small_moments P _ _ pos neg hp hm
  refine ⟨a,q,ha,hu,hq,hv,?_⟩
  intro r s hr ht
  have u : ∀ i, grow η (Y i) r s = lift η Y i + -(η*bias r s) :=
    fun i => (diagonal_identities η (Y i) r s).1
  have v : ∀ i, drop η (Y i) r s = sink η Y i + η*bias r s :=
    fun i => (diagonal_identities η (Y i) r s).2.1
  have j := weighted_drift P _ a q r (-(η*bias r s)) ha hu.le hr pos
    (fun i => by rw [← u]; exact (factors hη (hy i) r s).1) hl
  have k := weighted_drift P _ a q s (η*bias r s) ha hu.le ht neg
    (fun i => by rw [← v]; exact (factors hη (hy i) r s).2.1) hs
  simp only [potential,avg_add,u,v]
  linarith only [j,k,mul_nonneg (mul_pos ha hη.1).le (stabilizing_bias r s a hr ht ha)]

abbrev Pair := ℝ × ℝ

def valid (x : Pair) := 0 ≤ x.1 ∧ 0 ≤ x.2

def move (η y : ℝ) (x : Pair) : Pair :=
  (grow η y x.1 x.2*x.1, drop η y x.1 x.2*x.2)

def forecast {I : Type} [Fintype I] (P : Law I) (Y : I → ℝ) (η : ℝ)
    (V : Pair → ℝ) : ℕ → Pair → ℝ
  | 0, x => V x
  | n+1, x => avg P (fun i => forecast P Y η V n (move η (Y i) x))

lemma validity {η y : ℝ} {x : Pair} (h : Rate η) (k : Label y) (v : valid x) :
    valid (move η y x) := by
  obtain ⟨p,q,_⟩ := pair_shrinks η y x.1 x.2 h k v.1 v.2
  exact ⟨p,q⟩

def forecast_le_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (P : Law I) (Y : I → ℝ) (η q : ℝ) (V W : Pair → ℝ),
    Rate η → (∀ i, Label (Y i)) → 0 ≤ q → (∀ x, valid x → W x ≤ V x) →
    (∀ x, valid x → avg P (fun i => V (move η (Y i) x)) ≤ q * V x) →
    ∀ (n : ℕ) (x : Pair), valid x → forecast P Y η W n x ≤ q^n * V x

theorem forecast_le : forecast_le_stmt := by
  intro I _ P Y η q V W hη hy hq hw hv n
  induction n with
  | zero =>
    intro x hx
    simpa [forecast] using hw x hx
  | succ n ih =>
    intro x hx
    rw [forecast]
    calc
      _ ≤ avg P (fun i => q^n * V (move η (Y i) x)) :=
        avg_mono (fun i => ih _ (validity hη (hy i) hx))
      _ ≤ _ := by
        rw [avg_scale, pow_succ,mul_assoc]
        exact mul_le_mul_of_nonneg_left (hv x hx) (by positivity)

def stable_tail_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (P : Law I) (Y : I → ℝ) (η : ℝ), Rate η →
    (∀ i, Label (Y i)) → drift P (lift η Y) < 0 → drift P (sink η Y) < 0 →
    ∃ (a q b : ℝ) (V : Pair → ℝ), 0 < a ∧ a < 1 ∧ 0 < q ∧ q < 1 ∧ 0 < b ∧
      (∀ x, valid x → max x.1 x.2 ^ a ≤ b*V x) ∧
      ∀ (n : ℕ) (x : Pair) (t : ℝ), valid x → 0 < t →
        t^a * forecast P Y η (fun z => if t ≤ max z.1 z.2 then 1 else 0) n x
          ≤ q^n * (b * V x)

theorem stable_tail : stable_tail_stmt := by
  intro I _ P Y η hη hy hp hm
  obtain ⟨a,q,ha,hu,hq,hv,hc⟩ := global_contraction P Y η hη hy hp hm
  let B := moment P (lift η Y) (a-1)
  let C := moment P (sink η Y) (a-1)
  let V : Pair → ℝ := fun x => potential P Y η a x.1 x.2
  have bp : 0 < B := avg_positive fun i =>
    Real.rpow_pos_of_pos (factors hη (hy i) 0 0).2.2 _
  have cp : 0 < C := avg_positive fun i =>
    Real.rpow_pos_of_pos (factors hη (minus_label (hy i)) 0 0).2.2 _
  let b := max B C
  have hb : 0 < b := lt_max_of_lt_left bp
  have key : ∀ x, valid x → max x.1 x.2 ^ a ≤ b*V x := by
    intro x hx
    have rx := Real.rpow_nonneg hx.1 a
    have sx := Real.rpow_nonneg hx.2 a
    change _ ≤ b * (x.1^a / B + x.2^a / C)
    rw [mul_add]
    have l : x.1^a ≤ b*(x.1^a/B) := by
      rw [← mul_div_assoc,le_div_iff₀ bp]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left (le_max_left B C) rx
    have r : x.2^a ≤ b*(x.2^a/C) := by
      rw [← mul_div_assoc,le_div_iff₀ cp]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left (le_max_right B C) sx
    rcases le_total x.1 x.2 with h|h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  refine ⟨a,q,b,V,ha,hu,hq,hv,hb,key,?_⟩
  intro n x t hx ht
  let W : Pair → ℝ := fun z => if t ≤ max z.1 z.2 then 1 else 0
  have tp : 0 < t^a := Real.rpow_pos_of_pos ht _
  have cmp : ∀ z, valid z → W z ≤ (b/t^a)*V z := by
    intro z hz
    rw [div_mul_eq_mul_div,le_div_iff₀ tp]
    apply le_trans _ (key z hz)
    unfold W
    split
    next h => rw [one_mul]; exact Real.rpow_le_rpow ht.le h ha.le
    next => rw [zero_mul]; exact Real.rpow_nonneg (le_max_of_le_left hz.1) _
  have step : ∀ z, valid z → avg P (fun i => (b/t^a)*V (move η (Y i) z)) ≤ q*((b/t^a)*V z) := by
    intro z hz
    rw [avg_scale,mul_left_comm q]
    exact mul_le_mul_of_nonneg_left (hc z.1 z.2 hz.1 hz.2) (by positivity)
  have e := forecast_le P Y η q _ W hη hy hq.le cmp step n x hx
  apply (mul_le_mul_of_nonneg_left e tp.le).trans
  field_simp
  exact le_rfl

def variance {I : Type} [Fintype I] (P : Law I) (Y : I → ℝ) :=
  avg P (fun i => (Y i - avg P Y)^2)

def variance_decomposition_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (P : Law I) (Y : I → ℝ) (x : ℝ),
    avg P (fun i => (x-Y i)^2) = variance P Y + (x-avg P Y)^2

theorem variance_decomposition : variance_decomposition_stmt := by
  intro I _ P Y x
  have key : avg P (fun i => (x-Y i)^2) =
      avg P (fun i => (Y i-avg P Y)^2 + ((x-avg P Y)^2 - (2*(x-avg P Y))*(Y i-avg P Y))) := by
    apply congrArg (avg P)
    funext i
    ring
  rw [key,avg_add,avg_sub,avg_const,avg_scale,avg_sub,avg_const]
  unfold variance
  ring

def product_decay_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (P : Law I) (Y : I → ℝ) (η : ℝ),
    Rate η → (∀ i, Label (Y i)) → 0 < variance P Y →
    ∃ q : ℝ, q = 1-η^2*variance P Y ∧ 0 ≤ q ∧ q < 1 ∧ ∀ (n : ℕ) (x : Pair),
      valid x → forecast P Y η (fun z => z.1*z.2) n x ≤ q^n * (x.1*x.2)

theorem product_decay : product_decay_stmt := by
  intro I _ P Y η hη hy hv
  have hsq : variance P Y ≤ 1 := by
    have hd : avg P (fun i => (0-Y i)^2) ≤ avg P (fun _ => 1) :=
      avg_mono fun i => by nlinarith [(hy i).1,(hy i).2]
    rw [variance_decomposition,avg_const] at hd
    nlinarith
  let q := 1-η^2*variance P Y
  have hq : 0 ≤ q := by
    have u : η^2 ≤ 1 := by nlinarith [hη.1,hη.2]
    unfold q
    nlinarith
  refine ⟨q,rfl,hq,sub_lt_self _ (mul_pos (sq_pos_of_pos hη.1) hv),?_⟩
  apply forecast_le P Y η q (fun x => x.1*x.2) _ hη hy hq (fun _ _ => le_rfl)
  intro x hx
  simp only [move,fun i => (diagonal_identities η (Y i) x.1 x.2).2.2.1]
  unfold signal
  rw [avg_mul,avg_sub,avg_const,avg_scale,variance_decomposition]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg hx.1 hx.2)
  unfold q
  nlinarith [mul_nonneg (sq_nonneg η) (sq_nonneg (sig (score x.1 x.2)-avg P Y))]

def active_retention_stmt : Prop :=
  ∀ (η L : ℝ) (Y R S : ℕ → ℝ), Rate η → Trajectory η Y R S →
    0 < L → (∀ i, sig (L^2/2) ≤ Y i) →
    ∀ n, min (R 0) ((1-η)*L) ≤ R n

theorem active_retention : active_retention_stmt := by
  intro η L Y R S hη hT hL hy n
  induction n with
  | zero => exact min_le_left _ _
  | succ n ih =>
    obtain ⟨hl,he,_⟩ := hT.2.2 n
    obtain ⟨hr,_,_⟩ := trajectory_bounds η Y R S hη hT n
    rw [he]
    rcases le_total (R n) L with hu | hu
    · have h : score (R n) (S n) ≤ L^2/2 := by unfold score; nlinarith
      have k : signal (R n) (S n) (Y n) ≤ 0 :=
        sub_nonpos.mpr ((StrictMono.monotone sigmoid_mono h).trans (hy n))
      have e : 1 ≤ grow η (Y n) (R n) (S n) := by
        unfold grow
        linarith only [mul_nonpos_of_nonneg_of_nonpos hη.1.le k]
      exact ih.trans (le_mul_of_one_le_left hr e)
    · apply (min_le_right _ _).trans
      have hs := (factor_bounds η (Y n) (R n) (S n) hη hl).2.1
      apply mul_le_mul _ hu hL.le (factors hη hl _ _).1.le
      unfold grow
      nlinarith [hη.1]

def hardDrift (η p : ℝ) :=
  p*Real.log (1+η/2) + (1-p)*Real.log (1-η/2)

def critical (η : ℝ) :=
  -Real.log (1-η/2)/(Real.log (1+η/2)-Real.log (1-η/2))

def hard_threshold_stmt : Prop :=
  ∀ η : ℝ, Rate η →
    1/2 < critical η ∧ critical η < 1 ∧ hardDrift η (critical η) = 0 ∧
    ∀ p : ℝ, (hardDrift η p < 0 ↔ p < critical η) ∧
      (0 < hardDrift η p ↔ critical η < p)

theorem hard_threshold : hard_threshold_stmt := by
  intro η h
  obtain ⟨a,b⟩ := h
  have p : 0 < 1-η/2 := by linarith
  have q : 0 < 1+η/2 := by linarith
  have l : Real.log (1-η/2) < 0 := Real.log_neg p (by linarith)
  have r : 0 < Real.log (1+η/2) := Real.log_pos (by linarith)
  have k : 0 < Real.log (1+η/2) - Real.log (1-η/2) := by linarith
  have m := Real.log_neg (mul_pos p q) (by nlinarith)
  rw [Real.log_mul p.ne' q.ne'] at m
  unfold critical hardDrift
  refine ⟨(lt_div_iff₀ k).mpr (by linarith), (div_lt_iff₀ k).mpr (by linarith),?_,?_⟩
  · linarith only [div_mul_cancel₀ (-Real.log (1-η/2)) k.ne']
  · intro t
    rw [lt_div_iff₀ k, div_lt_iff₀ k]
    constructor <;> constructor <;> intro h <;> linarith

def mean_loss_trap_stmt : Prop :=
  ∀ η : ℝ, Rate η →
    ∃ p : ℝ, 1/2 < p ∧ p < 1 ∧ hardDrift η p < 0 ∧ hardDrift η (1-p) < 0 ∧
      1 < fac η p ∧ ∀ z : ℝ,
      p*(Real.log (1+Real.exp z)-z)+(1-p)*Real.log (1+Real.exp z) =
        Real.log (1+Real.exp z)-p*z

theorem mean_loss_trap : mean_loss_trap_stmt := by
  intro η h
  obtain ⟨p,q,_,e⟩ := hard_threshold η h
  let y := (1/2+critical η)/2
  have lower : 1/2 < y := by unfold y; linarith
  have upper : y < critical η := by unfold y; linarith
  exact ⟨y,lower,upper.trans q,(e y).1.mpr upper,(e _).1.mpr (by linarith),
    by unfold fac; nlinarith [h.1],fun z => by ring⟩

lemma avg_lt {I : Type} [Fintype I] {P : Law I} {X Y : I → ℝ}
    (h : ∀ i, X i ≤ Y i) (k : ∃ i, 0 < P.p i ∧ X i < Y i) : avg P X < avg P Y := by
  obtain ⟨i,hi,u⟩ := k
  exact sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (h j) (P.nonneg j))
    ⟨i,mem_univ i,mul_lt_mul_of_pos_left u hi⟩

def log_tangent_stmt : Prop :=
  ∀ x y : ℝ, 0 < x → 0 < y →
    Real.log x - Real.log y ≤ (x-y)/y ∧
    (x ≠ y → Real.log x - Real.log y < (x-y)/y)

theorem log_tangent : log_tangent_stmt := by
  intro x y hx hy
  rw [← Real.log_div hx.ne' hy.ne',sub_div, div_self hy.ne']
  exact ⟨Real.log_le_sub_one_of_pos (div_pos hx hy),
    fun h => Real.log_lt_sub_one_of_pos (div_pos hx hy) (fun e => h ((div_eq_one_iff_eq hy.ne').mp e))⟩

def batch_smoothing_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (P : Law I) (X : I → ℝ),
    (∀ i, 0 < X i) → (∃ i, 0 < P.p i ∧ X i ≠ avg P X) →
    drift P X < Real.log (avg P X)

theorem batch_smoothing : batch_smoothing_stmt := by
  intro I _ P X h k
  obtain ⟨i,p,q⟩ := k
  have v := avg_positive (P:=P) h
  have w : avg P (fun j => Real.log (X j) - Real.log (avg P X)) <
      avg P (fun j => (X j-avg P X)*(avg P X)⁻¹) := by
    apply avg_lt
    · intro j
      rw [← div_eq_mul_inv]
      exact (log_tangent _ _ (h j) v).1
    · exact ⟨i,p,by rw [← div_eq_mul_inv]; exact (log_tangent _ _ (h i) v).2 q⟩
  rw [avg_sub,avg_const,avg_mul,avg_sub,avg_const,sub_self,zero_mul] at w
  exact sub_neg.mp w

def second_moment_strict_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (P : Law I) (X : I → ℝ),
    (∀ i, 0 < X i) → (∃ i, 0 < P.p i ∧ X i ≠ 1) →
    0 ≤ drift P X → 1 < avg P (fun i => X i ^ 2)

theorem second_moment_strict : second_moment_strict_stmt := by
  intro I _ P X h k hd
  obtain ⟨i,p,q⟩ := k
  have w : avg P (fun j => 2*Real.log (X j)) < avg P (fun j => X j^2-1) := by
    apply avg_lt
    · intro j
      have b := Real.log_le_sub_one_of_pos (h j)
      nlinarith [sq_nonneg (X j-1)]
    · refine ⟨i,p,?_⟩
      nlinarith [Real.log_le_sub_one_of_pos (h i),sq_pos_of_ne_zero (sub_ne_zero.mpr q)]
  rw [avg_scale,avg_sub,avg_const] at w
  unfold drift at hd
  linarith

def bias_floor_stmt : Prop :=
  ∀ r s : ℝ, smallSlope/2 * min (r^2) 1 - s^2/8 ≤ bias r s

theorem bias_floor : bias_floor_stmt := by
  intro r s
  let x := min (r^2) 1 / 2
  have hx : 0 ≤ x := by unfold x; positivity
  have hu : x ≤ 1 := by unfold x; linarith [min_le_right (r^2) (1:ℝ)]
  have ht : x ≤ r^2/2 := by unfold x; gcongr; exact min_le_left _ _
  obtain ⟨c,_,_,e,l⟩ := sigmoid_secant x 0
  have hl := l (by linarith) hu (by norm_num) (by norm_num)
  have hsig : sig x ≤ sig (r^2/2) := StrictMono.monotone sigmoid_mono ht
  obtain ⟨b,_,hb,w,_⟩ := sigmoid_secant (r^2/2) (score r s)
  unfold bias
  rw [sig_zero] at e
  unfold score at w ⊢
  have h := mul_le_mul_of_nonneg_right hl hx
  unfold x at *
  linarith only [w,hsig,e,h,mul_le_mul_of_nonneg_right hb (sq_nonneg s)]

def defect (η y r s : ℝ) := Real.log (fac η y) - Real.log (grow η y r s)
def speed (η : ℝ) := η*smallSlope/4

def log_defect_stmt : Prop :=
  ∀ η y r s : ℝ, Rate η → Label y →
    speed η * min (r^2) 1 - s^2 ≤ defect η y r s ∧
    defect η y r s ≤ min (r^2) 1

theorem log_defect : log_defect_stmt := by
  intro η y r s hη hy
  obtain ⟨_,_,lg,_,_,_,lf,hf⟩ := factor_bounds η y r s hη hy
  obtain ⟨g,_,f⟩ := factors hη hy r s
  have h := (diagonal_identities η y r s).1
  have m : 0 ≤ min (r^2) 1 := by positivity
  have e : fac η y - grow η y r s = η * bias r s := by linarith
  have a := hη.1
  have b := hη.2
  unfold defect
  constructor
  · have bound := (log_tangent _ _ g f).1
    have w : (speed η*min (r^2) 1 - s^2) ≤ (fac η y - grow η y r s) / fac η y := by
      rw [le_div_iff₀ f,e]
      unfold speed
      have q := mul_le_mul_of_nonneg_left (bias_floor r s) a.le
      have u := mul_le_mul_of_nonneg_right hf (show 0 ≤ η * smallSlope * min (r^2) 1 from
        mul_nonneg (mul_pos a small_pos).le m)
      linarith only [q,u,mul_le_mul_of_nonneg_right lf (sq_nonneg s),
        mul_le_mul_of_nonneg_right b (sq_nonneg s),
        mul_nonneg (mul_pos a small_pos).le m,sq_nonneg s]
    rw [sub_div] at bound w
    linarith only [bound,w]
  · apply (log_tangent _ _ f g).1.trans
    rw [div_le_iff₀ g,e]
    apply le_trans _ (mul_le_mul_of_nonneg_left lg m)
    have v : bias r s ≤ min (r^2) 1 := by
      apply le_min
      · linarith [(bias_limits r s).2.1,sq_nonneg r]
      · unfold bias
        linarith [(sigmoid_bounds (score r s)).2.1]
    exact (mul_le_mul_of_nonneg_left v a.le).trans (by rw [mul_comm]; gcongr)

def walk (η : ℝ) (Y : ℕ → ℝ) (n : ℕ) := ∑ j ∈ range n, Real.log (fac η (Y j))
def cost (η : ℝ) (Y R S : ℕ → ℝ) (n : ℕ) :=
  ∑ j ∈ range n, defect η (Y j) (R j) (S j)

def path_defect_stmt : Prop :=
  ∀ (η : ℝ) (Y R S : ℕ → ℝ), Rate η → Trajectory η Y R S → 0 < R 0 →
    ∀ n, Real.log (R n) = Real.log (R 0) + walk η Y n - cost η Y R S n ∧
      speed η * (∑ i ∈ range n, min (R i ^ 2) 1) - ∑ i ∈ range n, S i ^ 2 ≤ cost η Y R S n ∧
      cost η Y R S n ≤ ∑ i ∈ range n, min (R i ^ 2) 1

theorem path_defect : path_defect_stmt := by
  intro η Y R S hη hT hp n
  refine ⟨?_,?_,?_⟩
  · induction n with
    | zero => simp [walk,cost]
    | succ n ih =>
      obtain ⟨hy,hr,_⟩ := hT.2.2 n
      have hrp := (factors hη hy (R n) (S n)).1
      have hn := mt (trajectory_bounds η Y R S hη hT n).2.2.2.1.mp hp.ne'
      rw [hr,Real.log_mul hrp.ne' hn,ih]
      unfold walk cost
      rw [sum_range_succ,sum_range_succ (fun j => defect η (Y j) (R j) (S j))]
      unfold defect
      ring
  · rw [mul_sum,← sum_sub_distrib]
    exact sum_le_sum fun j _ => (log_defect η _ _ _ hη (hT.2.2 j).1).1
  · exact sum_le_sum fun j _ => (log_defect η _ _ _ hη (hT.2.2 j).1).2

def large_step_stmt : Prop :=
  ∀ η y r s : ℝ, Rate η → Label y → 0 ≤ s → 0 ≤ r →
    (grow η y r s * r)^2 ≤ r^2 + 4*r*s + 6

theorem large_step : large_step_stmt := by
  intro η y r s h hy hs hr
  have a := h.1
  have b := h.2
  have g := (factors h hy r s).1
  have u := (factor_bounds η y r s h hy).2.2.2.1
  have v : grow η y r s ≤ 3/2 := by linarith
  rcases le_total r (2*s) with m | m
  · have e : (grow η y r s * r)^2 ≤ (3/2 * r)^2 := by gcongr
    nlinarith [mul_le_mul_of_nonneg_left m hr,mul_nonneg hr hs]
  have hz : r^2/4 ≤ score r s := by unfold score; nlinarith
  have he := Real.add_one_le_exp (score r s)
  have hd : 0 < 1+Real.exp (score r s) := by positivity
  have hi : r^2*(1-sig (score r s)) ≤ 4 := by
    unfold sig
    rw [one_sub_div hd.ne',← mul_div_assoc,div_le_iff₀ hd]
    nlinarith
  have k : (grow η y r s - 1) * r^2 ≤ 2 := by
    have e : grow η y r s - 1 ≤ η*(1-sig (score r s)) := by
      unfold grow signal
      nlinarith [hy.2]
    linarith only [mul_le_mul_of_nonneg_left hi a.le, b, mul_le_mul_of_nonneg_right e (sq_nonneg r)]
  have w := mul_le_mul_of_nonneg_right k (by positivity : 0 ≤ grow η y r s + 1)
  linarith only [w,v,mul_nonneg hr hs]

def inverse_step_stmt : Prop :=
  ∀ η y r s : ℝ, Rate η → Label y → 0 < r →
    1 / (grow η y r s*r)^2 ≤ (1 / fac η y^2)*(1/r^2) + 4

theorem inverse_step : inverse_step_stmt := by
  intro η y r s h hy hr
  obtain ⟨_,_,a,b,_,_,u,v⟩ := factor_bounds η y r s h hy
  obtain ⟨g,_,p⟩ := factors h hy r s
  have e : fac η y - grow η y r s ≤ r^2/16 := by
    rw [(diagonal_identities η y r s).1]
    nlinarith [mul_le_mul_of_nonneg_left (bias_limits r s).2.1 h.1.le,
      mul_le_mul_of_nonneg_right h.2 (sq_nonneg r)]
  have w : (fac η y)^2 - (grow η y r s)^2 ≤ r^2 * (3/16) := by
    have k : fac η y + grow η y r s ≤ 3 := by linarith [h.2]
    linarith only [mul_le_mul_of_nonneg_right e (add_pos p g).le,
      mul_le_mul_of_nonneg_left k (sq_nonneg r)]
  have lo : (1/2:ℝ)^2 * (3/4:ℝ)^2 ≤ grow η y r s^2 * fac η y^2 := by gcongr
  field_simp
  linarith only [w, mul_le_mul_of_nonneg_left lo (sq_nonneg r),sq_nonneg r]

lemma positive_path {η : ℝ} {Y R S : ℕ → ℝ} (hη : Rate η)
    (hT : Trajectory η Y R S) (hp : 0 < R 0) (n : ℕ) : 0 < R n := by
  obtain ⟨hr,_,_,h,_⟩ := trajectory_bounds η Y R S hη hT n
  exact hr.lt_of_ne (Ne.symm (mt h.mp hp.ne'))

def path_envelope_stmt : Prop :=
  ∀ (η : ℝ) (Y R S : ℕ → ℝ), Rate η → Trajectory η Y R S → 0 < R 0 →
    ∀ n, R n^2 ≤ R 0^2 + n*(4*R 0*S 0 + 6) ∧
      ∀ M : ℝ, (∀ k ≤ n, walk η Y k ≤ M) →
        (1 / R n^2)*Real.exp (2*walk η Y n) ≤ (1/R 0^2 + 4*n)*Real.exp (2*M)

theorem path_envelope : path_envelope_stmt := by
  intro η Y R S hη hT hr n
  induction n with
  | zero =>
    refine ⟨by simp,?_⟩
    intro M h
    simp only [Nat.cast_zero,mul_zero,add_zero]
    gcongr
    exact h 0 le_rfl
  | succ n ih =>
    obtain ⟨hy,he,_⟩ := hT.2.2 n
    obtain ⟨hp,hs,hm,_⟩ := trajectory_bounds η Y R S hη hT n
    have pr := positive_path hη hT hr n
    have f := (factors hη hy (R n) (S n)).2.2
    rw [he]
    push_cast
    constructor
    · linarith [ih.1, large_step η _ _ _ hη hy hs hp]
    intro M hM
    have low := ih.2 M (fun k hk => hM k (by omega))
    have high : Real.exp (2*walk η Y (n+1)) ≤ Real.exp (2*M) := by gcongr; exact hM _ le_rfl
    have e : Real.exp (2*walk η Y (n+1)) / fac η (Y n)^2 = Real.exp (2*walk η Y n) := by
      rw [div_eq_iff (by positivity),walk,sum_range_succ,mul_add,Real.exp_add]
      have hv := Real.log_pow (fac η (Y n)) 2
      rw [Nat.cast_ofNat] at hv
      rw [← hv, Real.exp_log (pow_pos f 2)]
      rfl
    have k := mul_le_mul_of_nonneg_right (inverse_step η (Y n) _ (S n) hη hy pr)
      (Real.exp_pos (2*walk η Y (n+1))).le
    apply k.trans
    rw [add_mul, mul_right_comm, one_div, inv_mul_eq_div, e]
    linarith only [low,high]

def Radial (η y r : ℝ) := grow η y r 0 * r

def radial_bounds_stmt : Prop :=
  ∀ η y r ρ : ℝ, Rate η → Label y → 0 < r → r < ρ →
    0 < Radial η y r ∧ Radial η y r ≤ (1+η)*ρ ∧
    0 ≤ defect η y r 0 ∧ defect η y r 0 ≤ r^2 ∧
    Real.log (Radial η y r) = Real.log r + Real.log (fac η y) - defect η y r 0

theorem radial_bounds : radial_bounds_stmt := by
  intro η y r ρ h hy hr hl
  obtain ⟨g,_,f⟩ := factors h hy r 0
  have u := (factor_bounds η y r 0 h hy).2.2.2.1
  have v : grow η y r 0 ≤ fac η y := by
    rw [(diagonal_identities η y r 0).1]
    exact sub_le_self _ (mul_nonneg h.1.le ((bias_limits _ _).2.2.1 (by nlinarith)))
  unfold Radial
  refine ⟨mul_pos g hr, mul_le_mul u hl.le hr.le (by linarith [h.1]), ?_,
    (log_defect η _ _ _ h hy).2.trans (min_le_left _ _), ?_⟩
  · exact sub_nonneg.mpr (Real.log_le_log g v)
  · rw [Real.log_mul g.ne' hr.ne']
    unfold defect
    ring

def radial_order_stmt : Prop :=
  ∀ η y x z : ℝ, Rate η → Label y → 0 ≤ x → x < z → z ≤ 1 →
    Radial η y x < Radial η y z

theorem radial_order : radial_order_stmt := by
  intro η y x z h hy hx hu hz
  obtain ⟨c,hc,he,e,_⟩ := sigmoid_secant (score z 0) (score x 0)
  have hg := (factor_bounds η y z 0 h hy).2.2.1
  have k : 0 ≤ z^2-x^2 := by nlinarith
  have w : sig (score z 0) - sig (score x 0) ≤ (z-x)/4 := by
    unfold score at *
    nlinarith [mul_le_mul_of_nonneg_right he k,mul_le_mul_of_nonneg_left
      (by linarith : z+x ≤ 2) (sub_nonneg.mpr hu.le)]
  have l : grow η y x 0 - grow η y z 0 ≤ (z-x)/8 := by
    unfold grow signal
    linarith only [mul_le_mul_of_nonneg_left w h.1.le,
      mul_le_mul_of_nonneg_right h.2 (sub_nonneg.mpr hu.le)]
  unfold Radial
  nlinarith [mul_le_mul_of_nonneg_right l hx,
    mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr hu.le),
    mul_le_mul_of_nonneg_right (hx.trans hu.le) (sub_nonneg.mpr hu.le)]

def local_gain_stmt : Prop :=
  ∀ η y r s : ℝ, Rate η → Label y →
    (fac η y)^2-r^2/4 ≤ (grow η y r s)^2

theorem local_gain : local_gain_stmt := by
  intro η y r s h hy
  obtain ⟨_,_,_,u,_,_,_,v⟩ := factor_bounds η y r s h hy
  obtain ⟨g,_,p⟩ := factors h hy r s
  have e : fac η y - grow η y r s ≤ r^2/16 := by
    rw [(diagonal_identities η y r s).1]
    linarith only [mul_le_mul_of_nonneg_left (bias_limits r s).2.1 h.1.le,
      mul_le_mul_of_nonneg_right h.2 (sq_nonneg r)]
  have k : fac η y + grow η y r s ≤ 4 := by linarith [h.2]
  linarith only [mul_le_mul_of_nonneg_right e (add_pos p g).le,
    mul_le_mul_of_nonneg_left k (sq_nonneg r)]

def square_growth_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (P : Law I) (Y : I → ℝ) (η c r s : ℝ), Rate η →
    (∀ i, Label (Y i)) → 1+2*c ≤ avg P (fun i => (lift η Y i)^2) →
    r^2 ≤ 4*c → (1+c)*r^2 ≤ avg P (fun i => (grow η (Y i) r s * r)^2)

theorem square_growth : square_growth_stmt := by
  intro I _ P Y η c r s h hy hc hr
  have k : avg P (fun i => (lift η Y i)^2-r^2/4) ≤
      avg P (fun i => (grow η (Y i) r s)^2) := avg_mono fun i => local_gain _ _ _ _ h (hy i)
  rw [avg_sub,avg_const] at k
  simp only [mul_pow,avg_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg r)

section Stopping
variable {I : Type} [Fintype I]

def stopped (P : Law I) (Y : I → ℝ) (η ρ : ℝ)
    (toll endPay : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, r => endPay r
  | n+1, r => if r < ρ then toll r + avg P (fun i =>
      stopped P Y η ρ toll endPay n (Radial η (Y i) r)) else endPay r

def age (P : Law I) (Y : I → ℝ) (η ρ : ℝ) :=
  stopped P Y η ρ (fun _ => 1) (fun _ => 0)

def energyCost (P : Law I) (Y : I → ℝ) (η ρ : ℝ) :=
  stopped P Y η ρ (fun r => r^2) (fun _ => 0)

def passage (P : Law I) (Y : I → ℝ) (η ρ : ℝ) :=
  stopped P Y η ρ (fun _ => 0) (fun r => if r < ρ then 0 else 1)

lemma passage_one {P : Law I} {Y : I → ℝ} {η ρ r : ℝ} (n : ℕ) (h : ρ ≤ r) :
    passage P Y η ρ n r = 1 := by
  cases n <;> simp [passage,stopped,not_lt.mpr h]

lemma passage_succ {P : Law I} {Y : I → ℝ} {η ρ r : ℝ} (n : ℕ) (h : r < ρ) :
    passage P Y η ρ (n+1) r =
      avg P (fun i => passage P Y η ρ n (Radial η (Y i) r)) := by
  simp [passage,stopped,h]

lemma avg_lower {P : Law I} {X : I → ℝ} {b : ℝ} (h : ∀ i, b ≤ X i) : b ≤ avg P X :=
  (avg_const P b) ▸ (avg_mono (P:=P) (X:=fun _ => b) h)

lemma avg_upper {P : Law I} {X : I → ℝ} {b : ℝ} (h : ∀ i, X i ≤ b) : avg P X ≤ b :=
  (avg_mono (P:=P) (Y:=fun _ => b) h).trans (avg_const P b).le

lemma cap {η ρ : ℝ} (h : Rate η) (p : 0 < ρ) : ρ ≤ (1+η)*ρ := by
  nlinarith [h.1]

end Stopping

def passage_range_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (P : Law I) (Y : I → ℝ) (η ρ : ℝ) (n : ℕ) (r : ℝ),
    0 ≤ passage P Y η ρ n r ∧ passage P Y η ρ n r ≤ 1

theorem passage_range : passage_range_stmt := by
  intro I _ P Y η ρ n
  induction n with
  | zero =>
    intro r
    simp only [passage,stopped]
    split <;> norm_num
  | succ n ih =>
    intro r
    by_cases h : r < ρ
    · rw [passage_succ n h]
      exact ⟨avg_lower fun _ => (ih _).1, avg_upper fun _ => (ih _).2⟩
    · rw [passage_one _ (not_lt.mp h)]
      norm_num

def passage_order_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (P : Law I) (Y : I → ℝ) (η ρ : ℝ), Rate η →
    (∀ i, Label (Y i)) → ρ ≤ 1 → ∀ (n : ℕ) (r s : ℝ), 0 < r → r < s →
      passage P Y η ρ n r ≤ passage P Y η ρ n s

theorem passage_order : passage_order_stmt := by
  intro I _ P Y η ρ h hy hu n
  induction n with
  | zero =>
    intro r s _ h
    simp only [passage,stopped]
    split <;> split <;> linarith
  | succ n ih =>
    intro r s hr hs
    rcases lt_or_ge s ρ with m | m
    · rw [passage_succ n (hs.trans m),passage_succ n m]
      apply avg_mono
      intro i
      exact ih _ _ (radial_bounds _ _ _ _ h (hy i) hr (hs.trans m)).1
        (radial_order _ _ _ _ h (hy i) hr.le hs (m.le.trans hu))
    · rw [passage_one _ m]
      exact (passage_range _ _ _ _ _ _).2

def budget_failure_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (P : Law I) (Y : I → ℝ) (η ρ : ℝ) (n : ℕ) (r : ℝ),
    n*(1-passage P Y η ρ n r) ≤ age P Y η ρ n r

theorem budget_failure : budget_failure_stmt := by
  intro I _ P Y η ρ n
  induction n with
  | zero => simp [age,stopped]
  | succ n ih =>
    intro r
    rcases lt_or_ge r ρ with m | m
    · have l : avg P (fun i => n*(1-passage P Y η ρ n (Radial η (Y i) r))) ≤
          avg P (fun i => age P Y η ρ n (Radial η (Y i) r)) := avg_mono fun _ => ih _
      rw [avg_scale,avg_sub,avg_const,← passage_succ n m] at l
      have e : age P Y η ρ (n+1) r = 1 + avg P (fun i => age P Y η ρ n (Radial η (Y i) r)) :=
        by rw [age,stopped,if_pos m]
      rw [e,Nat.cast_succ]
      linarith only [l,(passage_range P Y η ρ (n+1) r).1]
    · rw [passage_one _ m]
      simp [age,stopped,not_lt.mpr m]

def logGap (B r : ℝ) := Real.log B - Real.log r

def squareBound {I : Type} [Fintype I] (P : Law I) (Y : I → ℝ) (η c ρ : ℝ) :=
  0 < c ∧ ρ^2 ≤ 4*c ∧ 1 + 2*c ≤ avg P (fun i => (lift η Y i)^2)

def stopped_energy_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (P : Law I) (Y : I → ℝ) (η c ρ : ℝ), Rate η →
    (∀ i, Label (Y i)) → squareBound P Y η c ρ →
    ∀ (n : ℕ) (r : ℝ), 0 < r → r ≤ (1+η)*ρ →
      r^2 + c*energyCost P Y η ρ n r ≤ ((1+η)*ρ)^2

theorem stopped_energy : stopped_energy_stmt := by
  intro I _ P Y η c ρ h hy hc n
  induction n with
  | zero =>
    intro r p q
    simp only [energyCost,stopped,mul_zero,add_zero]
    gcongr
  | succ n ih =>
    intro r p q
    by_cases hr : r < ρ
    · let z (i : I) := Radial η (Y i) r
      have reg (i : I) : 0 < z i ∧ z i ≤ (1+η)*ρ := by
        obtain ⟨u,v,_⟩ := radial_bounds η _ r ρ h (hy i) p hr
        exact ⟨u,v⟩
      have s : (1+c)*r^2 ≤ avg P (fun i => (z i)^2) :=
        square_growth P Y η c r 0 h hy hc.2.2 (by nlinarith [hc.2.1])
      have m : avg P (fun i => (z i)^2 + c*energyCost P Y η ρ n (z i)) ≤ ((1+η)*ρ)^2 :=
        avg_upper fun i => ih (z i) (reg i).1 (reg i).2
      rw [avg_add,avg_scale] at m
      have step : energyCost P Y η ρ (n+1) r =
          r^2 + avg P (fun i => energyCost P Y η ρ n (z i)) := by
        rw [energyCost,stopped,if_pos hr]
      rw [step]
      linarith only [m,s]
    · simp only [energyCost,stopped,if_neg hr,mul_zero,add_zero]
      gcongr

def gap_step_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (P : Law I) (Y : I → ℝ) (η B r : ℝ), Rate η →
    (∀ i, Label (Y i)) → 0 < r →
      avg P (fun i => logGap B (Radial η (Y i) r)) ≤ logGap B r - drift P (lift η Y) + r^2

theorem gap_step : gap_step_stmt := by
  intro I _ P Y η B r h hy hr
  have e : avg P (fun i => logGap B (Radial η (Y i) r)) ≤
      avg P (fun i => logGap B r - Real.log (lift η Y i) + r^2) := by
    apply avg_mono
    intro i
    obtain ⟨_,_,_,k,l⟩ := radial_bounds η _ r (r+1) h (hy i) hr (by linarith)
    unfold logGap lift
    linarith only [k,l]
  rw [avg_add,avg_sub,avg_const,avg_const] at e
  exact e

lemma age_succ {I : Type} [Fintype I] {P : Law I} {Y : I → ℝ}
    {η ρ r : ℝ} (n : ℕ) (h : r < ρ) :
    age P Y η ρ (n+1) r = 1 + avg P (fun i => age P Y η ρ n (Radial η (Y i) r)) := by
  rw [age,stopped,if_pos h]

def stopped_wald_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (P : Law I) (Y : I → ℝ) (η c ρ : ℝ), Rate η →
    (∀ i, Label (Y i)) → squareBound P Y η c ρ →
    ∀ (n : ℕ) (r : ℝ), 0 < r → r ≤ (1+η)*ρ →
      drift P (lift η Y) * age P Y η ρ n r ≤
        logGap ((1+η)*ρ) r + (((1+η)*ρ)^2-r^2)/c

theorem stopped_wald : stopped_wald_stmt := by
  intro I _ P Y η c ρ h hy hc n
  have cp := hc.1
  let B := (1+η)*ρ
  let d := drift P (lift η Y)
  have base (r : ℝ) (p : 0 < r) (q : r ≤ B) : 0 ≤ logGap B r + (B^2-r^2)/c :=
    add_nonneg (sub_nonneg.mpr (Real.log_le_log p q))
      (div_nonneg (sub_nonneg.mpr (by gcongr)) cp.le)
  induction n with
  | zero =>
    intro r p q
    rw [age,stopped,mul_zero]
    exact base r p q
  | succ n ih =>
    intro r p q
    by_cases hr : r < ρ
    · let z (i : I) := Radial η (Y i) r
      have u : avg P (fun i => d * age P Y η ρ n (z i)) ≤
          avg P (fun i => logGap B (z i) + (B^2-(z i)^2)*c⁻¹) := by
        apply avg_mono
        intro i
        obtain ⟨a,b,_⟩ := radial_bounds η _ r ρ h (hy i) p hr
        rw [← div_eq_mul_inv]
        exact ih (z i) a b
      rw [avg_scale,avg_add,avg_mul,avg_sub,avg_const,← div_eq_mul_inv] at u
      have s : (1+c)*r^2 ≤ avg P (fun i => (z i)^2) :=
        square_growth P Y η c r 0 h hy hc.2.2 (by nlinarith [hc.2.1])
      have e : avg P (fun i => logGap B (z i)) ≤ logGap B r - d + r^2 :=
        gap_step P Y η B r h hy p
      rw [age_succ n hr]
      change d*(1+avg P (fun i => age P Y η ρ n (z i))) ≤ logGap B r + (B^2-r^2)/c
      have w : (B^2-avg P (fun i => (z i)^2))/c + r^2 ≤ (B^2-r^2)/c := by
        field_simp
        linarith
      linarith only [w,u,e]
    · rw [age,stopped,if_neg hr,mul_zero]
      exact base r p q

def barrier (L x : ℝ) := L^2 - (max (L-x) 0)^2
def tangent (L x : ℝ) := 2 * max (L-x) 0

def barrier_limits_stmt : Prop :=
  ∀ L x : ℝ, 0 ≤ L → 0 ≤ x →
    0 ≤ barrier L x ∧ barrier L x ≤ 2*L*x ∧ 0 ≤ tangent L x ∧ tangent L x ≤ 2*L

theorem barrier_limits : barrier_limits_stmt := by
  intro L x h k
  unfold barrier tangent
  rcases le_total x L with l|l
  · rw [max_eq_left (by linarith)]
    refine ⟨?_,?_,?_,?_⟩ <;> nlinarith
  · rw [max_eq_right (by linarith)]
    refine ⟨?_,?_,?_,?_⟩ <;> nlinarith

def barrier_support_stmt : Prop :=
  ∀ L x y : ℝ, barrier L y ≤ barrier L x + tangent L x * (y-x)

theorem barrier_support : barrier_support_stmt := by
  intro L x y
  unfold barrier tangent
  rcases le_total x L with l|l
  · rw [max_eq_left (by linarith : 0 ≤ L-x)]
    rcases le_total y L with i|i
    · rw [max_eq_left (by linarith)]
      nlinarith [sq_nonneg (x-y)]
    · rw [max_eq_right (by linarith)]
      nlinarith [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr i),sq_nonneg (L-x)]
  · rw [max_eq_right (by linarith : L-x ≤ 0)]
    nlinarith [sq_nonneg (max (L-y) 0)]

def barrier_remainder_stmt : Prop :=
  ∀ T x y : ℝ, x ≤ T → y-x ≤ 1 →
    barrier (T+1) y =
      barrier (T+1) x + tangent (T+1) x * (y-x) - (y-x)^2

theorem barrier_remainder : barrier_remainder_stmt := by
  intro T x y hx hy
  unfold barrier tangent
  rw [max_eq_left (by linarith : 0 ≤ T+1-y),max_eq_left (by linarith : 0 ≤ T+1-x)]
  ring

def cap_step_stmt : Prop :=
  ∀ B η y r ρ : ℝ, Rate η → Label y → 0 < r → r < ρ →
    let u := logGap B (Radial η y r) - logGap B r
    u ≤ 1 ∧ (Real.log (fac η y))^2/2 - ρ^4 ≤ u^2

theorem cap_step : cap_step_stmt := by
  intro B η y r ρ h k p q
  obtain ⟨g,_,_⟩ := factors h k r 0
  obtain ⟨_,_,hd,hu,e⟩ := radial_bounds η _ r ρ h k p q
  have low := (factor_bounds η y r 0 h k).2.2.1
  have l := Real.log_le_log (by norm_num : (0:ℝ) < 1/2) low
  rw [Real.log_div one_ne_zero (by norm_num),Real.log_one] at l
  dsimp only
  unfold logGap
  constructor
  · rw [Radial,Real.log_mul g.ne' p.ne']
    linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]
  · have u : defect η y r 0 ^ 2 ≤ (ρ^2)^2 := by
      gcongr
      exact hu.trans (by gcongr)
    rw [e]
    linarith only [sq_nonneg (Real.log (fac η y)-2*defect η y r 0),u]

def noise {I : Type} [Fintype I] (P : Law I) (Y : I → ℝ) (η : ℝ) :=
  avg P (fun i => Real.log (lift η Y i) ^ 2)

def critical_barrier_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (P : Law I) (Y : I → ℝ) (η v T B r ρ : ℝ),
    Rate η → (∀ i, Label (Y i)) → drift P (lift η Y) = 0 →
    0 < r → r < ρ → r ≤ B → 1 ≤ T → 0 < v → v ≤ noise P Y η/2-ρ^4 →
    v + avg P (fun i => barrier (T+1) (logGap B (Radial η (Y i) r))) ≤
      barrier (T+1) (logGap B r) + (v/T)*logGap B r + 2*(T+1)*r^2

theorem critical_barrier : critical_barrier_stmt := by
  intro I _ P Y η v T B r ρ h hy hz p q b ht hv hw
  let x := logGap B r
  let z (i : I) := logGap B (Radial η (Y i) r)
  let u := tangent (T+1) x
  let F := barrier (T+1)
  have t : 0 < T := by linarith
  have xp : 0 ≤ x := sub_nonneg.mpr (Real.log_le_log p b)
  have step : avg P z ≤ x+r^2 := by
    simpa only [hz,sub_zero] using gap_step P Y η B r h hy p
  have hp : 0 ≤ v/T*x := by positivity
  obtain ⟨_,_,a,d⟩ := barrier_limits (T+1) x (by positivity) xp
  have det : avg P (fun i => F x + u*(z i-x)) ≤ F x + 2*(T+1)*r^2 := by
    rw [avg_add,avg_const,avg_scale,avg_sub,avg_const]
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left
      (by linarith : avg P z - x ≤ r^2) a).trans
      (mul_le_mul_of_nonneg_right d (sq_nonneg r)))
  change v + avg P (fun i => F (z i)) ≤ F x + v/T*x + 2*(T+1)*r^2
  rcases le_total x T with l|l
  · have m : v ≤ avg P (fun i => (z i-x)^2) := by
      have k : avg P (fun i => (Real.log (lift η Y i))^2*(1/2) - ρ^4) ≤
          avg P (fun i => (z i-x)^2) := by
        apply avg_mono
        intro i
        rw [← div_eq_mul_one_div]
        exact (cap_step B η _ _ _ h (hy i) p q).2
      rw [avg_sub,avg_mul,avg_const] at k
      unfold noise at hw
      linarith
    have e : (fun i => F (z i)) = (fun i => F x + u*(z i-x) - (z i-x)^2) :=
      funext fun i => barrier_remainder T x (z i) l (cap_step B η _ _ _ h (hy i) p q).1
    rw [e,avg_sub]
    linarith only [m,hp,det]
  · have m : avg P (fun i => F (z i)) ≤ avg P (fun i => F x + u*(z i-x)) :=
      avg_mono fun i => barrier_support _ _ _
    have k : v ≤ v/T*x := by
      rw [div_mul_eq_mul_div,le_div_iff₀ t]
      gcongr
    linarith only [k,m,det]

def reserve (B c r : ℝ) := (B^2-r^2)/c

lemma reserve_pos {B c r : ℝ} (p : 0 < r) (q : r ≤ B) (u : 0 < c) :
    0 ≤ reserve B c r :=
  div_nonneg (sub_nonneg.mpr (by gcongr)) u.le

def reserve_step_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (P : Law I) (Y : I → ℝ) (η c ρ B r : ℝ),
    Rate η → (∀ i, Label (Y i)) → squareBound P Y η c ρ → 0 < r → r < ρ →
    avg P (fun i => reserve B c (Radial η (Y i) r)) ≤ reserve B c r - r^2

theorem reserve_step : reserve_step_stmt := by
  intro I _ P Y η c ρ B r h hy hc p q
  have cp := hc.1
  have s : (1+c)*r^2 ≤ avg P (fun i => (Radial η (Y i) r)^2) :=
    square_growth P Y η c r 0 h hy hc.2.2 (by nlinarith [hc.2.1])
  simp only [reserve,div_eq_mul_inv,avg_mul,avg_sub,avg_const]
  rw [← div_eq_mul_inv,← div_eq_mul_inv]
  field_simp
  linarith

def account (B c T v t r : ℝ) :=
  barrier (T+1) (logGap B r) + (v/T*t)*logGap B r +
    (2*(T+1)+v/T*t)*reserve B c r

lemma account_pos {B c r T v t : ℝ} (p : 0 < r) (q : r ≤ B) (u : 0 < c)
    (ht : 1 ≤ T) (hv : 0 < v) (k : 0 ≤ t) : 0 ≤ account B c T v t r := by
  have x : 0 ≤ logGap B r := sub_nonneg.mpr (Real.log_le_log p q)
  have e := (barrier_limits (T+1) _ (by positivity) x).1
  have f := reserve_pos p q u
  unfold account
  positivity

def account_step_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (P : Law I) (Y : I → ℝ) (η c v T t ρ r : ℝ),
    Rate η → (∀ i, Label (Y i)) → squareBound P Y η c ρ →
    drift P (lift η Y) = 0 → 0 < r → r < ρ → 1 ≤ T → 0 ≤ t →
    0 < v → v ≤ noise P Y η/2-ρ^4 →
    v + avg P (fun i => account ((1+η)*ρ) c T v t (Radial η (Y i) r)) ≤
      account ((1+η)*ρ) c T v (t+1) r

theorem account_step : account_step_stmt := by
  intro I _ P Y η c v T t ρ r h hy hc hz p q ht k hv hw
  have hs := q.le.trans (cap h (p.trans q))
  have a := critical_barrier P Y η v T _ r ρ h hy hz p q hs ht hv hw
  have b := gap_step P Y η ((1+η)*ρ) r h hy p
  rw [hz,sub_zero] at b
  have u := reserve_step P Y η c ρ ((1+η)*ρ) r h hy hc p q
  have j := reserve_pos p hs hc.1
  have t₀ : 0 < T := by linarith
  unfold account
  rw [avg_add,avg_add,avg_scale,avg_scale]
  linarith only [a,mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ v/T*t),
    mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ 2*(T+1)+v/T*t),
    mul_nonneg (show 0 ≤ v/T by positivity) j]

def critical_account_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (P : Law I) (Y : I → ℝ) (η c v T ρ : ℝ),
    Rate η → (∀ i, Label (Y i)) → squareBound P Y η c ρ →
    drift P (lift η Y) = 0 → 1 ≤ T → 0 < v → v ≤ noise P Y η/2-ρ^4 →
    ∀ (n : ℕ) (r : ℝ), 0 < r → r ≤ (1+η)*ρ →
      v * age P Y η ρ n r ≤ account ((1+η)*ρ) c T v n r

theorem critical_account : critical_account_stmt := by
  intro I _ P Y η c v T ρ h hy hc hz ht hv hw n
  induction n with
  | zero =>
    intro r p q
    rw [age,stopped,mul_zero]
    exact account_pos p q hc.1 ht hv (by simp)
  | succ n ih =>
    intro r p q
    by_cases hr : r < ρ
    · rw [age_succ n hr,mul_add,mul_one,← avg_scale,Nat.cast_succ]
      refine le_trans ?_ (account_step P Y η c v T n ρ r h hy hc hz p hr ht (by positivity) hv hw)
      refine add_le_add le_rfl (avg_mono ?_)
      intro i
      obtain ⟨a,b,_⟩ := radial_bounds η (Y i) r ρ h (hy i) p hr
      exact ih _ a b
    · rw [age,stopped,if_neg hr,mul_zero]
      exact account_pos p q hc.1 ht hv (by positivity)

lemma gap_cap {η r ρ c : ℝ} (h : Rate η) (cp : 0 < c) (d : ρ^2 ≤ 4*c)
    (pr : 0 < r) (hr : r < ρ) :
    logGap ((1+η)*ρ) r + reserve ((1+η)*ρ) c r ≤ logGap ρ r + 10 := by
  have p := h.1
  have q := h.2
  have l := pr.trans hr
  have s : (1+η)^2 ≤ (3/2:ℝ)^2 := by nlinarith
  have b : reserve ((1+η)*ρ) c r ≤ 9 := by
    rw [reserve,mul_pow,div_le_iff₀ cp]
    linarith [mul_le_mul_of_nonneg_right s (sq_nonneg ρ),sq_nonneg r]
  unfold logGap
  rw [Real.log_mul (by positivity) l.ne']
  linarith [Real.log_le_sub_one_of_pos (show 0 < 1+η by positivity)]

def critical_upper_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (P : Law I) (Y : I → ℝ) (η c v ρ : ℝ),
    Rate η → (∀ i, Label (Y i)) → squareBound P Y η c ρ →
    drift P (lift η Y) = 0 → 0 < v → v ≤ noise P Y η/2-ρ^4 →
    ∀ (n : ℕ) (r : ℝ), 1 ≤ n → 0 < r → r < ρ →
      v * age P Y η ρ n r ≤ (4+v) * Real.sqrt n * (logGap ρ r + 10) ∧
      v * Real.sqrt n * (1-passage P Y η ρ n r) ≤ (4+v)*(logGap ρ r + 10)

theorem critical_upper : critical_upper_stmt := by
  intro I _ P Y η c v ρ h hy hc hz hv hw n r hn pr hr
  have p : (1:ℝ) ≤ n := by exact_mod_cast hn
  let T := Real.sqrt (n:ℝ)
  have ht : 1 ≤ T := by simpa [T] using Real.sqrt_le_sqrt p
  have tp : 0 < T := by linarith
  have sq : T^2 = n := Real.sq_sqrt (by positivity)
  have e : v/T*n = v*T := by rw [← sq]; field_simp
  let B := (1+η)*ρ
  have q : r ≤ B := hr.le.trans (cap h (pr.trans hr))
  have b := critical_account P Y η c v T ρ h hy hc hz ht hv hw n r pr q
  have gx : 0 ≤ logGap B r := sub_nonneg.mpr (Real.log_le_log pr q)
  have rx := reserve_pos pr q hc.1
  have k : v*age P Y η ρ n r ≤ (4+v)*T*(logGap ρ r+10) := by
    have a : account B c T v n r ≤ (2*(T+1)+v*T)*(logGap B r + reserve B c r) := by
      rw [account,e]
      linarith only [(barrier_limits (T+1) (logGap B r) (by positivity) gx).2.1]
    refine b.trans (a.trans ?_)
    exact mul_le_mul (by linarith) (gap_cap h hc.1 hc.2.1 pr hr) (by positivity) (by positivity)
  refine ⟨k,?_⟩
  apply le_of_mul_le_mul_left _ tp
  have m := mul_le_mul_of_nonneg_left (budget_failure P Y η ρ n r) hv.le
  change T*(v*T*(1-passage P Y η ρ n r)) ≤ T*((4+v)*(logGap ρ r+10))
  rw [← sq] at m
  linarith only [m,k]

def log_variance_add_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (P : Law I) (Y : I → ℝ) (η z : ℝ),
    drift P (lift η Y) = 0 →
    avg P (fun i => (z+Real.log (lift η Y i))^2) = z^2 + noise P Y η

theorem log_variance_add : log_variance_add_stmt := by
  intro I _ P Y η z h
  have e : (fun i => (z+Real.log (lift η Y i))^2) =
      fun i => z^2+2*z*Real.log (lift η Y i)+Real.log (lift η Y i)^2 := by
    funext i
    ring
  unfold drift at h
  rw [e,avg_add,avg_add,avg_const,avg_scale,h,mul_zero,add_zero]
  rfl

def crossing_square_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (P : Law I) (Y : I → ℝ) (η ρ a : ℝ),
    Rate η → (∀ i, Label (Y i)) → drift P (lift η Y) = 0 → 0 < ρ → 0 ≤ a →
    ∀ (n : ℕ) (r z : ℝ), 0 < r → a ≤ z + logGap ρ r →
      a^2 * passage P Y η ρ n r ≤ z^2 + noise P Y η * age P Y η ρ n r

theorem crossing_square : crossing_square_stmt := by
  intro I _ P Y η ρ a h hy hz hp ha n
  have finish (r z : ℝ) (hr : ρ ≤ r) (hw : a ≤ z + logGap ρ r) : a^2 ≤ z^2 := by
    have l : a ≤ z := by
      unfold logGap at hw
      linarith [Real.log_le_log hp hr]
    gcongr
  induction n with
  | zero =>
    intro r z _ hw
    simp only [passage,age,stopped,mul_zero,add_zero]
    split
    · rw [mul_zero]; exact sq_nonneg _
    · rw [mul_one]; exact finish r z (by linarith) hw
  | succ n ih =>
    intro r z p hw
    by_cases hr : r < ρ
    · let u (i : I) := Radial η (Y i) r
      have b : avg P (fun i => a^2 * passage P Y η ρ n (u i)) ≤
          avg P (fun i => (z+Real.log (lift η Y i))^2 + noise P Y η * age P Y η ρ n (u i)) := by
        apply avg_mono
        intro i
        obtain ⟨e,_,d,_,g⟩ := radial_bounds η _ _ _ h (hy i) p hr
        apply ih _ _ e
        unfold logGap at hw ⊢
        unfold lift
        linarith only [d,g,hw]
      rw [avg_scale,avg_add,log_variance_add _ _ _ _ hz,avg_scale] at b
      rw [passage_succ n hr,age_succ n hr]
      unfold u at b
      linarith only [b]
    · simp only [passage,age,stopped,if_neg hr,mul_zero,add_zero,mul_one]
      exact finish r z (not_lt.mp hr) hw

def crossing_lower_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (P : Law I) (Y : I → ℝ) (η ρ r A : ℝ),
    Rate η → (∀ i, Label (Y i)) → drift P (lift η Y) = 0 →
    0 < r → r < ρ → 0 ≤ A → ∀ n : ℕ,
    noise P Y η * age P Y η ρ n r ≤ A * logGap ρ r →
    logGap ρ r ≤ (A+logGap ρ r)*(1-passage P Y η ρ n r)

theorem crossing_lower : crossing_lower_stmt := by
  intro I _ P Y η ρ r A h hy hz hr hρ ha n hu
  have m : 0 < logGap ρ r := sub_pos.mpr (Real.log_lt_log hr hρ)
  have b := crossing_square P Y η ρ (A+logGap ρ r) h hy hz
    (hr.trans hρ) (by positivity) n r A hr le_rfl
  apply le_of_mul_le_mul_left _ (by positivity : 0 < A+logGap ρ r)
  linarith only [b,hu]

def local_constants_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (P : Law I) (Y : I → ℝ) (η : ℝ),
    Rate η → (∀ i, Label (Y i)) → drift P (lift η Y) = 0 →
    (∃ i, 0 < P.p i ∧ Y i ≠ 1/2) →
    ∃ c v δ : ℝ, 0 < v ∧ 0 < δ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ δ →
      squareBound P Y η c ρ ∧ v ≤ noise P Y η / 2 - ρ^4

theorem local_constants : local_constants_stmt := by
  intro I _ P Y η h hy hz k
  obtain ⟨i,hi,he⟩ := k
  have hn : lift η Y i ≠ 1 := by
    unfold lift fac
    exact fun e => (mul_ne_zero h.1.ne' (sub_ne_zero.mpr he)) (by linarith)
  have hj : ∀ j, 0 < lift η Y j := fun j => (factors h (hy j) 0 0).2.2
  have hp : 0 < noise P Y η :=
    sum_pos' (fun j _ => mul_nonneg (P.nonneg j) (sq_nonneg _))
      ⟨i,mem_univ _,mul_pos hi (sq_pos_of_ne_zero (Real.log_ne_zero_of_pos_of_ne_one (hj i) hn))⟩
  let c := (avg P (fun j => (lift η Y j)^2) - 1)/2
  let v := noise P Y η/4
  have vp : 0 < v := by unfold v; positivity
  have cp : 0 < c := by
    unfold c
    linarith [second_moment_strict P _ hj ⟨i,hi,hn⟩ hz.ge]
  refine ⟨c,v,min 1 (min c v),vp,by positivity,?_⟩
  intro ρ p u
  obtain ⟨a,j⟩ := le_min_iff.mp u
  obtain ⟨b,d⟩ := le_min_iff.mp j
  have m : ρ^2 ≤ ρ := by nlinarith
  refine ⟨⟨cp, by linarith, by unfold c; linarith⟩,?_⟩
  have l : ρ^4 ≤ ρ^2 := by nlinarith [sq_nonneg (ρ-ρ^2)]
  unfold v at d ⊢
  linarith

def eventual_passage_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (P : Law I) (Y : I → ℝ) (η c v ρ r : ℝ),
    Rate η → (∀ i, Label (Y i)) → squareBound P Y η c ρ →
    drift P (lift η Y) = 0 → 0 < v → v ≤ noise P Y η/2-ρ^4 →
    0 < r → r < ρ →
    Filter.Tendsto (fun n => passage P Y η ρ n r) Filter.atTop (nhds 1)

theorem eventual_passage : eventual_passage_stmt := by
  intro I _ P Y η c v ρ r h hy hc hz hv hw p q
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨N,hN⟩ := exists_nat_gt (((4+v)*(logGap ρ r+10)/(v*ε))^2)
  refine Filter.eventually_atTop.mpr ⟨N+1,?_⟩
  intro n hn
  have up := (critical_upper P Y η c v ρ h hy hc hz hv hw n r (by omega) p q).2
  have sn : (N:ℝ) < n := by exact_mod_cast (show N < n by omega)
  have l := (div_lt_iff₀ (mul_pos hv he)).mp (Real.lt_sqrt_of_sq_lt (hN.trans sn))
  have u := (passage_range P Y η ρ n r).2
  rw [Real.dist_eq,abs_of_nonpos (by linarith : passage P Y η ρ n r-1 ≤ 0)]
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ v*Real.sqrt n)
  linarith only [up,l]

def infinite_mean_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (P : Law I) (Y : I → ℝ) (η ρ r : ℝ),
    Rate η → (∀ i, Label (Y i)) → drift P (lift η Y) = 0 → 0 < r → r < ρ →
    Filter.Tendsto (fun n => passage P Y η ρ n r) Filter.atTop (nhds 1) →
    Filter.Tendsto (fun n => age P Y η ρ n r) Filter.atTop Filter.atTop

theorem infinite_mean : infinite_mean_stmt := by
  intro I _ P Y η ρ r h hy hz hr hρ endP
  have hp : 0 < logGap ρ r := sub_pos.mpr (Real.log_lt_log hr hρ)
  have v : 0 ≤ noise P Y η := sum_nonneg fun i _ => mul_nonneg (P.nonneg i) (sq_nonneg _)
  apply Filter.tendsto_atTop.mpr
  intro m
  let A := noise P Y η * |m| / logGap ρ r
  have ap : 0 ≤ A := by unfold A; positivity
  have dp : 0 < A + logGap ρ r := by positivity
  have u : 1-logGap ρ r/(A+logGap ρ r) < 1 := sub_lt_self _ (div_pos hp dp)
  filter_upwards [endP.eventually_const_lt u] with n hn
  by_contra! hbad
  have l : noise P Y η * age P Y η ρ n r ≤ A * logGap ρ r := by
    rw [show A * logGap ρ r = noise P Y η * |m| from div_mul_cancel₀ _ hp.ne']
    exact mul_le_mul_of_nonneg_left (hbad.le.trans (le_abs_self m)) v
  have b := crossing_lower P Y η ρ r A h hy hz hr hρ ap n l
  have j := (lt_div_iff₀ dp).mp (show
    1-passage P Y η ρ n r < logGap ρ r/(A+logGap ρ r) by linarith)
  linarith only [b,j]

def critical_escape_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (P : Law I) (Y : I → ℝ) (η : ℝ),
    Rate η → (∀ i, Label (Y i)) → drift P (lift η Y) = 0 →
    (∃ i, 0 < P.p i ∧ Y i ≠ 1/2) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ ρ r : ℝ, ρ ≤ δ → 0 < r → r < ρ →
      Filter.Tendsto (fun n => passage P Y η ρ n r) Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun n => age P Y η ρ n r) Filter.atTop Filter.atTop

theorem critical_escape : critical_escape_stmt := by
  intro I _ P Y η h hy hz k
  obtain ⟨c,v,δ,hv,hd,hw⟩ := local_constants P Y η h hy hz k
  refine ⟨δ,hd,?_⟩
  intro ρ r ha p q
  obtain ⟨u,m⟩ := hw ρ (p.trans q) ha
  have pass := eventual_passage P Y η c v ρ r h hy u hz hv m p q
  exact ⟨pass,infinite_mean P Y η ρ r h hy hz p q pass⟩

def coin (p : ℝ) (hp : Label p) : Law Bool where
  p := fun i => if i then p else 1-p
  nonneg := by
    intro i
    cases i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith [hp.1,hp.2]
  total := by simp

def hard (i : Bool) : ℝ := if i then 1 else 0

lemma hard_label (i : Bool) : Label (hard i) := by cases i <;> norm_num [Label,hard]

def coin_identity_stmt : Prop :=
  ∀ η p : ℝ, ∀ hp : Label p,
    drift (coin p hp) (lift η hard) = hardDrift η p ∧
    drift (coin p hp) (sink η hard) = hardDrift η (1-p)

theorem coin_identity : coin_identity_stmt := by
  intro η p hp
  simp [drift,avg,coin,hard,lift,sink,fac,hardDrift]
  constructor <;> ring_nf

def critical_bernoulli_stmt : Prop :=
  ∀ η : ℝ, Rate η →
    ∃ P : Law Bool, P.p true = critical η ∧ 1/2 < P.p true ∧ P.p true < 1 ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ ρ r : ℝ, ρ ≤ δ → 0 < r → r < ρ →
        Filter.Tendsto (fun n => passage P hard η ρ n r) Filter.atTop (nhds 1) ∧
        Filter.Tendsto (fun n => age P hard η ρ n r) Filter.atTop Filter.atTop

theorem critical_bernoulli : critical_bernoulli_stmt := by
  intro η h
  obtain ⟨l,u,e,_⟩ := hard_threshold η h
  have b : Label (critical η) := ⟨by linarith,u.le⟩
  have z := (coin_identity η _ b).1.trans e
  refine ⟨coin _ b,rfl,l,u,critical_escape _ _ _ h hard_label z ?_⟩
  exact ⟨true,show 0 < critical η by linarith,by norm_num [hard]⟩

def critical_lower_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (P : Law I) (Y : I → ℝ) (η c v ρ b r : ℝ),
    Rate η → (∀ i, Label (Y i)) → squareBound P Y η c ρ →
    drift P (lift η Y) = 0 → 0 < v → v ≤ noise P Y η/2-ρ^4 →
    0 < b → 0 < r → r < ρ → b ≤ logGap ρ r →
    ∀ n : ℕ, 1 ≤ n →
      let A := noise P Y η * (4+v) * (1+10/b) * Real.sqrt n / v
      logGap ρ r / (A+logGap ρ r) ≤ 1 - passage P Y η ρ n r

theorem critical_lower : critical_lower_stmt := by
  intro I _ P Y η c v ρ b r h hy hc hz hv hw hb pr hr hg n hn
  let A := noise P Y η * (4+v) * (1+10/b) * Real.sqrt n / v
  have np : 0 ≤ noise P Y η := by nlinarith [sq_nonneg (ρ^2)]
  have ap : 0 ≤ A := by unfold A; positivity
  have p : 0 < logGap ρ r := hb.trans_le hg
  apply (div_le_iff₀ (show 0 < A+logGap ρ r by positivity)).mpr
  rw [mul_comm]
  apply crossing_lower _ _ _ _ _ A h hy hz pr hr ap
  have u := (critical_upper P Y η c v ρ h hy hc hz hv hw n r hn pr hr).1
  have k : logGap ρ r+10 ≤ (1+10/b)*logGap ρ r := by
    field_simp
    linarith
  unfold A
  rw [div_mul_eq_mul_div,le_div_iff₀ hv]
  linarith only [mul_le_mul_of_nonneg_left u np,
    mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ noise P Y η * (4+v)*Real.sqrt n)]

def mean_saddle_global_stmt : Prop :=
  ∀ η : ℝ, Rate η → ∃ (p : ℝ) (hp : Label p), 1/2 < p ∧ 1 < fac η p ∧
    (∀ z : ℝ, p*(Real.log (1+Real.exp z)-z)+(1-p)*Real.log (1+Real.exp z) =
      Real.log (1+Real.exp z)-p*z) ∧
    ∃ a q : ℝ, 0 < a ∧ a < 1 ∧ 0 < q ∧ q < 1 ∧ ∀ r s : ℝ, 0 ≤ r → 0 ≤ s →
      avg (coin p hp) (fun i => potential (coin p hp) hard η a
        (grow η (hard i) r s*r) (drop η (hard i) r s*s))
        ≤ q * potential (coin p hp) hard η a r s

theorem mean_saddle_global : mean_saddle_global_stmt := by
  intro η h
  obtain ⟨p,l,u,d,e,f,w⟩ := mean_loss_trap η h
  have hp : Label p := ⟨by linarith,u.le⟩
  obtain ⟨k,j⟩ := coin_identity η p hp
  exact ⟨p,hp,l,f,w,global_contraction _ _ _ h hard_label (k.trans_lt d) (j.trans_lt e)⟩

def passage_power_upper_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (P : Law I) (Y : I → ℝ) (η κ ρ : ℝ),
    Rate η → (∀ i, Label (Y i)) → 0 < κ → 0 < ρ → moment P (lift η Y) κ ≤ 1 →
    ∀ (n : ℕ) (r : ℝ), 0 < r → ρ^κ * passage P Y η ρ n r ≤ r^κ

theorem passage_power_upper : passage_power_upper_stmt := by
  intro I _ P Y η κ ρ h hy k b hm n
  induction n with
  | zero =>
    intro r p
    simp only [passage,stopped]
    split
    next => rw [mul_zero]; positivity
    next ha => rw [mul_one]; exact Real.rpow_le_rpow b.le (not_lt.mp ha) k.le
  | succ n ih =>
    intro r p
    rcases lt_or_ge r ρ with hr|hr
    · rw [passage_succ n hr,← avg_scale]
      calc
        _ ≤ avg P (fun i => lift η Y i ^ κ * r^κ) := by
          apply avg_mono
          intro i
          obtain ⟨u,_,_⟩ := factors h (hy i) r 0
          apply le_trans (ih _ (mul_pos u p))
          rw [Real.mul_rpow u.le p.le]
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg p.le κ)
          apply Real.rpow_le_rpow u.le _ k.le
          rw [(diagonal_identities _ _ _ _).1]
          exact sub_le_self _ (mul_nonneg h.1.le ((bias_limits _ _).2.2.1 (by nlinarith)))
        _ ≤ _ := by
          rw [avg_mul]
          exact mul_le_of_le_one_left (Real.rpow_nonneg p.le κ) hm
    · rw [passage_one _ hr,mul_one]
      exact Real.rpow_le_rpow b.le hr k.le

def Tilted {I : Type} [Fintype I] (P Q : Law I) (Y : I → ℝ) (η κ : ℝ) :=
  ∀ i, Q.p i = P.p i * lift η Y i ^ κ

def change_measure_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (P : Law I) (Y : I → ℝ) (η κ : ℝ),
    Rate η → (∀ i, Label (Y i)) → moment P (lift η Y) κ = 1 →
    ∃ Q : Law I, Tilted P Q Y η κ ∧
      ∀ W : I → ℝ, avg Q W = avg P (fun i => lift η Y i ^ κ * W i)

theorem change_measure : change_measure_stmt := by
  intro I _ P Y η κ h hy hm
  let Q : Law I := ⟨fun i => P.p i*lift η Y i^κ,
    fun i => mul_nonneg (P.nonneg i) (Real.rpow_nonneg (factors h (hy i) 0 0).2.2.le _),hm⟩
  refine ⟨Q,fun _ => rfl,?_⟩
  intro W
  exact sum_congr rfl fun i _ => mul_assoc (P.p i) _ _

def radial_power_stmt : Prop :=
  ∀ η y r κ : ℝ, Rate η → Label y → 0 < r → 0 < κ →
    (fac η y)^κ * r^κ * (1 - κ*r^2) ≤ (Radial η y r)^κ ∧
      (Radial η y r)^κ ≤ (fac η y)^κ * r^κ

theorem radial_power : radial_power_stmt := by
  intro η y r κ h hy p k
  obtain ⟨g,_,f⟩ := factors h hy r 0
  obtain ⟨_,_,d,u,_⟩ := radial_bounds η y r (r+1) h hy p (by linarith)
  rw [Radial,Real.mul_rpow g.le p.le]
  constructor
  · rw [mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg p.le κ)
    have e : Real.exp (Real.log (fac η y)*κ) * Real.exp (-(defect η y r 0)*κ) =
        Real.exp (Real.log (grow η y r 0)*κ) := by
      rw [← Real.exp_add]
      congr 1
      unfold defect
      ring
    rw [Real.rpow_def_of_pos f,Real.rpow_def_of_pos g,← e]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    linarith only [mul_le_mul_of_nonneg_left u k.le,
      Real.add_one_le_exp (-(defect η y r 0)*κ)]
  · apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg p.le κ)
    apply Real.rpow_le_rpow g.le _ k.le
    rw [(diagonal_identities _ _ _ _).1]
    exact sub_le_self _ (mul_nonneg h.1.le ((bias_limits _ _).2.2.1 (by nlinarith)))

lemma tilted_step {η y r κ a : ℝ} (h : Rate η) (hy : Label y) (p : 0 < r)
    (k : 0 < κ) (ha : a ≤ 1) :
    r^κ*((fac η y)^κ * (a-κ*r^2)) ≤ (Radial η y r)^κ * a := by
  obtain ⟨u,v⟩ := radial_power η y r κ h hy p k
  linarith only [u, mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr v)]

def passage_power_lower_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (P Q : Law I) (Y : I → ℝ) (η κ c ρ : ℝ),
    Rate η → (∀ i, Label (Y i)) → 0 < κ → 0 < ρ →
    Tilted P Q Y η κ → squareBound Q Y η c ρ →
    ∀ (n : ℕ) (r : ℝ), 0 < r → r ≤ (1+η)*ρ →
      r^κ * (passage Q Y η ρ n r - κ*reserve ((1+η)*ρ) c r)
        ≤ ((1+η)*ρ)^κ * passage P Y η ρ n r

theorem passage_power_lower : passage_power_lower_stmt := by
  intro I _ P Q Y η κ c ρ h hy k b ht hc n
  let B := (1+η)*ρ
  have base (r : ℝ) (p : 0 < r) (q : r ≤ B) (j : ℕ) (hj : ρ ≤ r) :
      r^κ * (passage Q Y η ρ j r - κ*reserve B c r) ≤ B^κ * passage P Y η ρ j r := by
    rw [passage_one _ hj,passage_one _ hj,mul_one]
    exact (mul_le_of_le_one_right (Real.rpow_nonneg p.le _) (sub_le_self _
      (mul_nonneg k.le (reserve_pos p q hc.1)))).trans (Real.rpow_le_rpow p.le q k.le)
  induction n with
  | zero =>
    intro r p q
    by_cases hr : r < ρ
    · simp only [passage,stopped,if_pos hr,mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg p.le _) (sub_nonpos.mpr
        (mul_nonneg k.le (reserve_pos p q hc.1)))
    · exact base _ p q _ (not_lt.mp hr)
  | succ n ih =>
    intro r p q
    rcases lt_or_ge r ρ with hr | hr
    · let radius (i : I) := Radial η (Y i) r
      let W (i : I) := passage Q Y η ρ n (radius i) - κ * reserve B c (radius i)
      have cmp : avg P (fun i => r^κ * (lift η Y i^κ * (W i-κ*r^2))) ≤
          avg P (fun i => B^κ * passage P Y η ρ n (radius i)) := by
        apply avg_mono
        intro i
        obtain ⟨a,d,_⟩ := radial_bounds η (Y i) r ρ h (hy i) p hr
        have m : W i ≤ 1 :=
          (sub_le_self _ (mul_nonneg k.le (reserve_pos a d hc.1))).trans
            (passage_range Q Y η ρ n (radius i)).2
        exact (tilted_step h (hy i) p k m).trans (ih (radius i) a d)
      have ch : avg P (fun i => lift η Y i^κ * (W i-κ*r^2)) =
          avg Q (fun i => W i-κ*r^2) := by
        apply sum_congr rfl
        intro i _
        rw [ht i,mul_assoc]
      rw [avg_scale,avg_scale,ch,avg_sub,avg_const] at cmp
      unfold W at cmp
      rw [avg_sub,avg_scale] at cmp
      rw [passage_succ n hr,passage_succ n hr]
      apply le_trans _ cmp
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg p.le κ)
      have rs : avg Q (fun i => reserve B c (radius i)) ≤ reserve B c r - r^2 :=
        reserve_step Q Y η c ρ B r h hy hc p hr
      change avg Q (fun i => passage Q Y η ρ n (radius i)) - κ * reserve B c r ≤ _
      linarith only [mul_le_mul_of_nonneg_left rs k.le]
    · exact base _ p q _ hr

def length_floor_stmt : Prop :=
  ∀ u s ρ : ℝ, 0 < u → 0 < s →
    2*u^2*(logGap ρ u - logGap ρ s) ≤ s^2-u^2

theorem length_floor : length_floor_stmt := by
  intro u s ρ p q
  have k := (log_tangent _ _ (sq_pos_of_pos q) (sq_pos_of_pos p)).1
  rw [Real.log_pow,Real.log_pow,le_div_iff₀ (sq_pos_of_pos p),Nat.cast_ofNat] at k
  unfold logGap
  linarith only [k]

def length_budget_stmt : Prop :=
  ∀ {I : Type} (S : Finset I) (s : I → ℝ) (u ρ : ℝ), 0 < u →
    (∀ i ∈ S, 0 < s i) → (∑ i ∈ S, s i ^ 2) ≤ S.card * u^2 →
    S.card * logGap ρ u ≤ ∑ i ∈ S, logGap ρ (s i)

theorem length_budget : length_budget_stmt := by
  intro I S s u ρ p q h
  have e : ∑ i ∈ S, 2*u^2*(logGap ρ u-logGap ρ (s i)) ≤
      ∑ i ∈ S, (s i^2-u^2) := sum_le_sum fun i hi => length_floor u (s i) ρ p (q i hi)
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,sum_sub_distrib,sum_const,nsmul_eq_mul] at e
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*u^2)
  linarith only [e,h]

def allocation_necessary_stmt : Prop :=
  ∀ {I : Type} (S : Finset I) (s z R d : I → ℝ) (ρ u : ℝ), 0 < u → 0 < ρ →
    (∀ i ∈ S, 0 < s i ∧ ρ ≤ R i ∧ 0 ≤ d i ∧
      Real.log (R i) = Real.log (s i) + z i - d i) →
    (∑ i ∈ S, s i^2) ≤ S.card*u^2 → S.card*logGap ρ u ≤ ∑ i ∈ S, z i

theorem allocation_necessary : allocation_necessary_stmt := by
  intro I S s z R d ρ u p q k b
  apply (length_budget S s u ρ p (fun i hi => (k i hi).1) b).trans
  apply sum_le_sum
  intro i hi
  obtain ⟨_,h,l,e⟩ := k i hi
  unfold logGap
  linarith [Real.log_le_log q h]

def allocation_sufficient_stmt : Prop :=
  ∀ {I : Type} (S : Finset I) (z R d : I → ℝ) (ρ η u : ℝ), Rate η → 0 < ρ →
    (∀ i ∈ S, 0 < R i ∧ R i ≤ (1+η)*ρ ∧
       Real.log (R i) = Real.log u + z i - d i) →
    (∑ i ∈ S, z i) ≤ S.card*(logGap ρ u+Real.log (1+η)) + ∑ i ∈ S, d i

theorem allocation_sufficient : allocation_sufficient_stmt := by
  intro I S z R d ρ η u h b k
  have a := h.1
  rw [← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  obtain ⟨p,q,e⟩ := k i hi
  have m := Real.log_le_log p q
  rw [Real.log_mul (by positivity) b.ne'] at m
  unfold logGap
  linarith only [e,m]

def root_support_stmt : Prop :=
  ∀ t n : ℝ, 0 < t → 0 < n →
    3*t^2 - n ≤ 2*t^3 / Real.sqrt n

theorem root_support : root_support_stmt := by
  intro t n ht hn
  have p := Real.sqrt_pos_of_pos hn
  rw [le_div_iff₀ p]
  have k := mul_nonneg (sq_nonneg (Real.sqrt n - t))
    (show 0 ≤ Real.sqrt n+2*t by positivity)
  linarith only [k,congrArg (fun z : ℝ => z*Real.sqrt n) (Real.sq_sqrt hn.le)]

def fixed_inverse_budget_stmt : Prop :=
  ∀ {I : Type} (S : Finset I) (n : I → ℝ) (t : ℝ), 0 < t →
    (∀ i ∈ S, 0 < n i) → (∑ i ∈ S, n i) ≤ S.card*t^2 →
      S.card/t ≤ ∑ i ∈ S, 1/Real.sqrt (n i)

theorem fixed_inverse_budget : fixed_inverse_budget_stmt := by
  intro I S n t p hn b
  have k : ∑ i ∈ S, (3*t^2 - n i) ≤ ∑ i ∈ S, 2*t^3 * (1/Real.sqrt (n i)) := by
    apply sum_le_sum
    intro i hi
    rw [← mul_div_assoc,mul_one]
    exact root_support t _ p (hn i hi)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum] at k
  rw [div_le_iff₀ p]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*t^2)
  linarith only [b,k]

def static_product_stmt : Prop :=
  ∀ {I : Type} (S : Finset I) (n w : I → ℝ) (t a : ℝ), 0 < t → 0 ≤ a →
    (∀ i ∈ S, 0 < n i ∧ 0 ≤ w i ∧ a / Real.sqrt (n i) ≤ 1 - w i) →
    (∑ i ∈ S, n i) ≤ S.card*t^2 → ∏ i ∈ S, w i ≤ Real.exp (-(a*(S.card/t)))

theorem static_product : static_product_stmt := by
  intro I S n w t a p q k b
  have j := fixed_inverse_budget S n t p (fun i hi => (k i hi).1) b
  calc
    _ ≤ ∏ i ∈ S, Real.exp (-(a*(1/Real.sqrt (n i)))) := by
      apply prod_le_prod (fun i hi => (k i hi).2.1)
      intro i hi
      rw [← mul_div_assoc,mul_one]
      linarith only [(k i hi).2.2,Real.add_one_le_exp (-(a/Real.sqrt (n i)))]
    _ ≤ _ := by
      rw [← Real.exp_sum,sum_neg_distrib,← mul_sum]
      exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left j q))

lemma root_floor {b x z D h : ℝ} (p : 0 < b) (hx : b ≤ x)
    (hh : b ≤ h) (hd : 0 ≤ D) (hz : h/(D*x+h) ≤ 1-z) :
    (b/(D+1))/x ≤ 1-z := by
  have xp := p.trans_le hx
  have hp := p.trans_le hh
  apply le_trans _ hz
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg hd xp.le),
    mul_le_mul_of_nonneg_right hx hp.le]

def static_critical_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] (P : Law I) (Y : I → ℝ) (η c v ρ b t : ℝ),
    Rate η → (∀ i, Label (Y i)) → squareBound P Y η c ρ →
    drift P (lift η Y) = 0 → 0 < v → v ≤ noise P Y η/2-ρ^4 →
    0 < b → 0 < t → ∀ (S : Finset J) (n : J → ℕ) (s : J → ℝ),
    (∀ j ∈ S, 0 < s j ∧ s j < ρ ∧ b ≤ logGap ρ (s j) ∧ b ≤ Real.sqrt (n j)) →
    (∑ j ∈ S, (n j:ℝ)) ≤ S.card*t^2 →
    let D := noise P Y η * (4+v) * (1+10/b) / v
    (∏ j ∈ S, passage P Y η ρ (n j) (s j)) ≤ Real.exp (-(b/(D+1)*(S.card/t)))

theorem static_critical : static_critical_stmt := by
  intro I J _ P Y η c v ρ b t h hy hc hz hv hw hb ht S n s k m
  have np : 0 ≤ noise P Y η := by nlinarith [sq_nonneg (ρ^2)]
  dsimp only
  refine static_product S (fun j => (n j:ℝ)) _ _ _ ht (by positivity) ?_ m
  intro j hj
  obtain ⟨p,q,l,u⟩ := k j hj
  have hn := Real.sqrt_pos.mp (hb.trans_le u)
  have h₁ : 1 ≤ n j := by
    have : 0 < n j := by exact_mod_cast hn
    omega
  refine ⟨hn,(passage_range _ _ _ _ _ _).1,root_floor hb u l (by positivity) ?_⟩
  rw [div_mul_eq_mul_div]
  exact critical_lower _ _ _ _ _ _ b _ h hy hc hz hv hw hb p q l (n j) h₁

def transverse_order_stmt : Prop :=
  ∀ {V : Type} [AddCommGroup V] [Module ℝ V] (P J : ℕ → V →ₗ[ℝ] V)
    (x y b : ℕ → V),
    (∀ i v, P i v = 0 → P (i+1) (J i v) = 0) →
    (∀ i v, P i (P i v) = P i v) →
    (∀ i, x (i+1) = J i (x i) + b (i+1)) →
    y 0 = P 0 (x 0) → (∀ i, y (i+1) = P (i+1) (J i (y i)+b (i+1))) →
    ∀ i, y i = P i (x i)

theorem transverse_order : transverse_order_stmt := by
  intro V _ _ P J x y b h hp hx hz hy n
  induction n with
  | zero => exact hz
  | succ n ih =>
    have u := h n (x n-P n (x n)) (by rw [map_sub,hp,sub_self])
    rw [map_sub,map_sub,sub_eq_zero] at u
    rw [hy,hx,ih,map_add,map_add,u]

def nonlinear_envelope_stmt : Prop :=
  ∀ (T : ℕ) (G s P K : ℝ) (W : ℕ → ℕ → ℝ) (d : ℕ → ℝ),
    0 ≤ G → 0 ≤ s → 0 ≤ P → 0 ≤ K → 4*K*P*G*s ≤ 1 →
    (∀ n ≤ T, (∀ i < n, 0 ≤ W n i) ∧ (∑ i ∈ range n, W n i) ≤ P) →
    (∀ n ≤ T, 0 ≤ d n ∧ d n ≤ G*s + ∑ i ∈ range n, W n i*(K*d i^2)) →
    ∀ n ≤ T, d n ≤ 2*G*s ∧ (∑ i ∈ range n, W n i*(K*d i^2)) ≤ 4*G^2*K*P*s^2

theorem nonlinear_envelope : nonlinear_envelope_stmt := by
  intro T G s P K W d g a p k h hw hd n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    obtain ⟨b,u⟩ := hw n hn
    have step : ∑ i ∈ range n, W n i*(K*d i^2) ≤ 4*G^2*K*P*s^2 := by
      calc
        _ ≤ ∑ i ∈ range n, W n i*(K*(2*G*s)^2) := by
          apply sum_le_sum
          intro i hi
          have l := mem_range.mp hi
          have q := (ih i l (l.le.trans hn)).1
          have r := (hd i (l.le.trans hn)).1
          have v := b i l
          gcongr
        _ = (∑ i ∈ range n, W n i)*(K*(2*G*s)^2) := by rw [sum_mul]
        _ ≤ P*(K*(2*G*s)^2) := by gcongr
        _ = _ := by ring
    refine ⟨?_,step⟩
    linarith only [(hd n hn).2,step,mul_le_mul_of_nonneg_right h (mul_nonneg g a)]

def distance_cost_stmt : Prop :=
  ∀ G s K P L r e x y : ℝ, 0 ≤ r → r ≤ 2*G*s → 0 ≤ L →
    e ≤ 4*G^2*K*P*s^2 → |x-y| ≤ e+L*r^2 →
    |x-y| ≤ 4*G^2*(K*P+L)*s^2

theorem distance_cost : distance_cost_stmt := by
  intro G s K P L r e x y hr u l h w
  have q : r^2 ≤ (2*G*s)^2 := by gcongr
  linarith only [w,h,mul_le_mul_of_nonneg_left q l]

def peak_sandwich_stmt : Prop :=
  ∀ {I : Type} (D X : I → ℝ) (g e s d : ℝ),
    (∀ i, X i ≤ g*s) → (∀ i, D i ≤ d) →
    (∃ i, X i = g*s) → (∃ i, D i = d) → (∀ i, |D i-X i| ≤ e) →
    |d-g*s| ≤ e

theorem peak_sandwich : peak_sandwich_stmt := by
  intro I D X g e s d u v hl hm h
  obtain ⟨i,a⟩ := hl
  obtain ⟨j,b⟩ := hm
  rw [abs_le]
  constructor
  · linarith only [(abs_le.mp (h i)).1,a,v i]
  · linarith only [(abs_le.mp (h j)).2,b,u j]

def exit_width_stmt : Prop :=
  ∀ g C ρ s : ℝ, 0 < g → 0 ≤ C → 0 < ρ → 0 ≤ s → s ≤ 2*ρ/g →
    |ρ-g*s| ≤ C*s^2 → |s-ρ/g| ≤ 4*C*ρ^2/g^3

theorem exit_width : exit_width_stmt := by
  intro g C ρ s a b c p q h
  have u : C*s^2 ≤ C*(2*ρ/g)^2 := by gcongr
  have e : s-ρ/g = -(ρ-g*s)/g := by field_simp; ring
  rw [e, abs_div,abs_of_pos a,abs_neg]
  apply (div_le_div_of_nonneg_right (h.trans u) a.le).trans
  exact le_of_eq (by ring)

def energy2 (r s : ℝ) := r^2+s^2
def adjusted (η T r s : ℝ) :=
  energy2 r s - η*signal r s (sig T)*score r s

def learnable (T L r s : ℝ) : Prop :=
  1/4 ≤ T ∧ T ≤ 1/2 ∧ 0 < L ∧ L^2 ≤ 2*T ∧ L ≤ r ∧ 0 ≤ s ∧
  |score r s| ≤ 1 ∧ r*s ≤ 1/2

def lowerRate (η L : ℝ) := η*smallSlope*(3/4)*L^2

def pair_energy_stmt : Prop :=
  ∀ T L r s : ℝ, learnable T L r s →
    L^2 ≤ energy2 r s ∧ energy2 r s ≤ Real.sqrt 5 ∧
    2*|score r s| ≤ energy2 r s

theorem pair_energy : pair_energy_stmt := by
  intro T L r s h
  obtain ⟨_,_,p,_,u,b,hz,m⟩ := h
  have su := abs_le.mp hz
  have k : (score r s)^2 ≤ 1 := by nlinarith [su.1,su.2]
  have w : (r*s)^2 ≤ 1/4 := by nlinarith [mul_nonneg (p.le.trans u) b]
  unfold energy2
  refine ⟨?_,?_,?_⟩
  · nlinarith
  · have idn : (r^2+s^2)^2 = 4*((score r s)^2+(r*s)^2) := by unfold score; ring
    apply Real.le_sqrt (by positivity) (by norm_num) |>.mpr
    linarith
  · have e : |score r s| ≤ (r^2+s^2)/2 := by
      rw [abs_le]
      unfold score
      constructor <;> nlinarith
    linarith

lemma sig_label (T : ℝ) : Label (sig T) :=
  ⟨(sigmoid_bounds T).1.le,(sigmoid_bounds T).2.1.le⟩

def adjusted_range_stmt : Prop :=
  ∀ η T L r s : ℝ, Rate η → learnable T L r s →
    (3/4)*L^2 ≤ adjusted η T r s ∧ adjusted η T r s ≤ 15/4

theorem adjusted_range : adjusted_range_stmt := by
  intro η T L r s h a
  obtain ⟨u,v,b⟩ := pair_energy T L r s a
  have z : Real.sqrt 5 ≤ 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  obtain ⟨l,m,_⟩ := factor_bounds η (sig T) r s h (sig_label T)
  have i : |signal r s (sig T)| ≤ 1 := abs_le.mpr ⟨l,m⟩
  have e : |η*signal r s (sig T)*score r s| ≤ energy2 r s/4 := by
    rw [abs_mul,abs_mul,abs_of_pos h.1]
    calc
      _ ≤ 1/2 * 1 * |score r s| := by gcongr; exact h.2
      _ ≤ _ := by linarith
  obtain ⟨j,k⟩ := abs_le.mp e
  unfold adjusted
  constructor <;> linarith

def learning_step_stmt : Prop :=
  ∀ η T L r s : ℝ, Rate η → learnable T L r s →
    ∃ k : ℝ, 0 < lowerRate η L ∧ lowerRate η L ≤ k ∧ k ≤ 1/2 ∧
      score (grow η (sig T) r s*r) (drop η (sig T) r s*s) =
        (1-k)*score r s+k*T

theorem learning_step : learning_step_stmt := by
  intro η T L r s h a
  obtain ⟨u,v⟩ := adjusted_range η T L r s h a
  obtain ⟨l,m,p,_,_,_,w,_⟩ := a
  obtain ⟨x,y⟩ := abs_le.mp w
  obtain ⟨c,b,d,e,t⟩ := sigmoid_secant (score r s) T
  have f := t x y (by linarith) (by linarith)
  have hp := h.1
  have hs := small_pos
  have k : 0 ≤ adjusted η T r s := (show 0 ≤ (3/4:ℝ)*L^2 by positivity).trans u
  refine ⟨η*c*adjusted η T r s,?_,?_,?_,?_⟩
  · unfold lowerRate
    positivity
  · rw [lowerRate,mul_assoc (η*smallSlope)]
    gcongr
  · calc
      _ ≤ (1/2:ℝ) * (1/4) * (15/4) := by gcongr; exact h.2
      _ ≤ _ := by norm_num
  · rw [(diagonal_identities _ _ _ _).2.2.2]
    change score r s - η*signal r s (sig T)*adjusted η T r s = _
    unfold signal
    rw [e]
    ring

def learning_invariance_stmt : Prop :=
  ∀ η T L r s : ℝ, Rate η → learnable T L r s →
    let x := grow η (sig T) r s * r
    let y := drop η (sig T) r s * s
    learnable T L x y ∧
      |score x y-T| ≤ (1-lowerRate η L) * |score r s-T|

theorem learning_invariance : learning_invariance_stmt := by
  intro η T L r s h a x y
  obtain ⟨k,p,u,v,e⟩ := learning_step η T L r s h a
  obtain ⟨l,m,b,c,d,f,w,j⟩ := a
  obtain ⟨g,t,q⟩ := pair_shrinks η (sig T) r s h (sig_label T) (b.le.trans d) f
  have hk : 0 ≤ k := p.le.trans u
  have ho : 0 ≤ 1-k := by linarith
  change score x y = _ at e
  refine ⟨⟨l,m,b,c,?_,t,?_,q.trans j⟩,?_⟩
  · rcases le_total (score r s) T with ht|ht
    · have z : signal r s (sig T) ≤ 0 :=
        sub_nonpos.mpr (StrictMono.monotone sigmoid_mono ht)
      have o : 1 ≤ grow η (sig T) r s := by
        unfold grow
        linarith only [mul_nonpos_of_nonneg_of_nonpos h.1.le z]
      exact d.trans (le_mul_of_one_le_left (b.le.trans d) o)
    · have low : T ≤ score x y := by
        linarith only [e,mul_le_mul_of_nonneg_left ht ho]
      unfold score at low
      have up : L^2 ≤ x^2 := by nlinarith
      nlinarith [show 0 ≤ x from g]
  · rw [e,abs_le]
    obtain ⟨i,o⟩ := abs_le.mp w
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left i ho,
      mul_le_mul_of_nonneg_left (by linarith : -1 ≤ T) hk],
      by linarith only [mul_le_mul_of_nonneg_left o ho,
      mul_le_mul_of_nonneg_left (by linarith : T ≤ 1) hk]⟩
  · rw [show score x y-T = (1-k)*(score r s-T) by linarith only [e],
      abs_mul, abs_of_nonneg ho]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

def diagonal_rate_stmt : Prop :=
  ∀ (η T L : ℝ) (R S : ℕ → ℝ), Rate η → learnable T L (R 0) (S 0) →
    Trajectory η (fun _ => sig T) R S →
    ∀ n, learnable T L (R n) (S n) ∧
      |score (R n) (S n)-T| ≤ (1-lowerRate η L)^n * |score (R 0) (S 0)-T|

theorem diagonal_rate : diagonal_rate_stmt := by
  intro η T L R S h a o n
  induction n with
  | zero => exact ⟨a, by simp⟩
  | succ n ih =>
    obtain ⟨_,e,f⟩ := o.2.2 n
    obtain ⟨u,v⟩ := learning_invariance η T L _ _ h ih.1
    obtain ⟨_,_,j,l,_⟩ := learning_step η T L _ _ h a
    rw [e,f,pow_succ',mul_assoc]
    exact ⟨u,v.trans (mul_le_mul_of_nonneg_left ih.2 (by linarith))⟩

def restart_level_stmt : Prop :=
  ∀ T r s : ℝ, 1/4 ≤ T → T ≤ 1/2 → 0 < r → 0 ≤ s → |score r s| ≤ 1 → r*s ≤ 1/2 →
    learnable T (min r (1/2)) r s

theorem restart_level : restart_level_stmt := by
  intro T r s u v a b p k
  have e : 0 < min r (1/2) := by positivity
  refine ⟨u,v,e,?_,min_le_left _ _,b,p,k⟩
  nlinarith [min_le_right r (1/2)]

def exact_training_stmt : Prop :=
  ∀ (η T : ℝ) (R S : ℕ → ℝ), Rate η → 1/4 ≤ T → T ≤ 1/2 →
    Trajectory η (fun _ => sig T) R S →
    |score (R 0) (S 0)| ≤ 1 → R 0*S 0 ≤ 1/2 →
    (Filter.Tendsto (fun n => score (R n) (S n)) Filter.atTop (nhds T) ↔ 0 < R 0)

theorem exact_training : exact_training_stmt := by
  intro η T R S h u v o a b
  constructor
  · intro z
    by_contra! hz
    have w := le_antisymm hz o.1
    obtain ⟨n,hn⟩ := (z.eventually_const_lt (by linarith : 0 < T)).exists
    have m := (trajectory_bounds _ _ _ _ h o n).2.2.2.1.mpr w
    change 0 < score (R n) (S n) at hn
    rw [score,m] at hn
    nlinarith
  · intro p
    let L := min (R 0) (1/2)
    have k := restart_level T _ _ u v p o.2.1 a b
    obtain ⟨_,q,m,j,_⟩ := learning_step _ _ _ _ _ h k
    have z := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by linarith : 0 ≤ 1-lowerRate η L) (by linarith)).mul_const |score (R 0) (S 0)-T|
    rw [zero_mul] at z
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [z.eventually_lt_const he] with n hn
    rw [Real.dist_eq]
    exact (diagonal_rate _ _ _ _ _ h k o n).2.trans_lt hn

def warm_factor (η T : ℝ) := 1 + η*(sig T-sig (T/2))

def warm_growth_stmt : Prop :=
  ∀ η T r s : ℝ, Rate η → 0 < T → 0 ≤ r → score r s ≤ T/2 →
    1 < warm_factor η T ∧ warm_factor η T*r ≤ grow η (sig T) r s*r

theorem warm_growth : warm_growth_stmt := by
  intro η T r s h v p u
  have w := StrictMono.monotone sigmoid_mono u
  have e := StrictMono.monotone sigmoid_mono (by linarith : T/2 ≤ T)
  have f : sig (T/2) < sig T := sigmoid_mono (by linarith)
  unfold warm_factor grow signal
  constructor
  · linarith [mul_pos h.1 (sub_pos.mpr f)]
  · exact mul_le_mul_of_nonneg_right
      (by linarith only [mul_le_mul_of_nonneg_left w h.1.le]) p

def warm_time_stmt : Prop :=
  ∀ (η T L : ℝ) (R S : ℕ → ℝ), Rate η → learnable T L (R 0) (S 0) →
    Trajectory η (fun _ => sig T) R S →
    ∀ n, (∀ j < n, score (R j) (S j) ≤ T/2) →
      n * Real.log (warm_factor η T) ≤ Real.log 2 - Real.log (R 0)

theorem warm_time : warm_time_stmt := by
  intro η T L R S h k o n z
  have ha : 0 < T := by linarith [k.1]
  have p := k.2.2.1.trans_le k.2.2.2.2.1
  have a (j : ℕ) := (trajectory_bounds η _ R S h o j).1
  have u := (warm_growth η T 0 0 h ha le_rfl (by unfold score; linarith)).1
  have m : 0 < warm_factor η T := by linarith
  have growN : (warm_factor η T)^n * R 0 ≤ R n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have r := (o.2.2 n).2.1
      rw [pow_succ',mul_assoc,r]
      apply le_trans (mul_le_mul_of_nonneg_left (ih (fun i hi => z i (by omega))) m.le)
      exact (warm_growth η T _ _ h ha (a n) (z n (by omega))).2
  have e := (pair_energy _ _ _ _ (diagonal_rate _ _ _ _ _ h k o n).1).2.1
  have f : R n ≤ 2 := by
    unfold energy2 at e
    have l : Real.sqrt 5 ≤ 3 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
    nlinarith [sq_nonneg (S n)]
  have b := Real.log_le_log (by positivity) (growN.trans f)
  rw [Real.log_mul (pow_pos m n).ne' p.ne',Real.log_pow] at b
  linarith

def centered (x : ℝ) := sig x - 1/2

def odd_prediction_stmt : Prop := ∀ x : ℝ, centered (-x) = -centered x

theorem odd_prediction : odd_prediction_stmt := by
  intro x
  unfold centered sig
  rw [Real.exp_neg]
  have := Real.exp_pos x
  field_simp
  ring

def prediction_square_stmt : Prop :=
  ∀ x : ℝ, (centered x)^2 ≤ x^2/16 ∧ (0 < x → 0 < centered x)

theorem prediction_square : prediction_square_stmt := by
  intro x
  obtain ⟨c,p,q,e,_⟩ := sigmoid_secant x 0
  rw [sig_zero,sub_zero] at e
  unfold centered
  rw [e,mul_pow]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right (show c^2 ≤ 1/16 by nlinarith) (sq_nonneg x)]
  · exact fun h => mul_pos p h

section Coordinates
variable {I D : Type} [Fintype I] [Fintype D]

def dot (x y : D → ℝ) := ∑ j, x j * y j
def sqNorm (x : D → ℝ) := ∑ j, x j ^ 2

def Isotropic (P : Law I) (X : I → D → ℝ) (b : ℝ) : Prop :=
  ∀ j k, avg P (fun i => X i j * X i k) = if j = k then b else 0

def Symmetric (P : Law I) (X : I → D → ℝ) : Prop :=
  ∃ e : I ≃ I, (∀ i, P.p (e i) = P.p i) ∧ ∀ i j, X (e i) j = - X i j

lemma avg_sum (P : Law I) (X : D → I → ℝ) :
    avg P (fun i => ∑ j, X j i) = ∑ j, avg P (X j) := by
  simp only [avg,mul_sum]
  rw [sum_comm]

lemma dot_square (x y : D → ℝ) :
    dot x y ^ 2 = ∑ j, ∑ k, x j*x k*(y j*y k) := by
  unfold dot
  rw [sq,sum_mul]
  refine sum_congr rfl (fun j _ => ?_)
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end Coordinates

def second_isotropic_stmt : Prop :=
  ∀ {I D : Type} [Fintype I] [Fintype D] (P : Law I) (X : I → D → ℝ) (b : ℝ),
    Isotropic P X b → ∀ y : D → ℝ, avg P (fun i => dot (X i) y ^ 2) = b * sqNorm y

theorem second_isotropic : second_isotropic_stmt := by
  intro I D _ _ P X b h y
  unfold Isotropic at h
  simp only [dot_square,avg_sum,avg_mul,h,sqNorm,mul_sum]
  refine sum_congr rfl (fun j _ => ?_)
  rw [sum_eq_single j]
  · simp [sq]
  · intro k _ hn
    simp [Ne.symm hn]
  · simp

def dimension_scale_stmt : Prop :=
  ∀ {I D : Type} [Fintype I] [Fintype D] (P : Law I) (X : I → D → ℝ) (b : ℝ),
    Isotropic P X b → (Fintype.card D : ℝ) * b = avg P (fun i => sqNorm (X i))

theorem dimension_scale : dimension_scale_stmt := by
  intro I D _ _ P X b h
  unfold Isotropic at h
  simp [sqNorm,sq,avg_sum,h]

def odd_average_stmt : Prop :=
  ∀ {I D : Type} [Fintype I] [Fintype D] (P : Law I) (X : I → D → ℝ),
    Symmetric P X → ∀ y : D → ℝ, avg P (fun i => centered (dot (X i) y)) = 0

theorem odd_average : odd_average_stmt := by
  intro I D _ _ P X h y
  obtain ⟨e,hw,hx⟩ := h
  let f (i : I) := P.p i * centered (dot (X i) y)
  have m : ∀ i, f (e i) = -f i := by
    intro i
    have u : dot (X (e i)) y = -dot (X i) y := by simp only [dot,hx,neg_mul,sum_neg_distrib]
    unfold f
    rw [hw,u,odd_prediction,mul_neg]
  have k := Equiv.sum_comp e f
  simp only [m,sum_neg_distrib] at k
  change ∑ i, f i = 0
  linarith

def one_reset_stmt : Prop :=
  ∀ {I D : Type} [Fintype I] [Fintype D] (P : Law I) (X : I → D → ℝ) (b : ℝ)
    (y : D → ℝ), Isotropic P X b → Symmetric P X →
    (∀ i, sqNorm (X i) ≤ Real.sqrt 5) → sqNorm y ≤ Real.sqrt 5 →
    0 < Fintype.card D →
    avg P (fun i => centered (dot (X i) y)) = 0 ∧
      avg P (fun i => centered (dot (X i) y)^2) ≤ 5/(16*Fintype.card D)

theorem one_reset : one_reset_stmt := by
  intro I D _ _ P X b y h k hx hy hd
  refine ⟨odd_average P X k y,?_⟩
  have u : (Fintype.card D:ℝ)*b ≤ Real.sqrt 5 :=
    (dimension_scale P X b h).le.trans (avg_upper hx)
  have hp : 0 < (Fintype.card D:ℝ) := by exact_mod_cast hd
  have a : 0 ≤ sqNorm y := sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ ≤ avg P (fun i => dot (X i) y ^ 2 * (1/16)) := by
      apply avg_mono
      intro i
      rw [← div_eq_mul_one_div]
      exact (prediction_square _).1
    _ ≤ _ := by
      rw [avg_mul,second_isotropic P X b h,le_div_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right u a,
        mul_le_mul_of_nonneg_left hy (Real.sqrt_nonneg 5),Real.mul_self_sqrt (by norm_num : 0 ≤ (5:ℝ))]

def predictionRisk {I : Type} [Fintype I] (P : Law I) (X : I → ℝ) (y : ℝ) :=
  avg P (fun i => (1/2 + X i - y)^2)

def worstCost (m v b : ℝ) := v-b+|m|

def risk_expansion_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (P : Law I) (X : I → ℝ) (y : ℝ),
    predictionRisk P X y =
      (1/2-y)^2 + avg P (fun i => X i ^ 2) + (1-2*y)*avg P X

theorem risk_expansion : risk_expansion_stmt := by
  intro I _ P X y
  have e : (fun i => (1/2+X i-y)^2) =
      fun i => (1/2-y)^2 + X i^2 + (1-2*y)*X i := by
    funext i
    ring
  rw [predictionRisk,e,avg_add,avg_scale,avg_add,avg_const]

def excess_risk_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (P : Law I) (Q : Law J)
    (X : I → ℝ) (Y : J → ℝ), avg Q Y = 0 → ∀ y : ℝ,
    predictionRisk P X y - predictionRisk Q Y y =
    avg P (fun i => X i^2) - avg Q (fun i => Y i^2) + (1-2*y)*avg P X

theorem excess_risk : excess_risk_stmt := by
  intro I J _ _ P Q X Y hz y
  rw [risk_expansion,risk_expansion,hz]
  ring

def worst_point_stmt : Prop :=
  ∀ m v b : ℝ, (∀ y, Label y → v-b+(1-2*y)*m ≤ worstCost m v b) ∧
    ∃ y : ℝ, Label y ∧ v-b+(1-2*y)*m = worstCost m v b

theorem worst_point : worst_point_stmt := by
  intro m v b
  unfold worstCost
  rcases le_total 0 m with h|h
  · rw [abs_of_nonneg h]
    exact ⟨fun y hy => by linarith [mul_nonneg hy.1 h], 0, by norm_num [Label], by ring⟩
  · rw [abs_of_nonpos h]
    exact ⟨fun y hy => by nlinarith [hy.2], 1, by norm_num [Label], by ring⟩

def spike {I : Type} [Fintype I] (i : I) : Law I where
  p := fun j => if j = i then 1 else 0
  nonneg := by intro j; split <;> norm_num
  total := by simp

lemma spike_avg {I : Type} [Fintype I] (i : I) (x : I → ℝ) :
    avg (spike i) x = x i := by simp [avg,spike]

def uniform_test_stmt : Prop :=
  ∀ {C : Type} [Fintype C] (m v b : C → ℝ) (ξ : ℝ),
    (∀ (μ : Law C) (y : C → ℝ), (∀ i, Label (y i)) →
      avg μ (fun i => v i-b i+(1-2*y i)*m i) ≤ ξ) ↔
    ∀ i, worstCost (m i) (v i) (b i) ≤ ξ

theorem uniform_test : uniform_test_stmt := by
  intro C _ m v b ξ
  constructor
  · intro k i
    obtain ⟨y,hy,e⟩ := (worst_point (m i) (v i) (b i)).2
    have q := k (spike i) (fun _ => y) (fun _ => hy)
    rw [spike_avg] at q
    rwa [← e]
  · intro h μ y hy
    exact avg_upper fun i => ((worst_point _ _ _).1 (y i) (hy i)).trans (h i)

def independent_prediction_stmt : Prop :=
  ∀ {I J D : Type} [Fintype I] [Fintype J] [Fintype D] (P : Law I) (Q : Law J)
    (X : I → D → ℝ) (Y : J → D → ℝ) (b : ℝ), Isotropic P X b → Symmetric P X →
    (∀ i, sqNorm (X i) ≤ Real.sqrt 5) → (∀ j, sqNorm (Y j) ≤ Real.sqrt 5) →
    0 < Fintype.card D →
      avg Q (fun j => avg P (fun i => centered (dot (X i) (Y j)))) = 0 ∧
      avg Q (fun j => avg P (fun i => centered (dot (X i) (Y j))^2)) ≤
        5/(16*Fintype.card D)

theorem independent_prediction : independent_prediction_stmt := by
  intro I J D _ _ _ P Q X Y b h k hx hy hd
  have m := fun j => one_reset P X b (Y j) h k hx (hy j) hd
  constructor
  · have e : (fun j => avg P (fun i => centered (dot (X i) (Y j)))) = fun _ : J => (0:ℝ) :=
      funext fun j => (m j).1
    rw [e,avg_const]
  · exact avg_upper fun j => (m j).2

section Cover
variable {I C : Type} [Fintype C]

structure Intervention (I C : Type) where
  left : C → I
  right : C → I
  off : ∀ i, left i ≠ right i
  mandatory : Finset I
  keep : C → ℝ
  fresh : C → ℝ
  fresh_nonneg : ∀ i, 0 ≤ fresh i
  mixed : Finset I → C → ℝ
  slack : ℝ
  bound : ∀ S i, mixed S i ≤ slack

def touched (U : Intervention I C) (S : Finset I) (i : C) :=
  U.left i ∈ S ∨ U.right i ∈ S

def shiftMean (U : Intervention I C) (S : Finset I) (i : C) :=
  if touched U S i then 0 else U.keep i

def shiftSquare (U : Intervention I C) (S : Finset I) (i : C) :=
  if touched U S i then U.mixed S i else (U.keep i)^2

def certified (U : Intervention I C) (ξ : ℝ) (S : Finset I) : Prop :=
  U.mandatory ⊆ S ∧ ∀ (μ : Law C) (y : C → ℝ), (∀ i, Label (y i)) →
    avg μ (fun i => shiftSquare U S i - U.fresh i + (1-2*y i)*shiftMean U S i) ≤ ξ

def harmful (U : Intervention I C) (ξ : ℝ) (i : C) : Prop :=
  ¬ touched U U.mandatory i ∧ ξ < (U.keep i)^2 - U.fresh i + |U.keep i|

def covers (U : Intervention I C) (ξ : ℝ) (T : Finset I) : Prop :=
  ∀ i, harmful U ξ i → touched U T i

end Cover

def reset_equivalence_stmt : Prop :=
  ∀ {I C : Type} [Fintype C] (U : Intervention I C) (ξ : ℝ) (S : Finset I),
    U.slack ≤ ξ →
    (certified U ξ S ↔ U.mandatory ⊆ S ∧ covers U ξ (S \ U.mandatory))

theorem reset_equivalence : reset_equivalence_stmt := by
  intro I C _ U ξ S h
  rw [certified,uniform_test]
  constructor
  · rintro ⟨m,z⟩
    refine ⟨m,?_⟩
    intro i hk
    have u := z i
    obtain ⟨p,q⟩ := hk
    have v : touched U S i := by
      by_contra hn
      simp only [worstCost,shiftMean,shiftSquare,if_neg hn] at u
      exact (not_lt.mpr u) q
    rcases v with a|a
    · exact Or.inl (mem_sdiff.mpr ⟨a,fun b => p (Or.inl b)⟩)
    · exact Or.inr (mem_sdiff.mpr ⟨a,fun b => p (Or.inr b)⟩)
  · rintro ⟨m,z⟩
    refine ⟨m,?_⟩
    intro i
    by_cases p : touched U S i
    · simp only [worstCost,shiftMean,shiftSquare,if_pos p,abs_zero,add_zero]
      linarith [U.bound S i,U.fresh_nonneg i]
    · simp only [worstCost,shiftMean,shiftSquare,if_neg p]
      by_contra! q
      have d : ¬ touched U U.mandatory i := by
        rintro (v|v)
        · exact p (Or.inl (m v))
        · exact p (Or.inr (m v))
      rcases z i ⟨d,q⟩ with a|a
      · exact p (Or.inl (mem_sdiff.mp a).1)
      · exact p (Or.inr (mem_sdiff.mp a).1)

def minimum_resets_stmt : Prop :=
  ∀ {I C : Type} [Fintype C] (U : Intervention I C) (ξ : ℝ) (k : ℕ),
    U.slack ≤ ξ →
    ((∃ S, certified U ξ S ∧ S.card ≤ U.mandatory.card + k) ↔
      ∃ T, covers U ξ T ∧ T.card ≤ k)

theorem minimum_resets : minimum_resets_stmt := by
  intro I C _ U ξ k h
  constructor
  · rintro ⟨S,z,b⟩
    obtain ⟨m,v⟩ := (reset_equivalence U ξ S h).mp z
    exact ⟨S \ U.mandatory,v,by rw [card_sdiff_of_subset m]; omega⟩
  · rintro ⟨T,v,b⟩
    refine ⟨U.mandatory ∪ T,(reset_equivalence U ξ _ h).mpr ⟨subset_union_left,?_⟩,
      (card_union_le _ _).trans (Nat.add_le_add_left b _)⟩
    intro i p
    rcases v i p with x|x
    · exact Or.inl (mem_sdiff.mpr ⟨mem_union_right _ x,fun w => p.1 (Or.inl w)⟩)
    · exact Or.inr (mem_sdiff.mpr ⟨mem_union_right _ x,fun w => p.1 (Or.inr w)⟩)

def one_survivor_stmt : Prop :=
  ∀ {I C : Type} [Fintype C] (U : Intervention I C) (S : Finset I) (j : I),
    U.mandatory ⊆ S → (∀ i, i ≠ j → i ∈ S) → certified U U.slack S

theorem one_survivor : one_survivor_stmt := by
  intro I C _ U S j m u
  refine (reset_equivalence U _ _ le_rfl).mpr ⟨m,?_⟩
  intro i v
  by_cases h : U.left i = j
  · have k : U.right i ≠ j := fun b => U.off i (h.trans b.symm)
    exact Or.inr (mem_sdiff.mpr ⟨u _ k,fun w => v.1 (Or.inr w)⟩)
  · exact Or.inl (mem_sdiff.mpr ⟨u _ h,fun w => v.1 (Or.inl w)⟩)

section Graph
variable {I : Type} [Fintype I]

def tag (E : I → I → Prop) (p i : I) : ℝ := if E p i then 1 else 0
def rowPart (i : I) (p : I × I) : ℝ := if p.1 = i then 1 else 0
def inPart (E : I → I → Prop) (i : I) (p : I × I) : ℝ :=
  if p.2 = i then tag E p.1 i else 0
def fillPart (E : I → I → Prop) (i : I) (p : I × I) : ℝ :=
  if p.2 = i then Real.sqrt (3 - tag E p.1 i ^ 2) else 0

def word (E : I → I → Prop) (i : I) : (I × I) ⊕ (I × I) → ℝ :=
  Sum.elim (fun p => rowPart i p + inPart E i p) (fillPart E i)

lemma cross_entry (E : I → I → Prop) (i j : I) :
    dot (rowPart i) (inPart E j) = tag E i j := by
  simp [dot,Fintype.sum_prod_type,rowPart,inPart,ite_mul,mul_ite]

lemma dot_symm {D : Type} [Fintype D] (x y : D → ℝ) : dot x y = dot y x := by
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma diagonal_row (i : I) : dot (rowPart i) (rowPart i) = Fintype.card I := by
  simp [dot,Fintype.sum_prod_type,rowPart]

lemma matching_column (E : I → I → Prop) (i : I) :
    dot (inPart E i) (inPart E i) + dot (fillPart E i) (fillPart E i) =
      3*(Fintype.card I:ℝ) := by
  have k : ∀ x, 0 ≤ 3 - tag E x i ^ 2 := by
    intro x
    unfold tag
    split <;> norm_num
  have h : (∑ x, (tag E x i * tag E x i +
      Real.sqrt (3-tag E x i^2) * Real.sqrt (3-tag E x i^2))) = ∑ _x : I, (3:ℝ) := by
    apply sum_congr rfl
    intro x _
    rw [Real.mul_self_sqrt (k x)]
    ring
  simp only [dot,Fintype.sum_prod_type, inPart,fillPart]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero]
  simp [← sum_add_distrib] at *
  simpa [mul_comm] using h

lemma off_row (i j : I) (hne : i ≠ j) : dot (rowPart i) (rowPart j) = 0 := by
  apply sum_eq_zero
  intro p _
  by_cases h : p.1 = i
  · simp [rowPart,h,hne]
  · simp [rowPart,h]

lemma off_column (E : I → I → Prop) (i j : I) (hne : i ≠ j) :
    dot (inPart E i) (inPart E j) + dot (fillPart E i) (fillPart E j) = 0 := by
  unfold dot
  rw [← sum_add_distrib]
  apply sum_eq_zero
  intro p _
  by_cases h : p.2 = i
  · simp [inPart,fillPart,h,hne]
  · simp [inPart,fillPart,h]

lemma graph_split (E : I → I → Prop) (i j : I) :
    dot (word E i) (word E j) = dot (rowPart i) (rowPart j) +
    tag E i j + tag E j i +
    (dot (inPart E i) (inPart E j)+dot (fillPart E i) (fillPart E j)) := by
  rw [← cross_entry,← cross_entry E j i,dot_symm (rowPart j)]
  simp only [dot,word,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mul_add,add_mul,
    sum_add_distrib]
  ring

end Graph

def realize {I : Type} [Fintype I] (E : I → I → Prop) (i : I) :=
  fun p => word E i p / Real.sqrt (8*(Fintype.card I:ℝ))

def graph_score_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (E : I → I → Prop), (∀ i, ¬ E i i) →
    (∀ i j, E i j → E j i) →
    ∀ i j, dot (realize E i) (realize E j) =
      if i = j then 1/2 else if E i j then 1/(4*(Fintype.card I:ℝ)) else 0

theorem graph_score : graph_score_stmt := by
  intro I _ E hn hs i j
  have co : (0:ℝ) < Fintype.card I := by
    haveI : Nonempty I := ⟨i⟩
    exact_mod_cast (Fintype.card_pos (α:=I))
  have b : dot (realize E i) (realize E j) =
      dot (word E i) (word E j)/(8*(Fintype.card I:ℝ)) := by
    simp only [dot,realize,div_mul_div_comm,Real.mul_self_sqrt
      (show (0:ℝ) ≤ 8*Fintype.card I by positivity),sum_div]
  rw [b,graph_split]
  by_cases eq : i = j
  · subst j
    rw [diagonal_row,matching_column]
    simp only [if_true,tag,if_neg (hn i)]
    field_simp
    ring
  · rw [off_row _ _ eq,off_column _ _ _ eq,if_neg eq]
    by_cases k : E i j
    · simp only [tag,if_pos k,if_pos (hs i j k)]
      field_simp
      ring
    · simp [tag,k,mt (hs j i) k]

def arbitrary_graph_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (E : I → I → Prop),
    0 < Fintype.card I → (∀ i, ¬ E i i) → (∀ i j, E i j → E j i) →
    ∃ ε : ℝ, 0 < ε ∧ ∀ ξ : ℝ, 0 ≤ ξ → ξ < ε →
      ∀ b : I → I → ℝ, (∀ i j, 0 ≤ b i j ∧ b i j ≤ ξ) →
      ∀ i j, i ≠ j →
        (E i j ↔ ξ < worstCost (centered (dot (realize E i) (realize E j)))
          (centered (dot (realize E i) (realize E j))^2) (b i j))

theorem arbitrary_graph : arbitrary_graph_stmt := by
  intro I _ E n hn hs
  have v : 0 < (Fintype.card I : ℝ) := by exact_mod_cast n
  let a := centered (1/(4*(Fintype.card I:ℝ)))
  have p : 0 < a := (prediction_square _).2 (by positivity)
  refine ⟨a/2,by positivity,?_⟩
  intro ξ h k b hb i j u
  rw [graph_score E hn hs,if_neg u,worstCost]
  by_cases z : E i j
  · rw [if_pos z]
    have nz := (hb i j).2
    change E i j ↔ ξ < a^2 - b i j + |a|
    rw [abs_of_pos p]
    exact ⟨fun _ => by linarith [sq_nonneg a],fun _ => z⟩
  · rw [if_neg z,centered,sig_zero,sub_self,abs_zero]
    exact ⟨fun q => (z q).elim,fun q => by linarith [(hb i j).1]⟩

def vector3 (i j : Fin 3) : ℝ :=
  if i = 0 then (if j = 0 then Real.sqrt 2 / 2 else 0)
  else if i = 1 then
    (if j = 0 then Real.sqrt 2 / 4 else if j = 1 then Real.sqrt 6 / 4 else 0)
  else if j = 2 then Real.sqrt 2 / 2 else 0

def fullGram : Matrix (Fin 3) (Fin 3) ℝ := fun i j => dot (vector3 i) (vector3 j)

def scaledGram (s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => (if i = 2 then s else 1) * (if j = 2 then s else 1) * fullGram i j

def three_logits_stmt : Prop :=
  ∀ i j : Fin 3, fullGram i j =
    if i = j then 1/2 else if i = 2 ∨ j = 2 then 0 else 1/4

theorem three_logits : three_logits_stmt := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [fullGram,dot,Fin.sum_univ_three,Fin.ext_iff,vector3] <;>
    norm_num <;>
    linarith only [Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ)),
      Real.sq_sqrt (by norm_num : 0 ≤ (6:ℝ))]

def rank_returns_stmt : Prop :=
  (scaledGram 0).det = 0 ∧ (∀ s : ℝ, (scaledGram s).det = 3*s^2/32) ∧
    fullGram.det = 3/32 ∧ (∀ i, fullGram i i = 1/2) ∧
    (∀ s : ℝ, scaledGram s 0 1 = 1/4)

theorem rank_returns : rank_returns_stmt := by
  have h : ∀ s : ℝ, (scaledGram s).det = 3*s^2/32 := by
    intro s
    rw [Matrix.det_fin_three]
    simp only [scaledGram]
    simp_rw [show ∀ i j, fullGram i j =
      if i = j then 1/2 else if i = 2 ∨ j = 2 then 0 else 1/4 from three_logits]
    norm_num [Fin.ext_iff]
    ring
  have i : scaledGram 1 = fullGram := by ext; simp [scaledGram]
  refine ⟨by rw [h]; norm_num,h,by rw [← i,h]; norm_num,?_,?_⟩
  · intro j
    rw [three_logits,if_pos rfl]
  · intro s
    rw [scaledGram,three_logits]
    norm_num [Fin.ext_iff]

def failed_fresh_comparison_stmt : Prop :=
  ∀ d s b : ℝ, 200 ≤ d → b ≤ 5/(16*d) →
    1/1000 ≤ (sig (scaledGram s 0 1)-1/2)^2 - b

theorem failed_fresh_comparison : failed_fresh_comparison_stmt := by
  intro d s b hd hb
  have p : 0 < d := by linarith
  have e := Real.add_one_le_exp (1/4)
  have h : 1/18 ≤ sig (1/4)-1/2 := by
    rw [le_sub_iff_add_le,sig,le_div_iff₀ (by positivity)]
    linarith
  have k : b ≤ 5/(16*200) := hb.trans (by gcongr)
  rw [rank_returns.2.2.2.2 s]
  nlinarith

def realized_shift_stmt : Prop :=
  ∃ x : Fin 3 → Fin 3 → ℝ, (∀ i, dot (x i) (x i) = 1/2) ∧
    ∀ i j, i ≠ j → sig (dot (x i) (x j)) = 1/2

theorem realized_shift : realized_shift_stmt := by
  refine ⟨fun i j => if j = i then Real.sqrt 2/2 else 0,?_,?_⟩
  · intro i
    have h := Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))
    fin_cases i <;> norm_num [dot,Fin.sum_univ_three] <;> linarith
  · intro i j h
    have e : dot (fun l => if l = i then Real.sqrt 2/2 else 0)
        (fun l => if l = j then Real.sqrt 2/2 else 0) = 0 := by
      apply sum_eq_zero
      intro l _
      by_cases q : l = i
      · simp [q,h]
      · simp [q]
    rw [e,sig_zero]

def moment_root_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (P : Law I) (X : I → ℝ),
    (∀ i, 0 < X i) → drift P X < 0 → (∃ i, 0 < P.p i ∧ 1 < X i) →
    ∃ κ : ℝ, 0 < κ ∧ moment P X κ = 1

theorem moment_root : moment_root_stmt := by
  intro I _ P X p h k
  obtain ⟨i,a,b⟩ := k
  have hp : ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < t ∧ t < 1 :=
    Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨t,⟨l,u⟩,m⟩ := (hp.and (moment_small P X p h)).exists
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/P.p i) b
  have w : 1 ≤ moment P X (n+1) := by
    have q : 1 < P.p i * X i ^ n := (div_lt_iff₀' a).mp hn
    have e : 1 ≤ P.p i * (X i ^ ((n:ℝ)+1)) := by
      apply q.le.trans
      rw [← Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_left (Real.rpow_lt_rpow_of_exponent_lt b (by linarith)).le a.le
    exact e.trans (single_le_sum (f:=fun j => P.p j * X j ^ ((n:ℝ)+1))
      (fun j _ => mul_nonneg (P.nonneg j) (Real.rpow_nonneg (p j).le _)) (mem_univ i))
  have co : Continuous (moment P X) :=
    continuous_finset_sum _ fun j _ => continuous_const.mul (Real.continuous_const_rpow (p j).ne')
  have ht : t ≤ (n:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  obtain ⟨κ,⟨z,_⟩,e⟩ := intermediate_value_Icc ht co.continuousOn (show
    (1:ℝ) ∈ Set.Icc (moment P X t) (moment P X (n+1)) from ⟨m.le,w⟩)
  exact ⟨κ,l.trans_le z,e⟩

def moment_support_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (P : Law I) (X : I → ℝ) (κ t : ℝ),
    (∀ i, 0 < X i) → (∃ i, 0 < P.p i ∧ 1 < X i) → t ≠ 0 →
    moment P X κ + t * avg P (fun i => X i ^ κ * Real.log (X i)) < moment P X (κ+t)

theorem moment_support : moment_support_stmt := by
  intro I _ P X κ t h k ht
  unfold moment
  rw [← avg_scale,← avg_add]
  apply avg_lt
  · intro i
    rw [Real.rpow_add (h i),Real.rpow_def_of_pos (h i) t]
    linarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (Real.log (X i)*t))
      (Real.rpow_pos_of_pos (h i) κ).le]
  · obtain ⟨i,hp,hx⟩ := k
    refine ⟨i,hp,?_⟩
    rw [Real.rpow_add (h i),Real.rpow_def_of_pos (h i) t]
    linarith only [mul_lt_mul_of_pos_left
      (Real.add_one_lt_exp (mul_ne_zero (Real.log_pos hx).ne' ht)) (Real.rpow_pos_of_pos (h i) κ)]

def tilted_positive_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (P : Law I) (X : I → ℝ) (κ : ℝ),
    (∀ i, 0 < X i) → (∃ i, 0 < P.p i ∧ 1 < X i) → 0 < κ → moment P X κ = 1 →
    0 < avg P (fun i => X i ^ κ * Real.log (X i)) ∧
      ∀ u, κ < u → 1 < moment P X u

theorem tilted_positive : tilted_positive_stmt := by
  intro I _ P X κ h k p q
  have e := moment_support P X κ (-κ) h k (neg_ne_zero.mpr p.ne')
  have u : moment P X 0 = 1 := by simp [moment,avg,P.total]
  rw [q,add_neg_cancel,u] at e
  have v : 0 < avg P (fun i => X i ^ κ * Real.log (X i)) := by
    apply pos_of_mul_pos_right _ p.le
    linarith
  refine ⟨v,?_⟩
  intro a b
  have w := moment_support P X κ (a-κ) h k (sub_ne_zero.mpr b.ne')
  rw [add_sub_cancel,q] at w
  linarith only [w,mul_pos (sub_pos.mpr b) v]

def root_tilt_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (P : Law I) (Y : I → ℝ) (η : ℝ),
    Rate η → (∀ i, Label (Y i)) → drift P (lift η Y) < 0 →
    (∃ i, 0 < P.p i ∧ 1 < lift η Y i) →
    ∃ (κ : ℝ) (Q : Law I), 0 < κ ∧ moment P (lift η Y) κ = 1 ∧
      (∀ t : ℝ, 0 < t → moment P (lift η Y) t = 1 → t = κ) ∧
      Tilted P Q Y η κ ∧ 0 < drift Q (lift η Y) ∧
      1 < avg Q (fun i => (lift η Y i)^2)

theorem root_tilt : root_tilt_stmt := by
  intro I _ P Y η h hy hd k
  have p : ∀ i, 0 < lift η Y i := fun i => (factors h (hy i) 0 0).2.2
  obtain ⟨κ,a,b⟩ := moment_root P _ p hd k
  obtain ⟨Q,w,m⟩ := change_measure P Y η κ h hy b
  obtain ⟨v,u⟩ := tilted_positive P _ κ p k a b
  have f : 0 < drift Q (lift η Y) := by rw [drift,m]; exact v
  refine ⟨κ,Q,a,b,?_,w,f,second_moment_strict Q _ p ?_ f.le⟩
  · intro t ht e
    rcases lt_trichotomy t κ with l|l|l
    · linarith [(tilted_positive P _ t p k ht e).2 κ l]
    · exact l
    · linarith [u t l]
  · obtain ⟨i,hp,hf⟩ := k
    exact ⟨i,by rw [w]; exact mul_pos hp (Real.rpow_pos_of_pos (p i) _),hf.ne'⟩

def positive_passage_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (P : Law I) (Y : I → ℝ) (η c ρ r : ℝ),
    Rate η → (∀ i, Label (Y i)) → squareBound P Y η c ρ →
    0 < drift P (lift η Y) → 0 < r → r < ρ →
    ∀ n : ℕ, drift P (lift η Y) * n * (1-passage P Y η ρ n r) ≤
      logGap ((1+η)*ρ) r + reserve ((1+η)*ρ) c r

theorem positive_passage : positive_passage_stmt := by
  intro I _ P Y η c ρ r h hy hc hz p q n
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (budget_failure P Y η ρ n r) hz.le).trans
    (stopped_wald P Y η c ρ h hy hc n r p (q.le.trans (cap h (p.trans q))))

def small_reserve_stmt : Prop :=
  ∀ η κ c : ℝ, Rate η → 0 < κ → 0 < c →
    ∃ δ : ℝ, 0 < δ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ δ → ρ^2 ≤ 4*c ∧
      ∀ r, κ*reserve ((1+η)*ρ) c r ≤ 1/4

theorem small_reserve : small_reserve_stmt := by
  intro η κ c h k p
  refine ⟨min 1 (min c (c/(16*κ))),by positivity,?_⟩
  intro ρ u w
  obtain ⟨b,v⟩ := le_min_iff.mp w
  obtain ⟨m,z⟩ := le_min_iff.mp v
  have a : ρ^2 ≤ ρ := by nlinarith
  have s : (1+η)^2 ≤ 4 := by nlinarith [h.1,h.2]
  have l : ((1+η)*ρ)^2 ≤ 4*ρ := by
    rw [mul_pow]
    exact mul_le_mul s a (sq_nonneg _) (by norm_num)
  refine ⟨by linarith,?_⟩
  intro r
  rw [reserve,← mul_div_assoc,div_le_iff₀ p]
  rw [le_div_iff₀ (by positivity)] at z
  linarith only [z,mul_le_mul_of_nonneg_left l k.le,mul_nonneg k.le (sq_nonneg r)]

def rare_escape_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (P : Law I) (Y : I → ℝ) (η : ℝ),
    Rate η → (∀ i, Label (Y i)) → drift P (lift η Y) < 0 →
    (∃ i, 0 < P.p i ∧ 1 < lift η Y i) →
    ∃ κ δ d : ℝ, 0 < κ ∧ 0 < δ ∧ 0 < d ∧ moment P (lift η Y) κ = 1 ∧
      ∀ ρ r : ℝ, ρ ≤ δ → 0 < r → r < ρ →
        ∀ n : ℕ, ρ^κ * passage P Y η ρ n r ≤ r^κ ∧
          (4*(logGap ρ r + 10) ≤ d*n →
            r^κ/2 ≤ ((1+η)*ρ)^κ * passage P Y η ρ n r)

theorem rare_escape : rare_escape_stmt := by
  intro I _ P Y η h hy hd k
  obtain ⟨κ,Q,hk,hm,_,ht,v,u⟩ := root_tilt P Y η h hy hd k
  let c := (avg Q (fun i => (lift η Y i)^2)-1)/2
  have cp : 0 < c := by unfold c; linarith
  obtain ⟨δ,f,w⟩ := small_reserve η κ c h hk cp
  refine ⟨κ,δ,drift Q (lift η Y),hk,f,v,hm,?_⟩
  intro ρ r b p q n
  have a := p.trans q
  refine ⟨passage_power_upper P Y η κ ρ h hy hk a hm.le n _ p,?_⟩
  intro hn
  obtain ⟨m,l⟩ := w ρ a b
  have hc : squareBound Q Y η c ρ := ⟨cp,m,by unfold c; linarith⟩
  have t := positive_passage Q Y η c ρ r h hy hc v p q n
  have g := gap_cap h cp m p q
  have j : 0 < logGap ρ r := sub_pos.mpr (Real.log_lt_log p q)
  have z : 3/4 ≤ passage Q Y η ρ n r := by
    apply le_of_mul_le_mul_left _ (show 0 < drift Q (lift η Y)*n by linarith)
    linarith only [t,g,hn]
  apply le_trans _ (passage_power_lower P Q Y η κ c ρ h hy hk a ht hc n r p
    (q.le.trans (cap h a)))
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (by linarith only [z,l r]) (Real.rpow_nonneg p.le _)

def reverse_moment_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (P : Law I) (X : I → ℝ),
    (∀ i, 0 < X i) → 0 < drift P X →
    ∃ a : ℝ, 0 < a ∧ 0 < moment P X (-a) ∧ moment P X (-a) < 1

theorem reverse_moment : reverse_moment_stmt := by
  intro I _ P X p hp
  let Y := fun i => (X i)⁻¹
  have k : drift P Y < 0 := by
    simp only [drift,Y,avg,Real.log_inv,mul_neg,sum_neg_distrib]
    exact neg_neg_of_pos hp
  have u := moment_small P Y (fun i => inv_pos.mpr (p i)) k
  have t : ∀ᶠ a in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < a := self_mem_nhdsWithin
  obtain ⟨a,h,v⟩ := (t.and u).exists
  refine ⟨a,h,avg_positive (fun i => Real.rpow_pos_of_pos (p i) _),?_⟩
  have e : moment P X (-a) = moment P Y a := by
    apply congrArg (avg P)
    funext i
    exact (Real.rpow_neg (p i).le a).trans (Real.inv_rpow (p i).le a).symm
  exact e.trans_lt v

def shifted_mgf_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (P : Law I) (X : I → ℝ) (a z : ℝ),
    (∀ i, 0 < X i) →
    avg P (fun i => Real.exp (-a*(z+Real.log (X i)))) =
      Real.exp (-a*z)*moment P X (-a)

theorem shifted_mgf : shifted_mgf_stmt := by
  intro I _ P X a z p
  unfold moment
  rw [← avg_scale]
  apply congrArg (avg P)
  funext i
  rw [mul_add,Real.exp_add,Real.rpow_def_of_pos (p i),mul_comm (-a) (Real.log _)]

def positive_lower_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (P : Law I) (Y : I → ℝ) (η ρ a H : ℝ),
    Rate η → (∀ i, Label (Y i)) → 0 < ρ → 0 < a →
    ∀ (n : ℕ) (r z : ℝ), 0 < r → H ≤ z + logGap ρ r →
      H * passage P Y η ρ n r ≤ z + drift P (lift η Y)*age P Y η ρ n r +
        Real.exp (-a*z) * (moment P (lift η Y) (-a)^n/a)

theorem positive_lower : positive_lower_stmt := by
  intro I _ P Y η ρ a H h hy hp ha n
  have v : ∀ i, 0 < lift η Y i := fun i => (factors h (hy i) 0 0).2.2
  let q := moment P (lift η Y) (-a)
  have q₀ : 0 < q := avg_positive fun i => Real.rpow_pos_of_pos (v i) _
  have hit (r z : ℝ) (n : ℕ) (p : ρ ≤ r) (k : H ≤ z + logGap ρ r) :
      H * passage P Y η ρ n r ≤ z + drift P (lift η Y)*age P Y η ρ n r +
        Real.exp (-a*z) * (q^n/a) := by
    have b : age P Y η ρ n r = 0 := by cases n <;> simp [age,stopped,not_lt.mpr p]
    rw [passage_one n p,b,mul_zero,add_zero,mul_one]
    unfold logGap at k
    exact le_trans (by linarith [Real.log_le_log hp p] : H ≤ z) (le_add_of_nonneg_right (by positivity))
  induction n with
  | zero =>
    intro r z _ hw
    rcases lt_or_ge r ρ with m|m
    · simp only [passage,stopped,if_pos m,mul_zero,age,add_zero,pow_zero]
      field_simp
      linarith [Real.add_one_le_exp (-(z*a))]
    · exact hit _ _ _ m hw
  | succ n ih =>
    intro r z p hw
    rcases lt_or_ge r ρ with m|m
    · have k : avg P (fun i => H * passage P Y η ρ n (Radial η (Y i) r)) ≤
          avg P (fun i => (z + Real.log (lift η Y i)) +
            drift P (lift η Y)*age P Y η ρ n (Radial η (Y i) r) +
            Real.exp (-a*(z+Real.log (lift η Y i)))*(q^n/a)) := by
        apply avg_mono
        intro i
        obtain ⟨e,_,d,_,g⟩ := radial_bounds η _ _ _ h (hy i) p m
        apply ih _ _ e
        unfold logGap at hw ⊢
        unfold lift
        linarith only [hw,d,g]
      rw [avg_scale,avg_add,avg_add,avg_add,avg_const,avg_scale,avg_mul,
        shifted_mgf _ _ _ _ v] at k
      rw [passage_succ n m,age_succ n m,pow_succ]
      unfold q drift at k
      unfold drift
      exact k.trans (le_of_eq (by ring))
    · exact hit _ _ _ m hw

def positive_time_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (P : Law I) (Y : I → ℝ) (η : ℝ),
    Rate η → (∀ i, Label (Y i)) → 0 < drift P (lift η Y) →
    ∃ δ a q : ℝ, 0 < δ ∧ 0 < a ∧ 0 < q ∧ q < 1 ∧
      ∀ ρ r : ℝ, ρ ≤ δ → 0 < r → r < ρ →
      ∀ n : ℕ, let d := drift P (lift η Y)
      let H := logGap ρ r
      let p := passage P Y η ρ n r
      d*n*(1-p) ≤ H+10 ∧ H*p-q^n/a ≤ d*age P Y η ρ n r ∧
        d*age P Y η ρ n r ≤ H+10

theorem positive_time : positive_time_stmt := by
  intro I _ P Y η h hy hd
  have u : ∀ i, 0 < lift η Y i := fun i => (factors h (hy i) 0 0).2.2
  obtain ⟨a,b,w,z⟩ := reverse_moment P _ u hd
  have m : 1 < avg P (fun i => lift η Y i ^ 2) := by
    have k : avg P (fun i => 2*Real.log (lift η Y i)) ≤
        avg P (fun i => lift η Y i^2 - 1) := by
      apply avg_mono
      intro i
      nlinarith [Real.log_le_sub_one_of_pos (u i),sq_nonneg (lift η Y i-1)]
    rw [avg_scale, avg_sub,avg_const] at k
    unfold drift at hd
    linarith
  let c := (avg P (fun i => lift η Y i^2) - 1)/2
  have cp : 0 < c := by unfold c; linarith
  obtain ⟨δ,p,f⟩ := small_reserve η 1 c h (by norm_num) cp
  refine ⟨δ,a,_,p,b,w,z,?_⟩
  intro ρ r hr pr t n
  have e := (f ρ (pr.trans t) hr).1
  have hc : squareBound P Y η c ρ := ⟨cp,e,by unfold c; linarith⟩
  have g := gap_cap h cp e pr t
  have l := positive_lower P Y η ρ a (logGap ρ r) h hy (pr.trans t) b n r 0 pr (by simp)
  rw [mul_zero,Real.exp_zero,one_mul,zero_add] at l
  exact ⟨(positive_passage P Y η c ρ r h hy hc hd pr t n).trans g,
    sub_le_iff_le_add.mpr l,(stopped_wald P Y η c ρ h hy hc n r pr
      (t.le.trans (cap h (pr.trans t)))).trans g⟩

end

end Plasticity

-- Public statement comparisons and dependency reports.
example : Plasticity.gram_unattainable_stmt := Plasticity.gram_unattainable
#print axioms Plasticity.gram_unattainable
example : Plasticity.transpose_symmetry_stmt := Plasticity.transpose_symmetry
#print axioms Plasticity.transpose_symmetry
example : Plasticity.left_det_stmt := Plasticity.left_det
#print axioms Plasticity.left_det
example : Plasticity.mixed_batch_stmt := Plasticity.mixed_batch
#print axioms Plasticity.mixed_batch
example : Plasticity.cone_energy_stmt := Plasticity.cone_energy
#print axioms Plasticity.cone_energy
example : Plasticity.left_cone_stmt := Plasticity.left_cone
#print axioms Plasticity.left_cone
example : Plasticity.gram_residual_stmt := Plasticity.gram_residual
#print axioms Plasticity.gram_residual
example : Plasticity.left_energy_stmt := Plasticity.left_energy
#print axioms Plasticity.left_energy
example : Plasticity.gram_anchor_stmt := Plasticity.gram_anchor
#print axioms Plasticity.gram_anchor
example : Plasticity.gram_step_left_stmt := Plasticity.gram_step_left
#print axioms Plasticity.gram_step_left
example : Plasticity.gram_step_stmt := Plasticity.gram_step
#print axioms Plasticity.gram_step
example : Plasticity.gram_path_stmt := Plasticity.gram_path
#print axioms Plasticity.gram_path
example : Plasticity.rank_completion_stmt := Plasticity.rank_completion
#print axioms Plasticity.rank_completion
example : Plasticity.gram_initial_stmt := Plasticity.gram_initial
#print axioms Plasticity.gram_initial
example : Plasticity.gram_spans_stmt := Plasticity.gram_spans
#print axioms Plasticity.gram_spans
example : Plasticity.adam_failure_stmt := Plasticity.adam_failure
#print axioms Plasticity.adam_failure
example : Plasticity.gate_update_stmt := Plasticity.gate_update
#print axioms Plasticity.gate_update
example : Plasticity.gate_schur_stmt := Plasticity.gate_schur
#print axioms Plasticity.gate_schur
example : Plasticity.corrected_mix_stmt := Plasticity.corrected_mix
#print axioms Plasticity.corrected_mix
example : Plasticity.separate_scales_stmt := Plasticity.separate_scales
#print axioms Plasticity.separate_scales
example : Plasticity.adam_block_necessity_stmt := Plasticity.adam_block_necessity
#print axioms Plasticity.adam_block_necessity
example : Plasticity.attention_closure_stmt := Plasticity.attention_closure
#print axioms Plasticity.attention_closure
example : Plasticity.head_inverse_stmt := Plasticity.head_inverse
#print axioms Plasticity.head_inverse
example : Plasticity.attention_invariance_stmt := Plasticity.attention_invariance
#print axioms Plasticity.attention_invariance
example : Plasticity.attention_product_stmt := Plasticity.attention_product
#print axioms Plasticity.attention_product
example : Plasticity.plus_minus_step_stmt := Plasticity.plus_minus_step
#print axioms Plasticity.plus_minus_step
example : Plasticity.sigmoid_deriv_stmt := Plasticity.sigmoid_deriv
#print axioms Plasticity.sigmoid_deriv
example : Plasticity.sigmoid_bounds_stmt := Plasticity.sigmoid_bounds
#print axioms Plasticity.sigmoid_bounds
example : Plasticity.sigmoid_secant_stmt := Plasticity.sigmoid_secant
#print axioms Plasticity.sigmoid_secant
example : Plasticity.sigmoid_mono_stmt := Plasticity.sigmoid_mono
#print axioms Plasticity.sigmoid_mono
example : Plasticity.bias_limits_stmt := Plasticity.bias_limits
#print axioms Plasticity.bias_limits
example : Plasticity.factor_bounds_stmt := Plasticity.factor_bounds
#print axioms Plasticity.factor_bounds
example : Plasticity.diagonal_identities_stmt := Plasticity.diagonal_identities
#print axioms Plasticity.diagonal_identities
example : Plasticity.pair_shrinks_stmt := Plasticity.pair_shrinks
#print axioms Plasticity.pair_shrinks
example : Plasticity.trajectory_bounds_stmt := Plasticity.trajectory_bounds
#print axioms Plasticity.trajectory_bounds
example : Plasticity.repeat_or_alternate_stmt := Plasticity.repeat_or_alternate
#print axioms Plasticity.repeat_or_alternate
example : Plasticity.small_moments_stmt := Plasticity.small_moments
#print axioms Plasticity.small_moments
example : Plasticity.power_tangent_stmt := Plasticity.power_tangent
#print axioms Plasticity.power_tangent
example : Plasticity.weighted_drift_stmt := Plasticity.weighted_drift
#print axioms Plasticity.weighted_drift
example : Plasticity.stabilizing_bias_stmt := Plasticity.stabilizing_bias
#print axioms Plasticity.stabilizing_bias
example : Plasticity.global_contraction_stmt := Plasticity.global_contraction
#print axioms Plasticity.global_contraction
example : Plasticity.forecast_le_stmt := Plasticity.forecast_le
#print axioms Plasticity.forecast_le
example : Plasticity.stable_tail_stmt := Plasticity.stable_tail
#print axioms Plasticity.stable_tail
example : Plasticity.variance_decomposition_stmt := Plasticity.variance_decomposition
#print axioms Plasticity.variance_decomposition
example : Plasticity.product_decay_stmt := Plasticity.product_decay
#print axioms Plasticity.product_decay
example : Plasticity.active_retention_stmt := Plasticity.active_retention
#print axioms Plasticity.active_retention
example : Plasticity.hard_threshold_stmt := Plasticity.hard_threshold
#print axioms Plasticity.hard_threshold
example : Plasticity.mean_loss_trap_stmt := Plasticity.mean_loss_trap
#print axioms Plasticity.mean_loss_trap
example : Plasticity.log_tangent_stmt := Plasticity.log_tangent
#print axioms Plasticity.log_tangent
example : Plasticity.batch_smoothing_stmt := Plasticity.batch_smoothing
#print axioms Plasticity.batch_smoothing
example : Plasticity.second_moment_strict_stmt := Plasticity.second_moment_strict
#print axioms Plasticity.second_moment_strict
example : Plasticity.bias_floor_stmt := Plasticity.bias_floor
#print axioms Plasticity.bias_floor
example : Plasticity.log_defect_stmt := Plasticity.log_defect
#print axioms Plasticity.log_defect
example : Plasticity.path_defect_stmt := Plasticity.path_defect
#print axioms Plasticity.path_defect
example : Plasticity.large_step_stmt := Plasticity.large_step
#print axioms Plasticity.large_step
example : Plasticity.inverse_step_stmt := Plasticity.inverse_step
#print axioms Plasticity.inverse_step
example : Plasticity.path_envelope_stmt := Plasticity.path_envelope
#print axioms Plasticity.path_envelope
example : Plasticity.radial_bounds_stmt := Plasticity.radial_bounds
#print axioms Plasticity.radial_bounds
example : Plasticity.radial_order_stmt := Plasticity.radial_order
#print axioms Plasticity.radial_order
example : Plasticity.local_gain_stmt := Plasticity.local_gain
#print axioms Plasticity.local_gain
example : Plasticity.square_growth_stmt := Plasticity.square_growth
#print axioms Plasticity.square_growth
example : Plasticity.passage_range_stmt := Plasticity.passage_range
#print axioms Plasticity.passage_range
example : Plasticity.passage_order_stmt := Plasticity.passage_order
#print axioms Plasticity.passage_order
example : Plasticity.budget_failure_stmt := Plasticity.budget_failure
#print axioms Plasticity.budget_failure
example : Plasticity.stopped_energy_stmt := Plasticity.stopped_energy
#print axioms Plasticity.stopped_energy
example : Plasticity.gap_step_stmt := Plasticity.gap_step
#print axioms Plasticity.gap_step
example : Plasticity.stopped_wald_stmt := Plasticity.stopped_wald
#print axioms Plasticity.stopped_wald
example : Plasticity.barrier_limits_stmt := Plasticity.barrier_limits
#print axioms Plasticity.barrier_limits
example : Plasticity.barrier_support_stmt := Plasticity.barrier_support
#print axioms Plasticity.barrier_support
example : Plasticity.barrier_remainder_stmt := Plasticity.barrier_remainder
#print axioms Plasticity.barrier_remainder
example : Plasticity.cap_step_stmt := Plasticity.cap_step
#print axioms Plasticity.cap_step
example : Plasticity.critical_barrier_stmt := Plasticity.critical_barrier
#print axioms Plasticity.critical_barrier
example : Plasticity.reserve_step_stmt := Plasticity.reserve_step
#print axioms Plasticity.reserve_step
example : Plasticity.account_step_stmt := Plasticity.account_step
#print axioms Plasticity.account_step
example : Plasticity.critical_account_stmt := Plasticity.critical_account
#print axioms Plasticity.critical_account
example : Plasticity.critical_upper_stmt := Plasticity.critical_upper
#print axioms Plasticity.critical_upper
example : Plasticity.log_variance_add_stmt := Plasticity.log_variance_add
#print axioms Plasticity.log_variance_add
example : Plasticity.crossing_square_stmt := Plasticity.crossing_square
#print axioms Plasticity.crossing_square
example : Plasticity.crossing_lower_stmt := Plasticity.crossing_lower
#print axioms Plasticity.crossing_lower
example : Plasticity.local_constants_stmt := Plasticity.local_constants
#print axioms Plasticity.local_constants
example : Plasticity.eventual_passage_stmt := Plasticity.eventual_passage
#print axioms Plasticity.eventual_passage
example : Plasticity.infinite_mean_stmt := Plasticity.infinite_mean
#print axioms Plasticity.infinite_mean
example : Plasticity.critical_escape_stmt := Plasticity.critical_escape
#print axioms Plasticity.critical_escape
example : Plasticity.coin_identity_stmt := Plasticity.coin_identity
#print axioms Plasticity.coin_identity
example : Plasticity.critical_bernoulli_stmt := Plasticity.critical_bernoulli
#print axioms Plasticity.critical_bernoulli
example : Plasticity.critical_lower_stmt := Plasticity.critical_lower
#print axioms Plasticity.critical_lower
example : Plasticity.mean_saddle_global_stmt := Plasticity.mean_saddle_global
#print axioms Plasticity.mean_saddle_global
example : Plasticity.passage_power_upper_stmt := Plasticity.passage_power_upper
#print axioms Plasticity.passage_power_upper
example : Plasticity.change_measure_stmt := Plasticity.change_measure
#print axioms Plasticity.change_measure
example : Plasticity.radial_power_stmt := Plasticity.radial_power
#print axioms Plasticity.radial_power
example : Plasticity.passage_power_lower_stmt := Plasticity.passage_power_lower
#print axioms Plasticity.passage_power_lower
example : Plasticity.length_floor_stmt := Plasticity.length_floor
#print axioms Plasticity.length_floor
example : Plasticity.length_budget_stmt := Plasticity.length_budget
#print axioms Plasticity.length_budget
example : Plasticity.allocation_necessary_stmt := Plasticity.allocation_necessary
#print axioms Plasticity.allocation_necessary
example : Plasticity.allocation_sufficient_stmt := Plasticity.allocation_sufficient
#print axioms Plasticity.allocation_sufficient
example : Plasticity.root_support_stmt := Plasticity.root_support
#print axioms Plasticity.root_support
example : Plasticity.fixed_inverse_budget_stmt := Plasticity.fixed_inverse_budget
#print axioms Plasticity.fixed_inverse_budget
example : Plasticity.static_product_stmt := Plasticity.static_product
#print axioms Plasticity.static_product
example : Plasticity.static_critical_stmt := Plasticity.static_critical
#print axioms Plasticity.static_critical
example : Plasticity.transverse_order_stmt := Plasticity.transverse_order
#print axioms Plasticity.transverse_order
example : Plasticity.nonlinear_envelope_stmt := Plasticity.nonlinear_envelope
#print axioms Plasticity.nonlinear_envelope
example : Plasticity.distance_cost_stmt := Plasticity.distance_cost
#print axioms Plasticity.distance_cost
example : Plasticity.peak_sandwich_stmt := Plasticity.peak_sandwich
#print axioms Plasticity.peak_sandwich
example : Plasticity.exit_width_stmt := Plasticity.exit_width
#print axioms Plasticity.exit_width
example : Plasticity.pair_energy_stmt := Plasticity.pair_energy
#print axioms Plasticity.pair_energy
example : Plasticity.adjusted_range_stmt := Plasticity.adjusted_range
#print axioms Plasticity.adjusted_range
example : Plasticity.learning_step_stmt := Plasticity.learning_step
#print axioms Plasticity.learning_step
example : Plasticity.learning_invariance_stmt := Plasticity.learning_invariance
#print axioms Plasticity.learning_invariance
example : Plasticity.diagonal_rate_stmt := Plasticity.diagonal_rate
#print axioms Plasticity.diagonal_rate
example : Plasticity.restart_level_stmt := Plasticity.restart_level
#print axioms Plasticity.restart_level
example : Plasticity.exact_training_stmt := Plasticity.exact_training
#print axioms Plasticity.exact_training
example : Plasticity.warm_growth_stmt := Plasticity.warm_growth
#print axioms Plasticity.warm_growth
example : Plasticity.warm_time_stmt := Plasticity.warm_time
#print axioms Plasticity.warm_time
example : Plasticity.odd_prediction_stmt := Plasticity.odd_prediction
#print axioms Plasticity.odd_prediction
example : Plasticity.prediction_square_stmt := Plasticity.prediction_square
#print axioms Plasticity.prediction_square
example : Plasticity.second_isotropic_stmt := Plasticity.second_isotropic
#print axioms Plasticity.second_isotropic
example : Plasticity.dimension_scale_stmt := Plasticity.dimension_scale
#print axioms Plasticity.dimension_scale
example : Plasticity.odd_average_stmt := Plasticity.odd_average
#print axioms Plasticity.odd_average
example : Plasticity.one_reset_stmt := Plasticity.one_reset
#print axioms Plasticity.one_reset
example : Plasticity.risk_expansion_stmt := Plasticity.risk_expansion
#print axioms Plasticity.risk_expansion
example : Plasticity.excess_risk_stmt := Plasticity.excess_risk
#print axioms Plasticity.excess_risk
example : Plasticity.worst_point_stmt := Plasticity.worst_point
#print axioms Plasticity.worst_point
example : Plasticity.uniform_test_stmt := Plasticity.uniform_test
#print axioms Plasticity.uniform_test
example : Plasticity.independent_prediction_stmt := Plasticity.independent_prediction
#print axioms Plasticity.independent_prediction
example : Plasticity.reset_equivalence_stmt := Plasticity.reset_equivalence
#print axioms Plasticity.reset_equivalence
example : Plasticity.minimum_resets_stmt := Plasticity.minimum_resets
#print axioms Plasticity.minimum_resets
example : Plasticity.one_survivor_stmt := Plasticity.one_survivor
#print axioms Plasticity.one_survivor
example : Plasticity.graph_score_stmt := Plasticity.graph_score
#print axioms Plasticity.graph_score
example : Plasticity.arbitrary_graph_stmt := Plasticity.arbitrary_graph
#print axioms Plasticity.arbitrary_graph
example : Plasticity.three_logits_stmt := Plasticity.three_logits
#print axioms Plasticity.three_logits
example : Plasticity.rank_returns_stmt := Plasticity.rank_returns
#print axioms Plasticity.rank_returns
example : Plasticity.failed_fresh_comparison_stmt := Plasticity.failed_fresh_comparison
#print axioms Plasticity.failed_fresh_comparison
example : Plasticity.realized_shift_stmt := Plasticity.realized_shift
#print axioms Plasticity.realized_shift
example : Plasticity.moment_root_stmt := Plasticity.moment_root
#print axioms Plasticity.moment_root
example : Plasticity.moment_support_stmt := Plasticity.moment_support
#print axioms Plasticity.moment_support
example : Plasticity.tilted_positive_stmt := Plasticity.tilted_positive
#print axioms Plasticity.tilted_positive
example : Plasticity.root_tilt_stmt := Plasticity.root_tilt
#print axioms Plasticity.root_tilt
example : Plasticity.positive_passage_stmt := Plasticity.positive_passage
#print axioms Plasticity.positive_passage
example : Plasticity.small_reserve_stmt := Plasticity.small_reserve
#print axioms Plasticity.small_reserve
example : Plasticity.rare_escape_stmt := Plasticity.rare_escape
#print axioms Plasticity.rare_escape
example : Plasticity.reverse_moment_stmt := Plasticity.reverse_moment
#print axioms Plasticity.reverse_moment
example : Plasticity.shifted_mgf_stmt := Plasticity.shifted_mgf
#print axioms Plasticity.shifted_mgf
example : Plasticity.positive_lower_stmt := Plasticity.positive_lower
#print axioms Plasticity.positive_lower
example : Plasticity.positive_time_stmt := Plasticity.positive_time
#print axioms Plasticity.positive_time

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


/-! One-pass gradients, noisy replay, rank thresholds and shared ReLU control. -/

open Finset
open scoped Classical
open Filter Topology

namespace Replay
noncomputable section

def relu (x : ℝ) := max x 0
def gate (x : ℝ) : ℝ := if 0 < x then 1 else 0

def relu_control_stmt : Prop :=
  ∀ x y : ℝ, |relu x-relu y| ≤ |x-y| ∧ |gate x| ≤ 1

theorem relu_control : relu_control_stmt := by
  intro x y
  constructor
  · unfold relu
    rcases le_total x 0 with a|a <;> rcases le_total y 0 with b|b
    · simp [max_eq_right a,max_eq_right b]
    · rw [max_eq_right a,max_eq_left b,zero_sub,abs_neg,abs_of_nonneg b,
        abs_of_nonpos (by linarith : x-y ≤ 0)]
      linarith
    · rw [max_eq_left a,max_eq_right b,sub_zero,abs_of_nonneg a,
        abs_of_nonneg (by linarith : 0 ≤ x-y)]
      linarith
    · rw [max_eq_left a,max_eq_left b]
  · unfold gate
    split <;> norm_num

section Network
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def preact (X : I → K → ℝ) (U : K → J → ℝ) (i : I) (j : J) := ∑ k, X i k * U k j
def featurize (X : I → K → ℝ) (U : K → J → ℝ) (i : I) (j : J) := relu (preact X U i j)
def gram (X : I → K → ℝ) (i l : I) := ∑ k, X i k * X l k
def read (H : I → J → ℝ) (w : J → ℝ) (i : I) := ∑ j, H i j*w j

def back (X : I → K → ℝ) (U : K → J → ℝ) (w : J → ℝ) (e : I → ℝ) (i : I) (j : J) :=
  gate (preact X U i j) * (e i*w j)

def hiddenStep (X : I → K → ℝ) (U : K → J → ℝ) (w : J → ℝ) (e : I → ℝ) (k : K) (j : J) :=
  U k j + ∑ i, X i k * back X U w e i j

def readStep (H : I → J → ℝ) (w : J → ℝ) (e : I → ℝ) (j : J) :=
  w j + ∑ i, H i j * e i

def exact_preact_stmt : Prop :=
  ∀ (I J K : Type) [Fintype I] [Fintype K] (X : I → K → ℝ) (U : K → J → ℝ)
    (w : J → ℝ) (e : I → ℝ) (i : I) (j : J),
    preact X (hiddenStep X U w e) i j =
      preact X U i j + ∑ l, gram X i l * back X U w e l j

theorem exact_preact : exact_preact_stmt := by
  intro I J K _ _ X U w e i j
  simp only [preact,hiddenStep,mul_add,sum_add_distrib,mul_sum,gram,sum_mul,mul_assoc]
  rw [sum_comm (s := (univ : Finset K)) (t := (univ : Finset I))]

def exact_response_stmt : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J] (H G : I → J → ℝ)
    (w : J → ℝ) (e : I → ℝ) (i : I),
    read G (readStep H w e) i-read H w i =
      (∑ l, gram H i l * e l) + ∑ j, (G i j - H i j)*readStep H w e j

theorem exact_response : exact_response_stmt := by
  intro I J _ _ H G w e i
  have v : (∑ l, gram H i l * e l) =
      ∑ j, H i j * (readStep H w e j - w j) := by
    simp only [gram,readStep,add_sub_cancel_left,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  rw [v,← sum_add_distrib,read,read,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  ring

def spectral_replacement_stmt : Prop :=
  ∀ (I J : Type) [Fintype I] (H G : I → J → ℝ) (i : I), (∀ l, l ≠ i → G l = H l) →
    ∀ j k, ∑ l, G l j*G l k =
      (∑ l, H l j*H l k) - H i j*H i k + G i j*G i k

theorem spectral_replacement : spectral_replacement_stmt := by
  intro I J _ H G i h j k
  have v : ∑ l ∈ univ.erase i, G l j*G l k = ∑ l ∈ univ.erase i, H l j*H l k :=
    sum_congr rfl fun l hl => by rw [h l (mem_erase.mp hl).1]
  have a := sum_erase_add _ (fun l => G l j*G l k) (mem_univ i)
  have b := sum_erase_add _ (fun l => H l j*H l k) (mem_univ i)
  linarith

end Network

structure Pair where
  a : ℝ
  w : ℝ

namespace Pair

def q (x : Pair) := x.a*x.w
def d (x : Pair) := x.a^2-x.w^2
def size (x : Pair) := x.a^2+x.w^2
def live (x : Pair) : Prop := |x.w| < x.a
def raw (x : Pair) (u : ℝ) : Pair := ⟨x.a+u*x.w,x.w+u*x.a⟩
def step (x : Pair) (η y : ℝ) := x.raw (η*(y-x.q))
def gradGain (x : Pair) (η y : ℝ) := η*(x.size + η*x.q*(y-x.q))
def plus (x : Pair) := x.a+x.w
def minus (x : Pair) := x.a-x.w

lemma live_iff (x : Pair) : x.live ↔ 0 < x.plus ∧ 0 < x.minus := by
  rw [live,abs_lt,plus,minus]
  constructor <;> intro h <;> constructor <;> linarith

lemma positive (x : Pair) (h : x.live) : 0 < x.a := (abs_nonneg _).trans_lt h

lemma identity (x : Pair) : x.d = x.plus*x.minus := by
  unfold d plus minus
  ring

lemma balanced (x : Pair) (h : x.live) : 0 < x.d :=
  (identity x).symm ▸ mul_pos ((live_iff x).mp h).1 ((live_iff x).mp h).2

end Pair

def exact_backprop_stmt : Prop :=
  ∀ (x : Pair) (η y : ℝ),
    HasDerivAt (fun a => (a*x.w-y)^2/2) ((x.q-y)*x.w) x.a ∧
    HasDerivAt (fun w => (x.a*w-y)^2/2) ((x.q-y)*x.a) x.w ∧
    (x.step η y).a = x.a-η*((x.q-y)*x.w) ∧
    (x.step η y).w = x.w-η*((x.q-y)*x.a)

theorem exact_backprop : exact_backprop_stmt := by
  intro x η y
  refine ⟨?_,?_,?_,?_⟩
  · convert ((((hasDerivAt_id' x.a).mul_const x.w).sub_const y).pow 2).div_const 2 using 1
    norm_num [Pair.q]
    ring
  · convert ((((hasDerivAt_id' x.w).const_mul x.a).sub_const y).pow 2).div_const 2 using 1
    norm_num [Pair.q]
    ring
  · dsimp [Pair.step,Pair.raw]
    ring
  · dsimp [Pair.step,Pair.raw]
    ring

def exact_updates_stmt : Prop :=
  ∀ (x : Pair) (u : ℝ),
    (x.raw u).d = x.d*(1-u^2) ∧
    (x.raw u).q = x.q+u*x.size+u^2*x.q ∧
    (x.raw u).plus = x.plus*(1+u) ∧ (x.raw u).minus = x.minus*(1-u)

theorem exact_updates : exact_updates_stmt := by
  intro x u
  dsimp [Pair.raw,Pair.q,Pair.d,Pair.size,Pair.plus,Pair.minus]
  exact ⟨by ring,by ring,by ring,by ring⟩

def live_update_stmt : Prop :=
  ∀ (x : Pair) (u : ℝ), x.live → |u| < 1 →
    (x.raw u).live ∧ 0 < (x.raw u).d ∧ (x.raw u).d ≤ x.d

theorem live_update : live_update_stmt := by
  intro x u h hu
  obtain ⟨d,_,p,m⟩ := exact_updates x u
  obtain ⟨a,b⟩ := (x.live_iff).mp h
  obtain ⟨l,r⟩ := abs_lt.mp hu
  have n : (x.raw u).live := by
    rw [Pair.live_iff,p,m]
    exact ⟨mul_pos a (by linarith),mul_pos b (by linarith)⟩
  exact ⟨n,Pair.balanced _ n, d.le.trans (mul_le_of_le_one_right
    (x.balanced h).le (by nlinarith [sq_nonneg u]))⟩

def size_invariant_stmt : Prop :=
  ∀ x : Pair, x.size^2 = x.d^2+4*x.q^2 ∧ |2*x.q| ≤ x.size ∧
    |x.d| ≤ x.size ∧ x.size = Real.sqrt (x.d^2+4*x.q^2)

theorem size_invariant : size_invariant_stmt := by
  intro x
  have h : x.size^2 = x.d^2+4*x.q^2 := by
    unfold Pair.size Pair.d Pair.q
    ring
  have p : 0 ≤ x.size := by unfold Pair.size; positivity
  refine ⟨h,?_,?_,?_⟩
  · rw [abs_le]
    unfold Pair.size Pair.q
    constructor <;> nlinarith [sq_nonneg (x.a-x.w),sq_nonneg (x.a+x.w)]
  · rw [abs_le]
    unfold Pair.d Pair.size
    constructor <;> nlinarith [sq_nonneg x.a,sq_nonneg x.w]
  · rw [← h,Real.sqrt_sq p]

def gain_prediction_stmt : Prop :=
  ∀ (x : Pair) (η y : ℝ), (x.step η y).q =
    (1-x.gradGain η y)*x.q + x.gradGain η y*y

theorem gain_prediction : gain_prediction_stmt := by
  intro x η y
  rw [Pair.step,(exact_updates _ _).2.1,Pair.gradGain]
  ring

def envelope (D V : ℝ) := Real.sqrt (D^2+4*V^2)

def scale_limits_stmt : Prop :=
  ∀ D V η : ℝ, 0 < D → 0 < V → 0 < η → η ≤ 1/(2*envelope D V) →
    0 < envelope D V ∧ 2*V ≤ envelope D V ∧ η*envelope D V ≤ 1/2 ∧ η*V ≤ 1/4

theorem scale_limits : scale_limits_stmt := by
  intro D V η hd hv he hu
  have p : 0 < envelope D V := by unfold envelope; positivity
  have a : 2*V ≤ envelope D V := by
    have e : (envelope D V)^2 = D^2+4*V^2 := Real.sq_sqrt (by positivity)
    nlinarith [sq_nonneg D]
  have y := (le_div_iff₀ (by positivity : 0 < 2*envelope D V)).mp hu
  exact ⟨p,a,by linarith,by linarith [mul_le_mul_of_nonneg_left a he.le]⟩

lemma error_bound {q y V : ℝ} (h : |q| ≤ V) (k : |y| ≤ V) : |y-q| ≤ 2*V :=
  (abs_sub _ _).trans (by linarith)

def correction_term_stmt : Prop :=
  ∀ (x : Pair) (η y V : ℝ), |x.q| ≤ V → |y| ≤ V → 0 ≤ η → η*V ≤ 1/4 →
    |η*(y-x.q)| ≤ 1/2 ∧ |η*x.q*(y-x.q)| ≤ x.size/4

theorem correction_term : correction_term_stmt := by
  intro x η y V hq hy he hv
  have r := mul_le_mul_of_nonneg_left (error_bound hq hy) he
  have a : |η*(y-x.q)| ≤ 1/2 := by
    rw [abs_mul,abs_of_nonneg he]
    linarith
  have j := (size_invariant x).2.1
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at j
  refine ⟨a,?_⟩
  rw [show η*x.q*(y-x.q) = η*(y-x.q)*x.q by ring,abs_mul]
  linarith only [mul_le_mul_of_nonneg_right a (abs_nonneg x.q),j]

def one_step_control_stmt : Prop :=
  ∀ (x : Pair) (η y D V : ℝ), x.live → x.d ≤ D → |x.q| ≤ V → |y| ≤ V →
    0 < V → 0 < η → η ≤ 1/(2*envelope D V) →
    (x.step η y).live ∧ (x.step η y).d ≤ D ∧
    3/4*η*x.d ≤ x.gradGain η y ∧ x.gradGain η y ≤ 5/8 ∧ |(x.step η y).q| ≤ V

theorem one_step_control : one_step_control_stmt := by
  intro x η y D V h hd hq hy hv he hu
  have p := x.balanced h
  obtain ⟨_,_,g,r⟩ := scale_limits D V η (p.trans_le hd) hv he hu
  obtain ⟨k,b⟩ := correction_term x η y V hq hy he.le r
  obtain ⟨l,_,d⟩ := live_update x _ h (k.trans_lt (by norm_num))
  have a : x.size ≤ envelope D V := by
    rw [(size_invariant x).2.2.2,envelope]
    have v := pow_le_pow_left₀ (abs_nonneg _) hq 2
    rw [sq_abs] at v
    exact Real.sqrt_le_sqrt (by nlinarith)
  have j : x.d ≤ x.size := (le_abs_self _).trans (size_invariant x).2.2.1
  have e : 3/4*η*x.d ≤ x.gradGain η y := by
    rw [Pair.gradGain]
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp b).1 he.le,
      mul_le_mul_of_nonneg_left j he.le]
  have u : x.gradGain η y ≤ 5/8 := by
    rw [Pair.gradGain]
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp b).2 he.le,
      mul_le_mul_of_nonneg_left a he.le,g]
  refine ⟨l,d.trans hd,e,u,?_⟩
  have v : 0 ≤ x.gradGain η y := le_trans (by positivity) e
  have w : 0 ≤ 1-x.gradGain η y := by linarith
  rw [gain_prediction]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg w,abs_of_nonneg v]
  linarith only [mul_le_mul_of_nonneg_left hq w,mul_le_mul_of_nonneg_left hy v]

def noisy_invariant_stmt : Prop :=
  ∀ (x : Pair) (η y : ℝ), x.live → x.d ≤ 1 → |x.q| ≤ 1 → |y| = 1 →
    0 < η → η ≤ 1/8 →
    (x.step η y).live ∧ (x.step η y).d ≤ 1 ∧ |(x.step η y).q| ≤ 1

theorem noisy_invariant : noisy_invariant_stmt := by
  intro x η y h hd hq hy he hu
  have v : 1/8 ≤ 1/(2*envelope 1 1) := by
    have a := (show 0 < envelope 1 1 by unfold envelope; positivity)
    have e : envelope 1 1 ^ 2 = 1^2+4*1^2 := Real.sq_sqrt (by norm_num)
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  obtain ⟨l,d,_,_,e⟩ := one_step_control x η y 1 1 h hd hq hy.le one_pos he (hu.trans v)
  exact ⟨l,d,e⟩

def amp (D q : ℝ) := Real.sqrt ((D+envelope D q)/2)
def restore (D q : ℝ) : Pair := ⟨amp D q,q/amp D q⟩

lemma amp_pos {D : ℝ} (q : ℝ) (h : 0 < D) : 0 < amp D q := by
  unfold amp envelope
  positivity

lemma amp_sq {D : ℝ} (q : ℝ) (h : 0 < D) :
    (amp D q)^2 = (D+envelope D q)/2 := by
  apply Real.sq_sqrt
  unfold envelope
  positivity

def fourth_power_stmt : Prop :=
  ∀ D q : ℝ, 0 < D → D ≤ (amp D q)^2 ∧ (amp D q)^2*((amp D q)^2-D) = q^2

theorem fourth_power : fourth_power_stmt := by
  intro D q h
  have v : (envelope D q)^2 = D^2+4*q^2 := Real.sq_sqrt (by positivity)
  have s : 0 ≤ envelope D q := Real.sqrt_nonneg _
  rw [amp_sq _ h]
  exact ⟨by nlinarith [sq_nonneg q],by linarith⟩

def positive_restore_stmt : Prop :=
  ∀ D q : ℝ, 0 < D →
    (restore D q).live ∧ (restore D q).q = q ∧ (restore D q).d = D

theorem positive_restore : positive_restore_stmt := by
  intro D q h
  have hp := amp_pos q h
  have v : (q/amp D q)^2 = (amp D q)^2-D := by
    rw [div_pow,div_eq_iff (by positivity)]
    linarith only [(fourth_power D q h).2]
  dsimp [restore,Pair.live,Pair.q,Pair.d]
  exact ⟨by nlinarith [sq_abs (q/amp D q),abs_nonneg (q/amp D q)],
    mul_div_cancel₀ _ hp.ne',by linarith⟩

def exact_activation_stmt : Prop :=
  ∀ x : Pair, x.live → amp x.d x.q = x.a ∧ restore x.d x.q = x

theorem exact_activation : exact_activation_stmt := by
  intro x h
  have e : (amp x.d x.q)^2 = x.a^2 := by
    rw [amp_sq _ (x.balanced h),envelope,← (size_invariant x).2.2.2]
    unfold Pair.d Pair.size
    ring
  have p := x.positive h
  have a : amp x.d x.q = x.a := by nlinarith [amp_pos x.q (x.balanced h)]
  refine ⟨a,?_⟩
  rw [restore,a,Pair.q,mul_div_cancel_left₀ _ p.ne']

def normalization_stmt : Prop :=
  ∀ (x : Pair) (D V η y : ℝ), 0 < D → 0 < V → x.live → x.d = D →
    |x.q| ≤ V → |y| ≤ V → 0 < η → η ≤ 1/(2*envelope D V) →
    let r := x.step η y
    let z := restore D r.q
    z.live ∧ z.d = D ∧ z.q = r.q ∧ |z.q| ≤ V ∧
    (∃ s : ℝ, 0 < s ∧ z.a = r.a*s ∧ z.w = r.w/s) ∧
    z.q-y = (1-x.gradGain η y)*(x.q-y) ∧
    3/4*η*D ≤ x.gradGain η y ∧ x.gradGain η y ≤ 5/8

theorem normalization : normalization_stmt := by
  intro x D V η y hD hV hl hd hq hy he hu r z
  obtain ⟨v,_,a,b,c⟩ := one_step_control x η y D V hl hd.le hq hy hV he hu
  obtain ⟨p,t,f⟩ := positive_restore D r.q hD
  rw [hd] at a
  refine ⟨p,f,t,t.symm ▸ c,?_,?_,a,b⟩
  · have w : 0 < r.a := r.positive v
    have u : 0 < z.a := z.positive p
    refine ⟨z.a/r.a,by positivity,(mul_div_cancel₀ _ w.ne').symm,?_⟩
    rw [div_div_eq_mul_div,eq_div_iff u.ne',mul_comm z.w,mul_comm r.w]
    exact t
  · rw [show z.q = r.q from t]
    unfold r
    rw [gain_prediction]
    ring

def activation_interval_stmt : Prop :=
  ∀ D V q : ℝ, 0 < D → |q| ≤ V → Real.sqrt D ≤ amp D q ∧ amp D q ≤ amp D V

theorem activation_interval : activation_interval_stmt := by
  intro D V q hp hv
  have h := pow_le_pow_left₀ (abs_nonneg _) hv 2
  rw [sq_abs] at h
  have v := amp_pos q hp
  have e := (fourth_power D q hp).1
  refine ⟨by nlinarith [Real.sq_sqrt hp.le,Real.sqrt_nonneg D],?_⟩
  unfold amp envelope
  apply Real.sqrt_le_sqrt
  have r := Real.sqrt_le_sqrt (show D^2+4*q^2 ≤ D^2+4*V^2 by linarith)
  linarith

def rescaleCut (V R : ℝ) := V/(R*Real.sqrt (R^2-1))

lemma mono_quartic {D x y : ℝ} (hd : 0 < D) (hx : D ≤ x) (hy : D ≤ y) :
    x < y ↔ x*(x-D) < y*(y-D) := by
  have p : 0 < x+y-D := by linarith
  rw [← mul_lt_mul_iff_left₀ p]
  constructor <;> intro h <;> linarith

def sharp_amplitude_stmt : Prop :=
  ∀ D V R : ℝ, 0 < D → 0 < V → 1 < R →
    (amp D V < R*Real.sqrt D ↔ rescaleCut V R < D)

theorem sharp_amplitude : sharp_amplitude_stmt := by
  intro D V R hd hv hr
  have h : 0 < R := by linarith
  have r : 0 < R^2-1 := by nlinarith
  have s := Real.sqrt_pos.mpr r
  have v := amp_pos V hd
  have u : 0 < R*Real.sqrt D := by positivity
  have b : D ≤ (R*Real.sqrt D)^2 := by
    rw [mul_pow,Real.sq_sqrt hd.le]
    linarith only [mul_pos hd r]
  have c : (R*Real.sqrt D)^2*((R*Real.sqrt D)^2-D) =
      (D*(R*Real.sqrt (R^2-1)))^2 := by
    simp only [mul_pow,Real.sq_sqrt hd.le,Real.sq_sqrt r.le]
    ring
  rw [rescaleCut,div_lt_iff₀ (by positivity)]
  have p := mono_quartic hd (fourth_power D V hd).1 b
  rw [(fourth_power D V hd).2,c] at p
  have z : 0 < D*(R*Real.sqrt (R^2-1)) := by positivity
  constructor
  · intro e
    have := p.mp (by nlinarith)
    nlinarith
  · intro e
    have := p.mpr (by nlinarith)
    nlinarith

def rankAbove {I : Type} [Fintype I] (H : I → ℝ) (p : ℝ) (k : ℕ) : Prop :=
  ∀ S : Finset I, S.card = k → (∑ i ∈ S, H i) < p*∑ i, H i

def prefix_test_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (H : I → ℝ) (p : ℝ) (S : Finset I),
    ((∑ i ∈ S, H i) < p*∑ i, H i) ↔
      (1-p)*(∑ i ∈ S, H i) < p*∑ i ∈ Sᶜ, H i

theorem prefix_test : prefix_test_stmt := by
  intro I _ H p S
  rw [← sum_add_sum_compl S H]
  constructor <;> intro h <;> linarith

def interval_rank_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (H : I → ℝ) (p L U : ℝ) (k : ℕ),
    0 ≤ p → p ≤ 1 → (∀ i, L ≤ H i ∧ H i ≤ U) →
    (1-p)*(k*U) < p*((Fintype.card I-k:ℕ)*L) → rankAbove H p k

theorem interval_rank : interval_rank_stmt := by
  intro I _ H p L U k hp hu b r S hs
  apply (prefix_test I H p S).mpr
  have a : ∑ i ∈ S, H i ≤ k*U := by
    simpa [hs] using (sum_le_sum (s := S) fun i _ => (b i).2)
  have c : ((Fintype.card I-k:ℕ):ℝ)*L ≤ ∑ i ∈ Sᶜ, H i := by
    simpa [card_compl,hs] using (sum_le_sum (s := Sᶜ) fun i _ => (b i).1)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hu))
    (lt_of_lt_of_le r (mul_le_mul_of_nonneg_left c hp))

def sharp_box_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (D V p : ℝ) (k : ℕ), 0 < D → 0 < V → 0 ≤ p → p ≤ 1 →
    k ≤ Fintype.card I →
    ((∀ q : I → ℝ, (∀ i, |q i| ≤ V) → rankAbove (fun i => amp D (q i)) p k) ↔
     (1-p)*(k*amp D V) < p*((Fintype.card I-k:ℕ)*Real.sqrt D))

theorem sharp_box : sharp_box_stmt := by
  intro I _ D V p k hd hv hp hu hk
  refine ⟨?_,fun h q b => interval_rank _ _ _ _ _ _ hp hu
    (fun i => activation_interval D V _ hd (b i)) h⟩
  intro h
  obtain ⟨S,_,e⟩ := exists_subset_card_eq (s := (univ : Finset I)) (n := k) (by simpa using hk)
  let q := fun i => if i ∈ S then V else 0
  have b (i : I) : |q i| ≤ V := by
    unfold q
    split <;> simp [abs_of_pos hv,hv.le]
  have u := (prefix_test _ _ _ S).mp (h q b S e)
  have v : amp D 0 = Real.sqrt D := by
    simp [amp,envelope,Real.sqrt_sq hd.le,show (D+D)/2 = D by ring]
  have a : (∑ i ∈ S, amp D (q i)) = k*amp D V := by
    rw [← e,← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun i hi => by simp [q,hi]
  have c : (∑ i ∈ Sᶜ, amp D (q i)) =
      ((Fintype.card I-k:ℕ):ℝ)*Real.sqrt D := by
    rw [← e,← card_compl,← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun i hi => by simp [q,mem_compl.mp hi,v]
  rwa [a,c] at u

def ratio (n k : ℕ) (p : ℝ) := p*((n-k:ℕ):ℝ)/((1-p)*k)

def rank_threshold_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (D V p : ℝ) (k : ℕ), 0 < D → 0 < V → 0 < p → p < 1 →
    0 < k → k ≤ Fintype.card I → 1 < ratio (Fintype.card I) k p →
    ((∀ q : I → ℝ, (∀ i, |q i| ≤ V) → rankAbove (fun i => amp D (q i)) p k) ↔
      rescaleCut V (ratio (Fintype.card I) k p) < D)

theorem rank_threshold : rank_threshold_stmt := by
  intro I _ D V p k hd hv hp hu hk hk' hr
  have a : 0 < (1-p)*(k:ℝ) := mul_pos (sub_pos.mpr hu) (by exact_mod_cast hk)
  rw [sharp_box _ _ _ _ _ hd hv hp.le hu.le hk',← sharp_amplitude _ _ _ hd hv hr,
    ratio,div_mul_eq_mul_div,lt_div_iff₀ a]
  constructor <;> intro t <;> linarith

def two_channels_stmt : Prop :=
  ∀ H a δ : ℝ, 0 < H → 0 < a → 0 < δ → δ < 1 →
    (rankAbove (fun i : Bool => if i then H else a) (1-δ) 1 ↔
      δ/(1-δ)*H < a ∧ a < (1-δ)/δ*H)

theorem two_channels : two_channels_stmt := by
  intro H a δ _ _ hd hu
  let f := fun i : Bool => if i then H else a
  have t : ∑ i, f i = H+a := by simp [f]
  rw [div_mul_eq_mul_div,div_lt_iff₀ (sub_pos.mpr hu),div_mul_eq_mul_div,lt_div_iff₀ hd]
  constructor
  · intro h
    have x := h {true} (by simp)
    have y := h {false} (by simp)
    change (∑ i ∈ ({true} : Finset Bool), f i) < (1-δ)*∑ i, f i at x
    change (∑ i ∈ ({false} : Finset Bool), f i) < (1-δ)*∑ i, f i at y
    rw [t,sum_singleton] at x y
    simp only [f,if_true,Bool.false_eq_true,if_false] at x y
    constructor <;> linarith
  · intro h S hs
    obtain ⟨i,rfl⟩ := card_eq_one.mp hs
    change (∑ j ∈ ({i} : Finset Bool), f j) < (1-δ)*∑ j, f j
    rw [t,sum_singleton]
    cases i <;> simp [f] <;> linarith

def equal_initial_different_rank_stmt : Prop :=
  ∃ (x z : Pair) (η γ H p : ℝ), x.live ∧ z.live ∧ x.a = z.a ∧ 0 < γ ∧ γ < 1 ∧
    rankAbove (fun i : Bool => if i then H else x.a) p 1 ∧
    rankAbove (fun i : Bool => if i then H else (x.step η (γ*x.q)).a) p 1 ∧
    ¬rankAbove (fun i : Bool => if i then H else (z.step η (γ*z.q)).a) p 1

theorem equal_initial_different_rank : equal_initial_different_rank_stmt := by
  refine ⟨⟨1,0⟩,⟨1,3/4⟩,1/2,1/2,1,1-48/100,by norm_num [Pair.live],
    by norm_num [Pair.live],rfl,by norm_num,by norm_num,?_⟩
  have h (a : ℝ) (ha : 0 < a) := two_channels 1 a (48/100) one_pos ha
    (by norm_num) (by norm_num)
  rw [h _ (by norm_num),h _ (by norm_num [Pair.step,Pair.raw,Pair.q]),
    h _ (by norm_num [Pair.step,Pair.raw,Pair.q])]
  norm_num [Pair.step,Pair.raw,Pair.q]

def crossValue (x y : Pair) := (x.a*y.w+y.a*x.w)/2

def hyperbola_contraction_stmt : Prop :=
  ∀ x y : Pair, x.live → y.live → x.d = y.d → |x.a-y.a| ≤ |x.w-y.w|

theorem hyperbola_contraction : hyperbola_contraction_stmt := by
  intro x y hx hy h
  have j : |x.w+y.w| ≤ x.a+y.a := (abs_add_le _ _).trans (add_le_add hx.le hy.le)
  have p := add_pos (x.positive hx) (y.positive hy)
  have e : (x.a-y.a)*(x.a+y.a)=(x.w-y.w)*(x.w+y.w) := by
    unfold Pair.d at h
    linarith
  apply le_of_mul_le_mul_right _ p
  have c := congrArg abs e
  rw [abs_mul,abs_mul,abs_of_pos p] at c
  exact c.le.trans (mul_le_mul_of_nonneg_left j (abs_nonneg _))

lemma oriented_cross (x y : Pair) (hx : x.live) (hy : y.live) (h : x.d = y.d)
    (e : y.w ≤ x.w) : y.q ≤ crossValue x y ∧ crossValue x y ≤ x.q := by
  have v := hyperbola_contraction x y hx hy h
  rw [abs_of_nonneg (sub_nonneg.mpr e)] at v
  have u : |(x.a-y.a)*x.w| ≤ (x.w-y.w)*x.a := by
    rw [abs_mul]
    exact mul_le_mul v hx.le (abs_nonneg _) (sub_nonneg.mpr e)
  have t : |(x.a-y.a)*y.w| ≤ (x.w-y.w)*y.a := by
    rw [abs_mul]
    exact mul_le_mul v hy.le (abs_nonneg _) (sub_nonneg.mpr e)
  rw [crossValue,Pair.q,Pair.q]
  constructor <;> linarith [(abs_le.mp u).1,(abs_le.mp t).1]

def cross_interval_stmt : Prop :=
  ∀ (x y : Pair) (z r : ℝ), x.live → y.live → x.d = y.d →
    |x.q-z| ≤ r → |y.q-z| ≤ r → |crossValue x y-z| ≤ r

theorem cross_interval : cross_interval_stmt := by
  intro x y z r hx hy h a b
  rw [abs_le] at a b ⊢
  rcases le_total y.w x.w with k|k
  · obtain ⟨u,v⟩ := oriented_cross x y hx hy h k
    constructor <;> linarith
  · obtain ⟨u,v⟩ := oriented_cross y x hy hx h.symm k
    rw [show crossValue x y = crossValue y x by unfold crossValue; ring]
    constructor <;> linarith

def weighted {I : Type} [Fintype I] (p : I → ℝ) (x : I → Pair) : Pair :=
  ⟨∑ i, p i*(x i).a,∑ i, p i*(x i).w⟩

def double_draw_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (p : I → ℝ) (x : I → Pair), (weighted p x).q =
    ∑ i, p i * (∑ j, p j * crossValue (x i) (x j))

theorem double_draw : double_draw_stmt := by
  intro I _ p x
  have e (i : I) : (∑ j, p j * crossValue (x i) (x j)) =
      ((x i).a*(weighted p x).w+(x i).w*(weighted p x).a)/2 := by
    dsimp [weighted]
    rw [mul_sum,mul_sum,← sum_add_distrib,sum_div]
    apply sum_congr rfl
    intro j _
    unfold crossValue
    ring
  have a (i : I) : p i*((x i).a*(weighted p x).w+(x i).w*(weighted p x).a)/2 =
      ((p i*(x i).a)*(weighted p x).w+(p i*(x i).w)*(weighted p x).a)/2 := by ring
  simp_rw [e,← mul_div_assoc,a]
  rw [← sum_div,sum_add_distrib,← sum_mul,← sum_mul]
  dsimp [Pair.q,weighted]
  ring

lemma weighted_abs {I : Type} [Fintype I] (p f b : I → ℝ) (z : ℝ) (hp : ∀ i, 0 ≤ p i)
    (h : ∑ i, p i = 1) (v : ∀ i, |f i-z| ≤ b i) :
    |(∑ i, p i*f i)-z| ≤ ∑ i, p i*b i := by
  have e : (∑ i, p i*f i)-z = ∑ i, p i*(f i-z) := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,h,one_mul]
  rw [e]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [abs_mul,abs_of_nonneg (hp i)]
  exact mul_le_mul_of_nonneg_left (v i) (hp i)

def parameter_target_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (p : I → ℝ) (x : I → Pair) (D z : ℝ) (b : I → ℝ),
    (∀ i, 0 ≤ p i) → (∑ i, p i = 1) →
    (∀ i, (x i).live ∧ (x i).d = D ∧ |(x i).q-z| ≤ b i) →
    |(weighted p x).q-z| ≤ ∑ i, p i*(∑ j, p j*max (b i) (b j))

theorem parameter_target : parameter_target_stmt := by
  intro I _ p x D z b hp h hc
  rw [double_draw]
  apply weighted_abs p _ _ z hp h
  intro i
  apply weighted_abs p _ _ z hp h
  intro j
  exact cross_interval _ _ z _ (hc i).1 (hc j).1
    ((hc i).2.1.trans (hc j).2.1.symm) ((hc i).2.2.trans (le_max_left _ _))
    ((hc j).2.2.trans (le_max_right _ _))

def polyak (τ : ℝ) (x y : Pair) : Pair :=
  ⟨(1-τ)*x.a+τ*y.a,(1-τ)*x.w+τ*y.w⟩

def polyak_interactions_stmt : Prop :=
  ∀ (x y z : Pair) (τ v : ℝ),
    crossValue (polyak τ x y) z-v =
      (1-τ)*(crossValue x z-v)+τ*(crossValue y z-v) ∧
    (polyak τ x y).q-v =
      (1-τ)^2*(x.q-v)+τ^2*(y.q-v)+2*τ*(1-τ)*(crossValue x y-v)

theorem polyak_interactions : polyak_interactions_stmt := by
  intro x y z τ v
  dsimp [polyak,crossValue,Pair.q]
  exact ⟨by ring,by ring⟩

def lagFactor (u ρ : ℝ) := 1+(1-ρ)*u/(ρ-u)

def lag_step_stmt : Prop :=
  ∀ u ρ τ : ℝ, 0 ≤ u → u < ρ → ρ < 1 → 1-u ≤ τ → τ ≤ 1 →
    let c := lagFactor u ρ
    1 ≤ c ∧ (1-τ)*c+τ*ρ ≤ c*ρ ∧
    (1-τ)^2*(2*c-1)+τ^2*ρ+2*τ*(1-τ)*c ≤ (2*c-1)*ρ

theorem lag_step : lag_step_stmt := by
  intro u ρ τ hu hr he ht _ c
  have d := sub_pos.mpr hr
  have p : 0 ≤ 1-ρ := sub_nonneg.mpr he.le
  have a : 1 ≤ c := le_add_of_nonneg_right (by positivity)
  have j : (c-1)*(ρ-u) = (1-ρ)*u := by
    unfold c lagFactor
    rw [add_sub_cancel_left,div_mul_cancel₀ _ d.ne']
  have b : (1-τ)*c+τ*ρ ≤ c*ρ := by
    linarith only [j,mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ c-ρ by linarith)]
  refine ⟨a,b,?_⟩
  linarith only [b,mul_nonneg (sq_nonneg (1-τ)) p]

def Paired (x : Pair) (D z B c : ℝ) : Prop :=
  |x.q-z| ≤ (2*c-1)*B ∧ ∀ y : Pair, y.live → y.d = D → |y.q-z| ≤ B →
    |crossValue x y-z| ≤ c*B

def initial_pairing_stmt : Prop :=
  ∀ (x : Pair) (D z B c : ℝ), x.live → x.d = D → |x.q-z| ≤ B → 1 ≤ c →
    Paired x D z B c

theorem initial_pairing : initial_pairing_stmt := by
  intro x D z B c h hd hz hc
  have p := (abs_nonneg _).trans hz
  refine ⟨hz.trans (le_mul_of_one_le_left p (by linarith)),?_⟩
  intro y hy e b
  exact (cross_interval _ _ _ _ h hy (hd.trans e.symm) hz b).trans (le_mul_of_one_le_left p hc)

def propagated_pairing_stmt : Prop :=
  ∀ (x y : Pair) (D z B u ρ τ : ℝ), 0 ≤ u → u < ρ → ρ < 1 → 1-u ≤ τ → τ ≤ 1 →
    Paired x D z B (lagFactor u ρ) →
    y.live → y.d = D → |y.q-z| ≤ ρ*B →
    Paired (polyak τ x y) D z (ρ*B) (lagFactor u ρ)

theorem propagated_pairing : propagated_pairing_stmt := by
  intro x y D z B u ρ τ hu hr he ht hv h hy hd hz
  have bp : 0 ≤ B := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hz) (hu.trans_lt hr)
  have lo : 0 ≤ τ := by linarith
  have hi := sub_nonneg.mpr hv
  have j := lag_step u ρ τ hu hr he ht hv
  have b : ρ*B ≤ B := mul_le_of_le_one_left bp he.le
  constructor
  · rw [(polyak_interactions x y y τ z).2]
    apply (abs_add_le _ _).trans
    apply le_trans (add_le_add (abs_add_le _ _) le_rfl)
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (1-τ)),abs_of_nonneg (sq_nonneg τ),
        abs_of_nonneg (show 0 ≤ 2*τ*(1-τ) by positivity)]
    have a := mul_le_mul_of_nonneg_left h.1 (sq_nonneg (1-τ))
    have c := mul_le_mul_of_nonneg_left hz (sq_nonneg τ)
    have e := mul_le_mul_of_nonneg_left (h.2 y hy hd (hz.trans b))
      (show 0 ≤ 2*τ*(1-τ) by positivity)
    linarith only [a,c,e,mul_le_mul_of_nonneg_right j.2.2 bp]
  · intro w hw dw ew
    rw [(polyak_interactions x y w τ z).1]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hi,abs_of_nonneg lo]
    have a := mul_le_mul_of_nonneg_left (h.2 w hw dw (ew.trans b)) hi
    have c := mul_le_mul_of_nonneg_left (cross_interval _ _ _ _ hy hw (hd.trans dw.symm) hz ew) lo
    linarith only [a,c,mul_le_mul_of_nonneg_right j.2.1 bp]

def boxed (x : Pair) (D V : ℝ) : Prop := Paired x D 0 V 1

lemma boxed_iff (x : Pair) (D V : ℝ) :
    boxed x D V ↔ |x.q| ≤ V ∧
      ∀ y : Pair, y.live → y.d = D → |y.q| ≤ V → |crossValue x y| ≤ V := by
  norm_num [boxed,Paired]

def box_mix_stmt : Prop :=
  ∀ (x y : Pair) (D V τ : ℝ), 0 ≤ τ → τ ≤ 1 → boxed x D V → boxed y D V →
    y.live → y.d = D → boxed (polyak τ x y) D V

theorem box_mix : box_mix_stmt := by
  intro x y D V τ h u p q l d
  obtain ⟨a,b⟩ := (boxed_iff _ _ _).mp p
  obtain ⟨c,e⟩ := (boxed_iff _ _ _).mp q
  have w := sub_nonneg.mpr u
  rw [boxed_iff]
  constructor
  · have r := (polyak_interactions x y y τ 0).2
    simp only [sub_zero] at r
    rw [r]
    apply (abs_add_le _ _).trans
    apply le_trans (add_le_add (abs_add_le _ _) le_rfl)
    have t : 0 ≤ 2*τ*(1-τ) := by positivity
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (1-τ)),abs_of_nonneg (sq_nonneg τ),
        abs_of_nonneg t]
    linarith only [mul_le_mul_of_nonneg_left a (sq_nonneg (1-τ)),
      mul_le_mul_of_nonneg_left c (sq_nonneg τ),mul_le_mul_of_nonneg_left (b y l d c) t]
  · intro z hz dz ez
    have r := (polyak_interactions x y z τ 0).1
    simp only [sub_zero] at r
    rw [r]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg w,abs_of_nonneg h]
    linarith only [mul_le_mul_of_nonneg_left (b z hz dz ez) w,
      mul_le_mul_of_nonneg_left (e z hz dz ez) h]

inductive Fit (D V y : ℝ) (x : Pair) : ℝ → Pair → Prop
  | start : Fit D V y x 0 x
  | visit {s : ℝ} {r : Pair} (path : Fit D V y x s r)
      (η : ℝ) (pos : 0 < η) (small : η ≤ 1/(2*envelope D V)) :
      Fit D V y x (s+η) (restore D (r.step η y).q)

def exposure_stmt : Prop :=
  ∀ (D V y s : ℝ) (x r : Pair), 0 < D → 0 < V → |y| ≤ V →
    x.live → x.d = D → |x.q| ≤ V → Fit D V y x s r →
    r.live ∧ r.d = D ∧ |r.q| ≤ V ∧
    ∃ k : ℝ, 0 ≤ k ∧ k ≤ Real.exp (-3/4*D*s) ∧ r.q-y = k*(x.q-y)

theorem exposure : exposure_stmt := by
  intro D V y s x r hd hv hy hl hq b path
  induction path with
  | start => exact ⟨hl,hq,b,1,zero_le_one,by simp⟩
  | @visit s r _ η he hu ih =>
    obtain ⟨l,d,t,k,p,e,z⟩ := ih
    obtain ⟨l',d',_,v,_,a,b',c⟩ := normalization r D V η y hd hv l d t hy he hu
    have u : 0 ≤ 1-r.gradGain η y := by linarith
    refine ⟨l',d',v,(1-r.gradGain η y)*k,mul_nonneg u p,?_,?_⟩
    · rw [mul_add,add_comm,Real.exp_add]
      exact mul_le_mul (by linarith [Real.add_one_le_exp (-3/4*D*η)]) e p (Real.exp_pos _).le
    · rw [a,z,mul_assoc]

def fit_error_stmt : Prop :=
  ∀ (D V y s s₀ z B c₀ ρ : ℝ) (x r : Pair), 0 < D → 0 < V → |y| ≤ V →
    x.live → x.d = D → |x.q| ≤ V → Fit D V y x s r → 0 ≤ s₀ → s₀ ≤ s →
    |x.q-z| ≤ B → |y-z| ≤ c₀*B → c₀ ≤ 1 →
    Real.exp (-3/4*D*s₀)+(1-Real.exp (-3/4*D*s₀))*c₀ ≤ ρ →
    r.live ∧ r.d = D ∧ |r.q| ≤ V ∧ |r.q-z| ≤ ρ*B

theorem fit_error : fit_error_stmt := by
  intro D V y s s₀ z B c ρ x r hd hv hy hl hq b path non hs hx h c' hr
  obtain ⟨l,d,v,k,p,e,u⟩ := exposure D V y s x r hd hv hy hl hq b path
  have a : k ≤ Real.exp (-3/4*D*s₀) :=
    e.trans (Real.exp_le_exp.mpr (by nlinarith))
  have q : k+(1-k)*c ≤ ρ := by
    linarith only [hr,mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr c')]
  have i : 0 ≤ 1-k := by
    apply sub_nonneg.mpr
    exact a.trans (Real.exp_le_one_iff.mpr (by nlinarith))
  refine ⟨l,d,v,?_⟩
  rw [show r.q-z = k*(x.q-z)+(1-k)*(y-z) by linarith only [u]]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg p,abs_of_nonneg i]
  linarith only [mul_le_mul_of_nonneg_left hx p,mul_le_mul_of_nonneg_left h i,
    mul_le_mul_of_nonneg_right q ((abs_nonneg _).trans hx)]

structure Run (I : Type) where
  D : ℝ
  V : ℝ
  γ : ℝ
  E : ℝ
  u : ℝ
  ρ : ℝ
  s₀ : ℝ
  dp : 0 < D
  vp : 0 < V
  non : 0 ≤ γ
  lag : 0 ≤ u
  gap : u < ρ
  shrink : ρ < 1
  covered : 0 < s₀
  rate : Real.exp (-3/4*D*s₀)+(1-Real.exp (-3/4*D*s₀))* (γ*(2*lagFactor u ρ-1)) ≤ ρ
  x : ℕ → I → Pair
  y : ℕ → I → Pair
  τ : ℕ → ℝ
  z : I → ℝ
  T : (I → ℝ) → I → ℝ
  init : ∀ i, (x 0 i).live ∧ (x 0 i).d = D ∧ |(x 0 i).q| ≤ V ∧ |(x 0 i).q-z i| ≤ E
  copy : y 0 = x 0
  box : ∀ q, (∀ i, |q i| ≤ V) → ∀ i, |T q i| ≤ V
  bellman : ∀ q B, (∀ i, |q i-z i| ≤ B) → ∀ i, |T q i-z i| ≤ γ*B
  mix : ∀ n, 1-u ≤ τ n ∧ τ n ≤ 1
  target : ∀ n i, y (n+1) i = polyak (τ n) (y n i) (x (n+1) i)
  train : ∀ n i, ∃ s, s₀ ≤ s ∧ Fit D V (T (fun j => (y n j).q) i) (x n i) s (x (n+1) i)

namespace Run
variable {I : Type}

def error (r : Run I) (n : ℕ) := r.E*r.ρ^n

def invariant (r : Run I) (n : ℕ) :=
  ∀ i, (r.x n i).live ∧ (r.x n i).d = r.D ∧ |(r.x n i).q| ≤ r.V ∧
    |(r.x n i).q-r.z i| ≤ r.error n ∧ boxed (r.y n i) r.D r.V ∧
    Paired (r.y n i) r.D (r.z i) (r.error n) (lagFactor r.u r.ρ)

lemma permitted (r : Run I) : r.γ*(2*lagFactor r.u r.ρ-1) ≤ 1 := by
  have h := r.rate
  have u := Real.exp_lt_one_iff.mpr (show -3/4*r.D*r.s₀ < 0 by
    have := mul_pos r.dp r.covered
    linarith)
  by_contra! t
  linarith only [h,r.shrink,mul_pos (sub_pos.mpr u) (sub_pos.mpr t)]

lemma initial (r : Run I) : r.invariant 0 := by
  intro i
  obtain ⟨l,d,v,e⟩ := r.init i
  have a : r.error 0 = r.E := by simp [error]
  rw [a,r.copy]
  have b : boxed (r.x 0 i) r.D r.V :=
    initial_pairing _ _ _ _ _ l d (by simpa using v) le_rfl
  have c := lag_step r.u r.ρ 1 r.lag r.gap r.shrink (by linarith [r.lag]) le_rfl
  exact ⟨l,d,v,e,b,initial_pairing _ _ _ _ _ l d e c.1⟩

lemma progress (r : Run I) (n : ℕ) (h : r.invariant n) : r.invariant (n+1) := by
  intro i
  let q := fun j => (r.y n j).q
  let c := lagFactor r.u r.ρ
  have b : ∀ j, |q j| ≤ r.V :=
    fun j => ((boxed_iff _ _ _).mp (h j).2.2.2.2.1).1
  have v : ∀ j, |q j-r.z j| ≤ (2*c-1)*r.error n :=
    fun j => (h j).2.2.2.2.2.1
  have u := r.bellman q _ v i
  rw [← mul_assoc] at u
  obtain ⟨l,d,t,e,o,w⟩ := h i
  obtain ⟨s,hs,a⟩ := r.train n i
  obtain ⟨L,D,B,H⟩ := fit_error _ _ _ _ _ _ _ _ _ _ _ r.dp r.vp (r.box q b i)
    l d t a r.covered.le hs e u r.permitted r.rate
  obtain ⟨lo,hi⟩ := r.mix n
  have y : boxed (r.x (n+1) i) r.D r.V :=
    initial_pairing _ _ _ _ _ L D (by simpa using B) le_rfl
  have z : r.error (n+1) = r.ρ*r.error n := by rw [error,error,pow_succ]; ring
  rw [r.target,z]
  exact ⟨L,D,B,H,box_mix _ _ _ _ _ (by linarith [r.gap,r.shrink]) hi o y L D,
    propagated_pairing _ _ _ _ _ _ _ _ r.lag r.gap r.shrink lo hi w L D H⟩

end Run

def normalized_convergence_stmt : Prop :=
  ∀ (I : Type) (r : Run I) (n : ℕ) (i : I),
    |(r.x n i).q-r.z i| ≤ r.E*r.ρ^n ∧
    |(r.y n i).q-r.z i| ≤ (2*lagFactor r.u r.ρ-1)*(r.E*r.ρ^n) ∧
    (r.x n i).live ∧ (r.x n i).d = r.D ∧ |(r.x n i).q| ≤ r.V

theorem normalized_convergence : normalized_convergence_stmt := by
  intro I r n i
  have u : r.invariant n := Nat.rec r.initial r.progress n
  obtain ⟨l,d,b,h,_,v⟩ := u i
  exact ⟨h,v.1,l,d,b⟩

def guaranteed_rank_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (r : Run I) (p : ℝ) (k : ℕ),
    0 < p → p < 1 → 0 < k → k ≤ Fintype.card I →
    1 < ratio (Fintype.card I) k p →
    rescaleCut r.V (ratio (Fintype.card I) k p) < r.D →
    ∀ n : ℕ, rankAbove (fun i => (r.x n i).a) p k

theorem guaranteed_rank : guaranteed_rank_stmt := by
  intro I _ r p k hp hu hk hl ha h n
  have b (i : I) := (normalized_convergence I r n i).2.2
  have a : (fun i => (r.x n i).a) = fun i => amp r.D (r.x n i).q := by
    ext i
    rw [← (b i).2.1,(exact_activation _ (b i).1).1]
  rw [a]
  exact (rank_threshold I _ _ p k r.dp r.vp hp hu hk hl ha).mpr h _ fun i => (b i).2.2

def safeRate (u γ h : ℝ) := 1-h*(1-γ)*(1-u)/8

def choose_rate_stmt : Prop :=
  ∀ u γ h : ℝ, 0 ≤ u → u < 1 → 0 ≤ γ → γ < 1 → 0 < h → h ≤ 1 →
    let ρ := safeRate u γ h
    u < ρ ∧ ρ < 1 ∧ (1-h)+h*(γ*(2*lagFactor u ρ-1)) ≤ ρ

theorem choose_rate : choose_rate_stmt := by
  intro u γ h hu h₁ hg h₂ hh h₃ ρ
  have a := sub_pos.mpr h₁
  have b := sub_pos.mpr h₂
  have t : 0 < 1-ρ := by
    unfold ρ safeRate
    rw [sub_sub_cancel]
    positivity
  have c : h*(1-γ) ≤ 1 := by nlinarith
  have l : (1-u)/2 ≤ ρ-u := by
    unfold ρ safeRate
    linarith only [a,mul_le_mul_of_nonneg_right c a.le]
  have e : u < ρ := by linarith
  have k : (1-ρ)*u/(ρ-u) ≤ (1-γ)/4 := by
    rw [div_le_iff₀ (sub_pos.mpr e)]
    have v : 1-ρ ≤ (1-γ)*(1-u)/8 := by
      unfold ρ safeRate
      linarith only [mul_le_mul_of_nonneg_right h₃ (mul_nonneg a.le b.le)]
    linarith only [v,mul_le_mul_of_nonneg_left l b.le,
      mul_le_of_le_one_right t.le h₁.le]
  have r : γ*(2*lagFactor u ρ-1) ≤ 1-(1-γ)/2 := by
    unfold lagFactor
    linarith only [mul_le_mul_of_nonneg_left k hg,mul_le_of_le_one_left b.le h₂.le]
  refine ⟨e,by linarith,?_⟩
  have p : 1-ρ ≤ h*(1-γ)/2 := by
    unfold ρ safeRate
    linarith only [mul_nonneg hh.le b.le,mul_nonneg (mul_nonneg hh.le b.le) hu]
  linarith only [p,mul_le_mul_of_nonneg_left r hh.le]

def responseRate (D s u γ : ℝ) :=
  safeRate u γ (1-Real.exp (-3/4*D*s))

def rate_feasible_stmt : Prop :=
  ∀ D s u γ : ℝ, 0 < D → 0 < s → 0 ≤ u → u < 1 → 0 ≤ γ → γ < 1 →
    let ρ := responseRate D s u γ
    u < ρ ∧ ρ < 1 ∧
    Real.exp (-3/4*D*s)+(1-Real.exp (-3/4*D*s))*(γ*(2*lagFactor u ρ-1)) ≤ ρ

theorem rate_feasible : rate_feasible_stmt := by
  intro D s u γ hd hs h₀ h₁ hg h
  have v := Real.exp_lt_one_iff.mpr (show -3/4*D*s < 0 by linarith only [mul_pos hd hs])
  simpa only [responseRate,sub_sub_cancel] using
    choose_rate u γ (1-Real.exp (-3/4*D*s)) h₀ h₁ hg h (sub_pos.mpr v)
      (by linarith [Real.exp_pos (-3/4*D*s)])

def fitN (D η y : ℝ) (x : Pair) (n : ℕ) :=
  (fun r : Pair => restore D (r.step η y).q)^[n] x

def realizable_fit_stmt : Prop :=
  ∀ (x : Pair) (D V y η : ℝ) (n : ℕ), 0 < η → η ≤ 1/(2*envelope D V) →
    Fit D V y x (n*η) (fitN D η y x n)

theorem realizable_fit : realizable_fit_stmt := by
  intro x D V y η n he hu
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact Fit.start
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,fitN,Function.iterate_succ_apply']
    exact Fit.visit ih η he hu

structure Protocol (I : Type) where
  D : ℝ
  V : ℝ
  γ : ℝ
  E : ℝ
  u : ℝ
  s : ℝ
  η : ℝ
  T : (I → ℝ) → I → ℝ
  z : I → ℝ
  init : I → ℝ
  τ : ℕ → ℝ
  visits : ℕ → I → ℕ
  dp : 0 < D
  vp : 0 < V
  non : 0 ≤ γ
  discount : γ < 1
  lag : 0 ≤ u
  update : u < 1
  pos : 0 < s
  lr : 0 < η
  small : η ≤ 1/(2*envelope D V)
  initial : ∀ i, |init i| ≤ V ∧ |init i-z i| ≤ E
  mix : ∀ n, 1-u ≤ τ n ∧ τ n ≤ 1
  coverage : ∀ n i, s ≤ visits n i*η
  bounded : ∀ q, (∀ i, |q i| ≤ V) → ∀ i, |T q i| ≤ V
  control : ∀ q B, (∀ i, |q i-z i| ≤ B) → ∀ i, |T q i-z i| ≤ γ*B

namespace Protocol
variable {I : Type}

def path (r : Protocol I) : ℕ → (I → Pair) × (I → Pair)
  | 0 => let a := fun i => restore r.D (r.init i)
         (a,a)
  | n+1 =>
    let (x,y) := r.path n
    let q := r.T (fun j => (y j).q)
    let g := fun i => fitN r.D r.η (q i) (x i) (r.visits n i)
    (g,fun i => polyak (r.τ n) (y i) (g i))

def run (r : Protocol I) : Run I where
  D := r.D
  V := r.V
  γ := r.γ
  E := r.E
  u := r.u
  ρ := responseRate r.D r.s r.u r.γ
  s₀ := r.s
  dp := r.dp
  vp := r.vp
  non := r.non
  lag := r.lag
  gap := (rate_feasible _ _ _ _ r.dp r.pos r.lag r.update r.non r.discount).1
  shrink := (rate_feasible _ _ _ _ r.dp r.pos r.lag r.update r.non r.discount).2.1
  covered := r.pos
  rate := (rate_feasible _ _ _ _ r.dp r.pos r.lag r.update r.non r.discount).2.2
  x := fun n => (r.path n).1
  y := fun n => (r.path n).2
  τ := r.τ
  z := r.z
  T := r.T
  init := by
    intro i
    obtain ⟨h,z,d⟩ := positive_restore r.D (r.init i) r.dp
    simp only [path,z]
    exact ⟨h,d,r.initial i⟩
  copy := rfl
  box := r.bounded
  bellman := r.control
  mix := r.mix
  target := by
    intro n i
    rw [path]
  train := by
    intro n i
    rw [path]
    exact ⟨_,r.coverage n i,realizable_fit _ _ _ _ _ _ r.lr r.small⟩

end Protocol

def actual_replay_stmt : Prop :=
  ∀ (I : Type) (r : Protocol I) (n : ℕ) (i : I),
    |((r.path n).1 i).q-r.z i| ≤ r.E * (responseRate r.D r.s r.u r.γ)^n ∧
    Tendsto (fun k => ((r.path k).1 i).q) atTop (𝓝 (r.z i))

theorem actual_replay : actual_replay_stmt := by
  intro I r n i
  have b (k : ℕ) := (normalized_convergence I r.run k i).1
  refine ⟨b n,?_⟩
  have a := r.run.lag.trans r.run.gap.le
  have u := (tendsto_pow_atTop_nhds_zero_of_lt_one a r.run.shrink).const_mul r.run.E
  rw [mul_zero] at u
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) ?_ u
  intro k
  rw [Real.dist_eq]
  exact b k

section Control

variable {I S : Type} [Fintype I] [Fintype S]
structure Optimality (I S : Type) [Fintype I] [Fintype S] where
  γ : ℝ
  r : I → ℝ
  P : I → S → ℝ
  options : S → Finset I
  admits : ∀ s, (options s).Nonempty
  non : ∀ i s, 0 ≤ P i s
  one : ∀ i, ∑ s, P i s = 1
  pos : 0 ≤ γ
  disc : γ < 1

def best (m : Optimality I S) (q : I → ℝ) (s : S) :=
  (m.options s).sup' (m.admits s) q

def optimal (m : Optimality I S) (q : I → ℝ) (i : I) :=
  m.r i + m.γ*∑ s, m.P i s*best m q s

lemma comparison (m : Optimality I S) (q r : I → ℝ) (B : ℝ)
    (h : ∀ i, q i-r i ≤ B) (s : S) : best m q s-best m r s ≤ B := by
  rw [sub_le_iff_le_add]
  apply sup'_le
  intro i hi
  have e : r i ≤ best m r s := le_sup' r hi
  linarith [h i]

def bellman_contraction_stmt : Prop :=
  ∀ (I S : Type) [Fintype I] [Fintype S] (m : Optimality I S) (q r : I → ℝ) (B : ℝ),
    (∀ i, |q i-r i| ≤ B) → ∀ i, |optimal m q i-optimal m r i| ≤ m.γ*B

theorem bellman_contraction : bellman_contraction_stmt := by
  intro I S _ _ m q r B h i
  have b (s : S) : |best m q s-best m r s| ≤ B := by
    have a := comparison m q r B (fun j => (abs_le.mp (h j)).2) s
    have c := comparison m r q B (fun j => by linarith [(abs_le.mp (h j)).1]) s
    exact abs_le.mpr ⟨by linarith,a⟩
  simp only [optimal,add_sub_add_left_eq_sub,← mul_sub,← sum_sub_distrib]
  rw [abs_mul,abs_of_nonneg m.pos]
  apply mul_le_mul_of_nonneg_left _ m.pos
  have u := weighted_abs (m.P i) (fun s => best m q s-best m r s) (fun _ => B)
    0 (m.non i) (m.one i) (fun j => by simpa using b j)
  rwa [sub_zero,← sum_mul,m.one,one_mul] at u

def value_box_stmt : Prop :=
  ∀ (I S : Type) [Fintype I] [Fintype S] (m : Optimality I S) (V : ℝ),
    (∀ i, |m.r i| ≤ (1-m.γ)*V) →
    ∀ q, (∀ i, |q i| ≤ V) → ∀ i, |optimal m q i| ≤ V

theorem value_box : value_box_stmt := by
  intro I S _ _ m V h q b i
  have z : optimal m 0 i = m.r i := by
    have u (s : S) : best m 0 s = 0 := by
      apply le_antisymm
      · exact sup'_le _ _ (fun _ _ => le_rfl)
      · obtain ⟨j,hj⟩ := m.admits s
        exact le_sup' (0 : I → ℝ) hj
    simp [optimal,u]
  have v := bellman_contraction _ _ m q 0 V (fun j => by simpa using b j) i
  rw [z] at v
  rw [abs_le] at v ⊢
  constructor <;> linarith [(abs_le.mp (h i)).1,(abs_le.mp (h i)).2]

end Control

def series (x : ℝ) (n : ℕ) := ∑ i ∈ range n, x^i

lemma geom_identity (x : ℝ) (n : ℕ) :
    (1-x)*series x n = 1-x^n := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    rw [show series x (n+1) = series x n + x^n from sum_range_succ _ _,pow_succ]
    linarith

def kernel_ratio_stmt : Prop :=
  ∀ n : ℕ, 0 < n →
    1 ≤ series (1/16) n ∧ series (1/16) n ≤ series (1/4) n ∧
    3/4*series (1/4) n ≤ series (1/16) n ∧
    (1/16)/(1/4) < series (1/16) n / series (1/4) n

theorem kernel_ratio : kernel_ratio_stmt := by
  intro n h
  have a : 1 ≤ series (1/16) n := by
    have v := single_le_sum (s := range n) (f := fun i => (1/16:ℝ)^i)
      (fun _ _ => by positivity) (mem_range.mpr h)
    simpa [series] using v
  have b : series (1/16) n ≤ series (1/4) n :=
    sum_le_sum fun _ _ => pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have e := geom_identity (1/4) n
  have p : 0 < series (1/4) n := by linarith
  have g : 3/4*series (1/4) n ≤ series (1/16) n :=
    by linarith [show (0:ℝ) ≤ (1/4)^n by positivity]
  exact ⟨a,b,g,(lt_div_iff₀ p).mpr (by linarith)⟩

def swap_parity_stmt : Prop :=
  ∀ (a : ℝ) (n : ℕ), 0 < a → a < 1 →
    (1+a)/2*(series a (2*n)+series (-a) (2*n)) = series a (2*n) ∧
    series a (2*n+1) < (1+a)/2*(series a (2*n+1)+series (-a) (2*n+1))

theorem swap_parity : swap_parity_stmt := by
  intro a n ha _
  have e := geom_identity a (2*n)
  have f := geom_identity (-a) (2*n)
  rw [pow_mul,neg_sq,← pow_mul] at f
  have g := geom_identity a (2*n+1)
  have k := geom_identity (-a) (2*n+1)
  rw [pow_succ,pow_mul,neg_sq,← pow_mul] at k
  rw [pow_succ] at g
  have p : 0 < a^(2*n)*a := by positivity
  constructor <;> linarith

def nonnormal_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (P : I → I → ℝ) (i j : I), (∀ k, P k i = 0) →
    P i j ≠ 0 → (∑ k, P k i*P k i) < ∑ k, P i k*P i k

theorem nonnormal : nonnormal_stmt := by
  intro I _ P i j h e
  simp only [h,mul_zero,sum_const_zero]
  exact lt_of_lt_of_le (mul_self_pos.mpr e)
    (single_le_sum (f := fun k => P i k*P i k) (fun _ _ => mul_self_nonneg _) (mem_univ j))

def flow_invariants_stmt : Prop :=
  ∀ (a w : ℝ → ℝ) (y t : ℝ), 0 < a t →
    HasDerivAt a ((y-a t*w t)*w t) t → HasDerivAt w ((y-a t*w t)*a t) t →
    HasDerivAt (fun s => a s^2-w s^2) 0 t ∧
    HasDerivAt (fun s => a s*w s) ((y-a t*w t)*(a t^2+w t^2)) t ∧
    HasDerivAt (fun s => w s/a s)
      (y*(1-(w t/a t)^2)-(a t^2-w t^2)*(w t/a t)) t

theorem flow_invariants : flow_invariants_stmt := by
  intro a w y t h ha hw
  refine ⟨?_,?_,?_⟩
  · convert (ha.pow 2).fun_sub (hw.pow 2) using 1
    ring
  · convert ha.fun_mul hw using 1
    ring
  · convert hw.fun_div ha h.ne' using 1
    field_simp

def flow_crossratio_stmt : Prop :=
  ∀ (v : ℝ → ℝ) (a b y d t : ℝ), v t ≠ b → y*(a+b) = -d → a*b = -1 →
    HasDerivAt v (y*(1-(v t)^2)-d*v t) t →
    HasDerivAt (fun s => (v s-a)/(v s-b))
      (-(y*(a-b))*((v t-a)/(v t-b))) t

theorem flow_crossratio : flow_crossratio_stmt := by
  intro v a b y d t h u w hv
  have x : y*(1-(v t)^2)-d*v t = -y*(v t-a)*(v t-b) := by
    linarith only [congrArg (fun z => z*v t) u,congrArg (fun z => z*y) w]
  rw [x] at hv
  have e := sub_ne_zero.mpr h
  convert (hv.sub_const a).fun_div (hv.sub_const b) e using 1
  field_simp
  ring

def toll (u : ℝ) := -Real.log (1-u^2)
def tilt (u : ℝ) := (Real.log (1+u)-Real.log (1-u))/2
def axis (x : Pair) := (Real.log x.plus-Real.log x.minus)/2

lemma residual_small {η q y : ℝ} (he : 0 < η) (hu : η ≤ 1/8)
    (hq : |q| ≤ 1) (hy : |y| = 1) : |η*(y-q)| ≤ 1/4 := by
  rw [abs_mul,abs_of_pos he]
  linarith only [hu,mul_le_mul_of_nonneg_left (error_bound hq hy.le) he.le]

lemma one_minus_sq (x : ℝ) (h : |x| ≤ 1/4) : 3/4 ≤ 1-x^2 := by
  have k := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at k
  linarith

def toll_scale_stmt : Prop := ∀ x : ℝ, |x| ≤ 1/4 → x^2 ≤ toll x ∧ toll x ≤ 4/3*x^2

theorem toll_scale : toll_scale_stmt := by
  intro x h
  have e := one_minus_sq x h
  have p : 0 < 1-x^2 := by linarith
  have a := Real.log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [Real.log_inv,inv_eq_one_div] at a
  have t : 1/(1-x^2) ≤ 1+4/3*x^2 := by
    rw [div_le_iff₀ p]
    linarith only [mul_le_mul_of_nonneg_right e (sq_nonneg x)]
  unfold toll
  exact ⟨by linarith [Real.log_le_sub_one_of_pos p],by linarith⟩

def log_drift_stmt : Prop :=
  ∀ η q : ℝ, 0 < η → η ≤ 1/8 → |q| ≤ 1 →
    toll η ≤ (toll (η*(1-q))+toll (η*(-1-q)))/2

theorem log_drift : log_drift_stmt := by
  intro η q he hu hq
  let a := η*(1-q)
  let b := η*(-1-q)
  have ga := one_minus_sq a (residual_small he hu hq (by norm_num : |(1:ℝ)|=1))
  have gb := one_minus_sq b (residual_small he hu hq (by norm_num : |(-1:ℝ)|=1))
  have pa : 0 < 1-a^2 := by linarith
  have pb : 0 < 1-b^2 := by linarith
  have pe : 0 < 1-η^2 := by nlinarith
  have v : (1-a^2)*(1-b^2) ≤ (1-η^2)*(1-η^2) := by
    have k : (1-a^2)+(1-b^2) ≤ 2*(1-η^2) := by
      unfold a b
      linarith only [sq_nonneg (η*q)]
    have t := pow_le_pow_left₀ (add_pos pa pb).le k 2
    nlinarith [sq_nonneg ((1-a^2)-(1-b^2))]
  have d := Real.log_le_log (mul_pos pa pb) v
  rw [Real.log_mul pa.ne' pb.ne',Real.log_mul pe.ne' pe.ne'] at d
  change toll η ≤ (toll a+toll b)/2
  unfold toll
  linarith

lemma log_lip (x y : ℝ) (hx : 3/4 ≤ x) (hy : 3/4 ≤ y) :
    |Real.log x-Real.log y| ≤ 4/3*|x-y| := by
  have b (x y : ℝ) (h : 3/4 ≤ x) (k : 3/4 ≤ y) :
      Real.log x-Real.log y ≤ 4/3*|x-y| := by
    have px : 0 < x := by linarith
    have py : 0 < y := by linarith
    rw [← Real.log_div px.ne' py.ne']
    apply (Real.log_le_sub_one_of_pos (div_pos px py)).trans
    rw [sub_le_iff_le_add,div_le_iff₀ py]
    linarith only [le_abs_self (x-y),mul_le_mul_of_nonneg_right k (abs_nonneg (x-y))]
  have e := b y x hy hx
  rw [abs_sub_comm y] at e
  exact abs_le.mpr ⟨by linarith,b x y hx hy⟩

def toll_error_stmt : Prop :=
  ∀ η q y : ℝ, 0 < η → η ≤ 1/8 → |q| ≤ 1 → |y| = 1 →
    |toll (η*(y-q))-toll η| ≤ 4*η^2*|q|

theorem toll_error : toll_error_stmt := by
  intro η q y he hu hq hy
  have a := one_minus_sq _ (residual_small he hu hq hy)
  have b := one_minus_sq η (by rw [abs_of_pos he]; linarith)
  have k : y^2 = 1 := by rw [← sq_abs,hy,one_pow]
  have j : (1-(η*(y-q))^2)-(1-η^2) = η^2*q*(2*y-q) := by
    linarith only [congrArg (fun z => η^2*z) k]
  unfold toll
  rw [neg_sub_neg,abs_sub_comm]
  apply (log_lip _ _ a b).trans
  rw [j,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _)]
  have t : |2*y-q| ≤ 3 := by
    apply (abs_sub _ _).trans
    rw [abs_mul,hy,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  linarith only [mul_le_mul_of_nonneg_left t (show 0 ≤ η^2*|q| by positivity)]

lemma tilt_mono (u v : ℝ) (hu : |u| ≤ 1/4) (hv : |v| ≤ 1/4) (h : u ≤ v) :
    tilt u ≤ tilt v := by
  obtain ⟨a,b⟩ := abs_le.mp hu
  obtain ⟨c,d⟩ := abs_le.mp hv
  unfold tilt
  linarith only [Real.log_le_log (by linarith : 0 < 1+u) (by linarith : 1+u ≤ 1+v),
    Real.log_le_log (by linarith : 0 < 1-v) (by linarith : 1-v ≤ 1-u)]

lemma tilt_small (u : ℝ) (h : |u| ≤ 1/4) : |tilt u| ≤ 1 := by
  obtain ⟨a,b⟩ := abs_le.mp h
  have e := log_lip (1+u) (1-u) (by linarith) (by linarith)
  rw [show (1+u)-(1-u) = 2*u by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at e
  rw [tilt,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

def log_updates_stmt : Prop :=
  ∀ (x : Pair) (u : ℝ), x.live → |u| ≤ 1/4 →
    Real.log (x.raw u).d = Real.log x.d - toll u ∧
    axis (x.raw u) = axis x + tilt u

theorem log_updates : log_updates_stmt := by
  intro x u hx hu
  obtain ⟨h,_,p,m⟩ := exact_updates x u
  obtain ⟨a,b⟩ := (x.live_iff).mp hx
  obtain ⟨c,d⟩ := abs_le.mp hu
  have j : 0 < 1-u^2 := by linarith [one_minus_sq u hu]
  rw [h,Real.log_mul (x.balanced hx).ne' j.ne',axis,p,m,
    Real.log_mul a.ne' (by linarith),Real.log_mul b.ne' (by linarith)]
  unfold toll axis tilt
  exact ⟨by ring,by ring⟩

def cold_direction_stmt : Prop :=
  ∀ (x : Pair) (η y : ℝ), x.live → |x.q| ≤ 1 → |y| = 1 → 0 < η → η ≤ 1/8 →
    (0 ≤ axis x → axis (x.step η y) ≤ axis x + tilt (η*y)) ∧
    (axis x ≤ 0 → axis x + tilt (η*y) ≤ axis (x.step η y)) ∧
    |axis (x.step η y)-axis x| ≤ 1

theorem cold_direction : cold_direction_stmt := by
  intro x η y h b t hp hu
  have a := residual_small hp hu b t
  have w : |η*y| ≤ 1/4 := by rw [abs_mul,t,abs_of_pos hp]; linarith
  obtain ⟨p,m⟩ := (x.live_iff).mp h
  rw [Pair.step,(log_updates _ _ h a).2]
  refine ⟨?_,?_,by simpa using tilt_small _ a⟩
  · intro u
    have v : x.minus ≤ x.plus := (Real.log_le_log_iff m p).mp (by unfold axis at u; linarith)
    have z : 0 ≤ x.w := by unfold Pair.minus Pair.plus at v; linarith
    have r : 0 ≤ x.q := mul_nonneg (x.positive h).le z
    exact add_le_add_left (tilt_mono _ _ a w (by nlinarith)) _
  · intro u
    have v : x.plus ≤ x.minus := (Real.log_le_log_iff p m).mp (by unfold axis at u; linarith)
    have z : x.w ≤ 0 := by unfold Pair.minus Pair.plus at v; linarith
    have r : x.q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (x.positive h).le z
    exact add_le_add_left (tilt_mono _ _ w a (by nlinarith)) _

def log_sandwich_stmt : Prop :=
  ∀ x : Pair, x.live →
    Real.log x.d/2 ≤ Real.log x.a ∧ Real.log x.a ≤ Real.log x.d/2+|axis x|

theorem log_sandwich : log_sandwich_stmt := by
  intro x h
  obtain ⟨p,m⟩ := (x.live_iff).mp h
  have u := x.positive h
  constructor
  · have l : x.d ≤ x.a^2 := by unfold Pair.d; linarith [sq_nonneg x.w]
    have e := Real.log_le_log (x.balanced h) l
    rw [Real.log_pow] at e
    norm_num at e
    linarith
  · rw [x.identity,Real.log_mul p.ne' m.ne',axis]
    have l := le_abs_self ((Real.log x.plus-Real.log x.minus)/2)
    have r := neg_le_abs ((Real.log x.plus-Real.log x.minus)/2)
    rcases le_total 0 x.w with a|a
    · linarith [Real.log_le_log u (show x.a ≤ x.plus by unfold Pair.plus; linarith)]
    · linarith [Real.log_le_log u (show x.a ≤ x.minus by unfold Pair.minus; linarith)]

structure Noisy where
  η : ℕ → ℝ
  y : ℕ → ℝ
  signs : ∀ n, |y n| = 1
  lr : ∀ n, 0 < η n
  small : ∀ n, η n ≤ 1/8

namespace Noisy

def state (p : Noisy) : ℕ → Pair
  | 0 => ⟨1,0⟩
  | n+1 => (state p n).step (p.η n) (p.y n)

def clock (p : Noisy) (n : ℕ) := ∑ j ∈ range n, toll (p.η j)
def cost (p : Noisy) (n : ℕ) := toll (p.η n*(p.y n-(p.state n).q))
def drift (p : Noisy) (n : ℕ) :=
  (toll (p.η n*(1-(p.state n).q))+toll (p.η n*(-1-(p.state n).q)))/2
def fluct (p : Noisy) (n : ℕ) := ∑ j ∈ range n, (p.cost j-p.drift j)
def signed (p : Noisy) (n : ℕ) := ∑ j ∈ range n, tilt (p.η j*p.y j)

lemma range_step (p : Noisy) (n : ℕ) :
    (p.state n).live ∧ (p.state n).d ≤ 1 ∧ |(p.state n).q| ≤ 1 := by
  induction n with
  | zero => norm_num [state,Pair.live,Pair.d,Pair.q]
  | succ n ih =>
    rw [state]
    exact noisy_invariant _ _ _ ih.1 ih.2.1 ih.2.2 (p.signs n) (p.lr n) (p.small n)

lemma actual_cost (p : Noisy) (n : ℕ) :
    Real.log (p.state n).d = -∑ j ∈ range n, p.cost j := by
  induction n with
  | zero => norm_num [state,Pair.d]
  | succ n ih =>
    have h := p.range_step n
    have v := residual_small (p.lr n) (p.small n) h.2.2 (p.signs n)
    rw [state,Pair.step,(log_updates _ _ h.1 v).1,ih,sum_range_succ]
    unfold cost
    ring

lemma clock_le (p : Noisy) (n : ℕ) :
    Real.log (p.state n).d ≤ -p.clock n-p.fluct n := by
  have v : ∑ j ∈ range n, toll (p.η j) ≤ ∑ j ∈ range n, p.drift j :=
    sum_le_sum fun j _ => log_drift _ _ (p.lr j) (p.small j) (p.range_step j).2.2
  rw [actual_cost,clock,fluct,sum_sub_distrib]
  linarith

end Noisy

def centered_sums_stmt : Prop :=
  ∀ η q : ℝ, tilt (η*1)+tilt (η*(-1)) = 0 ∧
    let a := toll (η*(1-q))
    let b := toll (η*(-1-q))
    (a-(a+b)/2)+(b-(a+b)/2) = 0

theorem centered_sums : centered_sums_stmt := by
  intro η q
  constructor
  · simp only [tilt,mul_one,mul_neg_one,sub_neg_eq_add,← sub_eq_add_neg]
    ring
  · dsimp
    ring

def excursion_stmt : Prop :=
  ∀ (p : Noisy) (n : ℕ) (B : ℝ), (∀ k ≤ n, |p.signed k| ≤ B) →
    |axis (p.state n)-p.signed n| ≤ 1+B

theorem excursion : excursion_stmt := by
  intro p n B
  induction n with
  | zero =>
    intro h
    have b := (abs_nonneg _).trans (h 0 le_rfl)
    simpa [axis,Noisy.state,Pair.plus,Pair.minus,Noisy.signed] using
      (show 0 ≤ 1+B by linarith)
  | succ n ih =>
    intro h
    have a := abs_le.mp (ih (fun k hk => h k (Nat.le_succ_of_le hk)))
    have b := abs_le.mp (h (n+1) le_rfl)
    have hx := p.range_step n
    have v := cold_direction _ _ _ hx.1 hx.2.2 (p.signs n) (p.lr n) (p.small n)
    have u : p.signed (n+1) = p.signed n+tilt (p.η n*p.y n) := sum_range_succ _ _
    rw [Noisy.state,abs_le]
    constructor
    · rcases le_total (axis (p.state n)) 0 with e|e
      · linarith only [v.2.1 e,a.1,u]
      · linarith only [e,b.2,(abs_le.mp v.2.2).1]
    · rcases le_total 0 (axis (p.state n)) with e|e
      · linarith only [v.1 e,a.2,u]
      · linarith only [e,b.1,(abs_le.mp v.2.2).2]

def noisy_envelope_stmt : Prop :=
  ∀ (p : Noisy) (n : ℕ) (B : ℝ), (∀ k ≤ n, |p.signed k| ≤ B) →
    |axis (p.state n)| ≤ 1+2*B ∧
    2*Real.log (p.state n).a ≤ -p.clock n-p.fluct n+2+4*B

theorem noisy_envelope : noisy_envelope_stmt := by
  intro p n B h
  have j := abs_le.mp (excursion p n B h)
  have e := abs_le.mp (h n le_rfl)
  have v : |axis (p.state n)| ≤ 1+2*B := abs_le.mpr ⟨by linarith,by linarith⟩
  exact ⟨v,by linarith [(log_sandwich _ (p.range_step n).1).2,p.clock_le n]⟩

def RegularNoise (p : Noisy) : Prop :=
  Tendsto p.clock atTop atTop ∧
  Tendsto (fun n => p.fluct n / p.clock n) atTop (𝓝 0) ∧
  ∃ B : ℕ → ℝ, (∀ n k, k ≤ n → |p.signed k| ≤ B n) ∧
    Tendsto (fun n => B n/p.clock n) atTop (𝓝 0)

def pathwise_vanishing_stmt : Prop :=
  ∀ p : Noisy, RegularNoise p →
    Tendsto (fun n => (p.state n).a) atTop (𝓝 0) ∧
    Tendsto (fun n => (p.state n).q) atTop (𝓝 0)

theorem pathwise_vanishing : pathwise_vanishing_stmt := by
  intro p h
  obtain ⟨v,f,B,b,t⟩ := h
  have small : ∀ᶠ n in atTop,
      Real.log (p.state n).a ≤ (-1/4)*p.clock n := by
    filter_upwards [v.eventually (eventually_ge_atTop 16),
      f.eventually_const_lt (by norm_num : (-1:ℝ)/8 < 0),
      t.eventually_lt_const (by norm_num : (0:ℝ)<1/16)] with n u k w
    have a : 0 < p.clock n := by linarith
    have c := (lt_div_iff₀ a).mp k
    have d := (div_lt_iff₀ a).mp w
    linarith only [c,d,u,(noisy_envelope p n (B n) (b n)).2]
  have l : Tendsto (fun n => Real.log (p.state n).a) atTop atBot :=
    tendsto_atBot_mono' _ small (v.const_mul_atTop_of_neg (by norm_num : (-1:ℝ)/4 < 0))
  have e : Tendsto (fun n => (p.state n).a) atTop (𝓝 0) := by
    apply (Real.tendsto_exp_atBot.comp l).congr
    exact fun n => Real.exp_log (Pair.positive _ (p.range_step n).1)
  refine ⟨e,?_⟩
  have u := e.mul e
  rw [mul_zero] at u
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) _ u
  intro n
  have a := (p.range_step n).1
  rw [Real.dist_eq,sub_zero,Pair.q,abs_mul,abs_of_pos (Pair.positive _ a)]
  exact mul_le_mul_of_nonneg_left a.le (Pair.positive _ a).le

def weighted_error_stmt : Prop :=
  ∀ (a b : ℕ → ℝ), Tendsto (fun n => ∑ j ∈ range n, a j) atTop atTop →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, |b j| ≤ ε*a j) →
    Tendsto (fun n => (∑ j ∈ range n, b j)/(∑ j ∈ range n, a j)) atTop (𝓝 0)

theorem weighted_error : weighted_error_stmt := by
  intro a b h e
  let u := fun n => ∑ j ∈ range n, a j
  let v := fun n => ∑ j ∈ range n, b j
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 (e (ε/2) (by positivity))
  let A := |v N|-(ε/2)*u N
  have j (n : ℕ) (hn : N ≤ n) : |v n| ≤ A+(ε/2)*u n := by
    induction n,hn using Nat.le_induction with
    | base => unfold A; linarith
    | succ n hn ih =>
      rw [show v (n+1) = v n+b n from sum_range_succ _ _,
          show u (n+1) = u n+a n from sum_range_succ _ _]
      linarith only [abs_add_le (v n) (b n),hN n hn,ih]
  have y : Tendsto (fun n => A/u n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop h
  filter_upwards [h.eventually (eventually_gt_atTop 0),eventually_ge_atTop N,
    y.eventually_lt_const (show 0 < ε/2 by positivity)] with n p t k
  have q : 0 < u n := p
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos q,div_lt_iff₀ q]
  linarith only [(div_lt_iff₀ q).mp k,j n t]

def pathwise_toll_stmt : Prop :=
  ∀ η q y : ℕ → ℝ, (∀ j, 0 < η j ∧ η j ≤ 1/8) → (∀ j, |y j| = 1) →
    Tendsto (fun n => ∑ j ∈ range n, toll (η j)) atTop atTop → Tendsto q atTop (𝓝 0) →
    Tendsto (fun n => (∑ j ∈ range n, toll (η j*(y j-q j))) /
      (∑ j ∈ range n, toll (η j))) atTop (𝓝 1)

theorem pathwise_toll : pathwise_toll_stmt := by
  intro η q y h hy hr hq
  let a := fun j => toll (η j)
  let b := fun j => toll (η j*(y j-q j))-a j
  have e (ε : ℝ) (v : 0 < ε) : ∀ᶠ j in atTop, |b j| ≤ ε*a j := by
    have k := hq.abs
    rw [abs_zero] at k
    filter_upwards [k.eventually_lt_const zero_lt_one,
      k.eventually_lt_const (show 0 < ε/4 by positivity)] with j u l
    have m := h j
    have p : (η j)^2 ≤ a j :=
      (toll_scale (η j) (by rw [abs_of_pos m.1]; linarith [m.2])).1
    apply (toll_error _ _ _ m.1 m.2 u.le (hy j)).trans
    linarith only [mul_le_mul_of_nonneg_left p v.le,
      mul_le_mul_of_nonneg_left l.le (sq_nonneg (η j))]
  have t := (weighted_error a b hr e).add_const 1
  rw [zero_add] at t
  apply t.congr'
  filter_upwards [hr.eventually (eventually_gt_atTop 0)] with n v
  simp only [b,a,sum_sub_distrib]
  rw [sub_div,div_self (ne_of_gt v),sub_add_cancel]

def noise_rates_stmt : Prop :=
  ∀ p : Noisy, RegularNoise p →
    Tendsto (fun n => Real.log (p.state n).d / p.clock n) atTop (𝓝 (-1)) ∧
    Tendsto (fun n => Real.log (p.state n).a / p.clock n) atTop (𝓝 (-1/2))

theorem noise_rates : noise_rates_stmt := by
  intro p h
  have q := (pathwise_vanishing p h).2
  have v := pathwise_toll p.η (fun n => (p.state n).q) p.y
    (fun j => ⟨p.lr j,p.small j⟩) p.signs h.1 q
  have a : Tendsto (fun n => Real.log (p.state n).d / p.clock n) atTop (𝓝 (-1)) := by
    apply v.neg.congr
    intro n
    rw [p.actual_cost,neg_div]
    rfl
  obtain ⟨hc,hf,B,b,t⟩ := h
  have z := (a.div_const 2).add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hc |>.add
    (t.const_mul 2))
  simp only [mul_zero,add_zero] at z
  refine ⟨a,?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (a.div_const 2) z
  · filter_upwards [hc.eventually (eventually_gt_atTop 0)] with n hn
    have k := (log_sandwich _ (p.range_step n).1).1
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right k hn.le
  · filter_upwards [hc.eventually (eventually_gt_atTop 0)] with n hn
    have k := (log_sandwich _ (p.range_step n).1).2
    have u := (noisy_envelope p n (B n) (b n)).1
    have e : Real.log (p.state n).a ≤ Real.log (p.state n).d/2+(1+2*B n) := by linarith
    have c := div_le_div_of_nonneg_right e hn.le
    rw [add_div,div_right_comm _ 2,add_div,mul_div_assoc] at c
    exact c

def persistent_rank_loss_stmt : Prop :=
  ∀ (p : Noisy) (H δ : ℝ), RegularNoise p → 0 < H → 0 < δ → δ < 1 →
    ∀ᶠ n in atTop, ¬rankAbove (fun i : Bool => if i then H else (p.state n).a) (1-δ) 1

theorem persistent_rank_loss : persistent_rank_loss_stmt := by
  intro p H δ h hH hd hu
  have b : 0 < δ/(1-δ)*H := mul_pos (div_pos hd (sub_pos.mpr hu)) hH
  filter_upwards [(pathwise_vanishing p h).1.eventually_lt_const b] with n u
  rw [two_channels H _ δ hH (Pair.positive _ (p.range_step n).1) hd hu]
  exact fun k => u.not_ge k.1.le

def repairCost (x : ℕ → Pair) (η y : ℕ → ℝ) (j : ℕ) :=
  max (Real.log (x (j+1)).d - Real.log ((x j).step (η j) (y j)).d) 0

def repair_identity_stmt : Prop :=
  ∀ (x : ℕ → Pair) (η y : ℕ → ℝ) (j : ℕ), (x j).live → (x (j+1)).live →
    |η j*(y j-(x j).q)| ≤ 1/4 →
    repairCost x η y j =
      max (Real.log ((x (j+1)).d / ((x j).d*(1-(η j*(y j-(x j).q))^2)))) 0 ∧
    repairCost x η y j =
      max (Real.log (x (j+1)).d-Real.log (x j).d+toll (η j*(y j-(x j).q))) 0

theorem repair_identity : repair_identity_stmt := by
  intro x η y j h g t
  have v := (live_update _ _ h (t.trans_lt (by norm_num))).2.1
  unfold repairCost Pair.step
  constructor
  · rw [← (exact_updates _ _).1,Real.log_div (Pair.balanced _ g).ne' v.ne']
  · rw [(log_updates _ _ h t).1]
    congr 1
    ring

def repair_account_stmt : Prop :=
  ∀ (x : ℕ → Pair) (η y : ℕ → ℝ), (∀ j, (x j).live) →
    (∀ j, |η j*(y j-(x j).q)| ≤ 1/4) →
    ∀ n, Real.log (x n).d - Real.log (x 0).d +
      (∑ j ∈ range n, toll (η j*(y j-(x j).q))) ≤ ∑ j ∈ range n, repairCost x η y j

theorem repair_account : repair_account_stmt := by
  intro x η y h k n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,(repair_identity x η y n (h n) (h _) (k n)).2]
    apply le_trans _ (add_le_add le_rfl (le_max_left _ _))
    linarith

def rank_imbalance_stmt : Prop :=
  ∀ (x : ℕ → Pair) (H δ : ℝ), (∀ j, (x j).live) → 0 < H → 0 < δ → δ < 1 →
    Tendsto (fun n => (x n).q) atTop (𝓝 0) →
    (∀ᶠ n in atTop, rankAbove (fun i : Bool => if i then H else (x n).a) (1-δ) 1) →
    ∀ᶠ n in atTop, 3/4*(δ/(1-δ)*H)^2 ≤ (x n).d

theorem rank_imbalance : rank_imbalance_stmt := by
  intro x H δ hx hp hδ hu hq hr
  let z := δ/(1-δ)*H
  have p : 0 < z := mul_pos (div_pos hδ (sub_pos.mpr hu)) hp
  have e := hq.abs
  rw [abs_zero] at e
  filter_upwards [hr,e.eventually_lt_const (show 0 < z^2/2 by positivity)] with n r a
  have j := Pair.positive _ (hx n)
  have u : z < (x n).a := ((two_channels H _ δ hp j hδ hu).mp r).1
  rw [Pair.q,abs_mul,abs_of_pos j] at a
  have b : |(x n).w| ≤ z/2 := by
    by_contra! v
    nlinarith
  change 3/4*z^2 ≤ (x n).a^2-(x n).w^2
  have y := pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs] at y
  nlinarith

def unavoidable_cost_stmt : Prop :=
  ∀ (x : ℕ → Pair) (η y : ℕ → ℝ) (H δ : ℝ),
    (∀ j, (x j).live) → (∀ j, 0 < η j ∧ η j ≤ 1/8) → (∀ j, |y j| = 1) →
    (∀ j, |η j*(y j-(x j).q)| ≤ 1/4) →
    0 < H → 0 < δ → δ < 1 →
    Tendsto (fun n => ∑ j ∈ range n, toll (η j)) atTop atTop →
    Tendsto (fun n => (x n).q) atTop (𝓝 0) →
    (∀ᶠ n in atTop, rankAbove (fun i : Bool => if i then H else (x n).a) (1-δ) 1) →
    ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, 1-ε ≤ (∑ j ∈ range n, repairCost x η y j)/(∑ j ∈ range n, toll (η j))

theorem unavoidable_cost : unavoidable_cost_stmt := by
  intro x η y H δ hx he hy h hp hd hu hr hq hk ε hv
  let d := 3/4*(δ/(1-δ)*H)^2
  have k : 0 < δ/(1-δ)*H := mul_pos (div_pos hd (sub_pos.mpr hu)) hp
  have dp : 0 < d := by unfold d; positivity
  have v := pathwise_toll η (fun n => (x n).q) y he hy hr hq
  have u := ((tendsto_const_nhds (x := Real.log d-Real.log (x 0).d)).div_atTop hr).add v
  rw [zero_add] at u
  filter_upwards [rank_imbalance x H δ hx hp hd hu hq hk,
    u.eventually_const_lt (show 1-ε < 1 by linarith),hr.eventually (eventually_gt_atTop 0)]
    with n a b c
  apply b.le.trans
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ c.le
  linarith only [Real.log_le_log dp a,repair_account x η y hx h n]

def noisy_jump_stmt : Prop :=
  ∀ (x : Pair) (η y : ℝ), |x.q| ≤ 1/2 → |y| = 1 → 0 < η → η ≤ 1/8 →
    3/8*η*x.d ≤ |(x.step η y).q-x.q|

theorem noisy_jump : noisy_jump_stmt := by
  intro x η y h t p u
  have c := (correction_term x η y 1 (by linarith) t.le p.le (by linarith)).2
  have a := (size_invariant x).2.2.1
  have b : 3/4*η*x.size ≤ x.gradGain η y := by
    unfold Pair.gradGain
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp c).1 p.le]
  have v : 0 ≤ x.gradGain η y := le_trans (by
    have : 0 ≤ x.size := (abs_nonneg _).trans a
    positivity) b
  have k := abs_add_le (y-x.q) x.q
  rw [sub_add_cancel,t] at k
  rw [gain_prediction,show (1-x.gradGain η y)*x.q+x.gradGain η y*y-x.q =
      x.gradGain η y*(y-x.q) by ring,abs_mul,abs_of_nonneg v]
  linarith only [mul_le_mul_of_nonneg_left (show 1/2 ≤ |y-x.q| by linarith) v,b,
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans a) p.le]

def fixed_step_obstruction_stmt : Prop :=
  ∀ (x : ℕ → Pair) (y : ℕ → ℝ) (H δ η : ℝ),
    (∀ j, (x j).live) → (∀ j, |y j| = 1) → 0 < H → 0 < δ → δ < 1 →
    0 < η → η ≤ 1/8 → (∀ j, (x (j+1)).q = ((x j).step η (y j)).q) →
    Tendsto (fun n => (x n).q) atTop (𝓝 0) →
    ¬(∀ᶠ n in atTop, rankAbove (fun i : Bool => if i then H else (x n).a) (1-δ) 1)

theorem fixed_step_obstruction : fixed_step_obstruction_stmt := by
  intro x y H δ η hx hy hp hd hu he hv hg hq hr
  have k : 0 < δ/(1-δ)*H := mul_pos (div_pos hd (sub_pos.mpr hu)) hp
  have u := ((hq.comp (tendsto_add_atTop_nat 1)).sub hq).abs
  rw [sub_zero,abs_zero] at u
  have v := hq.abs
  rw [abs_zero] at v
  have p : 0 < 3/8*η*(3/4*(δ/(1-δ)*H)^2) := by positivity
  obtain ⟨n,a,b,c⟩ := ((rank_imbalance x H δ hx hp hd hu hq hr).and
    ((u.eventually_lt_const p).and (v.eventually_lt_const (by norm_num : (0:ℝ)<1/2)))).exists
  apply b.not_ge
  change _ ≤ |(x (n+1)).q-(x n).q|
  rw [hg]
  exact (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 3/8*η)).trans
    (noisy_jump _ _ _ c.le (hy n) he hv)

def restored_cost_stmt : Prop :=
  ∀ (x : ℕ → Pair) (η y : ℕ → ℝ) (δ : ℝ),
    (∀ j, (x j).live) → (∀ j, (x j).d = 1) → (∀ j, 0 < η j ∧ η j ≤ 1/8) →
    (∀ j, |y j| = 1) → (∀ j, |(x j).q| ≤ 1) → 0 < δ → δ < 1/2 →
    Tendsto (fun n => ∑ j ∈ range n, toll (η j)) atTop atTop →
    Tendsto (fun n => (x n).q) atTop (𝓝 0) →
    Tendsto (fun n => (∑ j ∈ range n, repairCost x η y j)/(∑ j ∈ range n, toll (η j)))
      atTop (𝓝 1) ∧
    ∀ᶠ n in atTop, rankAbove (fun i : Bool => if i then (1:ℝ) else (x n).a) (1-δ) 1

theorem restored_cost : restored_cost_stmt := by
  intro x η y δ hx d h hy b hd hu hr hq
  have k (j : ℕ) : repairCost x η y j = toll (η j*(y j-(x j).q)) := by
    have t := residual_small (h j).1 (h j).2 (b j) (hy j)
    rw [(repair_identity x η y j (hx _) (hx _) t).2,d,d,sub_self,zero_add,
      max_eq_left ((sq_nonneg _).trans (toll_scale _ t).1)]
  simp only [k]
  refine ⟨pathwise_toll η (fun n => (x n).q) y h hy hr hq,?_⟩
  have v : Tendsto (fun n => (x n).a) atTop (𝓝 1) := by
    have u : Tendsto (fun n => amp 1 (x n).q) atTop (𝓝 (amp 1 0)) := by
      unfold amp envelope
      exact (((tendsto_const_nhds (x := (1:ℝ))).add
        ((tendsto_const_nhds.add ((hq.pow 2).const_mul 4)).sqrt)).div_const 2).sqrt
    rw [show amp 1 0 = 1 by norm_num [amp,envelope]] at u
    apply u.congr
    intro n
    have := (exact_activation (x n) (hx n)).1
    rwa [d] at this
  have a : δ/(1-δ)*1 < 1 := by
    rw [mul_one,div_lt_iff₀ (by linarith : 0 < 1-δ)]
    linarith
  have c : 1 < (1-δ)/δ*1 := by
    rw [mul_one,lt_div_iff₀ hd]
    linarith
  filter_upwards [v.eventually_const_lt a,v.eventually_lt_const c] with n f g
  exact (two_channels 1 _ δ one_pos (Pair.positive _ (hx n)) hd (by linarith)).mpr ⟨f,g⟩

def Pair.quadratic (x : Pair) : Prop :=
  x.plus^2-x.minus^2 = 4*x.q ∧ x.plus^2+x.minus^2 = 2*x.size

lemma Pair.coords (x : Pair) : x.quadratic := by
  unfold Pair.quadratic Pair.plus Pair.minus Pair.q Pair.size
  exact ⟨by ring,by ring⟩

lemma Pair.small (x : Pair) (a : x.live) (b : x.d ≤ 1) (c : |x.q| ≤ 1) :
    x.plus^2 ≤ 6 ∧ x.minus^2 ≤ 6 := by
  have z := size_invariant x
  have p := x.balanced a
  have k := pow_le_pow_left₀ (abs_nonneg _) c 2
  rw [sq_abs] at k
  have t : x.size ≤ 3 := by nlinarith [z.1]
  exact ⟨by nlinarith [x.coords.2,sq_nonneg x.minus],
    by nlinarith [x.coords.2,sq_nonneg x.plus]⟩

lemma log_lip_one (x y : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    |Real.log x-Real.log y| ≤ |x-y| := by
  have e (x y : ℝ) (h : 1 ≤ x) (k : 1 ≤ y) : Real.log x-Real.log y ≤ |x-y| := by
    have xp : 0 < x := by linarith
    have yp : 0 < y := by linarith
    rw [← Real.log_div xp.ne' yp.ne']
    apply (Real.log_le_sub_one_of_pos (div_pos xp yp)).trans
    rw [sub_le_iff_le_add,div_le_iff₀ yp]
    linarith only [le_abs_self (x-y),mul_le_mul_of_nonneg_left k (abs_nonneg (x-y))]
  have v := e y x hy hx
  rw [abs_sub_comm y] at v
  exact abs_le.mpr ⟨by linarith,e x y hx hy⟩

def post_gain_stmt : Prop :=
  ∀ (x : Pair) (u : ℝ), x.live → 0 < u → u < 1 →
    (x.raw u).live ∧ (x.raw u).minus ≤ x.minus ∧
    x.q+u*|x.q| ≤ (x.raw u).q

theorem post_gain : post_gain_stmt := by
  intro x u h p t
  have m := ((x.live_iff).mp h).2
  have a := (size_invariant x).2.1
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at a
  have e : -|x.q| ≤ u*x.q := by
    linarith only [mul_le_mul_of_nonneg_left (neg_le_abs x.q) p.le,
      mul_le_mul_of_nonneg_right t.le (abs_nonneg x.q)]
  have b := exact_updates x u
  rw [b.2.1,b.2.2.2]
  refine ⟨(live_update x u h (by rwa [abs_of_pos p])).1,by nlinarith,?_⟩
  linarith only [mul_le_mul_of_nonneg_left a p.le,mul_le_mul_of_nonneg_left e p.le]

structure Switch where
  x : Pair
  c : ℝ
  B : ℝ
  r : ℝ
  live : x.live
  box : |x.q| ≤ 1
  d : x.d ≤ 1
  threshold : 1 < c
  up : c < B
  rate : 0 < r
  safe : r*(B+1) < 1

namespace Switch

def state (s : Switch) : ℕ → Pair
  | 0 => s.x
  | n+1 => (state s n).step s.r s.B

def gap (s : Switch) := s.B-s.c
def cap (s : Switch) := 4*(4*s.c+6)
def velocity (s : Switch) := Real.log (1+s.r*s.B)
def beforeHit (s : Switch) (n : ℕ) := ∀ i < n, (s.state i).q < s.c

lemma positive_gap (s : Switch) : 0 < s.gap := sub_pos.mpr s.up

lemma progress (s : Switch) (x : Pair) (h : x.live) (lo : -1 ≤ x.q) (hi : x.q < s.c) :
    let z := x.step s.r s.B
    z.live ∧ z.minus ≤ x.minus ∧ x.q ≤ z.q ∧
    z.plus^2 ≤ 4*x.plus^2 ∧
    Real.log x.plus + Real.log (1+s.r*s.gap) ≤ Real.log z.plus ∧
    |Real.log z.plus - Real.log x.plus - s.velocity| * s.gap ≤ z.q-x.q := by
  let u := s.r*(s.B-x.q)
  have he := s.rate
  have hg := s.positive_gap
  have pos : 0 < s.B := by linarith [s.threshold,s.up]
  have a : s.r*s.gap ≤ u := mul_le_mul_of_nonneg_left (sub_le_sub_left hi.le _) he.le
  have b : 0 < u := (mul_pos he hg).trans_le a
  have k : u < 1 := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (by linarith : s.B-x.q ≤ s.B+1) he.le) s.safe
  obtain ⟨v,m,t⟩ := post_gain x u h b k
  have p := (x.live_iff.mp h).1
  have d : 0 ≤ u*|x.q| := by positivity
  intro z
  refine ⟨v,m,(le_add_of_nonneg_right d).trans t,?_,?_,?_⟩
  · change (x.raw u).plus^2 ≤ _
    rw [(exact_updates _ _).2.2.1,mul_pow]
    linarith only [mul_le_mul_of_nonneg_left (show (1+u)^2 ≤ 4 by nlinarith) (sq_nonneg x.plus)]
  · change _ ≤ Real.log (x.raw u).plus
    rw [(exact_updates _ _).2.2.1,Real.log_mul p.ne' (by positivity)]
    exact add_le_add le_rfl (Real.log_le_log (by positivity) (by linarith))
  · change |Real.log (x.raw u).plus-Real.log x.plus-s.velocity| * s.gap ≤ (x.raw u).q-x.q
    rw [(exact_updates _ _).2.2.1,Real.log_mul p.ne' (by positivity),add_sub_cancel_left,velocity]
    have f := log_lip_one (1+u) (1+s.r*s.B) (by linarith) (by nlinarith)
    rw [show (1+u)-(1+s.r*s.B) = -(s.r*x.q) by unfold u; ring,
      abs_neg,abs_mul,abs_of_pos he] at f
    linarith only [t,mul_le_mul_of_nonneg_right f hg.le,
      mul_le_mul_of_nonneg_right a (abs_nonneg x.q)]

end Switch

def post_window_stmt : Prop :=
  ∀ (s : Switch) (n : ℕ), s.beforeHit n →
    let x := s.state n
    x.live ∧ -1 ≤ x.q ∧ x.minus^2 ≤ 6 ∧ x.plus^2 ≤ s.cap ∧
      Real.log s.x.plus+n*Real.log (1+s.r*s.gap) ≤ Real.log x.plus ∧
      |Real.log x.plus-Real.log s.x.plus-n*s.velocity| * s.gap ≤ x.q-s.x.q

theorem post_window : post_window_stmt := by
  intro s n h
  have hc := s.threshold
  induction n with
  | zero =>
    have a := s.x.small s.live s.d s.box
    simp only [Switch.state,Nat.cast_zero,zero_mul,add_zero,sub_self,abs_zero]
    refine ⟨s.live,(abs_le.mp s.box).1,a.2,?_,le_rfl,le_rfl⟩
    unfold Switch.cap
    linarith [a.1]
  | succ n ih =>
    have b : (s.state n).q < s.c := h n (Nat.lt_succ_self n)
    obtain ⟨l,t,m,_,j,k⟩ := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    obtain ⟨r,d,a,e,u,v⟩ := s.progress _ l t b
    change (s.state (n+1)).live at r
    change (s.state (n+1)).minus ≤ (s.state n).minus at d
    change (s.state n).q ≤ (s.state (n+1)).q at a
    change (s.state (n+1)).plus^2 ≤ 4*(s.state n).plus^2 at e
    change _ ≤ Real.log (s.state (n+1)).plus at u
    change |Real.log (s.state (n+1)).plus-Real.log (s.state n).plus-s.velocity| * s.gap ≤
      (s.state (n+1)).q-(s.state n).q at v
    intro x
    have p := ((s.state (n+1)).live_iff.mp r).2
    refine ⟨r,t.trans a,(pow_le_pow_left₀ p.le d 2).trans m,?_,?_,?_⟩
    · unfold Switch.cap x
      linarith only [e,(s.state n).coords.1,b,m]
    · unfold x
      rw [Nat.cast_succ]
      linarith only [j,u]
    · unfold x
      have f := abs_add_le (Real.log (s.state (n+1)).plus-Real.log (s.state n).plus-s.velocity)
        (Real.log (s.state n).plus-Real.log s.x.plus-n*s.velocity)
      rw [show Real.log (s.state (n+1)).plus-Real.log (s.state n).plus-s.velocity+
          (Real.log (s.state n).plus-Real.log s.x.plus-n*s.velocity) =
          Real.log (s.state (n+1)).plus-Real.log s.x.plus-↑(n+1 : ℕ)*s.velocity
          by push_cast; ring] at f
      linarith only [mul_le_mul_of_nonneg_right f s.positive_gap.le,k,v]

lemma Switch.ceiling (s : Switch) (n : ℕ) (h : s.beforeHit n) :
    Real.log (s.state n).plus ≤ s.cap := by
  obtain ⟨l,_,_,v,_⟩ := post_window s n h
  have a := ((s.state n).live_iff.mp l).1
  nlinarith [Real.log_le_sub_one_of_pos a,sq_nonneg ((s.state n).plus-1)]

def eventual_switch_stmt : Prop :=
  ∀ s : Switch, ∃ n, s.beforeHit n ∧ s.c ≤ (s.state n).q

theorem eventual_switch : eventual_switch_stmt := by
  intro s
  have h : ∃ n, s.c ≤ (s.state n).q := by
    have a : 0 < Real.log (1+s.r*s.gap) := Real.log_pos
      (lt_add_of_pos_right _ (mul_pos s.rate s.positive_gap))
    obtain ⟨n,k⟩ := exists_nat_gt ((s.cap-Real.log s.x.plus)/Real.log (1+s.r*s.gap))
    have d := (div_lt_iff₀ a).mp k
    by_contra! e
    have t : s.beforeHit n := fun i _ => e i
    linarith only [d,s.ceiling n t,(post_window s n t).2.2.2.2.1]
  refine ⟨Nat.find h,?_,Nat.find_spec h⟩
  exact fun _ j => lt_of_not_ge (Nat.find_min h j)

def uniform_delay_stmt : Prop :=
  ∀ (s : Switch) (n : ℕ), s.beforeHit n → s.c ≤ (s.state n).q →
    |Real.log s.x.plus+n*s.velocity| ≤ s.cap + (s.cap/4+1)/s.gap

theorem uniform_delay : uniform_delay_stmt := by
  intro s n h z
  obtain ⟨l,_,_,b,_,k⟩ := post_window s n h
  have q := (s.state n).coords.1
  have p := ((s.state n).live_iff.mp l).1
  have c : 1 ≤ (s.state n).plus := by
    nlinarith only [q,p,z,s.threshold,sq_nonneg (s.state n).minus]
  have d : 0 ≤ Real.log (s.state n).plus := Real.log_nonneg c
  have u := s.ceiling n h
  have t := abs_le.mp ((le_div_iff₀ s.positive_gap).mpr
    (k.trans (show (s.state n).q-s.x.q ≤ s.cap/4+1 by
      linarith only [q,b,sq_nonneg (s.state n).minus,(abs_le.mp s.box).1])))
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def plus_clock_stmt : Prop :=
  ∀ p : Noisy, RegularNoise p →
    Tendsto (fun n => Real.log (p.state n).plus / p.clock n) atTop (𝓝 (-1/2))

theorem plus_clock : plus_clock_stmt := by
  intro p h
  have r := (noise_rates p h).1
  obtain ⟨c,_,B,b,t⟩ := h
  have u := ((tendsto_const_nhds (x := (1:ℝ))).div_atTop c).add (t.const_mul 2)
  simp only [mul_zero,add_zero] at u
  have j : Tendsto (fun n => axis (p.state n)/p.clock n) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ u
    filter_upwards [c.eventually (eventually_gt_atTop 0)] with n hn
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hn,← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (noisy_envelope p n (B n) (b n)).1 hn.le
  have z := (r.div_const 2).add j
  rw [add_zero] at z
  apply z.congr
  intro n
  obtain ⟨l,m⟩ := ((p.state n).live_iff).mp (p.range_step n).1
  rw [Pair.identity,Real.log_mul l.ne' m.ne',axis]
  ring

def Noisy.sw (p : Noisy) (s : Switch) (n : ℕ) : Switch :=
  { s with x := p.state n
           live := (p.range_step n).1
           box := (p.range_step n).2.2
           d := (p.range_step n).2.1 }

def delay_curve_stmt : Prop :=
  ∀ (p : Noisy) (s : Switch) (T : ℕ → ℕ), RegularNoise p →
    (∀ n, (p.sw s n).beforeHit (T n) ∧ s.c ≤ ((p.sw s n).state (T n)).q) →
    Tendsto (fun n => (T n:ℝ)/p.clock n) atTop (𝓝 (1/(2*s.velocity)))

theorem delay_curve : delay_curve_stmt := by
  intro p s T h t
  have v : 0 < s.velocity := Real.log_pos
    (lt_add_of_pos_right _ (mul_pos s.rate (by linarith [s.up,s.threshold])))
  let K := s.cap+(s.cap/4+1)/s.gap
  have a := (tendsto_const_nhds (x := K)).div_atTop h.1
  have e : Tendsto (fun n => (Real.log (p.state n).plus+(T n:ℝ)*s.velocity)/p.clock n)
      atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ a
    filter_upwards [h.1.eventually (eventually_gt_atTop 0)] with n hn
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hn]
    exact div_le_div_of_nonneg_right
      (uniform_delay (p.sw s n) (T n) (t n).1 (t n).2) hn.le
  have j := (e.sub (plus_clock p h)).div_const s.velocity
  rw [show (0- -1/2)/s.velocity = 1/(2*s.velocity) by ring] at j
  apply j.congr
  intro n
  rw [add_div,add_sub_cancel_left,div_right_comm,mul_div_cancel_right₀ _ v.ne']

namespace Noisy

def walk (p : Noisy) (n : ℕ) :=
  ∑ j ∈ range n, Real.log (1+p.η j*p.y j)
def mass (p : Noisy) (n : ℕ) := Real.exp (2*p.walk n)
def cum (p : Noisy) (n : ℕ) := 1 + ∑ j ∈ range n, p.mass j
def inv (p : Noisy) (n : ℕ) := p.mass n / (p.state n).plus^2
def burden (p : Noisy) (n : ℕ) := ∑ j ∈ range n, (p.state j).minus^2
def H (p : Noisy) (n : ℕ) := 1 + p.η n*p.y n
def D (p : Noisy) (n : ℕ) := 1 + p.η n*(p.y n-(p.state n).q)
def F (p : Noisy) (n : ℕ) := p.H n + p.η n*(p.state n).minus^2/4
def retain (p : Noisy) (n : ℕ) := (p.H n)^2/(p.F n)^2
def influx (p : Noisy) (n : ℕ) :=
  (p.H n)^2*p.η n*(p.F n + p.D n)/(4*(p.D n)^2*(p.F n)^2)

lemma rates (p : Noisy) (n : ℕ) :
    7/8 ≤ p.H n ∧ p.H n ≤ 9/8 ∧ 3/4 ≤ p.D n ∧ p.D n ≤ 5/4 ∧
    p.H n ≤ p.F n ∧ p.F n ≤ 3/2 ∧
    p.F n-p.D n = p.η n*(p.state n).plus^2/4 := by
  have a := p.lr n
  have b := p.small n
  have c := (p.state n).small (p.range_step n).1 (p.range_step n).2.1 (p.range_step n).2.2
  have j := residual_small a b (p.range_step n).2.2 (p.signs n)
  have u : |p.η n*p.y n| ≤ 1/8 := by rw [abs_mul,p.signs,abs_of_pos a,mul_one]; exact b
  have f : 0 ≤ p.η n*(p.state n).minus^2 := by positivity
  unfold F D H
  refine ⟨by linarith [(abs_le.mp u).1],by linarith [(abs_le.mp u).2],
    by linarith [(abs_le.mp j).1],by linarith [(abs_le.mp j).2],by linarith,?_,?_⟩
  · linarith only [(abs_le.mp u).2,b,mul_le_mul_of_nonneg_left c.2 a.le]
  · linarith only [congrArg (fun x => p.η n*x) (p.state n).coords.1]

lemma mass_step (p : Noisy) (n : ℕ) : p.mass (n+1) = p.mass n*(p.H n)^2 := by
  have t : 0 < p.H n := by linarith [(p.rates n).1]
  change Real.exp (2*(p.walk (n+1))) = _
  rw [show p.walk (n+1) = p.walk n + Real.log (p.H n) from sum_range_succ _ _,
    mul_add,Real.exp_add,two_mul (Real.log _),Real.exp_add,Real.exp_log t,sq]
  rfl

end Noisy

def inverse_recursion_stmt : Prop :=
  ∀ (p : Noisy) (n : ℕ), p.inv (n+1) = p.retain n*p.inv n + p.influx n*p.mass n

theorem inverse_recursion : inverse_recursion_stmt := by
  intro p n
  obtain ⟨a,_,b,_,c,_,e⟩ := p.rates n
  have d : 0 < p.D n := by linarith
  have f : 0 < p.F n := by linarith
  have h := ((p.state n).live_iff.mp (p.range_step n).1).1
  have s : (p.state (n+1)).plus = (p.state n).plus*p.D n := (exact_updates _ _).2.2.1
  have u : (p.F n)^2-(p.D n)^2 = p.η n*(p.state n).plus^2/4*(p.F n+p.D n) := by
    rw [← e]
    ring
  unfold Noisy.inv Noisy.retain Noisy.influx
  rw [s,p.mass_step]
  field_simp
  linarith only [congrArg (fun z => 4*p.mass n*z) u]

def inverse_constants_stmt : Prop :=
  ∀ (p : Noisy) (n : ℕ),
    Real.exp (-((p.state n).minus^2)) ≤ p.retain n ∧ p.retain n ≤ 1 ∧
    p.η n/64 ≤ p.influx n ∧ p.influx n ≤ 64*p.η n

theorem inverse_constants : inverse_constants_stmt := by
  intro p n
  obtain ⟨a,b,c,d,e,f,_⟩ := p.rates n
  have hp : 0 < p.H n := by linarith
  have dp : 0 < p.D n := by linarith
  have fp := hp.trans_le e
  have r := p.lr n
  have g := p.small n
  have h₁ : 1/2 ≤ (p.H n)^2 := by nlinarith
  have d₁ : 1/2 ≤ (p.D n)^2 := by nlinarith
  have h₂ : (p.H n)^2 ≤ 2 := by nlinarith
  have d₂ : (p.D n)^2 ≤ 2 := by nlinarith
  have f₁ : 1/2 ≤ (p.F n)^2 := h₁.trans (by gcongr)
  have f₂ : (p.F n)^2 ≤ 3 := by nlinarith
  have lo : 1 ≤ p.F n+p.D n := by linarith
  have hi : p.F n+p.D n ≤ 3 := by linarith
  unfold Noisy.retain Noisy.influx
  refine ⟨?_,(div_le_one (by positivity)).mpr (by gcongr),?_,?_⟩
  · have u : p.F n ≤ p.H n * Real.exp ((p.state n).minus^2/2) := by
      unfold Noisy.F
      linarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((p.state n).minus^2/2)) hp.le,
        mul_le_mul_of_nonneg_right a (sq_nonneg (p.state n).minus),
        mul_le_mul_of_nonneg_right g (sq_nonneg (p.state n).minus),sq_nonneg (p.state n).minus]
    have k := pow_le_pow_left₀ fp.le u 2
    rw [mul_pow,sq (Real.exp _),← Real.exp_add,add_halves] at k
    rw [le_div_iff₀ (by positivity),Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_comm]
    exact k
  · rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ p.η n/64*(4*2*3) := by gcongr
      _ ≤ 1/2*p.η n*1 := by linarith
      _ ≤ _ := by gcongr
  · rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ 2*p.η n*3 := by gcongr
      _ ≤ 64*p.η n*(4*(1/2)*(1/2)) := by linarith
      _ ≤ _ := by gcongr

lemma Noisy.mass_pos (p : Noisy) (n : ℕ) : 0 < p.mass n := Real.exp_pos _

lemma Noisy.cum_pos (p : Noisy) (n : ℕ) : 0 < p.cum n :=
  add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun j _ => (p.mass_pos j).le)

lemma Noisy.burden_bound (p : Noisy) (n : ℕ) :
    Real.exp (-p.burden n) ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sum_nonneg fun _ _ => sq_nonneg _))

def inverse_bracket_stmt : Prop :=
  ∀ (p : Noisy) (r : ℝ), 0 < r → (∀ n, r ≤ p.η n) → ∀ n,
    r/64*Real.exp (-p.burden n)*p.cum n ≤ p.inv n ∧ p.inv n ≤ 8*p.cum n

theorem inverse_bracket : inverse_bracket_stmt := by
  intro p r h e n
  induction n with
  | zero =>
    norm_num [Noisy.walk,Noisy.inv,Noisy.burden,Noisy.cum,Noisy.mass,Noisy.state,Pair.plus]
    linarith [e 0,p.small 0]
  | succ n ih =>
    obtain ⟨a,b,c,d⟩ := inverse_constants p n
    have f := p.mass_pos n
    have j := p.cum_pos n
    have u : 0 ≤ p.inv n := le_trans (by positivity) ih.1
    have k := p.burden_bound (n+1)
    rw [inverse_recursion,show p.cum (n+1) = p.cum n+p.mass n by
      simp only [Noisy.cum,sum_range_succ,add_assoc]]
    constructor
    · rw [mul_add]
      apply add_le_add
      · have m : p.burden (n+1) = p.burden n+(p.state n).minus^2 := sum_range_succ _ _
        rw [m,neg_add,Real.exp_add]
        have l := mul_le_mul a ih.1 (by positivity) ((Real.exp_pos _).le.trans a)
        linarith only [l]
      · apply mul_le_mul_of_nonneg_right _ f.le
        linarith only [c,e n,mul_le_mul_of_nonneg_left k h.le]
    · rw [mul_add]
      apply add_le_add
      · exact (mul_le_of_le_one_left u b).trans ih.2
      · exact mul_le_mul_of_nonneg_right (by linarith [p.small n]) f.le

def nonlinear_ratio_stmt : Prop :=
  ∀ (p : Noisy) (r : ℝ), 0 < r → (∀ n, r ≤ p.η n) → ∀ n,
    p.mass n/(8*p.cum n) ≤ (p.state n).plus^2 ∧
    (p.state n).plus^2 ≤ p.mass n/(r/64*Real.exp (-p.burden n)*p.cum n)

theorem nonlinear_ratio : nonlinear_ratio_stmt := by
  intro p r h e n
  have u := ((p.state n).live_iff.mp (p.range_step n).1).1
  have j := p.cum_pos n
  obtain ⟨a,b⟩ := inverse_bracket p r h e n
  unfold Noisy.inv at a b
  rw [le_div_iff₀ (by positivity)] at a
  rw [div_le_iff₀ (by positivity)] at b
  rw [div_le_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  exact ⟨by linarith,by linarith⟩

def IsPeak (p : Noisy) (n : ℕ) (M : ℝ) :=
  (∀ j ≤ n, p.walk j ≤ M) ∧ ∃ j ≤ n, p.walk j = M

def walk_max_stmt : Prop := ∀ (p : Noisy) (n : ℕ), ∃ M, IsPeak p n M

theorem walk_max : walk_max_stmt := by
  intro p n
  have a : (range (n+1)).Nonempty := ⟨n,mem_range.mpr (Nat.lt_succ_self n)⟩
  obtain ⟨i,b,c⟩ := exists_max_image (range (n+1)) p.walk a
  exact ⟨p.walk i,fun j h => c j (mem_range.mpr (Nat.lt_succ_of_le h)),
    i,Nat.le_of_lt_succ (mem_range.mp b),rfl⟩

def peak_sum_stmt : Prop :=
  ∀ (p : Noisy) (n : ℕ) (M : ℝ), IsPeak p n M →
    Real.exp (2*M) ≤ 2*p.cum n ∧ p.cum n ≤ (n+1)*Real.exp (2*M)

theorem peak_sum : peak_sum_stmt := by
  intro p n M h
  have e (j : ℕ) (t : j < n) : p.mass j ≤ p.cum n := by
    have a := single_le_sum (s := range n) (f := p.mass)
      (fun i _ => (p.mass_pos i).le) (mem_range.mpr t)
    unfold Noisy.cum
    linarith
  have c := p.cum_pos n
  constructor
  · obtain ⟨j,t,v⟩ := h.2
    rw [← v]
    change p.mass j ≤ _
    rcases lt_or_eq_of_le t with b|r
    · linarith [e j b]
    subst j
    cases n with
    | zero => norm_num [Noisy.cum,Noisy.mass,Noisy.walk]
    | succ n =>
      obtain ⟨u,w,_⟩ := p.rates n
      have z : (p.H n)^2 ≤ 2 := by nlinarith
      rw [p.mass_step]
      linarith [mul_le_mul_of_nonneg_left z (p.mass_pos n).le,e n (Nat.lt_succ_self n)]
  · have z := h.1 0 (Nat.zero_le _)
    simp [Noisy.walk] at z
    have a : 1 ≤ Real.exp (2*M) := Real.one_le_exp_iff.mpr (by linarith)
    have t : (∑ j ∈ range n, p.mass j) ≤ ∑ _j ∈ range n, Real.exp (2*M) := by
      apply sum_le_sum
      intro j hj
      exact Real.exp_le_exp.mpr (by linarith [h.1 j (mem_range.mp hj).le])
    rw [sum_const,card_range,nsmul_eq_mul] at t
    unfold Noisy.cum
    linarith

def reflected_walk_stmt : Prop :=
  ∀ (p : Noisy) (r : ℝ), 0 < r → (∀ j, r ≤ p.η j) →
    ∀ (n : ℕ) (M : ℝ), IsPeak p n M →
      -(Real.log 8+Real.log (n+1))/2 ≤
        M-p.walk n+Real.log (p.state n).plus ∧
      M-p.walk n+Real.log (p.state n).plus ≤
        (p.burden n+Real.log 2-Real.log (r/64))/2

theorem reflected_walk : reflected_walk_stmt := by
  intro p r a h n M t
  have u := ((p.state n).live_iff.mp (p.range_step n).1).1
  have e := p.cum_pos n
  have k : 0 < p.inv n := div_pos (p.mass_pos n) (by positivity)
  have q : 0 < r/64 := by positivity
  have j : (0:ℝ) < n+1 := by positivity
  obtain ⟨l,b⟩ := inverse_bracket p r a h n
  obtain ⟨y,z⟩ := peak_sum p n M t
  have v : Real.log (p.inv n) = 2*p.walk n-2*Real.log (p.state n).plus := by
    rw [Noisy.inv,Real.log_div (p.mass_pos n).ne' (by positivity),
      Noisy.mass,Real.log_exp,Real.log_pow]
    norm_num
  constructor
  · have f := Real.log_le_log k b
    have g := Real.log_le_log e z
    rw [v,Real.log_mul (by norm_num) e.ne'] at f
    rw [Real.log_mul j.ne' (Real.exp_pos _).ne',Real.log_exp] at g
    linarith
  · have f := Real.log_le_log (by positivity) l
    have g := Real.log_le_log (Real.exp_pos _) y
    rw [v,Real.log_mul (by positivity) e.ne',Real.log_mul q.ne' (Real.exp_pos _).ne',
        Real.log_exp] at f
    rw [Real.log_exp,Real.log_mul (by norm_num) e.ne'] at g
    linarith

def reflected_delay_stmt : Prop :=
  ∀ (p : Noisy) (r : ℝ), 0 < r → (∀ j, r ≤ p.η j) → ∀ (s : Switch) (n : ℕ) (M : ℝ),
    IsPeak p n M → ∃ T, (p.sw s n).beforeHit T ∧ s.c ≤ ((p.sw s n).state T).q ∧
    let K := s.cap+(s.cap/4+1)/s.gap;
    (-(p.burden n+Real.log 2-Real.log (r/64))/2-K) ≤ T*s.velocity-(M-p.walk n) ∧
    T*s.velocity-(M-p.walk n) ≤ (Real.log 8+Real.log (n+1))/2+K

theorem reflected_delay : reflected_delay_stmt := by
  intro p r a h s n M t
  obtain ⟨T,b,c⟩ := eventual_switch (p.sw s n)
  have v := uniform_delay _ _ b c
  change |Real.log (p.state n).plus+T*s.velocity| ≤ s.cap+(s.cap/4+1)/s.gap at v
  have z := reflected_walk p r a h n M t
  refine ⟨T,b,c,?_⟩
  dsimp only
  constructor <;> linarith [abs_le.mp v]

namespace Noisy

def loss (p : Noisy) (n : ℕ) := -Real.log (p.state n).d
def good (p : Noisy) (n : ℕ) := 1/2 < p.y n*(p.state n).q

lemma cost_low (p : Noisy) (n : ℕ) :
    (p.η n*(p.y n-(p.state n).q))^2 ≤ p.cost n :=
  (toll_scale _ (residual_small (p.lr n) (p.small n) (p.range_step n).2.2 (p.signs n))).1

lemma advance (p : Noisy) (n : ℕ) : p.loss (n+1) = p.loss n+p.cost n := by
  simp only [loss,actual_cost,sum_range_succ,neg_neg]

lemma growing (p : Noisy) : Monotone p.loss := by
  apply monotone_nat_of_le_succ
  intro n
  rw [advance]
  exact le_add_of_nonneg_right ((sq_nonneg _).trans (p.cost_low n))

lemma loss_nonneg (p : Noisy) (n : ℕ) : 0 ≤ p.loss n := by
  have h := p.growing (Nat.zero_le n)
  simpa [show p.loss 0 = 0 by norm_num [loss,actual_cost]] using h

lemma sign (p : Noisy) (n : ℕ) : p.y n = 1 ∨ p.y n = -1 := by
  have h := p.signs n
  rcases le_total 0 (p.y n) with t|t
  · exact .inl ((abs_of_nonneg t).symm.trans h)
  · rw [abs_of_nonpos t] at h
    exact .inr (by linarith)

lemma pay (p : Noisy) (n : ℕ) (h : ¬p.good n) :
    p.η n^2/4 ≤ p.cost n := by
  apply le_trans _ (p.cost_low n)
  have t : 1/4 ≤ (p.y n-(p.state n).q)^2 := by
    unfold good at h
    have v : (p.y n)^2 = 1 := by rw [← sq_abs,p.signs,one_pow]
    have k : 1/2 ≤ p.y n*(p.y n-(p.state n).q) := by linarith [le_of_not_gt h]
    have j := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) k 2
    rw [mul_pow,v] at j
    linarith
  rw [mul_pow]
  linarith only [mul_le_mul_of_nonneg_left t (sq_nonneg (p.η n))]

def channel (p : Noisy) (s : ℝ) (n : ℕ) :=
  if s = 1 then Real.log (p.state n).plus else Real.log (p.state n).minus

lemma sum_channel (p : Noisy) (n : ℕ) :
    Real.log (p.state n).plus+Real.log (p.state n).minus = -p.loss n := by
  obtain ⟨a,b⟩ := ((p.state n).live_iff).mp (p.range_step n).1
  rw [loss,neg_neg,Pair.identity,Real.log_mul a.ne' b.ne']

lemma jump (p : Noisy) (s : ℝ) (n : ℕ) : p.channel s (n+1) ≤ p.channel s n+1/4 := by
  obtain ⟨a,b⟩ := ((p.state n).live_iff).mp (p.range_step n).1
  have z := abs_le.mp (residual_small (p.lr n) (p.small n) (p.range_step n).2.2 (p.signs n))
  let u := p.η n*(p.y n-(p.state n).q)
  have k : 0 < 1+u := by unfold u; linarith
  have j : 0 < 1-u := by unfold u; linarith
  unfold channel
  split
  · rw [state,Pair.step,(exact_updates _ _).2.2.1,Real.log_mul a.ne' k.ne']
    have g := Real.log_le_sub_one_of_pos k
    unfold u at g
    linarith
  · rw [state,Pair.step,(exact_updates _ _).2.2.2,Real.log_mul b.ne' j.ne']
    have g := Real.log_le_sub_one_of_pos j
    unfold u at g
    linarith

end Noisy

lemma log_quarter (x : ℝ) (h : 0 < x) (b : 2 ≤ x^2) : 1/4 ≤ Real.log x := by
  have p : 4/3 ≤ x := by nlinarith
  have q := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv,inv_eq_one_div] at q
  have z : 1/x ≤ 3/4 := (div_le_iff₀ h).mpr (by linarith)
  linarith

lemma Noisy.strong (p : Noisy) (n : ℕ) (h : p.good n) :
    1/4 ≤ p.channel (p.y n) n ∧ p.channel (-p.y n) n ≤ -p.loss n-1/4 := by
  obtain ⟨a,b⟩ := ((p.state n).live_iff).mp (p.range_step n).1
  have y := (p.state n).coords.1
  have t := p.sum_channel n
  unfold Noisy.good at h
  rcases p.sign n with r|r
  · rw [r] at h ⊢
    simp only [Noisy.channel,if_true,if_neg (show (-1:ℝ) ≠ 1 by norm_num)]
    have k := log_quarter _ a (by linarith [sq_nonneg (p.state n).minus])
    exact ⟨k,by linarith⟩
  · rw [r] at h ⊢
    simp only [Noisy.channel,neg_neg,if_true,if_neg (show (-1:ℝ) ≠ 1 by norm_num)]
    have k := log_quarter _ b (by linarith [sq_nonneg (p.state n).plus])
    exact ⟨k,by linarith⟩

def sign_separation_stmt : Prop :=
  ∀ (p : Noisy) (i j : ℕ), i ≤ j → p.good i → p.good j → p.y i ≠ p.y j →
    i+2+4*p.loss i ≤ j

theorem sign_separation : sign_separation_stmt := by
  intro p i j e a b c
  have r : p.y j = -p.y i := by
    rcases p.sign i with hi|hi <;> rcases p.sign j with hj|hj <;>
      rw [hi,hj] at c ⊢ <;> first | contradiction | norm_num
  have k (t : ℕ) (h : i ≤ t) :
      p.channel (-p.y i) t ≤ p.channel (-p.y i) i+((t:ℝ)-i)/4 := by
    induction t,h using Nat.le_induction with
    | base => simp
    | succ n _ ih =>
      rw [Nat.cast_succ]
      linarith only [ih,p.jump (-p.y i) n]
  have v := (p.strong j b).1
  rw [r] at v
  linarith only [v,k j e,(p.strong i a).2]

lemma successive (p : Noisy) (i j : ℕ) (e : i ≤ j)
    (a : p.good i) (b : p.good j) (c : p.y i ≠ p.y j) :
    ∃ u v, i ≤ u ∧ u < v ∧ v ≤ j ∧ p.good u ∧ p.good v ∧ p.y u ≠ p.y v ∧
    ∀ k, u < k → k < v → ¬p.good k := by
  have r : ∃ k, i ≤ k ∧ p.good k ∧ p.y i ≠ p.y k := ⟨j,e,b,c⟩
  let v := Nat.find r
  have g : i ≤ v ∧ p.good v ∧ p.y i ≠ p.y v := Nat.find_spec r
  have h : i < v := lt_of_le_of_ne g.1 (fun x => g.2.2 (congrArg _ x))
  let m := (Ico i v).filter p.good
  have n : m.Nonempty := ⟨i,mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl,h⟩,a⟩⟩
  let u := m.max' n
  have w : u ∈ m := max'_mem m n
  obtain ⟨y,z⟩ := mem_filter.mp w
  obtain ⟨k,l⟩ := mem_Ico.mp y
  have t : p.y i = p.y u := by
    by_contra a'
    exact Nat.find_min r l ⟨k,z,a'⟩
  refine ⟨u,v,k,l,Nat.find_min' r ⟨e,b,c⟩,z,g.2.1,?_,?_⟩
  · exact fun x => g.2.2 (t.trans x)
  intro q hq hq' s
  have r' : q ∈ m := mem_filter.mpr ⟨mem_Ico.mpr ⟨k.trans hq.le,hq'⟩,s⟩
  exact hq.not_ge (le_max' m q r')

lemma loss_run (p : Noisy) (r : ℝ) (h : 0 < r) (a : ∀ i, r ≤ p.η i)
    (u v : ℕ) (t : u ≤ v) (z : ∀ k, u ≤ k → k < v → ¬p.good k) :
    p.loss u+r^2/4*((v:ℝ)-u) ≤ p.loss v := by
  induction v,t using Nat.le_induction with
  | base => simp
  | succ n b ih =>
    have j : r^2 ≤ (p.η n)^2 := pow_le_pow_left₀ h.le (a n) _
    rw [p.advance,Nat.cast_succ]
    linarith only [p.pay n (z n b (Nat.lt_succ_self _)),j,
      ih (fun k w y => z k w (Nat.lt_succ_of_lt y))]

def opposed_loss_stmt : Prop :=
  ∀ (p : Noisy) (r : ℝ), 0 < r → (∀ i, r ≤ p.η i) →
    ∀ i j : ℕ, i ≤ j → p.good i → p.good j → p.y i ≠ p.y j →
    p.loss i + r^2/4*(1+4*p.loss i) ≤ p.loss j

theorem opposed_loss : opposed_loss_stmt := by
  intro p r h a i j t x y e
  obtain ⟨u,v,b,c,d,f,g,k,l⟩ := successive p i j t x y e
  have m := sign_separation p u v c.le f g k
  have w := loss_run p r h a (u+1) v c (fun z l' e' => l z l' e')
  rw [Nat.cast_succ] at w
  have q := p.growing b
  have z : 1+4*p.loss i ≤ (v:ℝ)-(u+1) := by linarith
  linarith only [w,p.growing (b.trans (Nat.le_succ _)),p.growing d,
    mul_le_mul_of_nonneg_left z (sq_nonneg r)]

def Noisy.rewards (p : Noisy) (n : ℕ) := ∑ j ∈ range n, p.y j

lemma one_sign_window (p : Noisy) (r s : ℝ) (h : 0 < r) (a : ∀ i, r ≤ p.η i)
    (t : s = 1 ∨ s = -1) (n m : ℕ) (k : n ≤ m)
    (z : ∀ i, n ≤ i → i < m → p.good i → p.y i ≠ s) :
    p.loss n+r^2/8*((m:ℝ)-n+s*(p.rewards m-p.rewards n)) ≤ p.loss m := by
  induction m,k using Nat.le_induction with
  | base => simp
  | succ j e ih =>
    have b : r^2/8*(1+s*p.y j) ≤ p.cost j := by
      by_cases y : p.y j = s
      · have q := p.pay j (fun v => z j e (Nat.lt_succ_self _) v y)
        have u := pow_le_pow_left₀ h.le (a j) 2
        rw [y]
        rcases t with v|v <;> rw [v] <;> linarith
      · have g : 0 ≤ p.cost j := (sq_nonneg _).trans (p.cost_low j)
        rcases p.sign j with v|v <;> rcases t with w|w <;>
          rw [v,w] at y ⊢ <;> first | contradiction | linarith
    rw [p.advance,Nat.cast_succ,show p.rewards (j+1) = p.rewards j+p.y j from sum_range_succ _ _]
    linarith only [b,ih (fun i u v => z i u (Nat.lt_succ_of_lt v))]

def block_gain_stmt : Prop :=
  ∀ (p : Noisy) (r z : ℝ), 0 < r → (∀ i, r ≤ p.η i) →
    ∀ n m : ℕ, n ≤ m → z ≤ 1+p.loss n →
    |p.rewards m-p.rewards n|+z ≤ (m:ℝ)-n →
    p.loss n+r^2/8*z ≤ p.loss m

theorem block_gain : block_gain_stmt := by
  intro p r z h a n m e t b
  have l (s : ℝ) (k : s = 1 ∨ s = -1)
      (y : ∀ i, n ≤ i → i < m → p.good i → p.y i ≠ s) :
      p.loss n+r^2/8*z ≤ p.loss m := by
    apply le_trans _ (one_sign_window p r s h a k n m e y)
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rcases k with rfl|rfl <;>
      linarith [le_abs_self (p.rewards m-p.rewards n),neg_le_abs (p.rewards m-p.rewards n)]
  by_cases pos : ∀ i, n ≤ i → i < m → p.good i → p.y i ≠ 1
  · exact l 1 (.inl rfl) pos
  by_cases neg : ∀ i, n ≤ i → i < m → p.good i → p.y i ≠ -1
  · exact l (-1) (.inr rfl) neg
  push Not at pos neg
  obtain ⟨i,u,v,g,o⟩ := pos
  obtain ⟨j,w,x,f,d⟩ := neg
  have c (i j : ℕ) (a₁ : n ≤ i) (a₂ : i ≤ j) (a₃ : j ≤ m)
      (u₁ : p.good i) (u₂ : p.good j) (k : p.y i ≠ p.y j) :
      p.loss n+r^2/8*z ≤ p.loss m := by
    have q : z ≤ 2*(1+4*p.loss i) := by linarith [p.growing a₁,p.loss_nonneg i]
    linarith only [opposed_loss p r h a i j a₂ u₁ u₂ k,p.growing a₁,p.growing a₃,
      mul_le_mul_of_nonneg_left q (sq_nonneg r)]
  rcases le_total i j with b'|b'
  · exact c i j u b' x.le g f (by linarith)
  · exact c j i w b' v.le f g (by linarith)

lemma partial_window (f : ℕ → ℝ) (μ ε : ℝ) (e : 0 < ε)
    (t : Tendsto (fun n => f n/n) atTop (𝓝 μ)) :
    ∀ᶠ n : ℕ in atTop, |f n-μ*n| ≤ ε*n := by
  filter_upwards [Metric.tendsto_nhds.mp t ε e,eventually_gt_atTop 0] with n h u
  have p : 0 < (n:ℝ) := by exact_mod_cast u
  rw [Real.dist_eq] at h
  have b := mul_le_mul_of_nonneg_right h.le p.le
  calc
    _ = |(f n/n-μ)*n| := by rw [sub_mul,div_mul_cancel₀ _ p.ne']
    _ ≤ _ := by rwa [abs_mul,abs_of_pos p]

lemma window_error (f : ℕ → ℝ) (μ A : ℝ) (n m : ℕ) (h : n < m)
    (hμ : |μ| < 1) (hp : 0 < A) (t : A*m ≤ (m:ℝ)-n)
    (en : |f n-μ*n| ≤ A*(1-|μ|)/4*n) (em : |f m-μ*m| ≤ A*(1-|μ|)/4*m) :
    |f m-f n| + A*(1-|μ|)/2*m ≤ (m:ℝ)-n := by
  have l : (n:ℝ) ≤ m := by exact_mod_cast h.le
  have j := abs_add_le ((f m-μ*m)-(f n-μ*n)) (μ*(m-n))
  rw [show (f m-μ*m)-(f n-μ*n)+μ*(m-n) = f m-f n by ring,abs_mul,
    abs_of_nonneg (sub_nonneg.mpr l)] at j
  have k := sub_pos.mpr hμ
  linarith only [j,abs_sub (f m-μ*m) (f n-μ*n),em,en,
    mul_le_mul_of_nonneg_left t k.le,
    mul_le_mul_of_nonneg_left l (mul_pos hp k).le]

def dense_windows_stmt : Prop :=
  ∀ (f : ℕ → ℝ) (μ B : ℝ), |μ| < 1 → 0 < B → B ≤ 1 →
    Tendsto (fun n => f n/n) atTop (𝓝 μ) →
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ m : ℕ in atTop, ∃ n < m, (m:ℝ) ≤ (1+B)*n ∧
      |f m-f n|+a*m ≤ (m:ℝ)-n

theorem dense_windows : dense_windows_stmt := by
  intro f μ B hμ hp hu t
  let A := B/4
  have p : 0 < A := by unfold A; positivity
  have u : A ≤ 1/4 := by unfold A; linarith
  have v := sub_pos.mpr hμ
  obtain ⟨N,j⟩ := eventually_atTop.mp (partial_window f μ (A*(1-|μ|)/4) (by positivity) t)
  obtain ⟨K,k⟩ := exists_nat_gt (1/A)
  refine ⟨A*(1-|μ|)/2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2*N),eventually_ge_atTop K] with m h e
  let n := ⌊(1-A)*m⌋₊
  have a : (n:ℝ) ≤ (1-A)*m := Nat.floor_le (by
    exact mul_nonneg (by linarith) (Nat.cast_nonneg m))
  have b : (1-A)*m < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have q : 1 < A*m := by
    have l : (K:ℝ) ≤ m := by exact_mod_cast e
    linarith only [(div_lt_iff₀ p).mp k,mul_le_mul_of_nonneg_left l p.le]
  have g : (m:ℝ) ≤ 2*n := by
    linarith [mul_le_mul_of_nonneg_right u (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  have w : m ≤ 2*n := by exact_mod_cast g
  have d : n < m := by
    have l : (n:ℝ) < m := by linarith
    exact_mod_cast l
  refine ⟨n,d,?_,window_error f μ A n m d hμ p (by linarith) (j n (by omega)) (j m (by omega))⟩
  unfold A at b q
  linarith only [b,q,mul_le_mul_of_nonneg_left g hp.le]

def linear_imbalance_stmt : Prop :=
  ∀ (p : Noisy) (r μ : ℝ), 0 < r → (∀ i, r ≤ p.η i) → |μ| < 1 →
    Tendsto (fun n => p.rewards n/n) atTop (𝓝 μ) →
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c*n ≤ 1+p.loss n

theorem linear_imbalance : linear_imbalance_stmt := by
  intro p r μ h a hu t
  have b : r^2/8 ≤ 1 := by nlinarith [a 0,p.small 0]
  obtain ⟨A,u,e⟩ := dense_windows _ _ _ hu (by positivity) b t
  obtain ⟨N,j⟩ := eventually_atTop.mp e
  let c := min A (1/(N+1:ℝ))
  have d : 0 < c := lt_min u (by positivity)
  refine ⟨c,d,?_⟩
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases lt_or_ge m N with k|k
    · have z : (m:ℝ) ≤ N := by exact_mod_cast k.le
      have v := (le_div_iff₀ (by positivity : (0:ℝ)<N+1)).mp (min_le_right A (1/(N+1:ℝ)))
      change c*(N+1) ≤ 1 at v
      linarith [p.loss_nonneg m,mul_le_mul_of_nonneg_left z d.le]
    obtain ⟨n,f,g,y⟩ := j m k
    have l : |p.rewards m-p.rewards n|+c*n ≤ (m:ℝ)-n := by
      have v : c ≤ A := min_le_left _ _
      have o : (n:ℝ) ≤ m := by exact_mod_cast f.le
      linarith only [y,mul_le_mul v o (Nat.cast_nonneg _) u.le]
    have w := block_gain p r (c*n) h a n m f.le (ih n f) l
    linarith only [w,ih n f,mul_le_mul_of_nonneg_left g d.le]

def Noisy.other (p : Noisy) (n : ℕ) := ∑ i ∈ range n, Real.log (1-p.η i*p.y i)

def criticalBias (r : ℝ) := toll r/(2*tilt r)

def sign_growth_stmt : Prop :=
  ∀ (r : ℝ), 0 < r → r ≤ 1/8 →
    0 < tilt r ∧ 0 < criticalBias r ∧ criticalBias r < 1 ∧
    ∀ (p : Noisy), (∀ j, p.η j = r) → ∀ n : ℕ,
      p.walk n = tilt r*p.rewards n-toll r/2*n ∧
      p.other n = -tilt r*p.rewards n-toll r/2*n

theorem sign_growth : sign_growth_stmt := by
  intro r h v
  have e : 0 < 1-r := by linarith
  have a := Real.log_pos (show 1 < 1+r by linarith)
  have b := Real.log_neg e (by linarith)
  have u : toll r = -Real.log (1+r)-Real.log (1-r) := by
    rw [toll,show 1-r^2 = (1+r)*(1-r) by ring,
      Real.log_mul (by positivity) e.ne']
    ring
  have t : 0 < tilt r := by unfold tilt; linarith
  have s : 0 < toll r :=
    (sq_pos_of_pos h).trans_le (toll_scale _ (by rw [abs_of_pos h]; linarith)).1
  refine ⟨t,div_pos s (by positivity),?_,?_⟩
  · rw [criticalBias,div_lt_iff₀ (by positivity)]
    unfold tilt
    linarith
  · intro p j n
    induction n with
    | zero => simp [Noisy.rewards,Noisy.walk,Noisy.other]
    | succ n ih =>
      rw [show p.walk (n+1) = p.walk n+Real.log (1+p.η n*p.y n) from sum_range_succ _ _,
        show p.other (n+1) = p.other n+Real.log (1-p.η n*p.y n) from sum_range_succ _ _,
        show p.rewards (n+1) = p.rewards n+p.y n from sum_range_succ _ _,
        ih.1,ih.2,Nat.cast_succ,j n,u,tilt]
      rcases p.sign n with f|f <;>
        simp only [f,mul_neg_one,mul_one,sub_neg_eq_add,← sub_eq_add_neg] <;>
        constructor <;> ring

lemma Noisy.other_progress (p : Noisy) (n : ℕ) :
    Real.log (p.state (n+1)).minus ≤
      Real.log (p.state n).minus+p.other (n+1)-p.other n ∨
    Real.log (p.state (n+1)).minus ≤ -p.loss n/2+1/4 := by
  obtain ⟨a,b⟩ := ((p.state n).live_iff).mp (p.range_step n).1
  rcases le_total (p.state n).q 0 with l|l
  · left
    have v := (p.rates n).2.2.2.1
    unfold Noisy.D at v
    have e : 0 < 1-p.η n*(p.y n-(p.state n).q) := by linarith
    rw [Noisy.state,Pair.step,(exact_updates _ _).2.2.2,Real.log_mul b.ne' e.ne',
      show p.other (n+1) = p.other n+Real.log (1-p.η n*p.y n) from sum_range_succ _ _]
    have u := Real.log_le_log e (show 1-p.η n*(p.y n-(p.state n).q) ≤
      1-p.η n*p.y n by linarith [mul_nonpos_of_nonneg_of_nonpos (p.lr n).le l])
    linarith
  · right
    have k := (p.state n).coords.1
    have u := Real.log_le_log b (show (p.state n).minus ≤ (p.state n).plus by nlinarith)
    have w := p.jump 0 n
    simp only [Noisy.channel,if_neg zero_ne_one] at w
    linarith only [w,u,p.sum_channel n]

lemma bounded_error (f : ℕ → ℝ) (μ ε : ℝ) (e : 0 < ε)
    (t : Tendsto (fun n => f n/n) atTop (𝓝 μ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, |f n-μ*n| ≤ K+ε*n := by
  obtain ⟨N,h⟩ := eventually_atTop.mp (partial_window f μ ε e t)
  have a : (range (N+1)).Nonempty := ⟨N,mem_range.mpr (Nat.lt_succ_self N)⟩
  obtain ⟨i,_,b⟩ := exists_max_image _ (fun j => |f j-μ*j|) a
  refine ⟨_,abs_nonneg (f i-μ*i),fun n => ?_⟩
  rcases le_total N n with w|w
  · exact (h n w).trans (le_add_of_nonneg_left (abs_nonneg _))
  · exact (b n (mem_range.mpr (Nat.lt_succ_of_le w))).trans
      (le_add_of_nonneg_right (by positivity))

def suppress_stmt : Prop :=
  ∀ (p : Noisy) (g c : ℝ), 0 < g → 0 < c →
    (∀ n : ℕ, c*n ≤ 1+p.loss n) →
    Tendsto (fun n => p.other n/n) atTop (𝓝 (-g)) →
    ∃ K α : ℝ, 0 < α ∧ ∀ n : ℕ, Real.log (p.state n).minus ≤ K-α*n

theorem suppress : suppress_stmt := by
  intro p g c v w h t
  let α := min (g/4) (c/8)
  have a : 0 < α := lt_min (by positivity) (by positivity)
  have l : α ≤ g/4 := min_le_left _ _
  have b : α ≤ c/8 := min_le_right _ _
  obtain ⟨K,k,e⟩ := bounded_error _ _ α a t
  have j (n : ℕ) : Real.log (p.state n).minus ≤
      p.other n+(g-2*α)*n+K+1+4*α := by
    induction n with
    | zero =>
      norm_num [Noisy.other,Noisy.state,Pair.minus]
      linarith
    | succ n ih =>
      rw [Nat.cast_succ]
      rcases p.other_progress n with y|y
      · linarith
      · have u := (abs_le.mp (e (n+1))).1
        rw [Nat.cast_succ] at u
        linarith only [u,h n,y,mul_le_mul_of_nonneg_right b (Nat.cast_nonneg n : 0 ≤ (n:ℝ)),a,
          mul_nonneg a.le (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
  refine ⟨2*K+1+4*α,α,a,fun n => ?_⟩
  linarith only [j n,(abs_le.mp (e n)).2]

def balanced_signs_stmt : Prop :=
  ∀ (p : Noisy) (r μ : ℝ), 0 < r → (∀ i, p.η i = r) → 0 ≤ μ → μ < 1 →
    Tendsto (fun n => p.rewards n/n) atTop (𝓝 μ) →
    Tendsto (fun n => p.walk n/n) atTop (𝓝 (tilt r*(μ-criticalBias r))) ∧
    ∃ K α : ℝ, 0 < α ∧ ∀ n : ℕ, Real.log (p.state n).minus ≤ K-α*n

theorem balanced_signs : balanced_signs_stmt := by
  intro p r μ h e a b t
  have u : r ≤ 1/8 := by rw [← e 0]; exact p.small _
  obtain ⟨v,_,_,j⟩ := sign_growth _ h u
  have g := j p e
  have w : 0 < toll r :=
    (sq_pos_of_pos h).trans_le (toll_scale _ (by rw [abs_of_pos h]; linarith)).1
  have q : 0 < tilt r*μ+toll r/2 := by positivity
  obtain ⟨c,d,l⟩ := linear_imbalance p r μ h (fun i => (e i).ge)
    (by rwa [abs_of_nonneg a]) t
  constructor
  · have k := (t.const_mul (tilt r)).sub_const (toll r/2)
    rw [show tilt r*μ-toll r/2 = tilt r*(μ-criticalBias r) by
      unfold criticalBias
      field_simp] at k
    apply k.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have z : 0 < (n:ℝ) := by exact_mod_cast hn
    rw [(g n).1,sub_div,mul_div_cancel_right₀ _ z.ne',mul_div_assoc]
  · apply suppress p _ _ q d l
    have k := (t.const_mul (-tilt r)).sub_const (toll r/2)
    rw [show -tilt r*μ-toll r/2 = -(tilt r*μ+toll r/2) by ring] at k
    apply k.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have z : 0 < (n:ℝ) := by exact_mod_cast hn
    rw [(g n).2,sub_div,mul_div_cancel_right₀ _ z.ne',mul_div_assoc]

def summable_imbalance_stmt : Prop :=
  ∀ (p : Noisy) (K α : ℝ), 0 < α → (∀ n : ℕ, Real.log (p.state n).minus ≤ K-α*n) →
    ∀ n, p.burden n ≤ Real.exp (2*K)/(1-Real.exp (-2*α))

theorem summable_imbalance : summable_imbalance_stmt := by
  intro p K α h b n
  let d := Real.exp (-2*α)
  have u : d < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have m : p.burden n ≤ Real.exp (2*K)*series d n := by
    rw [Noisy.burden,series,mul_sum]
    apply sum_le_sum
    intro i _
    have t := ((p.state i).live_iff.mp (p.range_step i).1).2
    unfold d
    rw [← Real.exp_nat_mul,← Real.exp_add,← Real.log_le_log_iff (by positivity) (Real.exp_pos _),
      Real.log_exp,Real.log_pow]
    push_cast
    linarith only [b i]
  apply m.trans
  rw [le_div_iff₀ (sub_pos.mpr u),mul_assoc,mul_comm (series _ _),geom_identity]
  exact mul_le_of_le_one_right (Real.exp_pos _).le
    (sub_le_self _ (pow_nonneg (Real.exp_pos _).le _))

lemma asymptotic_envelope (f : ℕ → ℝ) (μ : ℝ)
    (b : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ n : ℕ, |f n-μ*n| ≤ K+ε*n) :
    Tendsto (fun n => f n/n) atTop (𝓝 μ) := by
  rw [Metric.tendsto_nhds]
  intro ε h
  obtain ⟨K,k⟩ := b (ε/2) (by positivity)
  obtain ⟨N,j⟩ := exists_nat_gt (K/(ε/2))
  filter_upwards [eventually_gt_atTop N] with n u
  have a : (N:ℝ) < n := by exact_mod_cast u
  have p : 0 < (n:ℝ) := lt_of_le_of_lt (Nat.cast_nonneg N) a
  rw [Real.dist_eq,show f n/n-μ = (f n-μ*n)/n by rw [sub_div,mul_div_cancel_right₀ _ p.ne']]
  rw [abs_div,abs_of_pos p,div_lt_iff₀ p]
  linarith only [k n,(div_lt_iff₀ (by positivity : 0 < ε/2)).mp (j.trans a)]

lemma small_log (ε : ℝ) (h : 0 < ε) (n : ℕ) :
    Real.log (n+1) ≤ ε-Real.log ε+ε*n := by
  have e := Real.log_le_sub_one_of_pos (show (0:ℝ) < ε*(n+1) by positivity)
  rw [Real.log_mul h.ne' (by positivity)] at e
  linarith

lemma running_peak (p : Noisy) (g K ε : ℝ) (a : 0 ≤ K) (b : 0 < ε)
    (t : ∀ n : ℕ, |p.walk n-g*n| ≤ K+ε*n) (n : ℕ) (M : ℝ) (u : IsPeak p n M) :
    |M-max g 0*n| ≤ K+ε*n := by
  have x := u.1 0 (Nat.zero_le _)
  simp [Noisy.walk] at x
  obtain ⟨j,r,y⟩ := u.2
  have z : (j:ℝ) ≤ n := by exact_mod_cast r
  rw [abs_le]
  constructor
  · rcases le_total g 0 with k|k
    · rw [max_eq_right k]
      linarith [mul_nonneg b.le (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    rw [max_eq_left k]
    linarith [(abs_le.mp (t n)).1,u.1 n le_rfl]
  · have k := mul_le_mul (le_max_left g 0) z (Nat.cast_nonneg j) (le_max_right _ _)
    linarith only [k,(abs_le.mp (t j)).2,y,mul_le_mul_of_nonneg_left z b.le]

def drawdown_exponent_stmt : Prop :=
  ∀ (p : Noisy) (r g B : ℝ), 0 < r → (∀ i, r ≤ p.η i) → (∀ n, p.burden n ≤ B) →
    Tendsto (fun n => p.walk n/n) atTop (𝓝 g) →
    Tendsto (fun n => -Real.log (p.state n).plus/n) atTop (𝓝 (max g 0-g))

theorem drawdown_exponent : drawdown_exponent_stmt := by
  intro p r g B h t v a
  apply asymptotic_envelope
  intro ε u
  have b : 0 < ε/4 := by positivity
  obtain ⟨K,k,f⟩ := bounded_error p.walk g (ε/4) b a
  let R := (B+Real.log 2-Real.log (r/64))/2
  let S := (Real.log 8+ε-Real.log ε)/2
  refine ⟨2*K+max R S,fun n => ?_⟩
  obtain ⟨M,j⟩ := walk_max p n
  have w := abs_le.mp (running_peak p g K (ε/4) k b f n M j)
  have z := abs_le.mp (f n)
  obtain ⟨x,y⟩ := reflected_walk p r h t n M j
  have l := le_max_left R S
  have m := le_max_right R S
  have d := mul_nonneg u.le (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  unfold R S at *
  exact abs_le.mpr ⟨by linarith only [l,d,v n,w.1,z.2,y],
    by linarith only [m,w.2,z.1,x,small_log ε u n]⟩

def phase_transition_stmt : Prop :=
  ∀ (p : Noisy) (r μ : ℝ), 0 < r → (∀ i, p.η i = r) → 0 ≤ μ → μ < 1 →
    Tendsto (fun n => p.rewards n/n) atTop (𝓝 μ) →
    ∀ (s : Switch) (T : ℕ → ℕ),
    (∀ n, (p.sw s n).beforeHit (T n) ∧ s.c ≤ ((p.sw s n).state (T n)).q) →
    Tendsto (fun n => (T n:ℝ)/n) atTop
      (𝓝 (max (tilt r*(criticalBias r-μ)) 0 / s.velocity))

theorem phase_transition : phase_transition_stmt := by
  intro p r μ h j a b t s T k
  obtain ⟨w,K,α,c,d⟩ := balanced_signs p r μ h j a b t
  have v : 0 < s.velocity := Real.log_pos
    (lt_add_of_pos_right _ (mul_pos s.rate (by linarith [s.up,s.threshold])))
  have m := drawdown_exponent p r _ _ h (fun i => (j i).ge)
    (summable_imbalance p K α c d) w
  have e : Tendsto (fun n => (Real.log (p.state n).plus+(T n:ℝ)*s.velocity)/n)
      atTop (𝓝 0) := by
    let L := s.cap+(s.cap/4+1)/s.gap
    have g := (tendsto_const_nhds (x := L)).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ g
    filter_upwards [eventually_gt_atTop 0] with n hn
    have z : 0 < (n:ℝ) := by exact_mod_cast hn
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos z]
    exact div_le_div_of_nonneg_right
      (uniform_delay (p.sw s n) (T n) (k n).1 (k n).2) z.le
  have y := (e.add m).div_const s.velocity
  have f (x : ℝ) : 0+(max x 0-x) = max (-x) 0 := by
    rcases le_total x 0 with u|u
    · rw [max_eq_right u,max_eq_left (neg_nonneg.mpr u)]
      ring
    rw [max_eq_left u,max_eq_right (neg_nonpos.mpr u)]
    ring
  rw [f,show -(tilt r*(μ-criticalBias r)) = tilt r*(criticalBias r-μ) by ring] at y
  apply y.congr
  intro n
  rw [← add_div,show Real.log (p.state n).plus+(T n:ℝ)*s.velocity+
    -Real.log (p.state n).plus = (T n:ℝ)*s.velocity by ring,div_right_comm,mul_div_cancel_right₀ _ v.ne']

section
variable {J : Type} [Fintype J]

def len (v : J → ℝ) := Real.sqrt (∑ j, v j^2)

lemma len_nonneg (v : J → ℝ) : 0 ≤ len v := Real.sqrt_nonneg _

lemma len_sq (v : J → ℝ) : len v^2 = ∑ j, v j^2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

lemma len_zero : len (fun _ : J => (0:ℝ)) = 0 := by simp [len]

lemma len_bound (x y : J → ℝ) (h : ∀ j, |x j| ≤ |y j|) : len x ≤ len y := by
  unfold len
  apply Real.sqrt_le_sqrt
  apply sum_le_sum
  intro j _
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h j) 2

lemma len_scale (t : ℝ) (x : J → ℝ) : len (fun j => t*x j) = |t| * len x := by
  simp only [len,mul_pow,← mul_sum,Real.sqrt_mul (sq_nonneg t),Real.sqrt_sq_eq_abs]

lemma dot_bound (x y : J → ℝ) : |∑ j, x j*y j| ≤ len x*len y := by
  have c := sum_mul_sq_le_sq_mul_sq univ x y
  rw [← len_sq,← len_sq,← mul_pow,← sq_abs] at c
  exact le_of_sq_le_sq c (mul_nonneg (len_nonneg _) (len_nonneg _))

lemma len_add (x y : J → ℝ) : len (fun j => x j+y j) ≤ len x+len y := by
  apply le_of_sq_le_sq _ (add_nonneg (len_nonneg _) (len_nonneg _))
  have a := (le_abs_self _).trans (dot_bound x y)
  rw [len_sq,add_sq,len_sq,len_sq]
  simp only [add_sq,sum_add_distrib,mul_assoc,← mul_sum]
  linarith

lemma len_diff (x y z : J → ℝ) :
    len (fun j => x j-z j) ≤ len (fun j => x j-y j)+len (fun j => y j-z j) := by
  simpa only [sub_add_sub_cancel] using
    len_add (fun j => x j-y j) (fun j => y j-z j)

lemma len_flip (x y : J → ℝ) : len (fun j => x j-y j) = len (fun j => y j-x j) :=
  le_antisymm (len_bound _ _ (fun _ => (abs_sub_comm _ _).le))
    (len_bound _ _ (fun _ => (abs_sub_comm _ _).le))

lemma len_mix (x y : J → ℝ) (s : ℝ) (a : 0 ≤ s) (b : s ≤ 1) :
    len (fun j => (1-s)*x j+s*y j) ≤ (1-s)*len x+s*len y := by
  have k := len_add (fun j => (1-s)*x j) (fun j => s*y j)
  rwa [len_scale,len_scale,abs_of_nonneg (sub_nonneg.mpr b),abs_of_nonneg a] at k

end

section
variable {I J : Type} [Fintype J]

structure Net (I J : Type) where
  z : I → J → ℝ
  w : J → ℝ

def Net.H (x : Net I J) (i : I) (j : J) := relu (x.z i j)
def Net.q (x : Net I J) (i : I) := read x.H x.w i

def blend (τ : ℝ) (x y : Net I J) : Net I J where
  z i j := (1-τ)*x.z i j+τ*y.z i j
  w j := (1-τ)*x.w j+τ*y.w j

def unitRow (i l : I) : ℝ := if i = l then 1 else 0

def Net.visit (x : Net I J) (G : I → I → ℝ) (κ : ℝ) (i : I) (u : ℝ) : Net I J where
  z l j := x.z l j + κ*u*G l i*(gate (x.z i j)*x.w j)
  w j := x.w j+u*x.H i j

structure Design (I J : Type) [Fintype J] where
  z₀ : I → J → ℝ
  G : I → I → ℝ
  L : ℝ
  κ : ℝ
  ε : ℝ
  mass : 0 < L
  scale : 0 ≤ κ
  tol : 0 < ε
  small : ε ≤ 1
  close : 32*κ*L^2 ≤ ε
  inputs : ∀ l i, |G l i| ≤ 1
  init : ∀ i l, |gram (fun a j => relu (z₀ a j)) i l-unitRow i l| ≤ ε/2

def Design.start (D : Design I J) : Net I J := ⟨D.z₀,fun _ => 0⟩
def Design.speed (D : Design I J) := D.κ*(2*D.L)
def Design.atCost (D : Design I J) (x : Net I J) (P : ℝ) : Prop :=
  0 ≤ P ∧ P ≤ D.L ∧ len x.w ≤ 2*P ∧
    ∀ i, len (fun j => x.z i j-D.z₀ i j) ≤ D.speed*P

lemma Design.origin (D : Design I J) : D.atCost D.start 0 := by
  simp [atCost,start,len,D.mass.le]

lemma Design.speed_nonneg (D : Design I J) : 0 ≤ D.speed :=
  mul_nonneg D.scale (by have := D.mass; positivity)

lemma Design.rate (D : Design I J) :
    D.speed*D.L ≤ D.ε/16 ∧ D.speed*(2*D.L) ≤ D.ε/8 := by
  unfold speed
  constructor <;> linarith only [D.close]

lemma Net.lip (x y : Net I J) (i : I) :
    len (fun j => x.H i j-y.H i j) ≤ len (fun j => x.z i j-y.z i j) :=
  len_bound _ _ fun _ => (relu_control _ _).1

lemma Design.unit_length (D : Design I J) (i : I) : len (D.start.H i) ≤ 3/2 := by
  have a : |len (D.start.H i)^2-1| ≤ D.ε/2 := by
    rw [len_sq]
    simpa only [Net.H,start,gram,unitRow,if_true,sq] using D.init i i
  nlinarith [(abs_le.mp a).2,D.small]

lemma Design.drift (D : Design I J) (x : Net I J) (P : ℝ) (h : D.atCost x P) (i : I) :
    len (fun j => x.H i j-D.start.H i j) ≤ D.ε/16 ∧ len (x.H i) ≤ 2 := by
  have j := (x.lip D.start i).trans ((h.2.2.2 i).trans
    ((mul_le_mul_of_nonneg_left h.2.1 D.speed_nonneg).trans D.rate.1))
  have e := len_add (fun j => x.H i j-D.start.H i j) (D.start.H i)
  simp only [sub_add_cancel] at e
  exact ⟨j,by linarith [D.unit_length i,D.small]⟩

end

section
variable {I J K : Type} [Fintype I] [Fintype K]

def normalForm (X : I → K → ℝ) (U : K → J → ℝ) (w : J → ℝ) (A : ℝ) : Net I J :=
  ⟨fun i j => preact X U i j / A,fun j => A*w j⟩

lemma relu_normal (s A : ℝ) (h : 0 < A) :
    relu (s/A) = relu s/A ∧ gate (s/A) = gate s := by
  unfold relu gate
  simp only [lt_div_iff₀ h,zero_mul]
  by_cases p : 0 ≤ s
  · rw [max_eq_left p,max_eq_left (div_nonneg p h.le)]
    simp
  have t := le_of_not_ge p
  rw [max_eq_right t,max_eq_right (div_nonpos_of_nonpos_of_nonneg t h.le)]
  simp

def scaled_sgd_stmt : Prop :=
  ∀ (I J K : Type) [Fintype I] [Fintype J] [Fintype K]
    (X : I → K → ℝ) (U : K → J → ℝ) (w : J → ℝ) (A u : ℝ) (i : I), 0 < A →
    let x := normalForm X U w A
    let e := fun l => if i = l then u/A^2 else 0
    x.q = read (featurize X U) w ∧
    normalForm X (hiddenStep X U w e) (readStep (featurize X U) w e) A =
      x.visit (gram X) (1/A^4) i u

theorem scaled_sgd : scaled_sgd_stmt := by
  intro I J K _ _ _ X U w A u i h x e
  constructor
  · funext l
    unfold x Net.q read
    apply sum_congr rfl
    intro j _
    simp only [Net.H,normalForm,featurize,(relu_normal _ _ h).1]
    field_simp
  · have a (l : I) (j : J) :
        (∑ k, gram X l k * back X U w e k j) =
        gram X l i * (gate (preact X U i j)*(u/A^2*w j)) := by
      rw [sum_eq_single_of_mem i (mem_univ _)]
      · simp [back,e]
      intro k _ b
      simp [back,e,Ne.symm b]
    have b (j : J) :
        (∑ k, featurize X U k j * e k) = featurize X U i j*(u/A^2) := by
      rw [sum_eq_single_of_mem i (mem_univ _)]
      · simp [e]
      intro k _ b
      simp [e,Ne.symm b]
    unfold Net.visit x normalForm
    congr 1
    · funext l j
      rw [exact_preact,a,(relu_normal _ _ h).2]
      field_simp
    · funext j
      rw [readStep,b]
      simp only [Net.H,featurize,(relu_normal _ _ h).1]
      field_simp

end

section
variable {I J : Type} [Fintype J]

lemma dot_two (u v : J → ℝ) (a b : ℝ) (h : len u ≤ a) (e : len v ≤ b) :
    |∑ j, u j*v j| ≤ a*b :=
  (dot_bound u v).trans (mul_le_mul h e (len_nonneg _) ((len_nonneg _).trans h))

def close_gram_stmt : Prop :=
  ∀ (I J : Type) [Fintype J] (D : Design I J) (x : Net I J) (P : ℝ), D.atCost x P →
    ∀ i l, |gram x.H i l-unitRow i l| ≤ 3*D.ε/4

theorem close_gram : close_gram_stmt := by
  intro I J _ D x P h i l
  have g := D.drift x P h
  have a := dot_two _ _ _ _ (g i).1 (g l).2
  have b := dot_two _ _ _ _ (D.unit_length i) (g l).1
  have t : |gram D.start.H i l-unitRow i l| ≤ D.ε/2 := D.init i l
  have v : gram x.H i l-unitRow i l =
      gram D.start.H i l-unitRow i l + (∑ j, (x.H i j-D.start.H i j)*x.H l j) +
      ∑ j, D.start.H i j*(x.H l j-D.start.H l j) := by
    simp only [gram,sub_mul,mul_sub,sum_sub_distrib]
    ring
  rw [v,abs_le]
  constructor <;> linarith only [abs_le.mp a,abs_le.mp b,abs_le.mp t,D.tol]

lemma net_motion (D : Design I J) (x : Net I J) (P : ℝ)
    (h : D.atCost x P) (i l : I) (u : ℝ) :
    len (fun j => (x.visit D.G D.κ i u).z l j-x.z l j) ≤ D.speed*|u| := by
  have f := D.scale
  have a : len x.w ≤ 2*D.L := by linarith only [h.2.2.1,h.2.1]
  have g : len (fun j => gate (x.z i j)*x.w j) ≤ len x.w := by
    apply len_bound
    intro j
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (relu_control _ 0).2
  simp only [Net.visit,add_sub_cancel_left]
  rw [len_scale,abs_mul,abs_mul,abs_of_nonneg f]
  calc
    _ ≤ D.κ*|u| * 1*(2*D.L) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (D.inputs l i) (by positivity))
        (g.trans a) (len_nonneg _) (by positivity)
    _ = _ := by unfold Design.speed; ring

lemma budget_step (D : Design I J) (x : Net I J) (P : ℝ) (h : D.atCost x P)
    (i : I) (u : ℝ) (v : P+|u| ≤ D.L) :
    D.atCost (x.visit D.G D.κ i u) (P+|u|) := by
  refine ⟨add_nonneg h.1 (abs_nonneg _),v,?_,?_⟩
  · apply (len_add x.w (fun j => u*x.H i j)).trans
    rw [len_scale]
    linarith only [h.2.2.1,mul_le_mul_of_nonneg_left (D.drift x P h i).2 (abs_nonneg u)]
  · intro l
    apply (len_diff _ (x.z l) _).trans
    rw [mul_add,add_comm (D.speed*P)]
    exact add_le_add (net_motion D x P h i l u) (h.2.2.2 l)

end

section
variable {I J : Type} [Fintype J]

def shared_response_stmt : Prop :=
  ∀ (I J : Type) [Fintype J] (D : Design I J) (x : Net I J) (P : ℝ), D.atCost x P →
    ∀ (i : I) (u : ℝ), P+|u| ≤ D.L →
    let y := x.visit D.G D.κ i u
    D.atCost y (P+|u|) ∧ ∀ l,
    |y.q l-x.q l-u*unitRow l i| ≤ D.ε*|u| ∧
    len (fun j => y.z l j-x.z l j) ≤ D.speed*|u|

theorem shared_response : shared_response_stmt := by
  intro I J _ D x P h i u v y
  have c := budget_step D x P h i u v
  have w : len y.w ≤ 2*D.L := c.2.2.1.trans (by linarith)
  refine ⟨c,fun l => ?_⟩
  have a := net_motion D x P h i l u
  have p := dot_two _ _ _ _ ((y.lip x l).trans a) w
  have b := close_gram I J D x P h l i
  have m : y.q l-x.q l-u*unitRow l i =
      u*(gram x.H l i-unitRow l i)+∑ j, (y.H l j-x.H l j)*y.w j := by
    rw [Net.q,Net.q,read,read,gram,mul_sub,mul_sum,← sum_sub_distrib]
    have f : (∑ j, (y.H l j*y.w j-x.H l j*x.w j)) =
        (∑ j, u*(x.H l j*x.H i j))+∑ j, (y.H l j-x.H l j)*y.w j := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      rw [show y.w j = x.w j+u*x.H i j from rfl]
      ring
    rw [f]
    ring
  refine ⟨?_,a⟩
  rw [m]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  linarith only [p,mul_le_mul_of_nonneg_left b (abs_nonneg u),
    mul_le_mul_of_nonneg_right D.rate.2 (abs_nonneg u),
    mul_nonneg D.tol.le (abs_nonneg u)]

end

section
variable {I J : Type} [Fintype J] [Fintype I]

def residualOne (x : Net I J) (y : I → ℝ) := ∑ i, |y i-x.q i|

inductive Epoch (D : Design I J) (x₀ : Net I J) (y : I → ℝ) :
    Net I J → (I → ℝ) → ℝ → Prop where
  | start : Epoch D x₀ y x₀ (fun _ => 0) 0
  | next {x : Net I J} {s : I → ℝ} {P : ℝ} (path : Epoch D x₀ y x s P)
      (i : I) (α : ℝ) (lo : 0 < α) (hi : α ≤ 1) :
      Epoch D x₀ y (x.visit D.G D.κ i (α*(y i-x.q i)))
        (fun l => s l+α*unitRow l i) (P+|α*(y i-x.q i)|)

def row_contraction_stmt : Prop :=
  ∀ (I : Type) (q z y : I → ℝ) (i l : I) (α E : ℝ), 0 ≤ α → α ≤ 1 →
    |z l-q l-α*(y i-q i)*unitRow l i| ≤ E →
    |y l-z l| ≤ (1-α*unitRow l i)*|y l-q l|+E ∧
    |y l-z l| ≤ |y l-q l|-unitRow l i*|α*(y i-q i)|+E

theorem row_contraction : row_contraction_stmt := by
  intro I q z y i l α E lo hi h
  unfold unitRow at *
  by_cases k : l = i
  · subst l
    simp only [if_true,mul_one,one_mul] at h ⊢
    have b := abs_sub ((1-α)*(y i-q i)) (z i-q i-α*(y i-q i))
    rw [show (1-α)*(y i-q i)-(z i-q i-α*(y i-q i)) = y i-z i by ring,abs_mul,
      abs_of_nonneg (sub_nonneg.mpr hi)] at b
    rw [abs_mul,abs_of_nonneg lo]
    constructor <;> linarith
  simp only [if_neg k,mul_zero,sub_zero,one_mul,zero_mul] at h ⊢
  have b := abs_sub (y l-q l) (z l-q l)
  rw [sub_sub_sub_cancel_right] at b
  constructor <;> linarith

def total_descent_stmt : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J] (x z : Net I J) (y : I → ℝ) (i : I) (u E : ℝ),
    (∀ l, |y l-z.q l| ≤ |y l-x.q l|-unitRow l i*|u|+E) →
    residualOne z y ≤ residualOne x y-|u|+Fintype.card I*E

theorem total_descent : total_descent_stmt := by
  intro I J _ _ x z y i u E h
  have a := sum_le_sum (s := univ) (fun l _ => h l)
  simpa [residualOne,unitRow,sum_add_distrib,sum_sub_distrib,← sum_mul] using a

end

section
variable {I J : Type} [Fintype I] [Fintype J]

structure EpochBound (D : Design I J) (x₀ : Net I J) (y : I → ℝ) (P₀ B : ℝ)
    (x : Net I J) (s : I → ℝ) (P : ℝ) : Prop where
  bottom : 0 ≤ P
  cash : P ≤ 3*Fintype.card I*B
  safe : D.atCost x (P₀+P)
  drop : residualOne x y ≤ 2*Fintype.card I*B-P+Fintype.card I*D.ε*P
  moved : ∀ l, len (fun j => x.z l j-x₀.z l j) ≤ D.speed*P
  visits : ∀ l, 0 ≤ s l
  error : ∀ l, |y l-x.q l| ≤ 2*B*Real.exp (-(s l))+D.ε*P

lemma EpochBound.cash_next {D : Design I J} {x₀ x : Net I J} {y s : I → ℝ}
    {P₀ B P : ℝ} (v : EpochBound D x₀ y P₀ B x s P)
    (b : Fintype.card I*D.ε ≤ 1/3) (i : I) (α : ℝ) (a : 0 < α) (h : α ≤ 1) :
    P+|α*(y i-x.q i)| ≤ 3*Fintype.card I*B := by
  have j : |y i-x.q i| ≤ residualOne x y := single_le_sum (s := univ)
    (f := fun l => |y l-x.q l|) (fun _ _ => abs_nonneg _) (mem_univ i)
  rw [abs_mul,abs_of_pos a]
  linarith only [mul_le_of_le_one_left (abs_nonneg (y i-x.q i)) h,j,v.drop,
    mul_le_mul_of_nonneg_right b v.bottom,v.cash]

lemma attenuate (a r z B s E P u : ℝ) (h : 0 ≤ a) (b : a ≤ 1) (v : 0 ≤ B)
    (p : 0 ≤ P) (e : 0 < E) (k : r ≤ 2*B*Real.exp (-s)+E*P)
    (j : z ≤ (1-a)*r+E*|u|) :
    z ≤ 2*B*Real.exp (-(s+a))+E*(P+|u|) := by
  have y : 1-a ≤ Real.exp (-a) := by linarith [Real.add_one_le_exp (-a)]
  rw [neg_add,Real.exp_add]
  linarith only [j,mul_le_mul_of_nonneg_left k (sub_nonneg.mpr b),
    mul_le_mul_of_nonneg_left y (show 0 ≤ 2*B*Real.exp (-s) by positivity),
    mul_nonneg h (mul_nonneg e.le p)]

end

def shared_epoch_stmt : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J] (D : Design I J)
    (x₀ : Net I J) (y : I → ℝ) (P₀ B : ℝ), 0 ≤ B → Fintype.card I*D.ε ≤ 1/3 →
    D.atCost x₀ P₀ → P₀+3*Fintype.card I*B ≤ D.L → (∀ l, |y l-x₀.q l| ≤ 2*B) →
    ∀ (x : Net I J) (s : I → ℝ) (P : ℝ), Epoch D x₀ y x s P → EpochBound D x₀ y P₀ B x s P

theorem shared_epoch : shared_epoch_stmt := by
  intro I J _ _ D x₀ y P₀ B h b u v r x s P path
  induction path with
  | start =>
    constructor
    · exact le_rfl
    · positivity
    · rwa [add_zero]
    · have f := sum_le_sum (s := univ) (fun l _ => r l)
      rw [sum_const,card_univ,nsmul_eq_mul] at f
      unfold residualOne
      linarith
    · intro l
      simp [len]
    · exact fun _ => le_rfl
    · simpa using r
  | @next x s P path i α lo hi ih =>
    let a := α*(y i-x.q i)
    let z := x.visit D.G D.κ i a
    have e : P+|a| ≤ 3*Fintype.card I*B := ih.cash_next b i α lo hi
    have k : P₀+P+|a| ≤ D.L := by linarith
    obtain ⟨safe,j⟩ := shared_response I J D x (P₀+P) ih.safe i a k
    have q (l : I) := row_contraction I x.q z.q y i l α (D.ε*|a|) lo.le hi (j l).1
    constructor
    · exact add_nonneg ih.bottom (abs_nonneg _)
    · exact e
    · rw [← add_assoc]
      exact safe
    · have g := total_descent I J x z y i a (D.ε*|a|) fun l => (q l).2
      change residualOne z y ≤ 2*Fintype.card I*B-(P+|a|)+Fintype.card I*D.ε*(P+|a|)
      linarith only [g,ih.drop]
    · intro l
      apply (len_diff _ (x.z l) _).trans
      rw [mul_add,add_comm (D.speed*P)]
      exact add_le_add (j l).2 (ih.moved l)
    · intro l
      have t : 0 ≤ unitRow l i := by unfold unitRow; split <;> norm_num
      exact add_nonneg (ih.visits l) (mul_nonneg lo.le t)
    · intro l
      have p : 0 ≤ α*unitRow l i ∧ α*unitRow l i ≤ 1 := by
        unfold unitRow
        split <;> simp [lo.le,hi]
      exact attenuate _ _ _ _ _ _ _ a p.1 p.2 h ih.bottom D.tol (ih.error l) (q l).1

section
variable {I J : Type} [Fintype J]

lemma blend_safe (D : Design I J) (x y : Net I J) (P τ : ℝ)
    (a : D.atCost x P) (b : D.atCost y P) (h : 0 ≤ τ) (u : τ ≤ 1) :
    D.atCost (blend τ x y) P := by
  have close (f g : J → ℝ) (r : ℝ) (l : len f ≤ r) (k : len g ≤ r) :
      len (fun j => (1-τ)*f j+τ*g j) ≤ r := by
    apply (len_mix f g τ h u).trans
    linarith only [mul_le_mul_of_nonneg_left l (sub_nonneg.mpr u),
      mul_le_mul_of_nonneg_left k h]
  refine ⟨a.1,a.2.1,close _ _ _ a.2.2.1 b.2.2.1,fun i => ?_⟩
  have e := close _ _ _ (a.2.2.2 i) (b.2.2.2 i)
  convert e using 2
  funext j
  dsimp [blend]
  ring

lemma more_cost (D : Design I J) (x : Net I J) (P Q : ℝ)
    (h : D.atCost x P) (l : P ≤ Q) (u : Q ≤ D.L) : D.atCost x Q :=
  ⟨h.1.trans l,u,h.2.2.1.trans (by linarith),
    fun i => (h.2.2.2 i).trans (mul_le_mul_of_nonneg_left l D.speed_nonneg)⟩

def gapSize (x y : Net I J) (i : I) := len (fun j => y.z i j-x.z i j)

lemma blend_dist (x y : Net I J) (τ : ℝ) (i : I) (a : 0 ≤ τ) (b : τ ≤ 1) :
    gapSize x (blend τ x y) i = τ*gapSize x y i ∧
    gapSize y (blend τ x y) i = (1-τ)*gapSize x y i := by
  have e : (fun j => (blend τ x y).z i j-x.z i j) =
      (fun j => τ*(y.z i j-x.z i j)) := by funext j; dsimp [blend]; ring
  have f : (fun j => (blend τ x y).z i j-y.z i j) =
      (fun j => (1-τ)*(x.z i j-y.z i j)) := by funext j; dsimp [blend]; ring
  unfold gapSize
  rw [e,f,len_scale,len_scale,abs_of_nonneg a,abs_of_nonneg (sub_nonneg.mpr b),
    len_flip (x.z i) (y.z i)]
  exact ⟨rfl,rfl⟩

end

section
variable {I J : Type} [Fintype J]

def blend_response_stmt : Prop :=
  ∀ (I J : Type) [Fintype J] (x y : Net I J) (τ W : ℝ) (i : I), 0 ≤ τ → τ ≤ 1 →
    len x.w ≤ W → len y.w ≤ W →
    |(blend τ x y).q i-((1-τ)*x.q i+τ*y.q i)| ≤ 2*τ*(1-τ)*(W*gapSize x y i)

theorem blend_response : blend_response_stmt := by
  intro I J _ x y τ W i a b h k
  let z := blend τ x y
  have c := blend_dist x y τ i a b
  have d := dot_two _ _ _ _ ((z.lip x i).trans c.1.le) h
  have e := dot_two _ _ _ _ ((z.lip y i).trans c.2.le) k
  have f : z.q i-((1-τ)*x.q i+τ*y.q i) =
      (1-τ)*(∑ j, (z.H i j-x.H i j)*x.w j)+τ*(∑ j, (z.H i j-y.H i j)*y.w j) := by
    simp only [Net.q,read,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [show z.w j = (1-τ)*x.w j+τ*y.w j from rfl]
    ring
  rw [f]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr b),abs_of_nonneg a]
  linarith only [mul_le_mul_of_nonneg_left d (sub_nonneg.mpr b),mul_le_mul_of_nonneg_left e a]

def gate_crossing_stmt : Prop :=
  ∀ (s x κ : ℝ), 0 < s → 0 < x → 0 < κ → x < κ*s →
    let y : Net Bool Unit := ⟨fun i _ => if i then s else x,fun _ => 0⟩
    let z := y.visit unitRow κ true 1
    let b := z.visit unitRow κ false (-1-z.q false)
    0 < z.z false () ∧ b.z false () < 0 ∧ b.H false () = 0

theorem gate_crossing : gate_crossing_stmt := by
  intro s x κ a b c h y z w
  have f : z.z false () = x := by simp [z,y,Net.visit,unitRow]
  have e : z.w () = s := by simp [z,y,Net.visit,Net.H,relu,max_eq_left a.le]
  have t : z.q false = x*s := by simp [Net.q,read,Net.H,relu,f,e,max_eq_left b.le]
  have g : w.z false () < 0 := by
    simp only [w,Net.visit,f,gate,if_pos b,unitRow,if_true,t,e]
    linarith only [h,show 0 < κ*x*s^2 by positivity]
  exact ⟨by rwa [f],g, max_eq_right g.le⟩

end

section
variable {I J : Type} [Fintype I] [Fintype J]

structure Shared (I J : Type) [Fintype I] [Fintype J] where
  D : Design I J
  g : ℝ
  τ₀ : ℝ
  V : ℝ
  T : (I → ℝ) → I → ℝ
  z : I → ℝ
  τ : ℕ → ℝ
  x : ℕ → Net I J
  y : ℕ → Net I J
  table : ℕ → I → ℝ
  gap : 0 < g
  disc : g ≤ 1
  floor : 0 < τ₀
  hard : τ₀ ≤ 1
  value : 0 < V
  size : Fintype.card I*D.ε ≤ τ₀*g/512
  reserve : 12*Fintype.card I*V ≤ D.L*τ₀*g
  bound : ∀ i, |z i| ≤ V
  backup : ∀ q B, (∀ i, |q i-z i| ≤ B) → ∀ i, |T q i-z i| ≤ (1-g)*B
  init : x 0 = D.start ∧ y 0 = D.start
  weights : ∀ n, τ₀ ≤ τ n ∧ τ n ≤ 1
  target : ∀ n, y (n+1) = blend (τ n) (y n) (x (n+1))
  noise : ∀ n i, |table n i-T (y n).q i| ≤ g*(V*(1-τ₀*g/4)^n)/16
  training : ∀ n, ∃ s P, Epoch D (x n) (table n) (x (n+1)) s P ∧
    ∀ i, Real.log (32/g) ≤ s i

def Shared.ρ (r : Shared I J) := 1-r.τ₀*r.g/4
def Shared.B (r : Shared I J) (n : ℕ) := r.V*r.ρ^n
def Shared.paid (r : Shared I J) (n : ℕ) := r.D.L*(1-r.ρ^n)

structure Valid (r : Shared I J) (n : ℕ) : Prop where
  online : r.D.atCost (r.x n) (r.paid n)
  stored : r.D.atCost (r.y n) (r.paid n)
  left : ∀ i, |(r.x n).q i-r.z i| ≤ r.B n
  right : ∀ i, |(r.y n).q i-r.z i| ≤ r.B n
  lag : ∀ i, 2*r.D.L*gapSize (r.y n) (r.x n) i ≤ r.g*r.B n/16

lemma Shared.speed (r : Shared I J) : 0 < r.ρ ∧ r.ρ < 1 := by
  have u := mul_le_mul r.hard r.disc r.gap.le one_pos.le
  unfold Shared.ρ
  constructor <;> linarith only [u,mul_pos r.floor r.gap]

lemma Shared.positive (r : Shared I J) (n : ℕ) : 0 < r.B n :=
  mul_pos r.value (pow_pos r.speed.1 _)

lemma Shared.money (r : Shared I J) (n : ℕ) :
    r.paid n+3*Fintype.card I*r.B n ≤ r.paid (n+1) ∧ r.paid (n+1) ≤ r.D.L := by
  unfold Shared.paid Shared.B
  constructor
  · rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_right r.reserve (pow_pos r.speed.1 n).le,
      show r.D.L*r.ρ^n*r.ρ = r.D.L*r.ρ^n*(1-r.τ₀*r.g/4) from rfl]
  · linarith only [mul_pos r.D.mass (pow_pos r.speed.1 (n+1))]

lemma Shared.first (r : Shared I J) : Valid r 0 := by
  have b : r.paid 0 = 0 := by simp [Shared.paid]
  have h (i : I) : |r.D.start.q i-r.z i| ≤ r.B 0 := by
    simpa [Design.start,Net.q,read,Shared.B] using r.bound i
  constructor
  · rw [r.init.1,b]; exact r.D.origin
  · rw [r.init.2,b]; exact r.D.origin
  · rwa [r.init.1]
  · rwa [r.init.2]
  intro i
  rw [r.init.1,r.init.2]
  simp only [gapSize,sub_self,len_zero,mul_zero]
  exact div_nonneg (mul_pos r.gap (r.positive _)).le (by norm_num)

end

section
variable {I J : Type} [Fintype I] [Fintype J]

lemma Shared.width (r : Shared I J) : Fintype.card I*r.D.ε ≤ r.g/512 :=
  r.size.trans (by linarith only [mul_le_mul_of_nonneg_right r.hard r.gap.le])

lemma Shared.row_target (r : Shared I J) (n : ℕ) (t : Valid r n) (i : I) :
    |r.table n i-r.z i| ≤ (1-15*r.g/16)*r.B n ∧
    |r.table n i-(r.x n).q i| ≤ 2*r.B n := by
  have a : |r.table n i-r.T (r.y n).q i| ≤ r.g*r.B n/16 := r.noise n i
  have b := r.backup _ _ t.right i
  have c := t.left i
  rw [abs_le] at a b c
  simp only [abs_le]
  constructor <;> constructor <;> linarith [mul_pos r.gap (r.positive n)]

lemma Shared.prefix (r : Shared I J) (n : ℕ) (t : Valid r n) (x : Net I J) (s : I → ℝ)
    (P : ℝ) (h : Epoch r.D (r.x n) (r.table n) x s P) :
    EpochBound r.D (r.x n) (r.table n) (r.paid n) (r.B n) x s P := by
  have v := r.money n
  exact shared_epoch I J r.D _ _ _ _ (r.positive n).le
    (by linarith [r.width,r.disc]) t.online (v.1.trans v.2)
    (fun i => (r.row_target n t i).2) x s P h

lemma Shared.spent (r : Shared I J) (n : ℕ) (t : Valid r n)
    (x : Net I J) (s : I → ℝ) (P : ℝ) (h : Epoch r.D (r.x n) (r.table n) x s P) :
    r.D.atCost x (r.paid (n+1)) ∧ r.D.ε*P ≤ 3*r.τ₀*r.g*r.B n/512 ∧
    ∀ i, 2*r.D.L*gapSize (r.y n) x i ≤ r.g*r.B n/16+3*r.τ₀*r.g*r.B n/4096 := by
  have k := r.prefix n t x s P h
  have q := r.money n
  have v : r.D.ε*P ≤ 3*r.τ₀*r.g*r.B n/512 := by
    linarith only [mul_le_mul_of_nonneg_left k.cash r.D.tol.le,
      mul_le_mul_of_nonneg_right r.size (r.positive n).le]
  refine ⟨more_cost _ _ _ _ k.safe (by linarith [q.1,k.cash]) q.2,v,?_⟩
  intro i
  have j : gapSize (r.y n) x i ≤ r.D.speed*P+gapSize (r.y n) (r.x n) i :=
    (len_diff _ ((r.x n).z i) _).trans (add_le_add (k.moved i) le_rfl)
  have l := r.D.mass
  linarith only [t.lag i,mul_le_mul_of_nonneg_right r.D.rate.2 k.bottom,v,
    mul_le_mul_of_nonneg_left j l.le]

lemma Shared.end_value (r : Shared I J) (n : ℕ) (t : Valid r n)
    (s : I → ℝ) (P : ℝ) (h : Epoch r.D (r.x n) (r.table n) (r.x (n+1)) s P)
    (a : ∀ i, Real.log (32/r.g) ≤ s i) (i : I) :
    |(r.x (n+1)).q i-r.z i| ≤ (1-3*r.g/4)*r.B n := by
  have l := r.gap
  have e : Real.exp (-(s i)) ≤ r.g/32 := by
    apply (Real.exp_le_exp.mpr (neg_le_neg (a i))).trans
    rw [Real.exp_neg,Real.exp_log (by positivity),inv_div]
  have k := (r.prefix n t _ s P h).error i
  have b := (r.row_target n t i).1
  have c := (r.spent n t _ s P h).2.1
  have w := (r.positive n).le
  have u : |r.table n i-(r.x (n+1)).q i| ≤ r.g*r.B n/8 := by
    linarith only [mul_le_mul_of_nonneg_right r.hard (mul_nonneg l.le w),
      c,k,mul_le_mul_of_nonneg_left e w,mul_nonneg l.le w]
  rw [abs_le] at b u ⊢
  constructor <;> linarith [mul_nonneg l.le w]

end

def lag_arithmetic_stmt : Prop :=
  ∀ (B g u τ l : ℝ), 0 < B → 0 < g → g ≤ 1 → 0 < u → u ≤ τ → τ ≤ 1 →
    0 ≤ l → l ≤ g*B/16+3*u*g*B/4096 →
    (1-3*g/4)*B ≤ B*(1-u*g/4) ∧ (1-τ)*l ≤ g*(B*(1-u*g/4))/16 ∧
    (1-τ)*B+τ*((1-3*g/4)*B)+2*τ*(1-τ)*l ≤ B*(1-u*g/4)

theorem lag_arithmetic : lag_arithmetic_stmt := by
  intro B g u τ l p a b e h t k v
  have y := mul_pos a p
  have z := mul_le_mul_of_nonneg_right (h.trans t) y.le
  have c := mul_le_mul_of_nonneg_right h y.le
  have j := e.trans_le h
  have s : l ≤ g*B/8 := by linarith
  have q := mul_le_mul_of_nonneg_left v (sub_nonneg.mpr t)
  refine ⟨by linarith,?_,?_⟩
  · linarith only [q,c,mul_le_mul_of_nonneg_left b (mul_pos e y).le,
      mul_nonneg j.le (mul_pos e y).le,mul_pos e y]
  · have w : (1-τ)*l ≤ g*B/8 := by linarith [mul_nonneg j.le k]
    linarith only [mul_le_mul_of_nonneg_left w j.le,c,mul_pos e y]

def merge_bound_stmt : Prop :=
  ∀ (x y w z τ e₁ e₂ b : ℝ), 0 ≤ τ → τ ≤ 1 →
    |x-z| ≤ e₁ → |y-z| ≤ e₂ → |w-((1-τ)*x+τ*y)| ≤ b →
    |w-z| ≤ (1-τ)*e₁+τ*e₂+b

theorem merge_bound : merge_bound_stmt := by
  intro x y w z τ a b c h t j k m
  rw [abs_le] at m ⊢
  have l := mul_le_mul_of_nonneg_left (abs_le.mp j).1 (sub_nonneg.mpr t)
  have u := mul_le_mul_of_nonneg_left (abs_le.mp j).2 (sub_nonneg.mpr t)
  have v := mul_le_mul_of_nonneg_left (abs_le.mp k).1 h
  have r := mul_le_mul_of_nonneg_left (abs_le.mp k).2 h
  constructor <;> linarith

section
variable {I J : Type} [Fintype I] [Fintype J]

lemma Shared.tick (r : Shared I J) (n : ℕ) (h : Valid r n) : Valid r (n+1) := by
  obtain ⟨s,P,path,k⟩ := r.training n
  obtain ⟨x,_,z⟩ := r.spent n h _ _ _ path
  have d : r.paid n ≤ r.paid (n+1) := by
    apply le_trans _ (r.money n).1
    have := r.positive n
    exact le_add_of_nonneg_right (by positivity)
  have y := more_cost r.D _ _ _ h.stored d (r.money n).2
  have a := (r.weights n).1
  have b := (r.weights n).2
  have u := r.floor.le.trans a
  have v := r.end_value n h s P path k
  have g (i : I) := lag_arithmetic _ _ _ _ _ (r.positive n) r.gap r.disc r.floor a b
    (mul_nonneg (by linarith [r.D.mass] : 0 ≤ 2*r.D.L) (len_nonneg _)) (z i)
  have e : r.B (n+1) = r.B n*(1-r.τ₀*r.g/4) := by
    rw [Shared.B,Shared.B,pow_succ,← mul_assoc]
    rfl
  constructor
  · exact x
  · rw [r.target]
    exact blend_safe _ _ _ _ _ y x u b
  · intro i
    rw [e]
    exact (v i).trans (g i).1
  · intro i
    have l : len (r.y n).w ≤ 2*r.D.L :=
      y.2.2.1.trans (mul_le_mul_of_nonneg_left y.2.1 (by norm_num))
    have j : len (r.x (n+1)).w ≤ 2*r.D.L :=
      x.2.2.1.trans (mul_le_mul_of_nonneg_left x.2.1 (by norm_num))
    rw [r.target,e]
    exact (merge_bound _ _ _ _ _ _ _ _ u b (h.right i) (v i)
      (blend_response I J _ _ _ _ i u b l j)).trans (g i).2.2
  · intro i
    rw [r.target,e]
    have t : gapSize (blend (r.τ n) (r.y n) (r.x (n+1))) (r.x (n+1)) i =
        (1-r.τ n)*gapSize (r.y n) (r.x (n+1)) i := by
      exact (len_flip _ _).trans (blend_dist _ _ _ i u b).2
    rw [t,mul_left_comm]
    exact (g i).2.1

lemma Shared.valid (r : Shared I J) (n : ℕ) : Valid r n := Nat.rec r.first r.tick n

def shared_convergence_stmt : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J] (r : Shared I J) (i : I),
    (∀ n, |(r.x n).q i-r.z i| ≤ r.V*(1-r.τ₀*r.g/4)^n ∧
      |(r.y n).q i-r.z i| ≤ r.V*(1-r.τ₀*r.g/4)^n) ∧
    Tendsto (fun n => (r.x n).q i) atTop (𝓝 (r.z i)) ∧
    Tendsto (fun n => (r.y n).q i) atTop (𝓝 (r.z i))

theorem shared_convergence : shared_convergence_stmt := by
  intro I J _ _ r i
  have k := (tendsto_pow_atTop_nhds_zero_of_lt_one r.speed.1.le r.speed.2).const_mul r.V
  rw [mul_zero] at k
  have a (q : ℕ → ℝ) (u : ∀ n, |q n-r.z i| ≤ r.B n) : Tendsto q atTop (𝓝 (r.z i)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg) _ k
    intro n
    rw [Real.dist_eq]
    exact u n
  exact ⟨fun n => ⟨(r.valid n).left i,(r.valid n).right i⟩,
    a _ (fun n => (r.valid n).left i),a _ (fun n => (r.valid n).right i)⟩

end

section
variable {I J : Type} [Fintype I] [Fintype J]

def rowForm (H : I → J → ℝ) (v : I → ℝ) (l : I) := ∑ i, gram H l i*v i

def singular (H : I → J → ℝ) (s : ℝ) : Prop :=
  0 ≤ s ∧ ∃ v : I → ℝ, (∃ i, v i ≠ 0) ∧ ∀ i, rowForm H v i = s^2*v i

def gram_energy_stmt : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J] (D : Design I J) (x : Net I J) (P : ℝ),
    D.atCost x P → ∀ v : I → ℝ,
    |(∑ l, v l*rowForm x.H v l)-(∑ l, v l^2)| ≤ Fintype.card I*D.ε*(∑ l, v l^2)

theorem gram_energy : gram_energy_stmt := by
  intro I J _ _ D x P h v
  have e := D.tol
  have a (l : I) :
      |rowForm x.H v l-v l| ≤ D.ε*∑ i, |v i| := by
    have t : rowForm x.H v l-v l = ∑ i, (gram x.H l i-unitRow l i)*v i := by
      simp [rowForm,sub_mul,unitRow,sum_sub_distrib]
    rw [t,mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right
      ((close_gram I J D x P h l i).trans (by linarith)) (abs_nonneg _)
  have g := sum_mul_sq_le_sq_mul_sq univ (fun i => |v i|) (fun _ => 1)
  simp only [mul_one,sq_abs,one_pow,sum_const,card_univ,nsmul_eq_mul] at g
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ l, |v l| * (D.ε*∑ i, |v i|) := by
      apply sum_le_sum
      intro l _
      rw [sq,← mul_sub,abs_mul]
      exact mul_le_mul_of_nonneg_left (a l) (abs_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      linarith only [mul_le_mul_of_nonneg_left g e.le]

def singular_band_stmt : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J] (D : Design I J) (x : Net I J) (P s : ℝ),
    D.atCost x P → singular x.H s →
    Real.sqrt (1-Fintype.card I*D.ε) ≤ s ∧ s ≤ Real.sqrt (1+Fintype.card I*D.ε)

theorem singular_band : singular_band_stmt := by
  intro I J _ _ D x P s h a
  obtain ⟨k,v,⟨i,u⟩,b⟩ := a
  have p : 0 < ∑ l, v l^2 :=
    (sq_pos_of_ne_zero u).trans_le (single_le_sum (s := univ)
      (f := fun l => v l^2) (fun _ _ => sq_nonneg _) (mem_univ i))
  have j := gram_energy I J D x P h v
  simp only [b,show ∀ l, v l*(s^2*v l) = s^2*v l^2 by intro l; ring,
    ← mul_sum,← sub_one_mul,abs_mul,abs_of_pos p] at j
  have q := abs_le.mp ((mul_le_mul_iff_left₀ p).mp j)
  exact ⟨(Real.sqrt_le_iff).mpr ⟨k,by linarith⟩,
    Real.le_sqrt_of_sq_le (by linarith)⟩

end

def replay_uniform_stmt : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J] (r : Shared I J) (n : ℕ)
    (x : Net I J) (s : I → ℝ) (P : ℝ), Epoch r.D (r.x n) (r.table n) x s P →
    P ≤ 3*Fintype.card I*r.B n ∧
    (∀ i, |x.q i-r.z i| ≤ 4*r.B n) ∧
    ∀ (H : I → J → ℝ), H = x.H ∨ H = (r.y n).H →
    ∀ (v : I → ℝ) (p : ℝ) (k : ℕ), 0 ≤ p → p ≤ 1 → (∀ i, singular H (v i)) →
    (1-p)*(k*Real.sqrt (1+Fintype.card I*r.D.ε)) <
      p*((Fintype.card I-k:ℕ)*Real.sqrt (1-Fintype.card I*r.D.ε)) →
    rankAbove v p k

theorem replay_uniform : replay_uniform_stmt := by
  intro I J _ _ r n x s P path
  have a := r.valid n
  have h := r.prefix n a x s P path
  have e := r.spent n a x s P path
  have z := r.positive n
  refine ⟨h.cash,?_,?_⟩
  · intro i
    have v := (r.row_target n a i).1
    have u := h.error i
    have w := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (h.visits i))
    have t : r.τ₀*r.g ≤ 1 := by nlinarith [r.hard,r.disc,r.gap]
    rw [abs_le] at v u ⊢
    constructor <;> linarith only [v,u,e.2.1,mul_le_mul_of_nonneg_right w z.le,
      mul_le_mul_of_nonneg_right t z.le,mul_pos r.gap z,z]
  intro H q v p k hp hu hs j
  refine interval_rank I v p _ _ k hp hu (fun i => ?_) j
  rcases q with f|f
  · rw [f] at hs
    exact singular_band I J _ _ _ _ e.1 (hs i)
  rw [f] at hs
  exact singular_band I J _ _ _ _ a.stored (hs i)

def optimality_rate_stmt : Prop :=
  ∀ (I S : Type) [Fintype I] [Fintype S] (m : Optimality I S) (z : I → ℝ),
    optimal m z = z → ∀ q B, (∀ i, |q i-z i| ≤ B) →
    ∀ i, |optimal m q i-z i| ≤ (1-(1-m.γ))*B

theorem optimality_rate : optimality_rate_stmt := by
  intro I S _ _ m z h q B b i
  have a := bellman_contraction I S m q z B b i
  rwa [h,← show 1-(1-m.γ) = m.γ by ring] at a

section
variable {I J : Type} [Fintype J]

def full_features_stmt : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J] (D : Design I J) (x : Net I J)
    (P : ℝ), D.atCost x P → Fintype.card I*D.ε < 1 →
    ∀ v : I → ℝ, (∀ j, ∑ i, v i*x.H i j = 0) → ∀ i, v i = 0

theorem full_features : full_features_stmt := by
  intro I J _ _ D x P h k v y i
  have r (l) : rowForm x.H v l = 0 := by
    unfold rowForm gram
    simp only [sum_mul]
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    rw [show (∑ a, x.H l j*x.H a j*v a) = x.H l j*∑ a, v a*x.H a j by
      rw [mul_sum]
      apply sum_congr rfl
      intro a _
      ring,y,mul_zero]
  have a := gram_energy I J D x P h v
  have p : 0 ≤ ∑ l, v l^2 := sum_nonneg fun _ _ => sq_nonneg _
  simp only [r,mul_zero,sum_const_zero,zero_sub,abs_neg,abs_of_nonneg p] at a
  by_contra u
  have t : 0 < ∑ l, v l^2 :=
    (sq_pos_of_ne_zero u).trans_le (single_le_sum (s := univ)
      (f := fun l => v l^2) (fun _ _ => sq_nonneg _) (mem_univ i))
  exact a.not_gt (mul_lt_of_lt_one_left t k)

lemma repeat_row (D : Design I J) (x₀ : Net I J) (y : I → ℝ)
    (x : Net I J) (s : I → ℝ) (P : ℝ) (e : Epoch D x₀ y x s P) (i : I) (m : ℕ) :
    ∃ z Q, Epoch D x₀ y z (fun a => s a+m*unitRow a i) Q := by
  induction m with
  | zero => simpa using (show ∃ z Q, Epoch D x₀ y z s Q from ⟨x,P,e⟩)
  | succ m ih =>
    obtain ⟨z,Q,j⟩ := ih
    have k := Epoch.next j i 1 one_pos le_rfl
    simp only [Nat.cast_succ,add_mul,one_mul,← add_assoc]
    simp only [one_mul] at k
    exact ⟨_,_,k⟩

lemma fill_rows (D : Design I J) (x₀ : Net I J) (y : I → ℝ) (C : ℝ) (S : Finset I) :
    ∃ x s P, Epoch D x₀ y x s P ∧ ∀ i ∈ S, C ≤ s i := by
  induction S using Finset.induction with
  | empty => exact ⟨_,_,_,Epoch.start,by simp⟩
  | @insert i S _ ih =>
    obtain ⟨x,s,P,e,h⟩ := ih
    obtain ⟨m,k⟩ := exists_nat_gt (C-s i)
    obtain ⟨z,Q,j⟩ := repeat_row _ _ _ _ _ _ e i m
    refine ⟨_,_,_,j,?_⟩
    intro l t
    by_cases r : l = i
    · subst l
      simp only [unitRow,if_true,mul_one]
      linarith
    have u := h l ((mem_insert.mp t).resolve_left r)
    simp only [unitRow,if_neg r,mul_zero,add_zero]
    exact u

end

section
variable {I J : Type} [Fintype I] [Fintype J]

lemma one_epoch (D : Design I J) (x : Net I J) (y : I → ℝ) (C : ℝ) :
    ∃ z s P, Epoch D x y z s P ∧ ∀ i, C ≤ s i := by
  obtain ⟨z,s,P,e,h⟩ := fill_rows D x y C univ
  exact ⟨_,_,_,e,fun i => h i (mem_univ _)⟩

def sweep (D : Design I J) (x : Net I J) (y : I → ℝ) (C : ℝ) : Net I J :=
  Classical.choose (one_epoch D x y C)

def train (D : Design I J) (T : (I → ℝ) → I → ℝ) (C : ℝ) (τ : ℕ → ℝ) :
    ℕ → Net I J × Net I J
  | 0 => (D.start,D.start)
  | n+1 =>
    let previous := train D T C τ n
    let w := sweep D previous.1 (T previous.2.q) C
    (w,blend (τ n) previous.2 w)

def certified_control_stmt : Prop :=
  ∀ (I J S : Type) [Fintype I] [Fintype J] [Fintype S]
    (D : Design I J) (m : Optimality I S) (z : I → ℝ) (u V : ℝ) (τ : ℕ → ℝ),
    0 < u → u ≤ 1 → 0 < V → (∀ n, u ≤ τ n ∧ τ n ≤ 1) →
    (∀ i, |z i| ≤ V) → optimal m z = z →
    Fintype.card I*D.ε ≤ u*(1-m.γ)/512 → 12*Fintype.card I*V ≤ D.L*u*(1-m.γ) →
    let a := train D (optimal m) (Real.log (32/(1-m.γ))) τ
    ∀ n : ℕ, (∀ i, |(a n).1.q i-z i| ≤ V*(1-u*(1-m.γ)/4)^n ∧
        |(a n).2.q i-z i| ≤ V*(1-u*(1-m.γ)/4)^n) ∧
      (∀ v : I → ℝ, (∀ j, ∑ i, v i*(a n).1.H i j = 0) → ∀ i, v i = 0) ∧
      (∀ v : I → ℝ, (∀ j, ∑ i, v i*(a n).2.H i j = 0) → ∀ i, v i = 0)

theorem certified_control : certified_control_stmt := by
  intro I J S _ _ _ D m z u V τ p b k h v e d f a n
  have g := sub_pos.mpr m.disc
  have q := sub_le_self 1 m.pos
  let r : Shared I J :=
    { D := D
      g := 1-m.γ
      τ₀ := u
      V := V
      T := optimal m
      z := z
      τ := τ
      x := fun t => (a t).1
      y := fun t => (a t).2
      table := fun t => optimal m (a t).2.q
      gap := g
      disc := q
      floor := p
      hard := b
      value := k
      size := d
      reserve := f
      bound := v
      backup := optimality_rate I S m z e
      init := ⟨rfl,rfl⟩
      weights := h
      target := fun _ => rfl
      noise := by
        intro t i
        rw [sub_self,abs_zero]
        have l : 0 < 1-u*(1-m.γ)/4 := by nlinarith
        positivity
      training := by
        intro t
        exact Classical.choose_spec (one_epoch D (a t).1 (optimal m (a t).2.q)
          (Real.log (32/(1-m.γ)))) }
  have w := r.valid n
  have j : Fintype.card I*D.ε < 1 := by
    linarith only [d,mul_le_mul b q g.le one_pos.le]
  exact ⟨fun i => (shared_convergence I J r i).1 n,
    full_features I J D _ _ w.online j,full_features I J D _ _ w.stored j⟩

end

def shared_columns {I : Type} (s : I → ℝ) (i : I) : Option I → ℝ
  | none => s i
  | some j => unitRow i j

def fan_design_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (ε L κ : ℝ) (s : I → ℝ), 0 < ε → ε ≤ 1 →
    0 < L → 0 < κ → 32*κ*L^2 ≤ ε →
    (∀ i, 0 ≤ s i ∧ s i^2 ≤ ε/2) →
    ∃ D : Design I (Option I), D.z₀ = shared_columns s ∧ D.G = unitRow ∧
      D.L = L ∧ D.κ = κ ∧ D.ε = ε ∧ ∀ i, D.start.H i none = s i

theorem fan_design : fan_design_stmt := by
  intro I _ ε L κ s a b c d e f
  have u (i j : I) : 0 ≤ unitRow i j ∧ unitRow i j ≤ 1 := by
    unfold unitRow
    split <;> norm_num
  have h (i j : I) :
      |gram (fun a k => relu (shared_columns s a k)) i j-unitRow i j| ≤ ε/2 := by
    have v : (∑ l, unitRow i l*unitRow j l) = unitRow i j := by
      rw [sum_eq_single_of_mem i (mem_univ _)]
      · simp [unitRow,eq_comm]
      intro k _ t
      simp [unitRow,Ne.symm t]
    have t : 0 ≤ s i*s j := mul_nonneg (f i).1 (f j).1
    simp only [gram,Fintype.sum_option,shared_columns,relu,max_eq_left (f _).1,
      max_eq_left (u _ _).1,v,add_sub_cancel_right,abs_of_nonneg t]
    nlinarith [(f i).2,(f j).2,sq_nonneg (s i-s j)]
  have g : ∀ i j : I, |unitRow i j| ≤ 1 :=
    fun i j => by rw [abs_of_nonneg (u i j).1]; exact (u i j).2
  refine ⟨⟨shared_columns s,unitRow,L,κ,ε,c,d.le,a,b,e,g,h⟩,rfl,rfl,rfl,rfl,rfl,fun i => ?_⟩
  exact max_eq_left (f i).1

def shared_scale_stmt : Prop :=
  ∀ (A L ε : ℝ), 0 < A → 0 < L → 0 < ε →
    (32*(1/A^4)*L^2 ≤ ε ↔ 32*L^2/ε ≤ A^4)

theorem shared_scale : shared_scale_stmt := by
  intro A L ε a _ e
  rw [div_le_iff₀ e]
  field_simp

/-! Hard target copies can select a stable suboptimal two-cycle. -/

def factor (y q : ℝ) := 1+(y-q)/2
def scalar (y q : ℝ) := q*(factor y q)^2
def paired (a : ℝ) : Pair := ⟨a,a⟩

def paired_sgd_stmt : Prop :=
  ∀ (a y : ℝ), (paired a).step (1/2) y = paired (a*factor y (a^2)) ∧
    ((paired a).step (1/2) y).q = scalar y (a^2)

theorem paired_sgd : paired_sgd_stmt := by
  intro a y
  unfold Pair.step Pair.raw Pair.q paired scalar factor
  dsimp
  constructor
  · congr 1 <;> ring
  · ring

def two_step_stmt : Prop :=
  ∀ (x y : ℝ), factor y x*factor y (scalar y x)-1 =
    (1-factor y x^2)*(x*factor y x/2-1) ∧
    scalar y (scalar y x) = x*(factor y x*factor y (scalar y x))^2

theorem two_step : two_step_stmt := by
  intro x y
  unfold scalar
  constructor
  · unfold factor
    ring
  · ring

def slopeFit (a d x : ℝ) := x*(1+(a-d*x)/2)^2

lemma slope_fit (a d x : ℝ) : HasDerivAt (slopeFit a d)
    ((1+(a-d*x)/2)*(1+(a-d*x)/2-d*x)) x := by
  have h := hasDerivAt_id' x
  convert h.fun_mul (((((h.const_mul d).const_sub a).div_const 2).const_add 1).pow 2) using 1
  simp only [Pi.pow_apply]
  ring

lemma slope_value (a d x y : ℝ) (h : x < y) :
    ∃ t ∈ Set.Ioo x y, slopeFit a d y-slopeFit a d x =
    (1+(a-d*t)/2)*(1+(a-d*t)/2-d*t)*(y-x) := by
  obtain ⟨t,v,e⟩ := exists_hasDerivAt_eq_slope (slopeFit a d)
    (fun t => (1+(a-d*t)/2)*(1+(a-d*t)/2-d*t)) h
    (fun u _ => (slope_fit _ _ u).continuousAt.continuousWithinAt) (fun u _ => slope_fit _ _ u)
  exact ⟨t,v,((eq_div_iff (sub_pos.mpr h).ne').mp e).symm⟩

lemma scalar_value (y x : ℝ) : scalar y x = slopeFit y 1 x := by
  simp [scalar,factor,slopeFit]

lemma scalar_fixed (x : ℝ) : scalar x x = x := by simp [scalar,factor]

lemma scalar_swap (x z : ℝ) (h : x*z = 4) :
    scalar (x+z-2) x = z ∧ scalar (x+z-2) z = x := by
  simp only [scalar,factor]
  constructor
  · linarith only [congrArg (fun b => b*z) h]
  · linarith only [congrArg (fun b => b*x) h]

structure Basin where
  a : ℝ
  b : ℝ
  c : ℝ
  one : 2 < a
  two : a < b
  wide : b^2 < 8
  gain : a+b-a*b/2 < c
  endpt : c < 2

namespace Basin

def L (r : Basin) := 4/r.b
def U (r : Basin) := 4/r.a
def d (r : Basin) := 4/(r.a*r.b)
def v (r : Basin) := r.a+r.b-r.a*r.b/2
def R (r : Basin) := r.d*r.v
def target (r : Basin) (q : ℝ) := r.R+(1-r.d)*max q r.c
def opt (r : Basin) := r.R+(1-r.d)*r.c
def P (r : Basin) (q : ℝ) := scalar (r.target q) q
def J (r : Basin) (q : ℝ) := scalar (r.target q) (r.P q)
def step (r : Basin) (s : ℕ) (q : ℝ) := (scalar (r.target q))^[s] q

lemma pa (r : Basin) : 0 < r.a := by linarith [r.one]
lemma pb (r : Basin) : 0 < r.b := by linarith [r.one,r.two]
lemma high (r : Basin) : 2 < r.b := r.one.trans r.two
lemma lb (r : Basin) : r.b*r.L = 4 := mul_div_cancel₀ _ r.pb.ne'
lemma ua (r : Basin) : r.a*r.U = 4 := mul_div_cancel₀ _ r.pa.ne'
lemma cross (r : Basin) : r.d*r.a*r.b = 4 := by
  rw [mul_assoc,d,div_mul_cancel₀ _ (mul_pos r.pa r.pb).ne']
lemma disc (r : Basin) : 0 < r.d ∧ r.d < 1 := by
  have t := mul_pos r.pa r.pb
  exact ⟨div_pos (by norm_num) t,(div_lt_one t).mpr
    (by nlinarith [r.one,r.high])⟩
lemma lower (r : Basin) : 1 < r.L := by
  rw [L,lt_div_iff₀ r.pb]
  nlinarith [r.wide]
lemma upper (r : Basin) : r.b < 2*r.L := by
  have t := r.wide
  apply lt_of_mul_lt_mul_left _ r.pb.le
  linarith only [r.lb,t]
lemma order (r : Basin) : r.L < r.U := by
  exact div_lt_div_of_pos_left (by norm_num) r.pa r.two
lemma u2 (r : Basin) : r.U < 2 := (div_lt_iff₀ r.pa).mpr (by linarith [r.one])
lemma trade (r : Basin) : r.U < r.v := by
  have j : 0 < 1+r.U/2-r.b/2 := by linarith [r.upper,r.order,r.u2]
  unfold v
  linarith only [r.ua,mul_pos (sub_pos.mpr r.one) j]
lemma value (r : Basin) : r.v < r.c := r.gain
lemma safer (r : Basin) : r.U < r.c := r.trade.trans r.value
lemma low (r : Basin) : r.v < r.opt ∧ r.opt < r.c := by
  unfold opt R
  constructor <;> linarith only [mul_pos r.disc.1 (sub_pos.mpr r.value),
    mul_pos (sub_pos.mpr r.disc.2) (sub_pos.mpr r.value)]
lemma space (r : Basin) : r.L < r.opt := r.order.trans (r.trade.trans r.low.1)
lemma below (r : Basin) {q : ℝ} (h : q ≤ r.c) : r.target q = r.opt := by
  rw [target,max_eq_right h,opt]
lemma above (r : Basin) {q : ℝ} (h : r.c ≤ q) :
    r.target q = r.R+(1-r.d)*q := by rw [target,max_eq_left h]
lemma optimal (r : Basin) : r.target r.opt = r.opt := r.below r.low.2.le
lemma monotone (r : Basin) : Monotone r.target :=
  fun _ _ h => add_le_add le_rfl (mul_le_mul_of_nonneg_left (max_le_max h le_rfl)
    (sub_nonneg.mpr r.disc.2.le))

end Basin

namespace Basin
variable (r : Basin)

lemma da : r.d*r.a = r.L := by
  apply mul_right_cancel₀ r.pb.ne'
  linarith only [r.cross,r.lb]
lemma db : r.d*r.b = r.U := by
  apply mul_right_cancel₀ r.pa.ne'
  linarith only [r.cross,r.ua]
lemma reward : r.R = r.d*(r.a+r.b)-2 := by
  unfold R v
  linarith only [r.cross]
lemma ca : r.c < r.a := r.endpt.trans r.one
lemma cb : r.c < r.b := r.endpt.trans r.high
lemma first : r.target r.a = r.a+r.U-2 := by
  rw [r.above r.ca.le,r.reward]
  linarith only [r.db]
lemma last : r.target r.b = r.b+r.L-2 := by
  rw [r.above r.cb.le,r.reward]
  linarith only [r.da]
lemma turn_a : r.P r.a = r.U ∧ r.J r.a = r.a := by
  have t := scalar_swap _ _ r.ua
  rw [J,P,r.first,t.1,t.2]
  exact ⟨rfl,rfl⟩
lemma turn_b : r.P r.b = r.L ∧ r.J r.b = r.b := by
  have t := scalar_swap _ _ r.lb
  rw [J,P,r.last,t.1,t.2]
  exact ⟨rfl,rfl⟩
lemma target_low (q : ℝ) : r.opt ≤ r.target q := by
  rw [opt,target]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_right _ _)
    (sub_nonneg.mpr r.disc.2.le))
lemma target_high {q : ℝ} (h : r.opt < q) : r.target q < q := by
  rcases le_total q r.c with t|t
  · rwa [r.below t]
  rw [r.above t,R]
  linarith only [mul_pos r.disc.1 (sub_pos.mpr (r.value.trans_le t))]
lemma factor_pos {y x : ℝ} (l : r.opt ≤ y) (h : x ≤ r.b) : 0 < factor y x := by
  unfold factor
  nlinarith [r.space,r.lower,r.wide]
lemma target_cap {q : ℝ} (h : q ≤ r.b) : r.target q ≤ r.b := by
  have a := r.monotone h
  rw [r.last] at a
  linarith [r.order,r.safer,r.endpt]
lemma falling {x z y : ℝ} (a : r.L ≤ x) (b : z ≤ r.b) (e : x < z)
    (l : r.opt ≤ y) (h : y ≤ r.target r.b) : scalar y z < scalar y x := by
  obtain ⟨t,u,k⟩ := slope_value y 1 x z e
  have p := r.factor_pos l (u.2.le.trans b)
  unfold factor at p
  rw [r.last] at h
  simp only [one_mul] at k
  have q : 1+(y-t)/2-t < 0 := by linarith [r.upper,u.1]
  rw [scalar_value,scalar_value y x]
  linarith only [k,mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg p q) (sub_pos.mpr e)]

lemma down {x z y : ℝ} (a : r.L ≤ x) (b : z ≤ r.b) (e : x ≤ z)
    (l : r.opt ≤ y) (h : y ≤ r.target r.b) : scalar y z ≤ scalar y x := by
  rcases e.eq_or_lt with k|k
  · rw [k]
  exact (r.falling a b k l h).le

end Basin

namespace Basin
variable (r : Basin)

lemma linear_P {q : ℝ} (h : r.c ≤ q) : r.P q = slopeFit r.R r.d q := by
  rw [P,r.above h]
  unfold scalar factor slopeFit
  ring

lemma extended {t : ℝ} (h : t ≤ r.b) : 0 < 1+(r.R-r.d*t)/2 := by
  linarith only [r.reward,r.da,r.lower,mul_le_mul_of_nonneg_left h r.disc.1.le]

lemma p_floor {q : ℝ} (l : r.c ≤ q) (h : q ≤ r.b) : r.L ≤ r.P q := by
  rw [r.linear_P l]
  by_cases e : r.d*q ≤ 1+(r.R-r.d*q)/2
  · have a : slopeFit r.R r.d r.v = r.v := by simp [slopeFit,R]
    have u := r.value.trans_le l
    obtain ⟨t,v,w⟩ := slope_value r.R r.d r.v q u
    have z : 0 ≤ 1+(r.R-r.d*t)/2-r.d*t := by
      linarith only [e,mul_le_mul_of_nonneg_left v.2.le r.disc.1.le]
    linarith only [a,r.order,r.trade,w,
      mul_nonneg (mul_nonneg (r.extended (v.2.le.trans h)).le z) (sub_pos.mpr u).le]
  · have a := r.turn_b.1
    rw [r.linear_P r.cb.le] at a
    rcases h.eq_or_lt with k|k
    · rw [k,a]
    obtain ⟨t,v,w⟩ := slope_value r.R r.d q r.b k
    have z : 1+(r.R-r.d*t)/2-r.d*t < 0 := by
      linarith only [e,mul_le_mul_of_nonneg_left v.1.le r.disc.1.le]
    linarith only [a,w,
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (r.extended v.2.le) z) (sub_pos.mpr k)]

lemma p_lower {q : ℝ} (l : r.L ≤ q) (h : q ≤ r.b) : r.L ≤ r.P q := by
  rcases le_total r.c q with t|t
  · exact r.p_floor t h
  have e := r.p_floor le_rfl r.cb.le
  rw [P,r.below le_rfl] at e
  rw [P,r.below t]
  exact e.trans (r.down l r.cb.le t le_rfl (r.target_low _))

lemma p_ceiling {q : ℝ} (l : r.a ≤ q) (h : q ≤ r.b) : r.P q ≤ r.U := by
  rcases l.eq_or_lt with k|k
  · rw [← k,r.turn_a.1]
  have a := r.turn_a.1
  rw [r.linear_P r.ca.le] at a
  rw [r.linear_P (r.ca.le.trans l)]
  obtain ⟨t,v,w⟩ := slope_value r.R r.d r.a q k
  have z : 1+(r.R-r.d*t)/2-r.d*t < 0 := by
    linarith only [r.reward,r.da,r.db,r.lower,r.u2,
      mul_le_mul_of_nonneg_left v.1.le r.disc.1.le]
  linarith only [a,w,
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (r.extended (v.2.le.trans h)) z) (sub_pos.mpr k)]

lemma p_upper {q : ℝ} (l : r.L ≤ q) (h : q ≤ r.b) : r.P q ≤ r.b := by
  have k := r.monotone h
  have m := r.down le_rfl h l (r.target_low q) k
  have a : scalar (r.target r.b) r.L = r.b := by rw [r.last,(scalar_swap _ _ r.lb).2]
  apply m.trans
  rw [← a]
  unfold scalar
  apply mul_le_mul_of_nonneg_left _ (by linarith [r.lower])
  exact pow_le_pow_left₀ (r.factor_pos (r.target_low q) (l.trans h)).le
    (by unfold factor; linarith only [k]) 2

end Basin

namespace Basin
variable (r : Basin)

lemma qp {q : ℝ} (l : r.c ≤ q) :
    q*factor (r.target q) q-2 = -r.d*(q-r.a)*(q-r.b)/2 := by
  rw [r.above l,r.reward]
  unfold factor
  linarith only [r.cross]

lemma neg {q : ℝ} (l : r.L ≤ q) (h : q < r.a) : q*factor (r.target q) q-2 < 0 := by
  rcases le_total q r.c with t|t
  · rw [r.below t]
    unfold factor
    linarith only [sq_nonneg (q-2),mul_pos (show 0 < q by linarith [r.lower])
      (sub_pos.mpr (r.low.2.trans r.endpt))]
  rw [r.qp t]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
    (mul_pos_of_neg_of_neg (neg_neg_of_pos r.disc.1) (sub_neg.mpr h))
    (sub_neg.mpr (h.trans r.two))) (by norm_num)

lemma direction {q : ℝ} (l : r.L ≤ q) (h : q ≤ r.b) :
    ∃ z > (0:ℝ), r.J q-q = z*((q-r.target q)*(q*factor (r.target q) q-2)) := by
  let u := factor (r.target q) q
  let t := factor (r.target q) (r.P q)
  have a : 0 < u := r.factor_pos (r.target_low _) h
  have b : 0 < t := r.factor_pos (r.target_low _) (r.p_upper l h)
  have c : 0 < q := by linarith [r.lower]
  refine ⟨q*(1+u*t)*(1+u)/4,by positivity,?_⟩
  obtain ⟨e,k⟩ := two_step q (r.target q)
  change u*t-1 = (1-u^2)*(q*u/2-1) at e
  change r.J q = q*(u*t)^2 at k
  change r.J q-q = _*((q-r.target q)*(q*u-2))
  have m : q-r.target q = 2*(1-u) := by unfold u factor; ring
  rw [k,m]
  linear_combination q*(1+u*t)*e

lemma left_step {q : ℝ} (l : r.L ≤ q) (h : q < r.opt) :
    r.opt < r.P q ∧ q < r.J q ∧ r.J q < r.opt := by
  have o := h.trans r.low.2
  have m := o.trans r.cb
  have e : r.opt < r.P q := by
    have t := r.falling l (r.low.2.trans r.cb).le h le_rfl (r.target_low _)
    rw [scalar_fixed] at t
    rwa [P,r.below o.le]
  obtain ⟨z,k,i⟩ := r.direction l m.le
  have j := mul_pos k (mul_pos_of_neg_of_neg (sub_neg.mpr (h.trans_le (r.target_low q)))
    (r.neg l (o.trans r.ca)))
  have t := r.falling r.space.le (r.p_upper l m.le) e le_rfl (r.target_low _)
  rw [scalar_fixed] at t
  refine ⟨e,by linarith only [i,j],?_⟩
  rwa [J,r.below o.le]

lemma right_step {q : ℝ} (h : r.opt < q) (k : q ≤ r.b) :
    r.P q < r.target q ∧ r.target q < r.J q := by
  have a := r.target_low q
  have b := r.monotone k
  have e := r.target_high h
  have t := r.falling (r.space.le.trans a) k e a b
  rw [scalar_fixed] at t
  have v := r.falling (r.p_lower (r.space.trans h).le k) (e.le.trans k) t a b
  rw [scalar_fixed] at v
  exact ⟨t,v⟩

lemma middle_step {q : ℝ} (l : r.opt < q) (h : q < r.a) : r.J q < q := by
  obtain ⟨z,k,e⟩ := r.direction (r.space.trans l).le (h.trans r.two).le
  linarith only [e,mul_neg_of_pos_of_neg k (mul_neg_of_pos_of_neg
    (sub_pos.mpr (r.target_high l)) (r.neg (r.space.trans l).le h))]

end Basin

namespace Basin
variable (r : Basin)

lemma ol : r.opt < r.a := r.low.2.trans r.ca
lemma la : r.L < r.a := r.space.trans r.ol
lemma high_sign {q : ℝ} (l : r.a ≤ q) (h : q ≤ r.b) :
    0 ≤ q*factor (r.target q) q-2 := by
  rw [r.qp (r.ca.le.trans l)]
  exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr r.disc.1.le) (sub_nonneg.mpr l))
    (sub_nonpos.mpr h)) (by norm_num)

lemma advance {q : ℝ} (l : r.a ≤ q) (h : q ≤ r.b) : q ≤ r.J q := by
  obtain ⟨z,k,e⟩ := r.direction (r.la.le.trans l) h
  rw [← sub_nonneg,e]
  exact mul_nonneg k.le (mul_nonneg (sub_nonneg.mpr
    (r.target_high (r.ol.trans_le l)).le) (r.high_sign l h))

lemma strict {q : ℝ} (l : r.a < q) (h : q < r.b) : q < r.J q := by
  obtain ⟨z,k,e⟩ := r.direction (r.la.trans l).le h.le
  rw [← sub_pos,e,r.qp (r.ca.trans l).le]
  exact mul_pos k (mul_pos (sub_pos.mpr (r.target_high (r.ol.trans l)))
    (div_pos (mul_pos_of_neg_of_neg
      (mul_neg_of_neg_of_pos (neg_neg_of_pos r.disc.1) (sub_pos.mpr l))
      (sub_neg.mpr h)) (by norm_num)))

lemma envelope {q : ℝ} (l : r.a ≤ q) (h : q ≤ r.b) :
    ∃ x z : ℝ, q ≤ x ∧ x ≤ r.b ∧ r.L ≤ z ∧
      scalar (r.target q) x = z ∧ scalar (r.target q) z = x := by
  have u : r.b*factor (r.target q) r.b-2 ≤ 0 := by
    have a := r.monotone h
    rw [r.last] at a
    unfold factor
    linarith only [mul_le_mul_of_nonneg_left a r.pb.le,r.lb]
  let g := fun x : ℝ => -(x*factor (r.target q) x-2)
  have t : Continuous g := by unfold g factor; fun_prop
  obtain ⟨x,⟨k,m⟩,e⟩ := intermediate_value_Icc h t.continuousOn
    (show (0:ℝ) ∈ Set.Icc (g q) (g r.b) from
      ⟨neg_nonpos.mpr (r.high_sign l h),neg_nonneg.mpr u⟩)
  let z := 2+r.target q-x
  have b : x*z = 4 := by unfold g factor at e; unfold z; linarith only [e]
  have a : r.target q = x+z-2 := by unfold z; ring
  have c := scalar_swap _ _ b
  rw [← a] at c
  refine ⟨x,z,k,m,?_,c⟩
  apply le_of_mul_le_mul_left _ (r.pa.trans_le (l.trans k))
  linarith only [r.lb,b,mul_le_mul_of_nonneg_right m (show 0 ≤ r.L by linarith [r.lower])]

end Basin

namespace Basin
variable (r : Basin)

lemma next (n : ℕ) (q : ℝ) : r.step (n+1) q = scalar (r.target q) (r.step n q) :=
  Function.iterate_succ_apply' _ _ _

lemma bands (q x y : ℝ) (t : q ≤ r.b) (k : x ≤ q) (m : q ≤ y)
    (a : r.L ≤ x) (b : y ≤ r.b)
    (c : r.L ≤ scalar (r.target q) y) (d : scalar (r.target q) x ≤ r.b)
    (e : x ≤ scalar (r.target q) (scalar (r.target q) x))
    (g : scalar (r.target q) (scalar (r.target q) y) ≤ y) (n : ℕ) :
    r.step (2*n+1) q ∈ Set.Icc (scalar (r.target q) y) (scalar (r.target q) x) ∧
    r.step (2*n+2) q ∈ Set.Icc (scalar (r.target q) (scalar (r.target q) x))
      (scalar (r.target q) (scalar (r.target q) y)) := by
  have l := r.target_low q
  have h := r.monotone t
  have u (i : ℕ) (v : r.step (2*i) q ∈ Set.Icc x y) :
      r.step (2*i+1) q ∈ Set.Icc (scalar (r.target q) y) (scalar (r.target q) x) := by
    rw [r.next]
    exact ⟨r.down (a.trans v.1) b v.2 l h,r.down a (v.2.trans b) v.1 l h⟩
  have w (i : ℕ) (v : r.step (2*i+1) q ∈ Set.Icc (scalar (r.target q) y)
      (scalar (r.target q) x)) : r.step (2*i+2) q ∈ Set.Icc
        (scalar (r.target q) (scalar (r.target q) x))
        (scalar (r.target q) (scalar (r.target q) y)) := by
    rw [show 2*i+2 = (2*i+1)+1 by omega,r.next]
    exact ⟨r.down (c.trans v.1) d v.2 l h,r.down c (v.2.trans d) v.1 l h⟩
  have f : r.step (2*n) q ∈ Set.Icc x y := by
    induction n with
    | zero => exact ⟨k,m⟩
    | succ n ih =>
      rw [Nat.mul_succ]
      have j := w n (u n ih)
      exact ⟨e.trans j.1,j.2.trans g⟩
  exact ⟨u n f,w n (u n f)⟩

lemma left_band {q : ℝ} (l : r.L ≤ q) (h : q < r.opt) (n : ℕ) :
    r.step (2*n+1) q ∈ Set.Icc r.opt (r.P q) ∧
    r.step (2*n+2) q ∈ Set.Icc (r.J q) r.opt := by
  have k := (r.low.2.trans r.cb).le
  have e : scalar (r.target q) r.opt = r.opt := by
    rw [r.below (h.le.trans r.low.2.le),scalar_fixed]
  have t := r.bands q q r.opt (h.le.trans k) le_rfl h.le l k
    (by rw [e]; exact r.space.le) (r.p_upper l (h.le.trans k))
    (r.left_step l h).2.1.le (by rw [e,e]) n
  rw [e,e] at t
  exact t

lemma mid_band {q : ℝ} (l : r.opt < q) (h : q < r.a) (n : ℕ) :
    r.step (2*n+1) q ∈ Set.Icc (r.P q) (r.target q) ∧
    r.step (2*n+2) q ∈ Set.Icc (r.target q) (r.J q) := by
  have k := (h.trans r.two).le
  have t := r.bands q (r.target q) q k (r.target_high l).le le_rfl
    (r.space.le.trans (r.target_low q)) k (r.p_lower (r.space.trans l).le k)
    (by rw [scalar_fixed]; exact r.target_cap k)
    (by rw [scalar_fixed,scalar_fixed]) (r.middle_step l h).le n
  simp only [scalar_fixed] at t
  exact t

lemma high_band {q : ℝ} (l : r.a ≤ q) (h : q ≤ r.b) (n : ℕ) :
    r.step (2*n+1) q ∈ Set.Icc r.L r.U ∧ r.step (2*n+2) q ∈ Set.Icc (r.J q) r.b := by
  obtain ⟨x,z,m,b,c,d,e⟩ := r.envelope l h
  have k := r.la.le.trans l
  have t := r.bands q q x h le_rfl m k b (by rwa [d]) (r.p_upper k h) (r.advance l h)
    (by rw [d,e]) n
  rw [d,e] at t
  exact ⟨⟨c.trans t.1.1,t.1.2.trans (r.p_ceiling l h)⟩,t.2.1,t.2.2.trans b⟩

lemma fixed (n : ℕ) : r.step n r.opt = r.opt := by
  induction n with
  | zero => rfl
  | succ n h => rw [r.next,h,r.optimal,scalar_fixed]

end Basin

def splits_stmt : Prop :=
  ∀ (r : Basin) (q : ℝ) (n : ℕ), r.L ≤ q → q ≤ r.b →
    (q < r.opt → q < r.J q ∧ r.J q < r.opt ∧ r.opt < r.P q ∧
      r.step (2*n+1) q ∈ Set.Icc r.opt (r.P q) ∧
      r.step (2*n+2) q ∈ Set.Icc (r.J q) r.opt) ∧
    (r.opt < q → q < r.a → r.P q < r.target q ∧ r.target q < r.J q ∧ r.J q < q ∧
      r.step (2*n+1) q ∈ Set.Icc (r.P q) (r.target q) ∧
      r.step (2*n+2) q ∈ Set.Icc (r.target q) (r.J q)) ∧
    (r.a ≤ q → q ≤ r.J q ∧ (r.a < q → q < r.b → q < r.J q) ∧
      r.step (2*n+1) q ∈ Set.Icc r.L r.U ∧ r.step (2*n+2) q ∈ Set.Icc (r.J q) r.b)

theorem splits : splits_stmt := by
  intro r q n l h
  refine ⟨fun k => ?_,fun t k => ?_,fun k => ?_⟩
  · obtain ⟨a,b,c⟩ := r.left_step l k
    exact ⟨b,c,a,r.left_band l k n⟩
  · obtain ⟨a,b⟩ := r.right_step t h
    exact ⟨a,b,r.middle_step t k,r.mid_band t k n⟩
  · exact ⟨r.advance k h,r.strict,r.high_band k h n⟩

namespace Basin
variable (r : Basin)

lemma split_count {s : ℕ} (h : 0 < s) : (∃ n, s = 2*n+1) ∨ (∃ n, s = 2*n+2) := by
  by_cases k : s%2 = 1
  · exact .inl ⟨s/2,by omega⟩
  exact .inr ⟨s/2-1,by omega⟩

lemma band {q : ℝ} (l : r.L ≤ q) (h : q ≤ r.b) (s : ℕ) :
    r.step s q ∈ Set.Icc r.L r.b := by
  by_cases k : 0 < s
  · rcases lt_trichotomy q r.opt with t|t|t
    · rcases split_count k with ⟨n,rfl⟩|⟨n,rfl⟩
      · have e := (r.left_band l t n).1
        exact ⟨r.space.le.trans e.1,e.2.trans (r.p_upper l h)⟩
      have e := (r.left_band l t n).2
      exact ⟨l.trans ((r.left_step l t).2.1.le.trans e.1),e.2.trans (r.ol.trans r.two).le⟩
    · rw [t,r.fixed]
      exact ⟨r.space.le,(r.ol.trans r.two).le⟩
    rcases lt_or_ge q r.a with u|u
    · rcases split_count k with ⟨n,rfl⟩|⟨n,rfl⟩
      · have e := (r.mid_band t u n).1
        exact ⟨(r.p_lower l h).trans e.1,e.2.trans (r.target_cap h)⟩
      have e := (r.mid_band t u n).2
      exact ⟨r.space.le.trans ((r.target_low q).trans e.1),
        e.2.trans ((r.middle_step t u).le.trans h)⟩
    rcases split_count k with ⟨n,rfl⟩|⟨n,rfl⟩
    · have e := (r.high_band u h n).1
      exact ⟨e.1,e.2.trans (r.u2.trans r.high).le⟩
    have e := (r.high_band u h n).2
    exact ⟨l.trans ((r.advance u h).trans e.1),e.2⟩
  rw [show s = 0 by omega]
  exact ⟨l,h⟩

lemma turns {q : ℝ} (t : r.J q = q) (n : ℕ) : r.step (2*n) q = q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,show 2*n+2 = 2*n+1+1 by omega,r.next,r.next,ih]
    exact t

lemma pc : Continuous r.P := by unfold P scalar factor target; fun_prop
lemma jc : Continuous r.J := by unfold J P scalar factor target; fun_prop

end Basin

def all_visits_stmt : Prop :=
  ∀ (r : Basin) (x : ℝ), r.L ≤ x → x ≤ r.b → ∀ n : ℕ,
    r.step n x ∈ Set.Icc r.L r.b ∧ 0 < factor (r.target x) (r.step n x) ∧
    r.step (2*n) r.a = r.a ∧ r.step (2*n) r.b = r.b ∧
    r.step (2*n+1) r.a = r.U ∧ r.step (2*n+1) r.b = r.L

theorem all_visits : all_visits_stmt := by
  intro r x l h n
  have a := r.turns r.turn_a.2 n
  have b := r.turns r.turn_b.2 n
  have c := r.band l h n
  refine ⟨c,r.factor_pos (r.target_low _) c.2,a,b,?_,?_⟩
  · rw [r.next,a]; exact r.turn_a.1
  · rw [r.next,b]; exact r.turn_b.1

lemma shrink_on_band {x : ℕ → ℝ} {z a b : ℝ} {E : ℝ → ℝ} (c : Continuous E)
    (band : ∀ n, x n ∈ Set.Icc a b)
    (e : ∀ u ∈ Set.Icc a b, E u ≤ |u-z| ∧ (u ≠ z → E u < |u-z|))
    (rate : ∀ n, |x (n+1)-z| ≤ E (x n)) : Tendsto x atTop (𝓝 z) := by
  let d (n : ℕ) := |x n-z|
  have k : Antitone d := antitone_nat_of_succ_le
    (fun n => (rate n).trans (e _ (band n)).1)
  have bdd : BddBelow (Set.range d) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    exact abs_nonneg _
  have t := tendsto_atTop_ciInf k bdd
  obtain ⟨u,h,φ,p,v⟩ := isCompact_Icc.tendsto_subseq band
  have g : Tendsto (d ∘ φ) atTop (𝓝 |u-z|) := (v.sub_const z).abs
  have w := tendsto_nhds_unique (t.comp p.tendsto_atTop) g
  have a' := (t.comp (tendsto_add_atTop_nat 1)).comp p.tendsto_atTop
  have m := le_of_tendsto_of_tendsto a' ((c.tendsto u).comp v)
    (Eventually.of_forall (fun n => rate (φ n)))
  have eq : u = z := by
    by_contra j
    exact (not_lt_of_ge (w ▸ m : |u-z| ≤ E u)) ((e _ h).2 j)
  rw [eq,sub_self,abs_zero] at w
  rw [w] at t
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.dist_eq] using t

namespace Basin

def track (r : Basin) (s : ℕ → ℕ) (q : ℝ) : ℕ → ℝ
  | 0 => q
  | n+1 => r.step (s n) (track r s q n)

def evenCount (f : ℕ → ℕ) (n : ℕ) := 2*f n+2

variable (r : Basin)

lemma walked {q : ℝ} (l : r.L ≤ q) (h : q ≤ r.b) (s : ℕ → ℕ) (n : ℕ) :
    r.track s q n ∈ Set.Icc r.L r.b := by
  induction n with
  | zero => exact ⟨l,h⟩
  | succ n ih => exact r.band ih.1 ih.2 _

lemma cut (q : ℝ) (s : ℕ → ℕ) (k n : ℕ) :
    r.track s q (n+k) = r.track (fun i => s (i+k)) (r.track s q k) n := by
  induction n with
  | zero => rw [zero_add,track]
  | succ n ih => rw [Nat.succ_add,track,ih,track]

lemma tend_cut {q b : ℝ} {s : ℕ → ℕ} (k : ℕ)
    (t : Tendsto (r.track (fun i => s (i+k)) (r.track s q k)) atTop (𝓝 b)) :
    Tendsto (r.track s q) atTop (𝓝 b) := by
  rw [← tendsto_add_atTop_iff_nat k]
  simp only [r.cut]
  exact t

lemma opt_J : r.J r.opt = r.opt := by rw [J,P,r.optimal,scalar_fixed,scalar_fixed]

end Basin

namespace Basin
variable (r : Basin)

lemma even_low {q : ℝ} (l : r.L ≤ q) (h : q < r.a) (n : ℕ) :
    r.step (2*n+2) q ∈ Set.Icc r.L (max q r.opt) ∧
    |r.step (2*n+2) q-r.opt| ≤ |r.J q-r.opt| ∧
    |r.J q-r.opt| ≤ |q-r.opt| ∧ (q ≠ r.opt → |r.J q-r.opt| < |q-r.opt|) := by
  have p := (r.band l (h.trans r.two).le (2*n+2)).1
  rcases lt_trichotomy q r.opt with k|k|k
  · have v := (r.left_band l k n).2
    have t := (r.left_step l k).2
    rw [max_eq_right k.le,abs_of_nonpos (sub_nonpos.mpr v.2),
        abs_of_neg (sub_neg.mpr t.2),abs_of_neg (sub_neg.mpr k)]
    exact ⟨⟨p,v.2⟩,by linarith only [v.1],by linarith only [t.1],fun _ => by linarith only [t.1]⟩
  · subst q
    simp [r.fixed,r.opt_J,r.space.le]
  have v := (r.mid_band k h n).2
  have u := (r.target_low q).trans v.1
  have t := r.middle_step k h
  rw [max_eq_left k.le,abs_of_nonneg (sub_nonneg.mpr u),
    abs_of_nonneg (sub_nonneg.mpr (u.trans v.2)),abs_of_pos (sub_pos.mpr k)]
  exact ⟨⟨p,v.2.trans t.le⟩,by linarith only [v.2],by linarith only [t],fun _ => by linarith only [t]⟩

lemma even_limit {q : ℝ} (l : r.L ≤ q) (h : q < r.a) (f : ℕ → ℕ) :
    Tendsto (r.track (evenCount f) q) atTop (𝓝 r.opt) := by
  have a := max_lt h r.ol
  have b (n : ℕ) : r.track (evenCount f) q n ∈ Set.Icc r.L (max q r.opt) := by
    induction n with
    | zero => exact ⟨l,le_max_left _ _⟩
    | succ n ih =>
      have t := (r.even_low ih.1 (ih.2.trans_lt a) (f n)).1
      exact ⟨t.1,t.2.trans (max_le ih.2 (le_max_right _ _))⟩
  exact shrink_on_band (r.jc.sub continuous_const).abs b
    (fun _ v => (r.even_low v.1 (v.2.trans_lt a) 0).2.2)
    (fun n => (r.even_low (b n).1 ((b n).2.trans_lt a) (f n)).2.1)

lemma upper_limit {q : ℝ} (l : r.a < q) (h : q ≤ r.b) (f : ℕ → ℕ) :
    Tendsto (r.track (evenCount f) q) atTop (𝓝 r.b) := by
  have b (n : ℕ) : r.track (evenCount f) q n ∈ Set.Icc q r.b := by
    induction n with
    | zero => exact ⟨le_rfl,h⟩
    | succ n ih =>
      have p := l.le.trans ih.1
      have t := (r.high_band p ih.2 (f n)).2
      exact ⟨ih.1.trans ((r.advance p ih.2).trans t.1),t.2⟩
  have step (x : ℝ) (v : x ∈ Set.Icc q r.b) : r.J x ≤ r.b :=
    (r.band (r.la.le.trans (l.le.trans v.1)) v.2 2).2
  apply shrink_on_band (r.jc.sub continuous_const).abs b
  · intro x v
    have e := l.trans_le v.1
    rw [abs_of_nonpos (sub_nonpos.mpr (step x v)),abs_of_nonpos (sub_nonpos.mpr v.2)]
    refine ⟨by linarith only [r.advance e.le v.2],?_⟩
    intro u
    linarith only [r.strict e (lt_of_le_of_ne v.2 u)]
  intro n
  have u := (r.high_band (l.le.trans (b n).1) (b n).2 (f n)).2
  rw [abs_of_nonpos (sub_nonpos.mpr (b (n+1)).2),
    abs_of_nonpos (sub_nonpos.mpr (step _ (b n)))]
  have k : r.J (r.track (evenCount f) q n) ≤ r.track (evenCount f) q (n+1) := u.1
  linarith only [k]

end Basin

def parity_basins_stmt : Prop :=
  ∀ (r : Basin) (q : ℝ) (f : ℕ → ℕ), r.L ≤ q → q ≤ r.b →
    (q < r.a → Tendsto (r.track (Basin.evenCount f) q) atTop (𝓝 r.opt)) ∧
    (q = r.a → ∀ n, r.track (Basin.evenCount f) q n = r.a) ∧
    (r.a < q → Tendsto (r.track (Basin.evenCount f) q) atTop (𝓝 r.b)) ∧
    (r.a ≤ q → ∀ n, r.c < r.track (Basin.evenCount f) q n)

theorem parity_basins : parity_basins_stmt := by
  intro r q f l h
  refine ⟨fun e => r.even_limit l e f,?_,fun e => r.upper_limit e h f,?_⟩
  · rintro rfl n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Basin.track,ih,Basin.evenCount,← Nat.mul_succ]
      exact r.turns r.turn_a.2 _
  intro k n
  apply r.ca.trans_le
  induction n with
  | zero => exact k
  | succ n ih =>
    have t := (r.walked l h (Basin.evenCount f) n).2
    exact ih.trans ((r.advance ih t).trans (r.high_band ih t (f n)).2.1)

def parity_switch_stmt : Prop :=
  ∀ (r : Basin) (q : ℝ) (n : ℕ) (f : ℕ → ℕ), r.a ≤ q → q ≤ r.b →
    let z := r.step (2*n+1) q
    (∀ i, r.track (Basin.evenCount f) z i < r.c) ∧
      Tendsto (r.track (Basin.evenCount f) z) atTop (𝓝 r.opt)

theorem parity_switch : parity_switch_stmt := by
  intro r q n f l h z
  have e : z ∈ Set.Icc r.L r.U := (r.high_band l h n).1
  have k : z < r.opt := e.2.trans_lt (r.trade.trans r.low.1)
  refine ⟨?_,r.even_limit e.1 (k.trans r.ol) f⟩
  intro i
  apply lt_of_le_of_lt _ r.low.2
  induction i with
  | zero => exact k.le
  | succ i ih =>
    have a := (r.walked e.1 (e.2.trans (r.u2.trans r.high).le) (Basin.evenCount f) i).1
    exact (r.even_low a (ih.trans_lt r.ol) (f i)).1.2.trans (max_le ih le_rfl)

lemma plus_fit {a d x y : ℝ} (d0 : 0 < d) (l : 0 < x) (h : d*y < 2) (k : x < y) :
    slopeFit a d x+x < slopeFit a d y+y := by
  obtain ⟨t,v,e⟩ := slope_value a d x y k
  have p := mul_pos d0 (l.trans v.1)
  have q := (mul_lt_mul_of_pos_left v.2 d0).trans h
  have m : -1 < (1+(a-d*t)/2)*(1+(a-d*t)/2-d*t) := by
    linarith only [sq_nonneg (1+(a-d*t)/2-d*t/2),mul_pos (sub_pos.mpr q)
      (show 0 < 2+d*t by linarith only [p])]
  linarith only [e,mul_lt_mul_of_pos_right m (sub_pos.mpr k)]

namespace Basin
variable (r : Basin)

lemma sum_low {q : ℝ} (l : r.L ≤ q) (h : q < r.opt) : r.P q+q < 2*r.opt := by
  have a := plus_fit (a:=r.opt) (d:=1) (by norm_num) (by linarith [r.lower] : 0 < q)
    (by linarith [r.low.2,r.endpt]) h
  rw [← scalar_value,← scalar_value,scalar_fixed] at a
  rw [P,r.below (h.trans r.low.2).le]
  linarith only [a]

lemma sum_mid {q : ℝ} (l : r.opt < q) (h : q ≤ r.c) : 2*r.opt < r.P q+q := by
  have a := plus_fit (a:=r.opt) (d:=1) (by norm_num)
    (by linarith [r.lower,r.space] : 0 < r.opt) (by linarith [r.endpt]) l
  rw [← scalar_value,← scalar_value,scalar_fixed] at a
  rw [P,r.below h]
  linarith only [a]

lemma sum_above {q : ℝ} (l : r.opt < q) (h : q ≤ r.b) : 2*r.opt < r.P q+q := by
  rcases le_or_gt q r.c with t|t
  · exact r.sum_mid l t
  have a := plus_fit (a:=r.R) r.disc.1
    (by linarith [r.lower,r.space,r.low.2] : 0 < r.c)
    (by linarith only [mul_le_mul_of_nonneg_left h r.disc.1.le,r.db,r.u2]) t
  rw [← r.linear_P le_rfl,← r.linear_P t.le] at a
  exact (r.sum_mid r.low.2 le_rfl).trans a

def E (r : Basin) (q : ℝ) := max |r.P q-r.opt| |r.J q-r.opt|
lemma ec : Continuous r.E :=
  (r.pc.sub continuous_const).abs.max (r.jc.sub continuous_const).abs

lemma strict_E {q : ℝ} (l : r.L ≤ q) (h : q < r.a) :
    r.E q ≤ |q-r.opt| ∧ (q ≠ r.opt → r.E q < |q-r.opt|) := by
  by_cases k : q = r.opt
  · subst q
    have e : r.P r.opt = r.opt := by rw [P,r.optimal,scalar_fixed]
    simp [E,e,r.opt_J]
  have j := (r.even_low l h 0).2.2.2 k
  have p : |r.P q-r.opt| < |q-r.opt| := by
    apply abs_lt.mpr
    rcases lt_or_gt_of_ne k with t|t
    · rw [abs_of_neg (sub_neg.mpr t)]
      constructor <;> linarith only [r.sum_low l t,(r.left_step l t).1,t]
    rw [abs_of_pos (sub_pos.mpr t)]
    have u := (h.trans r.two).le
    constructor <;> linarith only [r.sum_above t u,(r.right_step t u).1,r.target_high t]
  have a := max_lt p j
  exact ⟨a.le,fun _ => a⟩

end Basin

namespace Basin
variable (r : Basin)

lemma lower_max {q : ℝ} (l : r.L ≤ q) (h : q ≤ r.opt) : r.P q ≤ r.P r.L := by
  have a := h.trans r.low.2.le
  rw [P,P,r.below a,r.below (l.trans a)]
  exact r.down le_rfl (a.trans r.cb.le) l le_rfl (r.target_low _)

lemma odd_low {q : ℝ} (l : r.L ≤ q) (h : q < r.a) (n : ℕ) :
    r.step (2*n+1) q ≤ max q (max (r.P r.L) r.opt) ∧
    |r.step (2*n+1) q-r.opt| ≤ r.E q := by
  rcases lt_trichotomy q r.opt with s|s|s
  · have v := (r.left_band l s n).1
    have k := (r.left_step l s).1
    refine ⟨v.2.trans ((r.lower_max l s.le).trans
      ((le_max_left _ _).trans (le_max_right _ _))),?_⟩
    apply le_trans _ (le_max_left _ _)
    rw [abs_of_nonneg (sub_nonneg.mpr v.1),abs_of_pos (sub_pos.mpr k)]
    linarith only [v.2]
  · subst q
    rw [r.fixed,sub_self,abs_zero]
    exact ⟨le_max_left _ _,(abs_nonneg _).trans (le_max_left _ _)⟩
  have v := (r.mid_band s h n).1
  have k := (r.right_step s (h.trans r.two).le).2
  refine ⟨(v.2.trans (r.target_high s).le).trans (le_max_left _ _),?_⟩
  rw [abs_le]
  constructor
  · linarith only [v.1,show -(r.P q-r.opt) ≤ r.E q from
      (neg_le_abs _).trans (le_max_left _ _)]
  linarith only [v.2,k,show r.J q-r.opt ≤ r.E q from
    (le_abs_self _).trans (le_max_right _ _)]

lemma any_low {q : ℝ} (l : r.L ≤ q) (h : q < r.a) {z : ℕ} (k : 0 < z) :
    r.step z q ≤ max q (max (r.P r.L) r.opt) ∧ |r.step z q-r.opt| ≤ r.E q := by
  rcases split_count k with ⟨n,rfl⟩|⟨n,rfl⟩
  · exact r.odd_low l h n
  have t := r.even_low l h n
  exact ⟨t.1.2.trans (max_le_max le_rfl (le_max_right _ _)),
    t.2.1.trans (le_max_right _ _)⟩

lemma recovery {q : ℝ} (l : r.L ≤ q) (h : q < r.a) (p : r.P r.L < r.a)
    {f : ℕ → ℕ} (u : ∀ n, 0 < f n) : Tendsto (r.track f q) atTop (𝓝 r.opt) := by
  have a := max_lt h (max_lt p r.ol)
  have b (n : ℕ) : r.track f q n ∈ Set.Icc r.L (max q (max (r.P r.L) r.opt)) := by
    induction n with
    | zero => exact ⟨l,le_max_left _ _⟩
    | succ n ih =>
      have t := (r.any_low ih.1 (ih.2.trans_lt a) (u n)).1
      exact ⟨(r.walked l (h.trans r.two).le f (n+1)).1,
        t.trans (max_le ih.2 (le_max_right _ _))⟩
  exact shrink_on_band r.ec b (fun _ v => r.strict_E v.1 (v.2.trans_lt a))
    (fun n => (r.any_low (b n).1 ((b n).2.trans_lt a) (u n)).2)

lemma land {q : ℝ} (l : r.L ≤ q) (h : q ≤ r.b) (n : ℕ) (p : r.P r.L < r.a) :
    r.step (2*n+1) q < r.a := by
  rcases lt_or_ge q r.a with t|t
  · exact (r.odd_low l t n).1.trans_lt (max_lt t (max_lt p r.ol))
  exact (r.high_band t h n).1.2.trans_lt (r.u2.trans r.one)

end Basin

namespace Basin

def Good (r : Basin) := ∀ q ∈ Set.Icc r.L r.b, ∀ f : ℕ → ℕ, (∀ i, 0 < f i) →
    (∃ i m, f i = 2*m+1) → Tendsto (r.track f q) atTop (𝓝 r.opt)

def rebound (n : ℕ) := if n < 2 then 1 else 2

lemma back (r : Basin) : r.track rebound r.b 1 = r.L ∧
    r.track rebound r.b 2 = r.P r.L := by
  have e : r.track rebound r.b 1 = r.L := r.turn_b.1
  exact ⟨e,by rw [show 2 = 1+1 from rfl,track,e]; rfl⟩

lemma trapped (r : Basin) (p : r.a ≤ r.P r.L) (n : ℕ) :
    r.a ≤ r.track rebound r.b (n+2) := by
  induction n with
  | zero => rwa [zero_add,r.back.2]
  | succ n ih =>
    rw [Nat.succ_add,track,show rebound (n+2) = 2 by simp [rebound]]
    have t := (r.walked (r.la.trans r.two).le le_rfl rebound (n+2)).2
    exact ih.trans (r.advance ih t)

end Basin

def lasting_correction_stmt : Prop :=
  ∀ r : Basin, r.Good ↔ scalar r.opt r.L < r.a

theorem lasting_correction : lasting_correction_stmt := by
  intro r
  have x : r.P r.L = scalar r.opt r.L := by rw [Basin.P,r.below (r.space.trans r.low.2).le]
  rw [← x]
  constructor
  · intro g
    by_contra! h
    have t := g r.b ⟨(r.la.trans r.two).le,le_rfl⟩ Basin.rebound
      (by intro i; unfold Basin.rebound; split <;> norm_num) ⟨0,0,rfl⟩
    have k := ge_of_tendsto ((tendsto_add_atTop_iff_nat 2).mpr t)
      (Eventually.of_forall (fun n => r.trapped h n))
    exact r.ol.not_ge k
  intro p q l f u y
  obtain ⟨i,n,e⟩ := y
  have t := r.walked l.1 l.2 f i
  have h : r.track f q (i+1) < r.a := by
    rw [Basin.track,e]
    exact r.land t.1 t.2 n p
  apply r.tend_cut (i+1)
  exact r.recovery (r.walked l.1 l.2 f (i+1)).1 h p (fun j => u _)

def two_odd_epochs_stmt : Prop :=
  ∀ r : Basin, r.a ≤ r.P r.L → r.track Basin.rebound r.b 1 < r.c ∧
    ∀ n : ℕ, r.c < r.track Basin.rebound r.b (n+2)

theorem two_odd_epochs : two_odd_epochs_stmt := by
  intro r p
  rw [r.back.1]
  exact ⟨r.space.trans r.low.2,fun n => r.ca.trans_le (r.trapped p n)⟩

def saved : Basin := ⟨9/4,8/3,47/24,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
def lost : Basin := ⟨21/10,8/3,119/60,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
def edge : Basin := ⟨11163/5000,8/3,180943/91575,by norm_num,by norm_num,
  by norm_num,by norm_num,by norm_num⟩

def rational_control_stmt : Prop :=
  1-saved.d = 1/3 ∧ saved.R = 23/18 ∧ saved.c = 47/24 ∧
  saved.opt = 139/72 ∧ saved.v = 23/12 ∧ saved.c-saved.v = 1/24 ∧
  saved.a = 9/4 ∧ saved.b = 8/3 ∧ saved.L = 3/2 ∧
  scalar saved.opt saved.L = 30625/13824 ∧ saved.Good ∧
  scalar lost.opt lost.L = 89787/39200 ∧ lost.a < scalar lost.opt lost.L ∧ ¬lost.Good ∧
  edge.opt = 97/50 ∧ scalar edge.opt edge.L = edge.a ∧ ¬edge.Good

theorem rational_control : rational_control_stmt := by
  unfold rational_control_stmt
  simp only [lasting_correction saved,lasting_correction lost,lasting_correction edge]
  norm_num [Basin.d,Basin.R,Basin.v,Basin.opt,Basin.L,saved,lost,edge,scalar,factor]

def control_loss_stmt : Prop :=
  ∀ r : Basin, 0 < 1-r.d ∧ 1-r.d < 1 ∧
    r.v = r.R+(1-r.d)*r.v ∧ r.opt = r.R+(1-r.d)*max r.opt r.c ∧ r.opt < r.c ∧
    r.v < r.c ∧ r.c-r.v < 6-4*Real.sqrt 2 ∧
    (∀ x, x = r.target x → x = r.opt)

theorem control_loss : control_loss_stmt := by
  intro r
  refine ⟨sub_pos.mpr r.disc.2,by linarith [r.disc.1],?_,r.optimal.symm,r.low.2,r.value,?_,?_⟩
  · unfold Basin.R
    ring
  · have t := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have m := Real.sqrt_nonneg 2
    have b : r.b < 2*Real.sqrt 2 := by nlinarith [r.wide]
    have a := mul_lt_mul_of_pos_right r.two (sub_pos.mpr r.high)
    have k := mul_pos (sub_pos.mpr b) (show 0 < r.b+2*Real.sqrt 2-4 by linarith [r.high])
    unfold Basin.v
    linarith only [a,k,t,r.endpt]
  intro x h
  rcases le_or_gt x r.c with j|j
  · exact h.trans (r.below j)
  exact False.elim ((r.target_high (r.low.2.trans j)).ne h.symm)

namespace Basin
variable (r : Basin)

def root (r : Basin) (q : ℝ) (i : Bool) := if i then Real.sqrt q else Real.sqrt r.c

def model (r : Basin) (q : ℝ) : Net Bool Bool where
  z i j := if i = j then r.root q i else -1
  w := r.root q

def stored (r : Basin) (x : Net Bool Bool) := r.R+(1-r.d)*max (x.q true) (x.q false)

def fit (r : Basin) (y : ℝ) (x : Net Bool Bool) (i : Bool) :=
  x.visit unitRow 1 i (((if i then y else r.c)-x.q i)/2)

def batch (r : Basin) (x : Net Bool Bool) (l : List Bool) :=
  l.foldl (r.fit (r.stored x)) x

def train (r : Basin) (data : ℕ → List Bool) (x : Net Bool Bool) : ℕ → Net Bool Bool
  | 0 => x
  | n+1 => r.batch (train r data x n) (data n)

lemma pos_c : 0 < r.c := by linarith [r.lower,r.space,r.low.2]
lemma pos_q {q : ℝ} (a : r.L ≤ q) : 0 < q := by linarith [r.lower]
lemma root_pos {q : ℝ} (a : r.L ≤ q) (i : Bool) : 0 < r.root q i := by
  cases i
  · exact Real.sqrt_pos.mpr r.pos_c
  exact Real.sqrt_pos.mpr (r.pos_q a)

lemma feature {q : ℝ} (a : r.L ≤ q) (i j : Bool) :
    (r.model q).H i j = if i = j then r.root q i else 0 := by
  simp only [Net.H,model,relu]
  split
  · exact max_eq_left (r.root_pos a i).le
  norm_num

lemma value_rows {q : ℝ} (a : r.L ≤ q) :
    (r.model q).q true = q ∧ (r.model q).q false = r.c := by
  simp [Net.q,read,r.feature a,show (r.model q).w = r.root q from rfl,
    root,Real.mul_self_sqrt (r.pos_q a).le,Real.mul_self_sqrt r.pos_c.le]

lemma label {q : ℝ} (a : r.L ≤ q) : r.stored (r.model q) = r.target q := by
  rw [stored,(r.value_rows a).1,(r.value_rows a).2,target]

lemma idle {q : ℝ} (a : r.L ≤ q) (y : ℝ) :
    r.fit y (r.model q) false = r.model q := by
  rw [fit,(r.value_rows a).2]
  simp [Net.visit]

lemma proceed {q y : ℝ} (a : r.L ≤ q) (b : q ≤ r.b) (c : r.opt ≤ y) :
    r.fit y (r.model q) true = r.model (scalar y q) := by
  have u := Real.sqrt_pos.mpr (r.pos_q a)
  have k : Real.sqrt (scalar y q) = Real.sqrt q * factor y q := by
    rw [scalar,Real.sqrt_mul (r.pos_q a).le,Real.sqrt_sq (r.factor_pos c b).le]
  rw [fit,(r.value_rows a).1]
  unfold Net.visit
  congr 1
  · funext i j
    cases i <;> cases j <;>
      norm_num [unitRow,model,root,gate,k,u,factor]
    ring
  funext j
  rw [r.feature a]
  cases j <;> norm_num [model,root,k,factor]
  ring

end Basin

namespace Basin
variable (r : Basin)

def visits (a : ℕ → List Bool) (i : ℕ) := (a i).count true

lemma chain {q : ℝ} (l : r.L ≤ q) (h : q ≤ r.b) (a : List Bool) (n : ℕ) :
    a.foldl (r.fit (r.target q)) (r.model (r.step n q)) =
      r.model (r.step (a.count true+n) q) := by
  induction a generalizing n with
  | nil => simp
  | cons i a ih =>
    have b := r.band l h n
    cases i
    · rw [List.foldl_cons,r.idle b.1,ih]
      simp
    rw [List.foldl_cons,r.proceed b.1 b.2 (r.target_low q),← r.next,ih]
    simp [Nat.add_comm,Nat.add_left_comm]

lemma full {q : ℝ} (l : r.L ≤ q) (h : q ≤ r.b) (a : List Bool) :
    r.batch (r.model q) a = r.model (r.step (a.count true) q) := by
  rw [batch,r.label l]
  exact r.chain l h a 0

lemma samples {q : ℝ} (l : r.L ≤ q) (h : q ≤ r.b) (a : ℕ → List Bool) (n : ℕ) :
    r.train a (r.model q) n = r.model (r.track (visits a) q n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have b := r.walked l h (visits a) n
    rw [train,ih,r.full b.1 b.2,track]
    rfl

lemma root_range {q : ℝ} (a : r.L ≤ q) (b : q ≤ r.b) (i : Bool) :
    1 ≤ r.root q i ∧ r.root q i ≤ 2 := by
  have h : 1 < r.c := r.lower.trans (r.space.trans r.low.2)
  have t : 1 < q := r.lower.trans_le a
  cases i <;> simp only [root,Bool.false_eq_true,↓reduceIte]
  · have k := Real.sq_sqrt r.pos_c.le
    have l := Real.sqrt_nonneg r.c
    constructor <;> nlinarith [r.endpt]
  have k := Real.sq_sqrt (r.pos_q a).le
  have l := Real.sqrt_nonneg q
  have v : q < 4 := b.trans_lt (by nlinarith [r.wide])
  constructor <;> nlinarith

end Basin

def exact_epochs_stmt : Prop :=
  ∀ (r : Basin) (q : ℝ) (data : ℕ → List Bool), r.L ≤ q → q ≤ r.b →
    ∀ n : ℕ, let x := r.train data (r.model q) n
              let y := r.track (Basin.visits data) q n
              x = r.model y ∧ x.q true = y ∧ x.q false = r.c ∧
              ∀ a : List Bool, r.batch x a = r.model (r.step (a.count true) y)

theorem exact_epochs : exact_epochs_stmt := by
  intro r q data l h n x y
  have k := r.samples l h data n
  have t := r.walked l h (Basin.visits data) n
  have j := r.value_rows t.1
  change x = r.model y at k
  rw [k]
  exact ⟨rfl,j.1,j.2,r.full t.1 t.2⟩

def diagonal_rank_stmt : Prop :=
  ∀ (r : Basin) (q : ℝ), r.L ≤ q → q ≤ r.b →
    (∀ i j : Bool, (r.model q).H i j = if i = j then r.root q i else 0) ∧
    (∀ i j : Bool, gram (r.model q).H i j =
      if i = j then (r.root q i)^2 else 0) ∧
    rankAbove (r.root q) (1-1/100) 1

theorem diagonal_rank : diagonal_rank_stmt := by
  intro r q l h
  refine ⟨r.feature l,?_,?_⟩
  · intro i j
    cases i <;> cases j <;> simp [gram,r.feature l,sq]
  exact interval_rank _ _ _ 1 2 _ (by norm_num) (by norm_num) (r.root_range l h)
    (by norm_num)

def stable_rank_stmt : Prop :=
  ∀ (r : Basin) (q : ℝ) (data : ℕ → List Bool), r.L ≤ q → q ≤ r.b →
    ∀ n : ℕ, ∀ block : List Bool,
      let x := r.batch (r.train data (r.model q) n) block
      x.q true ∈ Set.Icc r.L r.b ∧ x.q false = r.c ∧ rankAbove x.w (1-1/100) 1 ∧
        ∀ i j : Bool, x.H i j = if i = j then x.w i else 0

theorem stable_rank : stable_rank_stmt := by
  intro r q data l h n block
  have e := exact_epochs r q data l h n
  have t := r.walked l h (Basin.visits data) n
  have b := r.band t.1 t.2 (block.count true)
  have a := diagonal_rank r _ b.1 b.2
  have j := r.value_rows b.1
  dsimp only
  rw [e.2.2.2 block,j.1,j.2]
  exact ⟨b,rfl,a.2.2,a.1⟩

def odd_even_rank_stmt : Prop :=
  ∀ n : ℕ, ¬rankAbove (saved.model (saved.step (2*n) saved.b)).w (1-13/28) 1 ∧
    rankAbove (saved.model (saved.step (2*n+1) saved.b)).w (1-13/28) 1 ∧
    rankAbove (saved.model saved.opt).w (1-13/28) 1

lemma rank_squared (x z : ℝ) (h : 0 < x) (l : 0 < z) :
    rankAbove (fun i : Bool => if i then Real.sqrt x else Real.sqrt z) (1-13/28) 1 ↔
      169*x < 225*z ∧ 169*z < 225*x := by
  have a := Real.sqrt_pos.mpr h
  have b := Real.sqrt_pos.mpr l
  rw [two_channels _ _ _ a b (by norm_num) (by norm_num)]
  have m := Real.sq_sqrt h.le
  have n := Real.sq_sqrt l.le
  constructor
  · rintro ⟨u,v⟩
    norm_num at u v
    constructor
    · linarith only [m,n,mul_pos (show 0 < 15*Real.sqrt z-13*Real.sqrt x by linarith)
        (show 0 < 15*Real.sqrt z+13*Real.sqrt x by positivity)]
    linarith only [m,n,mul_pos (show 0 < 15*Real.sqrt x-13*Real.sqrt z by linarith)
        (show 0 < 15*Real.sqrt x+13*Real.sqrt z by positivity)]
  rintro ⟨u,v⟩
  norm_num
  constructor
  · by_contra! t
    linarith only [m,n,u,mul_nonneg (show 0 ≤ 13*Real.sqrt x-15*Real.sqrt z by linarith)
      (show 0 ≤ 15*Real.sqrt z+13*Real.sqrt x by positivity)]
  by_contra! t
  linarith only [m,n,v,mul_nonneg (show 0 ≤ 13*Real.sqrt z-15*Real.sqrt x by linarith)
    (show 0 ≤ 15*Real.sqrt x+13*Real.sqrt z by positivity)]

theorem odd_even_rank : odd_even_rank_stmt := by
  intro n
  have h := (all_visits saved saved.b (saved.la.trans saved.two).le le_rfl n).2.2
  rw [h.2.1,h.2.2.2]
  have a := saved.pos_c
  have b := saved.pb
  have c : 0 < saved.L := by linarith [saved.lower]
  have d := saved.pos_q saved.space.le
  refine ⟨mt (rank_squared _ _ b a).mp ?_,(rank_squared _ _ c a).mpr ?_,
    (rank_squared _ _ d a).mpr ?_⟩
  all_goals norm_num [saved,Basin.L,Basin.opt,Basin.R,Basin.d,Basin.v]

namespace Basin
variable (r : Basin)

def choice (r : Basin) (q : ℝ) :=
  if q < r.a ∨ r.a < r.P (r.P q) then (1:ℕ) else 2
def alt (r : Basin) : ℕ → ℝ
  | 0 => r.b
  | n+1 => r.step (r.choice (alt r n)) (alt r n)
def policy (r : Basin) (n : ℕ) := r.choice (r.alt n)

lemma choices (n : ℕ) : r.policy n = 1 ∨ r.policy n = 2 := by
  unfold policy choice
  split <;> simp

lemma realize (n : ℕ) : r.track r.policy r.b n = r.alt n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [track,ih,alt,policy]

lemma alt_band (n : ℕ) : r.alt n ∈ Set.Icc r.L r.b := by
  rw [← r.realize]
  exact r.walked (r.la.trans r.two).le le_rfl _ _

lemma alt_case (n : ℕ) : r.a < r.alt n ∨ (r.alt n < r.opt ∧ r.a < r.P (r.alt n)) := by
  induction n with
  | zero => exact .inl r.two
  | succ n ih =>
    have h := (r.alt_band n).2
    rw [alt]
    rcases ih with u|⟨u,v⟩
    · by_cases k : r.a < r.P (r.P (r.alt n))
      · rw [choice,if_pos (.inr k)]
        have a := (r.p_ceiling u.le h).trans_lt (r.trade.trans r.low.1)
        exact .inr ⟨a,k⟩
      rw [choice,if_neg (not_or.mpr ⟨u.not_gt,k⟩)]
      exact .inl (u.trans_le (r.advance u.le h))
    rw [choice,if_pos (.inl (u.trans r.ol))]
    exact .inl v

lemma often_high (k : ℕ) : ∃ n ≥ k, r.a < r.alt n := by
  rcases r.alt_case k with u|⟨u,v⟩
  · exact ⟨k,le_rfl,u⟩
  refine ⟨k+1,by omega,?_⟩
  rw [alt,choice,if_pos (.inl (u.trans r.ol))]
  exact v

lemma odd_often (p : r.a < r.P r.L) (k : ℕ) : ∃ n ≥ k, r.policy n = 1 := by
  by_contra! h
  obtain ⟨i,m,w⟩ := r.often_high k
  have same : (fun j => r.policy (j+i)) = evenCount (fun _ => 0) := by
    funext j
    exact (r.choices (j+i)).resolve_left (h _ (by omega))
  have e := r.upper_limit w (r.alt_band i).2 (fun _ => 0)
  rw [← same,← r.realize] at e
  have t : Tendsto r.alt atTop (𝓝 r.b) := by
    rw [← show r.track r.policy r.b = r.alt from funext r.realize]
    exact r.tend_cut i e
  have a : r.a < r.P (r.P r.b) := by rwa [r.turn_b.1]
  have b := (r.pc.tendsto (r.P r.b)).comp ((r.pc.tendsto r.b).comp t)
  obtain ⟨n,u,v⟩ := ((eventually_ge_atTop k).and (b.eventually (lt_mem_nhds a))).exists
  exact h n u (if_pos (.inr v))

end Basin

def infinite_rebound_stmt : Prop :=
  ∀ r : Basin, r.a < r.P r.L → ∃ f : ℕ → ℕ, (∀ i, f i = 1 ∨ f i = 2) ∧
    (∀ k, ∃ n ≥ k, f n = 1) ∧ (∀ k, ∃ n ≥ k, r.c < r.track f r.b n) ∧
    ¬Tendsto (r.track f r.b) atTop (𝓝 r.opt)

theorem infinite_rebound : infinite_rebound_stmt := by
  intro r p
  refine ⟨r.policy,r.choices,r.odd_often p,?_,?_⟩
  · intro k
    obtain ⟨n,m,h⟩ := r.often_high k
    exact ⟨n,m,by rw [r.realize]; exact r.ca.trans h⟩
  intro f
  obtain ⟨k,t⟩ := eventually_atTop.1 (f.eventually (gt_mem_nhds r.ol))
  obtain ⟨n,m,h⟩ := r.often_high k
  have g : r.track r.policy r.b n < r.a := t n m
  rw [r.realize] at g
  exact (not_lt_of_ge h.le) g

def copy_bad_policy_stmt : Prop :=
  ∀ (r : Basin) (q : ℝ) (a : ℕ → List Bool) (f : ℕ → ℕ),
    r.a < q → q ≤ r.b → (∀ n, (a n).count true = 2*f n+2) →
    let x := r.train a (r.model q)
    (∀ n, (x n).q false < (x n).q true ∧ rankAbove (x n).w (1-1/100) 1) ∧
    Tendsto (fun n => (x n).q true) atTop (𝓝 r.b) ∧ r.v < r.c

theorem copy_bad_policy : copy_bad_policy_stmt := by
  intro r q a f l h counts x
  have e : Basin.visits a = Basin.evenCount f := funext counts
  have v := (r.la.trans l).le
  have u (n : ℕ) : (x n).q true = r.track (Basin.visits a) q n ∧ (x n).q false = r.c := by
    have g := exact_epochs r q a v h n
    exact ⟨g.2.1,g.2.2.1⟩
  have t (n : ℕ) : (x n).q true = r.track (Basin.evenCount f) q n := by
    rw [(u n).1,e]
  refine ⟨?_,?_,r.value⟩
  · intro n
    constructor
    · rw [(u n).2,t n]
      exact (parity_basins r q f v h).2.2.2 l.le n
    exact (stable_rank r q a v h n []).2.2.1
  rw [show (fun n => (x n).q true) = _ from funext t]
  exact r.upper_limit l h f

namespace Basin
variable (r : Basin)

def width (r : Basin) := min (r.opt-r.L) (r.c-r.opt)/2
def limit (r : Basin) := max r.c (r.target r.a)

lemma width_pos : 0 < r.width :=
  half_pos (lt_min (sub_pos.mpr r.space) (sub_pos.mpr r.low.2))
lemma margin : r.L ≤ r.opt-r.width ∧ r.opt+r.width ≤ r.c := by
  unfold width
  have l := min_le_left (r.opt-r.L) (r.c-r.opt)
  have u := min_le_right (r.opt-r.L) (r.c-r.opt)
  constructor <;> linarith [r.space,r.low.2]
lemma stop : r.c ≤ r.limit ∧ r.limit < r.a :=
  ⟨le_max_left _ _,max_lt r.ca (r.target_high r.ol)⟩

lemma near {x : ℝ} (l : r.L ≤ x) (h : |x-r.opt| ≤ r.width)
    {s : ℕ} (e : 0 < s) : |r.step s x-r.opt| ≤ r.width := by
  have t : x < r.a := by linarith only [(abs_le.mp h).2,r.margin.2,r.ca]
  exact (r.any_low l t e).2.trans ((r.strict_E l t).1.trans h)

lemma inside {q : ℝ} (h : |q-r.opt| ≤ r.width) {s : ℕ → ℕ} (e : ∀ n, 0 < s n) :
    (∀ n, |r.track s q n-r.opt| ≤ r.width) ∧ Tendsto (r.track s q) atTop (𝓝 r.opt) := by
  have t (n : ℕ) : |r.track s q n-r.opt| ≤ r.width := by
    induction n with
    | zero => exact h
    | succ n ih =>
      have b : r.L ≤ r.track s q n := by linarith only [(abs_le.mp ih).1,r.margin.1]
      exact r.near b ih (e n)
  have k (n : ℕ) : r.track s q n ∈ Set.Icc r.L r.c := by
    have a := abs_le.mp (t n)
    exact ⟨by linarith [r.margin.1],by linarith [r.margin.2]⟩
  exact ⟨t,shrink_on_band r.ec k (fun _ u => r.strict_E u.1 (u.2.trans_lt r.ca))
    (fun n => (r.any_low (k n).1 ((k n).2.trans_lt r.ca) (e n)).2)⟩

lemma gap :
    ∃ d > (0:ℝ), ∀ q ∈ Set.Icc r.L r.limit, r.width ≤ |q-r.opt| →
      r.E q+d ≤ |q-r.opt| := by
  let f := fun q : ℝ => |q-r.opt|
  let s := Set.Icc r.L r.limit ∩ {q | r.width ≤ f q}
  have c : Continuous f := by unfold f; fun_prop
  have t : IsCompact s := isCompact_Icc.inter_right (isClosed_le continuous_const c)
  have j : r.L ∈ s := by
    refine ⟨⟨le_rfl,(r.space.trans r.low.2).le.trans r.stop.1⟩,?_⟩
    change r.width ≤ |r.L-r.opt|
    rw [abs_of_neg (sub_neg.mpr r.space)]
    linarith only [r.margin.1]
  obtain ⟨x,v,m⟩ := t.exists_isMinOn ⟨_,j⟩ (c.sub r.ec).continuousOn
  have a : x ≠ r.opt := by
    intro b
    have h : r.width ≤ |x-r.opt| := v.2
    rw [b,sub_self,abs_zero] at h
    exact r.width_pos.not_ge h
  refine ⟨f x-r.E x,sub_pos.mpr
    ((r.strict_E v.1.1 (v.1.2.trans_lt r.stop.2)).2 a),?_⟩
  intro q k h
  have u : f x-r.E x ≤ |q-r.opt|-r.E q := m (show q ∈ s from ⟨k,h⟩)
  linarith only [u]

end Basin

namespace Basin
variable (r : Basin)

def evens (s : ℕ → ℕ) (k : ℕ) := ∀ i < k, ∃ n, s i = 2*n+2

lemma sequence {q : ℝ} (l : r.L ≤ q) (h : q ≤ r.limit) {s : ℕ → ℕ} {k : ℕ}
    (e : evens s k) : r.track s q k ∈ Set.Icc r.L r.limit := by
  induction k with
  | zero => exact ⟨l,h⟩
  | succ k ih =>
    obtain ⟨n,m⟩ := e k (by omega)
    have t := ih (fun i v => e i (by omega))
    have b := (r.even_low t.1 (t.2.trans_lt r.stop.2) n).1
    rw [track,m]
    exact ⟨b.1,b.2.trans (max_le t.2 (r.low.2.le.trans r.stop.1))⟩

lemma cost {d : ℝ} (p : ∀ q ∈ Set.Icc r.L r.limit, r.width ≤ |q-r.opt| →
    r.E q+d ≤ |q-r.opt|) {q : ℝ} (l : r.L ≤ q) (h : q ≤ r.limit)
    {s : ℕ → ℕ} {k : ℕ} (e : evens s k) :
    |r.track s q k-r.opt| ≤ r.width ∨
    |r.track s q k-r.opt|+k*d ≤ |q-r.opt| := by
  induction k with
  | zero => exact .inr (by simp [track])
  | succ k ih =>
    have u : evens s k := fun i v => e i (by omega)
    have b := r.sequence l h u
    obtain ⟨n,m⟩ := e k (by omega)
    have c : 0 < s k := by omega
    rw [track]
    rcases ih u with t|t
    · exact .inl (r.near b.1 t c)
    rcases le_or_gt |r.track s q k-r.opt| r.width with v|v
    · exact .inl (r.near b.1 v c)
    right
    rw [Nat.cast_succ]
    linarith only [t,p _ b v.le,(r.any_low b.1 (b.2.trans_lt r.stop.2) c).2]

def Captures (r : Basin) (k : ℕ) :=
  ∀ q ∈ Set.Icc r.L r.limit, ∀ s, evens s k → |r.track s q k-r.opt| ≤ r.width

lemma bounded : ∃ k : ℕ, 0 < k ∧ r.Captures k := by
  obtain ⟨d,a,p⟩ := r.gap
  obtain ⟨k,v⟩ := exists_nat_gt ((r.b-r.L)/d)
  rw [div_lt_iff₀ a] at v
  have u : r.L < r.b := r.la.trans r.two
  have b : 0 < (k:ℝ) := pos_of_mul_pos_left ((sub_pos.mpr u).trans v) a.le
  refine ⟨k,by exact_mod_cast b,?_⟩
  intro q l s e
  rcases r.cost p l.1 l.2 e with t|t
  · exact t
  have j : |q-r.opt| ≤ r.b-r.L := by
    rw [abs_le]
    constructor <;> linarith only [l.1,l.2,r.space,r.ol,r.stop.2,r.two]
  linarith only [v,t,j,abs_nonneg (r.track s q k-r.opt)]

lemma upper_after {q : ℝ} (l : r.opt ≤ q) (h : q ≤ r.b) {s : ℕ → ℕ}
    {k : ℕ} (e : evens s k) : r.opt ≤ r.track s q k := by
  induction k with
  | zero => exact l
  | succ k ih =>
    have t := ih (fun i v => e i (by omega))
    obtain ⟨n,m⟩ := e k (by omega)
    rw [track,m]
    rcases t.eq_or_lt with v|v
    · rw [← v,r.fixed]
    rcases lt_or_ge (r.track s q k) r.a with b|b
    · exact (r.target_low _).trans (r.mid_band v b n).2.1
    have g := (r.walked (r.space.le.trans l) h s k).2
    exact t.trans ((r.advance b g).trans (r.high_band b g n).2.1)

end Basin

namespace Basin
variable (r : Basin)

lemma odd_stop {q : ℝ} (l : r.opt ≤ q) (h : q ≤ r.b) (n : ℕ) :
    r.step (2*n+1) q ≤ r.limit := by
  rcases l.eq_or_lt with k|k
  · rw [← k,r.fixed]
    exact r.low.2.le.trans r.stop.1
  rcases lt_or_ge q r.a with v|v
  · exact (r.mid_band k v n).1.2.trans ((r.monotone v.le).trans (le_max_right _ _))
  exact (r.high_band v h n).1.2.trans (r.safer.le.trans r.stop.1)

def Window (s : ℕ → ℕ) (k : ℕ) :=
  evens s k ∧ (∃ n, s k = 2*n+1) ∧ evens (fun i => s (i+(k+1))) k

lemma reset {q : ℝ} (l : r.L ≤ q) (h : q ≤ r.b) {s : ℕ → ℕ} {k : ℕ}
    (cap : r.Captures k) (w : Window s k) : |r.track s q (2*k+1)-r.opt| ≤ r.width := by
  obtain ⟨e,⟨n,a⟩,f⟩ := w
  have b := r.walked l h s k
  have u : r.track s q (k+1) ≤ r.limit := by
    rw [track,a]
    rcases le_total q r.opt with t|t
    · have j := cap q ⟨l,t.trans (r.low.2.le.trans r.stop.1)⟩ s e
      have m := r.near b.1 j (show 0 < 2*n+1 by omega)
      linarith only [(abs_le.mp m).2,r.margin.2,r.stop.1]
    exact r.odd_stop (r.upper_after t h e) b.2 n
  rw [show 2*k+1 = k+(k+1) by omega,r.cut]
  exact cap _ ⟨(r.walked l h s (k+1)).1,u⟩ _ f

lemma remain {q : ℝ} {s : ℕ → ℕ} (e : ∀ i, 0 < s i) {k : ℕ}
    (a : |r.track s q k-r.opt| ≤ r.width) :
    (∀ i ≥ k, r.track s q i < r.c) ∧ Tendsto (r.track s q) atTop (𝓝 r.opt) := by
  have b := r.inside a (show ∀ i, 0 < s (i+k) from fun i => e _)
  refine ⟨?_,r.tend_cut k b.2⟩
  intro i h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  have v := (abs_le.mp (b.1 j)).2
  rw [add_comm,r.cut]
  have l : r.opt+r.width < r.c := by
    unfold width
    linarith only [min_le_right (r.opt-r.L) (r.c-r.opt),r.low.2]
  linarith only [l,v]

end Basin

def finite_reset_stmt : Prop :=
  ∀ r : Basin, ∃ k : ℕ, 0 < k ∧
    ∀ q ∈ Set.Icc r.L r.b, ∀ s : ℕ → ℕ, (∀ i, 0 < s i) → ∀ t : ℕ,
      Basin.Window (fun i => s (i+t)) k →
        (∀ i ≥ 2*k+1+t, r.track s q i < r.c) ∧ Tendsto (r.track s q) atTop (𝓝 r.opt)

theorem finite_reset : finite_reset_stmt := by
  intro r
  obtain ⟨k,h,a⟩ := r.bounded
  refine ⟨k,h,?_⟩
  intro q v s e t w
  apply r.remain e
  rw [r.cut]
  exact r.reset (r.walked v.1 v.2 s t).1 (r.walked v.1 v.2 s t).2 a w

/-! Conditional parity bounds allow the choice of every length to depend on the full past. -/

namespace Parity

variable {Ω : Type}

def Past (s : Ω → ℕ → ℕ) (n : ℕ) (A : Ω → Prop) :=
  ∀ x y : Ω, (∀ j < n, s x j = s y j) → (A x ↔ A y)

def matchOne (i k u : ℕ) := if i = k then (∃ m, u = 2*m+1) else (∃ m, u = 2*m+2)
def segment (s : Ω → ℕ → ℕ) (t k n : ℕ) (x : Ω) :=
  ∀ i < n, matchOne i k (s x (i+t))

lemma complete {s : Ω → ℕ → ℕ} {t k : ℕ} {x : Ω} (h : segment s t k (2*k+1) x) :
    Basin.Window (fun i => s x (i+t)) k := by
  refine ⟨?_,?_,?_⟩
  · intro i v
    simpa [matchOne,v.ne] using h i (by omega)
  · simpa [matchOne] using h k (by omega)
  intro i v
  simpa [matchOne,show i+(k+1) ≠ k by omega] using h (i+(k+1)) (by omega)

lemma past_segment {s : Ω → ℕ → ℕ} {t : ℕ} {A : Ω → Prop} (p : Past s t A) (n k : ℕ) :
    Past s (n+t) (fun x => A x ∧ segment s t k n x) := by
  intro x y e
  dsimp only
  rw [p x y (fun j h => e j (by omega))]
  have a : segment s t k n x ↔ segment s t k n y := by
    constructor
    · intro q i h
      rw [← e (i+t) (by omega)]
      exact q i h
    intro q i h
    rw [e (i+t) (by omega)]
    exact q i h
  rw [a]

variable [Fintype Ω]

def mass (w : Ω → ℝ) (A : Ω → Prop) := ∑ x, if A x then w x else 0

def pairedChance (w : Ω → ℝ) (s : Ω → ℕ → ℕ) (H : ℕ) (p : ℝ) :=
  ∀ j < H, ∀ A, Past s j A → ∀ i k, p*mass w A ≤
    mass w (fun x => A x ∧ matchOne i k (s x j))

lemma chance_block {s : Ω → ℕ → ℕ} {H : ℕ} {p : ℝ} {w : Ω → ℝ}
    (b : pairedChance w s H p) (hp : 0 ≤ p)
    {A : Ω → Prop} {t : ℕ} (g : Past s t A) (k n : ℕ) (h : n+t ≤ H) :
    p^n * mass w A ≤ mass w (fun x => A x ∧ segment s t k n x) := by
  induction n with
  | zero => simp [segment]
  | succ n ih =>
    have z := b (n+t) (by omega) _ (past_segment g n k) n k
    have u : (fun x => A x ∧ segment s t k (n+1) x) =
        (fun x => (A x ∧ segment s t k n x) ∧ matchOne n k (s x (n+t))) := by
      funext x
      apply propext
      simp only [segment,Nat.forall_lt_succ_right,and_assoc]
    rw [u,pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (by omega)) hp).trans z

end Parity

namespace Parity

variable {Ω : Type}

def outside (r : Basin) (q : ℝ) (s : Ω → ℕ → ℕ) (t : ℕ) (x : Ω) :=
  r.width < |r.track (s x) q t-r.opt|

lemma past_outside (r : Basin) (q : ℝ) (s : Ω → ℕ → ℕ) (t : ℕ) :
    Past s t (outside r q s t) := by
  intro x y h
  have e : r.track (s x) q t = r.track (s y) q t := by
    induction t with
    | zero => rfl
    | succ k ih =>
      rw [Basin.track,Basin.track,h k (by omega),ih (fun j a => h j (by omega))]
  rw [outside,outside,e]

lemma miss {r : Basin} {q : ℝ} {s : Ω → ℕ → ℕ} {t k : ℕ} {x : Ω}
    (a : r.Captures k) (v : q ∈ Set.Icc r.L r.b) (e : ∀ i, 0 < s x i)
    (u : outside r q s (2*k+1+t) x) :
    outside r q s t x ∧ ¬segment s t k (2*k+1) x := by
  unfold outside at u
  rw [r.cut] at u
  constructor
  · by_contra h
    unfold outside at h
    exact u.not_ge ((r.inside (not_lt.mp h) (show ∀ i, 0 < s x (i+t)
      from fun i => e _)).1 (2*k+1))
  intro b
  have t' := r.walked v.1 v.2 (s x) t
  exact u.not_ge (r.reset t'.1 t'.2 a (complete b))

variable [Fintype Ω]

lemma loss_split {w : Ω → ℝ} {A B C : Ω → Prop} (l : ∀ x, 0 ≤ w x)
    (m : ∀ x, C x → A x ∧ ¬B x) :
    mass w C + mass w (fun x => A x ∧ B x) ≤ mass w A := by
  unfold mass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases h : C x
  · simp [h,(m x h).1,(m x h).2]
  by_cases a : A x
  · by_cases b : B x <;> simp [a,b,h,l x]
  simp [a,h]

lemma failing {r : Basin} {q p : ℝ} {k H : ℕ} {s : Ω → ℕ → ℕ} {w : Ω → ℝ}
    (a : r.Captures k) (v : q ∈ Set.Icc r.L r.b) (g : ∀ x i, 0 < s x i)
    (l : ∀ x, 0 ≤ w x) (b : pairedChance w s H p) (hp : 0 ≤ p)
    (t : ℕ) (h : 2*k+1+t ≤ H) :
    mass w (outside r q s (2*k+1+t)) ≤ (1-p^(2*k+1))*mass w (outside r q s t) := by
  have u := chance_block b hp (past_outside r q s t) k (2*k+1) h
  have z := loss_split (A:=outside r q s t) (B:=segment s t k (2*k+1))
    (C:=outside r q s (2*k+1+t)) l (fun x => miss a v (g x))
  linarith only [u,z]

end Parity

def geometric_recovery_stmt : Prop :=
  ∀ r : Basin, ∃ k : ℕ, 0 < k ∧ ∀ (Ω : Type) [Fintype Ω] (w : Ω → ℝ)
    (s : Ω → ℕ → ℕ) (p q : ℝ) (b : ℕ), (∀ x, 0 ≤ w x) → ∑ x, w x = 1 →
      (∀ x i, 0 < s x i) → 0 < p → p ≤ 1 → q ∈ Set.Icc r.L r.b →
      Parity.pairedChance w s (b*(2*k+1)) p →
      Parity.mass w (Parity.outside r q s (b*(2*k+1))) ≤ (1-p^(2*k+1))^b

theorem geometric_recovery : geometric_recovery_stmt := by
  intro r
  obtain ⟨k,h,a⟩ := r.bounded
  refine ⟨k,h,?_⟩
  intro Ω _ w s p q b l u g hp ep v f
  have z : 0 ≤ 1-p^(2*k+1) := sub_nonneg.mpr (pow_le_one₀ hp.le ep)
  have t (j : ℕ) (m : j ≤ b) : Parity.mass w (Parity.outside r q s (j*(2*k+1))) ≤
      (1-p^(2*k+1))^j := by
    induction j with
    | zero =>
      rw [pow_zero,← u,Parity.mass]
      apply sum_le_sum
      intro x _
      split
      · exact le_rfl
      exact l x
    | succ j ih =>
      have y := Nat.mul_le_mul_right (2*k+1) m
      rw [Nat.succ_mul,add_comm] at y
      rw [Nat.succ_mul,add_comm,pow_succ']
      exact (Parity.failing a v g l f hp.le _ y).trans
        (mul_le_mul_of_nonneg_left (ih (by omega)) z)
  exact t b le_rfl

namespace Parity

def toss {H : ℕ} (x : Fin H → Bool) (i : ℕ) :=
  if h : i < H then if x ⟨i,h⟩ then (1:ℕ) else 2 else 1

def invert {H : ℕ} (j : Fin H) : Equiv.Perm (Fin H → Bool) where
  toFun x i := if i = j then !(x i) else x i
  invFun x i := if i = j then !(x i) else x i
  left_inv x := by funext i; by_cases h : i = j <;> simp [h]
  right_inv x := by funext i; by_cases h : i = j <;> simp [h]

lemma swap_bit {H : ℕ} {j : ℕ} (h : j < H) {A : (Fin H → Bool) → Prop}
    (g : Past toss j A) (x : Fin H → Bool) (i k : ℕ) :
    let y := invert ⟨j,h⟩ x
    (A y ↔ A x) ∧ (matchOne i k (toss y j) ↔ ¬matchOne i k (toss x j)) := by
  intro y
  constructor
  · apply g
    intro a v
    have u := v.trans h
    have p : (⟨a,u⟩ : Fin H) ≠ ⟨j,h⟩ := fun b => v.ne (congrArg Fin.val b)
    simp [y,toss,u,invert,p]
  simp only [y,toss,dif_pos h,invert,Equiv.coe_fn_mk,if_true]
  cases e : x ⟨j,h⟩ <;> by_cases b : i = k <;> simp [matchOne,b]

end Parity

def fair_coins_stmt : Prop :=
  ∀ H : ℕ, ∃ w : (Fin H → Bool) → ℝ, (∀ x, 0 ≤ w x) ∧ ∑ x, w x = 1 ∧
    (∀ x : Fin H → Bool, ∀ i, 0 < Parity.toss x i) ∧
    Parity.pairedChance w Parity.toss H (1/2)

theorem fair_coins : fair_coins_stmt := by
  intro H
  let Ω := Fin H → Bool
  let w := fun _ : Ω => (Fintype.card Ω : ℝ)⁻¹
  have l : 0 < (Fintype.card Ω : ℝ) := by
    exact_mod_cast (show 0 < Fintype.card (Fin H → Bool) by simp)
  refine ⟨w,fun _ => (inv_pos.mpr l).le,?_,?_,?_⟩
  · simp only [w,sum_const,card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ l.ne'
  · intro x i
    unfold Parity.toss
    split
    · split <;> norm_num
    norm_num
  intro j hj A g i k
  let B := fun x : Ω => A x ∧ Parity.matchOne i k (Parity.toss x j)
  let σ := Parity.invert ⟨j,hj⟩
  let f := fun x : Ω => @ite ℝ (B x) (Classical.propDecidable _) (w x) 0
  have eq : 2*Parity.mass w B = Parity.mass w A := by
    change 2*(∑ x : Ω, f x) = _
    rw [two_mul,← Equiv.sum_comp σ f]
    have d : (∑ x, f (σ x)) = ∑ x, f x := Equiv.sum_comp σ f
    conv_lhs => rhs; rw [d]
    rw [← sum_add_distrib,Parity.mass]
    apply sum_congr rfl
    intro x _
    have u := Parity.swap_bit hj g x i k
    dsimp [f,B,σ,w]
    rw [u.1,u.2]
    by_cases h : Parity.matchOne i k (Parity.toss x j) <;> simp [h]
  change 1/2*Parity.mass w A ≤ Parity.mass w B
  linarith only [eq]

lemma cycle_deriv {x z a b : ℝ} {f y : ℝ → ℝ} {q : ℝ}
    (u : HasDerivAt f a q) (v : HasDerivAt y b q)
    (e : f q = x) (j : y q = x+z-2) (s : x*z = 4) :
    HasDerivAt (fun t => scalar (y t) (f t)) ((z^2/4-2)*a+2*b) q := by
  convert u.fun_mul ((((v.sub u).div_const 2).const_add 1).pow 2) using 1
  simp only [Pi.pow_apply,Pi.sub_apply,e,j]
  linarith only [congrArg (fun r => r*a) s,congrArg (fun r => r*b) s]

namespace Basin
variable (r : Basin)

lemma dy {x : ℝ} (t : r.c < x) : HasDerivAt r.target (1-r.d) x := by
  have z := ((hasDerivAt_id' x).const_mul (1-r.d)).const_add r.R
  rw [mul_one] at z
  apply z.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds t] with u h
  exact r.above (le_of_lt h)

def wheel (x z : ℝ) := (z^2/4-2)*(x^2/4-2)
def shift (r : Basin) (z : ℝ) := (1-r.d)/(1-z^2/4)
def mult (r : Basin) (x z : ℝ) (n : ℕ) :=
  wheel x z ^ n + (1-wheel x z ^ n)*r.shift z

lemma wheel_formula {x z : ℝ} (a : x*z = 4) : wheel x z = 1-(x-z)^2/2 := by
  unfold wheel
  linarith only [a,congrArg (fun t => t^2) a]

lemma wheel_range {x z : ℝ} (a : x*z = 4) (l : 2 < x) (h : x^2 < 8)
    (p : 0 < z) (b : z < 2) : 0 < wheel x z ∧ wheel x z < 1 := by
  constructor
  · exact mul_pos_of_neg_of_neg (by nlinarith only [p,b]) (by linarith)
  rw [wheel_formula a]
  linarith only [sq_pos_of_pos (sub_pos.mpr (b.trans l))]

lemma increment {x z : ℝ} (a : x*z = 4) (p : 0 < z) (b : z < 2) (n : ℕ) :
    (x^2/4-2)*((z^2/4-2)*r.mult x z n+2*(1-r.d))+2*(1-r.d) =
    r.mult x z (n+1) := by
  have k : 0 < 1-z^2/4 := by nlinarith
  have u : (1-wheel x z)*r.shift z = (x^2/2-2)*(1-r.d) := by
    rw [shift,← mul_div_assoc,div_eq_iff k.ne',wheel_formula a]
    have t : (1-(1-(x-z)^2/2)) = (x^2/2-2)*(1-z^2/4) := by
      linarith only [a,congrArg (fun v => v^2) a]
    rw [t]; ring
  have key : r.mult x z (n+1) = wheel x z*r.mult x z n+(1-wheel x z)*r.shift z := by
    unfold mult
    rw [pow_succ]
    ring
  rw [key,u]
  unfold wheel
  ring

end Basin

namespace Basin
variable (r : Basin)

lemma differentiate {x z : ℝ} (l : r.c < x) (p : 0 < z) (b : z < 2)
    (a : x*z = 4) (t : r.target x = x+z-2) (n : ℕ) :
    HasDerivAt (r.step (2*n)) (r.mult x z n) x := by
  have o : r.P x = z := by rw [P,t,(scalar_swap _ _ a).1]
  have e : r.J x = x := by rw [J,o,t,(scalar_swap _ _ a).2]
  have u := r.dy l
  induction n with
  | zero =>
    have k : r.mult x z 0 = 1 := by simp [mult]
    rw [k]
    exact hasDerivAt_id' _
  | succ n ih =>
    have m := r.turns e n
    have g := cycle_deriv ih u m t a
    have d : (fun q => scalar (r.target q) (r.step (2*n) q)) x = z := by
      dsimp
      rw [m]
      exact o
    have j := cycle_deriv g u d (show r.target x = z+x-2 by rw [t,add_comm x]) (by rwa [mul_comm])
    rw [Nat.mul_succ,← r.increment a p b n]
    have k : r.step (2*n+2) =
        fun q => scalar (r.target q) (scalar (r.target q) (r.step (2*n) q)) := by
      funext q
      rw [show 2*n+2 = 2*n+1+1 by omega,r.next,r.next]
    rw [k]
    exact j

lemma rate_low : 1 < r.shift r.U := by
  have t : 0 < r.U := by linarith [r.lower,r.order]
  have k : 0 < 1-r.U^2/4 := by nlinarith [r.u2]
  rw [shift,lt_div_iff₀ k]
  have e : r.a*r.U^2 = 4*r.U := by rw [sq,← mul_assoc,r.ua]
  apply lt_of_mul_lt_mul_left _ r.pa.le
  linarith only [r.da,r.order,e]

lemma rate_high : 0 < r.shift r.L ∧ r.shift r.L < 1 := by
  have t := r.order.trans r.u2
  have k : 0 < 1-r.L^2/4 := by nlinarith [r.lower]
  refine ⟨div_pos (sub_pos.mpr r.disc.2) k,?_⟩
  rw [shift,div_lt_iff₀ k]
  have e : r.b*r.L^2 = 4*r.L := by rw [sq,← mul_assoc,r.lb]
  apply lt_of_mul_lt_mul_left _ r.pb.le
  linarith only [r.db,r.order,e]

end Basin

def closed_loop_derivatives_stmt : Prop :=
  ∀ (r : Basin) (n : ℕ), 0 < n →
    HasDerivAt (r.step (2*n)) (r.mult r.a r.U n) r.a ∧
    HasDerivAt (r.step (2*n)) (r.mult r.b r.L n) r.b ∧
    1 < r.mult r.a r.U n ∧ 0 < r.mult r.b r.L n ∧ r.mult r.b r.L n < 1

theorem closed_loop_derivatives : closed_loop_derivatives_stmt := by
  intro r n hn
  have l : 0 < r.L := by linarith [r.lower]
  have u := l.trans r.order
  have e := r.order.trans r.u2
  have h : r.a^2 < 8 := by nlinarith [r.one,r.two,r.wide]
  have a := Basin.wheel_range r.ua r.one h u r.u2
  have b := Basin.wheel_range r.lb r.high r.wide l e
  have s := pow_lt_one₀ a.1.le a.2 hn.ne'
  have t := pow_lt_one₀ b.1.le b.2 hn.ne'
  refine ⟨r.differentiate r.ca u r.u2 r.ua r.first n,
    r.differentiate r.cb l e r.lb r.last n,?_,?_,?_⟩
  · unfold Basin.mult
    linarith only [mul_pos (sub_pos.mpr s) (sub_pos.mpr r.rate_low)]
  · exact add_pos (pow_pos b.1 n) (mul_pos (sub_pos.mpr t) r.rate_high.1)
  unfold Basin.mult
  linarith only [mul_pos (sub_pos.mpr t) (sub_pos.mpr r.rate_high.2)]

def transverse (y : ℝ) (x : Pair) :=
  (1-((y-x.q)/2)^2)*(1-((y-(x.step (1/2) y).q)/2)^2)

def imbalance_feedback_stmt : Prop :=
  ∀ (y : ℝ) (x : Pair),
    ((x.step (1/2) y).step (1/2) y).d = transverse y x * x.d

theorem imbalance_feedback : imbalance_feedback_stmt := by
  intro y x
  have h (z : Pair) : (z.step (1/2) y).d = z.d*(1-((y-z.q)/2)^2) := by
    rw [Pair.step,(exact_updates _ _).1]
    ring
  rw [h,h,transverse]
  ring

def attractor_feedback_stmt : Prop :=
  ∀ (r : Basin), let x := paired (Real.sqrt r.b)
    let y := r.target r.b
    (x.step (1/2) y).step (1/2) y = x ∧
    transverse y x = (1-(r.L-2)^2/4)*(1-(r.b-2)^2/4) ∧
    0 < transverse y x ∧ transverse y x < 1

theorem attractor_feedback : attractor_feedback_stmt := by
  intro r x y
  have k := Real.sq_sqrt r.pb.le
  have a : x.step (1/2) y = paired (Real.sqrt r.b*factor y r.b) := by
    unfold x
    rw [(paired_sgd _ _).1,k]
  have z : x.q = r.b := Real.mul_self_sqrt r.pb.le
  have b : (x.step (1/2) y).q = r.L := by
    unfold x
    rw [(paired_sgd _ _).2,k]
    exact r.turn_b.1
  have h : y = r.b+r.L-2 := r.last
  have u : (Real.sqrt r.b*factor y r.b)^2 = r.L := by
    rw [mul_pow,k]
    exact r.turn_b.1
  have t : transverse y x = (1-(r.L-2)^2/4)*(1-(r.b-2)^2/4) := by
    rw [transverse,b,z,h]
    ring
  refine ⟨?_,t,?_,?_⟩
  · rw [a,(paired_sgd _ _).1,u,h]
    unfold x
    congr 1
    unfold factor
    linarith only [congrArg (fun c => Real.sqrt r.b*c) r.lb]
  · rw [t]
    have v : 1 < r.L := r.lower
    have w := r.order.trans r.u2
    exact mul_pos (by nlinarith) (by nlinarith [r.wide,r.high])
  rw [t]
  have a1 : 0 < 1-(r.b-2)^2/4 := by nlinarith [r.wide,r.high]
  exact lt_of_le_of_lt (mul_le_of_le_one_left a1.le (by nlinarith [sq_nonneg (r.L-2)]))
    (by linarith only [sq_pos_of_pos (sub_pos.mpr r.high)])

def measured_feedback_stmt : Prop :=
  HasDerivAt saved.J (1381/1296) saved.a ∧ HasDerivAt saved.J (181/216) saved.b

theorem measured_feedback : measured_feedback_stmt := by
  have e := closed_loop_derivatives saved 1 (by decide)
  have a : saved.mult saved.a saved.U 1 = 1381/1296 := by
    norm_num [saved,Basin.mult,Basin.wheel,Basin.U,Basin.shift,Basin.d]
  have b : saved.mult saved.b saved.L 1 = 181/216 := by
    norm_num [saved,Basin.mult,Basin.wheel,Basin.L,Basin.shift,Basin.d]
  rw [a,b] at e
  exact ⟨e.1,e.2.1⟩

def worst_loss_stmt : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r : Basin,
    6-4*Real.sqrt 2-ε < r.c-r.v ∧ r.c-r.v < 6-4*Real.sqrt 2 ∧
    ∀ (q : ℝ) (data : ℕ → List Bool) (f : ℕ → ℕ),
      r.a < q → q ≤ r.b → (∀ n, (data n).count true = 2*f n+2) →
        ∀ n, let x := r.train data (r.model q) n
             x.q false < x.q true ∧ rankAbove x.w (1-1/100) 1

theorem worst_loss : worst_loss_stmt := by
  intro ε e
  let h := min (ε/10) (1/50)
  have p : 0 < h := lt_min (by linarith) (by norm_num)
  have u : h ≤ 1/50 := min_le_right _ _
  have s := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have m := Real.sqrt_nonneg 2
  have j : 7/5 < Real.sqrt 2 := by nlinarith
  have k : Real.sqrt 2 < 2 := by nlinarith
  let a := 2*Real.sqrt 2-2*h
  let b := 2*Real.sqrt 2-h
  let c := 2-h
  have l : 27/10 < a := by unfold a; linarith
  have x : a < b := by unfold a b; linarith
  have y : b^2 < 8 := by
    have v : b < 2*Real.sqrt 2 := by unfold b; linarith
    nlinarith
  have z : a+b-a*b/2 < c := by
    unfold c
    linarith only [mul_pos (sub_pos.mpr l)
        (sub_pos.mpr (l.trans x)),l,x,u]
  let r : Basin := ⟨a,b,c,by linarith,x,y,z,by unfold c; linarith⟩
  refine ⟨r,?_,(control_loss r).2.2.2.2.2.2.1,?_⟩
  · change 6-4*Real.sqrt 2-ε < c-(a+b-a*b/2)
    unfold a b c
    linarith only [s,sq_nonneg h,p,show h ≤ ε/10 from min_le_left _ _,
      mul_lt_mul_of_pos_right k p]
  intro q data f lo hi cnt
  exact (copy_bad_policy r q data f lo hi cnt).1

def online_repair_stmt : Prop :=
  ∀ r : Basin, ∃ k > 0, ∀ q ∈ Set.Icc r.L r.b, ∀ data : ℕ → List Bool,
    (∀ i, 0 < (data i).count true) → ∀ t : ℕ,
    Basin.Window (fun i => (data (i+t)).count true) k →
    let x := r.train data (r.model q)
    (∀ n ≥ 2*k+1+t, (x n).q true < (x n).q false) ∧
    (∀ n, rankAbove (x n).w (1-1/100) 1) ∧
    Tendsto (fun n => (x n).q true) atTop (𝓝 r.opt) ∧
    Tendsto (fun n => (x n).q false) atTop (𝓝 r.c)

theorem online_repair : online_repair_stmt := by
  intro r
  obtain ⟨k,u,a⟩ := finite_reset r
  refine ⟨k,u,?_⟩
  intro q v data pos t w x
  have z := a q v (Basin.visits data) pos t w
  have row (n : ℕ) : (x n).q true = r.track (Basin.visits data) q n ∧ (x n).q false = r.c := by
    have m := exact_epochs r q data v.1 v.2 n
    exact ⟨m.2.1,m.2.2.1⟩
  refine ⟨?_,fun n => (stable_rank r q data v.1 v.2 n []).2.2.1,?_,?_⟩
  · intro n e
    rw [(row n).1,(row n).2]
    exact z.1 n e
  · simp only [fun n => (row n).1]
    exact z.2
  simp only [fun n => (row n).2]
  exact tendsto_const_nhds

end

end Replay

-- Public statement comparisons and dependency reports.
example : Replay.relu_control_stmt := Replay.relu_control
#print axioms Replay.relu_control
example : Replay.exact_preact_stmt := Replay.exact_preact
#print axioms Replay.exact_preact
example : Replay.exact_response_stmt := Replay.exact_response
#print axioms Replay.exact_response
example : Replay.spectral_replacement_stmt := Replay.spectral_replacement
#print axioms Replay.spectral_replacement
example : Replay.exact_backprop_stmt := Replay.exact_backprop
#print axioms Replay.exact_backprop
example : Replay.exact_updates_stmt := Replay.exact_updates
#print axioms Replay.exact_updates
example : Replay.live_update_stmt := Replay.live_update
#print axioms Replay.live_update
example : Replay.size_invariant_stmt := Replay.size_invariant
#print axioms Replay.size_invariant
example : Replay.gain_prediction_stmt := Replay.gain_prediction
#print axioms Replay.gain_prediction
example : Replay.scale_limits_stmt := Replay.scale_limits
#print axioms Replay.scale_limits
example : Replay.correction_term_stmt := Replay.correction_term
#print axioms Replay.correction_term
example : Replay.one_step_control_stmt := Replay.one_step_control
#print axioms Replay.one_step_control
example : Replay.noisy_invariant_stmt := Replay.noisy_invariant
#print axioms Replay.noisy_invariant
example : Replay.fourth_power_stmt := Replay.fourth_power
#print axioms Replay.fourth_power
example : Replay.positive_restore_stmt := Replay.positive_restore
#print axioms Replay.positive_restore
example : Replay.exact_activation_stmt := Replay.exact_activation
#print axioms Replay.exact_activation
example : Replay.normalization_stmt := Replay.normalization
#print axioms Replay.normalization
example : Replay.activation_interval_stmt := Replay.activation_interval
#print axioms Replay.activation_interval
example : Replay.sharp_amplitude_stmt := Replay.sharp_amplitude
#print axioms Replay.sharp_amplitude
example : Replay.prefix_test_stmt := Replay.prefix_test
#print axioms Replay.prefix_test
example : Replay.interval_rank_stmt := Replay.interval_rank
#print axioms Replay.interval_rank
example : Replay.sharp_box_stmt := Replay.sharp_box
#print axioms Replay.sharp_box
example : Replay.rank_threshold_stmt := Replay.rank_threshold
#print axioms Replay.rank_threshold
example : Replay.two_channels_stmt := Replay.two_channels
#print axioms Replay.two_channels
example : Replay.equal_initial_different_rank_stmt := Replay.equal_initial_different_rank
#print axioms Replay.equal_initial_different_rank
example : Replay.hyperbola_contraction_stmt := Replay.hyperbola_contraction
#print axioms Replay.hyperbola_contraction
example : Replay.cross_interval_stmt := Replay.cross_interval
#print axioms Replay.cross_interval
example : Replay.double_draw_stmt := Replay.double_draw
#print axioms Replay.double_draw
example : Replay.parameter_target_stmt := Replay.parameter_target
#print axioms Replay.parameter_target
example : Replay.polyak_interactions_stmt := Replay.polyak_interactions
#print axioms Replay.polyak_interactions
example : Replay.lag_step_stmt := Replay.lag_step
#print axioms Replay.lag_step
example : Replay.initial_pairing_stmt := Replay.initial_pairing
#print axioms Replay.initial_pairing
example : Replay.propagated_pairing_stmt := Replay.propagated_pairing
#print axioms Replay.propagated_pairing
example : Replay.box_mix_stmt := Replay.box_mix
#print axioms Replay.box_mix
example : Replay.exposure_stmt := Replay.exposure
#print axioms Replay.exposure
example : Replay.fit_error_stmt := Replay.fit_error
#print axioms Replay.fit_error
example : Replay.normalized_convergence_stmt := Replay.normalized_convergence
#print axioms Replay.normalized_convergence
example : Replay.guaranteed_rank_stmt := Replay.guaranteed_rank
#print axioms Replay.guaranteed_rank
example : Replay.choose_rate_stmt := Replay.choose_rate
#print axioms Replay.choose_rate
example : Replay.rate_feasible_stmt := Replay.rate_feasible
#print axioms Replay.rate_feasible
example : Replay.realizable_fit_stmt := Replay.realizable_fit
#print axioms Replay.realizable_fit
example : Replay.actual_replay_stmt := Replay.actual_replay
#print axioms Replay.actual_replay
example : Replay.bellman_contraction_stmt := Replay.bellman_contraction
#print axioms Replay.bellman_contraction
example : Replay.value_box_stmt := Replay.value_box
#print axioms Replay.value_box
example : Replay.kernel_ratio_stmt := Replay.kernel_ratio
#print axioms Replay.kernel_ratio
example : Replay.swap_parity_stmt := Replay.swap_parity
#print axioms Replay.swap_parity
example : Replay.nonnormal_stmt := Replay.nonnormal
#print axioms Replay.nonnormal
example : Replay.flow_invariants_stmt := Replay.flow_invariants
#print axioms Replay.flow_invariants
example : Replay.flow_crossratio_stmt := Replay.flow_crossratio
#print axioms Replay.flow_crossratio
example : Replay.toll_scale_stmt := Replay.toll_scale
#print axioms Replay.toll_scale
example : Replay.log_drift_stmt := Replay.log_drift
#print axioms Replay.log_drift
example : Replay.toll_error_stmt := Replay.toll_error
#print axioms Replay.toll_error
example : Replay.log_updates_stmt := Replay.log_updates
#print axioms Replay.log_updates
example : Replay.cold_direction_stmt := Replay.cold_direction
#print axioms Replay.cold_direction
example : Replay.log_sandwich_stmt := Replay.log_sandwich
#print axioms Replay.log_sandwich
example : Replay.centered_sums_stmt := Replay.centered_sums
#print axioms Replay.centered_sums
example : Replay.excursion_stmt := Replay.excursion
#print axioms Replay.excursion
example : Replay.noisy_envelope_stmt := Replay.noisy_envelope
#print axioms Replay.noisy_envelope
example : Replay.pathwise_vanishing_stmt := Replay.pathwise_vanishing
#print axioms Replay.pathwise_vanishing
example : Replay.weighted_error_stmt := Replay.weighted_error
#print axioms Replay.weighted_error
example : Replay.pathwise_toll_stmt := Replay.pathwise_toll
#print axioms Replay.pathwise_toll
example : Replay.noise_rates_stmt := Replay.noise_rates
#print axioms Replay.noise_rates
example : Replay.persistent_rank_loss_stmt := Replay.persistent_rank_loss
#print axioms Replay.persistent_rank_loss
example : Replay.repair_identity_stmt := Replay.repair_identity
#print axioms Replay.repair_identity
example : Replay.repair_account_stmt := Replay.repair_account
#print axioms Replay.repair_account
example : Replay.rank_imbalance_stmt := Replay.rank_imbalance
#print axioms Replay.rank_imbalance
example : Replay.unavoidable_cost_stmt := Replay.unavoidable_cost
#print axioms Replay.unavoidable_cost
example : Replay.noisy_jump_stmt := Replay.noisy_jump
#print axioms Replay.noisy_jump
example : Replay.fixed_step_obstruction_stmt := Replay.fixed_step_obstruction
#print axioms Replay.fixed_step_obstruction
example : Replay.restored_cost_stmt := Replay.restored_cost
#print axioms Replay.restored_cost
example : Replay.post_gain_stmt := Replay.post_gain
#print axioms Replay.post_gain
example : Replay.post_window_stmt := Replay.post_window
#print axioms Replay.post_window
example : Replay.eventual_switch_stmt := Replay.eventual_switch
#print axioms Replay.eventual_switch
example : Replay.uniform_delay_stmt := Replay.uniform_delay
#print axioms Replay.uniform_delay
example : Replay.plus_clock_stmt := Replay.plus_clock
#print axioms Replay.plus_clock
example : Replay.delay_curve_stmt := Replay.delay_curve
#print axioms Replay.delay_curve
example : Replay.inverse_recursion_stmt := Replay.inverse_recursion
#print axioms Replay.inverse_recursion
example : Replay.inverse_constants_stmt := Replay.inverse_constants
#print axioms Replay.inverse_constants
example : Replay.inverse_bracket_stmt := Replay.inverse_bracket
#print axioms Replay.inverse_bracket
example : Replay.nonlinear_ratio_stmt := Replay.nonlinear_ratio
#print axioms Replay.nonlinear_ratio
example : Replay.walk_max_stmt := Replay.walk_max
#print axioms Replay.walk_max
example : Replay.peak_sum_stmt := Replay.peak_sum
#print axioms Replay.peak_sum
example : Replay.reflected_walk_stmt := Replay.reflected_walk
#print axioms Replay.reflected_walk
example : Replay.reflected_delay_stmt := Replay.reflected_delay
#print axioms Replay.reflected_delay
example : Replay.sign_separation_stmt := Replay.sign_separation
#print axioms Replay.sign_separation
example : Replay.opposed_loss_stmt := Replay.opposed_loss
#print axioms Replay.opposed_loss
example : Replay.block_gain_stmt := Replay.block_gain
#print axioms Replay.block_gain
example : Replay.dense_windows_stmt := Replay.dense_windows
#print axioms Replay.dense_windows
example : Replay.linear_imbalance_stmt := Replay.linear_imbalance
#print axioms Replay.linear_imbalance
example : Replay.sign_growth_stmt := Replay.sign_growth
#print axioms Replay.sign_growth
example : Replay.suppress_stmt := Replay.suppress
#print axioms Replay.suppress
example : Replay.balanced_signs_stmt := Replay.balanced_signs
#print axioms Replay.balanced_signs
example : Replay.summable_imbalance_stmt := Replay.summable_imbalance
#print axioms Replay.summable_imbalance
example : Replay.drawdown_exponent_stmt := Replay.drawdown_exponent
#print axioms Replay.drawdown_exponent
example : Replay.phase_transition_stmt := Replay.phase_transition
#print axioms Replay.phase_transition
example : Replay.scaled_sgd_stmt := Replay.scaled_sgd
#print axioms Replay.scaled_sgd
example : Replay.close_gram_stmt := Replay.close_gram
#print axioms Replay.close_gram
example : Replay.shared_response_stmt := Replay.shared_response
#print axioms Replay.shared_response
example : Replay.row_contraction_stmt := Replay.row_contraction
#print axioms Replay.row_contraction
example : Replay.total_descent_stmt := Replay.total_descent
#print axioms Replay.total_descent
example : Replay.shared_epoch_stmt := Replay.shared_epoch
#print axioms Replay.shared_epoch
example : Replay.blend_response_stmt := Replay.blend_response
#print axioms Replay.blend_response
example : Replay.gate_crossing_stmt := Replay.gate_crossing
#print axioms Replay.gate_crossing
example : Replay.lag_arithmetic_stmt := Replay.lag_arithmetic
#print axioms Replay.lag_arithmetic
example : Replay.merge_bound_stmt := Replay.merge_bound
#print axioms Replay.merge_bound
example : Replay.shared_convergence_stmt := Replay.shared_convergence
#print axioms Replay.shared_convergence
example : Replay.gram_energy_stmt := Replay.gram_energy
#print axioms Replay.gram_energy
example : Replay.singular_band_stmt := Replay.singular_band
#print axioms Replay.singular_band
example : Replay.replay_uniform_stmt := Replay.replay_uniform
#print axioms Replay.replay_uniform
example : Replay.optimality_rate_stmt := Replay.optimality_rate
#print axioms Replay.optimality_rate
example : Replay.full_features_stmt := Replay.full_features
#print axioms Replay.full_features
example : Replay.certified_control_stmt := Replay.certified_control
#print axioms Replay.certified_control
example : Replay.fan_design_stmt := Replay.fan_design
#print axioms Replay.fan_design
example : Replay.shared_scale_stmt := Replay.shared_scale
#print axioms Replay.shared_scale
example : Replay.paired_sgd_stmt := Replay.paired_sgd
#print axioms Replay.paired_sgd
example : Replay.two_step_stmt := Replay.two_step
#print axioms Replay.two_step
example : Replay.splits_stmt := Replay.splits
#print axioms Replay.splits
example : Replay.all_visits_stmt := Replay.all_visits
#print axioms Replay.all_visits
example : Replay.parity_basins_stmt := Replay.parity_basins
#print axioms Replay.parity_basins
example : Replay.parity_switch_stmt := Replay.parity_switch
#print axioms Replay.parity_switch
example : Replay.lasting_correction_stmt := Replay.lasting_correction
#print axioms Replay.lasting_correction
example : Replay.two_odd_epochs_stmt := Replay.two_odd_epochs
#print axioms Replay.two_odd_epochs
example : Replay.rational_control_stmt := Replay.rational_control
#print axioms Replay.rational_control
example : Replay.control_loss_stmt := Replay.control_loss
#print axioms Replay.control_loss
example : Replay.exact_epochs_stmt := Replay.exact_epochs
#print axioms Replay.exact_epochs
example : Replay.diagonal_rank_stmt := Replay.diagonal_rank
#print axioms Replay.diagonal_rank
example : Replay.stable_rank_stmt := Replay.stable_rank
#print axioms Replay.stable_rank
example : Replay.odd_even_rank_stmt := Replay.odd_even_rank
#print axioms Replay.odd_even_rank
example : Replay.infinite_rebound_stmt := Replay.infinite_rebound
#print axioms Replay.infinite_rebound
example : Replay.copy_bad_policy_stmt := Replay.copy_bad_policy
#print axioms Replay.copy_bad_policy
example : Replay.finite_reset_stmt := Replay.finite_reset
#print axioms Replay.finite_reset
example : Replay.geometric_recovery_stmt := Replay.geometric_recovery
#print axioms Replay.geometric_recovery
example : Replay.fair_coins_stmt := Replay.fair_coins
#print axioms Replay.fair_coins
example : Replay.closed_loop_derivatives_stmt := Replay.closed_loop_derivatives
#print axioms Replay.closed_loop_derivatives
example : Replay.imbalance_feedback_stmt := Replay.imbalance_feedback
#print axioms Replay.imbalance_feedback
example : Replay.attractor_feedback_stmt := Replay.attractor_feedback
#print axioms Replay.attractor_feedback
example : Replay.measured_feedback_stmt := Replay.measured_feedback
#print axioms Replay.measured_feedback
example : Replay.worst_loss_stmt := Replay.worst_loss
#print axioms Replay.worst_loss
example : Replay.online_repair_stmt := Replay.online_repair
#print axioms Replay.online_repair

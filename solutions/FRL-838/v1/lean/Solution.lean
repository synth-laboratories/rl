import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push


/-! Scalar Gaussian system identification. The finite filter bounds are
uniform in the observation horizon. -/
open Finset

namespace ScalarID
noncomputable section

def stable (a : ℝ) : Prop := |a| ≤ 1/2

def series (a : ℝ) (n : ℕ) := ∑ i ∈ range n, |a|^i

def geom_bound_stmt : Prop :=
  ∀ {a : ℝ}, stable a → ∀ n, series a n ≤ 2

theorem geom_bound : geom_bound_stmt := by
  intro a ha n
  induction n with
  | zero => simp [series]
  | succ n ih =>
    have e : series a (n+1) = 1 + |a| * series a n := by
      rw [series, sum_range_succ', series, mul_sum]
      simp only [pow_succ', pow_zero]
      ring
    rw [e]
    have h : |a| * series a n ≤ |a| * 2 := mul_le_mul_of_nonneg_left ih (abs_nonneg a)
    unfold stable at ha
    linarith only [h,ha]

def diff_series (a b : ℝ) (n : ℕ) := ∑ i ∈ range n, |a^i-b^i|

def diff_bound_stmt : Prop :=
  ∀ {a b : ℝ}, stable a → stable b → ∀ n, diff_series a b n ≤ 4 * |a-b|

theorem diff_bound : diff_bound_stmt := by
  intro a b ha hb n
  induction n with
  | zero => simp [diff_series]
  | succ n ih =>
    have g (i : ℕ) : |a^(i+1)-b^(i+1)| ≤ |a| * |a^i-b^i|+|a-b| * |b|^i := by
      rw [show a^(i+1)-b^(i+1) = a*(a^i-b^i)+(a-b)*b^i by ring]
      simpa only [abs_mul, abs_pow] using abs_add_le (a*(a^i-b^i)) ((a-b)*b^i)
    have e : diff_series a b (n+1) ≤ |a| * diff_series a b n + |a-b| * series b n := by
      unfold diff_series series
      simp only [sum_range_succ', pow_zero, sub_self, abs_zero, add_zero]
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun i _ => g i
    have one := mul_le_mul_of_nonneg_left ih (abs_nonneg a)
    have two := mul_le_mul_of_nonneg_left (geom_bound hb n) (abs_nonneg (a-b))
    unfold stable at ha
    have three := mul_le_mul_of_nonneg_right ha (abs_nonneg (a-b))
    linarith only [e,one,two,three]

def h1 (s a : ℝ) (i j : ℕ) := s * a^(i+j)

def h2 (s a : ℝ) (i j : ℕ) := h1 s a i j + if i = 0 ∧ j = 0 then 1 else 0

def rankone_factor_stmt : Prop :=
  ∀ (s a : ℝ) (i j : ℕ), h1 s a i j = (a^i)*s*(a^j)

theorem rankone_factor : rankone_factor_stmt := by
  intro s a i j
  rw [h1,pow_add]
  ring

def minor_stmt : Prop :=
  ∀ (s a : ℝ), h2 s a 0 0 * h2 s a 1 1 - h2 s a 0 1 * h2 s a 1 0 = s*a^2

theorem minor : minor_stmt := by
  intro s a
  norm_num [h2,h1]
  ring

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def filt (a : ℝ) (n : ℕ) (U : V →L[ℝ] V) : V →L[ℝ] V :=
  ∑ i ∈ range n, a^i • U^(i+1)

def power_contracts_stmt : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (U : V →L[ℝ] V), ‖U‖ ≤ 1 → ∀ i : ℕ, ‖U^(i+1)‖ ≤ 1

theorem power_contracts : power_contracts_stmt := by
  intro V _ _ U h i
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [pow_succ]
    exact (norm_mul_le _ _).trans (by
      simpa using mul_le_mul ih h (norm_nonneg U) (by norm_num : (0:ℝ) ≤ 1))

def filter_bound_stmt : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : ℝ} (U : V →L[ℝ] V), ‖U‖ ≤ 1 → stable a → ∀ n, ‖filt a n U‖ ≤ 2

theorem filter_bound : filter_bound_stmt := by
  intro V _ _ a U hU ha n
  apply le_trans _ (geom_bound ha n)
  apply le_trans (norm_sum_le _ _)
  apply sum_le_sum
  intro i _
  rw [norm_smul, Real.norm_eq_abs, abs_pow]
  have h := power_contracts U hU i
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h (pow_nonneg (abs_nonneg a) i)

def filter_diff_stmt : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b : ℝ} (U : V →L[ℝ] V), ‖U‖ ≤ 1 → stable a → stable b →
      ∀ n, ‖filt a n U - filt b n U‖ ≤ 4 * |a-b|

theorem filter_diff : filter_diff_stmt := by
  intro V _ _ a b U hU ha hb n
  unfold filt
  rw [← sum_sub_distrib]
  apply le_trans (norm_sum_le _ _)
  apply le_trans _ (diff_bound ha hb n)
  apply sum_le_sum
  intro i _
  rw [← sub_smul, norm_smul, Real.norm_eq_abs]
  have h := power_contracts U hU i
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h (abs_nonneg (a^i-b^i))

end

def predictor (a s P : ℝ) := a/(1+s*P)

def gainSizeSq (a s P : ℝ) := s^2 + (s*P*predictor a s P)^2

def predictor_stable_stmt : Prop :=
  ∀ {a s P : ℝ}, stable a → 0 ≤ s → 0 ≤ P → stable (predictor a s P)

theorem predictor_stable : predictor_stable_stmt := by
  intro a s P ha hs hp
  unfold stable predictor at *
  have h := mul_nonneg hs hp
  have d : 0 ≤ 1+s*P := by linarith only [h]
  rw [abs_div, abs_of_nonneg d]
  rw [div_le_iff₀ (by linarith only [h])]
  linarith only [h,ha]

def predictor_coeff_stmt : Prop :=
  ∀ {a s P : ℝ}, stable a → 0 ≤ s → 0 ≤ P → P ≤ 4/3 →
    s^2 ≤ gainSizeSq a s P ∧ gainSizeSq a s P ≤ (13/9)*s^2

theorem predictor_coeff : predictor_coeff_stmt := by
  intro a s P ha hs hp hP
  have b := predictor_stable ha hs hp
  unfold stable at b
  have q : |s*P*predictor a s P| ≤ (2/3)*s := by
    rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg hp]
    have e := mul_le_mul_of_nonneg_left b (mul_nonneg hs hp)
    have d := mul_le_mul_of_nonneg_left hP hs
    linarith only [e,d]
  have e := pow_le_pow_left₀ (abs_nonneg _) q 2
  rw [sq_abs] at e
  unfold gainSizeSq
  constructor
  · linarith only [sq_nonneg (s*P*predictor a s P)]
  linarith only [e]

def varianceUpdate (a s P : ℝ) := 1 + a^2 * P/(1+s*P)

def variance_interval_stmt : Prop :=
  ∀ {a s P : ℝ}, stable a → 0 ≤ s → 1 ≤ P → P ≤ 4/3 →
    1 ≤ varianceUpdate a s P ∧ varianceUpdate a s P ≤ 4/3

theorem variance_interval : variance_interval_stmt := by
  intro a s P ha hs lo hi
  have hp : 0 ≤ P := by linarith only [lo]
  have hd := mul_nonneg hs hp
  have h : 0 < 1+s*P := by linarith only [hd]
  have ha2 : a^2 ≤ 1/4 := by
    unfold stable at ha
    have e := pow_le_pow_left₀ (abs_nonneg a) ha 2
    rw [sq_abs] at e
    linarith only [e]
  unfold varianceUpdate
  constructor
  · exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (sq_nonneg _) hp) h.le)
  have e := mul_le_mul_of_nonneg_right ha2 hp
  have g : a^2*P/(1+s*P) ≤ 1/3 := by
    apply (div_le_iff₀ h).mpr
    linarith only [e,hi,hd]
  linarith only [g]

def variance_contraction_stmt : Prop :=
  ∀ {a s P Q : ℝ}, stable a → 0 ≤ s → 0 ≤ P → 0 ≤ Q →
    |varianceUpdate a s P - varianceUpdate a s Q| ≤ (1/4) * |P-Q|

theorem variance_contraction : variance_contraction_stmt := by
  intro a s P Q ha hs hp hq
  have p := mul_nonneg hs hp
  have q := mul_nonneg hs hq
  have x : 0 < 1+s*P := by linarith only [p]
  have y : 0 < 1+s*Q := by linarith only [q]
  have e : varianceUpdate a s P - varianceUpdate a s Q =
      (a^2 * (P-Q))/((1+s*P)*(1+s*Q)) := by
    unfold varianceUpdate
    field_simp
    ring
  rw [e, abs_div, abs_mul, abs_of_nonneg (sq_nonneg a),
    abs_of_nonneg (mul_pos x y).le, div_le_iff₀ (mul_pos x y)]
  have z : 1 ≤ (1+s*P)*(1+s*Q) := by nlinarith only [p,q,mul_nonneg p q]
  have t : a^2 ≤ 1/4 := by
    unfold stable at ha
    have e := pow_le_pow_left₀ (abs_nonneg a) ha 2
    rw [sq_abs] at e
    linarith only [e]
  have d := mul_le_mul_of_nonneg_right t (abs_nonneg (P-Q))
  have f := mul_le_mul_of_nonneg_left z (show 0 ≤ (1/4:ℝ)*|P-Q| by positivity)
  linarith only [d,f]

def ratio_error_stmt : Prop :=
  ∀ {a s x y r : ℝ}, stable a → 0 < s → 0 ≤ r → r ≤ s/2 →
    |x-s| ≤ r → |y-s*a| ≤ r → |y/x-a| ≤ 3*r/s

theorem ratio_error : ratio_error_stmt := by
  intro a s x y r ha hs hr h hx hy
  have l : s-r ≤ x := by linarith only [(abs_le.mp hx).1]
  have xp : 0 < x := by linarith only [l,h,hs]
  have g : |y-a*x| ≤ (3/2)*r := by
    have z := abs_add_le (y-s*a) (a*(s-x))
    rw [show y-s*a+a*(s-x)=y-a*x by ring, abs_mul, abs_sub_comm s x] at z
    unfold stable at ha
    have b := mul_le_mul ha hx (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2)
    linarith only [z,b,hy]
  rw [show y/x-a = (y-a*x)/x by field_simp, abs_div, abs_of_nonneg xp.le]
  apply le_trans (div_le_div_of_nonneg_right g xp.le)
  rw [div_le_div_iff₀ xp hs]
  have y := mul_le_mul_of_nonneg_left (show s/2 ≤ x by linarith only [l,h])
    (show 0 ≤ 3*r by positivity)
  linarith only [y]

def binaryInfo (p q : ℝ) :=
  p*Real.log p + (1-p)*Real.log (1-p) -
    p*Real.log q - (1-p)*Real.log (1-q)

def entropy_term_stmt : Prop :=
  ∀ {p : ℝ}, 0 ≤ p → -Real.log 2 * p ≤ p*Real.log p + (1/2-p)

theorem entropy_term : entropy_term_stmt := by
  intro p hp
  rcases hp.eq_or_lt with h | h
  · rw [← h]
    norm_num
  have e := Real.log_le_sub_one_of_pos (show 0 < (1/2:ℝ)/p by positivity)
  rw [Real.log_div (by norm_num) h.ne', Real.log_div (by norm_num) (by norm_num),
    Real.log_one, zero_sub] at e
  have f := mul_le_mul_of_nonneg_right e hp
  rw [sub_mul (1/2/p) 1 p, div_mul_cancel₀ _ h.ne'] at f
  linarith only [f]

def testing_info_stmt : Prop :=
  ∀ {δ p q : ℝ}, 0 < δ → δ ≤ 1/4 → 1-δ ≤ p → p ≤ 1 →
    0 < q → q ≤ δ → Real.log (1/δ)/4 ≤ binaryInfo p q

theorem testing_info : testing_info_stmt := by
  intro δ p q hd hδ hp up hq uq
  have p0 : 0 ≤ p := by linarith only [hδ,hp]
  have pl : (3:ℝ)/4 ≤ p := by linarith only [hδ,hp]
  have d : 0 < 1-q := by linarith only [hδ,uq]
  have b := entropy_term p0
  have c := entropy_term (sub_nonneg.mpr up)
  have e := Real.log_le_log hq uq
  have f := Real.log_nonpos d.le (by linarith only [hq])
  have g := Real.log_le_log hd hδ
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub,
    show (4:ℝ) = 2^2 by norm_num, Real.log_pow] at g
  norm_num at g
  have l : 0 ≤ -Real.log δ := neg_nonneg.mpr (Real.log_nonpos hd.le (by linarith only [hδ]))
  have m := mul_le_mul_of_nonneg_left e p0
  have n := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr up) f
  have r := mul_le_mul_of_nonneg_right pl l
  unfold binaryInfo
  rw [Real.log_div one_ne_zero hd.ne', Real.log_one, zero_sub]
  linarith only [b,c,g,m,n,r]

def scalar_lower_stmt : Prop :=
  ∀ {δ p q s e T : ℝ}, 0 < δ → δ ≤ 1/4 → 1-δ ≤ p → p ≤ 1 →
    0 < q → q ≤ δ → 0 < s → 0 < e →
    binaryInfo p q ≤ 72*T*s^2*(4*e)^2 →
    Real.log (1/δ)/(4608*s^2*e^2) ≤ T

theorem scalar_lower : scalar_lower_stmt := by
  intro δ p q s e T hd hδ hp up hq uq hs he inf
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [(testing_info hd hδ hp up hq uq).trans inf]

end

end ScalarID

-- Public statement comparisons and dependency reports.
example : ScalarID.geom_bound_stmt := ScalarID.geom_bound
#print axioms ScalarID.geom_bound
example : ScalarID.diff_bound_stmt := ScalarID.diff_bound
#print axioms ScalarID.diff_bound
example : ScalarID.rankone_factor_stmt := ScalarID.rankone_factor
#print axioms ScalarID.rankone_factor
example : ScalarID.minor_stmt := ScalarID.minor
#print axioms ScalarID.minor
example : ScalarID.power_contracts_stmt := ScalarID.power_contracts
#print axioms ScalarID.power_contracts
example : ScalarID.filter_bound_stmt := ScalarID.filter_bound
#print axioms ScalarID.filter_bound
example : ScalarID.filter_diff_stmt := ScalarID.filter_diff
#print axioms ScalarID.filter_diff
example : ScalarID.predictor_stable_stmt := ScalarID.predictor_stable
#print axioms ScalarID.predictor_stable
example : ScalarID.predictor_coeff_stmt := ScalarID.predictor_coeff
#print axioms ScalarID.predictor_coeff
example : ScalarID.variance_interval_stmt := ScalarID.variance_interval
#print axioms ScalarID.variance_interval
example : ScalarID.variance_contraction_stmt := ScalarID.variance_contraction
#print axioms ScalarID.variance_contraction
example : ScalarID.ratio_error_stmt := ScalarID.ratio_error
#print axioms ScalarID.ratio_error
example : ScalarID.entropy_term_stmt := ScalarID.entropy_term
#print axioms ScalarID.entropy_term
example : ScalarID.testing_info_stmt := ScalarID.testing_info
#print axioms ScalarID.testing_info
example : ScalarID.scalar_lower_stmt := ScalarID.scalar_lower
#print axioms ScalarID.scalar_lower

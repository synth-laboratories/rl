import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace FrontierRL.Curriculum220

noncomputable section

-- Core witness for FRL-220 v2 (N = 1, H = 1, d = 1, |S| = |O| = 1, |A| = 2).
def q (x : ℝ) : ℝ := x ^ 2 / (4 * (1 + x ^ 2))

def q' (x : ℝ) : ℝ := x / (2 * (1 + x ^ 2) ^ 2)

def q'' (x : ℝ) : ℝ := (1 - 3 * x ^ 2) / (2 * (1 + x ^ 2) ^ 3)

def pi (x : ℝ) (a : Bool) : ℝ := if a then 1 / 2 + q x else 1 / 2 - q x

def pi' (x : ℝ) (a : Bool) : ℝ := if a then q' x else -q' x

def pi'' (x : ℝ) (a : Bool) : ℝ := if a then q'' x else -q'' x

def reward (a : Bool) : ℝ := if a then 1 else -1

def J (x : ℝ) : ℝ := pi x true * reward true + pi x false * reward false

def J' (x : ℝ) : ℝ := x / (1 + x ^ 2) ^ 2

-- Truncated teacher simplex for N = 1, xi = 1.
def Delta1 : Set (Fin 1 → ℝ) :=
  { y | (∑ i : Fin 1, y i) = 1 ∧ ∀ i : Fin 1, (1 : ℝ) ≤ y i }

def teacherInit : Fin 1 → ℝ := fun _ => 1

def Phi (x : ℝ) : ℝ :=
  sSup { v : ℝ | ∃ y ∈ Delta1,
    v = -(∑ i : Fin 1, y i * J x) + 1 * (-(∑ i : Fin 1, y i * Real.log (y i))) }

def Phi' (x : ℝ) : ℝ := -x / (1 + x ^ 2) ^ 2

-- Score-function estimator defined directly from the log-policy derivative.
def scoreLog (x : ℝ) (a : Bool) : ℝ := deriv (fun z => Real.log (pi z a)) x

def scoreEst (x : ℝ) (a : Bool) : ℝ := scoreLog x a * reward a

-- Initial point and Algorithm 1 student trajectory over finite action tables.
def x0 (ηx : ℝ) (K : ℕ) : ℝ := 1 / (2 * (1 + ηx) ^ K)

def ref (ηx : ℝ) (K : ℕ) (k : ℕ) : ℝ := 1 / (2 * (1 + ηx) ^ (K - k))

def batchScore {bx : ℕ} (x : ℝ) (samples : Fin bx → Bool) : ℝ :=
  (∑ j : Fin bx, scoreEst x (samples j)) / (bx : ℝ)

def step (ηx : ℝ) {bx : ℕ} (x : ℝ) (samples : Fin bx → Bool) : ℝ :=
  x + ηx * batchScore x samples

def iterateAux (ηx : ℝ) {bx K : ℕ} (init : ℝ) (paths : Fin K → Fin bx → Bool) : ℕ → ℝ
  | 0 => init
  | k + 1 =>
    if h : k < K then step ηx (iterateAux ηx init paths k) (paths ⟨k, h⟩)
    else iterateAux ηx init paths k

def iterate (ηx : ℝ) {bx K : ℕ} (init : ℝ) (paths : Fin K → Fin bx → Bool)
    (k : Fin (K + 1)) : ℝ :=
  iterateAux ηx init paths k.val

def batchWeight {bx : ℕ} (x : ℝ) (samples : Fin bx → Bool) : ℝ :=
  ∏ j : Fin bx, pi x (samples j)

def pathWeight (ηx : ℝ) {bx K : ℕ} (init : ℝ) (paths : Fin K → Fin bx → Bool) : ℝ :=
  ∏ k : Fin K, ∏ j : Fin bx, pi (iterate ηx init paths k.castSucc) (paths k j)

def expectedGradNorm (ηx : ℝ) (bx K : ℕ) (init : ℝ) : ℝ :=
  ∑ paths : Fin K → Fin bx → Bool,
    pathWeight ηx init paths * |deriv Phi (iterate ηx init paths (Fin.last K))|

-- Basic bounds on q, pi, reward, and Delta1.

lemma one_add_sq_pos (x : ℝ) : 0 < 1 + x ^ 2 := by positivity

lemma q_bounds (x : ℝ) : 0 ≤ q x ∧ q x < 1 / 4 := by
  have hpos : 0 < 4 * (1 + x ^ 2) := by positivity
  constructor
  · unfold q
    positivity
  · unfold q
    rw [div_lt_iff₀ hpos]
    nlinarith [sq_nonneg x]

lemma pi_bounds (x : ℝ) (a : Bool) : (1 : ℝ) / 4 ≤ pi x a ∧ pi x a ≤ 3 / 4 := by
  obtain ⟨h0, h1⟩ := q_bounds x
  cases a <;> simp [pi] <;> constructor <;> linarith

lemma pi_pos (x : ℝ) (a : Bool) : 0 < pi x a := by
  linarith [(pi_bounds x a).1]

lemma pi_ne_zero (x : ℝ) (a : Bool) : pi x a ≠ 0 :=
  (pi_pos x a).ne'

lemma pi_sum_one (x : ℝ) : pi x true + pi x false = 1 := by
  unfold pi
  simp only [ite_true, Bool.false_eq_true, ite_false]
  ring

lemma abs_reward_le_one (a : Bool) : |reward a| ≤ 1 := by
  cases a <;> norm_num [reward]

lemma teacherInit_mem : teacherInit ∈ Delta1 := by
  constructor
  · simp [teacherInit]
  · intro i
    simp [teacherInit]

lemma delta1_unique {y : Fin 1 → ℝ} (hy : y ∈ Delta1) : y = teacherInit := by
  funext i
  fin_cases i
  have hsum : (∑ j : Fin 1, y j) = 1 := hy.1
  simpa [teacherInit] using hsum

lemma teacher_proj_unique (z : Fin 1 → ℝ) :
    ∀ y ∈ Delta1, ∑ i : Fin 1, (teacherInit i - z i) ^ 2 ≤ ∑ i : Fin 1, (y i - z i) ^ 2 := by
  intro y hy
  rw [delta1_unique hy]

-- Real calculus derivatives and uniform Lipschitz bounds.

lemma hasDerivAt_q (x : ℝ) : HasDerivAt q (q' x) x := by
  have h1 : HasDerivAt (fun z : ℝ => z ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x)
  have h2 : HasDerivAt (fun z : ℝ => 4 * (1 + z ^ 2)) (4 * (2 * x)) x := by
    have h1' : HasDerivAt (fun z : ℝ => 1 + z ^ 2) (0 + 2 * x) x :=
      (hasDerivAt_const x (1 : ℝ)).add h1
    simpa using h1'.const_mul 4
  have hden : 4 * (1 + x ^ 2) ≠ 0 := by positivity
  have hdiv := h1.div h2 hden
  unfold q q'
  convert hdiv using 1
  field_simp
  ring

lemma hasDerivAt_q' (x : ℝ) : HasDerivAt q' (q'' x) x := by
  have h1 : HasDerivAt (fun z : ℝ => z) 1 x := hasDerivAt_id x
  have hsq : HasDerivAt (fun z : ℝ => 1 + z ^ 2) (2 * x) x := by
    have hpow : HasDerivAt (fun z : ℝ => z ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x)
    have hadd := (hasDerivAt_const x (1 : ℝ)).add hpow
    rwa [zero_add] at hadd
  have hpow : HasDerivAt (fun z : ℝ => (1 + z ^ 2) ^ 2)
      (2 * (1 + x ^ 2) ^ (2 - 1) * (2 * x)) x := by
    simpa using hsq.pow 2
  have h2 : HasDerivAt (fun z : ℝ => 2 * (1 + z ^ 2) ^ 2)
      (2 * (2 * (1 + x ^ 2) ^ (2 - 1) * (2 * x))) x :=
    hpow.const_mul 2
  have hden : 2 * (1 + x ^ 2) ^ 2 ≠ 0 := by positivity
  have hdiv := h1.div h2 hden
  unfold q' q''
  convert hdiv using 1
  field_simp
  ring

lemma hasDerivAt_pi (x : ℝ) (a : Bool) : HasDerivAt (fun z => pi z a) (pi' x a) x := by
  cases a
  · have h := (hasDerivAt_const x ((1 : ℝ) / 2)).sub (hasDerivAt_q x)
    rw [zero_sub] at h
    exact h
  · have h := (hasDerivAt_const x ((1 : ℝ) / 2)).add (hasDerivAt_q x)
    rw [zero_add] at h
    exact h

lemma hasDerivAt_pi' (x : ℝ) (a : Bool) : HasDerivAt (fun z => pi' z a) (pi'' x a) x := by
  cases a
  · simpa [pi', pi''] using (hasDerivAt_q' x).neg
  · simpa [pi', pi''] using hasDerivAt_q' x

lemma deriv_pi_eq (x : ℝ) (a : Bool) : deriv (fun z => pi z a) x = pi' x a :=
  (hasDerivAt_pi x a).deriv

lemma deriv_pi'_eq (x : ℝ) (a : Bool) : deriv (fun z => pi' z a) x = pi'' x a :=
  (hasDerivAt_pi' x a).deriv

lemma abs_q'_le (x : ℝ) : |q' x| ≤ 1 / 4 := by
  unfold q'
  have hden : 0 < 2 * (1 + x ^ 2) ^ 2 := by positivity
  rw [abs_le]
  constructor
  · rw [le_div_iff₀ hden]
    nlinarith [sq_nonneg (x + 1), sq_nonneg (x ^ 2)]
  · rw [div_le_iff₀ hden]
    nlinarith [sq_nonneg (x - 1), sq_nonneg (x ^ 2)]

lemma abs_q''_le (x : ℝ) : |q'' x| ≤ 1 / 2 := by
  unfold q''
  have hden : 0 < 2 * (1 + x ^ 2) ^ 3 := by positivity
  rw [abs_le]
  constructor
  · rw [le_div_iff₀ hden]
    nlinarith [sq_nonneg x, sq_nonneg (x ^ 2), sq_nonneg (x ^ 3)]
  · rw [div_le_iff₀ hden]
    nlinarith [sq_nonneg x, sq_nonneg (x ^ 2), sq_nonneg (x ^ 3)]

lemma abs_pi'_le_one (x : ℝ) (a : Bool) : |pi' x a| ≤ 1 := by
  have h := abs_q'_le x
  cases a <;> simp [pi'] <;> linarith

lemma abs_pi''_le_one (x : ℝ) (a : Bool) : |pi'' x a| ≤ 1 := by
  have h := abs_q''_le x
  cases a <;> simp [pi''] <;> linarith

lemma lipschitz_pi (a : Bool) : LipschitzWith 1 (fun x => pi x a) := by
  apply lipschitzWith_of_nnnorm_deriv_le
  · intro x
    exact (hasDerivAt_pi x a).differentiableAt
  · intro x
    rw [deriv_pi_eq x a]
    change (‖pi' x a‖ : ℝ) ≤ (1 : NNReal)
    rw [Real.norm_eq_abs, NNReal.coe_one]
    exact abs_pi'_le_one x a

lemma lipschitz_pi' (a : Bool) : LipschitzWith 1 (fun x => pi' x a) := by
  apply lipschitzWith_of_nnnorm_deriv_le
  · intro x
    exact (hasDerivAt_pi' x a).differentiableAt
  · intro x
    rw [deriv_pi'_eq x a]
    change (‖pi'' x a‖ : ℝ) ≤ (1 : NNReal)
    rw [Real.norm_eq_abs, NNReal.coe_one]
    exact abs_pi''_le_one x a

lemma lipschitz_deriv_pi (a : Bool) : LipschitzWith 1 (fun x => deriv (fun z => pi z a) x) := by
  have hfun : (fun x => deriv (fun z => pi z a) x) = (fun x => pi' x a) := by
    funext x
    exact deriv_pi_eq x a
  rw [hfun]
  exact lipschitz_pi' a

-- Return J, regularized minimax objective Phi, derivatives, and infimum.

lemma J_eq_two_q (x : ℝ) : J x = 2 * q x := by
  unfold J pi reward
  simp only [ite_true, Bool.false_eq_true, ite_false]
  ring

lemma J_eq (x : ℝ) : J x = x ^ 2 / (2 * (1 + x ^ 2)) := by
  rw [J_eq_two_q]
  unfold q
  have h : 0 < 1 + x ^ 2 := by positivity
  field_simp
  ring

lemma hasDerivAt_J (x : ℝ) : HasDerivAt J (J' x) x := by
  have hJ : J = fun z => 2 * q z := funext J_eq_two_q
  rw [hJ]
  have hd := (hasDerivAt_q x).const_mul 2
  unfold J'
  unfold q' at hd
  convert hd using 1
  have h : 0 < 1 + x ^ 2 := by positivity
  field_simp

lemma deriv_J_eq (x : ℝ) : deriv J x = J' x :=
  (hasDerivAt_J x).deriv

lemma Phi_eq_neg_J (x : ℝ) : Phi x = -J x := by
  unfold Phi
  have hset : { v : ℝ | ∃ y ∈ Delta1,
      v = -(∑ i : Fin 1, y i * J x) + 1 * (-(∑ i : Fin 1, y i * Real.log (y i))) } = { -J x } := by
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [delta1_unique hy]
      simp [teacherInit]
    · rintro rfl
      refine ⟨teacherInit, teacherInit_mem, ?_⟩
      simp [teacherInit]
  rw [hset, csSup_singleton]

lemma Phi_eq_scalar_sSup (x : ℝ) :
    Phi x = sSup { v : ℝ | ∃ y : ℝ, 1 ≤ y ∧ y ≤ 1 ∧ v = -y * J x + 1 * (-(y * Real.log y)) } := by
  rw [Phi_eq_neg_J]
  have hset : { v : ℝ | ∃ y : ℝ, 1 ≤ y ∧ y ≤ 1 ∧ v = -y * J x + 1 * (-(y * Real.log y)) } =
      { -J x } := by
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, h1, h2, rfl⟩
      have hy : y = 1 := le_antisymm h2 h1
      subst hy
      simp
    · rintro rfl
      exact ⟨1, le_rfl, le_rfl, by simp⟩
  rw [hset, csSup_singleton]

lemma Phi_eq (x : ℝ) : Phi x = -(x ^ 2 / (2 * (1 + x ^ 2))) := by
  rw [Phi_eq_neg_J, J_eq]

lemma hasDerivAt_Phi (x : ℝ) : HasDerivAt Phi (Phi' x) x := by
  have hPhi : Phi = fun z => -J z := funext Phi_eq_neg_J
  rw [hPhi]
  have hd := (hasDerivAt_J x).neg
  unfold Phi'
  unfold J' at hd
  convert hd using 1
  ring

lemma deriv_Phi_eq (x : ℝ) : deriv Phi x = Phi' x :=
  (hasDerivAt_Phi x).deriv

lemma Phi_ge_neg_half (x : ℝ) : -(1 : ℝ) / 2 ≤ Phi x := by
  rw [Phi_eq_neg_J, J_eq_two_q]
  linarith [(q_bounds x).2]

lemma Phi_le_zero (x : ℝ) : Phi x ≤ 0 := by
  rw [Phi_eq_neg_J, J_eq_two_q]
  linarith [(q_bounds x).1]

lemma sInf_range_Phi : sInf (Set.range Phi) = -(1 : ℝ) / 2 := by
  have hbdd : BddBelow (Set.range Phi) := ⟨-(1 : ℝ) / 2, by
    rintro _ ⟨x, rfl⟩
    exact Phi_ge_neg_half x⟩
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    let x : ℝ := 1 + 1 / (2 * ε)
    have hx1 : 1 < x := by
      dsimp [x]
      have : 0 < 1 / (2 * ε) := by positivity
      linarith
    have hx_gt : 1 / (2 * ε) < x := by
      dsimp [x]
      linarith
    have hxsq : 1 / (2 * ε) < x ^ 2 := by
      nlinarith
    have hden : 0 < 2 * (1 + x ^ 2) := by positivity
    have hPhi_le : Phi x ≤ -(1 : ℝ) / 2 + ε := by
      rw [Phi_eq]
      have hdiff : -(1 : ℝ) / 2 + ε - -(x ^ 2 / (2 * (1 + x ^ 2))) =
          ε - 1 / (2 * (1 + x ^ 2)) := by
        field_simp
        ring
      have h1 : 1 ≤ 2 * ε * (1 + x ^ 2) := by
        have hmul : 2 * ε * (1 / (2 * ε)) < 2 * ε * (1 + x ^ 2) := by
          apply mul_lt_mul_of_pos_left
          · linarith
          · positivity
        have hcancel : 2 * ε * (1 / (2 * ε)) = 1 := by
          field_simp
        linarith
      have h2 : 1 / (2 * (1 + x ^ 2)) ≤ ε := by
        rw [div_le_iff₀ hden]
        linarith
      linarith
    exact le_trans (csInf_le hbdd ⟨x, rfl⟩) hPhi_le
  · exact le_csInf (Set.range_nonempty Phi) (by rintro _ ⟨x, rfl⟩; exact Phi_ge_neg_half x)

lemma Phi_subopt_le_one (x : ℝ) : Phi x - sInf (Set.range Phi) ≤ 1 := by
  rw [sInf_range_Phi]
  linarith [Phi_le_zero x]

-- Exact score-function derivative, rational formulas, unbiasedness, and sandwich bounds.

lemma hasDerivAt_log_pi (x : ℝ) (a : Bool) :
    HasDerivAt (fun z => Real.log (pi z a)) (pi' x a / pi x a) x :=
  (hasDerivAt_pi x a).log (pi_ne_zero x a)

lemma scoreLog_eq (x : ℝ) (a : Bool) : scoreLog x a = pi' x a / pi x a :=
  (hasDerivAt_log_pi x a).deriv

lemma hasDerivAt_log_pi_scoreLog (x : ℝ) (a : Bool) :
    HasDerivAt (fun z => Real.log (pi z a)) (scoreLog x a) x := by
  rw [scoreLog_eq]
  exact hasDerivAt_log_pi x a

lemma scoreEst_true (x : ℝ) :
    scoreEst x true = x / ((1 + x ^ 2) * (1 + 3 / 2 * x ^ 2)) := by
  unfold scoreEst
  rw [scoreLog_eq]
  have hpi : pi x true ≠ 0 := pi_ne_zero x true
  have h1 : 0 < 1 + x ^ 2 := by positivity
  have h2 : 0 < 1 + 3 / 2 * x ^ 2 := by positivity
  unfold pi q at hpi
  unfold pi pi' q q' reward
  simp only [ite_true] at hpi ⊢
  field_simp
  ring

lemma scoreEst_false (x : ℝ) :
    scoreEst x false = x / ((1 + x ^ 2) * (1 + 1 / 2 * x ^ 2)) := by
  unfold scoreEst
  rw [scoreLog_eq]
  have h1 : 0 < 1 + x ^ 2 := by positivity
  have h2 : 0 < 1 + 1 / 2 * x ^ 2 := by positivity
  have h3 : 0 < 2 + x ^ 2 := by positivity
  unfold pi pi' q q' reward
  simp only [Bool.false_eq_true, ite_false]
  have hsimp : (1 : ℝ) / 2 - x ^ 2 / (4 * (1 + x ^ 2)) = (2 + x ^ 2) / (4 * (1 + x ^ 2)) := by
    field_simp
    ring
  rw [hsimp]
  field_simp
  ring

lemma scoreEst_unbiased (x : ℝ) :
    pi x true * scoreEst x true + pi x false * scoreEst x false = deriv J x := by
  rw [deriv_J_eq]
  unfold scoreEst
  rw [scoreLog_eq, scoreLog_eq]
  rw [← mul_assoc, mul_div_cancel₀ _ (pi_ne_zero x true)]
  rw [← mul_assoc, mul_div_cancel₀ _ (pi_ne_zero x false)]
  unfold pi' q' reward J'
  simp only [ite_true, Bool.false_eq_true, ite_false]
  have h : 0 < 1 + x ^ 2 := by positivity
  field_simp
  ring

lemma scoreEst_sandwich {x : ℝ} (hx : 0 ≤ x) (a : Bool) :
    x / ((1 + x ^ 2) * (1 + 3 / 2 * x ^ 2)) ≤ scoreEst x a ∧ scoreEst x a ≤ x := by
  have h1 : 0 < 1 + x ^ 2 := by positivity
  have h2 : 0 < 1 + 1 / 2 * x ^ 2 := by positivity
  have h3 : 0 < 1 + 3 / 2 * x ^ 2 := by positivity
  have hd3 : 0 < (1 + x ^ 2) * (1 + 3 / 2 * x ^ 2) := mul_pos h1 h3
  have hd2 : 0 < (1 + x ^ 2) * (1 + 1 / 2 * x ^ 2) := mul_pos h1 h2
  cases a
  · rw [scoreEst_false]
    constructor
    · exact div_le_div_of_nonneg_left hx hd2 (by nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)])
    · rw [div_le_iff₀ hd2]
      nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
  · rw [scoreEst_true]
    constructor
    · exact le_rfl
    · rw [div_le_iff₀ hd3]
      nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]

lemma batchScore_sandwich {bx : ℕ} (hbx : 0 < bx) {x : ℝ} (hx : 0 ≤ x)
    (samples : Fin bx → Bool) :
    x / ((1 + x ^ 2) * (1 + 3 / 2 * x ^ 2)) ≤ batchScore x samples ∧
    batchScore x samples ≤ x := by
  have hbx_pos : (0 : ℝ) < (bx : ℝ) := Nat.cast_pos.mpr hbx
  have hcard : (Finset.univ : Finset (Fin bx)).card = bx := by simp
  unfold batchScore
  constructor
  · rw [le_div_iff₀ hbx_pos]
    have hsum : ∑ _j : Fin bx, (x / ((1 + x ^ 2) * (1 + 3 / 2 * x ^ 2))) ≤
        ∑ j : Fin bx, scoreEst x (samples j) :=
      Finset.sum_le_sum (fun j _ => (scoreEst_sandwich hx (samples j)).1)
    simp only [Finset.sum_const, hcard, nsmul_eq_mul] at hsum
    linarith
  · rw [div_le_iff₀ hbx_pos]
    have hsum : ∑ j : Fin bx, scoreEst x (samples j) ≤ ∑ _j : Fin bx, x :=
      Finset.sum_le_sum (fun j _ => (scoreEst_sandwich hx (samples j)).2)
    simp only [Finset.sum_const, hcard, nsmul_eq_mul] at hsum
    linarith

-- Elementary product and geometric sum inequalities.

lemma weierstrass_prod {n : ℕ} (a : Fin n → ℝ)
    (h0 : ∀ i, 0 ≤ a i) (h1 : ∀ i, a i ≤ 1) :
    1 - ∑ i : Fin n, a i ≤ ∏ i : Fin n, (1 - a i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    have hih := ih (fun i => a i.castSucc) (fun i => h0 i.castSucc) (fun i => h1 i.castSucc)
    have hS : 0 ≤ ∑ i : Fin n, a i.castSucc := Finset.sum_nonneg (fun i _ => h0 i.castSucc)
    have han0 : 0 ≤ a (Fin.last n) := h0 (Fin.last n)
    have han1 : 0 ≤ 1 - a (Fin.last n) := sub_nonneg.mpr (h1 (Fin.last n))
    have hmul : (1 - ∑ i : Fin n, a i.castSucc) * (1 - a (Fin.last n)) ≤
        (∏ i : Fin n, (1 - a i.castSucc)) * (1 - a (Fin.last n)) :=
      mul_le_mul_of_nonneg_right hih han1
    nlinarith

lemma ref_eq_pow_mul_x0 {ηx : ℝ} (hη : 0 < ηx) {K k : ℕ} (hk : k ≤ K) :
    ref ηx K k = (1 + ηx) ^ k * x0 ηx K := by
  unfold ref x0
  have h1 : (0 : ℝ) < 1 + ηx := by linarith
  have hpow : (1 + ηx) ^ K = (1 + ηx) ^ k * (1 + ηx) ^ (K - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  rw [hpow]
  have hp1 : (1 + ηx) ^ k ≠ 0 := by positivity
  have hp2 : (1 + ηx) ^ (K - k) ≠ 0 := by positivity
  field_simp

lemma ref_step {ηx : ℝ} (hη : 0 < ηx) {K k : ℕ} (hk : k < K) :
    (1 + ηx) * ref ηx K k = ref ηx K (k + 1) := by
  rw [ref_eq_pow_mul_x0 hη (le_of_lt hk), ref_eq_pow_mul_x0 hη hk, pow_succ']
  ring

lemma ref_bounds {ηx : ℝ} (hη : 0 < ηx) (K k : ℕ) :
    0 < ref ηx K k ∧ ref ηx K k ≤ 1 / 2 := by
  unfold ref
  have h1 : (1 : ℝ) ≤ 1 + ηx := by linarith
  have hpow : (1 : ℝ) ≤ (1 + ηx) ^ (K - k) := one_le_pow₀ h1
  have hden : (0 : ℝ) < 2 * (1 + ηx) ^ (K - k) := by positivity
  constructor
  · positivity
  · rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
    linarith

lemma ref_geom_sum_lt {ηx : ℝ} (hη : 0 < ηx) (K : ℕ) :
    ∑ k : Fin K, (ref ηx K k.val) ^ 2 < 1 / (4 * ηx * (2 + ηx)) := by
  have hrewrite : ∑ k : Fin K, (ref ηx K k.val) ^ 2 =
      (x0 ηx K) ^ 2 * ∑ k ∈ Finset.range K, ((1 + ηx) ^ 2) ^ k := by
    rw [Fin.sum_univ_eq_sum_range (fun k => (ref ηx K k) ^ 2)]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [ref_eq_pow_mul_x0 hη (le_of_lt hk), mul_pow, ← pow_mul, mul_comm k 2, pow_mul, mul_comm]
  rw [hrewrite]
  have hne : (1 + ηx) ^ 2 ≠ 1 := by
    intro heq
    nlinarith
  rw [geom_sum_eq hne]
  have hden : 0 < (1 + ηx) ^ 2 - 1 := by nlinarith
  have hx0_pos : 0 < (x0 ηx K) ^ 2 := by unfold x0; positivity
  have hlt : (((1 + ηx) ^ 2) ^ K - 1) / ((1 + ηx) ^ 2 - 1) <
      ((1 + ηx) ^ 2) ^ K / ((1 + ηx) ^ 2 - 1) := by
    rw [div_lt_div_iff_of_pos_right hden]
    linarith
  have hmul : (x0 ηx K) ^ 2 * ((((1 + ηx) ^ 2) ^ K - 1) / ((1 + ηx) ^ 2 - 1)) <
      (x0 ηx K) ^ 2 * (((1 + ηx) ^ 2) ^ K / ((1 + ηx) ^ 2 - 1)) :=
    mul_lt_mul_of_pos_left hlt hx0_pos
  have heq : (x0 ηx K) ^ 2 * (((1 + ηx) ^ 2) ^ K / ((1 + ηx) ^ 2 - 1)) =
      1 / (4 * ηx * (2 + ηx)) := by
    unfold x0
    have h1 : (0 : ℝ) < 1 + ηx := by linarith
    have hp : (1 + ηx) ^ K ≠ 0 := by positivity
    have hpow : ((1 + ηx) ^ 2) ^ K = ((1 + ηx) ^ K) ^ 2 := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [hpow]
    have hden' : (1 + ηx) ^ 2 - 1 = ηx * (2 + ηx) := by ring
    rw [hden']
    field_simp
    ring
  linarith

-- Deterministic pathwise trajectory envelope for arbitrary ηx > 0, bx ≥ 1, K ≥ 1.

lemma iterateAux_succ (ηx : ℝ) {bx K : ℕ} (init : ℝ) (paths : Fin K → Fin bx → Bool)
    {k : ℕ} (hk : k < K) :
    iterateAux ηx init paths (k + 1) = step ηx (iterateAux ηx init paths k) (paths ⟨k, hk⟩) := by
  rw [iterateAux, dif_pos hk]

lemma iterate_zero (ηx : ℝ) {bx K : ℕ} (init : ℝ) (paths : Fin K → Fin bx → Bool) :
    iterate ηx init paths 0 = init := rfl

lemma iterate_succ (ηx : ℝ) {bx K : ℕ} (init : ℝ) (paths : Fin K → Fin bx → Bool) (k : Fin K) :
    iterate ηx init paths k.succ = step ηx (iterate ηx init paths k.castSucc) (paths k) := by
  unfold iterate
  simp only [Fin.val_succ, Fin.coe_castSucc]
  rw [iterateAux_succ ηx init paths k.isLt]

lemma traj_upper {ηx : ℝ} (hη : 0 < ηx) {bx K : ℕ} (hbx : 0 < bx)
    (paths : Fin K → Fin bx → Bool) (k : ℕ) (hk : k ≤ K) :
    0 < iterateAux ηx (x0 ηx K) paths k ∧ iterateAux ηx (x0 ηx K) paths k ≤ ref ηx K k := by
  induction k with
  | zero =>
    unfold iterateAux ref x0
    simp only [Nat.sub_zero]
    exact ⟨by positivity, le_rfl⟩
  | succ k ih =>
    have hk_lt : k < K := hk
    obtain ⟨hpos, hle⟩ := ih (le_of_lt hk_lt)
    rw [iterateAux_succ ηx (x0 ηx K) paths hk_lt]
    unfold step
    obtain ⟨hlo, hhi⟩ := batchScore_sandwich hbx (le_of_lt hpos) (paths ⟨k, hk_lt⟩)
    have hden_pos : 0 < (1 + (iterateAux ηx (x0 ηx K) paths k) ^ 2) *
        (1 + 3 / 2 * (iterateAux ηx (x0 ηx K) paths k) ^ 2) := by positivity
    have hlo_pos : 0 < iterateAux ηx (x0 ηx K) paths k /
        ((1 + (iterateAux ηx (x0 ηx K) paths k) ^ 2) *
          (1 + 3 / 2 * (iterateAux ηx (x0 ηx K) paths k) ^ 2)) :=
      div_pos hpos hden_pos
    constructor
    · nlinarith
    · have href := ref_step hη hk_lt
      nlinarith

lemma step_lower_factor {ηx x r : ℝ} (hη : 0 < ηx) (hx : 0 < x) (hxr : x ≤ r) (hr : r ≤ 1 / 2) :
    (1 - (3 * ηx / (1 + ηx)) * r ^ 2) * ((1 + ηx) * x) ≤
      x + ηx * (x / ((1 + x ^ 2) * (1 + 3 / 2 * x ^ 2))) := by
  have h1 : 0 < 1 + ηx := by linarith
  have hden1 : 0 < (1 + x ^ 2) * (1 + 3 / 2 * x ^ 2) := by positivity
  have hden2 : 0 < 1 + 3 * r ^ 2 := by positivity
  have hsq : x ^ 2 ≤ r ^ 2 := by nlinarith
  have hfour : x ^ 4 ≤ 1 / 4 * r ^ 2 := by
    have hr2 : r ^ 2 ≤ 1 / 4 := by nlinarith
    have hx4 : x ^ 4 ≤ r ^ 2 * r ^ 2 := by nlinarith
    nlinarith
  have hden_le : (1 + x ^ 2) * (1 + 3 / 2 * x ^ 2) ≤ 1 + 3 * r ^ 2 := by
    nlinarith
  have hfrac : x / (1 + 3 * r ^ 2) ≤ x / ((1 + x ^ 2) * (1 + 3 / 2 * x ^ 2)) := by
    rw [div_le_div_iff₀ hden2 hden1]
    nlinarith
  have hcore : (1 - (3 * ηx / (1 + ηx)) * r ^ 2) * ((1 + ηx) * x) ≤
      x + ηx * (x / (1 + 3 * r ^ 2)) := by
    have hsub : (x + ηx * (x / (1 + 3 * r ^ 2))) -
        (1 - (3 * ηx / (1 + ηx)) * r ^ 2) * ((1 + ηx) * x) =
        9 * ηx * x * r ^ 4 / (1 + 3 * r ^ 2) := by
      field_simp
      ring
    have hnonneg : 0 ≤ 9 * ηx * x * r ^ 4 / (1 + 3 * r ^ 2) := by positivity
    linarith
  nlinarith

lemma traj_prod_lower {ηx : ℝ} (hη : 0 < ηx) {bx K : ℕ} (hbx : 0 < bx)
    (paths : Fin K → Fin bx → Bool) (m : ℕ) (hm : m ≤ K) :
    (∏ k : Fin m, (1 - (3 * ηx / (1 + ηx)) * (ref ηx K k.val) ^ 2)) * ref ηx K m ≤
      iterateAux ηx (x0 ηx K) paths m := by
  induction m with
  | zero =>
    simp [iterateAux, ref, x0]
  | succ m ih =>
    have hm_lt : m < K := hm
    have hih := ih (le_of_lt hm_lt)
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last]
    obtain ⟨hpos, hle⟩ := traj_upper hη hbx paths m (le_of_lt hm_lt)
    obtain ⟨hr_pos, hr_le⟩ := ref_bounds hη K m
    have ha_le : (3 * ηx / (1 + ηx)) * (ref ηx K m) ^ 2 ≤ 3 / 4 := by
      have hη_lt : ηx / (1 + ηx) ≤ 1 := by
        rw [div_le_one (by linarith : (0 : ℝ) < 1 + ηx)]
        linarith
      have hr2 : (ref ηx K m) ^ 2 ≤ 1 / 4 := by nlinarith
      have h3 : 3 * ηx / (1 + ηx) = 3 * (ηx / (1 + ηx)) := by ring
      rw [h3]
      nlinarith
    have h1a : 0 ≤ 1 - (3 * ηx / (1 + ηx)) * (ref ηx K m) ^ 2 := by linarith
    rw [iterateAux_succ ηx (x0 ηx K) paths hm_lt]
    unfold step
    have hbatch := (batchScore_sandwich hbx (le_of_lt hpos) (paths ⟨m, hm_lt⟩)).1
    have hlow := step_lower_factor hη hpos hle hr_le
    have hnext : (1 - (3 * ηx / (1 + ηx)) * (ref ηx K m) ^ 2) *
        ((1 + ηx) * iterateAux ηx (x0 ηx K) paths m) ≤
        iterateAux ηx (x0 ηx K) paths m + ηx * batchScore (iterateAux ηx (x0 ηx K) paths m)
          (paths ⟨m, hm_lt⟩) := by
      nlinarith
    have href := ref_step hη hm_lt
    have hmul : (1 - (3 * ηx / (1 + ηx)) * (ref ηx K m) ^ 2) * ((1 + ηx) *
        ((∏ k : Fin m, (1 - (3 * ηx / (1 + ηx)) * (ref ηx K k.val) ^ 2)) * ref ηx K m)) ≤
        (1 - (3 * ηx / (1 + ηx)) * (ref ηx K m) ^ 2) *
          ((1 + ηx) * iterateAux ηx (x0 ηx K) paths m) := by
      apply mul_le_mul_of_nonneg_left _ h1a
      exact mul_le_mul_of_nonneg_left hih (by linarith)
    calc
      (∏ k : Fin m, (1 - (3 * ηx / (1 + ηx)) * (ref ηx K k.val) ^ 2)) *
          (1 - (3 * ηx / (1 + ηx)) * (ref ηx K m) ^ 2) * ref ηx K (m + 1)
        = (1 - (3 * ηx / (1 + ηx)) * (ref ηx K m) ^ 2) * ((1 + ηx) *
            ((∏ k : Fin m, (1 - (3 * ηx / (1 + ηx)) * (ref ηx K k.val) ^ 2)) * ref ηx K m)) := by
          rw [← href]
          ring
      _ ≤ (1 - (3 * ηx / (1 + ηx)) * (ref ηx K m) ^ 2) *
            ((1 + ηx) * iterateAux ηx (x0 ηx K) paths m) := hmul
      _ ≤ iterateAux ηx (x0 ηx K) paths m +
            ηx * batchScore (iterateAux ηx (x0 ηx K) paths m) (paths ⟨m, hm_lt⟩) := hnext

lemma traj_terminal_bounds {ηx : ℝ} (hη : 0 < ηx) {bx K : ℕ} (hbx : 0 < bx)
    (paths : Fin K → Fin bx → Bool) :
    (5 : ℝ) / 16 < iterate ηx (x0 ηx K) paths (Fin.last K) ∧
    iterate ηx (x0 ηx K) paths (Fin.last K) ≤ 1 / 2 := by
  have hup := (traj_upper hη hbx paths K le_rfl).2
  have hrefK : ref ηx K K = 1 / 2 := by
    unfold ref
    simp
  constructor
  · have hprod := traj_prod_lower hη hbx paths K le_rfl
    have hweier := weierstrass_prod
      (fun k : Fin K => (3 * ηx / (1 + ηx)) * (ref ηx K k.val) ^ 2)
      (fun k => by positivity)
      (fun k => by
        obtain ⟨_, hr_le⟩ := ref_bounds hη K k.val
        have hη_lt : ηx / (1 + ηx) ≤ 1 := by
          rw [div_le_one (by linarith : (0 : ℝ) < 1 + ηx)]
          linarith
        have hr2 : (ref ηx K k.val) ^ 2 ≤ 1 / 4 := by nlinarith
        have h3 : 3 * ηx / (1 + ηx) = 3 * (ηx / (1 + ηx)) := by ring
        rw [h3]
        nlinarith)
    have hsum_eq : ∑ k : Fin K, (3 * ηx / (1 + ηx)) * (ref ηx K k.val) ^ 2 =
        (3 * ηx / (1 + ηx)) * ∑ k : Fin K, (ref ηx K k.val) ^ 2 := by
      rw [← Finset.mul_sum]
    have hsum_lt : ∑ k : Fin K, (3 * ηx / (1 + ηx)) * (ref ηx K k.val) ^ 2 < 3 / 8 := by
      rw [hsum_eq]
      have hgeom := ref_geom_sum_lt hη K
      have hcoeff : 0 < 3 * ηx / (1 + ηx) := by positivity
      have hmul := mul_lt_mul_of_pos_left hgeom hcoeff
      have hcancel : (3 * ηx / (1 + ηx)) * (1 / (4 * ηx * (2 + ηx))) =
          3 / (4 * (1 + ηx) * (2 + ηx)) := by
        field_simp
      have hbound : 3 / (4 * (1 + ηx) * (2 + ηx)) < 3 / 8 := by
        rw [div_lt_div_iff₀ (by positivity : 0 < 4 * (1 + ηx) * (2 + ηx)) (by norm_num : (0 : ℝ) < 8)]
        nlinarith
      linarith
    have h58 : (5 : ℝ) / 8 < ∏ k : Fin K, (1 - (3 * ηx / (1 + ηx)) * (ref ηx K k.val) ^ 2) := by
      linarith
    unfold iterate
    simp only [Fin.val_last]
    rw [hrefK] at hprod
    linarith
  · unfold iterate
    simp only [Fin.val_last]
    rw [hrefK] at hup
    exact hup

lemma terminal_grad_gt_fifth {x : ℝ} (hlo : (5 : ℝ) / 16 < x) (hhi : x ≤ 1 / 2) :
    (1 : ℝ) / 5 < |Phi' x| := by
  unfold Phi'
  have hx : 0 < x := by linarith
  have hden : 0 < (1 + x ^ 2) ^ 2 := by positivity
  rw [abs_div, abs_neg, abs_of_pos hx, abs_of_pos hden, lt_div_iff₀ hden]
  have hsq : 1 + x ^ 2 ≤ 5 / 4 := by nlinarith
  have hsq2 : (1 + x ^ 2) ^ 2 ≤ 25 / 16 := by nlinarith
  linarith

-- Exact on-policy trajectory probability distribution and total mass = 1.

lemma batchWeight_sum_one (bx : ℕ) (x : ℝ) :
    ∑ samples : Fin bx → Bool, batchWeight x samples = 1 := by
  unfold batchWeight
  rw [← Fintype.prod_sum (fun (_ : Fin bx) (a : Bool) => pi x a)]
  simp [pi_sum_one]

lemma iterateAux_snoc_prefix (ηx : ℝ) {bx K : ℕ} (init : ℝ)
    (initPaths : Fin K → Fin bx → Bool) (lastBatch : Fin bx → Bool)
    (k : ℕ) (hk : k ≤ K) :
    iterateAux ηx init (Fin.snoc (α := fun _ => Fin bx → Bool) initPaths lastBatch) k =
      iterateAux ηx init initPaths k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk_lt : k < K := hk
    have hk_lt' : k < K + 1 := Nat.lt_succ_of_lt hk_lt
    rw [iterateAux_succ ηx init _ hk_lt', iterateAux_succ ηx init initPaths hk_lt, ih (le_of_lt hk_lt)]
    have hsnoc : Fin.snoc (α := fun _ => Fin bx → Bool) initPaths lastBatch ⟨k, hk_lt'⟩ =
        initPaths ⟨k, hk_lt⟩ := by
      have hcast : (⟨k, hk_lt'⟩ : Fin (K + 1)) = (⟨k, hk_lt⟩ : Fin K).castSucc := rfl
      rw [hcast, Fin.snoc_castSucc]
    rw [hsnoc]

lemma pathWeight_pos (ηx : ℝ) {bx K : ℕ} (init : ℝ) (paths : Fin K → Fin bx → Bool) :
    0 < pathWeight ηx init paths := by
  unfold pathWeight
  exact Finset.prod_pos (fun k _ => Finset.prod_pos (fun j _ => pi_pos _ _))

lemma pathWeight_nonneg (ηx : ℝ) {bx K : ℕ} (init : ℝ) (paths : Fin K → Fin bx → Bool) :
    0 ≤ pathWeight ηx init paths :=
  (pathWeight_pos ηx init paths).le

lemma pathWeight_snoc (ηx : ℝ) {bx K : ℕ} (init : ℝ)
    (initPaths : Fin K → Fin bx → Bool) (lastBatch : Fin bx → Bool) :
    pathWeight ηx init (Fin.snoc (α := fun _ => Fin bx → Bool) initPaths lastBatch) =
      pathWeight ηx init initPaths *
        batchWeight (iterate ηx init initPaths (Fin.last K)) lastBatch := by
  unfold pathWeight batchWeight
  rw [Fin.prod_univ_castSucc]
  congr 1
  · apply Finset.prod_congr rfl
    intro k _
    apply Finset.prod_congr rfl
    intro j _
    rw [Fin.snoc_castSucc]
    unfold iterate
    simp only [Fin.coe_castSucc]
    rw [iterateAux_snoc_prefix ηx init initPaths lastBatch k.val (le_of_lt k.isLt)]
  · apply Finset.prod_congr rfl
    intro j _
    rw [Fin.snoc_last]
    unfold iterate
    simp only [Fin.coe_castSucc, Fin.val_last]
    rw [iterateAux_snoc_prefix ηx init initPaths lastBatch K le_rfl]

def snocPairEquiv (K bx : ℕ) :
    (Fin K → Fin bx → Bool) × (Fin bx → Bool) ≃ (Fin (K + 1) → Fin bx → Bool) where
  toFun p := Fin.snoc (α := fun _ => Fin bx → Bool) p.1 p.2
  invFun f := (Fin.init f, f (Fin.last K))
  left_inv p := by
    ext k j
    · simp [Fin.init]
    · simp
  right_inv f := by
    ext k j
    refine Fin.lastCases ?_ ?_ k
    · simp
    · intro i
      simp [Fin.init]

lemma pathWeight_sum_one (ηx : ℝ) (bx K : ℕ) (init : ℝ) :
    ∑ paths : Fin K → Fin bx → Bool, pathWeight ηx init paths = 1 := by
  induction K with
  | zero =>
    have huniq : ∀ p : Fin 0 → Fin bx → Bool, pathWeight ηx init p = 1 := by
      intro p
      simp [pathWeight]
    simp [huniq]
  | succ K ih =>
    rw [← (snocPairEquiv K bx).sum_comp]
    rw [Fintype.sum_prod_type]
    have hstep : ∀ initPaths : Fin K → Fin bx → Bool,
        ∑ lastBatch : Fin bx → Bool,
          pathWeight ηx init (snocPairEquiv K bx (initPaths, lastBatch)) =
        pathWeight ηx init initPaths := by
      intro initPaths
      simp only [snocPairEquiv, Equiv.coe_fn_mk, pathWeight_snoc]
      rw [← Finset.mul_sum, batchWeight_sum_one, mul_one]
    simp_rw [hstep]
    exact ih

-- Exact expectation lower bound and terminal refutation.

lemma expectedGradNorm_eq_Phi' (ηx : ℝ) (bx K : ℕ) (init : ℝ) :
    expectedGradNorm ηx bx K init =
      ∑ paths : Fin K → Fin bx → Bool,
        pathWeight ηx init paths * |Phi' (iterate ηx init paths (Fin.last K))| := by
  unfold expectedGradNorm
  apply Finset.sum_congr rfl
  intro paths _
  rw [deriv_Phi_eq]

lemma expectedGradNorm_gt_fifth {ηx : ℝ} (hη : 0 < ηx) {bx K : ℕ} (hbx : 0 < bx) :
    (1 : ℝ) / 5 < expectedGradNorm ηx bx K (x0 ηx K) := by
  rw [expectedGradNorm_eq_Phi']
  have hsum1 : ∑ paths : Fin K → Fin bx → Bool, pathWeight ηx (x0 ηx K) paths * ((1 : ℝ) / 5) =
      (1 : ℝ) / 5 := by
    rw [← Finset.sum_mul, pathWeight_sum_one, one_mul]
  rw [← hsum1]
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro paths _
  obtain ⟨hlo, hhi⟩ := traj_terminal_bounds hη hbx paths
  exact mul_lt_mul_of_pos_left (terminal_grad_gt_fifth hlo hhi) (pathWeight_pos ηx (x0 ηx K) paths)

theorem frl220_refutation :
    ¬ ∃ (ηx ηy : ℝ) (bx by_ K : ℕ),
      0 < ηx ∧ 0 < ηy ∧ 0 < bx ∧ 0 < by_ ∧ 0 < K ∧
      ∀ init : ℝ, Phi init - sInf (Set.range Phi) ≤ 1 →
        expectedGradNorm ηx bx K init ≤ 1 / 5 := by
  rintro ⟨ηx, _ηy, bx, _by, K, hηx, _hηy, hbx, _hby, _hK, hbound⟩
  have hle := hbound (x0 ηx K) (Phi_subopt_le_one (x0 ηx K))
  have hgt := expectedGradNorm_gt_fifth (K := K) hηx hbx
  linarith

end

end FrontierRL.Curriculum220

namespace FrontierRL.Curriculum220.Certificate

def admissible : Prop :=
  (∀ x a, (1 : ℝ) / 4 ≤ pi x a ∧ pi x a ≤ 3 / 4) ∧
  (∀ x, pi x true + pi x false = 1) ∧
  (∀ a, |reward a| ≤ 1) ∧
  teacherInit ∈ Delta1 ∧
  (∀ y ∈ Delta1, y = teacherInit) ∧
  (∀ z : Fin 1 → ℝ, ∀ y ∈ Delta1,
    ∑ i : Fin 1, (teacherInit i - z i) ^ 2 ≤ ∑ i : Fin 1, (y i - z i) ^ 2)

theorem checkedInstance : admissible :=
  ⟨pi_bounds, pi_sum_one, abs_reward_le_one, teacherInit_mem,
    fun _ hy => delta1_unique hy, teacher_proj_unique⟩

def regularity : Prop :=
  (∀ x a, HasDerivAt (fun z => pi z a) (pi' x a) x) ∧
  (∀ x a, HasDerivAt (fun z => pi' z a) (pi'' x a) x) ∧
  (∀ x a, |pi' x a| ≤ 1) ∧
  (∀ x a, |pi'' x a| ≤ 1) ∧
  (∀ a, LipschitzWith 1 (fun x => pi x a)) ∧
  (∀ a, LipschitzWith 1 (fun x => pi' x a)) ∧
  (∀ a, LipschitzWith 1 (fun x => deriv (fun z => pi z a) x))

theorem checkedRegularity : regularity :=
  ⟨hasDerivAt_pi, hasDerivAt_pi', abs_pi'_le_one, abs_pi''_le_one,
    lipschitz_pi, lipschitz_pi', lipschitz_deriv_pi⟩

def objectiveAndScore : Prop :=
  (∀ x, Phi x = sSup { v : ℝ | ∃ y : ℝ, 1 ≤ y ∧ y ≤ 1 ∧ v = -y * J x + 1 * (-(y * Real.log y)) }) ∧
  (∀ x, Phi x = -J x) ∧
  (∀ x, HasDerivAt Phi (Phi' x) x) ∧
  (∀ x, Phi' x = -x / (1 + x ^ 2) ^ 2) ∧
  sInf (Set.range Phi) = -(1 : ℝ) / 2 ∧
  (∀ x, Phi x - sInf (Set.range Phi) ≤ 1) ∧
  (∀ x a, HasDerivAt (fun z => Real.log (pi z a)) (scoreLog x a) x) ∧
  (∀ x a, scoreEst x a = deriv (fun z => Real.log (pi z a)) x * reward a) ∧
  (∀ x, scoreEst x true = x / ((1 + x ^ 2) * (1 + 3 / 2 * x ^ 2))) ∧
  (∀ x, scoreEst x false = x / ((1 + x ^ 2) * (1 + 1 / 2 * x ^ 2))) ∧
  (∀ x, pi x true * scoreEst x true + pi x false * scoreEst x false = deriv J x)

theorem checkedObjectiveAndScore : objectiveAndScore :=
  ⟨Phi_eq_scalar_sSup, Phi_eq_neg_J, hasDerivAt_Phi, fun _ => rfl, sInf_range_Phi,
    Phi_subopt_le_one, hasDerivAt_log_pi_scoreLog, fun _ _ => rfl,
    scoreEst_true, scoreEst_false, scoreEst_unbiased⟩

def pathwiseEnvelope : Prop :=
  ∀ (ηx : ℝ) (bx K : ℕ), 0 < ηx → 0 < bx → 0 < K →
    ∀ paths : Fin K → Fin bx → Bool,
      (5 : ℝ) / 16 < iterate ηx (x0 ηx K) paths (Fin.last K) ∧
      iterate ηx (x0 ηx K) paths (Fin.last K) ≤ 1 / 2 ∧
      (1 : ℝ) / 5 < |Phi' (iterate ηx (x0 ηx K) paths (Fin.last K))| ∧
      (1 : ℝ) / 5 < |deriv Phi (iterate ηx (x0 ηx K) paths (Fin.last K))|

theorem checkedPathwiseEnvelope : pathwiseEnvelope := by
  intro ηx bx K hη hbx _hK paths
  obtain ⟨hlo, hhi⟩ := traj_terminal_bounds hη hbx paths
  have hg := terminal_grad_gt_fifth hlo hhi
  refine ⟨hlo, hhi, hg, ?_⟩
  rw [deriv_Phi_eq]
  exact hg

def trajectoryLaw : Prop :=
  ∀ (ηx : ℝ) (bx K : ℕ) (init : ℝ),
    (∀ paths : Fin K → Fin bx → Bool, iterate ηx init paths 0 = init) ∧
    (∀ paths : Fin K → Fin bx → Bool, ∀ k : Fin K,
      iterate ηx init paths k.succ =
        iterate ηx init paths k.castSucc +
          ηx * batchScore (iterate ηx init paths k.castSucc) (paths k)) ∧
    (∀ paths : Fin K → Fin bx → Bool, 0 ≤ pathWeight ηx init paths) ∧
    (∑ paths : Fin K → Fin bx → Bool, pathWeight ηx init paths) = 1

theorem checkedTrajectoryLaw : trajectoryLaw :=
  fun ηx bx K init =>
    ⟨iterate_zero ηx init, iterate_succ ηx init,
      pathWeight_nonneg ηx init, pathWeight_sum_one ηx bx K init⟩

def expectationLowerBound : Prop :=
  ∀ (ηx : ℝ) (bx K : ℕ), 0 < ηx → 0 < bx → 0 < K →
    Phi (x0 ηx K) - sInf (Set.range Phi) ≤ 1 ∧
    (1 : ℝ) / 5 < expectedGradNorm ηx bx K (x0 ηx K) ∧
    (1 : ℝ) / 5 < ∑ paths : Fin K → Fin bx → Bool,
      pathWeight ηx (x0 ηx K) paths * |Phi' (iterate ηx (x0 ηx K) paths (Fin.last K))|

theorem checkedExpectationLowerBound : expectationLowerBound := by
  intro ηx bx K hη hbx _hK
  have hgt := expectedGradNorm_gt_fifth (K := K) hη hbx
  refine ⟨Phi_subopt_le_one (x0 ηx K), hgt, ?_⟩
  rwa [← expectedGradNorm_eq_Phi']

def disproof : Prop :=
  ¬ ∃ (ηx ηy : ℝ) (bx by_ K : ℕ),
    0 < ηx ∧ 0 < ηy ∧ 0 < bx ∧ 0 < by_ ∧ 0 < K ∧
    ∀ init : ℝ, Phi init - sInf (Set.range Phi) ≤ 1 →
      expectedGradNorm ηx bx K init ≤ 1 / 5

theorem checkedDisproof : disproof := frl220_refutation

end FrontierRL.Curriculum220.Certificate

-- Public target comparisons and axiom reports.
example : FrontierRL.Curriculum220.Certificate.admissible := FrontierRL.Curriculum220.Certificate.checkedInstance
#print axioms FrontierRL.Curriculum220.Certificate.checkedInstance
example : FrontierRL.Curriculum220.Certificate.regularity := FrontierRL.Curriculum220.Certificate.checkedRegularity
#print axioms FrontierRL.Curriculum220.Certificate.checkedRegularity
example : FrontierRL.Curriculum220.Certificate.objectiveAndScore := FrontierRL.Curriculum220.Certificate.checkedObjectiveAndScore
#print axioms FrontierRL.Curriculum220.Certificate.checkedObjectiveAndScore
example : FrontierRL.Curriculum220.Certificate.pathwiseEnvelope := FrontierRL.Curriculum220.Certificate.checkedPathwiseEnvelope
#print axioms FrontierRL.Curriculum220.Certificate.checkedPathwiseEnvelope
example : FrontierRL.Curriculum220.Certificate.trajectoryLaw := FrontierRL.Curriculum220.Certificate.checkedTrajectoryLaw
#print axioms FrontierRL.Curriculum220.Certificate.checkedTrajectoryLaw
example : FrontierRL.Curriculum220.Certificate.expectationLowerBound := FrontierRL.Curriculum220.Certificate.checkedExpectationLowerBound
#print axioms FrontierRL.Curriculum220.Certificate.checkedExpectationLowerBound
example : FrontierRL.Curriculum220.Certificate.disproof := FrontierRL.Curriculum220.Certificate.checkedDisproof
#print axioms FrontierRL.Curriculum220.Certificate.checkedDisproof

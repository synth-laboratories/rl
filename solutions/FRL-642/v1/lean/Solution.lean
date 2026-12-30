import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Whole-episode tests for a diffusion advantage

The pathwise part of the argument after concentration. A block supplies
a linear functional, a response, and a radius. Candidates must pass all
earlier tests. A determinant estimate bounds the number of crossings.

The stochastic control, conditional concentration, and construction of
the coupled diffusions are in the accompanying paper.
-/

namespace MeshCritic
noncomputable section
open Finset Matrix
open scoped Classical

/-- Adding an outer product supported in a single row. -/
def one_row_stmt : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (i : I) (w : I → ℝ),
    (1 + vecMulVec (Pi.single i 1) w).det = 1 + w i

theorem one_row : one_row_stmt := by
  intro I _ _ i w
  let E : Matrix I I ℝ := 1
  have he : E + vecMulVec (Pi.single i 1) w = E.updateRow i (E i + w) := by
    ext j k
    by_cases hj : j = i
    · subst j
      simp only [Matrix.add_apply, vecMulVec_apply, Pi.single_eq_same, one_mul,
        updateRow_self, Pi.add_apply]
    rw [Matrix.add_apply, vecMulVec_apply, Pi.single_eq_of_ne hj, zero_mul,
      add_zero, updateRow_ne hj]
  change (E + vecMulVec (Pi.single i 1) w).det = _
  rw [he, ← cramer_transpose_apply]
  simp [E]

/-- The full rank-one determinant formula at identity, by changing one basis vector. -/
def det_rank_stmt : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (u v : I → ℝ), (1 + vecMulVec u v).det = 1 + v ⬝ᵥ u

theorem det_rank : det_rank_stmt := by
  intro I _ _ u v
  by_cases h : u = 0
  · subst u
    have he : vecMulVec (0 : I → ℝ) v = 0 := by
      ext i j
      simp
    rw [he, add_zero, det_one, dotProduct_zero, add_zero]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  change u i ≠ 0 at hi
  let P := (1 : Matrix I I ℝ).updateCol i u
  have hd : P.det = u i := by
    unfold P
    rw [← cramer_apply, cramer_one]
    rfl
  have hp : P.col i = u := by
    funext j
    exact updateCol_self
  have hw : (v ᵥ* P) i = v ⬝ᵥ u := congrArg (fun y => v ⬝ᵥ y) hp
  have he : (1 + vecMulVec u v)*P =
      P*(1 + vecMulVec (Pi.single i 1) (v ᵥ* P)) := by
    rw [add_mul, one_mul, mul_add, mul_one, vecMulVec_mul, mul_vecMulVec,
      mulVec_single_one, hp]
  have hm := congrArg Matrix.det he
  rw [det_mul, det_mul, one_row, hw, hd, mul_comm (u i)] at hm
  exact mul_right_cancel₀ hi hm

def det_step_stmt : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℝ) (x z : I → ℝ), A *ᵥ z = x →
    (A + vecMulVec x x).det = A.det * (1 + x ⬝ᵥ z)

theorem det_step : det_step_stmt := by
  intro I _ _ A x z hz
  have he : A*(1 + vecMulVec z x) = A + vecMulVec x x := by
    rw [mul_add, mul_one, mul_vecMulVec, hz]
  rw [← he, det_mul, det_rank]

/-- Prefix information, in the coordinates of the normalized tests. -/
def info {I : Type} [DecidableEq I] (x : ℕ → I → ℝ) : ℕ → Matrix I I ℝ
  | 0 => 1
  | n+1 => info x n + vecMulVec (x n) (x n)

def rank_form_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (x u v : I → ℝ),
    u ⬝ᵥ (vecMulVec x x *ᵥ v) = (x ⬝ᵥ u) * (x ⬝ᵥ v)

theorem rank_form : rank_form_stmt := by
  intro I _ x u v
  have h : vecMulVec x x *ᵥ v = (x ⬝ᵥ v) • x := by
    funext i
    change (∑ j, (x i * x j) * v j) = (∑ j, x j*v j) * x i
    rw [sum_mul]
    exact sum_congr rfl fun j _ => by ring
  rw [h, dotProduct_smul, smul_eq_mul, dotProduct_comm u x, mul_comm]

def form_stmt : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (x : ℕ → I → ℝ) (n : ℕ) (u v : I → ℝ),
    u ⬝ᵥ (info x n *ᵥ v) = u ⬝ᵥ v + ∑ j ∈ range n, (x j ⬝ᵥ u)*(x j ⬝ᵥ v)

theorem form : form_stmt := by
  intro I _ _ x n u v
  induction n with
  | zero => simp [info]
  | succ n ih =>
    rw [info, add_mulVec, dotProduct_add, ih, rank_form, sum_range_succ, add_assoc]

def exchange_stmt : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (x : ℕ → I → ℝ) (n : ℕ) (u v : I → ℝ),
    u ⬝ᵥ (info x n *ᵥ v) = v ⬝ᵥ (info x n *ᵥ u)

theorem exchange : exchange_stmt := by
  intro I _ _ x n u v
  rw [form, form, dotProduct_comm u v]
  exact congrArg _ (sum_congr rfl fun i _ => mul_comm (x i ⬝ᵥ u) (x i ⬝ᵥ v))

def info_nonneg_stmt : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (x : ℕ → I → ℝ) (n : ℕ) (v : I → ℝ),
    0 ≤ v ⬝ᵥ (info x n *ᵥ v)

theorem info_nonneg : info_nonneg_stmt := by
  intro I _ _ x n v
  rw [form]
  exact add_nonneg (sum_nonneg fun i _ => mul_self_nonneg (v i))
    (sum_nonneg fun j _ => mul_self_nonneg _)

def past_cost_stmt : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (x : ℕ → I → ℝ) (n : ℕ) (v : I → ℝ),
    v ⬝ᵥ v ≤ 4 → (∀ j < n, |x j ⬝ᵥ v| ≤ 2) →
    v ⬝ᵥ (info x n *ᵥ v) ≤ 4*((n:ℝ)+1)

theorem past_cost : past_cost_stmt := by
  intro I _ _ x n v hv h
  have hm : (∑ j ∈ range n, (x j ⬝ᵥ v)*(x j ⬝ᵥ v)) ≤ ∑ _j ∈ range n, (4:ℝ) := by
    refine sum_le_sum (fun j hj => ?_)
    have hb := pow_le_pow_left₀ (abs_nonneg _) (h j (mem_range.mp hj)) 2
    rw [sq_abs] at hb
    linarith
  rw [sum_const, card_range, nsmul_eq_mul] at hm
  rw [form]
  linarith

/-- Test the nonnegative form on v minus a multiple of the normal equation solution. -/
def leverage_stmt : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (x : ℕ → I → ℝ) (n : ℕ) (v z : I → ℝ)
    {t : ℝ}, 0 < t → info x n *ᵥ z = x n →
    v ⬝ᵥ (info x n *ᵥ v) ≤ 4*t^2 → 4*t < x n ⬝ᵥ v →
    4 < x n ⬝ᵥ z

theorem leverage : leverage_stmt := by
  intro I _ _ x n v z t ht hz hv hx
  have h := info_nonneg x n (v - t • z)
  rw [mulVec_sub, mulVec_smul, hz, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, exchange x n z v, hz, dotProduct_comm v (x n), dotProduct_comm z (x n)] at h
  apply lt_of_mul_lt_mul_left _ (sq_nonneg t)
  linarith only [h, hv, mul_lt_mul_of_pos_left hx ht]

/-- Geometric growth in the number of completed crossings. -/
def expansion_stmt : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (x v : ℕ → I → ℝ) {K : ℕ} {t : ℝ},
    0 < t → t^2 = (K:ℝ) →
    (∀ i < K, v i ⬝ᵥ v i ≤ 4) →
    (∀ i < K, ∀ j < i, |x j ⬝ᵥ v i| ≤ 2) →
    (∀ i < K, 4*t < x i ⬝ᵥ v i) →
    ∀ n ≤ K, (5:ℝ)^n ≤ (info x n).det

theorem expansion : expansion_stmt := by
  intro I _ _ x v K t ht hs hnorm hpast hdiag n hn
  induction n with
  | zero => simp [info]
  | succ n ih =>
    have hn' : n < K := hn
    have h1 := ih (Nat.le_of_lt hn')
    have hd : 0 < (info x n).det := lt_of_lt_of_le (by positivity) h1
    let z := (info x n)⁻¹ *ᵥ x n
    have hz : info x n *ᵥ z = x n := by
      unfold z
      rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd.ne'), one_mulVec]
    have hv : v n ⬝ᵥ (info x n *ᵥ v n) ≤ 4*t^2 := by
      apply (past_cost x n (v n) (hnorm n hn') (hpast n hn')).trans
      have hc : (n:ℝ)+1 ≤ (K:ℝ) := by exact_mod_cast hn
      linarith only [hs, hc]
    have h2 := leverage x n (v n) z ht hz hv (hdiag n hn')
    rw [info, det_step _ _ _ hz, pow_succ]
    exact mul_le_mul h1 (by linarith only [h2]) (by norm_num) hd.le

def entry_stmt : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (x : ℕ → I → ℝ) (n : ℕ) (i j : I),
    info x n i j = (if i = j then 1 else 0) + ∑ a ∈ range n, x a i * x a j

theorem entry : entry_stmt := by
  intro I _ _ x n i j
  induction n with
  | zero => simp [info, Matrix.one_apply]
  | succ n ih =>
    rw [info, Matrix.add_apply, ih, vecMulVec_apply, sum_range_succ, add_assoc]

/-- Coordinate energy alone suffices to bound every entry. -/
def entry_control_stmt : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (x : ℕ → I → ℝ) (n : ℕ) {B : ℝ},
    (∀ i, ∑ a ∈ range n, (x a i)^2 ≤ B-1) →
    ∀ i j, |info x n i j| ≤ B

theorem entry_control : entry_control_stmt := by
  intro I _ _ x n B h i j
  have he : (∑ a ∈ range n, |x a i*x a j|) ≤
      ∑ a ∈ range n, ((x a i)^2+(x a j)^2)/2 := by
    refine sum_le_sum fun a _ => ?_
    rw [abs_le]
    constructor <;> linarith only [sq_nonneg (x a i+x a j), sq_nonneg (x a i-x a j)]
  rw [← sum_div, sum_add_distrib] at he
  have h1 := (abs_sum_le_sum_abs (fun a => x a i*x a j) (range n)).trans he
  rw [entry]
  refine (abs_add_le _ _).trans ?_
  split <;> norm_num <;> linarith only [h1, h i, h j]

def permutation_count_stmt : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card (Equiv.Perm I) ≤ (Fintype.card I)^(Fintype.card I)

theorem permutation_count : permutation_count_stmt := by
  intro I _ _
  have hi : Function.Injective (fun e : Equiv.Perm I => (e : I → I)) := by
    intro f g h
    exact Equiv.ext (congrFun h)
  have h := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_fun] at h
  exact h

/-- A deliberately coarse upper bound using the permutation expansion. -/
def det_ceiling_stmt : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℝ) {B : ℝ},
    0 ≤ B → (∀ i j, |A i j| ≤ B) →
    A.det ≤ ((Fintype.card I:ℝ)*B)^(Fintype.card I)

theorem det_ceiling : det_ceiling_stmt := by
  intro I _ _ A B hb ha
  let D := Fintype.card I
  rw [Matrix.det_apply']
  calc
    _ ≤ ∑ _p : Equiv.Perm I, B^D := by
      refine sum_le_sum fun p _ => ?_
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_unit_intCast, one_mul, Finset.abs_prod]
      have h : (∏ i, |A (p i) i|) ≤ ∏ _i : I, B :=
        prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => ha (p i) i)
      rw [prod_const, card_univ] at h
      exact h
    _ ≤ _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, mul_pow]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (permutation_count (I := I))

def strict_ceiling_stmt : Prop :=
  ∀ {B : ℝ} {D K : ℕ}, 0 < K → (D:ℝ) ≤ B → B^D ≤ (2:ℝ)^K →
    ((D:ℝ)*B)^D < (5:ℝ)^K

theorem strict_ceiling : strict_ceiling_stmt := by
  intro B D K hk hd hb
  have hp : 0 ≤ B := le_trans (Nat.cast_nonneg D) hd
  calc
    _ ≤ (B*B)^D :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hd hp) _
    _ ≤ ((2:ℝ)^K)*((2:ℝ)^K) := by
      rw [mul_pow]
      exact mul_self_le_mul_self (by positivity) hb
    _ < _ := by
      rw [← mul_pow]
      exact pow_lt_pow_left₀ (by norm_num) (by norm_num) hk.ne'

def score {I : Type} [Fintype I] (x : ℕ → I → ℝ) (y : ℕ → ℝ)
    (i : ℕ) (p : I → ℝ) := x i ⬝ᵥ p - y i

/--
A normalized log with n blocks. The true and current residuals use the
same data, and an update is required at every nonfinal block.
-/
structure Tests {I : Type} [Fintype I] (x p : ℕ → I → ℝ) (y : ℕ → ℝ)
    (truth : I → ℝ) (n : ℕ) (t B : ℝ) : Prop where
  energy : ∀ j, ∑ i ∈ range n, (x i j)^2 ≤ B - 1
  bounded : ∀ i < n, (p i - truth) ⬝ᵥ (p i - truth) ≤ 4
  correct : ∀ i < n, |score x y i truth| ≤ 1
  retained : ∀ i < n, ∀ j < i, |score x y j (p i)| ≤ 1
  crossed : ∀ i, i+1 < n → 1+4*t < score x y i (p i)

/-- Block bound without presupposing the number of crossings. -/
def blocks_stmt : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (x p : ℕ → I → ℝ) (y : ℕ → ℝ)
    (truth : I → ℝ) {n K : ℕ} {t B : ℝ},
    0 < K → 0 < t → t^2 = (K:ℝ) →
    (Fintype.card I:ℝ) ≤ B → B^Fintype.card I ≤ (2:ℝ)^K →
    Tests x p y truth n t B → n ≤ K

theorem blocks : blocks_stmt := by
  intro I _ _ x p y truth n K t B hk ht hs hd hb htst
  by_contra! hn
  have hp : 0 ≤ B := le_trans (Nat.cast_nonneg _) hd
  have he : ∀ j, ∑ i ∈ range K, (x i j)^2 ≤ B - 1 := by
    intro j
    apply le_trans _ (htst.energy j)
    exact sum_le_sum_of_subset_of_nonneg (range_mono hn.le) (fun i _ _ => sq_nonneg _)
  have h1 := (det_ceiling (info x K) hp (entry_control x K he)).trans_lt
    (strict_ceiling hk hd hb)
  apply (not_le.mpr h1)
  apply expansion x (fun i => p i - truth) ht hs _ _ _ K le_rfl
  · exact fun i hi => htst.bounded i (hi.trans hn)
  · intro i hi j hj
    have h2 := abs_le.mp (htst.correct j (hj.trans (hi.trans hn)))
    have h3 := abs_le.mp (htst.retained i (hi.trans hn) j hj)
    unfold score at h2 h3
    rw [dotProduct_sub, abs_le]
    constructor <;> linarith
  · intro i hi
    have h2 := (abs_le.mp (htst.correct i (hi.trans hn))).2
    have h3 := htst.crossed i (by omega)
    unfold score at h2 h3
    rw [dotProduct_sub]
    linarith

/-- If the length of block i is l i squared, its test has radius band C e (l i). -/
def band (C e l : ℝ) := C*l + e*l^2

def normalize_energy_stmt : Prop :=
  ∀ {C e R F l z : ℝ}, 1 ≤ C → 0 ≤ e → 0 ≤ R → 0 ≤ F → 0 < l →
    |z| ≤ F*l^2 → (R*z/band C e l)^2 ≤ (R*F)^2*l^2

theorem normalize_energy : normalize_energy_stmt := by
  intro C e R F l z hc he hr hf hl hz
  have hb : l ≤ band C e l := by
    unfold band
    linarith only [mul_le_mul_of_nonneg_right hc hl.le, mul_nonneg he (sq_nonneg l)]
  have hp := hl.trans_le hb
  have hu : |R*z/band C e l| ≤ R*F*l := by
    rw [abs_div, abs_of_pos hp, abs_mul, abs_of_nonneg hr, div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left hz hr,
      mul_le_mul_of_nonneg_left hb (show 0 ≤ R*F*l by positivity)]
  have hs := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs, mul_pow] at hs
  exact hs

def root_sum_stmt : Prop :=
  ∀ (l : ℕ → ℝ) {n K : ℕ} {t r : ℝ}, n ≤ K → 0 ≤ t → 0 ≤ r →
    t^2 = (K:ℝ) → ∑ i ∈ range n, (l i)^2 = r^2 →
    ∑ i ∈ range n, l i ≤ t*r

theorem root_sum : root_sum_stmt := by
  intro l n K t r hn ht hr hs hm
  have h := sum_mul_sq_le_sq_mul_sq (range n) (fun _ => (1:ℝ)) l
  simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, hm] at h
  have h1 : (n:ℝ) ≤ (K:ℝ) := by exact_mod_cast hn
  have hx : (∑ i ∈ range n, l i)^2 ≤ (t*r)^2 := by
    rw [mul_pow, hs]
    exact h.trans (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
  nlinarith only [hx, mul_nonneg ht hr]

def one_block_stmt : Prop :=
  ∀ {C e U η t l a g : ℝ}, 0 ≤ C → 0 ≤ e → 1 ≤ t → 0 ≤ l →
    a * band C e l ≤ (1+4*t)*band C e l + U →
    g ≤ η*l^2 + a * band C e l + C*l →
    g ≤ (η+5*t*e)*l^2 + (6*C*t)*l + U

theorem one_block : one_block_stmt := by
  intro C e U η t l a g hc he ht hl ha hg
  unfold band at *
  linarith only [ha,hg,mul_le_mul_of_nonneg_right ht (mul_nonneg hc hl),
    mul_le_mul_of_nonneg_right ht (mul_nonneg he (sq_nonneg l))]

/-- Realized data and conditional gaps at the block scale. Concentration is external. -/
def regret_stmt : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (x p : ℕ → I → ℝ) (y : ℕ → ℝ)
    (truth : I → ℝ) (l gap : ℕ → ℝ)
    {n K : ℕ} {t B r C e U η : ℝ},
    0 < K → 1 ≤ t → t^2 = (K:ℝ) → 0 ≤ r → 0 ≤ C → 0 ≤ e → 0 ≤ U →
    (Fintype.card I:ℝ) ≤ B → B^Fintype.card I ≤ (2:ℝ)^K →
    Tests x p y truth n t B →
    (∀ i < n, 0 ≤ l i) → ∑ i ∈ range n, (l i)^2 = r^2 →
    (∀ i < n, score x y i (p i) * band C e (l i) ≤
      (1+4*t)*band C e (l i) + U) →
    (∀ i < n, gap i ≤ η*(l i)^2 + score x y i (p i)*band C e (l i) + C*l i) →
    n ≤ K ∧ ∑ i ∈ range n, gap i ≤ η*r^2 + 5*t*e*r^2 + 6*C*K*r + K*U

theorem regret : regret_stmt := by
  intro I _ _ x p y truth l gap n K t B r C e U η hk ht hs hr hc he hu hd hb
    htest hl hm ha hg
  have hp : 0 < t := by linarith
  have hn := blocks x p y truth hk hp hs hd hb htest
  refine ⟨hn, ?_⟩
  have hlr := root_sum l hn hp.le hr hs hm
  have hsums : (∑ i ∈ range n, gap i) ≤
      ∑ i ∈ range n, ((η+5*t*e)*(l i)^2 + (6*C*t)*l i + U) := by
    refine sum_le_sum fun i hi => ?_
    have h := mem_range.mp hi
    exact one_block hc he ht (hl i h) (ha i h) (hg i h)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hm, sum_const,
    card_range, nsmul_eq_mul] at hsums
  have hnc : (n:ℝ) ≤ (K:ℝ) := by exact_mod_cast hn
  have ht1 := mul_le_mul_of_nonneg_left hlr (show 0 ≤ 6*C*t by positivity)
  have ht2 := mul_le_mul_of_nonneg_right hnc hu
  linarith only [hsums, ht1, ht2, congrArg (fun z => 6*C*z*r) hs]

/-- The inequalities for the number of blocks are consistent with a genuine crossing. -/
def second_candidate_stmt : Prop :=
  ∃ (x p : ℕ → Unit → ℝ) (y : ℕ → ℝ) (truth : Unit → ℝ),
    Tests x p y truth 2 4 401 ∧ 1+4*(4:ℝ) < score x y 0 (p 0)

theorem second_candidate : second_candidate_stmt := by
  let x : ℕ → Unit → ℝ := fun i _ => if i = 0 then 20 else 0
  let p : ℕ → Unit → ℝ := fun i _ => if i = 0 then 1 else 0
  refine ⟨x, p, fun _ => 0, fun _ => 0, ?_, ?_⟩
  · constructor
    · intro j
      norm_num [sum_range_succ, x]
    · intro i _
      by_cases h : i = 0 <;> norm_num [p, h, dotProduct]
    · intro i _
      simp [score, dotProduct]
    · intro i _ j hj
      have hi : i ≠ 0 := by omega
      simp [score, p, hi, dotProduct]
    · intro i hi
      have hz : i = 0 := by omega
      subst i
      norm_num [score, dotProduct, p, x]
  · norm_num [score, dotProduct, p, x]

/-! ## Integration and action hold estimates -/

def weighted_error_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (weight value proxy : I → ℝ)
    {h e : ℝ}, 0 ≤ e → (∑ i, |weight i|) ≤ 2*h →
    (∀ i, |value i - proxy i| ≤ e) →
    |(∑ i, weight i * value i) - ∑ i, weight i * proxy i| ≤ 2*h*e

theorem weighted_error : weighted_error_stmt := by
  intro I _ w f p h e he hw hf
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i, |w i| * e := by
      refine sum_le_sum fun i _ => ?_
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (hf i) (abs_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hw he

/-- Polynomial exactness is only needed for the chosen approximant. -/
def quadrature_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (weight value proxy : I → ℝ)
    {h e target proxyIntegral : ℝ}, 0 ≤ e →
    (∑ i, |weight i|) ≤ 2*h → (∀ i, |value i - proxy i| ≤ e) →
    ∑ i, weight i * proxy i = proxyIntegral →
    |proxyIntegral-target| ≤ h*e →
    |(∑ i, weight i * value i) - target| ≤ 3*h*e

theorem quadrature : quadrature_stmt := by
  intro I _ w f p h e a b he hw hf hp ha
  have hx := weighted_error w f p he hw hf
  rw [hp] at hx
  have ht := abs_sub_le (∑ i, w i * f i) b a
  linarith

def fill_grid_stmt : Prop :=
  ∀ {peak node m j : ℝ}, 0 ≤ peak → 0 < m → 8*j^3 ≤ m →
    peak - node ≤ 4*j^3*peak/m → peak ≤ 2*node

theorem fill_grid : fill_grid_stmt := by
  intro peak node m j hp hm hj hg
  have h : 4*j^3*peak/m ≤ peak/2 := by
    rw [div_le_iff₀ hm]
    linarith only [mul_le_mul_of_nonneg_right hj hp]
  linarith

def bias_factor_stmt : Prop :=
  ∀ {t a : ℝ} {j : ℕ}, 0 ≤ a → a ≤ 1/2 →
    t ≤ 2^j → t * a^(j+1) ≤ a

theorem bias_factor : bias_factor_stmt := by
  intro t a j ha hu hj
  have h := mul_le_mul hj (pow_le_pow_left₀ ha hu j) (pow_nonneg ha _) (by positivity)
  rw [← mul_pow] at h
  norm_num at h
  rw [pow_succ, ← mul_assoc]
  simpa using mul_le_mul_of_nonneg_right h ha

def moment (v q y : ℝ) := v + q - y

def optimistic_gap_stmt : Prop :=
  ∀ {v trueStart policyValue q y e f : ℝ},
    trueStart ≤ v → |q| ≤ e → |y-policyValue| ≤ f →
    trueStart - policyValue ≤ moment v q y + (e+f)

theorem optimistic_gap : optimistic_gap_stmt := by
  intro v v0 val q y e f hv hq hy
  unfold moment
  linarith only [hv,(abs_le.mp hq).1,(abs_le.mp hy).2]

def approximation_stmt : Prop :=
  ∀ {start v q actual y a b ε : ℝ}, |v-start| ≤ a → |q-actual| ≤ b →
    |moment start actual y| ≤ ε → |moment v q y| ≤ ε+a+b

theorem approximation : approximation_stmt := by
  intro start v q actual y a b ε hv hq he
  unfold moment at *
  rw [abs_le] at hv hq he ⊢
  constructor <;> linarith

/-! ## Algebra of the two grid experiments -/

def angle_variance_stmt : Prop :=
  ∀ {s c : ℝ}, 0 ≤ s → s ≤ 1 → -1 ≤ c → c ≤ 1 →
    (1-s^2*c)/2 - s*((1-c)/2) = (1-s)*(1+s*c)/2 ∧
    0 ≤ (1-s)*(1+s*c)/2

theorem angle_variance : angle_variance_stmt := by
  intro s c hs hu hc _
  constructor
  · ring
  have h : 0 ≤ 1+s*c := by linarith only [hu, mul_le_mul_of_nonneg_left hc hs]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hu) h) (by norm_num)

def moving_target_stmt : Prop :=
  ∀ u w σ s ρ v h : ℝ, w = 1-u^2 →
    (-ρ*w-(v-h)^2)/8+((σ^2*u+s)*w+σ^2/2*(-2*u*(1-u^2)))/8 =
      (w*(s-ρ)-(v-h)^2)/8

theorem moving_target : moving_target_stmt := by
  intro u w σ s ρ v h hw
  rw [hw]
  ring

def sampled_drift_stmt : Prop :=
  ∀ u w b s ρ : ℝ, (w*(u-ρ+s-b)+b*w+(-2*u*w)/2)/8 = w*(s-ρ)/8

theorem sampled_drift : sampled_drift_stmt := by
  intro u w b s ρ
  ring

def shift (s r : ℝ) := -s/((1+s)*r)

/-- The normalized oscillatory integral explains the endpoint choice. -/
def endpoint_stmt : Prop :=
  ∀ {s r : ℝ}, 0 < 1+s → 0 < r → ∀ I : ℝ,
    (1+s)*(I + shift s r*(r*I)) = I

theorem endpoint : endpoint_stmt := by
  intro s r hs hr I
  unfold shift
  field_simp
  ring

def clock_positive_stmt : Prop :=
  ∀ {s r : ℝ}, 0 < r → 1/2 ≤ 1+s → |s| ≤ r/8 →
    ∀ z : ℝ, |z| ≤ 1 →
      3/4 ≤ 1+shift s r*z ∧ 1+shift s r*z ≤ 5/4

theorem clock_positive : clock_positive_stmt := by
  intro s r hr hs ha z hz
  have hp : 0 < 1+s := by linarith
  have hv : |shift s r| ≤ 1/4 := by
    unfold shift
    rw [abs_div, abs_neg, abs_of_pos (mul_pos hp hr), div_le_iff₀ (mul_pos hp hr)]
    linarith only [ha, mul_le_mul_of_nonneg_right hs hr.le]
  have h := mul_le_mul hv hz (abs_nonneg _) (by norm_num)
  rw [← abs_mul, mul_one, abs_le] at h
  constructor <;> linarith

/-- Differentiating the shear adds c g H''/2, while the tail drift cancels the variance. -/
def shear_stmt : Prop :=
  ∀ {g g' c s : ℝ}, g'-c*g/2 = 1+s-c →
    ∀ B H deriv β slope : ℝ,
      let var := c*(1+(g*deriv)^2)
      slope*(-B+c*H+g'*H+c*g*(-H)/2+var*β/2)+var*(-β*slope)/2 =
        slope*(-B+(1+s)*H)

theorem shear : shear_stmt := by
  intro g g' c s hg B H deriv β slope
  dsimp only
  linear_combination slope*H*hg

def hidden_gap_stmt : Prop :=
  ∀ {s ρ H : ℝ}, 0 ≤ 1+s → s ≤ ρ/2 → H ≤ 1 →
    ∀ w : ℝ, 0 ≤ w → w*(ρ/2) ≤ -(w*(-(1+ρ)+(1+s)*H))

theorem hidden_gap : hidden_gap_stmt := by
  intro s ρ H hs hρ hh w hw
  have h : ρ/2 ≤ -(-(1+ρ)+(1+s)*H) := by
    linarith only [hρ, mul_le_mul_of_nonneg_left hh hs]
  simpa only [mul_neg] using mul_le_mul_of_nonneg_left h hw

/-! ## An adaptive search on the common transition

For fixed seeds the state can contain the complete observed history.
Time can include episode resets. The equality premise is needed only
on reference trajectories when the queried index misses the hidden one.
-/

def path {S I : Type} (start : S) (query : ℕ → S → I)
    (step : ℕ → S → I → S) : ℕ → S
  | 0 => start
  | n+1 => step n (path start query step n) (query n (path start query step n))

def tried {S I : Type} [DecidableEq I] (start : S) (query : ℕ → S → I)
    (base : ℕ → S → I → S) (n : ℕ) : Finset I :=
  (range n).image fun k => query k (path start query base k)

def no_hit_stmt : Prop :=
  ∀ {S I : Type} [DecidableEq I] (start : S) (query : ℕ → S → I)
    (base other : ℕ → S → I → S) (n : ℕ) (j : I),
    (∀ k < n, ∀ i, i ≠ j →
       other k (path start query base k) i = base k (path start query base k) i) →
    j ∉ tried start query base n →
    ∀ k ≤ n, path start query other k = path start query base k

theorem no_hit : no_hit_stmt := by
  intro S I _ start q base other n j h ht k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have hx : q k (path start q base k) ≠ j := by
      intro he
      exact ht (mem_image.mpr ⟨k, mem_range.mpr hk, he⟩)
    simp only [path, ih (by omega)]
    exact h k hk _ hx

def many_misses_stmt : Prop :=
  ∀ {S I : Type} [Fintype I] [DecidableEq I] (start : S) (query : ℕ → S → I)
    (base : ℕ → S → I → S) (n : ℕ),
    Fintype.card I ≤ n + (univ \ tried start query base n).card

theorem many_misses : many_misses_stmt := by
  intro S I _ _ start q base n
  have h : (tried start q base n).card ≤ n := by
    unfold tried
    exact card_image_le.trans (le_of_eq (card_range n))
  rw [card_sdiff_of_subset (subset_univ _), card_univ]
  omega

def search_loss_stmt : Prop :=
  ∀ {S I : Type} [Fintype I] [DecidableEq I] (start : S) (q : ℕ → S → I)
    (base : ℕ → S → I → S) (other : I → ℕ → S → I → S)
    (n : ℕ) (loss : I → ℝ) {a : ℝ}, 0 ≤ a →
    (∀ i, 0 ≤ loss i) →
    (∀ j, ∀ k < n, ∀ i, i ≠ j →
      other j k (path start q base k) i = base k (path start q base k) i) →
    (∀ j, (∀ k < n, q k (path start q (other j) k) ≠ j) → a ≤ loss j) →
    ((Fintype.card I:ℝ)-n)*a ≤ ∑ j, loss j

theorem search_loss : search_loss_stmt := by
  intro S I _ _ start q base other n loss a ha hl hgap hcost
  let misses := univ \ tried start q base n
  have hm : (Fintype.card I:ℝ) ≤ (n:ℝ)+misses.card := by
    exact_mod_cast many_misses start q base n
  calc
    _ ≤ ∑ _j ∈ misses, a := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by linarith only [hm]) ha
    _ ≤ ∑ j ∈ misses, loss j := by
      refine sum_le_sum fun j hj => hcost j ?_
      have hnot := (mem_sdiff.mp hj).2
      intro k hk
      rw [no_hit start q base (other j) n j (hgap j) hnot k hk.le]
      intro he
      exact hnot (mem_image.mpr ⟨k, mem_range.mpr hk, he⟩)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hl i)

end

end MeshCritic

-- Public statement comparisons and dependency reports.
example : MeshCritic.one_row_stmt := MeshCritic.one_row
#print axioms MeshCritic.one_row
example : MeshCritic.det_rank_stmt := MeshCritic.det_rank
#print axioms MeshCritic.det_rank
example : MeshCritic.det_step_stmt := MeshCritic.det_step
#print axioms MeshCritic.det_step
example : MeshCritic.rank_form_stmt := MeshCritic.rank_form
#print axioms MeshCritic.rank_form
example : MeshCritic.form_stmt := MeshCritic.form
#print axioms MeshCritic.form
example : MeshCritic.exchange_stmt := MeshCritic.exchange
#print axioms MeshCritic.exchange
example : MeshCritic.info_nonneg_stmt := MeshCritic.info_nonneg
#print axioms MeshCritic.info_nonneg
example : MeshCritic.past_cost_stmt := MeshCritic.past_cost
#print axioms MeshCritic.past_cost
example : MeshCritic.leverage_stmt := MeshCritic.leverage
#print axioms MeshCritic.leverage
example : MeshCritic.expansion_stmt := MeshCritic.expansion
#print axioms MeshCritic.expansion
example : MeshCritic.entry_stmt := MeshCritic.entry
#print axioms MeshCritic.entry
example : MeshCritic.entry_control_stmt := MeshCritic.entry_control
#print axioms MeshCritic.entry_control
example : MeshCritic.permutation_count_stmt := MeshCritic.permutation_count
#print axioms MeshCritic.permutation_count
example : MeshCritic.det_ceiling_stmt := MeshCritic.det_ceiling
#print axioms MeshCritic.det_ceiling
example : MeshCritic.strict_ceiling_stmt := MeshCritic.strict_ceiling
#print axioms MeshCritic.strict_ceiling
example : MeshCritic.blocks_stmt := MeshCritic.blocks
#print axioms MeshCritic.blocks
example : MeshCritic.normalize_energy_stmt := MeshCritic.normalize_energy
#print axioms MeshCritic.normalize_energy
example : MeshCritic.root_sum_stmt := MeshCritic.root_sum
#print axioms MeshCritic.root_sum
example : MeshCritic.one_block_stmt := MeshCritic.one_block
#print axioms MeshCritic.one_block
example : MeshCritic.regret_stmt := MeshCritic.regret
#print axioms MeshCritic.regret
example : MeshCritic.second_candidate_stmt := MeshCritic.second_candidate
#print axioms MeshCritic.second_candidate
example : MeshCritic.weighted_error_stmt := MeshCritic.weighted_error
#print axioms MeshCritic.weighted_error
example : MeshCritic.quadrature_stmt := MeshCritic.quadrature
#print axioms MeshCritic.quadrature
example : MeshCritic.fill_grid_stmt := MeshCritic.fill_grid
#print axioms MeshCritic.fill_grid
example : MeshCritic.bias_factor_stmt := MeshCritic.bias_factor
#print axioms MeshCritic.bias_factor
example : MeshCritic.optimistic_gap_stmt := MeshCritic.optimistic_gap
#print axioms MeshCritic.optimistic_gap
example : MeshCritic.approximation_stmt := MeshCritic.approximation
#print axioms MeshCritic.approximation
example : MeshCritic.angle_variance_stmt := MeshCritic.angle_variance
#print axioms MeshCritic.angle_variance
example : MeshCritic.moving_target_stmt := MeshCritic.moving_target
#print axioms MeshCritic.moving_target
example : MeshCritic.sampled_drift_stmt := MeshCritic.sampled_drift
#print axioms MeshCritic.sampled_drift
example : MeshCritic.endpoint_stmt := MeshCritic.endpoint
#print axioms MeshCritic.endpoint
example : MeshCritic.clock_positive_stmt := MeshCritic.clock_positive
#print axioms MeshCritic.clock_positive
example : MeshCritic.shear_stmt := MeshCritic.shear
#print axioms MeshCritic.shear
example : MeshCritic.hidden_gap_stmt := MeshCritic.hidden_gap
#print axioms MeshCritic.hidden_gap
example : MeshCritic.no_hit_stmt := MeshCritic.no_hit
#print axioms MeshCritic.no_hit
example : MeshCritic.many_misses_stmt := MeshCritic.many_misses
#print axioms MeshCritic.many_misses
example : MeshCritic.search_loss_stmt := MeshCritic.search_loss
#print axioms MeshCritic.search_loss

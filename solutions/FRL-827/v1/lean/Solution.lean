import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push

/-!
# Coverage in coupled finite-group policies

Finite sums are over explicit prompt sets, without a choice of enumeration.
The interfaces isolate deterministic inequalities from the stochastic arguments.
In particular, a move clock and a group clock have different units.
-/

open Finset Filter Topology

namespace Coverage

noncomputable section

abbrev Seq := ℕ → ℝ

def group_update_stmt : Prop :=
  ∀ g j p σ : ℝ, 0 < g → 0 < σ → σ^2 = (j/g)*(1-j/g) →
    (j*(1-j/g)*(1-p) + (g-j)*(-j/g)*(-p))/(g*σ) = σ

theorem group_update : group_update_stmt := by
  intro g j p σ hg hs he
  rw [div_eq_iff (by positivity : g*σ ≠ 0)]
  calc
    _ = g*((j/g)*(1-j/g)) := by field_simp; ring
    _ = _ := by rw [← he]; ring

def jump_envelope_stmt : Prop :=
  ∀ g j s t : ℝ, 1 ≤ j → j ≤ g-1 → 0 ≤ s → 0 ≤ t →
    t^2*(g-1) = s^2*(j*(g-j)) → s ≤ t ∧ t ≤ j*s

theorem jump_envelope : jump_envelope_stmt := by
  intro g j s t hj hk hs ht h
  have hg : 0 < g-1 := by linarith
  constructor
  · have hf : g-1 ≤ j*(g-j) := by nlinarith [mul_nonneg (sub_nonneg.mpr hj) (sub_nonneg.mpr hk)]
    have hi : s^2*(g-1) ≤ t^2*(g-1) := h.symm ▸
      mul_le_mul_of_nonneg_left hf (sq_nonneg s)
    have := le_of_mul_le_mul_right hi hg
    nlinarith
  · have hj' : 0 ≤ j := by linarith
    have hf : j*(g-j) ≤ j^2*(g-1) := by
      nlinarith [mul_nonneg hj' (show 0 ≤ g*(j-1) by
        exact mul_nonneg (by linarith) (by linarith))]
    have hi : t^2*(g-1) ≤ (j*s)^2*(g-1) := by
      rw [h]
      nlinarith only [mul_le_mul_of_nonneg_left hf (sq_nonneg s)]
    have := le_of_mul_le_mul_right hi hg
    nlinarith [mul_nonneg hj' hs]

def mixed_lower_stmt : Prop :=
  ∀ (g : ℕ) (p z : ℝ), 2 ≤ g → 0 ≤ p → p ≤ 1 → 0 ≤ z → z ≤ 1 →
    p*(1-p)*(1+z)^2 = z → z/2 ≤ 1-p^g-(1-p)^g

theorem mixed_lower : mixed_lower_stmt := by
  intro g p z hg hp hp' hz hz' he
  have hm (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) : x^g ≤ x^2 := by
    induction g, hg using Nat.le_induction with
    | base => exact le_rfl
    | succ n _ ih =>
      rw [pow_succ]
      exact le_trans (mul_le_of_le_one_right (pow_nonneg hx _) hx') ih
  have hh : p*(1-p)*(1+z)^2 ≤ p*(1-p)*4 :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by exact mul_nonneg hp (by linarith))
  nlinarith [hm p hp hp', hm (1-p) (by linarith) (by linarith)]

def act {ι : Type} (s : Finset ι) (K : ι → ι → ℝ) (v : ι → ℝ) (i : ι) :=
  ∑ j ∈ s, K i j * v j

def coercive {ι : Type} (s : Finset ι) (K : ι → ι → ℝ) : Prop :=
  ∀ v : ι → ℝ, (∃ i ∈ s, v i ≠ 0) → 0 < ∑ i ∈ s, v i * act s K v i

def cross {ι : Type} (s : Finset ι) (K : ι → ι → ℝ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → K i j ≤ 0

def inverse_order_stmt : Prop :=
  ∀ {ι : Type} (s : Finset ι) (K : ι → ι → ℝ) (v : ι → ℝ), coercive s K →
    cross s K → (∀ i ∈ s, 0 ≤ act s K v i) → ∀ i ∈ s, 0 ≤ v i

theorem inverse_order : inverse_order_stmt := by
  intro ι s K v hp hk h i hi
  by_contra! hneg
  let w := fun j => max 0 (-v j)
  have hw (j : ι) : 0 ≤ w j := le_max_left _ _
  have hb (j : ι) : 0 ≤ v j+w j := by
    have hh : -v j ≤ w j := le_max_right _ _
    linarith
  have hn : 0 < w i := lt_of_lt_of_le (neg_pos.mpr hneg) (le_max_right _ _)
  have he := hp w ⟨i, hi, hn.ne'⟩
  apply (not_le_of_gt he)
  apply sum_nonpos
  intro a ha
  by_cases hv : 0 ≤ v a
  · simp [w, max_eq_left (neg_nonpos.mpr hv)]
  · have hc : v a + w a = 0 := by
      simp [w, max_eq_right (neg_nonneg.mpr (le_of_not_ge hv))]
    have hd : act s K v a + act s K w a ≤ 0 := by
      unfold act
      rw [← sum_add_distrib]
      apply sum_nonpos
      intro j hj
      rw [← mul_add]
      by_cases hj' : a = j
      · subst j
        rw [hc, mul_zero]
      · exact mul_nonpos_of_nonpos_of_nonneg (hk a ha j hj hj') (hb j)
    exact mul_nonpos_of_nonneg_of_nonpos (hw a) (by linarith [h a ha])

def comparison_stmt : Prop :=
  ∀ {ι : Type} (s : Finset ι) (K : ι → ι → ℝ) (u v : ι → ℝ), coercive s K →
    cross s K → (∀ i ∈ s, act s K u i ≤ act s K v i) → ∀ i ∈ s, u i ≤ v i

theorem comparison : comparison_stmt := by
  intro ι s K u v hp hk h i hi
  apply sub_nonneg.mp
  apply inverse_order s K (fun j => v j - u j) hp hk _ i hi
  intro j hj
  simpa only [act, mul_sub, sum_sub_distrib, sub_nonneg] using h j hj

def column_growth_stmt : Prop :=
  ∀ {ι : Type} (s : Finset ι) (K : ι → ι → ℝ) (u v : ι → ℝ) (m : ℝ),
    coercive s K → cross s K → (∀ i ∈ s, act s K v i = 1) →
    (∀ i ∈ s, act s K u i ≤ m) → ∀ i ∈ s, u i ≤ m * v i

theorem column_growth : column_growth_stmt := by
  intro ι s K u v m hp hk h h'
  apply comparison s K u (fun i => m*v i) hp hk
  intro i hi
  have he : act s K (fun j => m*v j) i = m*act s K v i := by
    simp only [act, mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  rw [he,h i hi,mul_one]
  exact h' i hi

def threshold_row_stmt : Prop :=
  ∀ {ι : Type} (s : Finset ι) (w x : ι → ℝ) (M c δ u y : ℝ),
    0 ≤ M → (∀ i ∈ s, 0 ≤ w i) → (∑ i ∈ s, w i) ≤ 1 →
    (∀ i ∈ s, x i ≤ M) →
    y = c+δ*u-(∑ i ∈ s, w i*x i) → c+δ*u-M ≤ y

theorem threshold_row : threshold_row_stmt := by
  intro ι s w x M c δ u y hm hw h hx he
  have hb : (∑ i ∈ s, w i*x i) ≤ (∑ i ∈ s, w i)*M := by
    rw [sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hx i hi) (hw i hi)
  linarith [mul_le_mul_of_nonneg_right h hm]

def obstruction_stmt : Prop :=
  ∀ {ι κ : Type} (s : Finset ι) (t : Finset κ) (H : ι → ι → ℝ)
    (v u c : ι → ℝ) (w : ι → κ → ℝ) (x : κ → ℝ) (m b C : ℝ),
    0 ≤ m+b → coercive s H → cross s H →
    (∀ i ∈ s, act s H v i = 1) →
    (∀ j ∈ t, x j ≤ m+b) → (∀ i ∈ s, ∀ j ∈ t, 0 ≤ w i j) →
    (∀ i ∈ s, (∑ j ∈ t, w i j) ≤ 1) → (∀ i ∈ s, -c i ≤ C) →
    (∀ i ∈ s, c i+act s H u i-(∑ j ∈ t, w i j*x j) ≤ -m+b) →
    ∀ i ∈ s, u i ≤ (2*b+C)*v i

theorem obstruction : obstruction_stmt := by
  intro ι κ s t H v u c w x m b C hm hp hk hv hx hw hs hc he
  apply column_growth s H u v (2*b+C) hp hk hv
  intro i hi
  have hb := threshold_row t (w i) x (m+b) (c i) 1 (act s H u i)
    (c i+act s H u i-(∑ j ∈ t, w i j*x j)) hm (hw i hi) (hs i hi) hx (by ring)
  linarith [he i hi,hc i hi]

/-! A bounded Lyapunov function at unrestricted step size. -/

def tailMass (d x : ℝ) := if 0 ≤ x then Real.exp (-d*x) else 2 - Real.exp (d*x)

def mass_range_stmt : Prop :=
  ∀ d x : ℝ, 0 ≤ d → 0 < tailMass d x ∧ tailMass d x < 2

theorem mass_range : mass_range_stmt := by
  intro d x hd
  unfold tailMass
  split
  next h =>
    have hb : Real.exp (-d*x) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) h)
    exact ⟨Real.exp_pos _, by linarith⟩
  next h =>
    have hb : Real.exp (d*x) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos hd (le_of_not_ge h))
    constructor <;> linarith [Real.exp_pos (d*x)]

lemma exp_tangent (x y : ℝ) :
    Real.exp x * (y-x) ≤ Real.exp y - Real.exp x := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,add_sub_cancel] at h
  linarith

lemma mass_band (d x y l h : ℝ) (hd : 0 ≤ d) (hxy : x ≤ y)
    (hb : ∀ t : ℝ, x ≤ t → t ≤ y →
      l ≤ Real.exp (-d*|t|) ∧ Real.exp (-d*|t|) ≤ h) :
    l*(d*(y-x)) ≤ tailMass d x-tailMass d y ∧
    tailMass d x-tailMass d y ≤ h*(d*(y-x)) := by
  have lo (u v : ℝ) (huv : u ≤ v) (hu : l ≤ Real.exp (d*u))
      (hv : Real.exp (d*v) ≤ h) :
      l*(d*(v-u)) ≤ Real.exp (d*v)-Real.exp (d*u) ∧
      Real.exp (d*v)-Real.exp (d*u) ≤ h*(d*(v-u)) := by
    have hdv := mul_nonneg hd (sub_nonneg.mpr huv)
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_right hu hdv, exp_tangent (d*u) (d*v)]
    · nlinarith only [mul_le_mul_of_nonneg_right hv hdv, exp_tangent (d*v) (d*u)]
  have bx := hb x le_rfl hxy
  have by' := hb y hxy le_rfl
  unfold tailMass
  by_cases hx : 0 ≤ x
  · have hy := hx.trans hxy
    rw [if_pos hx, if_pos hy]
    rw [abs_of_nonneg hx, neg_mul, ← mul_neg] at bx
    rw [abs_of_nonneg hy, neg_mul, ← mul_neg] at by'
    have hl := lo (-y) (-x) (by linarith) by'.1 bx.2
    rw [neg_mul, ← mul_neg, neg_mul, ← mul_neg]
    constructor <;> linarith
  · rw [if_neg hx]
    rw [abs_of_nonpos (le_of_not_ge hx),neg_mul_neg] at bx
    by_cases hy : 0 ≤ y
    · rw [if_pos hy]
      rw [abs_of_nonneg hy, neg_mul, ← mul_neg] at by'
      have bz := hb 0 (le_of_not_ge hx) hy
      simp only [abs_zero, mul_zero, Real.exp_zero] at bz
      have hl := lo x 0 (le_of_not_ge hx) bx.1 (by simpa using bz.2)
      have hr := lo (-y) 0 (by linarith) by'.1 (by simpa using bz.2)
      simp only [mul_zero,Real.exp_zero] at hl hr
      rw [neg_mul, ← mul_neg]
      constructor <;> linarith
    · rw [if_neg hy]
      rw [abs_of_nonpos (le_of_not_ge hy),neg_mul_neg] at by'
      have hl := lo x y hxy bx.1 by'.2
      constructor <;> linarith

def jump_band_stmt : Prop :=
  ∀ d B x y : ℝ, 0 ≤ d → |y-x| ≤ B →
    let z := Real.exp (-d*|x|)
    tailMass d y - tailMass d x ≤
      (if x ≤ y then Real.exp (-d*B) else Real.exp (d*B)) * z * (d*(x-y))

theorem jump_band : jump_band_stmt := by
  intro d B x y hd hb z
  have hc (t : ℝ) (ht : |t-x| ≤ B) :
      Real.exp (-d*B)*z ≤ Real.exp (-d*|t|) ∧
      Real.exp (-d*|t|) ≤ Real.exp (d*B)*z := by
    have h₁ := (abs_sub_abs_le_abs_sub t x).trans ht
    rw [abs_sub_comm] at ht
    have h₂ := (abs_sub_abs_le_abs_sub x t).trans ht
    dsimp only [z]
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, Real.exp_le_exp]
    constructor <;> nlinarith
  have ha := abs_le.mp hb
  split
  next h =>
    have ha' := mass_band d x y (Real.exp (-d*B)*z) (Real.exp (d*B)*z) hd h
      (fun t ht ht' => hc t (abs_le.mpr ⟨by linarith,by linarith⟩))
    linarith
  next h =>
    exact (mass_band d y x _ _ hd (le_of_not_ge h)
      (fun t ht ht' => hc t (abs_le.mpr ⟨by linarith,by linarith⟩))).2

def cross_penalty_stmt : Prop :=
  ∀ x y d m M : ℝ, 0 ≤ d → 0 ≤ m → 0 ≤ M → m ≤ M*Real.exp (-y) →
    m*(Real.exp (-d*x) - Real.exp (-d*y)) ≤ M*d*(Real.exp (-x)*Real.exp (-d*x))

theorem cross_penalty : cross_penalty_stmt := by
  intro x y d m M hd hm hM hm'
  rcases le_total y x with h | h
  · have he : Real.exp (-d*x) ≤ Real.exp (-d*y) := Real.exp_le_exp.mpr (by nlinarith)
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos hm (sub_nonpos.mpr he)) (by positivity)
  have h₁ : Real.exp (-d*x) - Real.exp (-d*y) ≤ Real.exp (-d*x)*d*(y-x) := by
    nlinarith only [exp_tangent (-d*x) (-d*y)]
  have h₂ : m*(y-x) ≤ M*Real.exp (-x) := by
    calc
      _ ≤ M*Real.exp (-y)*(y-x) := mul_le_mul_of_nonneg_right hm' (sub_nonneg.mpr h)
      _ ≤ M*Real.exp (-y)*Real.exp (y-x) := mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp (y-x)]) (by positivity)
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf
  nlinarith only [mul_le_mul_of_nonneg_left h₁ hm,
    mul_le_mul_of_nonneg_right h₂ (show 0 ≤ Real.exp (-d*x)*d by positivity)]

def heat (d x : ℝ) := Real.exp (-d*|x|)
def charge (d x : ℝ) := Real.exp (-|x|)*heat d x
def level {ι : Type} (s : Finset ι) (w x : ι → ℝ) (d : ℝ) :=
  ∑ i ∈ s, w i * tailMass d (x i)

def column {ι : Type} (s : Finset ι) (R x : ι → ℝ) (D y d B : ℝ) :=
  -Real.exp (-d*B)*D*heat d y + Real.exp (d*B)*(∑ i ∈ s, R i*heat d (x i))

def single_move_stmt : Prop :=
  ∀ {ι : Type} (s : Finset ι) (w k R x : ι → ℝ) (D t d B : ℝ)
    (j : ι), j ∈ s → 0 ≤ t → 0 ≤ d → (∀ i ∈ s, 0 < w i) →
    (∀ i ∈ s, |t*k i| ≤ B) → 0 ≤ k j → w j*k j = D → R j = 0 →
    (∀ i ∈ s, i ≠ j → k i ≤ 0 ∧ w i*k i = -R i) →
    level s w (fun i => x i + t*k i) d - level s w x d ≤
      d*t*column s R x D (x j) d B

theorem single_move : single_move_stmt := by
  classical
  intro ι s w k R x D t d B j hj ht hd hw hb hk hD hR ho
  unfold level
  rw [← sum_sub_distrib]
  have rhs : d*t*column s R x D (x j) d B =
      ∑ i ∈ s, ((if j = i then d*t*(-Real.exp (-d*B)*D*heat d (x j)) else 0)
          + d*t*Real.exp (d*B)*(R i*heat d (x i))) := by
    rw [sum_add_distrib, sum_ite_eq_of_mem s j _ hj, ← mul_sum]
    unfold column
    ring
  rw [rhs]
  apply sum_le_sum
  intro i hi
  rw [← mul_sub]
  have h := mul_le_mul_of_nonneg_left (jump_band d B (x i) (x i+t*k i) hd
      (by simpa using hb i hi)) (hw i hi).le
  dsimp only [heat] at *
  by_cases he : j = i
  · subst i
    rw [if_pos rfl, hR, zero_mul, mul_zero, add_zero, ← hD]
    rw [if_pos (le_add_of_nonneg_right (mul_nonneg ht hk))] at h
    linarith
  · rw [if_neg he, zero_add]
    obtain ⟨hn,heq⟩ := ho i hi (Ne.symm he)
    have le := mul_nonpos_of_nonneg_of_nonpos ht hn
    rcases le.eq_or_lt with hh | hh
    · have h0 : t*R i = 0 := by
        rw [← neg_neg (R i), ← heq]
        linear_combination -w i*hh
      rw [hh, add_zero, sub_self, mul_zero]
      rw [show d*t*Real.exp (d*B)*(R i*Real.exp (-d*|x i|)) =
        d*(t*R i)*Real.exp (d*B)*Real.exp (-d*|x i|) by ring, h0]
      simp
    · rw [if_neg (by linarith : ¬ x i ≤ x i+t*k i)] at h
      rw [show R i = -(w i*k i) by linarith]
      linarith

def excess_stmt : Prop :=
  ∀ {ι : Type} (s : Finset ι) (R x : ι → ℝ) (D A y d m M : ℝ),
    0 ≤ d → 0 ≤ m → 0 ≤ M → m ≤ M*Real.exp (-|y|) →
    (∀ i ∈ s, 0 ≤ R i) → (∑ i ∈ s, R i) = D-1 → D ≤ A →
    m*(∑ i ∈ s, R i*heat d (x i)) ≤
      (D-1)*m*heat d y + A*M*d*(∑ i ∈ s, charge d (x i))

theorem excess : excess_stmt := by
  intro ι s R x D A y d m M hd hm hM hv hR hs ha
  let S := ∑ i ∈ s, charge d (x i)
  have hpos (i : ι) (_ : i ∈ s) : 0 ≤ charge d (x i) := by
    unfold charge heat
    positivity
  have hz : 0 ≤ S := sum_nonneg hpos
  have hh : (∑ i ∈ s, R i*(m*(heat d (x i)-heat d y))) ≤
      (∑ i ∈ s, R i)*(M*d*S) := by
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (hR i hi)
    exact (cross_penalty |x i| |y| d m M hd hm hM hv).trans
      (mul_le_mul_of_nonneg_left (single_le_sum hpos hi) (mul_nonneg hM hd))
  have he : (∑ i ∈ s, R i*(m*(heat d (x i)-heat d y))) =
      m*(∑ i ∈ s, R i*heat d (x i)) - (∑ i ∈ s, R i)*m*heat d y := by
    rw [mul_sum, sum_mul, sum_mul, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [he,hs] at hh
  have hb := mul_le_mul_of_nonneg_right (show D-1 ≤ A by linarith)
    (show 0 ≤ M*d*S by positivity)
  unfold S at *
  linarith

def drift_column_stmt : Prop :=
  ∀ {ι : Type} (s : Finset ι) (R x : ι → ℝ) (D A y d B m l M : ℝ),
    0 ≤ d → 0 ≤ B → 0 < l → 0 ≤ M → l*Real.exp (-|y|) ≤ m →
    m ≤ M*Real.exp (-|y|) → (∀ i ∈ s, 0 ≤ R i) →
    (∑ i ∈ s, R i) = D-1 → D ≤ A →
    m*column s R x D y d B ≤
      (-l*Real.exp (-d*B)+M*A*(Real.exp (d*B)-Real.exp (-d*B)))*charge d y +
      Real.exp (d*B)*A*M*d*(∑ i ∈ s, charge d (x i))

theorem drift_column : drift_column_stmt := by
  intro ι s R x D A y d B m l M hd hB hl hM h₁ h₂ hr hs ha
  have hm : 0 ≤ m := le_trans (by positivity) h₁
  have hp : 0 ≤ heat d y := (Real.exp_pos _).le
  have hh := excess s R x D A y d m M hd hm hM h₂ hr hs ha
  have h₃ : 0 ≤ A := by linarith [sum_nonneg hr]
  have he : 0 ≤ Real.exp (d*B)-Real.exp (-d*B) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))
  have hb : (D-1)*m ≤ A*(M*Real.exp (-|y|)) :=
    mul_le_mul (by linarith) h₂ hm h₃
  unfold column
  rw [show charge d y = Real.exp (-|y|)*heat d y from rfl]
  nlinarith only [mul_le_mul_of_nonneg_left hh (Real.exp_pos (d*B)).le,
    mul_le_mul_of_nonneg_right hb (mul_nonneg he hp),
    mul_le_mul_of_nonneg_right h₁ (mul_nonneg (Real.exp_pos (-d*B)).le hp)]

def tiltCost (l M A B q d : ℝ) :=
  -l*Real.exp (-d*B)+M*A*(Real.exp (d*B)-Real.exp (-d*B)+q*d*Real.exp (d*B))

def small_tilt_stmt : Prop :=
  ∀ l M A B q : ℝ, 0 < l → ∃ d : ℝ, 0 < d ∧ tiltCost l M A B q d ≤ -l/2

theorem small_tilt : small_tilt_stmt := by
  intro l M A B q hl
  have hc : Continuous (tiltCost l M A B q) := by
    unfold tiltCost
    fun_prop
  have h : tiltCost l M A B q 0 < -l/2 := by
    simp [tiltCost]
    linarith
  have he : ∀ᶠ d in 𝓝[>] (0:ℝ), tiltCost l M A B q d < -l/2 :=
    ((hc.tendsto 0).eventually_lt_const h).filter_mono nhdsWithin_le_nhds
  have hp : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
  obtain ⟨d, hpos, hd⟩ := (hp.and he).exists
  exact ⟨d, hpos, hd.le⟩

def drift_stmt : Prop :=
  ∀ {ι κ : Type} (s : Finset ι) (counts : Finset κ)
    (K R : ι → ι → ℝ) (p t : ι → κ → ℝ) (w D x : ι → ℝ)
    (A B l M d : ℝ),
    0 ≤ B → 0 < l → 0 ≤ M → 0 < d → tiltCost l M A B s.card d ≤ -l/2 →
    (∀ i ∈ s, 0 < w i) →
    (∀ j ∈ s, (∀ i ∈ s, 0 ≤ R i j) ∧
      (∑ i ∈ s, R i j) = D j-1 ∧ D j ≤ A ∧ 0 ≤ K j j ∧ w j*K j j = D j ∧
      R j j = 0 ∧ (∀ i ∈ s, i ≠ j → K i j ≤ 0 ∧ w i*K i j = -R i j)) →
    (∀ j ∈ s, ∀ c ∈ counts, 0 ≤ p j c ∧ 0 ≤ t j c ∧
      ∀ i ∈ s, |t j c*K i j| ≤ B) →
    (∀ j ∈ s, l*Real.exp (-|x j|) ≤ ∑ c ∈ counts, p j c*t j c) →
    (∀ j ∈ s, (∑ c ∈ counts, p j c*t j c) ≤ M*Real.exp (-|x j|)) →
    (∑ j ∈ s, ∑ c ∈ counts, p j c *
      (level s w (fun i => x i+t j c*K i j) d - level s w x d)) ≤
      -d*l/2 * ∑ i ∈ s, charge d (x i)

theorem drift : drift_stmt := by
  intro ι κ s counts K R p t w D x A B l M d hB hl hM hd hs hw hK ht h₁ h₂
  let S := ∑ i ∈ s, charge d (x i)
  have hS : 0 ≤ S := by
    apply sum_nonneg
    intro i _
    unfold charge heat
    positivity
  let a := -l*Real.exp (-d*B)+M*A*(Real.exp (d*B)-Real.exp (-d*B))
  let b := Real.exp (d*B)*A*M*d*S
  calc
    _ ≤ ∑ j ∈ s, d*(a*charge d (x j)+b) := by
      apply sum_le_sum
      intro j hj
      obtain ⟨hr, hsum, hA, hk, he, hR, ho⟩ := hK j hj
      let m := ∑ c ∈ counts, p j c*t j c
      let col := column s (fun i => R i j) x (D j) (x j) d B
      have hc : m*col ≤ a*charge d (x j)+b :=
        drift_column s (fun i => R i j) x (D j) A (x j) d B m l M
          hd.le hB hl hM (h₁ j hj) (h₂ j hj) hr hsum hA
      apply le_trans _ (mul_le_mul_of_nonneg_left hc hd.le)
      unfold m
      rw [sum_mul, mul_sum]
      apply sum_le_sum
      intro c hc'
      obtain ⟨hpc,htc,hbc⟩ := ht j hj c hc'
      have hi := single_move s w (fun i => K i j) (fun i => R i j) x
        (D j) (t j c) d B j hj htc hd.le hw hbc hk he hR ho
      apply le_trans (mul_le_mul_of_nonneg_left hi hpc)
      dsimp only [col]
      exact le_of_eq (by ring)
    _ = d*tiltCost l M A B s.card d*S := by
      rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      unfold tiltCost a b S
      ring
    _ ≤ _ := by
      have hv := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hd.le) hS
      unfold S at hv ⊢
      linarith

def drift_budget_stmt : Prop :=
  ∀ (f cost : Seq) (c : ℝ), 0 < c → (∀ n, 0 ≤ f n) → (∀ n, 0 ≤ cost n) →
    (∀ n, f (n+1)-f n ≤ -c*cost n) → Summable cost

theorem drift_budget : drift_budget_stmt := by
  intro f cost c hc hf hg h
  apply summable_of_sum_range_le hg (c := f 0/c)
  intro n
  apply (le_div_iff₀ hc).mpr
  rw [sum_mul]
  calc
    _ ≤ ∑ j ∈ range n, (f j-f (j+1)) := by
      apply sum_le_sum
      intro j _
      linarith [h j]
    _ ≤ _ := by rw [sum_range_sub'];linarith [hf n]

def signs_stmt : Prop :=
  ∀ (x : Seq) (B d : ℝ), 0 ≤ d →
    (∀ n, |x (n+1)-x n| ≤ B) → Summable (fun n => charge d (x n)) →
    Tendsto x atTop atTop ∨ Tendsto x atTop atBot

theorem signs : signs_stmt := by
  intro x B d hd hb hs
  have h : Tendsto (fun n => |x n|) atTop atTop := by
    apply tendsto_atTop.mpr
    intro y
    filter_upwards [hs.tendsto_atTop_zero.eventually_lt_const
      (Real.exp_pos (-y+(-d*y)))] with n hn
    unfold charge heat at hn
    rw [← Real.exp_add, Real.exp_lt_exp] at hn
    nlinarith
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.eventually (eventually_gt_atTop (max B 0)))
  have hh : ∀ n ≥ N, 0 < x n ↔ 0 < x N := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact Iff.rfl
    | succ i hi ih =>
      rw [← ih]
      have he := lt_of_le_of_lt (le_max_left B 0) (hN i hi)
      have hl := abs_le.mp (hb i)
      rcases lt_or_ge (x i) 0 with hx | hx
      · rw [abs_of_neg hx] at he
        constructor <;> intro <;> linarith
      · rw [abs_of_nonneg hx] at he
        have hz := lt_of_le_of_lt (le_max_right B 0) (hN i hi)
        rw [abs_of_nonneg hx] at hz
        constructor <;> intro <;> linarith
  by_cases hx : 0 < x N
  · left
    apply tendsto_atTop.mpr
    intro a
    filter_upwards [eventually_ge_atTop N, h.eventually (eventually_ge_atTop a)]
      with n hn he
    simpa only [abs_of_pos ((hh n hn).mpr hx)] using he
  · right
    apply tendsto_atBot.mpr
    intro a
    filter_upwards [eventually_ge_atTop N, h.eventually (eventually_ge_atTop (-a))]
      with n hn he
    have he' : x n ≤ 0 := le_of_not_gt (fun h' => hx ((hh n hn).mp h'))
    rw [abs_of_nonpos he'] at he
    linarith

/-! Clock estimates. Here n counts attempted groups. -/

def hazard_budget_stmt : Prop :=
  ∀ (h : Seq) (n : ℕ), 0 ≤ h 0 → Monotone h →
    (∑ j ∈ range n, (h (j+1)-h j)/(1+h (j+1))^2) ≤ 1

theorem hazard_budget : hazard_budget_stmt := by
  intro h n hz hm
  have hp (j : ℕ) : 0 < 1+h j := by linarith [hm (Nat.zero_le j)]
  let f := fun j => 1/(1+h j)
  calc
    _ ≤ ∑ j ∈ range n, (f j - f (j+1)) := by
      apply sum_le_sum
      intro j _
      unfold f
      have h₁ := hp j
      have h₂ := hp (j+1)
      field_simp
      nlinarith [sq_nonneg (h (j+1)-h j)]
    _ ≤ _ := by
      rw [sum_range_sub']
      dsimp only [f]
      have h₁ : 1/(1+h 0) ≤ 1 := (div_le_iff₀ (hp 0)).mpr (by linarith)
      linarith [one_div_pos.mpr (hp n)]

def positive_clock_stmt : Prop :=
  ∀ (z inc : Seq) (n : ℕ), (∀ j, 0 ≤ z j) → (∀ j, z (j+1) ≤ z j+inc j) →
    (∑ j ∈ range n, z j/((j+1)*(j+2:ℝ))) ≤ z 0+∑ j ∈ range n, inc j/(j+2:ℝ)

theorem positive_clock : positive_clock_stmt := by
  intro z inc n hz h
  let f := fun j : ℕ => z j/(j+1:ℝ)
  calc
    _ ≤ ∑ j ∈ range n, (f j - f (j+1) + inc j/(j+2:ℝ)) := by
      apply sum_le_sum
      intro j _
      have hi := div_le_div_of_nonneg_right (h j) (by positivity : (0:ℝ) ≤ j+2)
      dsimp only [f]
      push_cast
      rw [show (j:ℝ)+1+1 = j+2 by ring]
      have he : z j/((j+1)*(j+2:ℝ)) = z j/(j+1:ℝ)-z j/(j+2:ℝ) := by
        field_simp
        ring
      rw [he,add_div] at *
      linarith
    _ ≤ _ := by
      rw [sum_add_distrib, sum_range_sub']
      have h₁ : f 0 = z 0 := by simp [f]
      have h₂ : 0 ≤ f n := div_nonneg (hz n) (by positivity)
      linarith

def harmonic_compare_stmt : Prop :=
  ∀ {ι : Type} (s : Finset ι) (w M : ι → ℝ),
    (∑ i ∈ s, w i)^2 ≤
    (∑ i ∈ s, Real.exp (-M i))*(∑ i ∈ s, Real.exp (M i)*(w i)^2)

theorem harmonic_compare : harmonic_compare_stmt := by
  intro ι s w M
  have hi (x u : ℝ) : Real.exp (-x/2)*(Real.exp (x/2)*u) = u := by
    rw [← mul_assoc, ← Real.exp_add,show -x/2+x/2 = 0 by ring,Real.exp_zero,one_mul]
  have hj (x : ℝ) : Real.exp (x/2)^2 = Real.exp x := by
    rw [sq, ← Real.exp_add, add_halves]
  have h := sum_mul_sq_le_sq_mul_sq s (fun i => Real.exp (-M i/2))
    (fun i => Real.exp (M i/2)*w i)
  simpa only [hi,mul_pow,hj] using h

def critical_hazard_stmt : Prop :=
  ∀ {ι : Type} (s : Finset ι) (w M x : ι → ℝ) (C c : ℝ),
    0 < ∑ i ∈ s, w i → 0 ≤ C → (∀ i ∈ s, |x i| ≤ M i+c) →
    (∑ i ∈ s, Real.exp (M i)*(w i)^2) ≤ C*(∑ i ∈ s, w i) →
    (∑ i ∈ s, w i) ≤ C*Real.exp c*(∑ i ∈ s, Real.exp (-|x i|))

theorem critical_hazard : critical_hazard_stmt := by
  intro ι s w M x C c hw hC h h'
  have hi : (∑ i ∈ s, Real.exp (-M i)) ≤ Real.exp c*(∑ i ∈ s, Real.exp (-|x i|)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hh
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith [h i hh]
  have h₁ := (harmonic_compare s w M).trans
    (mul_le_mul hi h' (sum_nonneg fun _ _ => by positivity) (by positivity))
  apply le_of_mul_le_mul_right _ hw
  linarith

def squeeze_clock_stmt : Prop :=
  ∀ (u t : Seq) (r : ℝ) (a b : ℕ → ℕ),
    Monotone u → (∀ n, a n ≤ n ∧ n ≤ b n) → (∀ n, 0 < t n) →
    Tendsto (fun n => t (a n)/t n) atTop (𝓝 1) →
    Tendsto (fun n => t (b n)/t n) atTop (𝓝 1) →
    Tendsto (fun n => u (a n)/t (a n)) atTop (𝓝 r) →
    Tendsto (fun n => u (b n)/t (b n)) atTop (𝓝 r) →
    Tendsto (fun n => u n/t n) atTop (𝓝 r)

theorem squeeze_clock : squeeze_clock_stmt := by
  intro u t r a b hu hab ht ha hb ha' hb'
  have step (i : ℕ → ℕ) (h : Tendsto (fun n => t (i n)/t n) atTop (𝓝 1))
      (h' : Tendsto (fun n => u (i n)/t (i n)) atTop (𝓝 r)) :
      Tendsto (fun n => u (i n)/t n) atTop (𝓝 r) := by
    have e (n : ℕ) : u (i n)/t (i n)*(t (i n)/t n) = u (i n)/t n := by
      field_simp [(ht (i n)).ne']
    simpa only [e,mul_one] using h'.mul h
  exact (step a ha ha').squeeze (step b hb hb')
    (fun n => div_le_div_of_nonneg_right (hu (hab n).1) (ht n).le)
    (fun n => div_le_div_of_nonneg_right (hu (hab n).2) (ht n).le)

def quota_gap_stmt : Prop :=
  ∀ B m b r ε j C y : ℝ, 0 ≤ B → r = 1+B →
    m-b+r*((1-ε)*j-C) - B*((1+ε)*(j+1)+C+b) ≤ y →
    m-b-C-B*(1+ε+2*C+b)+(1-ε-2*ε*B)*j ≤ y

theorem quota_gap : quota_gap_stmt := by
  intro B m b r ε j C y _ hr h
  rw [hr] at h
  linarith

def quota_stop_stmt : Prop :=
  ∀ B m b r t j ε C z : ℝ, 0 < r → r = 1+B →
    t < (1-ε)*(j+1)-C → 0 ≤ ε →
    z ≤ m+b+r*t - B*((1-ε)*j-C) →
    z ≤ m+b+(1-ε)*j-C+r

theorem quota_stop : quota_stop_stmt := by
  intro B m b r t j ε C z hr he ht hε hz
  rw [show B = r-1 by linarith] at hz
  nlinarith only [hz, mul_lt_mul_of_pos_left ht hr, mul_nonneg hε hr.le]

def silence_product_stmt : Prop :=
  ∀ {ι : Type} (s : Finset ι) (p : ι → ℝ) (C : ℝ),
    (∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1/2) → (∑ i ∈ s, p i) ≤ C →
    Real.exp (-2*C) ≤ ∏ i ∈ s, (1-p i)

theorem silence_product : silence_product_stmt := by
  intro ι s p C hp h
  have hi (i : ι) (hi : i ∈ s) : 0 < 1-p i := by linarith [(hp i hi).2]
  rw [← Real.exp_log (prod_pos hi), Real.exp_le_exp,
      Real.log_prod s (fun i => 1-p i) (fun i hs => (hi i hs).ne')]
  calc
    _ ≤ -2*(∑ i ∈ s, p i) := by linarith
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hh
      have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr (hi i hh))
      rw [Real.log_inv] at hl
      have he : (1-p i)⁻¹ ≤ 1+2*p i := by
        rw [inv_le_iff_one_le_mul₀ (hi i hh)]
        nlinarith [(hp i hh).1,(hp i hh).2]
      linarith

def silenced_tail_stmt : Prop :=
  ∀ (n : ℕ) (p : Seq) (m K D ε C : ℝ), 1 < (1-ε)*D →
    (∀ j < n, p j ≤ Real.exp (m+j)*Real.exp (-m+K-D*((1-ε)*j-C))) →
    (∑ j ∈ range n, p j) ≤ Real.exp (K+D*C)/(1-Real.exp (1-(1-ε)*D))

theorem silenced_tail : silenced_tail_stmt := by
  intro n p m K D ε C hd hp
  let a := Real.exp (1-(1-ε)*D)
  have ha : 0 < a := Real.exp_pos _
  have ha' : 0 < 1-a := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  calc
    _ ≤ Real.exp (K+D*C)*(∑ j ∈ range n, a^j) := by
      rw [mul_sum]
      apply sum_le_sum
      intro j hj
      apply le_trans (hp j (mem_range.mp hj))
      unfold a
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      exact le_of_eq (congrArg Real.exp (by ring))
    _ ≤ _ := by
      apply (le_div_iff₀ ha').mpr
      rw [mul_assoc, show 1-a = -(a-1) by ring, mul_neg, geom_sum_mul]
      nlinarith [mul_nonneg (Real.exp_pos (K+D*C)).le (pow_nonneg ha.le n)]

/-! Two prompts. Finite path estimates for the logarithmic rescue cost. -/

def determinant_test_stmt : Prop :=
  ∀ a b c : ℝ, 0 < a → a < b → b^2 < a*c → b < c ∧ b/c < 1 ∧ 1 < b/a

theorem determinant_test : determinant_test_stmt := by
  intro a b c ha hab h
  have hbc : b < c := lt_of_mul_lt_mul_left
    (show a*b < a*c by nlinarith) ha.le
  exact ⟨hbc,(div_lt_one (by linarith : 0 < c)).mpr hbc,(one_lt_div ha).mpr hab⟩

def two_rates_stmt : Prop :=
  ∀ a b c : ℝ, b^2 < a*c →
    let r := (c+b)/(a*c-b^2)
    let t := (a+b)/(a*c-b^2)
    a*r-b*t = 1 ∧ c*t-b*r = 1

theorem two_rates : two_rates_stmt := by
  intro a b c h r t
  have := (sub_pos.mpr h).ne'
  unfold r t
  constructor <;> rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, div_eq_iff this] <;> ring

def race_exponent_stmt : Prop :=
  ∀ a b c U V x L G j : ℝ,
    0 ≤ a → 0 ≤ b → 0 ≤ U → 0 ≤ V → 1 ≤ j →
    let X := x+a*U-b*V
    let Y := -L-b*U+c*V
    j*G-j*|Y|+|X| ≤ -j*(L-|x|-G-(b+c)*V) - (b-a)*U

theorem race_exponent : race_exponent_stmt := by
  intro a b c U V x L G j ha hb hu hv hj X Y
  have ht : |X| ≤ |x|+a*U+b*V := by
    unfold X
    exact abs_le.mpr ⟨by linarith [neg_le_abs x,mul_nonneg ha hu],
      by linarith [le_abs_self x,mul_nonneg hb hv]⟩
  have hl := mul_le_mul_of_nonneg_left (neg_le_abs Y) (show 0 ≤ j by linarith)
  unfold Y at hl
  have h₁ := mul_nonneg (sub_nonneg.mpr hj) (abs_nonneg x)
  have h₂ := mul_nonneg (sub_nonneg.mpr hj) (mul_nonneg hb hu)
  have h₃ := mul_nonneg (sub_nonneg.mpr hj) (mul_nonneg hb hv)
  linarith

def ramp (A B v : ℝ) := max (A-B*v) 0

lemma ramp_cut (A B v u : ℝ) (h : v ≤ u) (hb : 0 ≤ B) :
    0 ≤ ramp A B u ∧ ramp A B u ≤ ramp A B v ∧
    ramp A B v - ramp A B u ≤ B*(u-v) := by
  unfold ramp
  have he := mul_le_mul_of_nonneg_left h hb
  refine ⟨le_max_right _ _,max_le_max (by linarith) le_rfl,?_⟩
  rcases le_total (A-B*v) 0 with ht | ht
  · rw [max_eq_right ht]
    linarith [le_max_right (A-B*u) 0]
  · rw [max_eq_left ht]
    linarith [le_max_left (A-B*u) 0]

def barrier_step_stmt : Prop :=
  ∀ A B v u j s : ℝ, 0 ≤ B → v ≤ u → u-v ≤ j*s →
    ramp A B v ^ 2 - ramp A B u ^ 2 ≤ 2*B*s*(j*ramp A B v)

theorem barrier_step : barrier_step_stmt := by
  intro A B v u j s hb h hu
  obtain ⟨hp,hq,hr⟩ := ramp_cut A B v u h hb
  have hi := hr.trans (mul_le_mul_of_nonneg_left hu hb)
  nlinarith only [sq_nonneg (ramp A B v-ramp A B u),
    mul_le_mul_of_nonneg_right hi (hp.trans hq)]

def barrier_cost_stmt : Prop :=
  ∀ (A B s : ℝ) (n : ℕ) (v j : Seq),
    0 ≤ A → 0 < B → 0 < s → v 0 = 0 → A ≤ B*v n →
    (∀ i < n, v i ≤ v (i+1) ∧ v (i+1)-v i ≤ j i*s) →
    A^2/(2*B*s) ≤ ∑ i ∈ range n, j i*ramp A B (v i)

theorem barrier_cost : barrier_cost_stmt := by
  intro A B s n v j ha hb hs h₀ hn h
  rw [div_le_iff₀ (by positivity : 0 < 2*B*s),mul_comm _ (2*B*s),mul_sum]
  let f := fun i => ramp A B (v i)^2
  have he : A^2 = ∑ i ∈ range n, (f i - f (i+1)) := by
    rw [sum_range_sub']
    simp [f,ramp,h₀,max_eq_left ha,max_eq_right (sub_nonpos.mpr hn)]
  rw [he]
  apply sum_le_sum
  intro i hi
  obtain ⟨h₁,h₂⟩ := h i (mem_range.mp hi)
  exact barrier_step A B (v i) (v (i+1)) (j i) s hb.le h₁ h₂

def matching_path_stmt : Prop :=
  ∀ (A B s : ℝ) (n : ℕ) (v : Seq),
    0 ≤ A → 0 < B → 0 < s → v 0 = 0 →
    (∀ i < n, s ≤ v (i+1)-v i) →
    (∑ i ∈ range n, ramp A B (v i)) ≤ A^2/(2*B*s)+A

theorem matching_path : matching_path_stmt := by
  intro A B s n v ha hb hs h₀ h
  let f := fun i => ramp A B (v i)
  have hf : f 0 = A := by simp [f,ramp,h₀,max_eq_left ha]
  have hi : (∑ i ∈ range n, f (i+1)) ≤ A^2/(2*B*s) := by
    rw [le_div_iff₀ (by positivity : 0 < 2*B*s),sum_mul]
    calc
      _ ≤ ∑ i ∈ range n, (f i^2 - f (i+1)^2) := by
        apply sum_le_sum
        intro i hi
        have ht := h i (mem_range.mp hi)
        have hv : v i ≤ v (i+1) := by linarith
        obtain ⟨hp,hq,_⟩ := ramp_cut A B (v i) (v (i+1)) hv hb.le
        unfold f
        rcases le_total (A-B*v (i+1)) 0 with hg | hg
        · rw [show ramp A B (v (i+1)) = 0 from max_eq_right hg]
          nlinarith
        · have he : ramp A B (v i) - ramp A B (v (i+1)) = B*(v (i+1)-v i) := by
            unfold ramp
            rw [max_eq_left hg,max_eq_left (by nlinarith : 0 ≤ A-B*v i)]
            ring
          have hz : B*s ≤ ramp A B (v i)-ramp A B (v (i+1)) :=
            he.symm ▸ mul_le_mul_of_nonneg_left ht hb.le
          nlinarith only [mul_le_mul_of_nonneg_right hz hp,
            sq_nonneg (ramp A B (v i)-ramp A B (v (i+1)))]
      _ ≤ _ := by
        rw [sum_range_sub' (fun i => f i^2),hf]
        exact sub_le_self _ (sq_nonneg _)
  have hj := sum_range_sub' f n
  rw [sum_sub_distrib,hf] at hj
  change (∑ i ∈ range n, f i) ≤ _
  linarith [show 0 ≤ f n from le_max_right _ _]

def move_cost_stmt : Prop :=
  ∀ x L b c v : ℝ, x-b*v+(-L+c*v) < 0 →
    max (|-L+c*v|-|x-b*v|) 0 ≤ ramp (L+|x|) (b+c) v

theorem move_cost : move_cost_stmt := by
  intro x L b c v he
  unfold ramp
  apply max_le _ (le_max_right _ _)
  rcases le_total (-L+c*v) 0 with hy | hy
  · rw [abs_of_nonpos hy]
    apply le_trans _ (le_max_left _ _)
    linarith [neg_le_abs (x-b*v),le_abs_self x]
  · rw [abs_of_nonneg hy]
    apply le_trans _ (le_max_right _ _)
    linarith [neg_le_abs (x-b*v)]

def race_tail_stmt : Prop :=
  ∀ (r : ℝ) (n : ℕ), 0 < r →
    (∑ i ∈ range n, Real.exp (-r)^i) ≤ 1+1/r

theorem race_tail : race_tail_stmt := by
  intro r n hr
  have h := geom_sum_mul (Real.exp (-r)) n
  have hp := pow_nonneg (Real.exp_pos (-r)).le n
  have he := Real.add_one_le_exp r
  apply le_of_mul_le_mul_right _ (show 0 < 1-Real.exp (-r) from
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  have hx : (1+r)*Real.exp (-r) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_one (Real.exp_pos _)).mpr (by linarith)
  have h₁ : 1 ≤ (1+1/r)*(1-Real.exp (-r)) := by
    field_simp
    linarith
  linarith

def progress (a b c x y : ℝ) := (b+c)*x+(a+b)*y

def directed_moves_stmt : Prop :=
  ∀ a b c x y t : ℝ,
    progress a b c (x+a*t) (y-b*t) = progress a b c x y + (a*c-b^2)*t ∧
    progress a b c (x-b*t) (y+c*t) = progress a b c x y + (a*c-b^2)*t ∧
    x+a*t+y-b*t = x+y-(b-a)*t ∧ x-b*t+y+c*t = x+y+(c-b)*t ∧
    x+a*t-(y-b*t) = x-y+(a+b)*t ∧ x-b*t-(y+c*t) = x-y-(b+c)*t

theorem directed_moves : directed_moves_stmt := by
  intro a b c x y t
  unfold progress
  exact ⟨by ring,by ring,by ring,by ring,by ring,by ring⟩

def steering_stmt : Prop :=
  ∀ (z t : Seq) (B : ℝ) (n : ℕ), |z 0| ≤ B →
    (∀ i < n, 0 ≤ t i ∧ t i ≤ B ∧
      ((0 ≤ z i ∧ z (i+1) = z i-t i) ∨ (z i ≤ 0 ∧ z (i+1) = z i+t i))) →
    |z n| ≤ B

theorem steering : steering_stmt := by
  intro z t B n h he
  induction n with
  | zero => exact h
  | succ n ih =>
    have h₀ := abs_le.mp (ih (fun i hi => he i (Nat.lt_succ_of_lt hi)))
    obtain ⟨h₁,h₂,hh⟩ := he n (Nat.lt_succ_self n)
    rcases hh with ⟨_,_⟩ | ⟨_,_⟩ <;> apply abs_le.mpr <;> constructor <;> linarith

def alignment_stmt : Prop :=
  ∀ x y : ℝ, abs (|x|-|y|) ≤ |x+y| ∧ abs (|x|-|y|) ≤ |x-y|

theorem alignment : alignment_stmt := by
  intro x y
  have h (u v : ℝ) : abs (|u|-|v|) ≤ |u-v| := by
    have hx := abs_sub_abs_le_abs_sub v u
    rw [abs_sub_comm] at hx
    exact abs_le.mpr ⟨by linarith,abs_sub_abs_le_abs_sub _ _⟩
  exact ⟨by simpa only [abs_neg,sub_neg_eq_add] using h x (-y),h x y⟩

def cone_margins_stmt : Prop :=
  ∀ p q x y ε : ℝ, 0 < p → 0 < q → p*ε ≤ 1/2 → q*ε ≤ 1/2 →
    0 ≤ p*x+q*y → |x-y| ≤ ε*(p*x+q*y) →
    (p*x+q*y)/(2*(p+q)) ≤ x ∧ (p*x+q*y)/(2*(p+q)) ≤ y

theorem cone_margins : cone_margins_stmt := by
  intro p q x y ε hp hq h₁ h₂ hw he
  obtain ⟨hx,hy⟩ := abs_le.mp he
  constructor
  · apply (div_le_iff₀ (by positivity : 0 < 2*(p+q))).mpr
    nlinarith only [mul_le_mul_of_nonneg_right h₂ hw, mul_le_mul_of_nonneg_left hx hq.le]
  · apply (div_le_iff₀ (by positivity : 0 < 2*(p+q))).mpr
    nlinarith only [mul_le_mul_of_nonneg_right h₁ hw, mul_le_mul_of_nonneg_left hy hp.le]

def exit_side_stmt : Prop :=
  ∀ d w w' ε h H : ℝ, 0 ≤ ε → w ≤ w' → 0 ≤ h → h ≤ H →
    |d| ≤ ε*w → ε*w' < |d+h| → ε*w-H < d

theorem exit_side : exit_side_stmt := by
  intro d w w' ε h H hε hw hh ht hd he
  have hi := mul_le_mul_of_nonneg_left hw hε
  obtain ⟨hl, _⟩ := abs_le.mp hd
  rcases lt_abs.mp he with hx | hx <;> linarith

def outward_budget_stmt : Prop :=
  ∀ (r W ε C : ℝ) (p : Seq) (n : ℕ), 0 < ε → 0 < r → 0 ≤ C →
    (∀ i < n, p i ≤ C*Real.exp (-ε*(W+r*i))) →
    (∑ i ∈ range n, p i) ≤ C*Real.exp (-ε*W)*(1+1/(ε*r))

theorem outward_budget : outward_budget_stmt := by
  intro r W ε C p n he hr hc h
  have hi := mul_le_mul_of_nonneg_left (race_tail (ε*r) n (mul_pos he hr))
    (show 0 ≤ C*Real.exp (-ε*W) by positivity)
  apply le_trans _ hi
  rw [mul_sum]
  apply sum_le_sum
  intro i hh
  apply le_trans (h i (mem_range.mp hh))
  rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
  exact le_of_eq (by ring_nf)

def rescue_limit_stmt : Prop :=
  ∀ (L s a b e ρ : Seq) (B : ℝ), 0 < B →
    (∀ n, 0 < L n ∧ 0 < s n ∧ 0 < ρ n) →
    (∀ n, a n^2/(2*B*s n)-e n ≤ -Real.log (ρ n)) →
    (∀ n, -Real.log (ρ n) ≤ b n^2/(2*B*s n)+e n) →
    Tendsto (fun n => a n/L n) atTop (𝓝 1) →
    Tendsto (fun n => b n/L n) atTop (𝓝 1) →
    Tendsto (fun n => 2*B*s n*e n/L n^2) atTop (𝓝 0) →
    Tendsto (fun n => -(2*B*s n)*Real.log (ρ n)/L n^2) atTop (𝓝 1)

theorem rescue_limit : rescue_limit_stmt := by
  intro L s a b e ρ B hB hp hl hu ha hb he
  have ll := (ha.pow 2).sub he
  have hh := (hb.pow 2).add he
  simp only [one_pow,sub_zero,add_zero] at ll hh
  apply ll.squeeze hh
  · intro n
    obtain ⟨hL,hs,_⟩ := hp n
    have h := mul_le_mul_of_nonneg_left (hl n) (by positivity : 0 ≤ 2*B*s n)
    field_simp at h ⊢
    linarith
  · intro n
    obtain ⟨hL,hs,_⟩ := hp n
    have h := mul_le_mul_of_nonneg_left (hu n) (by positivity : 0 ≤ 2*B*s n)
    field_simp at h ⊢
    linarith

def gain (μ p w ρ : ℝ) (k : ℕ) :=
  μ*(1-p)^k-(1-μ)*(1-(1-w)^k-ρ)

def coverage_gain_stmt : Prop :=
  ∀ (μ p w ρ : ℝ) (k : ℕ),
    (ρ+(1-ρ)*μ) - (1-μ*(1-p)^k-(1-μ)*(1-w)^k) = gain μ p w ρ k

theorem coverage_gain : coverage_gain_stmt := by
  intro μ p w ρ k
  unfold gain
  ring

def single_crossing_stmt : Prop :=
  ∀ μ p w ρ : ℝ, 0 < μ → μ < 1 → 0 < p → p < 1 → 0 < w → w < 1 →
    StrictAnti (gain μ p w ρ)

theorem single_crossing : single_crossing_stmt := by
  intro μ p w ρ hm hm' hp hp' hw hw'
  apply strictAnti_nat_of_succ_lt
  intro n
  have h₁ := mul_pos (mul_pos hm (pow_pos (sub_pos.mpr hp') n)) hp
  have h₂ := mul_pos (mul_pos (sub_pos.mpr hm') (pow_pos (sub_pos.mpr hw') n)) hw
  unfold gain
  rw [pow_succ,pow_succ]
  linarith

def calendar_margin_stmt : Prop :=
  ∀ a b x L ℓ C U y : ℝ, 0 < a → 0 < b →
    y = -L-b*U → |y+ℓ*L| ≤ C →
    |x+a*U-(a/b)*(ℓ-1)*L| ≤ |x|+(a/b)*C

theorem calendar_margin : calendar_margin_stmt := by
  intro a b x L ℓ C U y ha hb he hh
  rw [show x+a*U-a/b*(ℓ-1)*L = x-(a/b)*(y+ℓ*L) by
    rw [he];field_simp;ring]
  apply le_trans (abs_sub _ _)
  rw [abs_mul,abs_of_pos (div_pos ha hb)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (div_pos ha hb).le)

/-! Pass-at-k on a grid. Orient the grid in the direction of the target. -/

def power_sandwich_stmt : Prop :=
  ∀ (x y : ℝ) (k : ℕ), 0 ≤ x → x ≤ y →
    ((k:ℝ)+1)*x^k*(y-x) ≤ y^(k+1)-x^(k+1) ∧
    y^(k+1)-x^(k+1) ≤ ((k:ℝ)+1)*y^k*(y-x)

theorem power_sandwich : power_sandwich_stmt := by
  intro x y k hx h
  have hy := hx.trans h
  induction k with
  | zero => simp
  | succ n ih =>
    push_cast
    have hm := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h (n+1)) (sub_nonneg.mpr h)
    rw [pow_succ y (n+1),pow_succ x (n+1)]
    rw [pow_succ y n,pow_succ x n] at *
    constructor
    · nlinarith only [hm, mul_le_mul_of_nonneg_left ih.1 hx]
    · nlinarith only [hm, mul_le_mul_of_nonneg_left ih.2 hy]

def power_strict_stmt : Prop :=
  ∀ (x y : ℝ) (k : ℕ), 0 ≤ x → x < y →
    ((k:ℝ)+2)*x^(k+1)*(y-x) < y^(k+2)-x^(k+2) ∧
    y^(k+2)-x^(k+2) < ((k:ℝ)+2)*y^(k+1)*(y-x)

theorem power_strict : power_strict_stmt := by
  intro x y k hx h
  have hy := hx.trans h.le
  have ih := power_sandwich x y k hx h.le
  have hm := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h hx (Nat.succ_ne_zero k)) (sub_pos.mpr h)
  rw [show k+2 = k+1+1 by rfl,pow_succ y (k+1),pow_succ x (k+1)]
  rw [pow_succ y k,pow_succ x k] at *
  constructor
  · nlinarith only [hm, mul_le_mul_of_nonneg_left ih.1 hx]
  · nlinarith only [hm, mul_le_mul_of_nonneg_left ih.2 hy]

def pairLoss (μ p : ℝ) (k : ℕ) := μ*(1-p)^k+(1-μ)*p^k

def budget_peak_stmt : Prop :=
  ∀ (μ p : ℝ) (k : ℕ), 0 < μ → μ < 1 → 0 < p → p < 1 →
    μ*(1-p)^(k+1) = (1-μ)*p^(k+1) →
    ∀ q : ℝ, 0 ≤ q → q ≤ 1 → q ≠ p →
      pairLoss μ p (k+2) < pairLoss μ q (k+2)

theorem budget_peak : budget_peak_stmt := by
  intro μ p k hm hm' hp hp' he q hq hq' hn
  have ht := sub_pos.mpr hm'
  have h₀ := sub_pos.mpr hp'
  unfold pairLoss
  rcases hn.lt_or_gt with h | h
  · have h₁ := (power_strict q p k hq h).2
    have h₂ := (power_strict (1-p) (1-q) k h₀.le (by linarith)).1
    nlinarith only [mul_lt_mul_of_pos_left h₁ ht, mul_lt_mul_of_pos_left h₂ hm,
      congrArg (fun x : ℝ => ((k:ℝ)+2)*(p-q)*x) he]
  · have h₁ := (power_strict p q k hp.le h).1
    have h₂ := (power_strict (1-q) (1-p) k (sub_nonneg.mpr hq') (by linarith)).2
    nlinarith only [mul_lt_mul_of_pos_left h₁ ht, mul_lt_mul_of_pos_left h₂ hm,
      congrArg (fun x : ℝ => ((k:ℝ)+2)*(p-q)*x) he]

def peak_logit_stmt : Prop :=
  ∀ (μ p z : ℝ) (k : ℕ), 0 < μ → μ < 1 → 0 < p → p < 1 →
    Real.exp z = p/(1-p) → ((k+1:ℕ):ℝ)*z = Real.log (μ/(1-μ)) →
    ∀ q : ℝ, 0 ≤ q → q ≤ 1 → q ≠ p →
      pairLoss μ p (k+2) < pairLoss μ q (k+2)

theorem peak_logit : peak_logit_stmt := by
  intro μ p z k hm hm' hp hp' hz he
  apply budget_peak μ p k hm hm' hp hp'
  have hw := congrArg Real.exp he
  rw [Real.exp_nat_mul,hz,div_pow,Real.exp_log (div_pos hm (sub_pos.mpr hm'))] at hw
  have h₁ := sub_pos.mpr hm'
  have h₂ := sub_pos.mpr hp'
  field_simp at hw
  linarith

def greedy_order_stmt : Prop :=
  ∀ (v g : ℕ → ℤ) (target : ℤ) (n : ℕ), v 0 = g 0 → g 0 ≤ target →
    (∀ i < n, v (i+1) ≤ v i+1 ∧ g i ≤ g (i+1) ∧ g (i+1) ≤ target ∧
      (v i = g i → v (i+1) = v i+1 → g i < target → g (i+1) = g i+1)) →
    g n ≤ target ∧ (v n ≤ g n ∨ g n = target)

theorem greedy_order : greedy_order_stmt := by
  intro v g target n hv hg h
  induction n with
  | zero => exact ⟨hg,Or.inl hv.le⟩
  | succ n ih =>
    obtain ⟨_,hr⟩ := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    obtain ⟨h₁,h₂,h₃,h₄⟩ := h n (Nat.lt_succ_self n)
    refine ⟨h₃,?_⟩
    by_cases he : g (n+1) = target
    · exact Or.inr he
    · left
      have hl : v n ≤ g n := by omega
      by_cases h' : v n = g n ∧ v (n+1) = v n+1
      · have h₅ := h₄ h'.1 h'.2 (by omega)
        omega
      · omega

def greedy_reward_stmt : Prop :=
  ∀ (v g : ℕ → ℤ) (target : ℤ) (n : ℕ) (reward : ℤ → ℝ),
    v 0 = g 0 → g 0 ≤ target →
    (∀ i < n, v (i+1) ≤ v i+1 ∧ g i ≤ g (i+1) ∧ g (i+1) ≤ target ∧
      (v i = g i → v (i+1) = v i+1 → g i < target → g (i+1) = g i+1)) →
    (∀ i j, i ≤ j → j ≤ target → reward i ≤ reward j) →
    reward (v n) ≤ reward target → reward (v n) ≤ reward (g n)

theorem greedy_reward : greedy_reward_stmt := by
  intro v g target n reward hv hg h hs ht
  obtain ⟨he,hi⟩ := greedy_order v g target n hv hg h
  rcases hi with hl | hl
  · exact hs _ _ hl he
  · exact hl.symm ▸ ht

def path_entropy_stmt : Prop :=
  ∀ (H : Seq) (T : ℕ → ℕ) (t m N : ℕ), m ≤ N →
    (∀ j < N, T (j+1) ≤ t ↔ j < m) →
    H m = H 0 + ∑ j ∈ range N, (if T (j+1) ≤ t then H (j+1)-H j else 0)

theorem path_entropy : path_entropy_stmt := by
  intro H T t m N hm he
  rw [← sum_filter]
  have hi : (range N).filter (fun j => T (j+1) ≤ t) = range m := by
    ext j
    simp only [mem_filter,mem_range]
    exact ⟨fun h => (he _ h.1).mp h.2,fun h =>
      ⟨h.trans_le hm,(he _ (h.trans_le hm)).mpr h⟩⟩
  rw [hi,sum_range_sub]
  ring

/-! Three exclusive strategies. The risk is ten times aggregate failure. -/

def risk (a b c : ℝ) (k : ℕ) := 5*a^k+3*b^k+2*c^k
def baseRisk := risk (75/100) (35/100) (90/100)
def floorRisk := risk (60/100) (48/100) (92/100)
def altRisk := risk (59/100) (51/100) (90/100)

def floor_program_stmt : Prop :=
  ∀ a b c : ℝ, a+b+c = 1 → a ≥ 20/100 → b ≥ 52/100 → c ≥ 8/100 →
    a/2+3*b/10+c/5 ≤ 372/1000 ∧
    (a/2+3*b/10+c/5 = 372/1000 ↔ a = 40/100 ∧ b = 52/100 ∧ c = 8/100)

theorem floor_program : floor_program_stmt := by
  intro a b c hs _ hb hc
  refine ⟨by linarith,?_,?_⟩
  · intro he
    exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨rfl,rfl,rfl⟩
    norm_num

def all_budgets_stmt : Prop :=
  ∀ k : ℕ, 1 ≤ k → altRisk k < baseRisk k

theorem all_budgets : all_budgets_stmt := by
  rintro (_|k) hk
  · omega
  have h₁ := (power_sandwich (59/100) (75/100) k (by norm_num) (by norm_num)).1
  have h₂ := (power_sandwich (35/100) (51/100) k (by norm_num) (by norm_num)).2
  have h₃ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 51/100)
    (by norm_num : (51:ℝ)/100 ≤ 59/100) k
  have hp := mul_pos (show (0:ℝ) < k+1 by positivity)
    (pow_pos (by norm_num : (0:ℝ) < 59/100) k)
  unfold altRisk baseRisk risk
  nlinarith only [h₁,h₂,hp,mul_le_mul_of_nonneg_left h₃ (by positivity : (0:ℝ) ≤ k+1)]

def dominates_floor_stmt : Prop :=
  ∀ k : ℕ, 2 ≤ k → altRisk k < floorRisk k

theorem dominates_floor : dominates_floor_stmt := by
  rintro (_|k) hk
  · omega
  have ht : k ≠ 0 := by omega
  have h₁ := (power_sandwich (59/100) (60/100) k (by norm_num) (by norm_num)).1
  have h₂ := (power_sandwich (48/100) (51/100) k (by norm_num) (by norm_num)).2
  have h₃ := (power_sandwich (90/100) (92/100) k (by norm_num) (by norm_num)).1
  have ha := pow_lt_pow_left₀ (by norm_num : (51:ℝ)/100 < 59/100)
    (by norm_num : (0:ℝ) ≤ 51/100) ht
  have hb := pow_lt_pow_left₀ (by norm_num : (51:ℝ)/100 < 90/100)
    (by norm_num : (0:ℝ) ≤ 51/100) ht
  have hp : (0:ℝ) < k+1 := by positivity
  unfold altRisk floorRisk risk
  nlinarith only [h₁,h₂,h₃,mul_lt_mul_of_pos_left ha hp,mul_lt_mul_of_pos_left hb hp]

def eventual_loss_stmt : Prop :=
  ∀ k : ℕ, 12 ≤ k → baseRisk k < floorRisk k

theorem eventual_loss : eventual_loss_stmt := by
  intro k hk
  have hb : baseRisk k < 2*(92/100:ℝ)^k := by
    induction k, hk using Nat.le_induction with
    | base => norm_num [baseRisk,risk]
    | succ n hn ih =>
      unfold baseRisk risk at *
      rw [pow_succ,pow_succ,pow_succ,pow_succ]
      have h₁ : 0 ≤ (75/100:ℝ)^n := by positivity
      have h₂ : 0 ≤ (35/100:ℝ)^n := by positivity
      have h₃ : 0 ≤ (90/100:ℝ)^n := by positivity
      linarith
  apply lt_of_lt_of_le hb
  unfold floorRisk risk
  exact le_add_of_nonneg_left (by positivity)

def first_loss_stmt : Prop :=
  ∀ k : ℕ, baseRisk k < floorRisk k ↔ 12 ≤ k

theorem first_loss : first_loss_stmt := by
  intro k
  refine ⟨?_,eventual_loss k⟩
  intro h
  by_contra! hn
  have he : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
      k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [floorRisk,baseRisk,risk] at h

def frontier_separation_stmt : Prop :=
  1-baseRisk 1/10 = 34/100 ∧
  1-floorRisk 1/10 = 372/1000 ∧ 1-altRisk 1/10 = 372/1000 ∧
  (∀ k : ℕ, 1 ≤ k → 1-baseRisk k/10 < 1-altRisk k/10) ∧
  (∀ k : ℕ, 2 ≤ k → 1-floorRisk k/10 < 1-altRisk k/10) ∧
  (∀ k : ℕ, 1-floorRisk k/10 < 1-baseRisk k/10 ↔ 12 ≤ k)

theorem frontier_separation : frontier_separation_stmt := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · norm_num [baseRisk,risk]
  · norm_num [floorRisk,risk]
  · norm_num [altRisk,risk]
  · intro k h
    linarith [all_budgets k h]
  · intro k h
    linarith [dominates_floor k h]
  · intro k
    rw [← first_loss]
    constructor <;> intro <;> linarith

/-! Supporting linear inequalities for the aggregate frontier. -/

def linearRisk (k : ℕ) (x y : ℝ) := x^(k+1)+((k:ℝ)+1)*x^k*(y-x)

def tangent_stmt : Prop :=
  ∀ (k : ℕ) (x y : ℝ), 0 ≤ x → 0 ≤ y →
    linearRisk k x y ≤ y^(k+1) ∧ (k ≠ 0 → x ≠ y → linearRisk k x y < y^(k+1))

theorem tangent : tangent_stmt := by
  intro k x y hx hy
  unfold linearRisk
  constructor
  · rcases le_total x y with h | h
    · linarith [(power_sandwich x y k hx h).1]
    · linarith [(power_sandwich y x k hy h).2]
  · intro hk h
    cases k with
    | zero => contradiction
    | succ k =>
      push_cast
      rcases h.lt_or_gt with he | he
      · linarith [(power_strict x y k hx he).1]
      · linarith [(power_strict y x k hy he).2]

def direction_required_stmt : Prop :=
  ∀ {ι : Type} (s : Finset ι) (μ p q : ι → ℝ) (k : ℕ),
    k ≠ 0 → (∀ i ∈ s, 0 < μ i) → (∀ i ∈ s, p i ≤ 1 ∧ q i ≤ 1) →
    (∃ i ∈ s, p i ≠ q i) →
    (∑ i ∈ s, μ i*(1-q i)^(k+1)) ≤ (∑ i ∈ s, μ i*(1-p i)^(k+1)) →
    0 < ∑ i ∈ s, μ i*(1-p i)^k*(q i-p i)

theorem direction_required : direction_required_stmt := by
  intro ι s μ p q k hk hm hp h h'
  have ht : (∑ i ∈ s, μ i*linearRisk k (1-p i) (1-q i)) <
      (∑ i ∈ s, μ i*(1-q i)^(k+1)) := by
    apply sum_lt_sum
    · intro i hi
      exact mul_le_mul_of_nonneg_left (tangent k _ _ (sub_nonneg.mpr (hp i hi).1)
        (sub_nonneg.mpr (hp i hi).2)).1 (hm i hi).le
    · obtain ⟨i,hi,he⟩ := h
      exact ⟨i,hi,mul_lt_mul_of_pos_left ((tangent k _ _ (sub_nonneg.mpr (hp i hi).1)
        (sub_nonneg.mpr (hp i hi).2)).2 hk (by intro he';apply he;linarith)) (hm i hi)⟩
  have he : (∑ i ∈ s, μ i*linearRisk k (1-p i) (1-q i)) =
      (∑ i ∈ s, μ i*(1-p i)^(k+1))-((k:ℝ)+1)*(∑ i ∈ s, μ i*(1-p i)^k*(q i-p i)) := by
    rw [mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    unfold linearRisk
    ring
  rw [he] at ht
  apply pos_of_mul_pos_right _ (by positivity : (0:ℝ) ≤ k+1)
  linarith

def tangent_price_stmt : Prop :=
  ∀ {ι κ : Type} (s : Finset ι) (t : Finset κ) (μ p q : ι → ℝ)
    (k : κ → ℕ) (weight base : κ → ℝ) (price : ℝ),
    (∀ i ∈ s, 0 ≤ μ i) → (∀ i ∈ s, p i ≤ 1 ∧ q i ≤ 1) →
    (∀ j ∈ t, 0 ≤ weight j) → (∑ j ∈ t, weight j) = 1 →
    (∀ j ∈ t, (∑ i ∈ s, μ i*(1-q i)^(k j+1))-base j ≤ price) →
    (∑ j ∈ t, weight j*((∑ i ∈ s, μ i*linearRisk (k j) (1-p i) (1-q i))-base j)) ≤ price

theorem tangent_price : tangent_price_stmt := by
  intro ι κ s t μ p q k w base price hμ hp hw he h
  calc
    _ ≤ ∑ j ∈ t, w j*price := by
      apply sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_left _ (hw j hj)
      apply le_trans _ (h j hj)
      apply sub_le_sub _ le_rfl
      apply sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (tangent _ _ _ (sub_nonneg.mpr (hp i hi).1)
        (sub_nonneg.mpr (hp i hi).2)).1 (hμ i hi)
    _ = _ := by rw [← sum_mul,he,one_mul]

def derandomization_stmt : Prop :=
  ∀ {ι : Type} (s : Finset ι) (p x : ι → ℝ) (k : ℕ),
    (∀ i ∈ s, 0 ≤ p i) → (∑ i ∈ s, p i) = 1 → (∀ i ∈ s, 0 ≤ x i) →
    (∑ i ∈ s, p i*x i)^(k+1) ≤ (∑ i ∈ s, p i*(x i)^(k+1))

theorem derandomization : derandomization_stmt := by
  intro ι s p x k hp h hx
  let z := ∑ i ∈ s, p i*x i
  have hz : 0 ≤ z := sum_nonneg fun i hi => mul_nonneg (hp i hi) (hx i hi)
  have he : (∑ i ∈ s, p i*linearRisk k z (x i)) = z^(k+1) := by
    have hv : (∑ i ∈ s, p i*(x i-z)) = 0 := by
      simp only [mul_sub,sum_sub_distrib, ← sum_mul,h,one_mul]
      exact sub_self _
    simp only [linearRisk, mul_add, sum_add_distrib, ← sum_mul,h,one_mul]
    have he' : (∑ i ∈ s, p i*(((k:ℝ)+1)*z^k*(x i-z))) =
        ((k:ℝ)+1)*z^k*(∑ i ∈ s, p i*(x i-z)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    rw [he',hv,mul_zero,add_zero]
  change z^(k+1) ≤ _
  rw [← he]
  apply sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_left (tangent k z (x i) hz (hx i hi)).1 (hp i hi)

def omitted_tail_stmt : Prop :=
  ∀ (p δ ε : ℝ) (k K : ℕ), 0 ≤ ε → 0 ≤ δ → ε*δ ≤ p → p ≤ 1 → K ≤ k →
    (1-p)^k ≤ Real.exp (-(K:ℝ)*ε*δ)

theorem omitted_tail : omitted_tail_stmt := by
  intro p δ ε k K he hd hl hu hk
  calc
    _ ≤ Real.exp (-p)^k := pow_le_pow_left₀ (sub_nonneg.mpr hu)
      (by linarith [Real.add_one_le_exp (-p)]) k
    _ ≤ _ := by
      rw [← Real.exp_nat_mul,Real.exp_le_exp]
      have hm : (K:ℝ) ≤ k := by exact_mod_cast hk
      nlinarith only [mul_le_mul hm hl (mul_nonneg he hd) (by positivity)]

/-! Algebraic paths for positive-probability activation.
A Boolean flag marks logistic (always live) prompts. The positive scale
may be selected from any nonempty set of mixed-group step lengths. -/

def live {ι : Type} (L : ι → Bool) (x : ι → ℝ) (j : ι) : Prop :=
  L j = true ∨ 0 < x j

def sizeAt (logistic : Bool) (s m : ℝ) : ℝ :=
  if logistic then s else 2*s/m

def fire {ι : Type} (K : ι → ι → ℝ) (L : ι → Bool) (allowed : Set ℝ)
    (x y : ι → ℝ) : Prop :=
  ∃ j : ι, ∃ s ∈ allowed, live L x j ∧
    ∀ i, y i = x i + K i j * sizeAt (L j) s (x j)

def edge {ι : Type} (K : ι → ι → ℝ) (j i : ι) : Prop := 0 < K i j

def transmitted {ι : Type} (K : ι → ι → ℝ) (L : ι → Bool) (x : ι → ℝ) (i : ι) :=
  ∃ j, live L x j ∧ Relation.ReflTransGen (edge K) j i

def fire_positive_stmt : Prop :=
  ∀ (b : Bool) (s m : ℝ), 0 < s → b = true ∨ 0 < m → 0 < sizeAt b s m

theorem fire_positive : fire_positive_stmt := by
  intro b s m hs h
  unfold sizeAt
  split
  · exact hs
  next hb =>
    have hm := h.resolve_left hb
    positivity

def first_opening_stmt : Prop :=
  ∀ {ι : Type} (K : ι → ι → ℝ) (L : ι → Bool) (allowed : Set ℝ)
    (x y : ι → ℝ), (∀ s ∈ allowed, 0 < s) →
    Relation.ReflTransGen (fire K L allowed) x y → ∀ i, live L y i → transmitted K L x i

theorem first_opening : first_opening_stmt := by
  intro ι K L allowed x y hp h
  induction h with
  | refl =>
    intro i hi
    exact ⟨i,hi,.refl⟩
  | @tail y z _ step ih =>
    intro i hi
    by_cases he : live L y i
    · exact ih i he
    obtain ⟨j,s,hs,hj,hz⟩ := step
    obtain ⟨k,hk,hkj⟩ := ih j hj
    have hi' : 0 < z i := hi.resolve_left (fun h => he (Or.inl h))
    have hn : y i ≤ 0 := le_of_not_gt (fun h => he (Or.inr h))
    have hj' := fire_positive (L j) s (y j) (hp s hs) hj
    have hki : 0 < K i j := pos_of_mul_pos_left
      (show 0 < K i j*sizeAt (L j) s (y j) by linarith [hz i]) hj'.le
    exact ⟨k,hk,hkj.tail hki⟩

def repeat_fire_stmt : Prop :=
  ∀ {ι : Type} (K : ι → ι → ℝ) (L : ι → Bool) (allowed : Set ℝ)
    (x : ι → ℝ) (j : ι) (s V : ℝ), s ∈ allowed → 0 < s → 0 ≤ K j j →
    live L x j → 0 ≤ V →
    ∃ u : ℝ, V ≤ u ∧
      Relation.ReflTransGen (fire K L allowed) x (fun i => x i + K i j*u)

theorem repeat_fire : repeat_fire_stmt := by
  intro ι K L allowed x j s V hs hp hk hj hv
  let B := 1+|x j|+K j j*V
  have hb : 1 ≤ B := by unfold B;linarith [abs_nonneg (x j),mul_nonneg hk hv]
  have hb' : 0 < B := by linarith
  have he := div_pos hp hb'
  have step (n : ℕ) : ∃ u : ℝ, 0 ≤ u ∧ (V ≤ u ∨ (n:ℝ)*(s/B) ≤ u) ∧
      Relation.ReflTransGen (fire K L allowed) x (fun i => x i + K i j*u) := by
    induction n with
    | zero =>
      refine ⟨0, le_rfl, Or.inr (by simp), ?_⟩
      simpa using (Relation.ReflTransGen.refl (r := fire K L allowed) (a := x))
    | succ n ih =>
      obtain ⟨u,hu,ht,hx⟩ := ih
      by_cases hit : V ≤ u
      · exact ⟨u,hu,Or.inl hit,hx⟩
      have hn := ht.resolve_left hit
      let y := fun i => x i + K i j*u
      have hy : live L y j := by
        rcases hj with h | h
        · exact Or.inl h
        · exact Or.inr (add_pos_of_pos_of_nonneg h (mul_nonneg hk hu))
      let d := sizeAt (L j) s (y j)
      have hd : s/B ≤ d := by
        unfold d sizeAt
        split
        · rw [div_le_iff₀ hb']
          nlinarith
        next heq =>
          have hl := hy.resolve_left heq
          have hle : y j ≤ B := by
            dsimp [y,B]
            linarith [le_abs_self (x j),mul_le_mul_of_nonneg_left (le_of_not_ge hit) hk]
          rw [div_le_div_iff₀ hb' hl]
          nlinarith
      refine ⟨u+d,by linarith,Or.inr ?_,.tail hx ?_⟩
      · push_cast
        linarith
      · refine ⟨j,s,hs,hy,?_⟩
        intro i
        change x i+K i j*(u+d) = x i+K i j*u+K i j*d
        ring
  obtain ⟨n,hn⟩ := exists_nat_gt (V/(s/B))
  have ht := (div_lt_iff₀ he).mp hn
  obtain ⟨u,_,hit,hx⟩ := step n
  exact ⟨u,hit.elim id (fun h => ht.le.trans h),hx⟩

def activation_graph_stmt : Prop :=
  ∀ {ι : Type} (K : ι → ι → ℝ) (L : ι → Bool) (allowed : Set ℝ)
    (x : ι → ℝ) (i : ι), (∀ j, 0 ≤ K j j) → allowed.Nonempty →
    (∀ s ∈ allowed, 0 < s) →
    ((∃ y, Relation.ReflTransGen (fire K L allowed) x y ∧ live L y i) ↔
      transmitted K L x i)

theorem activation_graph : activation_graph_stmt := by
  intro ι K L allowed x i hk hn hp
  constructor
  · rintro ⟨y,hy,hi⟩
    exact first_opening K L allowed x y hp hy i hi
  · rintro ⟨j,hj,h⟩
    obtain ⟨s,hs⟩ := hn
    induction h with
    | refl => exact ⟨x,.refl,hj⟩
    | @tail k i _ he ih =>
      obtain ⟨y,hy,hl⟩ := ih
      have hi : 0 < K i k := he
      let V := (1+|y i|)/K i k
      obtain ⟨u,hu,hpath⟩ := repeat_fire K L allowed y k s V hs (hp s hs)
        (hk k) hl (by unfold V; positivity)
      refine ⟨_,hy.trans hpath,Or.inr ?_⟩
      have hv := (div_le_iff₀ hi).mp hu
      dsimp only
      linarith [neg_le_abs (y i)]

def fourth_clock_stmt : Prop :=
  ∀ u p h m C a b : ℝ, 0 ≤ u → 0 ≤ p → 0 ≤ h → 1 ≤ m →
    0 ≤ a → u ≤ C*m → p*m^2 ≤ b → h*m ≤ a →
    p*((u+h)^4-u^4) ≤ 4*(C+a)^3*a*b

theorem fourth_clock : fourth_clock_stmt := by
  intro u p h m C a b hu hp hh hm ha hc hb he
  have hm' : 0 < m := by linarith
  have hb' : 0 ≤ b := le_trans (by positivity) hb
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left (hu.trans hc) hm'
  have h₁ : u+h ≤ (C+a)*m := by nlinarith
  have h₂ := pow_le_pow_left₀ (add_nonneg hu hh) h₁ 3
  have h₃ : p*m^2*(h*m) ≤ b*a := mul_le_mul hb he (by positivity) hb'
  have hs := (power_sandwich u (u+h) 3 hu (by linarith)).2
  norm_num at hs
  calc
    _ ≤ p*(4*(u+h)^3*h) := mul_le_mul_of_nonneg_left (by linarith) hp
    _ ≤ p*(4*((C+a)*m)^3*h) := by gcongr
    _ = 4*(C+a)^3*(p*m^2*(h*m)) := by ring
    _ ≤ _ := by rw [mul_assoc _ a b, mul_comm a b];gcongr

def gated_exponents_stmt : Prop :=
  ∀ (e c : ℝ) (drift : Seq), 0 < e → e < 1/12 → 0 < c →
    (∀ n : ℕ, c*((n:ℝ)^(3*(1/4+e):ℝ))⁻¹ ≤ drift n) →
    ¬ Summable drift

theorem gated_exponents : gated_exponents_stmt := by
  intro e c drift _ hf hc h hs
  have hi : Summable (fun n : ℕ => ((n:ℝ)^(3*(1/4+e):ℝ))⁻¹) := by
    apply Summable.of_nonneg_of_le (f := fun n => drift n/c) _ _ (hs.div_const c)
    · intro n
      positivity
    · intro n
      exact (le_div_iff₀' hc).mpr (h n)
  have ht := Real.summable_nat_rpow_inv.mp hi
  linarith

def relay_stmt : Prop :=
  ∀ (u v : ℝ), 0 < u → v = 0 →
    let first := u+2*v
    let second := 2*u+5*v
    let gate := -1+v
    0 < first ∧ second = 2*first ∧ gate < 0 ∧ Real.exp (-second) = Real.exp (-first)^2

theorem relay : relay_stmt := by
  intro u v hu hv first second gate
  unfold first second gate
  rw [hv]
  refine ⟨by linarith,by ring,by norm_num,?_⟩
  rw [sq, ← Real.exp_add]
  exact congrArg Real.exp (by ring)

def triangular_gate_stmt : Prop :=
  ∀ {ι : Type} (s : Finset ι) (deg : ι → ℕ) (basis : ι → ι → ℝ) (c : ι → ℝ),
    (∀ i ∈ s, basis i i = 1) →
    (∀ i ∈ s, ∀ j ∈ s, j ≠ i → deg i ≤ deg j → basis i j = 0) →
    (∀ i ∈ s, (∑ j ∈ s, basis i j*c j) = 0) → ∀ i ∈ s, c i = 0

theorem triangular_gate : triangular_gate_stmt := by
  intro ι s deg f c hd hu hz
  have step (n : ℕ) : ∀ i ∈ s, deg i < n → c i = 0 := by
    induction n with
    | zero => intro i _ h;omega
    | succ n ih =>
      intro i hi h
      have he := hz i hi
      rw [sum_eq_single_of_mem i hi,hd i hi,one_mul] at he
      · exact he
      · intro j hj hji
        rcases lt_or_ge (deg j) (deg i) with ht | ht
        · rw [ih j hj (by omega),mul_zero]
        · rw [hu i hi j hj hji ht,zero_mul]
  exact fun i hi => step (deg i+1) i hi (Nat.lt_succ_self _)

def discovery_bounds_stmt : Prop :=
  ∀ {ι : Type} (s : Finset ι) (p : ι → ℝ) (G : ℕ),
    (∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1/2) →
    Real.exp (-2*G*(∑ i ∈ s, p i)) ≤ (∏ i ∈ s, (1-p i)^G) ∧
    (∏ i ∈ s, (1-p i)^G) ≤ Real.exp (-(G:ℝ)*(∑ i ∈ s, p i))

theorem discovery_bounds : discovery_bounds_stmt := by
  intro ι s p G h
  constructor
  · rw [Finset.prod_pow,show -2*(G:ℝ)*(∑ i ∈ s,p i) = G*(-2*(∑ i ∈ s,p i)) by ring,
      Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (silence_product s p _ h le_rfl) G
  · rw [mul_sum,Real.exp_sum]
    apply Finset.prod_le_prod
    · intro i hi
      exact pow_nonneg (by linarith [(h i hi).2]) _
    · intro i hi
      simpa only [mul_one] using omitted_tail (p i) 1 (p i) G G (h i hi).1
        (by norm_num) (by simp) (by linarith [(h i hi).2]) le_rfl

/-! Two different entropy mechanisms. -/

def no_exponential_stmt : Prop :=
  ∀ (H R : Seq) (h r a b δ c C : ℝ), 0 < c → r = b-a*Real.exp h →
    (∀ᶠ n : ℕ in atTop, c*n*Real.exp (-δ*n) ≤ H n-h) →
    (∀ᶠ n in atTop, |R n-r| ≤ C*Real.exp (-δ*n)) →
    (∀ᶠ n in atTop, R n = b-a*Real.exp (H n)) → a = 0

theorem no_exponential : no_exponential_stmt := by
  intro H R h r a b δ c C hc hr hh hR hl
  by_contra ha
  have hp : 0 < |a| *Real.exp h*c := by positivity
  have ht : Tendsto (fun n : ℕ => |a| *Real.exp h*c*n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hp
  obtain ⟨n,hn,he,h₁,h₂⟩ :=
    ((ht.eventually (eventually_gt_atTop C)).and (hh.and (hR.and hl))).exists
  have h₃ : Real.exp h*(c*n*Real.exp (-δ*n)) ≤ Real.exp (H n)-Real.exp h :=
    (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le).trans (exp_tangent h (H n))
  have h₄ : R n-r = -a*(Real.exp (H n)-Real.exp h) := by rw [h₂,hr];ring
  rw [h₄,abs_mul,abs_neg] at h₁
  have h₅ := mul_le_mul_of_nonneg_left (h₃.trans (le_abs_self _)) (abs_nonneg a)
  nlinarith only [h₁,h₅,mul_lt_mul_of_pos_right hn (Real.exp_pos (-δ*n))]

def bit (p : ℝ) := -p*Real.log p-(1-p)*Real.log (1-p)

def bit_envelope_stmt : Prop :=
  ∀ x E m : ℝ, 0 < x → x < 1 → 0 < m → m*x ≤ E →
    x*(-Real.log E+Real.log m) ≤ bit x ∧ bit x ≤ x*(-Real.log E)+E

theorem bit_envelope : bit_envelope_stmt := by
  intro x E m hx hx' hm he
  have hE := (mul_pos hm hx).trans_le he
  have hy := sub_pos.mpr hx'
  unfold bit
  constructor
  · have hl := Real.log_le_log (mul_pos hm hx) he
    rw [Real.log_mul hm.ne' hx.ne'] at hl
    have hh := Real.log_nonpos hy.le (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hl hx.le,mul_nonpos_of_nonneg_of_nonpos hy.le hh]
  · have hl := Real.log_le_sub_one_of_pos (div_pos hE hx)
    rw [Real.log_div hE.ne' hx.ne'] at hl
    have h₁ : x*(Real.log E - Real.log x) ≤ E-x := by
      field_simp at hl
      linarith
    have h₂ := Real.log_le_sub_one_of_pos (inv_pos.mpr hy)
    rw [Real.log_inv] at h₂
    field_simp at h₂
    linarith

def mean_entropy_stmt : Prop :=
  ∀ {ι : Type} (s : Finset ι) (p u : ι → ℝ) (E m : ℝ), 0 < m →
    (∀ i ∈ s, m ≤ p i ∧ 0 < u i ∧ u i < 1) → (∑ i ∈ s, p i) = 1 →
    E = ∑ i ∈ s, p i*u i →
    E*(-Real.log E+Real.log m) ≤ (∑ i ∈ s, p i*bit (u i)) ∧
      (∑ i ∈ s, p i*bit (u i)) ≤ E*(-Real.log E+1)

theorem mean_entropy : mean_entropy_stmt := by
  intro ι s p u E m hm h hs he
  have hp (i : ι) (hi : i ∈ s) : 0 ≤ p i := hm.le.trans (h i hi).1
  have hl (i : ι) (hi : i ∈ s) : m*u i ≤ E := by
    rw [he]
    apply le_trans (mul_le_mul_of_nonneg_right (h i hi).1 (h i hi).2.1.le)
    exact single_le_sum (fun j hj => mul_nonneg (hp j hj) (h j hj).2.1.le) hi
  constructor
  · calc
      _ = ∑ i ∈ s, p i*(u i*(-Real.log E+Real.log m)) := by
        simp only [← mul_assoc, ← sum_mul, ← he]
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left
          (bit_envelope _ _ _ (h i hi).2.1 (h i hi).2.2 hm (hl i hi)).1 (hp i hi)
  · calc
      _ ≤ ∑ i ∈ s, p i*(u i*(-Real.log E)+E) := by
        apply sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left
          (bit_envelope _ _ _ (h i hi).2.1 (h i hi).2.2 hm (hl i hi)).2 (hp i hi)
      _ = _ := by
        simp only [mul_add,sum_add_distrib, ← mul_assoc, ← sum_mul, ← he,hs,one_mul,mul_one]

lemma negligible_log {x : Seq} (h : Tendsto x atTop atTop) :
    Tendsto (fun n => Real.log (x n)/x n) atTop (𝓝 0) := by
  have hs : Tendsto (fun n => Real.sqrt (x n)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro c
    filter_upwards [h.eventually (eventually_ge_atTop (c^2))] with n hn
    exact (le_abs_self c).trans ((Real.sqrt_sq_eq_abs c) ▸ Real.sqrt_le_sqrt hn)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x := (0:ℝ))) (hs.const_div_atTop 2)
  · filter_upwards [h.eventually (eventually_ge_atTop 1)] with n hn
    exact div_nonneg (Real.log_nonneg hn) (by linarith)
  · filter_upwards [h.eventually (eventually_gt_atTop 0)] with n hn
    have hi := Real.sqrt_pos.mpr hn
    have hl := Real.log_le_sub_one_of_pos hi
    rw [Real.log_sqrt hn.le] at hl
    rw [div_le_div_iff₀ hn hi]
    nlinarith [mul_le_mul_of_nonneg_right hl hi.le, Real.sq_sqrt hn.le]

def terminal_entropy_stmt : Prop :=
  ∀ (E H gap : Seq) (C : ℝ), (∀ n, 0 < E n ∧ 0 < H n) →
    Tendsto (fun n => -Real.log (E n)) atTop atTop →
    (∀ n, E n*(-Real.log (E n)-C) ≤ H n ∧ H n ≤ E n*(-Real.log (E n)+1)) →
    Tendsto (fun n => gap n/E n) atTop (𝓝 1) →
    Tendsto (fun n => gap n*(-Real.log (H n))/H n) atTop (𝓝 1)

theorem terminal_entropy : terminal_entropy_stmt := by
  intro E H gap C hp hL hb hg
  let y := fun n => H n/E n
  let L := fun n => -Real.log (E n)
  have lows (n : ℕ) : L n-C ≤ y n := (le_div_iff₀' (hp n).1).mpr (hb n).1
  have highs (n : ℕ) : y n ≤ L n+1 := (div_le_iff₀' (hp n).1).mpr (hb n).2
  have hy : Tendsto y atTop atTop := by
    apply tendsto_atTop.mpr
    intro a
    filter_upwards [hL.eventually (eventually_ge_atTop (a+C))] with n hn
    change a+C ≤ L n at hn
    linarith [lows n]
  have h₁ : Tendsto (fun n => L n/y n) atTop (𝓝 1) := by
    have hlow := (tendsto_const_nhds (x := (1:ℝ))).sub (hy.const_div_atTop 1)
    have hhigh := (tendsto_const_nhds (x := (1:ℝ))).add (hy.const_div_atTop C)
    simp only [sub_zero,add_zero] at hlow hhigh
    apply hlow.squeeze hhigh
    · intro n
      have hpos := div_pos (hp n).2 (hp n).1
      change 0 < y n at hpos
      field_simp
      linarith [highs n]
    · intro n
      have hpos := div_pos (hp n).2 (hp n).1
      change 0 < y n at hpos
      field_simp
      linarith [lows n]
  have ht := hg.mul (h₁.sub (negligible_log hy))
  rw [sub_zero,mul_one] at ht
  apply ht.congr'
  filter_upwards with n
  obtain ⟨hE,hH⟩ := hp n
  dsimp [L,y]
  rw [Real.log_div hH.ne' hE.ne']
  field_simp
  ring

/-! Finite-grid radius normalization and the sign of a sampled scale update. -/

def radial_entropy_stmt : Prop :=
  ∀ {ι : Type} (s : Finset ι) (p r : ι → ℝ) (Z t : ℝ),
    0 < Z → (∑ i ∈ s, p i) = 1 → (∀ i ∈ s, p i = Real.exp (-r i/t)/Z) →
    (∑ i ∈ s, -p i*Real.log (p i)) = Real.log Z+(∑ i ∈ s, p i*r i)/t

theorem radial_entropy : radial_entropy_stmt := by
  intro ι s p r Z t hz hp h
  calc
    _ = ∑ i ∈ s, (p i*Real.log Z+p i*r i/t) := by
      apply sum_congr rfl
      intro i hi
      have hh : Real.log (p i) = -r i/t-Real.log Z := by
        rw [h i hi,Real.log_div (Real.exp_ne_zero _) hz.ne',Real.log_exp]
      rw [hh]
      ring
    _ = _ := by
      simp only [sum_add_distrib,← sum_mul,hp,one_mul,div_eq_mul_inv]

def radial_step_stmt : Prop :=
  ∀ {ι : Type} (win lose : Finset ι) (r : ι → ℝ) (center : ℝ),
    win.Nonempty → lose.Nonempty →
    (∀ i ∈ win, ∀ j ∈ lose, r i < r j) →
    (lose.card:ℝ)*(∑ i ∈ win, (r i-center)) -
      (win.card:ℝ)*(∑ j ∈ lose, (r j-center)) < 0

theorem radial_step : radial_step_stmt := by
  intro ι win lose r center hw hl h
  have hi : (∑ i ∈ win, ∑ j ∈ lose, (r i-center)) <
      (∑ _ ∈ win, ∑ j ∈ lose, (r j-center)) := by
    apply sum_lt_sum_of_nonempty hw
    intro i hh
    apply sum_lt_sum_of_nonempty hl
    intro j hj
    exact sub_lt_sub_right (h i hh j hj) _
  simp only [sum_const,nsmul_eq_mul, ← mul_sum] at hi
  exact sub_neg.mpr hi

def radial_law_stmt : Prop :=
  ∀ (s M d H F c e h : ℝ) (ν : ℕ), 0 < s → 0 < M → 0 < d →
    H = d*(Real.log (2*s)+1)+h → F = c*(s/(d*M))^ν*(1+e) →
    F = c/(2*Real.exp 1*d*M)^ν * Real.exp (ν/d*H) * (1+e) * Real.exp (-(ν/d)*h)

theorem radial_law : radial_law_stmt := by
  intro s M d H F c e h ν hs hM hd hH hF
  have he : Real.exp (ν/d*H)*Real.exp (-(ν/d)*h) = (2*s*Real.exp 1)^ν := by
    rw [← Real.exp_add,hH,show (ν:ℝ)/d*(d*(Real.log (2*s)+1)+h)+(-(ν/d))*h =
        ν*(Real.log (2*s)+1) by field_simp;ring,
      Real.exp_nat_mul,Real.exp_add,Real.exp_log (by positivity)]
  rw [hF, mul_right_comm _ (1+e), mul_assoc _ (Real.exp _) (Real.exp _),he]
  rw [show s/(d*M) = (2*s*Real.exp 1)/(2*Real.exp 1*d*M) by
    field_simp, div_pow, div_mul_eq_mul_div, mul_div_assoc]

end

end Coverage

-- Public statement comparisons and dependency reports.
example : Coverage.group_update_stmt := Coverage.group_update
#print axioms Coverage.group_update
example : Coverage.jump_envelope_stmt := Coverage.jump_envelope
#print axioms Coverage.jump_envelope
example : Coverage.mixed_lower_stmt := Coverage.mixed_lower
#print axioms Coverage.mixed_lower
example : Coverage.inverse_order_stmt := Coverage.inverse_order
#print axioms Coverage.inverse_order
example : Coverage.comparison_stmt := Coverage.comparison
#print axioms Coverage.comparison
example : Coverage.column_growth_stmt := Coverage.column_growth
#print axioms Coverage.column_growth
example : Coverage.threshold_row_stmt := Coverage.threshold_row
#print axioms Coverage.threshold_row
example : Coverage.obstruction_stmt := Coverage.obstruction
#print axioms Coverage.obstruction
example : Coverage.mass_range_stmt := Coverage.mass_range
#print axioms Coverage.mass_range
example : Coverage.jump_band_stmt := Coverage.jump_band
#print axioms Coverage.jump_band
example : Coverage.cross_penalty_stmt := Coverage.cross_penalty
#print axioms Coverage.cross_penalty
example : Coverage.single_move_stmt := Coverage.single_move
#print axioms Coverage.single_move
example : Coverage.excess_stmt := Coverage.excess
#print axioms Coverage.excess
example : Coverage.drift_column_stmt := Coverage.drift_column
#print axioms Coverage.drift_column
example : Coverage.small_tilt_stmt := Coverage.small_tilt
#print axioms Coverage.small_tilt
example : Coverage.drift_stmt := Coverage.drift
#print axioms Coverage.drift
example : Coverage.drift_budget_stmt := Coverage.drift_budget
#print axioms Coverage.drift_budget
example : Coverage.signs_stmt := Coverage.signs
#print axioms Coverage.signs
example : Coverage.hazard_budget_stmt := Coverage.hazard_budget
#print axioms Coverage.hazard_budget
example : Coverage.positive_clock_stmt := Coverage.positive_clock
#print axioms Coverage.positive_clock
example : Coverage.harmonic_compare_stmt := Coverage.harmonic_compare
#print axioms Coverage.harmonic_compare
example : Coverage.critical_hazard_stmt := Coverage.critical_hazard
#print axioms Coverage.critical_hazard
example : Coverage.squeeze_clock_stmt := Coverage.squeeze_clock
#print axioms Coverage.squeeze_clock
example : Coverage.quota_gap_stmt := Coverage.quota_gap
#print axioms Coverage.quota_gap
example : Coverage.quota_stop_stmt := Coverage.quota_stop
#print axioms Coverage.quota_stop
example : Coverage.silence_product_stmt := Coverage.silence_product
#print axioms Coverage.silence_product
example : Coverage.silenced_tail_stmt := Coverage.silenced_tail
#print axioms Coverage.silenced_tail
example : Coverage.determinant_test_stmt := Coverage.determinant_test
#print axioms Coverage.determinant_test
example : Coverage.two_rates_stmt := Coverage.two_rates
#print axioms Coverage.two_rates
example : Coverage.race_exponent_stmt := Coverage.race_exponent
#print axioms Coverage.race_exponent
example : Coverage.barrier_step_stmt := Coverage.barrier_step
#print axioms Coverage.barrier_step
example : Coverage.barrier_cost_stmt := Coverage.barrier_cost
#print axioms Coverage.barrier_cost
example : Coverage.matching_path_stmt := Coverage.matching_path
#print axioms Coverage.matching_path
example : Coverage.move_cost_stmt := Coverage.move_cost
#print axioms Coverage.move_cost
example : Coverage.race_tail_stmt := Coverage.race_tail
#print axioms Coverage.race_tail
example : Coverage.directed_moves_stmt := Coverage.directed_moves
#print axioms Coverage.directed_moves
example : Coverage.steering_stmt := Coverage.steering
#print axioms Coverage.steering
example : Coverage.alignment_stmt := Coverage.alignment
#print axioms Coverage.alignment
example : Coverage.cone_margins_stmt := Coverage.cone_margins
#print axioms Coverage.cone_margins
example : Coverage.exit_side_stmt := Coverage.exit_side
#print axioms Coverage.exit_side
example : Coverage.outward_budget_stmt := Coverage.outward_budget
#print axioms Coverage.outward_budget
example : Coverage.rescue_limit_stmt := Coverage.rescue_limit
#print axioms Coverage.rescue_limit
example : Coverage.coverage_gain_stmt := Coverage.coverage_gain
#print axioms Coverage.coverage_gain
example : Coverage.single_crossing_stmt := Coverage.single_crossing
#print axioms Coverage.single_crossing
example : Coverage.calendar_margin_stmt := Coverage.calendar_margin
#print axioms Coverage.calendar_margin
example : Coverage.power_sandwich_stmt := Coverage.power_sandwich
#print axioms Coverage.power_sandwich
example : Coverage.power_strict_stmt := Coverage.power_strict
#print axioms Coverage.power_strict
example : Coverage.budget_peak_stmt := Coverage.budget_peak
#print axioms Coverage.budget_peak
example : Coverage.peak_logit_stmt := Coverage.peak_logit
#print axioms Coverage.peak_logit
example : Coverage.greedy_order_stmt := Coverage.greedy_order
#print axioms Coverage.greedy_order
example : Coverage.greedy_reward_stmt := Coverage.greedy_reward
#print axioms Coverage.greedy_reward
example : Coverage.path_entropy_stmt := Coverage.path_entropy
#print axioms Coverage.path_entropy
example : Coverage.floor_program_stmt := Coverage.floor_program
#print axioms Coverage.floor_program
example : Coverage.all_budgets_stmt := Coverage.all_budgets
#print axioms Coverage.all_budgets
example : Coverage.dominates_floor_stmt := Coverage.dominates_floor
#print axioms Coverage.dominates_floor
example : Coverage.eventual_loss_stmt := Coverage.eventual_loss
#print axioms Coverage.eventual_loss
example : Coverage.first_loss_stmt := Coverage.first_loss
#print axioms Coverage.first_loss
example : Coverage.frontier_separation_stmt := Coverage.frontier_separation
#print axioms Coverage.frontier_separation
example : Coverage.tangent_stmt := Coverage.tangent
#print axioms Coverage.tangent
example : Coverage.direction_required_stmt := Coverage.direction_required
#print axioms Coverage.direction_required
example : Coverage.tangent_price_stmt := Coverage.tangent_price
#print axioms Coverage.tangent_price
example : Coverage.derandomization_stmt := Coverage.derandomization
#print axioms Coverage.derandomization
example : Coverage.omitted_tail_stmt := Coverage.omitted_tail
#print axioms Coverage.omitted_tail
example : Coverage.fire_positive_stmt := Coverage.fire_positive
#print axioms Coverage.fire_positive
example : Coverage.first_opening_stmt := Coverage.first_opening
#print axioms Coverage.first_opening
example : Coverage.repeat_fire_stmt := Coverage.repeat_fire
#print axioms Coverage.repeat_fire
example : Coverage.activation_graph_stmt := Coverage.activation_graph
#print axioms Coverage.activation_graph
example : Coverage.fourth_clock_stmt := Coverage.fourth_clock
#print axioms Coverage.fourth_clock
example : Coverage.gated_exponents_stmt := Coverage.gated_exponents
#print axioms Coverage.gated_exponents
example : Coverage.relay_stmt := Coverage.relay
#print axioms Coverage.relay
example : Coverage.triangular_gate_stmt := Coverage.triangular_gate
#print axioms Coverage.triangular_gate
example : Coverage.discovery_bounds_stmt := Coverage.discovery_bounds
#print axioms Coverage.discovery_bounds
example : Coverage.no_exponential_stmt := Coverage.no_exponential
#print axioms Coverage.no_exponential
example : Coverage.bit_envelope_stmt := Coverage.bit_envelope
#print axioms Coverage.bit_envelope
example : Coverage.mean_entropy_stmt := Coverage.mean_entropy
#print axioms Coverage.mean_entropy
example : Coverage.terminal_entropy_stmt := Coverage.terminal_entropy
#print axioms Coverage.terminal_entropy
example : Coverage.radial_entropy_stmt := Coverage.radial_entropy
#print axioms Coverage.radial_entropy
example : Coverage.radial_step_stmt := Coverage.radial_step
#print axioms Coverage.radial_step
example : Coverage.radial_law_stmt := Coverage.radial_law
#print axioms Coverage.radial_law

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push

/-!
# A rational test for the losses of causal queries

Time indices start at zero. A row uses only strictly earlier columns.
The first part works for arbitrary real triangular arrays, with no sign,
Toeplitz, or fixed-memory restriction. It constructs a weighted contraction
from the measured energy of the array. The rational test is stated for
general finite lists of poles in Newton form.
-/

open Finset Real

namespace Queries

noncomputable section

abbrev Vec := ℕ → ℝ
abbrev Table := ℕ → ℕ → ℝ

def cost (T : Table) (n : ℕ) : ℝ :=
  ∑ t ∈ range n, ∑ j ∈ range t, T t j ^ 2

def weight (T : Table) (y : ℝ) (n : ℕ) : ℝ :=
  exp (-(cost T n) / (2 * y ^ 2))

def action (T : Table) (v : Vec) (t : ℕ) : ℝ :=
  ∑ j ∈ range t, T t j * v j

lemma cost_nonneg (T : Table) (n : ℕ) : 0 ≤ cost T n :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma cost_mono (T : Table) : Monotone (cost T) := by
  intro a b hab
  exact sum_le_sum_of_subset_of_nonneg (range_mono hab)
    (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)

lemma weight_pos (T : Table) (y : ℝ) (n : ℕ) : 0 < weight T y n :=
  exp_pos _

lemma weight_antitone (T : Table) (y : ℝ) : Antitone (weight T y) := by
  intro a b hab
  apply exp_le_exp.mpr
  exact div_le_div_of_nonneg_right (neg_le_neg (cost_mono T hab)) (by positivity)

lemma weight_le_one (T : Table) (y : ℝ) (n : ℕ) : weight T y n ≤ 1 := by
  have h := weight_antitone T y (Nat.zero_le n)
  simpa [weight, cost] using h

/-- One energy increment pays for the squared row length. -/
def row_payment_stmt : Prop :=
  ∀ (T : Table) (y : ℝ), 0 < y → ∀ t : ℕ,
    weight T y (t+1) ^ 2 * (∑ j ∈ range t, T t j ^ 2) ≤
      y ^ 2 * (weight T y t ^ 2 - weight T y (t+1) ^ 2)

theorem row_payment : row_payment_stmt := by
  intro T y hy t
  let a := ∑ j ∈ range t, T t j ^ 2
  have hac : cost T (t+1) = cost T t + a := sum_range_succ _ t
  have he : weight T y (t+1) ^ 2 * exp (a / y^2) = weight T y t ^ 2 := by
    unfold weight
    rw [sq (exp _), sq (exp _), ← exp_add, ← exp_add, ← exp_add, hac]
    congr 1
    ring
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a / y^2))
    (sq_nonneg (weight T y (t+1)))
  rw [he, mul_add, mul_one, ← mul_div_assoc, ← le_sub_iff_add_le] at h
  rw [mul_comm (y^2)]
  exact (div_le_iff₀ (by positivity : 0 < y^2)).mp h

/-- A potential proof retains the energy credit available after the prefix. -/
def prefix_credit_stmt : Prop :=
  ∀ (T : Table) (v : Vec) (y : ℝ), 0 < y → ∀ n : ℕ,
    (∑ t ∈ range n, (weight T y (t+1) * action T v t)^2) +
      y^2 * weight T y n ^ 2 * (∑ j ∈ range n, v j ^ 2) ≤
      y^2 * ∑ t ∈ range n, (weight T y (t+1) * v t)^2

theorem prefix_credit : prefix_credit_stmt := by
  intro T v y hy n
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_left
      (sum_mul_sq_le_sq_mul_sq (range n) (T n) v) (sq_nonneg (weight T y (n+1)))
    rw [← mul_assoc] at h
    have hp := mul_le_mul_of_nonneg_right (row_payment T y hy n)
      (show 0 ≤ ∑ j ∈ range n, v j ^ 2 from sum_nonneg fun _ _ => sq_nonneg _)
    simp only [sum_range_succ, mul_pow] at ih ⊢
    unfold action at ih ⊢
    linear_combination ih + h + hp

def damped_action_stmt : Prop :=
  ∀ (T : Table) (v : Vec) (y : ℝ), 0 < y → ∀ n : ℕ,
    (∑ t ∈ range n, (weight T y (t+1) * action T v t)^2) ≤
      y^2 * ∑ t ∈ range n, (weight T y (t+1) * v t)^2

theorem damped_action : damped_action_stmt := by
  intro T v y hy n
  apply le_trans _ (prefix_credit T v y hy n)
  exact le_add_of_nonneg_right <| mul_nonneg (by positivity)
    (sum_nonneg fun _ _ => sq_nonneg _)

/-! ## Finite Euclidean norms and interpolation -/

def size {ι : Type} (s : Finset ι) (v : ι → ℝ) : ℝ :=
  √(∑ j ∈ s, v j ^ 2)

lemma size_nonneg {ι : Type} (s : Finset ι) (v : ι → ℝ) : 0 ≤ size s v :=
  sqrt_nonneg _

lemma size_sq {ι : Type} (s : Finset ι) (v : ι → ℝ) :
    size s v ^ 2 = ∑ t ∈ s, v t ^ 2 :=
  sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

lemma size_congr {ι : Type} {s : Finset ι} {f g : ι → ℝ}
    (h : ∀ i ∈ s, f i = g i) : size s f = size s g := by
  unfold size
  congr 1
  exact sum_congr rfl fun i hi => congrArg (· ^ 2) (h i hi)

lemma size_scale {ι : Type} (s : Finset ι) (v : ι → ℝ) (a : ℝ) :
    size s (fun t => a * v t) = |a| * size s v := by
  unfold size
  simp only [mul_pow, ← mul_sum]
  rw [sqrt_mul (sq_nonneg _), sqrt_sq_eq_abs]

lemma size_inner {ι : Type} (s : Finset ι) (v w : ι → ℝ) :
    (∑ i ∈ s, v i * w i) ≤ size s v * size s w := by
  apply le_of_sq_le_sq _ (mul_nonneg (size_nonneg ..) (size_nonneg ..))
  rw [mul_pow, size_sq, size_sq]
  exact sum_mul_sq_le_sq_mul_sq ..

lemma size_triangle {ι : Type} (s : Finset ι) (v w : ι → ℝ) :
    size s (fun i => v i + w i) ≤ size s v + size s w := by
  refine le_of_sq_le_sq ?_ (add_nonneg (size_nonneg ..) (size_nonneg ..))
  rw [size_sq, add_sq, size_sq, size_sq]
  simp only [add_sq, mul_assoc, sum_add_distrib, ← mul_sum]
  linarith [size_inner s v w]

lemma size_mixture {ι κ : Type} (s : Finset ι) (b : Finset κ)
    (c : κ → ℝ) (v : κ → ι → ℝ) :
    size s (fun i => ∑ j ∈ b, c j * v j i) ≤ ∑ j ∈ b, |c j| * size s (v j) := by
  classical
  induction b using Finset.induction_on with
  | empty => simp [size]
  | @insert k t hk ih =>
    simp only [sum_insert hk]
    exact (size_triangle s (fun i => c k * v k i) _).trans
      (add_le_add (size_scale s (v k) (c k)).le ih)

/-- Normalized finite Hölder, allowing zeros in either array. -/
def mixed_sum_stmt : Prop :=
  ∀ {ι : Type} (s : Finset ι) (f g : ι → ℝ) (A B p : ℝ),
    0 < A → 0 < B → 0 ≤ p → p ≤ 1 →
    (∀ i ∈ s, 0 ≤ f i) → (∀ i ∈ s, 0 ≤ g i) →
    (∑ i ∈ s, f i) ≤ A → (∑ i ∈ s, g i) ≤ B →
    (∑ i ∈ s, f i ^ (1-p) * g i ^ p) ≤ A ^ (1-p) * B ^ p

theorem mixed_sum : mixed_sum_stmt := by
  intro ι s f g A B p hA hB hp hp1 hf hg ha hb
  have hp' : 0 ≤ 1-p := sub_nonneg.mpr hp1
  have h : (∑ i ∈ s, f i ^ (1-p) * g i ^ p) / (A ^ (1-p) * B ^ p) ≤ 1 := by
    rw [sum_div]
    calc
      _ ≤ ∑ i ∈ s, ((1-p)*(f i/A) + p*(g i/B)) := by
        apply sum_le_sum
        intro i hi
        have hi' := Real.geom_mean_le_arith_mean2_weighted hp' hp
          (div_nonneg (hf i hi) hA.le) (div_nonneg (hg i hi) hB.le) (by ring)
        rw [Real.div_rpow (hf i hi) hA.le, Real.div_rpow (hg i hi) hB.le,
          div_mul_div_comm] at hi'
        exact hi'
      _ ≤ 1 := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_div, ← sum_div]
        have h₁ := mul_le_mul_of_nonneg_left ((div_le_one hA).mpr ha) hp'
        have h₂ := mul_le_mul_of_nonneg_left ((div_le_one hB).mpr hb) hp
        linarith
  exact (div_le_one (by positivity)).mp h

def tile (n : ℕ) := range n ×ˢ range n

def entry (d : Vec) (B : Table) (ij : ℕ × ℕ) :=
  d ij.1 * (B ij.1 ij.2 / d ij.2)

def hs (n : ℕ) (d : Vec) (B : Table) := size (tile n) (entry d B)

def plain : Vec := fun _ => 1

lemma hs_sq (n : ℕ) (d : Vec) (B : Table) :
    hs n d B ^ 2 = ∑ i ∈ range n, ∑ j ∈ range n, (d i * (B i j / d j))^2 := by
  unfold hs
  rw [size_sq, tile, sum_product]
  rfl

lemma hs_nonneg (n : ℕ) (d : Vec) (B : Table) : 0 ≤ hs n d B := size_nonneg ..

/-- Interpolation of the entire matrix after damping. -/
def interpolate_stmt : Prop :=
  ∀ (n : ℕ) (d : Vec) (B : Table) (A C p : ℝ), (∀ i, 0 < d i) →
    0 < A → 0 < C → 0 ≤ p → p ≤ 1 →
    hs n plain B ≤ A → hs n d B ≤ C →
    hs n (fun t => d t ^ p) B ≤ A ^ (1-p) * C ^ p

theorem interpolate : interpolate_stmt := by
  intro n d B A C p hd hA hC hp hp1 ha hc
  have hA' := pow_le_pow_left₀ (hs_nonneg ..) ha 2
  have hC' := pow_le_pow_left₀ (hs_nonneg ..) hc 2
  unfold hs at hA' hC' ⊢
  rw [size_sq] at hA' hC'
  have h := mixed_sum (tile n) _ _ (A^2) (C^2) p (by positivity) (by positivity)
    hp hp1 (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _) hA' hC'
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [size_sq, mul_pow, ← Real.rpow_mul_natCast hA.le, ← Real.rpow_mul_natCast hC.le,
    mul_comm (1-p), mul_comm p, Real.rpow_natCast_mul hA.le, Real.rpow_natCast_mul hC.le]
  apply le_trans _ h
  apply sum_le_sum
  rintro ⟨i,j⟩ _
  simp only [entry, plain, div_one, one_mul]
  have he : d i * (B i j / d j) = (d i / d j) * B i j := by ring
  rw [he, mul_pow (d i / d j), Real.mul_rpow (sq_nonneg _) (sq_nonneg _),
    mul_left_comm, ← Real.rpow_add' (sq_nonneg _) (by linarith : 1-p+p ≠ 0),
    sub_add_cancel, Real.rpow_one, ← Real.rpow_natCast_mul
      (div_nonneg (hd i).le (hd j).le), mul_comm (↑(2:ℕ) : ℝ),
    Real.rpow_mul_natCast (div_nonneg (hd i).le (hd j).le),
    Real.div_rpow (hd i).le (hd j).le]
  apply le_of_eq
  ring

def damp (T : Table) (y : ℝ) (t : ℕ) := weight T y (t+1)
def prodLeft (T B : Table) (i j : ℕ) := action T (fun t => B t j) i

/-- Strictly lower triangular arrays lose no more than their own
total energy when conjugated by decreasing diagonal weights. -/
def damped_seed_stmt : Prop :=
  ∀ (T : Table) (n : ℕ) (y : ℝ), (∀ i j, i ≤ j → T i j = 0) →
    hs n (damp T y) T ≤ √(cost T n)

theorem damped_seed : damped_seed_stmt := by
  intro T n y ht
  refine le_of_sq_le_sq ?_ (sqrt_nonneg _)
  rw [hs_sq, sq_sqrt (cost_nonneg ..)]
  apply sum_le_sum
  intro i hi
  calc
    _ ≤ ∑ j ∈ range n, T i j ^ 2 := by
      apply sum_le_sum
      intro j _
      by_cases h : i ≤ j
      · simp [ht i j h]
      · have h₁ : 0 < damp T y j := weight_pos ..
        have h₂ : 0 < damp T y i := weight_pos ..
        have h₃ : damp T y i ≤ damp T y j :=
          weight_antitone T y (Nat.succ_le_succ (le_of_not_ge h))
        have h₄ := pow_le_pow_left₀ (div_nonneg h₂.le h₁.le) ((div_le_one h₁).mpr h₃) 2
        rw [one_pow] at h₄
        rw [show damp T y i * (T i j / damp T y j) = damp T y i / damp T y j * T i j by ring,
          mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) h₄
    _ = ∑ j ∈ range i, T i j ^ 2 := by
      symm
      apply sum_subset (range_mono (le_of_lt (mem_range.mp hi)))
      intro j _ hj
      simp [ht i j (not_lt.mp (fun h => hj (mem_range.mpr h)))]

/-- Contraction in the first index of a rectangular block of columns. -/
def damped_left_stmt : Prop :=
  ∀ (T B : Table) (n : ℕ) (y : ℝ), 0 < y →
    hs n (damp T y) (prodLeft T B) ≤ y * hs n (damp T y) B

theorem damped_left : damped_left_stmt := by
  intro T B n y hy
  refine le_of_sq_le_sq ?_ (mul_nonneg hy.le (hs_nonneg ..))
  rw [mul_pow, hs_sq, hs_sq, sum_comm, sum_comm (s := range n) (t := range n)
    (f := fun i j => (damp T y i * (B i j / damp T y j))^2), mul_sum]
  apply sum_le_sum
  intro j _
  have h := damped_action T (fun k => B k j / damp T y j) y hy n
  apply le_trans _ h
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  simp only [prodLeft, action, damp, sum_div, mul_div_assoc]

lemma hs_add (n : ℕ) (d : Vec) (B C : Table) :
    hs n d (fun i j => B i j + C i j) ≤ hs n d B + hs n d C := by
  refine le_trans ?_ (size_triangle (tile n) (entry d B) (entry d C))
  exact (size_congr fun _ _ => by simp only [entry, add_div, mul_add]).le

lemma hs_scale (n : ℕ) (d : Vec) (a : ℝ) (B : Table) :
    hs n d (fun i j => a * B i j) = |a| * hs n d B := by
  refine Eq.trans ?_ (size_scale (tile n) (entry d B) a)
  apply size_congr
  intro _ _
  unfold entry
  ring

lemma hs_sum (n : ℕ) (d : Vec) (s : Finset ℝ) (a : ℝ → ℝ) (R : ℝ → Table) :
    hs n d (fun i j => ∑ q ∈ s, a q * R q i j) ≤
      ∑ q ∈ s, |a q| * hs n d (R q) := by
  refine le_trans ?_ (size_mixture (tile n) s a (fun q => entry d (R q)))
  apply le_of_eq
  apply size_congr
  intro _ _
  simp only [entry, sum_div, mul_sum]
  apply sum_congr rfl
  intro _ _
  ring

/-- A resolvent step. No submultiplicativity for a matrix norm is assumed. -/
def gain_step_stmt : Prop :=
  ∀ (T B C : Table) (n : ℕ) (y q : ℝ), 0 < y → 0 ≤ q → q*y < 1 →
    (∀ i j, B i j = C i j + q * prodLeft T B i j) →
    hs n (damp T y) B ≤ hs n (damp T y) C / (1-q*y)

theorem gain_step : gain_step_stmt := by
  intro T B C n y q hy hq hq1 h
  have he : B = (fun i j => C i j + q * prodLeft T B i j) :=
    funext fun i => funext (h i)
  have hw := hs_add n (damp T y) C (fun i j => q * prodLeft T B i j)
  rw [← he, hs_scale, abs_of_nonneg hq] at hw
  have hl := mul_le_mul_of_nonneg_left (damped_left T B n y hy) hq
  rw [le_div_iff₀ (by linarith : 0 < 1-q*y)]
  linarith

/-! ## Signed residues for any finite nonempty set of distinct real poles -/

def residue (s : Finset ℝ) (q : ℝ) := ∏ r ∈ s.erase q, (q-r)⁻¹

def blend (s : Finset ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ q ∈ s, residue s q * f q

def transfer (s : Finset ℝ) (y : ℝ) : ℝ :=
  ∏ q ∈ s, y/(1-q*y)

lemma blend_single (a : ℝ) (f : ℝ → ℝ) : blend {a} f = f a := by
  simp [blend, residue]

lemma residue_remove (s : Finset ℝ) (a q : ℝ) (ha : a ∈ s) (hne : q ≠ a) :
    residue s q * (q-a) = residue (s.erase a) q := by
  unfold residue
  rw [← prod_erase_mul (s.erase q) (fun r => (q-r)⁻¹)
    (mem_erase_of_ne_of_mem (Ne.symm hne) ha), mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hne),
    mul_one, erase_right_comm]

/-- Removing one pole after multiplication by a linear factor. -/
def remove_pole_stmt : Prop :=
  ∀ (s : Finset ℝ) (a : ℝ) (f : ℝ → ℝ), a ∈ s →
    blend s (fun q => q * f q) = blend (s.erase a) f + a * blend s f

theorem remove_pole : remove_pole_stmt := by
  intro s a f ha
  have he : blend s (fun q => (q-a) * f q) = blend (s.erase a) f := by
    unfold blend
    rw [← sum_erase_add _ _ ha]
    simp only [sub_self, zero_mul, mul_zero, add_zero]
    apply sum_congr rfl
    intro q hq
    rw [← mul_assoc, residue_remove s a q ha (mem_erase.mp hq).1]
  rw [← he]
  unfold blend
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro _ _
  ring

/-- The direct term cancels as soon as there are two distinct gains. -/
def zero_mass_stmt : Prop :=
  ∀ (s : Finset ℝ), 1 < s.card → blend s (fun _ => 1) = 0

theorem zero_mass : zero_mass_stmt := by
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro h
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp h
    have del : ∀ r ∈ s, blend (s.erase r) (fun _ => 1) =
        if s.card = 2 then 1 else 0 := by
      intro r hr
      have hc := card_erase_of_mem hr
      split
      · obtain ⟨k,hk⟩ := card_eq_one.mp (show (s.erase r).card = 1 by omega)
        rw [hk, blend_single]
      · exact ih _ (erase_ssubset hr) (by omega)
    have h₁ := remove_pole s a (fun _ => 1) ha
    have h₂ := remove_pole s b (fun _ => 1) hb
    rw [del a ha] at h₁
    rw [del b hb] at h₂
    apply (mul_eq_zero.mp (show (a-b) * blend s (fun _ => 1) = 0 by
      linear_combination h₂ - h₁)).resolve_left (sub_ne_zero.mpr hab)

/-- Partial fractions at the evaluation point, including moved poles. -/
def partial_fractions_stmt : Prop :=
  ∀ (s : Finset ℝ) (z : ℝ), s.Nonempty → (∀ q ∈ s, q*z ≠ 1) →
    blend s (fun q => z/(1-q*z)) = transfer s z

theorem partial_fractions : partial_fractions_stmt := by
  intro s z
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro hs hz
    by_cases hc : s.card = 1
    · obtain ⟨q, rfl⟩ := card_eq_one.mp hc
      rw [blend_single, transfer, prod_singleton]
    have h : 1 < s.card := by have := card_pos.mpr hs; omega
    obtain ⟨a,ha⟩ := hs
    let f := fun q : ℝ => z/(1-q*z)
    have he : blend s f - z * blend s (fun q => q * f q) =
        z * blend s (fun _ => 1) := by
      unfold blend
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro q hq
      have hn : 1-q*z ≠ 0 := sub_ne_zero.mpr (Ne.symm (hz q hq))
      have heq : f q * (1-q*z) = z := div_mul_cancel₀ _ hn
      linear_combination residue s q * heq
    rw [zero_mass s h, remove_pole s a f ha] at he
    have hs' : (s.erase a).Nonempty := card_pos.mp (by rw [card_erase_of_mem ha]; omega)
    have hi : blend (s.erase a) f = transfer (s.erase a) z :=
      ih _ (erase_ssubset ha) hs' (fun q hq => hz q (mem_erase.mp hq).2)
    rw [hi] at he
    change blend s f = _
    rw [transfer, ← mul_prod_erase s _ ha, div_mul_eq_mul_div]
    apply (eq_div_iff (sub_ne_zero.mpr (Ne.symm (hz a ha)))).mpr
    change blend s f * (1-a*z) = z * transfer (s.erase a) z
    linear_combination he

/-! ## Building the resolvent one row at a time -/

def response (T : Table) (q : ℝ) (t j : ℕ) : ℝ :=
  T t j + q * ∑ i ∈ range t, T t i *
    (if _ : i < t then response T q i j else 0)
termination_by t

def response_eq_stmt : Prop :=
  ∀ (T : Table) (q : ℝ) (t j : ℕ),
    response T q t j = T t j + q * prodLeft T (response T q) t j

theorem response_eq : response_eq_stmt := by
  intro T q t j
  rw [response]
  simp only [prodLeft, action]
  congr 2
  exact sum_congr rfl fun i hi => by rw [dif_pos (mem_range.mp hi)]

def test (s : Finset ℝ) (T : Table) (t j : ℕ) : ℝ :=
  blend s fun q => response T q t j

lemma drop_direct (s : Finset ℝ) (T : Table) (h : 1 < s.card) (t j : ℕ) :
    test s T t j = ∑ i ∈ range t, T t i *
      blend s (fun q => q * response T q i j) := by
  calc
    _ = (blend s (fun _ => 1)) * T t j +
        ∑ q ∈ s, ∑ i ∈ range t, T t i * (residue s q * (q * response T q i j)) := by
      unfold test blend
      rw [sum_mul, ← sum_add_distrib]
      apply sum_congr rfl
      intro q _
      dsimp only
      rw [response_eq]
      unfold prodLeft action
      rw [mul_add, mul_one, mul_sum, mul_sum]
      congr 1
      apply sum_congr rfl
      intro _ _
      ring
    _ = _ := by
      rw [zero_mass s h, zero_mul, zero_add, sum_comm]
      simp only [blend, mul_sum]

/-- The signed combination satisfies a product recursion even for
time-dependent coefficients of mixed signs. -/
def test_recursion_stmt : Prop :=
  ∀ (s : Finset ℝ) (a : ℝ) (T : Table), a ∈ s → 1 < s.card →
    ∀ i j, test s T i j =
      prodLeft T (test (s.erase a) T) i j + a * prodLeft T (test s T) i j

theorem test_recursion : test_recursion_stmt := by
  intro s a T ha h i j
  rw [drop_direct s T h]
  unfold prodLeft action
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  rw [remove_pole s a (fun q => response T q k j) ha]
  unfold test
  ring

/-- Damped Frobenius norm of the product of resolvents. -/
def rational_damping_stmt : Prop :=
  ∀ (T : Table) (s : Finset ℝ) (n : ℕ) (y : ℝ),
    (∀ i j, i ≤ j → T i j = 0) → 0 < y → s.Nonempty →
    (∀ q ∈ s, 0 ≤ q ∧ q*y < 1) →
    hs n (damp T y) (test s T) ≤ √(cost T n) / y * transfer s y

theorem rational_damping : rational_damping_stmt := by
  intro T s n y ht hy
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro hs hq
    by_cases hc : s.card = 1
    · obtain ⟨q,rfl⟩ := card_eq_one.mp hc
      obtain ⟨h₀,h₁⟩ := hq q (by simp)
      have he : test {q} T = response T q := by
        funext t j
        rw [test, blend_single]
      rw [he, transfer, prod_singleton]
      refine (gain_step T (response T q) T n y q hy h₀ h₁ (response_eq T q)).trans ?_
      rw [← mul_div_assoc, div_mul_cancel₀ _ hy.ne']
      exact div_le_div_of_nonneg_right (damped_seed T n y ht) (by linarith)
    have hc' : 1 < s.card := by have := card_pos.mpr hs; omega
    obtain ⟨a, ha⟩ := hs
    obtain ⟨ha₀,ha₁⟩ := hq a ha
    have he : (s.erase a).Nonempty := card_pos.mp (by rw [card_erase_of_mem ha]; omega)
    have hi := ih _ (erase_ssubset ha) he (fun q h => hq q (mem_erase.mp h).2)
    have hl := (damped_left T (test (s.erase a) T) n y hy).trans
      (mul_le_mul_of_nonneg_left hi hy.le)
    refine (gain_step T _ _ n y a hy ha₀ ha₁ (test_recursion s a T ha hc')).trans ?_
    refine (div_le_div_of_nonneg_right hl (show 0 ≤ 1-a*y by linarith)).trans ?_
    unfold transfer
    rw [← mul_prod_erase s _ ha]
    exact le_of_eq (by ring)

def bias (n : ℕ) (T : Table) (q : ℝ) (t : ℕ) : ℝ :=
  1 - (1-q) * ∑ j ∈ range n, response T q t j

def totalBias (n : ℕ) (s : Finset ℝ) (T : Table) : ℝ :=
  ∑ q ∈ s, |residue s q / (1-q)| * size (range n) (bias n T q)

def totalNoise (n : ℕ) (s : Finset ℝ) (T : Table) : ℝ :=
  ∑ q ∈ s, |residue s q| * hs n plain (response T q)

/-- Constant input gives the value of the rational function at one,
up to a signed combination of the individual bias vectors. -/
def constant_response_stmt : Prop :=
  ∀ (s : Finset ℝ) (T : Table) (n t : ℕ), s.Nonempty → (∀ q ∈ s, q < 1) →
    transfer s 1 =
      (∑ j ∈ range n, test s T t j) +
      ∑ q ∈ s, residue s q / (1-q) * bias n T q t

theorem constant_response : constant_response_stmt := by
  intro s T n t hs hq
  have hz : ∀ q ∈ s, q * 1 ≠ 1 := fun q h => by simpa using (hq q h).ne
  rw [← partial_fractions s 1 hs hz]
  simp only [test, blend, bias, mul_one]
  rw [sum_comm, ← sum_add_distrib]
  apply sum_congr rfl
  intro q h
  rw [← mul_sum]
  have hn : 1-q ≠ 0 := (sub_pos.mpr (hq q h)).ne'
  field_simp
  ring

lemma size_query (n : ℕ) (d : Vec) (B : Table) (hd : ∀ i, 0 < d i) :
    size (range n) (fun i => d i * ∑ j ∈ range n, B i j) ≤
      hs n d B * size (range n) d := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (hs_nonneg ..) (size_nonneg ..))
  rw [size_sq, mul_pow, hs_sq, size_sq, sum_mul]
  apply sum_le_sum
  intro i _
  refine le_trans ?_ (sum_mul_sq_le_sq_mul_sq (range n)
    (fun j => d i * (B i j / d j)) d)
  apply le_of_eq
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_assoc, div_mul_cancel₀ _ (hd j).ne']

lemma size_weight (n : ℕ) (d v : Vec) (hd : ∀ i, 0 < d i) (hu : ∀ i, d i ≤ 1) :
    size (range n) (fun i => d i * v i) ≤ size (range n) v := by
  apply sqrt_le_sqrt
  apply sum_le_sum
  intro i _
  rw [mul_pow]
  have h := pow_le_pow_left₀ (hd i).le (hu i) 2
  rw [one_pow] at h
  exact mul_le_of_le_one_left (sq_nonneg _) h

def response_tradeoff_stmt : Prop :=
  ∀ (n : ℕ) (d : Vec) (T : Table) (s : Finset ℝ), s.Nonempty →
    (∀ q ∈ s, q < 1) → (∀ i, 0 < d i) → (∀ i, d i ≤ 1) →
    transfer s 1 * size (range n) d ≤
      hs n d (test s T) * size (range n) d + totalBias n s T

theorem response_tradeoff : response_tradeoff_stmt := by
  intro n d T s hs hq hd hu
  let x : Vec := fun t => d t * ∑ j ∈ range n, test s T t j
  let b : ℝ → Vec := fun q t => d t * bias n T q t
  let c : ℝ → ℝ := fun q => residue s q / (1-q)
  let z : Vec := fun t => ∑ q ∈ s, c q * b q t
  have hp : 0 ≤ transfer s 1 := prod_nonneg fun q h => by
    rw [mul_one]
    exact div_nonneg zero_le_one (sub_nonneg.mpr (hq q h).le)
  have he : (fun t => transfer s 1 * d t) = (fun t => x t + z t) := by
    funext t
    rw [constant_response s T n t hs hq, add_mul, sum_mul]
    dsimp only [x, z, c, b]
    rw [sum_mul]
    congr 1
    · rw [← sum_mul, mul_comm]
    apply sum_congr rfl
    intro _ _
    ring
  have h := size_triangle (range n) x z
  rw [← he, size_scale, abs_of_nonneg hp] at h
  refine h.trans (add_le_add (size_query n d (test s T) hd) ?_)
  refine (size_mixture (range n) s c b).trans ?_
  apply sum_le_sum
  intro q _
  exact mul_le_mul_of_nonneg_left (size_weight n d (bias n T q) hd hu) (abs_nonneg _)

lemma size_floor (n : ℕ) (d : Vec) (m : ℝ) (hm : 0 ≤ m) (hd : ∀ i < n, m ≤ d i) :
    m * √(n:ℝ) ≤ size (range n) d := by
  refine le_of_sq_le_sq ?_ (size_nonneg ..)
  rw [mul_pow, sq_sqrt (by positivity), size_sq, mul_comm (m^2)]
  have h : (n : ℝ) * m ^ 2 = ∑ _i ∈ range n, m ^ 2 := by simp
  rw [h]
  exact sum_le_sum fun i hi => pow_le_pow_left₀ hm (hd i (mem_range.mp hi)) 2

/-- The finite obstruction on an arbitrary causal matrix and an arbitrary
set of real gains. Small energy, low responses and small bias cannot
coexist when the product test separates its two evaluation points. -/
def rational_barrier_stmt : Prop :=
  ∀ (n : ℕ) (T : Table) (s : Finset ℝ) (y p A C : ℝ),
    (∀ i j, i ≤ j → T i j = 0) → s.Nonempty →
    (∀ q ∈ s, 0 ≤ q ∧ q < 1) → 0 < y → y < 1 → 0 ≤ p → p ≤ 1 →
    0 < A → 0 < C → totalNoise n s T ≤ A →
    √(cost T n) / y * transfer s y ≤ C →
    (transfer s 1 - A ^ (1-p) * C ^ p) * (weight T y n ^ p * √(n:ℝ)) ≤
      totalBias n s T

theorem rational_barrier : rational_barrier_stmt := by
  intro n T s y p A C ht hset hq hy hy1 hp hp1 hA hC hNoise hDamp
  have hd : ∀ i, 0 < damp T y i := fun _ => weight_pos ..
  have h₀ : hs n plain (test s T) ≤ A :=
    (hs_sum n plain s (residue s) (response T)).trans hNoise
  have h₁ : hs n (damp T y) (test s T) ≤ C := by
    refine (rational_damping T s n y ht hy hset ?_).trans hDamp
    intro q h
    exact ⟨(hq q h).1, (mul_lt_of_lt_one_left hy (hq q h).2).trans hy1⟩
  let d : Vec := fun i => damp T y i ^ p
  have hi : hs n d (test s T) ≤ A ^ (1-p) * C ^ p :=
    interpolate n (damp T y) (test s T) A C p hd hA hC hp hp1 h₀ h₁
  have hb := response_tradeoff n d T s hset (fun q h => (hq q h).2)
    (fun i => Real.rpow_pos_of_pos (hd i) p)
    (fun i => Real.rpow_le_one (hd i).le (weight_le_one ..) hp)
  have hf : weight T y n ^ p * √(n:ℝ) ≤ size (range n) d := by
    apply size_floor _ _ _ (Real.rpow_nonneg (weight_pos ..).le _)
    intro i h
    exact Real.rpow_le_rpow (weight_pos ..).le (weight_antitone T y h) hp
  by_cases hm : 0 ≤ transfer s 1 - A ^ (1-p) * C ^ p
  · refine (mul_le_mul_of_nonneg_left hf hm).trans ?_
    have hh := mul_le_mul_of_nonneg_right hi (size_nonneg (range n) d)
    linarith
  · refine le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hm)
      (mul_nonneg (Real.rpow_nonneg (weight_pos ..).le p) (sqrt_nonneg _))) ?_
    exact sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (size_nonneg ..)

/-- For a horizon-dependent test no interpolation is needed. -/
def smooth_barrier_stmt : Prop :=
  ∀ (n : ℕ) (T : Table) (s : Finset ℝ) (y : ℝ),
    (∀ i j, i ≤ j → T i j = 0) → s.Nonempty →
    (∀ q ∈ s, 0 ≤ q ∧ q < 1) → 0 < y → y < 1 →
    √(cost T n) / y * transfer s y ≤ weight T y n * transfer s 1 / 2 →
    transfer s 1 / 2 * √(n:ℝ) ≤ totalBias n s T

theorem smooth_barrier : smooth_barrier_stmt := by
  intro n T s y ht hset hq hy hy1 hc
  have he := rational_damping T s n y ht hy hset (fun q h =>
    ⟨(hq q h).1, (mul_lt_of_lt_one_left hy (hq q h).2).trans hy1⟩)
  have h₀ : 0 < weight T y n := weight_pos ..
  have hh : hs n plain (test s T) * weight T y n ≤
      hs n (damp T y) (test s T) := by
    refine le_of_sq_le_sq ?_ (hs_nonneg ..)
    rw [mul_pow, hs_sq, hs_sq, sum_mul]
    apply sum_le_sum
    intro i hi
    rw [sum_mul]
    apply sum_le_sum
    intro j _
    have hv : 0 < damp T y j := weight_pos ..
    have hr : weight T y n ≤ damp T y i / damp T y j := by
      rw [le_div_iff₀ hv]
      exact (mul_le_of_le_one_right h₀.le (weight_le_one ..)).trans
        (weight_antitone T y (mem_range.mp hi))
    simp only [plain, div_one, one_mul]
    rw [show damp T y i * (test s T i j / damp T y j) =
      test s T i j * (damp T y i / damp T y j) by ring, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀.le hr 2) (sq_nonneg _)
  have hv : hs n plain (test s T) ≤ transfer s 1 / 2 := by
    apply le_of_mul_le_mul_right _ h₀
    exact (hh.trans (he.trans hc)).trans (by apply le_of_eq; ring)
  have hb := response_tradeoff n plain T s hset (fun q h => (hq q h).2)
    (fun _ => zero_lt_one) (fun _ => le_rfl)
  have hr : size (range n) plain = √(n:ℝ) := by simp [size, plain]
  rw [hr] at hb
  linarith [mul_le_mul_of_nonneg_right hv (sqrt_nonneg (n:ℝ))]

/-! ## An explicit rational grid for the no-floor test

The nodes have inverse gains n²/(i+1/2)². Their signed coefficients are
controlled by a factorial product, avoiding any asymptotic estimate
of the conditioning of polynomial interpolation. -/

def fac (n : ℕ) : ℝ := ∏ i ∈ range n, ((i:ℝ)+1)
def oddMass (n : ℕ) : ℝ := ∏ i ∈ range n, ((i:ℝ)+1/2)^2
def node (n i : ℕ) : ℝ := 1 - ((i:ℝ)+1/2)^2 / (n:ℝ)^2
def grid (n : ℕ) := (range n).image (node n)
def sep (n j : ℕ) : ℝ := fac (n-1-j) * fac (n+j)

lemma fac_pos (n : ℕ) : 0 < fac n :=
  prod_pos fun _ _ => by positivity

lemma fac_step (n : ℕ) : fac (n+1) = fac n * ((n:ℝ)+1) :=
  prod_range_succ _ _

lemma oddMass_pos (n : ℕ) : 0 < oddMass n :=
  prod_pos fun _ _ => by positivity

lemma node_lt_one {n : ℕ} (hn : 0 < n) (j : ℕ) : node n j < 1 := by
  unfold node
  exact sub_lt_self _ (by positivity)

lemma node_nonneg {n j : ℕ} (hj : j < n) : 0 ≤ node n j := by
  have hn : 0 < n := by omega
  have h : (j:ℝ) + 1 ≤ (n:ℝ) := by exact_mod_cast hj
  apply sub_nonneg.mpr
  rw [div_le_one (by positivity : 0 < (n:ℝ)^2)]
  exact pow_le_pow_left₀ (by positivity) (by linarith) 2

lemma node_inj {n : ℕ} (hn : 0 < n) : Function.Injective (node n) := by
  intro i j he
  unfold node at he
  have he' := (div_left_inj' (by positivity : (n:ℝ)^2 ≠ 0)).mp (sub_right_injective he)
  have h : (i:ℝ) = j := by
    have h1 : ((i:ℝ)-(j:ℝ)) * (i+j+1:ℝ) = 0 := by linear_combination he'
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right (by positivity))
  exact_mod_cast h

def odd_mass_bound_stmt : Prop :=
  ∀ n : ℕ, (2*(n:ℝ)+1) * oddMass n ≤ fac n ^ 2

theorem odd_mass_bound : odd_mass_bound_stmt := by
  intro n
  induction n with
  | zero => simp [oddMass, fac]
  | succ n ih =>
    have he : oddMass (n+1) = oddMass n * ((n:ℝ)+1/2)^2 :=
      prod_range_succ _ _
    rw [he, fac_step, mul_pow, Nat.cast_add, Nat.cast_one]
    have hh := mul_le_mul_of_nonneg_right ih (sq_nonneg ((n:ℝ)+1))
    have hp := oddMass_pos n
    linarith only [hh, hp, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hp.le]

/-- The factorial product is smallest at the first grid index. -/
def spacing_bound_stmt : Prop :=
  ∀ n j : ℕ, j < n → 2 * oddMass n ≤ sep n j

theorem spacing_bound : spacing_bound_stmt := by
  intro n j
  induction j with
  | zero =>
    intro h
    have he : fac n = fac (n-1) * (n:ℝ) := by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
      simp [fac_step]
    apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ) by positivity)
    have hp := oddMass_pos n
    have hb := odd_mass_bound n
    unfold sep
    simp only [Nat.sub_zero, Nat.add_zero]
    rw [he] at hb ⊢
    linarith
  | succ j ih =>
    intro hj
    refine (ih (by omega)).trans ?_
    have hstep : fac (n-1-j) = fac (n-1-(j+1)) * ((n:ℝ)-1-j) := by
      have h : 0 < n := by omega
      have he := fac_step (n-1-(j+1))
      rw [show n-1-(j+1)+1=n-1-j by omega,
        Nat.cast_sub (by omega : j+1 ≤ n-1), Nat.cast_sub h] at he
      push_cast at he
      linarith
    unfold sep
    rw [hstep, ← Nat.add_assoc, fac_step, Nat.cast_add]
    have hm : (n:ℝ)-1-j ≤ (n:ℝ)+j+1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have ht := mul_le_mul_of_nonneg_left hm
      (mul_nonneg (fac_pos (n-1-(j+1))).le (fac_pos (n+j)).le)
    linarith

def distance (j i : ℕ) : ℝ := if i = j then 1 else |(j:ℝ)-i|

lemma distance_prod (n j : ℕ) (hj : j < n) :
    (∏ i ∈ range n, distance j i) = fac j * fac (n-1-j) := by
  have he : (∏ i ∈ range j, distance j i) = fac j := by
    unfold fac
    rw [← prod_range_reflect (fun i : ℕ => (i:ℝ)+1) j]
    apply prod_congr rfl
    intro i hi
    have h := mem_range.mp hi
    have hc : (i:ℝ) < j := by exact_mod_cast h
    rw [distance, if_neg (by omega : i ≠ j), abs_of_pos (sub_pos.mpr hc),
      Nat.cast_sub (by omega : i ≤ j-1), Nat.cast_sub (by omega : 1 ≤ j)]
    push_cast
    ring
  have hh : (∏ i ∈ range (n-1-j), distance j (j+1+i)) = fac (n-1-j) := by
    apply prod_congr rfl
    intro i _
    rw [distance, if_neg (by omega : j+1+i ≠ j)]
    push_cast
    rw [abs_of_neg (by linarith [Nat.cast_nonneg (α := ℝ) i] :
      (j:ℝ)-(j+1+i) < 0)]
    ring
  have ht := prod_range_add (distance j) (j+1) (n-1-j)
  rw [show j+1+(n-1-j)=n by omega, prod_range_succ, he, hh] at ht
  simpa [distance] using ht

def sepFactor (j i : ℕ) : ℝ := distance j i * ((j:ℝ)+i+1)

def spacing_product_stmt : Prop :=
  ∀ n j : ℕ, j < n → (∏ i ∈ range n, sepFactor j i) = sep n j

theorem spacing_product : spacing_product_stmt := by
  intro n j hj
  have ht := prod_range_add (fun i : ℕ => (i:ℝ)+1) j n
  push_cast at ht
  change fac (j+n) = fac j * (∏ i ∈ range n, ((j:ℝ)+i+1)) at ht
  simp only [sepFactor, prod_mul_distrib, distance_prod n j hj]
  rw [mul_comm (fac j), mul_assoc, ← ht, Nat.add_comm j n]
  rfl

def normalized (s : Finset ℝ) (q : ℝ) :=
  ∏ r ∈ s, if r = q then 1 else |q-r|⁻¹ * (1-r)

lemma normalized_eq (s : Finset ℝ) (q : ℝ) (hq : q ∈ s) (hq1 : q < 1) :
    normalized s q = |residue s q / (1-q)| * ∏ r ∈ s, (1-r) := by
  rw [normalized, ← prod_erase_mul _ _ hq, if_pos rfl, mul_one]
  rw [residue, abs_div, abs_of_pos (sub_pos.mpr hq1), abs_prod,
    ← prod_erase_mul s (fun r => 1-r) hq]
  have hn : 1-q ≠ 0 := (sub_pos.mpr hq1).ne'
  rw [mul_comm (∏ r ∈ s.erase q, (1-r)), ← mul_assoc, div_mul_cancel₀ _ hn,
    ← prod_mul_distrib]
  exact prod_congr rfl fun r h => by rw [if_neg (mem_erase.mp h).1, abs_inv]

lemma node_factor (n j i : ℕ) (hn : 0 < n) :
    (if node n i = node n j then 1 else |node n j-node n i|⁻¹ * (1-node n i)) *
       sepFactor j i =
      (if i=j then 4/(2*(j:ℝ)+1) else 1) * ((i:ℝ)+1/2)^2 := by
  by_cases h : i=j
  · subst i
    simp only [sepFactor, distance, if_pos, one_mul]
    field_simp
    ring
  rw [if_neg ((node_inj hn).ne h), if_neg h, one_mul, sepFactor, distance, if_neg h]
  have he : |node n j-node n i| =
      |(j:ℝ)-i| *((j:ℝ)+i+1)/(n:ℝ)^2 := by
    rw [show node n j-node n i = -(((j:ℝ)-i)*((j:ℝ)+i+1)/(n:ℝ)^2) by
      unfold node; ring]
    rw [abs_neg, abs_div, abs_mul, abs_of_pos (by positivity : 0 < (j:ℝ)+i+1),
      abs_of_pos (by positivity : 0 < (n:ℝ)^2)]
  rw [he, node, sub_sub_cancel]
  have hj : (j:ℝ) ≠ i := by exact_mod_cast Ne.symm h
  have hab : 0 < |(j:ℝ)-i| := abs_pos.mpr (sub_ne_zero.mpr hj)
  field_simp

def grid_residue_stmt : Prop :=
  ∀ (n j : ℕ), j < n →
    (2*(j:ℝ)+1) * |residue (grid n) (node n j) / (1-node n j)| ≤ 2 * transfer (grid n) 1

theorem grid_residue : grid_residue_stmt := by
  intro n j hj
  have hn : 0 < n := by omega
  have hx : node n j ∈ grid n := mem_image_of_mem _ (mem_range.mpr hj)
  have hprod : normalized (grid n) (node n j) * sep n j =
      4/(2*(j:ℝ)+1) * oddMass n := by
    rw [normalized, grid, prod_image (node_inj hn).injOn,
      ← spacing_product n j hj, ← prod_mul_distrib]
    simp_rw [node_factor n j _ hn]
    rw [prod_mul_distrib, prod_ite_eq' (range n) j (fun _ => 4/(2*(j:ℝ)+1)),
      if_pos (mem_range.mpr hj)]
    rfl
  have hp : 0 < sep n j := mul_pos (fac_pos _) (fac_pos _)
  have hu : (2*(j:ℝ)+1) * normalized (grid n) (node n j) ≤ 2 := by
    apply le_of_mul_le_mul_right _ hp
    rw [mul_assoc, hprod, ← mul_assoc, mul_div_cancel₀ _ (by positivity : 2*(j:ℝ)+1 ≠ 0)]
    linarith [spacing_bound n j hj]
  rw [normalized_eq (grid n) (node n j) hx (node_lt_one hn j), ← mul_assoc] at hu
  have hr : 0 < ∏ r ∈ grid n, (1-r) := by
    apply prod_pos
    intro r hr
    obtain ⟨i, _, rfl⟩ := mem_image.mp hr
    exact sub_pos.mpr (node_lt_one hn i)
  rw [transfer, prod_div_distrib]
  simp only [prod_const_one, mul_one, one_div, ← div_eq_mul_inv]
  exact (le_div_iff₀ hr).mpr hu

lemma grid_poles {m : ℕ} (hm : 0 < m) (q : ℝ) (hq : q ∈ grid m) :
    0 ≤ q ∧ q < 1 := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
  exact ⟨node_nonneg (mem_range.mp hj), node_lt_one hm j⟩

lemma transfer_one {m : ℕ} (hm : 0 < m) : 0 < transfer (grid m) 1 := by
  unfold transfer
  apply prod_pos
  intro q hq
  rw [mul_one]
  exact div_pos zero_lt_one (sub_pos.mpr (grid_poles hm q hq).2)

def grid_decay_stmt : Prop :=
  ∀ (m : ℕ), 0 < m →
    transfer (grid m) (1/2) ≤ (1/2:ℝ)^m * transfer (grid m) 1

theorem grid_decay : grid_decay_stmt := by
  intro m hm
  have hc : (grid m).card = m := by
    rw [grid, card_image_of_injective _ (node_inj hm), card_range]
  calc
    _ ≤ ∏ q ∈ grid m, ((1/2:ℝ) * (1/(1-q*1))) := by
      apply prod_le_prod
      · intro q h
        obtain ⟨_,hu⟩ := grid_poles hm q h
        exact div_nonneg (by norm_num) (by linarith)
      · intro q h
        obtain ⟨hl,hu⟩ := grid_poles hm q h
        rw [mul_one, ← mul_div_assoc (1/2:ℝ) 1 (1-q), mul_one]
        exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    _ = _ := by rw [prod_mul_distrib, prod_const, hc]; rfl

lemma power_growth (m : ℕ) : (m:ℝ) ≤ ((3/2:ℝ)^m)^2 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    by_cases he : m = 0
    · subst m; norm_num
    have hm : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    rw [pow_succ (3/2:ℝ) m, mul_pow]
    push_cast
    linarith

/-- The comparison has an explicit threshold, with no sufficiently-large
qualifier. -/
def grid_threshold_stmt : Prop :=
  ∀ (m : ℕ) (A : ℝ), 0 ≤ A → 16*A ≤ m →
    √A / (1/2) * (1/2:ℝ)^m ≤ exp (-A/(2*(1/2)^2)) / 2

theorem grid_threshold : grid_threshold_stmt := by
  intro m A ha hu
  have h₁ : 4 * √A ≤ (3/2:ℝ)^m := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, sq_sqrt ha]
    exact (show (4:ℝ)^2*A ≤ (m:ℝ) by linarith).trans (power_growth m)
  have h₂ : exp (2*A) ≤ (4/3:ℝ)^m := by
    have he : exp (1/8) ≤ (4:ℝ)/3 := by
      refine (Real.exp_bound_div_one_sub_of_interval (by norm_num : 0 ≤ (1:ℝ)/8)
        (by norm_num)).trans ?_
      norm_num
    refine le_trans ?_ (pow_le_pow_left₀ (exp_pos ..).le he m)
    rw [← Real.exp_nat_mul, exp_le_exp]
    linarith
  have h := mul_le_mul h₁ h₂ (exp_pos ..).le (by positivity)
  rw [← mul_pow, show (3/2:ℝ)*(4/3) = 2 by norm_num] at h
  rw [show -A/(2*(1/2)^2) = -(2*A) by ring, exp_neg, one_div, inv_pow]
  have hp := exp_pos (2*A)
  field_simp
  linarith

lemma grid_small (n m : ℕ) (T : Table) (ht : ∀ i j, i ≤ j → T i j = 0)
    (hm : 0 < m) (ha : 16 * cost T n ≤ m) :
    transfer (grid m) 1 / 2 * √(n:ℝ) ≤ totalBias n (grid m) T := by
  have hn : (grid m).Nonempty := ⟨node m 0, mem_image_of_mem _ (mem_range.mpr hm)⟩
  apply smooth_barrier n T (grid m) (1/2) ht hn (grid_poles hm) (by norm_num) (by norm_num)
  refine (mul_le_mul_of_nonneg_left (grid_decay m hm) (by positivity)).trans ?_
  rw [← mul_assoc]
  have h := mul_le_mul_of_nonneg_right
    (grid_threshold m _ (cost_nonneg T n) ha) (transfer_one hm).le
  unfold weight
  linarith

def odd_sum_stmt : Prop :=
  ∀ m : ℕ, (∑ i ∈ range m, (1 / (2*(i:ℝ)+1))^2) ≤ 2

theorem odd_sum : odd_sum_stmt := by
  intro m
  let f := fun i : ℕ => 2/((i:ℝ)+1)
  calc
    _ ≤ ∑ i ∈ range m, (f i - f (i+1)) := by
      apply sum_le_sum
      intro i _
      unfold f
      push_cast
      field_simp
      nlinarith [Nat.cast_nonneg (α := ℝ) i]
    _ ≤ 2 := by
      rw [sum_range_sub']
      have hn : 0 < f m := by unfold f; positivity
      have he : f 0 = 2 := by norm_num [f]
      linarith

def residualRow (n m : ℕ) (T : Table) (j : ℕ) :=
  size (range n) (bias n T (node m j))

def totalSquares (n m : ℕ) (T : Table) :=
  ∑ j ∈ range m, (residualRow n m T j)^2

lemma grid_bias_bound (n m : ℕ) (T : Table) (hm : 0 < m) :
    totalBias n (grid m) T ≤
      2 * transfer (grid m) 1 * ∑ j ∈ range m, (1/(2*(j:ℝ)+1)) * residualRow n m T j := by
  rw [totalBias, grid, sum_image (node_inj hm).injOn, mul_sum]
  apply sum_le_sum
  intro j hj
  have h := grid_residue m j (mem_range.mp hj)
  have hp : 0 < 2*(j:ℝ)+1 := by positivity
  have hh := (le_div_iff₀ hp).mpr ((mul_comm _ _).le.trans h)
  rw [← mul_assoc, one_div, ← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hh (size_nonneg ..)

/-- For every triangular array and every prefix, either the top-gain noise
response costs at least m/16 or the m explicit biases cost at least n/32.
No bounds on the array entries or on the residuals are supplied. -/
def grid_obstruction_stmt : Prop :=
  ∀ (n m : ℕ) (T : Table), 0 < m → (∀ i j, i ≤ j → T i j = 0) →
    (m:ℝ) < 16 * cost T n ∨ (n:ℝ) ≤ 32 * totalSquares n m T

theorem grid_obstruction : grid_obstruction_stmt := by
  intro n m T hm ht
  by_cases h : (m:ℝ) < 16 * cost T n
  · exact Or.inl h
  right
  have hb := (grid_small n m T ht hm (le_of_not_gt h)).trans (grid_bias_bound n m T hm)
  let v := fun j : ℕ => 1/(2*(j:ℝ)+1)
  have hu : √(n:ℝ) ≤ 4 * ∑ j ∈ range m, v j * residualRow n m T j := by
    apply le_of_mul_le_mul_left _ (transfer_one hm)
    unfold v
    linarith
  have hsq := pow_le_pow_left₀ (sqrt_nonneg _) hu 2
  rw [sq_sqrt (by positivity), mul_pow] at hsq
  have hs := sum_mul_sq_le_sq_mul_sq (range m) v (residualRow n m T)
  have hp : 0 ≤ totalSquares n m T := sum_nonneg fun _ _ => sq_nonneg _
  have hbound := mul_le_mul_of_nonneg_right (odd_sum m) hp
  change _ ≤ _ * totalSquares n m T at hs
  unfold v at hsq hs
  linarith

def gridLoss (n m p : ℕ) (T : Table) (j : ℕ) :=
  (1-node m j)^p * (residualRow n m T j)^2

def gridMix (n m p : ℕ) (T : Table) :=
  ∑ j ∈ range m, (1/(2*(j:ℝ)+1))^2 * gridLoss n m p T j

lemma scale_bias (n m p : ℕ) (T : Table) (hm : 0 < m) (hp : 0 < p) (j : ℕ) :
    (residualRow n m T j)^2 ≤
      (4*(m:ℝ)^2)^p * ((1/(2*(j:ℝ)+1))^2 * gridLoss n m p T j) := by
  have h₀ : 1 ≤ (2*(j:ℝ)+1)^2 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hx : (4*(m:ℝ)^2)*(1-node m j) = (2*(j:ℝ)+1)^2 := by
    rw [node, sub_sub_cancel]
    field_simp
    ring
  have hpow := pow_le_pow_right₀ h₀ hp
  have h₁ : 1 ≤ (1/(2*(j:ℝ)+1))^2 * ((4*(m:ℝ)^2)^p * (1-node m j)^p) := by
    rw [← mul_pow, hx, div_pow, one_pow, one_div, inv_mul_eq_div,
      le_div_iff₀ (by positivity), one_mul]
    simpa only [Nat.succ_eq_add_one, zero_add, pow_one] using hpow
  refine (le_mul_of_one_le_left (sq_nonneg (residualRow n m T j)) h₁).trans ?_
  unfold gridLoss
  exact le_of_eq (by ring)

lemma gridMix_nonneg (n m p : ℕ) (T : Table) (hm : 0 < m) : 0 ≤ gridMix n m p T := by
  apply sum_nonneg
  intro j _
  have hr := sub_pos.mpr (node_lt_one hm j)
  unfold gridLoss
  positivity

/-- A common hard family for every precommitted deterministic array.
The inequalities are linear in the losses, so no gain has to be
selected after observing a private seed. -/
def weighted_grid_stmt : Prop :=
  ∀ (n m p : ℕ) (T : Table), 0 < m → 0 < p → m * (4*m^2)^p ≤ n →
    (∀ i j, i ≤ j → T i j = 0) →
    (m:ℝ) ≤ 16 * cost T n + 32 * gridMix n m p T

theorem weighted_grid : weighted_grid_stmt := by
  intro n m p T hm hp hn ht
  rcases grid_obstruction n m T hm ht with h|h
  · exact h.le.trans (le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (gridMix_nonneg n m p T hm)))
  have he : totalSquares n m T ≤ (4*(m:ℝ)^2)^p * gridMix n m p T := by
    rw [gridMix, mul_sum]
    exact sum_le_sum fun j _ => scale_bias n m p T hm hp j
  have hh : (m:ℝ) * (4*(m:ℝ)^2)^p ≤ n := by exact_mod_cast hn
  refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (by norm_num) (cost_nonneg T n)))
  apply le_of_mul_le_mul_right _ (show 0 < (4*(m:ℝ)^2)^p by positivity)
  linarith

/-- The numerical obstruction for a finitely randomized affine algorithm,
given its noise costs and the squared bias responses at the grid gains. -/
def finite_minimax_stmt : Prop :=
  ∀ {ι : Type} (s : Finset ι) (μ : ι → ℝ) (T : ι → Table) (n m p : ℕ) (B : ℝ),
    (∀ i ∈ s, 0 ≤ μ i) → (∑ i ∈ s, μ i) = 1 →
    (∀ i ∈ s, ∀ j k, j ≤ k → T i j k = 0) →
    0 < m → 0 < p → m * (4*m^2)^p ≤ n →
    (∑ i ∈ s, μ i * cost (T i) n) ≤ B →
    (∀ j < m, (∑ i ∈ s, μ i * gridLoss n m p (T i) j) ≤ B) →
    (m:ℝ) ≤ 80 * B

theorem finite_minimax : finite_minimax_stmt := by
  intro ι s μ T n m p B hμ hsum ht hm hp hn ha hb
  have hB : 0 ≤ B := (sum_nonneg fun i hi => mul_nonneg (hμ i hi)
    (cost_nonneg (T i) n)).trans ha
  have hmix : (∑ i ∈ s, μ i * gridMix n m p (T i)) ≤ 2*B := by
    simp only [gridMix, mul_sum]
    rw [sum_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (odd_sum m) hB)
    rw [sum_mul]
    apply sum_le_sum
    intro j hj
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb j (mem_range.mp hj)) (sq_nonneg _))
    rw [mul_sum]
    exact sum_le_sum fun _ _ => le_of_eq (by ring)
  have hl : (∑ i ∈ s, μ i * (m:ℝ)) ≤
      ∑ i ∈ s, (16 * (μ i * cost (T i) n) + 32 * (μ i * gridMix n m p (T i))) := by
    apply sum_le_sum
    intro i hi
    have h := mul_le_mul_of_nonneg_left (weighted_grid n m p (T i) hm hp hn (ht i hi)) (hμ i hi)
    linarith
  rw [← sum_mul, hsum, sum_add_distrib, ← mul_sum, ← mul_sum] at hl
  linarith

/-! ## Actual scalar gradient queries

The top experiment uses unit curvature, target zero and noise of unit
covariance in time. The other experiments use target one and zero noise.
They are all one-dimensional regressions under a common unit envelope. -/

def signedArray (A : Table) (t j : ℕ) := if j < t then -A t j else 0

def play (A : Table) (r x : ℝ) (u : Vec) (t : ℕ) : ℝ :=
  ∑ i ∈ range t, A t i * (r * ((if _ : i < t then play A r x u i else 0)-x) + u i)
termination_by t

def play_eq_stmt : Prop :=
  ∀ (A : Table) (r x : ℝ) (u : Vec) (t : ℕ), play A r x u t =
    ∑ i ∈ range t, A t i * (r * (play A r x u i - x) + u i)

theorem play_eq : play_eq_stmt := by
  intro A r x u t
  rw [play]
  exact sum_congr rfl fun i hi => by rw [dif_pos (mem_range.mp hi)]

lemma response_causal (T : Table) (q : ℝ) (ht : ∀ i j, i ≤ j → T i j = 0) :
    ∀ i j, i ≤ j → response T q i j = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro j h
    rw [response_eq, ht i j h, prodLeft, action]
    have hs : (∑ k ∈ range i, T i k * response T q k j) = 0 := by
      apply sum_eq_zero
      intro k hk
      have hk' := mem_range.mp hk
      rw [ih k hk' j (le_trans hk'.le h), mul_zero]
    rw [hs, mul_zero, zero_add]

def pilot (A : Table) := response (signedArray A) (-1)

lemma signed_causal (A : Table) (i j : ℕ) (h : i ≤ j) : signedArray A i j = 0 := by
  exact if_neg (not_lt.mpr h)

lemma pilot_causal (A : Table) : ∀ i j, i ≤ j → pilot A i j = 0 :=
  response_causal _ _ (signed_causal A)

def blockRow (n : ℕ) (B : Table) (v : Vec) (i : ℕ) :=
  ∑ j ∈ range n, B i j * v j

lemma causal_row (n : ℕ) (B : Table) (hb : ∀ i j, i ≤ j → B i j = 0)
    (v : Vec) (i : ℕ) (hi : i ≤ n) :
    blockRow n B v i = action B v i := by
  symm
  apply sum_subset (range_mono hi)
  intro j _ hj
  rw [hb i j (not_lt.mp (fun h => hj (mem_range.mpr h))), zero_mul]

lemma response_action (T : Table) (q : ℝ) (n : ℕ) (v : Vec) (i : ℕ) :
    blockRow n (response T q) v i =
      blockRow n T v i + q * action T (blockRow n (response T q) v) i := by
  unfold blockRow action
  simp only [mul_sum]
  rw [sum_comm (s := range i) (t := range n)
    (f := fun k j => q * (T i k * (response T q k j * v j))), ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [response_eq T q i j, prodLeft, action, add_mul, mul_sum, sum_mul]
  congr 1
  apply sum_congr rfl
  intro k _
  ring

lemma solve_row (T : Table) (q : ℝ) (n : ℕ) (v w : Vec)
    (ht : ∀ i j, i ≤ j → T i j = 0)
    (hw : ∀ i < n, w i = action T v i + q * action T w i) :
    ∀ i < n, w i = blockRow n (response T q) v i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    rw [response_action, causal_row n T ht v i hi.le, hw i hi]
    have he : action T w i = action T (blockRow n (response T q) v) i :=
      sum_congr rfl fun j hj => by
        have hj' := mem_range.mp hj
        rw [ih j hj' (lt_trans hj' hi)]
    rw [he]

/-- Solving the two feedback equations yields the same reference array
at all gains, independently of the target and the noise. -/
def query_response_stmt : Prop :=
  ∀ (A : Table) (q x : ℝ) (u : Vec) (n i : ℕ), i < n →
    play A (1-q) x u i =
      blockRow n (response (pilot A) q) (fun j => (1-q)*x-u j) i

theorem query_response : query_response_stmt := by
  intro A q x u n
  let w := play A (1-q) x u
  let v := fun j => (1-q)*x-u j
  let y := fun j => v j + q * w j
  have hw : ∀ i < n, w i = action (signedArray A) y i +
      (-1) * action (signedArray A) w i := by
    intro i _
    change play A (1-q) x u i = _
    rw [play_eq, action, action, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [signedArray, if_pos (mem_range.mp hj)]
    unfold y w v
    ring
  have hp := solve_row (signedArray A) (-1) n y w (signed_causal A) hw
  apply solve_row (pilot A) q n v w (pilot_causal A)
  intro i hi
  have hp' : w i = blockRow n (pilot A) y i := hp i hi
  rw [hp', causal_row n (pilot A) (pilot_causal A) y i hi.le, action, action, action,
    mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  dsimp only [y]
  ring

def unitMoments {ω : Type} (paths : Finset ω) (P : ω → ℝ) (u : ω → Vec) (n : ℕ) :=
  ∀ j < n, ∀ k < n, ∑ z ∈ paths, P z * (u z j * u z k) = if k = j then 1 else 0

lemma covariance_readout {ω : Type} (paths : Finset ω) (P : ω → ℝ) (u : ω → Vec) (n : ℕ)
    (hu : unitMoments paths P u n) (B : Table) (i : ℕ) :
    (∑ z ∈ paths, P z * (blockRow n B (u z) i)^2) =
    ∑ j ∈ range n, B i j ^ 2 := by
  have hh : ∀ j < n, ∑ z ∈ paths, P z * (u z j * blockRow n B (u z) i) = B i j := by
    intro j hj
    simp only [blockRow, mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ k ∈ range n, (if k=j then B i k else 0) := by
        apply sum_congr rfl
        intro k hk
        have he : (if k=j then B i k else 0) = B i k * (if k=j then 1 else 0) := by
          split <;> simp
        rw [he, ← hu j hj k (mem_range.mp hk), mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ = B i j := by simp [hj]
  conv_lhs =>
    arg 2
    ext z
    rw [sq]
  have he : ∀ z, P z * (blockRow n B (u z) i * blockRow n B (u z) i) =
      ∑ j ∈ range n, B i j * (P z * (u z j * blockRow n B (u z) i)) := by
    intro z
    conv_lhs =>
      rhs
      lhs
      unfold blockRow
    rw [sum_mul, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [← mul_sum, hh j (mem_range.mp hj), sq]

def noiselessCost (A : Table) (n p : ℕ) (r : ℝ) :=
  r^p * ∑ t ∈ range n, (play A r 1 (fun _ => 0) t - 1)^2

def noisyCost {ω : Type} (paths : Finset ω) (P : ω → ℝ) (u : ω → Vec)
    (A : Table) (n : ℕ) := ∑ z ∈ paths, P z * ∑ t ∈ range n, play A 1 0 (u z) t ^ 2

def grid_query_loss_stmt : Prop :=
  ∀ (A : Table) (n m p j : ℕ),
    noiselessCost A n p (1-node m j) = gridLoss n m p (pilot A) j

theorem grid_query_loss : grid_query_loss_stmt := by
  intro A n m p j
  rw [noiselessCost, gridLoss, residualRow, size_sq]
  congr 1
  apply sum_congr rfl
  intro t ht
  rw [query_response A _ _ _ n t (mem_range.mp ht), blockRow, bias]
  simp only [mul_one, sub_zero, ← sum_mul]
  ring

def anchor_query_loss_stmt : Prop :=
  ∀ {ω : Type} (paths : Finset ω) (P : ω → ℝ) (u : ω → Vec) (A : Table) (n : ℕ),
    unitMoments paths P u n → noisyCost paths P u A n = cost (pilot A) n

theorem anchor_query_loss : anchor_query_loss_stmt := by
  intro ω paths P u A n hu
  simp only [noisyCost, cost, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have he : ∀ z, play A 1 0 (u z) i = -blockRow n (pilot A) (u z) i := by
    intro z
    have h := query_response A 0 0 (u z) n i (mem_range.mp hi)
    have he' : response (pilot A) 0 = pilot A := by
      funext t k
      rw [response_eq, zero_mul, add_zero]
    simp only [sub_zero, he', mul_zero, zero_sub, blockRow, mul_neg, sum_neg_distrib] at h
    exact h
  simp_rw [he, neg_sq]
  rw [covariance_readout paths P u n hu]
  symm
  apply sum_subset (range_mono (le_of_lt (mem_range.mp hi)))
  intro j _ hj
  rw [pilot_causal A i j (not_lt.mp (fun h => hj (mem_range.mpr h)))]
  norm_num

/-- The lower bound starts with the original arrays of coefficients.
Each top-gain call uses its own innovation, with identity second
moments in time. On a noiseless grid the optimum is one. -/
def query_minimax_stmt : Prop :=
  ∀ {ι ω : Type} (seeds : Finset ι) (μ : ι → ℝ) (A : ι → Table)
    (paths : Finset ω) (P : ω → ℝ) (u : ω → Vec) (n m p : ℕ) (B : ℝ),
    (∀ i ∈ seeds, 0 ≤ μ i) → (∑ i ∈ seeds, μ i) = 1 →
    unitMoments paths P u n → 0 < m → 0 < p → m * (4*m^2)^p ≤ n →
    (∑ i ∈ seeds, μ i * noisyCost paths P u (A i) n) ≤ B →
    (∀ j < m, (∑ i ∈ seeds, μ i * noiselessCost (A i) n p (1-node m j)) ≤ B) →
    (m:ℝ) ≤ 80 * B

theorem query_minimax : query_minimax_stmt := by
  intro ι ω seeds μ A paths P u n m p B hm hs hu h₀ hp hn ha hb
  apply finite_minimax seeds μ (fun i => pilot (A i)) n m p B hm hs
    (fun i _ => pilot_causal (A i)) h₀ hp hn
  · simpa only [fun i => anchor_query_loss paths P u (A i) n hu] using ha
  · intro j hj
    simpa only [fun i => grid_query_loss (A i) n m p j] using hb j hj

abbrev Bits (n : ℕ) := Fin n → Bool
def fair (n : ℕ) (_ : Bits n) : ℝ := (Fintype.card (Bits n) : ℝ)⁻¹
def signs (n : ℕ) (v : Bits n) (j : ℕ) : ℝ :=
  if h : j < n then (if v ⟨j,h⟩ then 1 else -1) else 0

def fair_moments_stmt : Prop :=
  ∀ n : ℕ, (∑ v, fair n v) = 1 ∧ unitMoments univ (fair n) (signs n) n

theorem fair_moments : fair_moments_stmt := by
  intro n
  have hp : (Fintype.card (Bits n) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := Bits n)).ne'
  have ht : (∑ v, fair n v) = 1 := by
    simp only [fair, sum_const, card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hp
  refine ⟨ht, ?_⟩
  intro j hj k hk
  by_cases h : k = j
  · subst k
    rw [if_pos rfl, ← ht]
    apply sum_congr rfl
    intro v _
    have hs : signs n v j * signs n v j = 1 := by
      rw [signs, dif_pos hj]
      split <;> norm_num
    rw [hs, mul_one]
  rw [if_neg h]
  let i : Fin n := ⟨j,hj⟩
  have hne : (⟨k,hk⟩ : Fin n) ≠ i := fun e => h (congrArg Fin.val e)
  let flip := fun v : Bits n => fun r => if r = i then !(v r) else v r
  apply Finset.sum_ninvolution flip
  · intro v
    have h₁ : signs n (flip v) k = signs n v k := by
      simp only [signs, dif_pos hk, flip, if_neg hne]
    have h₂ : signs n (flip v) j = -signs n v j := by
      rw [signs, signs, dif_pos hj, dif_pos hj]
      change (if flip v i then (1:ℝ) else -1) = -(if v i then (1:ℝ) else -1)
      simp only [flip, if_pos]
      cases (v i) <;> norm_num
    rw [h₁,h₂]
    unfold fair
    ring
  · intro v _ hv
    have he := congrFun hv i
    simp only [flip, if_pos] at he
    cases hh : v i <;> simp [hh] at he
  · intro v
    exact mem_univ _
  · intro v
    funext r
    by_cases hr : r = i <;> simp [flip, hr]

def fairCost (A : Table) (n : ℕ) := noisyCost univ (fair n) (signs n) A n

/-- A lower bound expressed only in terms of actual queried points.
The random signs are sampled uniformly from the full Boolean cube.
The other experiment has one deterministic optimum and a finite set
of curvatures. The same statement handles excess error and squared
gradient with p equal to one or two respectively. -/
def hard_queries_stmt : Prop :=
  ∀ (A : Table) (n m p : ℕ), 0 < m → 0 < p → m * (4*m^2)^p ≤ n →
    (m:ℝ) / 81 < fairCost A n ∨
      ∃ j < m, (m:ℝ) / 81 < noiselessCost A n p (1-node m j)

theorem hard_queries : hard_queries_stmt := by
  intro A n m p hm hp hn
  by_contra h
  push_neg at h
  have h₀ := query_minimax ({0} : Finset ℕ) (fun _ => 1) (fun _ => A)
    univ (fair n) (signs n) n m p (m/81)
    (fun _ _ => zero_le_one) (by simp) (fair_moments n).2 hm hp hn
    (by simpa [fairCost] using h.1)
    (fun j hj => by simpa using h.2 j hj)
  linarith [show 0 < (m:ℝ) by positivity]

/-! ## An algebraic proof of the impulse estimates for momentum one

Here d is the latest displacement and x+d the point actually queried.
Both the starting error and a single noise impulse follow these equations
until the end of the epoch. -/

def trajectory (u : ℝ) (x d : Vec) :=
  ∀ i : ℕ, x (i+1) = (1-u)*(x i+d i) ∧ d (i+1) = x (i+1)-x i

def energy (u : ℝ) (x d : Vec) (i : ℕ) := u*(x i)^2 + (1-u)*(d i)^2

lemma energy_nn {u : ℝ} (hl : 0 ≤ u) (hu : u ≤ 1) (x d : Vec) (i : ℕ) :
    0 ≤ energy u x d i :=
  add_nonneg (mul_nonneg hl (sq_nonneg _)) (mul_nonneg (by linarith) (sq_nonneg _))

def momentum_identity_stmt : Prop :=
  ∀ (u : ℝ) (x d : Vec), trajectory u x d → ∀ t : ℕ,
    energy u x d (t+1) = (1-u) * energy u x d t ∧
    energy u x d t - (d (t+1))^2 = u*(1-u)*(x t+d t)^2 ∧
    energy u x d t - u*(x (t+1)+d (t+1))^2 =
      (1-u)*(2*u*x t-(1-2*u)*d t)^2

theorem momentum_identity : momentum_identity_stmt := by
  intro u x d h t
  unfold energy
  rw [(h t).2, (h t).1]
  constructor
  · ring
  constructor <;> ring

lemma step_control {u : ℝ} {x d : Vec} (hl : 0 ≤ u) (hu : u ≤ 1)
    (h : trajectory u x d) (t : ℕ) :
    energy u x d (t+1) ≤ energy u x d t ∧
    (d (t+1))^2 ≤ energy u x d t ∧
    u*(x (t+1)+d (t+1))^2 ≤ energy u x d t := by
  have ha : 0 ≤ 1-u := sub_nonneg.mpr hu
  obtain ⟨he,hd,hq⟩ := momentum_identity u x d h t
  refine ⟨?_, sub_nonneg.mp ?_, sub_nonneg.mp ?_⟩
  · rw [he]
    exact mul_le_of_le_one_left (energy_nn hl hu x d t) (by linarith)
  · rw [hd]; positivity
  · rw [hq]; positivity

lemma start_control {u : ℝ} {x d : Vec} (hl : 0 ≤ u) (hu : u ≤ 1)
    (h : trajectory u x d) (t : ℕ) :
    energy u x d t ≤ energy u x d 0 := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => exact (step_control hl hu h t).1.trans ih

/-- The sum over the next m steps telescopes in the displacement. -/
def restart_identity_stmt : Prop :=
  ∀ (u : ℝ) (x d : Vec), trajectory u x d → ∀ m : ℕ,
    u * (∑ t ∈ range m, x (t+1)) = (1-u)*(d 0 - d m)

theorem restart_identity : restart_identity_stmt := by
  intro u x d h m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, mul_add, ih, (h m).2, (h m).1]
    ring

def restart_bound_stmt : Prop :=
  ∀ (u : ℝ) (x d : Vec), 0 < u → u ≤ 1 → trajectory u x d →
    x 0 = 1 → d 0 = 0 → ∀ m : ℕ,
    (x m + d m)^2 ≤ 1 ∧ u * (∑ t ∈ range m, x (t+1))^2 ≤ 1

theorem restart_bound : restart_bound_stmt := by
  intro u x d hl hu h hx hd m
  have he : energy u x d 0 = u := by simp [energy,hx,hd]
  cases m with
  | zero => simp [hx,hd]
  | succ m =>
    have hr := start_control hl.le hu h m
    rw [he] at hr
    obtain ⟨_, hv, hw⟩ := step_control hl.le hu h m
    constructor
    · exact le_of_mul_le_mul_left (by rw [mul_one]; exact hw.trans hr) hl
    · have ha : (1-u)^2 ≤ 1 := by nlinarith [mul_le_of_le_one_right hl.le hu]
      apply le_of_mul_le_mul_left _ hl
      rw [← mul_assoc, ← sq, ← mul_pow, restart_identity u x d h, hd, zero_sub, mul_pow,
        neg_sq, mul_one]
      exact (mul_le_of_le_one_left (sq_nonneg _) ha).trans (hv.trans hr)

def impulse_energy_stmt : Prop :=
  ∀ (u : ℝ) (x d : Vec), 0 ≤ u → u ≤ 1 → trajectory u x d →
    x 0 = 1 → d 0 = 1 → ∀ m : ℕ,
    (∑ t ∈ range m, u^2 * (x (t+1)+d (t+1))^2) + energy u x d m ≤ 1

theorem impulse_energy : impulse_energy_stmt := by
  intro u x d hl hu h hx hd m
  induction m with
  | zero => simp [energy,hx,hd]
  | succ m ih =>
    rw [sum_range_succ, (momentum_identity u x d h m).1]
    have hh := mul_le_mul_of_nonneg_left (step_control hl hu h m).2.2 hl
    linarith

lemma displacement_bound {u : ℝ} {x d : Vec} (hl : 0 ≤ u) (hu : u ≤ 1)
    (h : trajectory u x d) (hx : x 0 = 1) (hd : d 0 = 1) (t : ℕ) :
    |d t| ≤ 1 := by
  cases t with
  | zero => simp [hd]
  | succ t =>
    have he : energy u x d 0 = 1 := by simp [energy,hx,hd]
    have hh := (step_control hl hu h t).2.1.trans (start_control hl hu h t)
    rw [he] at hh
    apply le_of_sq_le_sq _ zero_le_one
    rwa [sq_abs, one_pow]

lemma position_bound {u : ℝ} {x d : Vec} (hl : 0 ≤ u) (hu : u ≤ 1)
    (h : trajectory u x d) (hx : x 0 = 1) (hd : d 0 = 1) (t : ℕ) :
    |x t| ≤ (t:ℝ)+1 := by
  induction t with
  | zero => simp [hx]
  | succ t ih =>
    have he : x (t+1) = x t + d (t+1) := by rw [(h t).2]; ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    push_cast
    linarith [displacement_bound hl hu h hx hd (t+1)]

/-- Simultaneous control of the raw, singly weighted and doubly
weighted impulse energies, including the first query after the impulse. -/
def impulse_bounds_stmt : Prop :=
  ∀ (u : ℝ) (x d : Vec), 0 ≤ u → u ≤ 1 → trajectory u x d →
    x 0 = 1 → d 0 = 1 → ∀ m : ℕ,
    (∑ t ∈ range m, (x t+d t)^2) ≤ m * ((m:ℝ)+1)^2 ∧
    (∑ t ∈ range m, u * (x t+d t)^2) ≤ 4*m ∧
    (∑ t ∈ range m, u^2 * (x t+d t)^2) ≤ 5

theorem impulse_bounds : impulse_bounds_stmt := by
  intro u x d hl hu h hx hd m
  have he : energy u x d 0 = 1 := by simp [energy,hx,hd]
  constructor
  · calc
      _ ≤ ∑ _t ∈ range m, ((m:ℝ)+1)^2 := by
        apply sum_le_sum
        intro t ht
        have hc : (t:ℝ)+1 ≤ m := by exact_mod_cast mem_range.mp ht
        have hab := (abs_add_le (x t) (d t)).trans
          (add_le_add (position_bound hl hu h hx hd t) (displacement_bound hl hu h hx hd t))
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
      _ = _ := by simp
  constructor
  · calc
      _ ≤ ∑ _t ∈ range m, (4:ℝ) := by
        apply sum_le_sum
        intro t _
        cases t with
        | zero => rw [hx,hd]; linarith
        | succ t =>
          have hh := (step_control hl hu h t).2.2.trans (start_control hl hu h t)
          linarith
      _ = _ := by simp [mul_comm]
  cases m with
  | zero => simp
  | succ m =>
    rw [sum_range_succ', hx,hd]
    have hh := impulse_energy u x d hl hu h hx hd m
    have hu' : u^2 ≤ 1 := by nlinarith
    linarith [energy_nn hl hu x d m]

/-- The restart argument uses an initial raw bound below the threshold
and geometric contraction above it. Factors are written for either loss. -/
def restart_scaling_stmt : Prop :=
  ∀ (m u E E' C R : ℝ) (p : ℕ), 0 < m → 0 ≤ u → 0 ≤ E → 0 ≤ C → 0 ≤ R →
    E ≤ R*u^p → E' ≤ E + C/(m^2)^p →
    (0 < u → E' ≤ 4/(m^2*u)*E + C/(m^2)^p) →
    ((2*m)^2)^p * E' ≤ (m^2)^p * E / 4 +
      4^p * (C + R*(16*(4:ℝ)^p)^p)

theorem restart_scaling : restart_scaling_stmt := by
  intro m u E E' C R p hm hu he hc hr hb hf hg
  have hscale : ((2*m)^2)^p = 4^p*(m^2)^p := by rw [mul_pow, mul_pow]; norm_num
  have hp : 0 < (m^2)^p := by positivity
  have hd : (m^2)^p * (C/(m^2)^p) = C := mul_div_cancel₀ _ hp.ne'
  rw [hscale, mul_assoc]
  by_cases hlo : m^2*u ≤ 16*(4:ℝ)^p
  · have h₀ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlo p) hr
    rw [mul_pow (m^2)] at h₀
    have h₁ := mul_le_mul_of_nonneg_left hf hp.le
    rw [mul_add, hd] at h₁
    have h₂ := mul_le_mul_of_nonneg_left hb hp.le
    have h₃ : (m^2)^p * E' ≤ C+R*(16*(4:ℝ)^p)^p := by linarith
    exact (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ (4:ℝ)^p)).trans
      (le_add_of_nonneg_left (by positivity))
  have hh := lt_of_not_ge hlo
  have hu' : 0 < u := by
    by_contra h
    have hz : u = 0 := le_antisymm (le_of_not_gt h) hu
    rw [hz,mul_zero] at hh
    exact (not_lt_of_ge (by positivity : 0 ≤ 16*(4:ℝ)^p)) hh
  have hq : (4:ℝ)^p * (4/(m^2*u)) ≤ 1/4 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  have he' := mul_le_mul_of_nonneg_left (hg hu') hp.le
  rw [mul_add, hd] at he'
  have ho := mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ (4:ℝ)^p)
  have hq' := mul_le_mul_of_nonneg_right hq (mul_nonneg hp.le he)
  have hn : 0 ≤ (4:ℝ)^p * R*(16*(4:ℝ)^p)^p := by positivity
  linarith

/-! ## Leading variance of the two-state rule -/

def covarianceEq (a b c d f g x y z : ℝ) :=
  2*a*x + 2*b*y = f^2 ∧
  c*x + (a+d)*y + b*z = f*g ∧
  2*c*y + 2*d*z = g^2

/-- Solve and identify the first diagonal of the continuous Lyapunov
equation of any real two-state shifted drift with positive trace and determinant. -/
def lyapunov_diagonal_stmt : Prop :=
  ∀ (a b c d f g : ℝ), 0 < a+d → 0 < a*d-b*c →
    (∃ x y z, covarianceEq a b c d f g x y z) ∧
    ∀ x y z, covarianceEq a b c d f g x y z →
      x = (f^2+(d*f-b*g)^2/(a*d-b*c))/(2*(a+d))

theorem lyapunov_diagonal : lyapunov_diagonal_stmt := by
  intro a b c d f g hs hv
  let v := a*d-b*c
  let r := 2*(a+d)*v
  have hr : r ≠ 0 := ne_of_gt (mul_pos (by linarith) hv)
  constructor
  · refine ⟨(v*f^2+(d*f-b*g)^2)/r,
      (v*f*g+(d*f-b*g)*(a*g-c*f))/r, (v*g^2+(a*g-c*f)^2)/r, ?_⟩
    unfold covarianceEq
    refine ⟨?_,?_,?_⟩ <;> field_simp <;> unfold r v <;> ring
  rintro x y z ⟨h₁,h₂,h₃⟩
  apply (eq_div_iff (by linarith : 2*(a+d) ≠ 0)).mpr
  rw [add_comm (f^2), ← sub_eq_iff_eq_add, eq_div_iff hv.ne']
  linear_combination ((a+d)*d-b*c) * h₁ - 2*b*d * h₂ + b^2 * h₃

def ratio (α e a c u : ℝ) :=
  u^2/(2*(α*u+e)) * (α^2+c^2/(c*u-a/2))

def shifted_covariance_stmt : Prop :=
  ∀ (α e a c u : ℝ), a = 1/2+e → 0 < α*u+e → 0 < c*u-a/2 →
    (∃ x y z, covarianceEq (α*u-1/2) (c-α*a) (-u) a (-α) 1 x y z) ∧
    ∀ x y z, covarianceEq (α*u-1/2) (c-α*a) (-u) a (-α) 1 x y z →
       u^2*x = ratio α e a c u

theorem shifted_covariance : shifted_covariance_stmt := by
  intro α e a c u ha hs hv
  have he : α*u-1/2+a = α*u+e := by linarith
  have hd : (α*u-1/2)*a - (c-α*a)*(-u) = c*u-a/2 := by ring
  obtain ⟨h₀, h₁⟩ := lyapunov_diagonal (α*u-1/2) (c-α*a) (-u) a (-α) 1
    (he.symm ▸ hs) (hd.symm ▸ hv)
  refine ⟨h₀, ?_⟩
  intro x y z heq
  rw [h₁ x y z heq, he, hd, show a*(-α)-(c-α*a)*1 = -c by ring, neg_sq, neg_sq]
  unfold ratio
  ring

/-- The gain bound is affine and holds above the mean spectral cap too. -/
def affine_gain_stmt : Prop :=
  ∀ (α e a c u : ℝ), 0 < α → 0 < e → 0 < a → 0 < c → 1 ≤ u →
    2*e*c = a*(e+α) →
    0 < α*u+e ∧ 0 < c*u-a/2 ∧ ratio α e a c u ≤ α*u/2+c/(2*α)

theorem affine_gain : affine_gain_stmt := by
  intro α e a c u hα he ha hc hu hbal
  have hu' : 0 < u := by linarith
  have hs : 0 < α*u+e := by positivity
  have hv : 0 < c*u-a/2 := by
    have h₁ : 0 < a*α := by positivity
    have h₂ : a/2 < c := by apply lt_of_mul_lt_mul_left _ he.le; linarith
    exact sub_pos.mpr (h₂.trans_le (le_mul_of_one_le_right hc.le hu))
  refine ⟨hs,hv,?_⟩
  have hdet : α*c*u^2 ≤ (α*u+e)*(c*u-a/2) := by
    have h₁ := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ e*a)
    have h₂ := congrArg (fun t => t*u) hbal
    dsimp only at h₂
    linarith
  unfold ratio
  rw [mul_add]
  apply add_le_add
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith only [show 0 < e*α*u by positivity]
  · rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hdet hc.le]

def tuning_stmt : Prop :=
  ∀ (r u : ℝ), 1 ≤ r → 1 ≤ u →
    let k := r^2
    let α := 1/(2*k)
    let e := 1/(2*r)
    let a := 1/2+e
    let c := a^2
    0 < α*u+e ∧ 0 < c*u-a/2 ∧
      ratio α e a c u ≤ α*u/2 + c/(2*α) ∧
      α*k^2/2 + c/(2*α) = k/2 + r/2 + 1/4

theorem tuning : tuning_stmt := by
  intro r u hr hu
  have hr' : 0 < r := by linarith
  dsimp only
  have h := affine_gain (1/(2*r^2)) (1/(2*r)) (1/2+1/(2*r)) ((1/2+1/(2*r))^2)
    u (by positivity) (by positivity) (by positivity) (by positivity) hu
    (by field_simp)
  exact ⟨h.1,h.2.1,h.2.2,by field_simp; ring⟩

/-- Pool the mode bounds using only a trace constraint. -/
def pooled_gain_stmt : Prop :=
  ∀ {ι : Type} (s : Finset ι) (u : ι → ℝ) (r : ℝ), 1 ≤ r →
    (∀ i ∈ s, 1 ≤ u i) → (∑ i ∈ s, u i) ≤ s.card*(r^2)^2 →
    let α := 1/(2*r^2)
    let e := 1/(2*r)
    let a := 1/2+e
    (∑ i ∈ s, ratio α e a (a^2) (u i)) ≤ s.card * (r^2/2+r/2+1/4)

theorem pooled_gain : pooled_gain_stmt := by
  intro ι s u r hr hu ht α e a
  have h₀ : 0 < r := by linarith
  have hα : 0 < α := by unfold α; positivity
  have h :
      (∑ i ∈ s, ratio α e a (a^2) (u i)) ≤ ∑ i ∈ s, (α*u i/2+a^2/(2*α)) :=
    sum_le_sum fun i hi => (tuning r (u i) hr (hu i hi)).2.2.1
  have hc : α*(r^2)^2/2+a^2/(2*α) = r^2/2+r/2+1/4 := (tuning r 1 hr le_rfl).2.2.2
  refine h.trans ?_
  rw [sum_add_distrib, ← sum_div, ← mul_sum, sum_const, nsmul_eq_mul, ← hc]
  linarith [mul_le_mul_of_nonneg_left ht hα.le]

/-! ## Algebra for the variational constant -/

/-- Two eliminations of the same rectangular coupling block. -/
def two_pivots_stmt : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (G N : Matrix ι ι ℂ) (L M : Matrix κ κ ℂ)
    (U : Matrix ι κ ℂ) (B : Matrix κ ι ℂ), N*G=1 → M*L=1 →
    Matrix.det (G-U*M*B) * Matrix.det L = Matrix.det G * Matrix.det (L-B*N*U)

theorem two_pivots : two_pivots_stmt := by
  intro ι κ _ _ _ _ G N L M U B hg hl
  have top : (Matrix.fromBlocks (1 : Matrix ι ι ℂ) (-(U*M)) 0 (1 : Matrix κ κ ℂ)) *
      Matrix.fromBlocks G U B L = Matrix.fromBlocks (G-U*M*B) 0 B L := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.neg_mul, zero_add,
      Matrix.mul_assoc U M L, hl, Matrix.mul_one, add_neg_cancel, sub_eq_add_neg]
  have bot : (Matrix.fromBlocks (1 : Matrix ι ι ℂ) 0 (-(B*N)) (1 : Matrix κ κ ℂ)) *
      Matrix.fromBlocks G U B L = Matrix.fromBlocks G U 0 (L-B*N*U) := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.neg_mul, add_zero,
      Matrix.mul_assoc B N G, hg, Matrix.mul_one, neg_add_cancel, sub_eq_add_neg]
    rw [add_comm _ L]
  have h₁ := congrArg Matrix.det top
  have h₂ := congrArg Matrix.det bot
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one,
      one_mul, one_mul, Matrix.det_fromBlocks_zero₁₂] at h₁
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one,
      one_mul, one_mul, Matrix.det_fromBlocks_zero₂₁] at h₂
  exact h₁.symm.trans h₂

/-- Block determinant identity around any chosen curvature. G is the
unscaled constant factor, N its inverse. For a strictly triangular
response R the determinant in the second hypothesis is one. -/
def spectral_transfer_stmt : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (G N : Matrix ι ι ℂ) (R M : Matrix κ κ ℂ)
    (U : Matrix ι κ ℂ) (B : Matrix κ ι ℂ) (z : ℂ),
    N*G=1 → Matrix.det (1-z • R)=1 → M*(1-z • R)=1 →
    Matrix.det (G-z • (U*M*R*B)) =
      Matrix.det G * Matrix.det (1-z • (R + R*B*N*U))

theorem spectral_transfer : spectral_transfer_stmt := by
  intro ι κ _ _ _ _ G N R M U B z hn hd hm
  have h := two_pivots G N (1-z • R) M (z • U) (R*B) hn hm
  rw [hd, mul_one, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    ← Matrix.mul_assoc (U*M) R B, sub_sub, ← smul_add] at h
  exact h

lemma unit_determinant {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (T : Matrix ι ι ℂ) (ht : ∀ i j, i ≤ j → T i j = 0) (q : ℂ) :
    Matrix.det (1 - q • T) = 1 := by
  have hl : (1 - q • T).BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hh : i < j := hij
    simp [hh.ne, ht i j hh.le]
  rw [Matrix.det_of_lowerTriangular _ hl]
  apply prod_eq_one
  intro i _
  simp [ht i i le_rfl]

/-- Full local determinant reduction from a strictly triangular array.
U takes the constant-input readout and V is the input before the first
resolvent. The sole invertibility condition is on the small block at
the center of expansion. -/
def local_determinant_stmt : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [LinearOrder κ]
    (T : Matrix κ κ ℂ) (U : Matrix ι κ ℂ) (V : Matrix κ ι ℂ) (γ q z : ℂ),
    (∀ i j, i ≤ j → T i j = 0) →
    let F := fun v : ℂ => U * ((1 - v • T)⁻¹ * V)
    let R := (1-q • T)⁻¹ * T
    let B := (1-q • T)⁻¹ * V
    let G := γ • (1 : Matrix ι ι ℂ) - F q
    Matrix.det G ≠ 0 →
    Matrix.det (γ • (1 : Matrix ι ι ℂ) - F (q+z)) =
      Matrix.det G * Matrix.det (1-z • (R+R*B*G⁻¹*U))

theorem local_determinant : local_determinant_stmt := by
  intro ι κ _ _ _ _ _ T U V γ q z ht F R B G hg
  let D := fun x : ℂ => 1-x • T
  have hd : ∀ x : ℂ, IsUnit (D x).det := fun x =>
    isUnit_iff_ne_zero.mpr ((unit_determinant T ht x).trans_ne one_ne_zero)
  have hR : D q * R = T := by
    change D q * ((D q)⁻¹ * T) = T
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hd q), Matrix.one_mul]
  have he : D q * (1 - z • R) = D (q+z) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hR]
    unfold D
    rw [sub_sub, add_smul]
  have hl : Matrix.det (1 - z • R) = 1 := by
    have h := congrArg Matrix.det he
    rw [Matrix.det_mul, show (D q).det = 1 from unit_determinant T ht q,
      show (D (q+z)).det = 1 from unit_determinant T ht _, one_mul] at h
    exact h
  let M := (1-z • R)⁻¹
  have hm : M*(1-z • R) = 1 := Matrix.nonsing_inv_mul _ (by rw [hl]; exact isUnit_one)
  have hi : (D (q+z))⁻¹ = M * (D q)⁻¹ := by
    have htmp : M * (D q)⁻¹ * D (q+z) = 1 := by
      rw [← he, Matrix.mul_assoc, ← Matrix.mul_assoc (D q)⁻¹, Matrix.nonsing_inv_mul _ (hd q),
        Matrix.one_mul, hm]
    calc
      _ = 1 * (D (q+z))⁻¹ := (one_mul _).symm
      _ = _ := by
        rw [← htmp, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hd _), Matrix.mul_one]
  have hx : F (q+z) = F q + z • (U*M*R*B) := by
    change U * ((D (q+z))⁻¹ * V) = U * B + _
    have hM : M = 1 + z • (M*R) := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul] at hm
      exact sub_eq_iff_eq_add.mp hm
    rw [hi, Matrix.mul_assoc]
    change U * (M * B) = _
    conv_lhs => rw [hM]
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul,
      Matrix.mul_assoc U M R, Matrix.mul_assoc U (M*R)]
  have hn := Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hg)
  rw [hx, ← sub_sub]
  exact spectral_transfer G G⁻¹ R M U B z hn hl hm

/-! ## Finite coefficient identity for the conformal approximation -/

def partialSum (c : Vec) (n : ℕ) : ℝ := ∑ j ∈ range (n+1), c j
def history (v : Vec) (m : ℕ) : ℝ := ∑ i ∈ range m, v i
def derivativeMass (c : Vec) (m : ℕ) : ℝ := ∑ j ∈ range (m+1), (j:ℝ) * c j
def scatter (v : Vec) (m : ℕ) :=
  (∑ i ∈ range m, v i ^ 2) - (history v m)^2 / (m:ℝ)

def coefficient_sum_stmt : Prop :=
  ∀ (c : Vec) (m : ℕ), derivativeMass c m = (m:ℝ) * partialSum c m - history (partialSum c) m

theorem coefficient_sum : coefficient_sum_stmt := by
  intro c m
  induction m with
  | zero => simp [derivativeMass,history]
  | succ m ih =>
    have hp : partialSum c (m+1) = partialSum c m + c (m+1) := sum_range_succ _ _
    have hh : history (partialSum c) (m+1) = history (partialSum c) m + partialSum c m :=
      sum_range_succ _ _
    have hd : derivativeMass c (m+1) = derivativeMass c m + ((m+1:ℕ):ℝ)*c (m+1) :=
      sum_range_succ _ _
    rw [hp, hh, hd, ih]
    push_cast
    ring

lemma scatter_delta (v : Vec) (m : ℕ) (hm : 0 < m) :
    scatter v (m+1) = scatter v m +
      ((m:ℝ)*v m - history v m)^2 / ((m:ℝ)*(m+1)) := by
  unfold scatter
  have hh : history v (m+1) = history v m + v m := sum_range_succ _ _
  rw [sum_range_succ, hh]
  push_cast
  field_simp
  ring

lemma scatter_center (v : Vec) (m : ℕ) (hm : 0 < m) :
    scatter v m = ∑ i ∈ range m, (v i - history v m / (m:ℝ))^2 := by
  unfold scatter
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const,
    card_range, nsmul_eq_mul]
  unfold history
  field_simp
  ring

/-- The exact truncated local Dirichlet integral is a sum of squared
deviations of the running coefficients. The boundary convergence in
the manuscript is a further analytic step. -/
def coefficient_energy_stmt : Prop :=
  ∀ (c : Vec) (n : ℕ),
    (∑ i ∈ range n, (derivativeMass c (i+1))^2 / (((i:ℝ)+1)*(i+2))) =
      ∑ j ∈ range (n+1), (partialSum c j - history (partialSum c) (n+1) / (n+1:ℝ))^2

theorem coefficient_energy : coefficient_energy_stmt := by
  intro c n
  have h : (∑ i ∈ range n, (derivativeMass c (i+1))^2 / (((i:ℝ)+1)*(i+2))) =
      scatter (partialSum c) (n+1) := by
    induction n with
    | zero => simp [scatter,history]
    | succ n ih =>
      rw [sum_range_succ, ih, scatter_delta (partialSum c) (n+1) (by omega), coefficient_sum]
      push_cast
      ring
  rw [h, scatter_center _ _ (by omega)]
  push_cast
  rfl

/-- Pass from a gain to another inverse gain in the disk coordinate. -/
def feedback_fraction_stmt : Prop :=
  ∀ (x a : ℂ), x ≠ 1 → x ≠ a →
    let g := x/(x-1)
    a-(a-1)*g ≠ 0 ∧ g/(a-(a-1)*g) = x/(x-a)

theorem feedback_fraction : feedback_fraction_stmt := by
  intro x a h₁ h₂
  have h₀ := sub_ne_zero.mpr h₁
  have h₃ := sub_ne_zero.mpr h₂
  have he : a-(a-1)*(x/(x-1)) = (x-a)/(x-1) := by
    field_simp
    ring
  dsimp only
  rw [he]
  exact ⟨div_ne_zero h₃ h₀, by field_simp⟩

def approximation_error_stmt : Prop :=
  ∀ (a g h : ℂ), a-(a-1)*g ≠ 0 → a-(a-1)*h ≠ 0 →
    g/(a-(a-1)*g) - h/(a-(a-1)*h) =
      a*(g-h)/((a-(a-1)*g)*(a-(a-1)*h))

theorem approximation_error : approximation_error_stmt := by
  intro a g h hg hh
  rw [div_sub_div _ _ hg hh]
  congr 1
  ring

/-- Jacobian and pole weight in the chart x = 1/(1-z). -/
def pole_density_stmt : Prop :=
  ∀ (x : ℂ) (a : ℝ), 0 < a → x ≠ 0 → x ≠ (a:ℂ) →
    let z := 1-1/x
    let q := 1-1/(a:ℂ)
    (1/a)^2 * (1/‖z-q‖^4) * (1/‖x‖^4) = a^2/‖x-(a:ℂ)‖^4

theorem pole_density : pole_density_stmt := by
  intro x a ha hx hxa
  have h₀ : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have he : (1-1/x)-(1-1/(a:ℂ)) = (x-a)/((a:ℂ)*x) := by
    field_simp
    ring
  have h₁ := norm_pos_iff.mpr hx
  have h₂ := norm_pos_iff.mpr (sub_ne_zero.mpr hxa)
  dsimp only
  rw [he, norm_div, norm_mul, Complex.norm_of_nonneg ha.le]
  field_simp

open Filter Topology

/-- A first variation using continuous majorants. The two equalities
in the area comparison supply tightness for each profile separately.
No assumption differentiating a critical boundary is required. -/
def design_optimum_stmt : Prop :=
  ∀ {X : Type} (mix : ℝ → X → X → X) (value : X → ℝ)
    (score : X → X → ℝ) (x : X),
    (∀ z, value z = score z z) →
    (∀ z u, value z ≤ score u z) →
    (∀ z u v t, 0 < t → t < 1 →
      score u (mix t z v) = (1-t)*score u z + t*score u v) →
    (∀ z v, Tendsto (fun t => score (mix t x z) v) (𝓝[>] 0) (𝓝 (score x v))) →
    (∀ z, value z ≤ value x) →
    ∀ z, score x z ≤ value x

theorem design_optimum : design_optimum_stmt := by
  intro X mix V S x ht hm ha hc ho z
  rw [ht x]
  apply le_of_tendsto_of_tendsto (hc z z) (hc z x)
  have hi : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioo (0:ℝ) 1 :=
    Ioo_mem_nhdsGT zero_lt_one
  refine hi.mono ?_
  intro t h
  let y := mix t x z
  have h₁ := (ho y).trans (hm x y)
  rw [ht y] at h₁
  have he : S y y = (1-t)*S y x + t*S y z := ha x y z t h.1 h.2
  change S y z ≤ S y x
  apply le_of_mul_le_mul_left _ h.1
  linarith

def floor_penalty_stmt : Prop :=
  ∀ (η base cost bound : ℝ), 0 ≤ η → η < 1 → 0 ≤ base →
    η*base + (1-η)*cost ≤ bound → cost ≤ bound/(1-η)

theorem floor_penalty : floor_penalty_stmt := by
  intro η base cost bound hl hu hb h
  rw [le_div_iff₀ (by linarith : 0 < 1-η)]
  linarith [mul_nonneg hl hb]

/-- The elementary cutoff has zero first radial derivative at the edge.
The density is the derivative of the enclosed mass. -/
def cutoff_mass_stmt : Prop :=
  ∀ (R : ℝ), 0 < R →
    let F := fun r : ℝ => 1-(1-(r/R)^2)^3
    let D := fun r : ℝ => -2*(1-(r/R)^2)^3/r
    F 0 = 0 ∧ F R = 1 ∧ D R = 0 ∧
      ∀ r : ℝ, 0 < r →
        r * D r = 2*(F r-1) ∧
        HasDerivAt F (6*r/R^2*(1-(r/R)^2)^2) r

theorem cutoff_mass : cutoff_mass_stmt := by
  intro R hr F D
  have h₀ : R ≠ 0 := hr.ne'
  refine ⟨by norm_num [F], by norm_num [F,h₀], by norm_num [D,h₀], ?_⟩
  intro r h
  constructor
  · dsimp only [F,D]
    rw [mul_div_cancel₀ _ h.ne']
    ring
  · have hi := (hasDerivAt_id' (𝕜 := ℝ) r).div_const R
    have hf := (((hi.pow 2).const_sub 1).pow 3).const_sub 1
    exact (show _ from hf).congr_deriv (by norm_num; field_simp; ring)

/-! ## Nonsmooth constants and dependence on the curvature -/

def integer_cap_stmt : Prop :=
  ∀ t : ℕ, ((t:ℝ)*(t+1))/(t^2+3:ℝ) ≤ 14/13

theorem integer_cap : integer_cap_stmt := by
  intro t
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  rcases le_or_gt t 6 with h|h
  · have hr : (t:ℝ) ≤ 6 := by exact_mod_cast h
    linarith [mul_nonneg (by linarith : 0 ≤ 6-(t:ℝ)) (by linarith : 0 ≤ 7-(t:ℝ))]
  have hr : (7:ℝ) ≤ t := by exact_mod_cast (show 7 ≤ t by omega)
  linarith [mul_nonneg (by linarith : 0 ≤ (t:ℝ)-6) (by linarith : 0 ≤ (t:ℝ)-7)]

/-- Simultaneous Young coefficients for the surrogate regret and the
negative strong-convexity term in averaging. -/
def weighted_cancellation_stmt : Prop :=
  ∀ t : ℝ, 1 < t →
    let Γ := t*(t+1)/2
    let prev := t*(t-1)/2
    let β := 2*(t-1)/(t^2+3)
    0 < β ∧ t^2/(2*Γ)*(1+β)=t*(t+1)/(t^2+3) ∧
      t^2/(2*Γ)*(1+1/β)=t*Γ/(2*prev)

theorem weighted_cancellation : weighted_cancellation_stmt := by
  intro t ht
  have hp : 0 < t := by linarith
  have hq : 0 < t-1 := by linarith
  dsimp only
  refine ⟨by positivity, ?_, ?_⟩ <;> field_simp <;> ring

/-- The displacement pays inverse curvature squared, which cancels
when we return to a bound on gradient second moments. -/
def composite_moments_stmt : Prop :=
  ∀ (μ L V D W G : ℝ), 0 < μ →
    W ≤ D+2*(L^2+V)/μ^2 → G ≤ 2*μ^2*W+2*L^2+V →
    G ≤ 2*μ^2*D + 6*L^2 + 5*V

theorem composite_moments : composite_moments_stmt := by
  intro μ L V D W G hμ hw hg
  have hm := mul_le_mul_of_nonneg_left hw (sq_nonneg μ)
  rw [mul_add, mul_div_cancel₀ _ (by positivity : μ^2 ≠ 0)] at hm
  linarith

end

end Queries

-- Public statement comparisons and dependency reports.
example : Queries.row_payment_stmt := Queries.row_payment
#print axioms Queries.row_payment
example : Queries.prefix_credit_stmt := Queries.prefix_credit
#print axioms Queries.prefix_credit
example : Queries.damped_action_stmt := Queries.damped_action
#print axioms Queries.damped_action
example : Queries.mixed_sum_stmt := Queries.mixed_sum
#print axioms Queries.mixed_sum
example : Queries.interpolate_stmt := Queries.interpolate
#print axioms Queries.interpolate
example : Queries.damped_seed_stmt := Queries.damped_seed
#print axioms Queries.damped_seed
example : Queries.damped_left_stmt := Queries.damped_left
#print axioms Queries.damped_left
example : Queries.gain_step_stmt := Queries.gain_step
#print axioms Queries.gain_step
example : Queries.remove_pole_stmt := Queries.remove_pole
#print axioms Queries.remove_pole
example : Queries.zero_mass_stmt := Queries.zero_mass
#print axioms Queries.zero_mass
example : Queries.partial_fractions_stmt := Queries.partial_fractions
#print axioms Queries.partial_fractions
example : Queries.response_eq_stmt := Queries.response_eq
#print axioms Queries.response_eq
example : Queries.test_recursion_stmt := Queries.test_recursion
#print axioms Queries.test_recursion
example : Queries.rational_damping_stmt := Queries.rational_damping
#print axioms Queries.rational_damping
example : Queries.constant_response_stmt := Queries.constant_response
#print axioms Queries.constant_response
example : Queries.response_tradeoff_stmt := Queries.response_tradeoff
#print axioms Queries.response_tradeoff
example : Queries.rational_barrier_stmt := Queries.rational_barrier
#print axioms Queries.rational_barrier
example : Queries.smooth_barrier_stmt := Queries.smooth_barrier
#print axioms Queries.smooth_barrier
example : Queries.odd_mass_bound_stmt := Queries.odd_mass_bound
#print axioms Queries.odd_mass_bound
example : Queries.spacing_bound_stmt := Queries.spacing_bound
#print axioms Queries.spacing_bound
example : Queries.spacing_product_stmt := Queries.spacing_product
#print axioms Queries.spacing_product
example : Queries.grid_residue_stmt := Queries.grid_residue
#print axioms Queries.grid_residue
example : Queries.grid_decay_stmt := Queries.grid_decay
#print axioms Queries.grid_decay
example : Queries.grid_threshold_stmt := Queries.grid_threshold
#print axioms Queries.grid_threshold
example : Queries.odd_sum_stmt := Queries.odd_sum
#print axioms Queries.odd_sum
example : Queries.grid_obstruction_stmt := Queries.grid_obstruction
#print axioms Queries.grid_obstruction
example : Queries.weighted_grid_stmt := Queries.weighted_grid
#print axioms Queries.weighted_grid
example : Queries.finite_minimax_stmt := Queries.finite_minimax
#print axioms Queries.finite_minimax
example : Queries.play_eq_stmt := Queries.play_eq
#print axioms Queries.play_eq
example : Queries.query_response_stmt := Queries.query_response
#print axioms Queries.query_response
example : Queries.grid_query_loss_stmt := Queries.grid_query_loss
#print axioms Queries.grid_query_loss
example : Queries.anchor_query_loss_stmt := Queries.anchor_query_loss
#print axioms Queries.anchor_query_loss
example : Queries.query_minimax_stmt := Queries.query_minimax
#print axioms Queries.query_minimax
example : Queries.fair_moments_stmt := Queries.fair_moments
#print axioms Queries.fair_moments
example : Queries.hard_queries_stmt := Queries.hard_queries
#print axioms Queries.hard_queries
example : Queries.momentum_identity_stmt := Queries.momentum_identity
#print axioms Queries.momentum_identity
example : Queries.restart_identity_stmt := Queries.restart_identity
#print axioms Queries.restart_identity
example : Queries.restart_bound_stmt := Queries.restart_bound
#print axioms Queries.restart_bound
example : Queries.impulse_energy_stmt := Queries.impulse_energy
#print axioms Queries.impulse_energy
example : Queries.impulse_bounds_stmt := Queries.impulse_bounds
#print axioms Queries.impulse_bounds
example : Queries.restart_scaling_stmt := Queries.restart_scaling
#print axioms Queries.restart_scaling
example : Queries.lyapunov_diagonal_stmt := Queries.lyapunov_diagonal
#print axioms Queries.lyapunov_diagonal
example : Queries.shifted_covariance_stmt := Queries.shifted_covariance
#print axioms Queries.shifted_covariance
example : Queries.affine_gain_stmt := Queries.affine_gain
#print axioms Queries.affine_gain
example : Queries.tuning_stmt := Queries.tuning
#print axioms Queries.tuning
example : Queries.pooled_gain_stmt := Queries.pooled_gain
#print axioms Queries.pooled_gain
example : Queries.two_pivots_stmt := Queries.two_pivots
#print axioms Queries.two_pivots
example : Queries.spectral_transfer_stmt := Queries.spectral_transfer
#print axioms Queries.spectral_transfer
example : Queries.local_determinant_stmt := Queries.local_determinant
#print axioms Queries.local_determinant
example : Queries.coefficient_sum_stmt := Queries.coefficient_sum
#print axioms Queries.coefficient_sum
example : Queries.coefficient_energy_stmt := Queries.coefficient_energy
#print axioms Queries.coefficient_energy
example : Queries.feedback_fraction_stmt := Queries.feedback_fraction
#print axioms Queries.feedback_fraction
example : Queries.approximation_error_stmt := Queries.approximation_error
#print axioms Queries.approximation_error
example : Queries.pole_density_stmt := Queries.pole_density
#print axioms Queries.pole_density
example : Queries.design_optimum_stmt := Queries.design_optimum
#print axioms Queries.design_optimum
example : Queries.floor_penalty_stmt := Queries.floor_penalty
#print axioms Queries.floor_penalty
example : Queries.cutoff_mass_stmt := Queries.cutoff_mass
#print axioms Queries.cutoff_mass
example : Queries.integer_cap_stmt := Queries.integer_cap
#print axioms Queries.integer_cap
example : Queries.weighted_cancellation_stmt := Queries.weighted_cancellation
#print axioms Queries.weighted_cancellation
example : Queries.composite_moments_stmt := Queries.composite_moments
#print axioms Queries.composite_moments

import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Piecewise
import Mathlib.Probability.Moments.SubGaussian

set_option autoImplicit false

namespace FrontierRL.Tied432

noncomputable section

def benchmark (K A T : ℕ) : ℝ :=
  (1 - (A : ℝ) / K) * Real.sqrt ((T : ℝ) / ((A : ℝ) / K))

end

end FrontierRL.Tied432
namespace FrontierRL.Tied432

noncomputable section

def radius (k : ℕ) : ℝ := 2 ^ k

def bonus (z : ℝ) (k : ℕ) : ℝ := Real.sqrt z / (radius k) ^ 3

def optimism (z : ℝ) (k : ℕ) (x : ℝ) : ℝ := x / (radius k) ^ 2 + bonus z k

def over (z : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  max 0 (optimism z k x - 1 / (2 * z))

def under (z : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (max 0 (-optimism z k x)) ^ 2

def upWeight (z : ℝ) (k : ℕ) : ℝ :=
  if radius k ≤ Real.sqrt z then Real.sqrt z * radius k else z ^ 2 / radius k ^ 2

def downWeight (z : ℝ) (k : ℕ) : ℝ :=
  if radius k ≤ Real.sqrt z then radius k ^ 2 / z ^ 3 else 1 / radius k ^ 4

def potential (x : ℝ) : ℝ := Real.exp x + Real.exp (-x)

end

end FrontierRL.Tied432

namespace FrontierRL.Tied432

open Finset MeasureTheory

noncomputable section

abbrev Tape (T : ℕ) := Fin T → Fin T → ℝ

def prefixMean {T : ℕ} (v : Fin T → ℝ) (k : ℕ) : ℝ :=
  (∑ t : Fin T, if (t : ℕ) < 16^k then v t else 0) / (16 : ℝ)^k

def shock {T : ℕ} (m : ℝ) (v : Fin T → ℝ) (k : ℕ) : ℝ :=
  if 16 ^ k ≤ T then (prefixMean v k - m) * (radius k) ^ 2 else 0

def score {T : ℕ} (z : ℝ) (v : Fin T → ℝ) (n : ℕ) : ℝ :=
  (if n = 0 then 1 else prefixMean v (Nat.log 16 n) + bonus z (Nat.log 16 n)) - 1 / z

def paid {T : ℕ} (z m : ℝ) (v : Fin T → ℝ) : ℝ :=
  2 * z + ∑ k ∈ range T, 16 * ((16 : ℝ) ^ k * over z k (shock m v k))

def danger {T : ℕ} (z m : ℝ) (v : Fin T → ℝ) : ℝ :=
  1 / z ^ 2 + ∑ k ∈ range T, under z k (shock m v k)

def subSum {T : ℕ} (m : Fin T → ℝ) (b : ℝ) (f : Fin T → ℝ) : ℝ :=
  ∑ j, if m j = b then 0 else f j

def allPaid {T : ℕ} (z m : Fin T → ℝ) (b : ℝ) (r : Tape T) : ℝ :=
  subSum m b (fun j => paid (z j) (m j) (r j))

def spent {T : ℕ} (a : Fin T → Fin T) (j : Fin T) (t : Fin T) : ℕ :=
  (univ.filter (fun i => i < t ∧ a i = j)).card

def legal {T : ℕ} (z : Fin T → ℝ) (r : Tape T) (a : Fin T → Fin T) : Prop :=
  ∀ t j, score (z j) (r j) (spent a j t) ≤
    score (z (a t)) (r (a t)) (spent a (a t) t)

def regret {T : ℕ} (m : Fin T → ℝ) (b : ℝ) (a : Fin T → Fin T) : ℝ :=
  ∑ t, (b - m (a t))

end

end FrontierRL.Tied432

namespace FrontierRL.Tied432

open MeasureTheory

noncomputable section

def unitTail (D : Measure ℝ) (m : ℝ) : Prop :=
  ∀ t : ℝ, Integrable (fun x => Real.exp (t * (x - m))) D ∧
    (∫ x, Real.exp (t * (x - m)) ∂D) ≤ Real.exp (t ^ 2 / 2)

def streams {T : ℕ} (D : Fin T → Measure ℝ) : Measure (Tape T) :=
  Measure.pi (fun j => Measure.pi (fun _ : Fin T => D j))

end

end FrontierRL.Tied432

namespace FrontierRL.Tied432

noncomputable section

open Finset

abbrev Draw (K T : ℕ) := Fin T → Fin K

def fraction (K A : ℕ) : ℝ := (A : ℝ) / K

def sizeAt (K A T : ℕ) (j : Fin T) : ℝ :=
  Real.sqrt ((T : ℝ) * fraction K A) * (1 - fraction K A / 4) ^ (j : ℕ)

def uniformCost {K T : ℕ} (f : Draw K T → ℝ) : ℝ :=
  (∑ d, f d) / ((K : ℝ) ^ T)

def goodSet {K : ℕ} (mu : Fin K → ℝ) (best : ℝ) : Finset (Fin K) :=
  univ.filter (fun i => mu i = best)

def badCost {K T : ℕ} (mu : Fin K → ℝ) (best : ℝ) (d : Draw K T)
    (z : Fin T → ℝ) : ℝ :=
  ∑ j, if mu (d j) = best then 0 else z j

end

end FrontierRL.Tied432

namespace FrontierRL.Tied432

open Finset

noncomputable section

def armAvg {K : ℕ} (f : Fin K → ℝ) : ℝ := (∑ a, f a) / (K : ℝ)

def goodFlag {K : ℕ} (mu : Fin K → ℝ) (best : ℝ) (a : Fin K) : ℝ :=
  if mu a = best then 1 else 0

def badFlag {K : ℕ} (mu : Fin K → ℝ) (best : ℝ) (a : Fin K) : ℝ :=
  if mu a = best then 0 else 1

def noFlag {K T : ℕ} (mu : Fin K → ℝ) (best : ℝ) (d : Draw K T) : ℝ :=
  ∏ j, badFlag mu best (d j)

def firstFlag {K T : ℕ} (mu : Fin K → ℝ) (best : ℝ) (d : Draw K T) (i : Fin T) : ℝ :=
  ∏ j : Fin T, (if j < i then badFlag mu best (d j) else 1) *
    (if j = i then goodFlag mu best (d j) else 1)

theorem uniform_mono {K T : ℕ} {f g : Draw K T → ℝ} (h : ∀ d, f d ≤ g d) :
    uniformCost f ≤ uniformCost g := by
  unfold uniformCost
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun d _ => h d)) (by positivity)

theorem uniform_add {K T : ℕ} (f g : Draw K T → ℝ) :
    uniformCost (fun d => f d + g d) = uniformCost f + uniformCost g := by
  simp only [uniformCost, Finset.sum_add_distrib, add_div]

theorem uniform_scale {K T : ℕ} (c : ℝ) (f : Draw K T → ℝ) :
    uniformCost (fun d => c * f d) = c * uniformCost f := by
  simp only [uniformCost, ← Finset.mul_sum, mul_div_assoc]

theorem uniform_sum {K T N : ℕ} (f : Fin N → Draw K T → ℝ) :
    uniformCost (fun d => ∑ i, f i d) = ∑ i, uniformCost (f i) := by
  unfold uniformCost
  rw [Finset.sum_comm]
  simp only [div_eq_mul_inv, Finset.sum_mul]

theorem uniform_product {K T : ℕ} (f : Fin T → Fin K → ℝ) :
    uniformCost (fun d => ∏ j, f j (d j)) = ∏ j, armAvg (f j) := by
  unfold uniformCost armAvg
  rw [← Fintype.prod_sum, Finset.prod_div_distrib]
  simp

theorem armAvg_one {K : ℕ} (hk : 0 < K) : armAvg (fun _ : Fin K => 1) = 1 := by
  unfold armAvg
  simp [show (K : ℝ) ≠ 0 by positivity]

theorem armAvg_good {K A : ℕ} (mu : Fin K → ℝ) (best : ℝ)
    (hc : (goodSet mu best).card = A) :
    armAvg (goodFlag mu best) = fraction K A := by
  classical
  unfold armAvg fraction goodFlag
  rw [← Finset.sum_filter]
  change ((∑ _ ∈ goodSet mu best, (1 : ℝ)) / (K : ℝ)) = (A : ℝ) / (K : ℝ)
  simp [hc]

theorem armAvg_bad {K A : ℕ} (hk : 0 < K) (mu : Fin K → ℝ) (best : ℝ)
    (hc : (goodSet mu best).card = A) :
    armAvg (badFlag mu best) = 1 - fraction K A := by
  have h : ∀ a, badFlag mu best a + goodFlag mu best a = 1 := by
    intro a
    unfold badFlag goodFlag
    split <;> ring
  have he : armAvg (badFlag mu best) + armAvg (goodFlag mu best) = 1 := by
    rw [← armAvg_one hk]
    unfold armAvg
    rw [← add_div, ← Finset.sum_add_distrib]
    simp only [h]
  rw [armAvg_good mu best hc] at he
  linarith

theorem uniform_no {K A T : ℕ} (hk : 0 < K) (mu : Fin K → ℝ) (best : ℝ)
    (hc : (goodSet mu best).card = A) :
    uniformCost (noFlag (T := T) mu best) = (1 - fraction K A)^T := by
  unfold noFlag
  rw [uniform_product]
  simp [armAvg_bad hk mu best hc]

theorem uniform_first {K A T : ℕ} (hk : 0 < K) (mu : Fin K → ℝ) (best : ℝ)
    (hc : (goodSet mu best).card = A) (i : Fin T) :
    uniformCost (fun d => firstFlag mu best d i) =
      fraction K A * (1 - fraction K A)^(i : ℕ) := by
  classical
  unfold firstFlag
  rw [uniform_product (fun j a => (if j < i then badFlag mu best a else 1) *
    (if j = i then goodFlag mu best a else 1))]
  have he : ∀ j : Fin T,
      armAvg (fun a => (if j < i then badFlag mu best a else 1) *
        (if j = i then goodFlag mu best a else 1)) =
      (if j < i then 1 - fraction K A else 1) *
        (if j = i then fraction K A else 1) := by
    intro j
    by_cases hj : j < i
    · have hji : j ≠ i := ne_of_lt hj
      simp [hj, hji, armAvg_bad hk mu best hc]
    · by_cases hji : j = i
      · simp [hji, armAvg_good mu best hc]
      · simp [hj, hji, armAvg_one hk]
  rw [Finset.prod_congr rfl (fun j _ => he j), Finset.prod_mul_distrib]
  rw [← Finset.prod_filter]
  have hs : (Finset.univ.filter (fun j : Fin T => j < i)) = Finset.Iio i := by
    ext j
    simp
  rw [hs, Finset.prod_const, Fin.card_Iio]
  simp [mul_comm]

theorem uniform_bad_flag {K A T : ℕ} (hk : 0 < K) (mu : Fin K → ℝ) (best : ℝ)
    (hc : (goodSet mu best).card = A) (j : Fin T) :
    uniformCost (fun d => badFlag mu best (d j)) = 1 - fraction K A := by
  classical
  have he : ∀ d : Draw K T, badFlag mu best (d j) =
      ∏ l : Fin T, if l = j then badFlag mu best (d l) else 1 := by
    intro d
    simp
  simp_rw [he]
  rw [uniform_product (fun l a => if l = j then badFlag mu best a else 1)]
  have hf : ∀ l : Fin T,
      armAvg (fun a => if l = j then badFlag mu best a else 1) =
      if l = j then 1 - fraction K A else 1 := by
    intro l
    split_ifs <;> simp [armAvg_bad hk mu best hc, armAvg_one hk]
  simp_rw [hf]
  simp

theorem uniform_bad_cost {K A T : ℕ} (hk : 0 < K) (mu : Fin K → ℝ) (best : ℝ)
    (hc : (goodSet mu best).card = A) (z : Fin T → ℝ) :
    uniformCost (fun d => badCost mu best d z) = (1 - fraction K A) * ∑ j, z j := by
  have he : ∀ d : Draw K T, badCost mu best d z = ∑ j, z j * badFlag mu best (d j) := by
    intro d
    unfold badCost
    apply Finset.sum_congr rfl
    intro j _
    unfold badFlag
    split <;> ring
  simp_rw [he]
  rw [uniform_sum]
  simp_rw [uniform_scale, uniform_bad_flag hk mu best hc]
  rw [← Finset.sum_mul, mul_comm]

theorem noFlag_one {K T : ℕ} (mu : Fin K → ℝ) (best : ℝ) (d : Draw K T)
    (h : ∀ j, mu (d j) ≠ best) : noFlag mu best d = 1 := by
  unfold noFlag
  simp [badFlag, h]

theorem firstFlag_one {K T : ℕ} (mu : Fin K → ℝ) (best : ℝ) (d : Draw K T)
    (i : Fin T) (hi : mu (d i) = best) (h : ∀ j < i, mu (d j) ≠ best) :
    firstFlag mu best d i = 1 := by
  unfold firstFlag
  apply Finset.prod_eq_one
  intro j _
  by_cases hj : j < i
  · simp [hj, ne_of_lt hj, badFlag, h j hj]
  · by_cases he : j = i
    · subst j
      simp [goodFlag, hi]
    · simp [hj, he]

theorem firstFlag_nonnegative {K T : ℕ} (mu : Fin K → ℝ) (best : ℝ)
    (d : Draw K T) (i : Fin T) : 0 ≤ firstFlag mu best d i := by
  unfold firstFlag
  apply Finset.prod_nonneg
  intro j _
  unfold badFlag goodFlag
  split_ifs <;> norm_num

theorem noFlag_nonnegative {K T : ℕ} (mu : Fin K → ℝ) (best : ℝ) (d : Draw K T) :
    0 ≤ noFlag mu best d := by
  unfold noFlag badFlag
  exact Finset.prod_nonneg (fun _ _ => by split <;> norm_num)

theorem hit_cases {K T : ℕ} (mu : Fin K → ℝ) (best : ℝ) (d : Draw K T) :
    (∀ j, mu (d j) ≠ best) ∨
    ∃ i : Fin T, mu (d i) = best ∧ firstFlag mu best d i = 1 := by
  classical
  by_cases h : ∀ j, mu (d j) ≠ best
  · exact Or.inl h
  · right
    push_neg at h
    let S := (Finset.univ : Finset (Fin T)).filter (fun j => mu (d j) = best)
    have hn : S.Nonempty := by
      obtain ⟨j, hj⟩ := h
      exact ⟨j, by simp [S, hj]⟩
    let i := S.min' hn
    have hi : i ∈ S := S.min'_mem hn
    have hg : mu (d i) = best := (Finset.mem_filter.mp hi).2
    refine ⟨i, hg, firstFlag_one mu best d i hg ?_⟩
    intro j hj hjgood
    have hjm : j ∈ S := by simp [S, hjgood]
    exact (not_le_of_gt hj) (S.min'_le j hjm)

end

end FrontierRL.Tied432

namespace FrontierRL.Tied432

noncomputable section

open Finset

theorem geometric_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    (∑ i : Fin n, x ^ (i : ℕ)) ≤ 1 / (1 - x) := by
  rw [Fin.sum_univ_eq_sum_range]
  apply (le_div_iff₀ (sub_pos.mpr hx1)).2
  rw [geom_sum_mul_neg]
  linarith [pow_nonneg hx0 n]

theorem geometric_tail_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    (∑ i : Fin n, if 0 < (i : ℕ) then x ^ (i : ℕ) else 0) ≤ x / (1 - x) := by
  cases n with
  | zero => simp; exact div_nonneg hx0 (by linarith)
  | succ n =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_irrefl, if_false, zero_add, Fin.val_succ,
      Nat.zero_lt_succ, if_true, pow_succ, ← Finset.sum_mul]
    calc
      _ ≤ (1 / (1 - x)) * x :=
        mul_le_mul_of_nonneg_right (geometric_le hx0 hx1 n) hx0
      _ = _ := by ring

theorem missing_le {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (n : ℕ) :
    (n : ℝ) * b ^ n ≤ b / (1 - b) := by
  calc
    _ = ∑ _ : Fin n, b ^ n := by simp
    _ ≤ ∑ i : Fin n, b ^ (i : ℕ) * b := by
      apply Finset.sum_le_sum
      intro i _
      rw [← pow_succ]
      exact pow_le_pow_of_le_one hb0 hb1.le (by omega)
    _ = (∑ i : Fin n, b ^ (i : ℕ)) * b := by rw [Finset.sum_mul]
    _ ≤ (1 / (1 - b)) * b := mul_le_mul_of_nonneg_right (geometric_le hb0 hb1 n) hb0
    _ = _ := by ring

theorem total_size_bound {p S : ℝ} (hp : 0 < p) (hp1 : p < 1) (hS : 0 ≤ S) (n : ℕ) :
    (∑ i : Fin n, p * S * (1 - p / 4) ^ (i : ℕ)) ≤ 4 * S := by
  rw [← Finset.mul_sum]
  calc
    _ ≤ p * S * (1 / (1 - (1 - p / 4))) :=
      mul_le_mul_of_nonneg_left (geometric_le (by linarith) (by linarith) n) (by positivity)
    _ = _ := by field_simp [ne_of_gt hp]; ring

theorem sparse_moment {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (n : ℕ) :
    (∑ i : Fin n, (1 / (1 - p / 4)) ^ (i : ℕ) * (p * (1 - p) ^ (i : ℕ))) ≤ 2 := by
  let r := 1 - p / 4
  have hr : 0 < r := by dsimp [r]; linarith
  change (∑ i : Fin n, (1 / r) ^ (i : ℕ) * (p * (1-p) ^ (i : ℕ))) ≤ _
  have he (i : Fin n) : (1/r)^(i:ℕ)*(p*(1-p)^(i:ℕ)) = p*((1-p)/r)^(i:ℕ) := by
    rw [div_pow, one_pow, div_pow]
    ring
  simp only [he, ← Finset.mul_sum]
  have hx0 : 0 ≤ (1-p)/r := div_nonneg (by linarith) hr.le
  have hx1 : (1-p)/r < 1 := by
    apply (div_lt_one hr).2
    dsimp [r]
    linarith
  calc
    _ ≤ p * (1 / (1 - (1-p)/r)) :=
      mul_le_mul_of_nonneg_left (geometric_le hx0 hx1 n) hp.le
    _ = 4 * r / 3 := by
      have hden : 1 - (1-p)/r ≠ 0 := by linarith
      rw [mul_one_div]
      apply (div_eq_iff hden).2
      have hcalc : r * (1-(1-p)/r) = 3*p/4 := by
        field_simp [ne_of_gt hr]
        dsimp [r]
        ring
      calc
        p = (4/3)*(3*p/4) := by ring
        _ = _ := by rw [← hcalc]; ring
    _ ≤ 2 := by dsimp [r]; linarith

theorem dense_tail_moment {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (n : ℕ) :
    (∑ i : Fin n, (if 0 < (i : ℕ) then
      (1 / (1 - p/4)^2)^(i:ℕ) else 0) * (p * (1-p)^(i:ℕ))) ≤ 2*(1-p) := by
  let r := 1 - p / 4
  have hr : 0 < r := by dsimp [r]; linarith
  have hr2 : 0 < r^2 := by positivity
  change (∑ i : Fin n, (if 0 < (i:ℕ) then (1/r^2)^(i:ℕ) else 0) *
    (p*(1-p)^(i:ℕ))) ≤ _
  have he (i : Fin n) :
      (if 0 < (i:ℕ) then (1/r^2)^(i:ℕ) else 0) * (p*(1-p)^(i:ℕ)) =
        p * (if 0 < (i:ℕ) then ((1-p)/r^2)^(i:ℕ) else 0) := by
    split_ifs
    · rw [div_pow, one_pow, div_pow]
      ring
    · ring
  simp only [he, ← Finset.mul_sum]
  have hx0 : 0 ≤ (1-p)/r^2 := div_nonneg (by linarith) hr2.le
  have hgap : p/2 ≤ r^2-(1-p) := by dsimp [r]; nlinarith [sq_nonneg p]
  have hx1 : (1-p)/r^2 < 1 := (div_lt_one hr2).2 (by linarith)
  calc
    _ ≤ p * ((1-p)/r^2 / (1 - (1-p)/r^2)) :=
      mul_le_mul_of_nonneg_left (geometric_tail_le hx0 hx1 n) hp.le
    _ = (p * (1-p)) / (r^2-(1-p)) := by
      have hden : 1 - (1-p)/r^2 ≠ 0 := by linarith
      have hgap' : 0 < r^2-(1-p) := by linarith
      field_simp
    _ ≤ 2*(1-p) := by
      apply (div_le_iff₀ (by linarith : 0 < r^2-(1-p))).2
      nlinarith [mul_nonneg (show 0 ≤ 1-p by linarith) (show 0 ≤ r^2-(1-p)-p/2 by linarith)]

end

end FrontierRL.Tied432
namespace FrontierRL.Tied432

noncomputable section

open Finset

def weightedHits {K T : ℕ} (mu : Fin K → ℝ) (best : ℝ)
    (w : Fin T → ℝ) (d : Draw K T) : ℝ :=
  ∑ i, w i * firstFlag mu best d i

theorem weightedHits_nonnegative {K T : ℕ} (mu : Fin K → ℝ) (best : ℝ)
    (w : Fin T → ℝ) (hw : ∀ i, 0 ≤ w i) (d : Draw K T) :
    0 ≤ weightedHits mu best w d := by
  unfold weightedHits
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (firstFlag_nonnegative mu best d i))

theorem weightedHits_single {K T : ℕ} (mu : Fin K → ℝ) (best : ℝ)
    (w : Fin T → ℝ) (hw : ∀ i, 0 ≤ w i) (d : Draw K T) (i : Fin T)
    (hf : firstFlag mu best d i = 1) :
    w i ≤ weightedHits mu best w d := by
  unfold weightedHits
  calc
    w i = w i * firstFlag mu best d i := by rw [hf, mul_one]
    _ ≤ _ := Finset.single_le_sum
      (fun j _ => mul_nonneg (hw j) (firstFlag_nonnegative mu best d j)) (mem_univ i)

theorem uniform_weightedHits {K A T : ℕ} (hk : 0 < K) (mu : Fin K → ℝ) (best : ℝ)
    (hc : (goodSet mu best).card = A) (w : Fin T → ℝ) :
    uniformCost (weightedHits mu best w) =
      ∑ i, w i * (fraction K A * (1-fraction K A)^(i:ℕ)) := by
  unfold weightedHits
  rw [uniform_sum]
  simp_rw [uniform_scale, uniform_first hk mu best hc]

theorem badCost_nonnegative {K T : ℕ} (mu : Fin K → ℝ) (best : ℝ)
    (d : Draw K T) (z : Fin T → ℝ) (hz : ∀ i, 0 ≤ z i) :
    0 ≤ badCost mu best d z := by
  unfold badCost
  apply Finset.sum_nonneg
  intro i _
  split_ifs <;> simp [hz i]

theorem badCost_le_total {K T : ℕ} (mu : Fin K → ℝ) (best : ℝ)
    (d : Draw K T) (z : Fin T → ℝ) (hz : ∀ i, 0 ≤ z i) :
    badCost mu best d z ≤ ∑ i, z i := by
  unfold badCost
  apply Finset.sum_le_sum
  intro i _
  split_ifs <;> simp [hz i]

theorem sparse_pointwise {K T : ℕ} (mu : Fin K → ℝ) (best : ℝ)
    (C S : ℝ) (hC : 0 ≤ C) (hS : 0 ≤ S)
    (z w : Fin T → ℝ) (hz : ∀ i, 0 ≤ z i) (hw : ∀ i, 0 ≤ w i)
    (d : Draw K T) (y : ℝ) (trivial : y ≤ T)
    (sparse : ∀ i : Fin T, mu (d i) = best →
      y ≤ C * (badCost mu best d z + S * w i)) :
    y ≤ C * badCost mu best d z + C*S*weightedHits mu best w d +
      (T : ℝ)*noFlag mu best d := by
  have hg := weightedHits_nonnegative mu best w hw d
  have hb := badCost_nonnegative mu best d z hz
  have hn := noFlag_nonnegative mu best d
  rcases hit_cases mu best d with he | ⟨i, hi, hf⟩
  · rw [noFlag_one mu best d he]
    nlinarith [mul_nonneg hC hb, mul_nonneg (mul_nonneg hC hS) hg]
  · have hs := weightedHits_single mu best w hw d i hf
    have he := mul_le_mul_of_nonneg_left hs (mul_nonneg hC hS)
    have hn' : 0 ≤ (T : ℝ)*noFlag mu best d := by positivity
    linarith [sparse i hi, he]

theorem dense_pointwise {K T : ℕ} (mu : Fin K → ℝ) (best : ℝ)
    (C a : ℝ) (hC : 0 ≤ C) (ha : 0 ≤ a)
    (z w : Fin T → ℝ) (hz : ∀ i, 0 ≤ z i) (hw : ∀ i, 0 ≤ w i)
    (hzero : ∀ i : Fin T, (i : ℕ) = 0 → w i = 1)
    (d : Draw K T) (y : ℝ) (trivial : y ≤ T)
    (dense : ∀ i : Fin T, mu (d i) = best →
      y ≤ C * (1 + a*w i) * badCost mu best d z) :
    y ≤ C*(1+a)*badCost mu best d z +
      C*a*(∑ j, z j)*weightedHits mu best
          (fun i => if 0 < (i : ℕ) then w i else 0) d +
      (T : ℝ)*noFlag mu best d := by
  let v : Fin T → ℝ := fun i => if 0 < (i : ℕ) then w i else 0
  change y ≤ C*(1+a)*badCost mu best d z +
    C*a*(∑ j, z j)*weightedHits mu best v d + (T : ℝ)*noFlag mu best d
  have hv : ∀ i, 0 ≤ v i := by intro i; dsimp [v]; split <;> simp [hw i]
  have hg := weightedHits_nonnegative mu best v hv d
  have hb := badCost_nonnegative mu best d z hz
  have hn := noFlag_nonnegative mu best d
  have hsum : 0 ≤ ∑ j, z j := sum_nonneg (fun j _ => hz j)
  have hbase : 0 ≤ C*(1+a)*badCost mu best d z := by positivity
  have htail : 0 ≤ C*a*(∑ j, z j)*weightedHits mu best v d := by positivity
  have hn' : 0 ≤ (T : ℝ)*noFlag mu best d := by positivity
  rcases hit_cases mu best d with he | ⟨i, hi, hf⟩
  · rw [noFlag_one mu best d he, mul_one]
    linarith
  · by_cases hi0 : (i : ℕ) = 0
    · have he := dense i hi
      rw [hzero i hi0, mul_one] at he
      linarith
    · have hs := weightedHits_single mu best v hv d i hf
      have hi' : 0 < (i : ℕ) := by omega
      simp only [v, hi', if_true] at hs
      have hprod : w i * badCost mu best d z ≤
          (∑ j, z j)*weightedHits mu best v d := by
        rw [mul_comm (w i)]
        exact mul_le_mul (badCost_le_total mu best d z hz) hs (hw i) hsum
      have hextra := mul_le_mul_of_nonneg_left hprod (mul_nonneg hC ha)
      calc
        y ≤ C*(1+a*w i)*badCost mu best d z := dense i hi
        _ = C*badCost mu best d z + (C*a)*(w i*badCost mu best d z) := by ring
        _ ≤ C*(1+a)*badCost mu best d z +
            C*a*(∑ j,z j)*weightedHits mu best v d + (T : ℝ)*noFlag mu best d := by
          have haux := mul_nonneg (mul_nonneg hC ha) hb
          linarith

end

end FrontierRL.Tied432
namespace FrontierRL.Tied432

noncomputable section

open Finset

theorem coverageBound {K A T : ℕ} (ha : 0 < A) (hak : A < K) (hkt : K ≤ T)
    (mu : Fin K → ℝ) (best : ℝ) (hc : (goodSet mu best).card = A)
    (C : ℝ) (hC : 1 ≤ C) (f : Draw K T → ℝ)
    (trivial : ∀ d, f d ≤ T)
    (sparse : ∀ d (i : Fin T), mu (d i) = best →
      f d ≤ C * (badCost mu best d (sizeAt K A T) + T / sizeAt K A T i))
    (dense : ∀ d (i : Fin T), mu (d i) = best →
      f d ≤ C * (1 + T / (sizeAt K A T i) ^ 2) * badCost mu best d (sizeAt K A T)) :
    uniformCost f ≤ 1000 * C * benchmark K A T := by
  let p := fraction K A
  let b := 1-p
  let r := 1-p/4
  let S := Real.sqrt ((T:ℝ)/p)
  let z := sizeAt K A T
  have hk : 0 < K := by omega
  have hkR : 0 < (K:ℝ) := by exact_mod_cast hk
  have ht : 0 < T := by omega
  have htR : 0 < (T:ℝ) := by exact_mod_cast ht
  have hp : 0 < p := div_pos (by exact_mod_cast ha) hkR
  have hp1 : p < 1 := (div_lt_one hkR).2 (by exact_mod_cast hak)
  have hb : 0 < b := by dsimp [b]; linarith
  have hb1 : b < 1 := by dsimp [b]; linarith
  have hr : 0 < r := by dsimp [r]; linarith
  have hS : 0 < S := Real.sqrt_pos.2 (div_pos htR hp)
  have hC0 : 0 ≤ C := by linarith
  have hs2 : S^2 = (T:ℝ)/p := Real.sq_sqrt (by positivity)
  have hsprod : p*S^2 = (T:ℝ) := by rw [hs2]; field_simp [ne_of_gt hp]
  have hz0 : Real.sqrt ((T:ℝ)*p) = p*S := by
    rw [← Real.sqrt_sq (show 0 ≤ p*S by positivity)]
    congr 1
    rw [mul_pow, hs2]
    field_simp [ne_of_gt hp]
  have htp : 1 ≤ (T:ℝ)*p := by
    have hAK : 1 ≤ (A:ℝ) := by exact_mod_cast ha
    have hKT : (K:ℝ) ≤ (T:ℝ) := by exact_mod_cast hkt
    change 1 ≤ (T:ℝ)*((A:ℝ)/(K:ℝ))
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hkR).2
    nlinarith [mul_nonneg htR.le (show 0 ≤ (A:ℝ)-1 by linarith)]
  have hinv : 1/p ≤ S := by
    apply (div_le_iff₀ hp).2
    have he := Real.sqrt_le_sqrt htp
    rw [Real.sqrt_one, hz0] at he
    linarith
  have hzForm (i : Fin T) : z i = p*S*r^(i:ℕ) := by
    change Real.sqrt ((T:ℝ)*p)*r^(i:ℕ) = _
    rw [hz0]
  have hz : ∀ i, 0 ≤ z i := fun i => by rw [hzForm]; positivity
  have htot0 : 0 ≤ ∑ i, z i := Finset.sum_nonneg (fun i _ => hz i)
  have htotal : (∑ i, z i) ≤ 4*S := by
    simp_rw [hzForm]
    exact total_size_bound hp hp1 hS.le T
  have hsRatio (i : Fin T) : (T:ℝ)/z i = S*(1/r)^(i:ℕ) := by
    rw [hzForm, ← hsprod, div_pow, one_pow]
    field_simp [ne_of_gt hp, ne_of_gt hS, ne_of_gt hr]
  have hdRatio (i : Fin T) : (T:ℝ)/(z i)^2 = (1/p)*(1/r^2)^(i:ℕ) := by
    have he : (r^(i:ℕ))^2 = (r^2)^(i:ℕ) := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    rw [hzForm, mul_pow, he, ← hsprod, div_pow, one_pow]
    field_simp [ne_of_gt hp, ne_of_gt hS, ne_of_gt hr]
  have hmiss : (T:ℝ)*b^T ≤ b*S := by
    have he := missing_le hb.le hb1 T
    have hp' : 1-b=p := by dsimp [b]; ring
    rw [hp'] at he
    calc
      _ ≤ b/p := he
      _ = b*(1/p) := by ring
      _ ≤ b*S := mul_le_mul_of_nonneg_left hinv hb.le
  have hmiss' : b*S ≤ C*(b*S) := by nlinarith [mul_nonneg (show 0 ≤ C-1 by linarith) (mul_nonneg hb.le hS.le)]
  change uniformCost f ≤ 1000*C*(b*S)
  by_cases hhalf : p ≤ 1/2
  · let w : Fin T → ℝ := fun i => (1/r)^(i:ℕ)
    have hw : ∀ i, 0 ≤ w i := fun i => by dsimp [w]; positivity
    have havg := uniform_mono (fun d =>
      sparse_pointwise mu best C S hC0 hS.le z w hz hw d (f d) (trivial d)
        (fun i hi => by
          have he := sparse d i hi
          change f d ≤ C*(badCost mu best d z + (T:ℝ)/z i) at he
          rw [hsRatio] at he
          exact he))
    simp_rw [uniform_add, uniform_scale, uniform_bad_cost hk mu best hc,
      uniform_weightedHits hk mu best hc, uniform_no hk mu best hc] at havg
    let moment := ∑ i : Fin T, w i * (p*b^(i:ℕ))
    change uniformCost f ≤ C*(b*∑ i, z i)+C*S*moment+(T:ℝ)*b^T at havg
    have hm : moment ≤ 2 := sparse_moment hp hp1 T
    have hbad : C*(b*∑ i, z i) ≤ C*b*(4*S) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left htotal (mul_nonneg hC0 hb.le)
    have htail : C*S*moment ≤ C*S*2 :=
      mul_le_mul_of_nonneg_left hm (mul_nonneg hC0 hS.le)
    have htail' : C*S*2 ≤ C*S*(4*b) :=
      mul_le_mul_of_nonneg_left (by dsimp [b]; linarith) (mul_nonneg hC0 hS.le)
    have htarget : 0 ≤ C*(b*S) := by positivity
    linarith
  · let a : ℝ := 1/p
    let w : Fin T → ℝ := fun i => (1/r^2)^(i:ℕ)
    have ha0 : 0 ≤ a := by dsimp [a]; positivity
    have ha2 : a ≤ 2 := by
      dsimp [a]
      exact (div_le_iff₀ hp).2 (by linarith)
    have hw : ∀ i, 0 ≤ w i := fun i => by dsimp [w]; positivity
    have hw0 : ∀ i : Fin T, (i:ℕ)=0 → w i=1 := by intro i hi; simp [w, hi]
    have havg := uniform_mono (fun d =>
      dense_pointwise mu best C a hC0 ha0 z w hz hw hw0 d (f d) (trivial d)
        (fun i hi => by
          have he := dense d i hi
          change f d ≤ C*(1+(T:ℝ)/(z i)^2)*badCost mu best d z at he
          rw [hdRatio] at he
          exact he))
    simp_rw [uniform_add, uniform_scale, uniform_bad_cost hk mu best hc,
      uniform_weightedHits hk mu best hc, uniform_no hk mu best hc] at havg
    let moment := ∑ i : Fin T, (if 0 < (i:ℕ) then w i else 0) * (p*b^(i:ℕ))
    change uniformCost f ≤ C*(1+a)*(b*∑ i,z i)+C*a*(∑ i,z i)*moment+(T:ℝ)*b^T at havg
    have hm0 : 0 ≤ moment := by
      dsimp [moment]
      apply Finset.sum_nonneg
      intro i _
      split <;> positivity
    have hm : moment ≤ 2*b := dense_tail_moment hp hp1 T
    have hB : b*(∑ i,z i) ≤ b*(4*S) :=
      mul_le_mul_of_nonneg_left htotal hb.le
    have hB0 : 0 ≤ b*(∑ i,z i) := by positivity
    have hbase : C*(1+a)*(b*∑ i,z i) ≤ C*3*(b*(4*S)) := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (show 1+a ≤ 3 by linarith) hB hB0 (by norm_num)) hC0
    have htail : C*a*(∑ i,z i)*moment ≤ C*2*(4*S)*(2*b) := by
      have he : a*(∑ i,z i) ≤ 2*(4*S) :=
        mul_le_mul ha2 htotal htot0 (by norm_num)
      have he0 : 0 ≤ 2*(4*S) := by positivity
      have he' := mul_le_mul he hm hm0 he0
      calc
        _ = C*((a*∑ i,z i)*moment) := by ring
        _ ≤ C*((2*(4*S))*(2*b)) := mul_le_mul_of_nonneg_left he' hC0
        _ = _ := by ring
    have htarget : 0 ≤ C*(b*S) := by positivity
    linarith

end

end FrontierRL.Tied432

namespace FrontierRL.Tied432

open Finset MeasureTheory Set

noncomputable section

private def wins {T : ℕ} (v : Fin T → ℝ) (a : Fin T) : Prop :=
  ∀ j, v j < v a ∨ (v j = v a ∧ a ≤ j)

private theorem exists_winner {T : ℕ} (hT : 0 < T) (v : Fin T → ℝ) :
    ∃ a : Fin T, wins v a := by
  classical
  obtain ⟨g, _, hg⟩ := Finset.exists_max_image Finset.univ v
    ⟨⟨0,hT⟩,Finset.mem_univ _⟩
  let s : Finset (Fin T) := Finset.univ.filter (fun i => v i = v g)
  have hs : s.Nonempty := ⟨g,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image s id hs
  have hva : v a = v g := (Finset.mem_filter.mp ha).2
  refine ⟨a, fun j => ?_⟩
  have hj : v j ≤ v a := by rw [hva]; exact hg j (Finset.mem_univ _)
  rcases lt_or_eq_of_le hj with hj | hj
  · exact Or.inl hj
  · exact Or.inr ⟨hj, hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj.trans hva⟩)⟩

private def select {T : ℕ} (hT : 0 < T) (v : Fin T → ℝ) : Fin T :=
  Classical.choose (exists_winner hT v)

private theorem select_wins {T : ℕ} (hT : 0 < T) (v : Fin T → ℝ) :
    wins v (select hT v) := Classical.choose_spec (exists_winner hT v)

private theorem wins_unique {T : ℕ} (v : Fin T → ℝ) {a b : Fin T}
    (ha : wins v a) (hb : wins v b) : a = b := by
  rcases ha b with ha' | ⟨ha',har⟩
  · rcases hb a with hb' | ⟨hb',_⟩ <;> linarith
  · rcases hb a with hb' | ⟨_,hbr⟩
    · linarith
    · exact le_antisymm har hbr

private theorem select_eq_iff {T : ℕ} (hT : 0 < T) (v : Fin T → ℝ) (a : Fin T) :
    select hT v = a ↔ wins v a := by
  constructor
  · intro ha; rw [← ha]; exact select_wins hT v
  · intro ha; exact wins_unique v (select_wins hT v) ha

private def pick {T : ℕ} (hT : 0 < T) (z : Fin T → ℝ) (r : Tape T)
    (c : Fin T → ℕ) : Fin T :=
  select hT (fun j => score (z j) (r j) (c j))

private def counts {T : ℕ} (hT : 0 < T) (z : Fin T → ℝ) (r : Tape T) :
    ℕ → Fin T → ℕ
  | 0 => fun _ => 0
  | t+1 => fun j =>
      let c := counts hT z r t
      c j + if j = pick hT z r c then 1 else 0

private def action {T : ℕ} (hT : 0 < T) (z : Fin T → ℝ) (r : Tape T) (t : ℕ) : Fin T :=
  pick hT z r (counts hT z r t)

-- Select the maximum current index, with ties resolved by the smallest arm label.
def choose {T : ℕ} (hT : 0 < T) (z : Fin T → ℝ) (r : Tape T) : Fin T → Fin T :=
  fun t => action hT z r t.val

private theorem counts_step {T : ℕ} (hT : 0 < T) (z : Fin T → ℝ) (r : Tape T)
    (t : ℕ) (j : Fin T) : counts hT z r (t+1) j = counts hT z r t j +
      if j = action hT z r t then 1 else 0 := rfl

private theorem counts_mono {T : ℕ} (hT : 0 < T) (z : Fin T → ℝ) (r : Tape T)
    (j : Fin T) : Monotone (fun t => counts hT z r t j) := by
  apply monotone_nat_of_le_succ
  intro t
  rw [counts_step]
  omega

private theorem counts_card {T : ℕ} (hT : 0 < T) (z : Fin T → ℝ) (r : Tape T)
    (t : ℕ) (ht : t ≤ T) (j : Fin T) : counts hT z r t j =
      (univ.filter (fun i : Fin T => i.val < t ∧ choose hT z r i = j)).card := by
  classical
  induction t with
  | zero => simp [counts]
  | succ t ih =>
      have ht' : t < T := by omega
      let x : Fin T := ⟨t,ht'⟩
      let s := univ.filter (fun i : Fin T => i.val < t ∧ choose hT z r i = j)
      have hx : x ∉ s := by simp [s,x]
      rw [counts_step, ih (by omega)]
      change s.card + (if j = choose hT z r x then 1 else 0) = _
      by_cases hj : j = choose hT z r x
      · have heq : univ.filter (fun i : Fin T => i.val < t+1 ∧ choose hT z r i = j) =
            insert x s := by
          ext i
          simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,s]
          constructor
          · rintro ⟨hi,ha⟩
            by_cases hit : i.val = t
            · exact Or.inl (Fin.ext hit)
            · exact Or.inr ⟨by omega,ha⟩
          · rintro (rfl | ⟨hi,ha⟩)
            · exact ⟨by simp [x],hj.symm⟩
            · exact ⟨by omega,ha⟩
        rw [if_pos hj,heq,card_insert_of_notMem hx]
      · have heq : univ.filter (fun i : Fin T => i.val < t+1 ∧ choose hT z r i = j) = s := by
          ext i
          simp only [Finset.mem_filter,Finset.mem_univ,true_and,s]
          constructor
          · rintro ⟨hi,ha⟩
            have hit : i.val ≠ t := by
              intro h
              have he : i = x := Fin.ext h
              exact hj (by simpa [he] using ha.symm)
            exact ⟨by omega,ha⟩
          · rintro ⟨hi,ha⟩
            exact ⟨by omega,ha⟩
        rw [if_neg hj,heq,Nat.add_zero]

private theorem counts_spent {T : ℕ} (hT : 0 < T) (z : Fin T → ℝ) (r : Tape T)
    (j t : Fin T) : counts hT z r t.val j = spent (choose hT z r) j t := by
  simpa [spent] using counts_card hT z r t.val t.isLt.le j

theorem choose_legal {T : ℕ} (hT : 0 < T) (z : Fin T → ℝ) (r : Tape T) :
    legal z r (choose hT z r) := by
  intro t j
  rw [← counts_spent hT z r j t, ← counts_spent hT z r (choose hT z r t) t]
  have h := select_wins hT (fun i => score (z i) (r i) (counts hT z r t.val i)) j
  change score (z j) (r j) (counts hT z r t.val j) ≤
    score (z (select hT _)) (r (select hT _)) (counts hT z r t.val (select hT _))
  rcases h with h | ⟨h,_⟩
  · exact h.le
  · exact h.le

private theorem measurable_select {T : ℕ} (hT : 0 < T) (v : Fin T → Tape T → ℝ)
    (hv : ∀ i, Measurable (v i)) :
    Measurable (fun r => select hT (fun i => v i r)) := by
  apply measurable_to_countable'
  intro a
  have heq : (fun r => select hT (fun i => v i r)) ⁻¹' {a} =
      ⋂ j : Fin T, {r | v j r < v a r ∨ (v j r = v a r ∧ a ≤ j)} := by
    ext r
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_iInter,Set.mem_setOf_eq]
    exact select_eq_iff hT (fun i => v i r) a
  rw [heq]
  apply MeasurableSet.iInter
  intro j
  exact (measurableSet_lt (hv j) (hv a)).union
    ((measurableSet_eq_fun (hv j) (hv a)).inter (MeasurableSet.const _))

private theorem measurable_score_fixed {T : ℕ} (z : ℝ) (j : Fin T) (n : ℕ) :
    Measurable (fun r : Tape T => score z (r j) n) := by
  unfold score
  split_ifs
  · exact measurable_const
  · apply Measurable.sub_const
    apply Measurable.add_const
    unfold prefixMean
    apply Measurable.div_const
    apply Finset.measurable_sum
    intro t _
    split_ifs
    · exact (measurable_pi_apply t).comp (measurable_pi_apply j)
    · exact measurable_const

private theorem measurable_pick {T : ℕ} (hT : 0 < T) (z : Fin T → ℝ)
    (c : Tape T → Fin T → ℕ) (hc : ∀ j, Measurable (fun r => c r j)) :
    Measurable (fun r => pick hT z r (c r)) := by
  apply measurable_select
  intro j
  have h : Measurable (fun p : Tape T × ℕ => score (z j) (p.1 j) p.2) :=
    measurable_from_prod_countable_left (measurable_score_fixed (z j) j)
  exact h.comp (measurable_id.prodMk (hc j))

private theorem measurable_counts {T : ℕ} (hT : 0 < T) (z : Fin T → ℝ)
    (t : ℕ) (j : Fin T) : Measurable (fun r => counts hT z r t j) := by
  induction t generalizing j with
  | zero => exact measurable_const
  | succ t ih =>
      have ha := measurable_pick hT z (fun r => counts hT z r t) ih
      have hcond : MeasurableSet {r | j = action hT z r t} := by
        have h := ha (measurableSet_singleton j)
        change MeasurableSet {r | action hT z r t = j} at h
        simpa [eq_comm] using h
      have hm : Measurable (fun r : Tape T => if j = action hT z r t then 1 else (0:ℕ)) :=
        measurable_const.ite hcond measurable_const
      simpa only [counts_step] using (ih j).add hm

theorem choose_measurable {T : ℕ} (hT : 0 < T) (z : Fin T → ℝ) :
    Measurable (choose hT z) := by
  apply measurable_pi_lambda
  intro t
  exact measurable_pick hT z (fun r => counts hT z r t.val)
    (measurable_counts hT z t.val)

private theorem score_congr_prefix {T : ℕ} (z : ℝ) (v w : Fin T → ℝ) (n : ℕ)
    (h : ∀ i : Fin T, i.val < n → v i = w i) : score z v n = score z w n := by
  unfold score
  split_ifs with hn
  · rfl
  · have hlog : 16 ^ Nat.log 16 n ≤ n := Nat.pow_log_le_self 16 hn
    unfold prefixMean
    congr 3
    apply Finset.sum_congr rfl
    intro i _
    split_ifs with hi
    · exact h i (hi.trans_le hlog)
    · rfl

private theorem action_congr {T : ℕ} (hT : 0 < T) (z : Fin T → ℝ) (r r' : Tape T)
    (t : ℕ) (hc : counts hT z r t = counts hT z r' t)
    (hr : ∀ j i : Fin T, i.val < counts hT z r t j → r j i = r' j i) :
    action hT z r t = action hT z r' t := by
  unfold action pick
  rw [← hc]
  congr 1
  funext j
  exact score_congr_prefix (z j) (r j) (r' j) _ (hr j)

private theorem counts_congr_prefix {T : ℕ} (hT : 0 < T) (z : Fin T → ℝ) (r r' : Tape T)
    (t : ℕ) (hr : ∀ j i : Fin T, i.val < counts hT z r t j → r j i = r' j i) :
    counts hT z r t = counts hT z r' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have hp : ∀ j i : Fin T, i.val < counts hT z r t j → r j i = r' j i :=
        fun j i hi => hr j i (hi.trans_le (counts_mono hT z r j (Nat.le_succ t)))
      have hc := ih hp
      have ha := action_congr hT z r r' t hc hp
      funext j
      rw [counts_step,counts_step,hc,ha]

-- Agreement on the rewards actually observed before a round implies agreement
-- on its action, even when every as-yet-unobserved reward is changed.
theorem choose_nonanticipating {T : ℕ} (hT : 0 < T) (z : Fin T → ℝ) (r r' : Tape T)
    (t : Fin T)
    (h : ∀ j i : Fin T, i.val < spent (choose hT z r) j t → r j i = r' j i) :
    choose hT z r t = choose hT z r' t := by
  have hr : ∀ j i : Fin T, i.val < counts hT z r t.val j → r j i = r' j i :=
    fun j i hi => h j i (by simpa only [← counts_spent hT z r j t] using hi)
  exact action_congr hT z r r' t.val (counts_congr_prefix hT z r r' t.val hr) hr

end

end FrontierRL.Tied432
namespace FrontierRL.Tied432

open MeasureTheory Finset

noncomputable section

private theorem law_prefix_count (T n : ℕ) (hn : n ≤ T) :
    (univ.filter (fun t : Fin T => t.val < n)).card = n := by
  calc
    _ = (univ : Finset (Fin n)).card := by
      refine card_bij (fun t ht => ⟨t.val, (mem_filter.1 ht).2⟩) ?_ ?_ ?_
      · intro t ht
        exact mem_univ _
      · intro t ht v hv e
        exact Fin.ext (congrArg (fun x : Fin n => x.val) e)
      · intro t ht
        refine ⟨⟨t.val, t.isLt.trans_le hn⟩, ?_, rfl⟩
        simp [t.isLt]
    _ = n := by simp

private theorem law_scale (k : ℕ) :
    (1 / 4 : ℝ)^k * (16 : ℝ)^k = (radius k)^2 := by
  rw [← mul_pow, radius, ← pow_mul, mul_comm k 2, pow_mul]
  norm_num

private theorem law_shock_sum {T : ℕ} (v : Fin T → ℝ) (m s : ℝ) (k : ℕ)
    (hk : 16^k ≤ T) :
    s * shock m v k =
      ∑ t : Fin T, (if t.val < 16^k then s * (1 / 4 : ℝ)^k else 0) * (v t - m) := by
  classical
  let A : Finset (Fin T) := univ.filter (fun t => t.val < 16^k)
  have hcard : A.card = 16^k := law_prefix_count T (16^k) hk
  have hcardR : (A.card : ℝ) = (16 : ℝ)^k := by exact_mod_cast hcard
  have hv : (∑ t : Fin T, if t.val < 16^k then v t else 0) = ∑ t ∈ A, v t := by
    exact (sum_filter _ _).symm
  have hc : (∑ t : Fin T, if t.val < 16^k then v t - m else 0) =
      (∑ t ∈ A, v t) - (16 : ℝ)^k * m := by
    rw [← sum_filter, ← show A = univ.filter (fun t : Fin T => t.val < 16^k) from rfl,
      sum_sub_distrib, sum_const, nsmul_eq_mul, hcardR]
  have hw : ∀ t : Fin T,
      (if t.val < 16^k then s * (1 / 4 : ℝ)^k else 0) * (v t - m) =
        (s * (1 / 4 : ℝ)^k) * (if t.val < 16^k then v t - m else 0) := by
    intro t
    split <;> simp_all
  simp only [shock, if_pos hk, prefixMean, hv, ← law_scale, hw, ← mul_sum, hc]
  have hn : (16 : ℝ)^k ≠ 0 := by positivity
  field_simp

private theorem law_weight_sq_sum {T : ℕ} (k : ℕ) (s : ℝ) (hs : s^2 = 1)
    (hk : 16^k ≤ T) :
    (∑ t : Fin T, (if t.val < 16^k then s * (1 / 4 : ℝ)^k else 0)^2 / 2) = 1/2 := by
  classical
  have hcard : (((univ.filter (fun t : Fin T => t.val < 16^k)).card : ℕ) : ℝ) =
      (16 : ℝ)^k := by exact_mod_cast law_prefix_count T (16^k) hk
  have hp : ∀ t : Fin T, (if t.val < 16^k then s * (1 / 4 : ℝ)^k else 0)^2 / 2 =
      (if t.val < 16^k then ((s * (1 / 4 : ℝ)^k)^2 / 2) else 0) := by
    intro t
    split <;> simp_all
  simp only [hp, ← sum_filter, sum_const, nsmul_eq_mul, hcard]
  rw [mul_pow, hs, one_mul, ← pow_mul, mul_comm k 2, pow_mul]
  rw [← mul_div_assoc, ← mul_pow]
  norm_num

private theorem law_row_exp {T : ℕ} (D : Measure ℝ) [IsProbabilityMeasure D]
    (m : ℝ) (hd : unitTail D m) (s : ℝ) (hs : s^2 = 1) (k : ℕ)
    (hk : 16^k ≤ T) :
    Integrable (fun v : Fin T → ℝ => Real.exp (s * shock m v k))
      (Measure.pi (fun _ : Fin T => D)) ∧
    (∫ v : Fin T → ℝ, Real.exp (s * shock m v k) ∂(Measure.pi (fun _ : Fin T => D))) ≤
      Real.exp (1/2) := by
  classical
  let w : Fin T → ℝ := fun t => if t.val < 16^k then s * (1 / 4 : ℝ)^k else 0
  let g : Fin T → ℝ → ℝ := fun t x => Real.exp (w t * (x - m))
  have hg : ∀ t, Integrable (g t) D := fun t => (hd (w t)).1
  have he : (fun v : Fin T → ℝ => Real.exp (s * shock m v k)) =
      (fun v => ∏ t, g t (v t)) := by
    funext v
    rw [law_shock_sum v m s k hk, Real.exp_sum]
  rw [he]
  refine ⟨Integrable.fintype_prod hg, ?_⟩
  rw [integral_fintype_prod_eq_prod]
  calc
    _ ≤ ∏ t, Real.exp (w t ^ 2 / 2) := by
      apply prod_le_prod
      · intro t ht
        exact integral_nonneg (fun x => Real.exp_nonneg _)
      · intro t ht
        exact (hd (w t)).2
    _ = Real.exp (∑ t, w t ^ 2 / 2) := (Real.exp_sum _ _).symm
    _ = Real.exp (1/2) := by rw [law_weight_sq_sum k s hs hk]

private theorem law_stream_exp {T : ℕ} (D : Fin T → Measure ℝ)
    [∀ j, IsProbabilityMeasure (D j)] (m : Fin T → ℝ)
    (hd : ∀ j, unitTail (D j) (m j)) (j : Fin T) (s : ℝ) (hs : s^2 = 1)
    (k : ℕ) (hk : 16^k ≤ T) :
    Integrable (fun r : Tape T => Real.exp (s * shock (m j) (r j) k)) (streams D) ∧
    (∫ r : Tape T, Real.exp (s * shock (m j) (r j) k) ∂streams D) ≤ Real.exp (1/2) := by
  let ν := Measure.pi (fun _ : Fin T => D j)
  let g : (Fin T → ℝ) → ℝ := fun v => Real.exp (s * shock (m j) v k)
  obtain ⟨hg, hbound⟩ := law_row_exp (D j) (m j) (hd j) s hs k hk
  have hm : MeasurePreserving (fun r : Tape T => r j) (streams D) ν := by
    exact measurePreserving_eval _ j
  have hi : Integrable (g ∘ fun r : Tape T => r j) (streams D) :=
    (hm.integrable_comp hg.aestronglyMeasurable).2 hg
  refine ⟨hi, ?_⟩
  calc
    _ = ∫ v, g v ∂ν := by
      rw [← hm.map_eq, integral_map hm.measurable.aemeasurable]
      rw [hm.map_eq]
      exact hg.aestronglyMeasurable
    _ ≤ _ := hbound

theorem streamPotential {T : ℕ} (D : Fin T → Measure ℝ) [∀ j, IsProbabilityMeasure (D j)]
    (m : Fin T → ℝ) (hd : ∀ j, unitTail (D j) (m j)) (j : Fin T) (k : ℕ) :
    Integrable (fun r : Tape T => potential (shock (m j) (r j) k)) (streams D) ∧
    (∫ r : Tape T, potential (shock (m j) (r j) k) ∂streams D) ≤ 6 := by
  by_cases hk : 16^k ≤ T
  · obtain ⟨hp, hp'⟩ := law_stream_exp D m hd j 1 (by norm_num) k hk
    obtain ⟨hn, hn'⟩ := law_stream_exp D m hd j (-1) (by norm_num) k hk
    simp only [one_mul] at hp hp'
    simp only [neg_one_mul] at hn hn'
    have hnum : Real.exp (1/2 : ℝ) ≤ 3 := by
      have h := Real.exp_bound_div_one_sub_of_interval (x := (1/2 : ℝ)) (by norm_num) (by norm_num)
      norm_num at h
      linarith
    unfold potential
    exact ⟨hp.add hn, by rw [integral_add hp hn]; linarith⟩
  · norm_num [shock, hk, potential, streams]

end

end FrontierRL.Tied432
namespace FrontierRL.Tied432

noncomputable section

private theorem est_radius_pos (k : ℕ) : 0 < radius k := by
  unfold radius
  positivity

private theorem est_radius_succ (k : ℕ) : radius (k+1) = 2 * radius k := by
  unfold radius
  rw [pow_succ, mul_comm]

private theorem est_radius_four (k : ℕ) : (16 : ℝ)^k = radius k ^ 4 := by
  unfold radius
  rw [← pow_mul, mul_comm k 4, pow_mul]
  norm_num

private theorem est_potential_pos (x : ℝ) : 0 < potential x := by
  unfold potential
  positivity

private theorem est_exp_abs (x : ℝ) : Real.exp |x| ≤ potential x := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, potential]
    linarith [Real.exp_pos (-x)]
  · rw [abs_of_nonpos hx, potential]
    linarith [Real.exp_pos x]

private theorem est_potential_one (x : ℝ) : 1 ≤ potential x :=
  (Real.one_le_exp (abs_nonneg x)).trans (est_exp_abs x)

private theorem est_pow_potential (x : ℝ) (n : ℕ) : |x|^n ≤ (n.factorial : ℝ) * potential x := by
  have h := (Real.pow_div_factorial_le_exp |x| (abs_nonneg x) n).trans (est_exp_abs x)
  have hn : (0 : ℝ) < n.factorial := by positivity
  exact (div_le_iff₀ hn).mp h |>.trans_eq (mul_comm _ _)

private theorem est_abs_potential (x : ℝ) : |x| ≤ potential x := by
  have h := est_pow_potential x 1
  norm_num [Nat.factorial] at h
  exact h

private theorem est_sq_potential (x : ℝ) : |x|^2 ≤ 2 * potential x := by
  have h := est_pow_potential x 2
  norm_num [Nat.factorial] at h
  simpa only [sq_abs] using h

private theorem est_cube_potential (x : ℝ) : |x|^3 ≤ 6 * potential x := by
  have h := est_pow_potential x 3
  norm_num [Nat.factorial] at h
  exact h

private theorem est_eighth_potential (x : ℝ) : |x|^8 ≤ 40320 * potential x := by
  have h := est_pow_potential x 8
  norm_num [Nat.factorial] at h
  exact h

theorem up_nonneg (z : ℝ) (hz : 0 < z) (k : ℕ) : 0 ≤ upWeight z k := by
  have ha := est_radius_pos k
  unfold upWeight
  split <;> positivity

theorem down_nonneg (z : ℝ) (hz : 0 < z) (k : ℕ) : 0 ≤ downWeight z k := by
  have ha := est_radius_pos k
  unfold downWeight
  split <;> positivity

theorem under_bound (z : ℝ) (hz : 0 < z) (k : ℕ) (x : ℝ) :
    under z k x ≤ 1000000 * downWeight z k * potential x := by
  let a := radius k
  let r := Real.sqrt z
  have ha : 0 < a := est_radius_pos k
  have hr : 0 < r := Real.sqrt_pos.2 hz
  have hrsq : r^2 = z := Real.sq_sqrt hz.le
  have hp : 0 < potential x := est_potential_pos x
  by_cases hneg : -optimism z k x ≤ 0
  · rw [under, max_eq_left hneg, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (mul_nonneg (by norm_num) (down_nonneg z hz k)) hp.le
  · have hraw : 0 < -(x / a^2 + r / a^3) := lt_of_not_ge hneg
    have hb : 0 ≤ r / a^3 := by positivity
    have hdom : -(x / a^2 + r / a^3) ≤ |x| / a^2 := by
      have h := div_le_div_of_nonneg_right (neg_le_abs x) (show 0 ≤ a^2 by positivity)
      rw [neg_div] at h
      linarith
    have hunder : under z k x ≤ (|x| / a^2)^2 := by
      change (max 0 (-(x/a^2+r/a^3)))^2 ≤ _
      rw [max_eq_right hraw.le]
      exact pow_le_pow_left₀ hraw.le hdom 2
    by_cases hsmall : a ≤ r
    · have hxbound : r ≤ a * |x| := by
        have hscaled : 0 < -(x*a + r) := by
          have h := mul_pos hraw (pow_pos ha 3)
          field_simp [ne_of_gt ha] at h
          nlinarith only [h]
        have h := mul_le_mul_of_nonneg_left (neg_le_abs x) ha.le
        linarith
      have hpow : z^3 ≤ a^6 * |x|^6 := by
        calc
          z^3 = r^6 := by rw [← hrsq]; ring
          _ ≤ (a*|x|)^6 := pow_le_pow_left₀ hr.le hxbound 6
          _ = _ := by ring
      have hgeom : (|x|/a^2)^2 ≤ (a^2 / z^3) * |x|^8 := by
        rw [div_pow]
        rw [show (a^2)^2 = a^4 by ring]
        rw [show a^2/z^3*|x|^8 = (a^2*|x|^8)/z^3 by ring]
        apply (div_le_div_iff₀ (pow_pos ha 4) (pow_pos hz 3)).2
        have hh := mul_le_mul_of_nonneg_right hpow (sq_nonneg |x|)
        nlinarith only [hh]
      have hd : downWeight z k = a^2 / z^3 := if_pos hsmall
      rw [hd]
      calc
        _ ≤ (|x| / a^2)^2 := hunder
        _ ≤ (a^2 / z^3) * |x|^8 := hgeom
        _ ≤ (a^2 / z^3) * (40320 * potential x) :=
          mul_le_mul_of_nonneg_left (est_eighth_potential x) (by positivity)
        _ ≤ 1000000 * (a^2 / z^3) * potential x := by
          nlinarith only [mul_nonneg (show 0 ≤ a^2/z^3 by positivity) hp.le]
    · have hd : downWeight z k = 1/a^4 := if_neg hsmall
      rw [hd]
      calc
        _ ≤ (|x| / a^2)^2 := hunder
        _ = (1/a^4)*|x|^2 := by ring
        _ ≤ (1/a^4)*(2*potential x) :=
          mul_le_mul_of_nonneg_left (est_sq_potential x) (by positivity)
        _ ≤ 1000000*(1/a^4)*potential x := by
          nlinarith only [mul_nonneg (show 0 ≤ 1/a^4 by positivity) hp.le]

theorem over_bound (z : ℝ) (hz : 0 < z) (k : ℕ) (x : ℝ) :
    (16 : ℝ)^k * over z k x ≤ 1000000 * upWeight z k * potential x := by
  let a := radius k
  let r := Real.sqrt z
  have ha : 0 < a := est_radius_pos k
  have hr : 0 < r := Real.sqrt_pos.2 hz
  have hrsq : r^2 = z := Real.sq_sqrt hz.le
  have hp : 0 < potential x := est_potential_pos x
  have hone : 1 ≤ potential x := est_potential_one x
  have habs := est_abs_potential x
  rw [est_radius_four]
  change a^4 * max 0 (x/a^2+r/a^3-1/(2*z)) ≤ _
  by_cases hneg : x/a^2+r/a^3-1/(2*z) ≤ 0
  · rw [max_eq_left hneg, mul_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (up_nonneg z hz k)) hp.le
  · rw [max_eq_right (le_of_not_ge hneg)]
    have hform : a^4*(x/a^2+r/a^3-1/(2*z)) = a^2*x+r*a-a^4/(2*z) := by
      field_simp [ne_of_gt ha, ne_of_gt hz]
    have hbasic : a^4*(x/a^2+r/a^3-1/(2*z)) ≤ a^2*|x|+r*a := by
      rw [hform]
      have hh := mul_le_mul_of_nonneg_left (le_abs_self x) (sq_nonneg a)
      linarith [show 0 ≤ a^4/(2*z) by positivity]
    by_cases hsmall : a ≤ r
    · have hw : upWeight z k = r*a := if_pos hsmall
      have haa : a^2 ≤ r*a := by
        nlinarith only [mul_le_mul_of_nonneg_right hsmall ha.le]
      have hra : 0 ≤ r*a := by positivity
      rw [hw]
      calc
        _ ≤ a^2*|x|+r*a := hbasic
        _ ≤ (r*a)*potential x+r*a := by
          have h := mul_le_mul haa habs (abs_nonneg x) hra
          linarith
        _ ≤ 2*(r*a)*potential x := by
          nlinarith only [mul_le_mul_of_nonneg_left hone hra]
        _ ≤ _ := by nlinarith only [mul_nonneg hra hp.le]
    · have hw : upWeight z k = z^2/a^2 := if_neg hsmall
      have hlarge : r < a := lt_of_not_ge hsmall
      rw [hw]
      by_cases hmiddle : a ≤ 2*r
      · have ha2 : a^2 ≤ 4*z := by
          calc
            a^2 ≤ (2*r)^2 := pow_le_pow_left₀ ha.le hmiddle 2
            _ = 4*z := by rw [← hrsq]; ring
        have hweight : a^2 ≤ 16*(z^2/a^2) := by
          rw [show 16*(z^2/a^2) = (16*z^2)/a^2 by ring]
          apply (le_div_iff₀ (pow_pos ha 2)).2
          nlinarith only [pow_le_pow_left₀ (sq_nonneg a) ha2 2]
        have hrat : r*a ≤ a^2 := by
          nlinarith only [mul_le_mul_of_nonneg_right hlarge.le ha.le]
        have hfrac : 0 ≤ z^2/a^2 := by positivity
        calc
          _ ≤ a^2*|x|+r*a := hbasic
          _ ≤ a^2*potential x + a^2*potential x := by
            have h1 := mul_le_mul_of_nonneg_left habs (sq_nonneg a)
            have h2 := mul_le_mul_of_nonneg_left hone (sq_nonneg a)
            linarith
          _ ≤ 32*(z^2/a^2)*potential x := by
            nlinarith only [mul_le_mul_of_nonneg_right hweight hp.le]
          _ ≤ _ := by nlinarith only [mul_nonneg hfrac hp.le]
      · have hgt : 2*r < a := lt_of_not_ge hmiddle
        have hpow : 4*r*z ≤ a^3 := by
          calc
            4*r*z = 4*r^3 := by rw [← hrsq]; ring
            _ ≤ (2*r)^3 := by nlinarith only [pow_nonneg hr.le 3]
            _ ≤ a^3 := pow_le_pow_left₀ (by positivity) hgt.le 3
        have hbonus : r/a^3 ≤ 1/(4*z) := by
          apply (div_le_div_iff₀ (pow_pos ha 3) (show 0 < 4*z by positivity)).2
          nlinarith only [hpow]
        have hhalf : 1/(2*z) = 2*(1/(4*z)) := by ring
        have hquarter : 1/(4*z) ≤ 1/(2*z) := by
          rw [hhalf]
          linarith [show 0 ≤ 1/(4*z) by positivity]
        have hxx : 1/(4*z) ≤ x/a^2 := by
          linarith
        have hxsc : a^2 ≤ 4*z*x := by
          have h := (div_le_div_iff₀ (show 0 < 4*z by positivity) (pow_pos ha 2)).1 hxx
          nlinarith only [h]
        have hx : 0 < x := by
          by_contra! h
          have hn := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4*z by positivity) h
          linarith [pow_pos ha 2]
        have hscaled : a^4*(x/a^2+r/a^3-1/(2*z)) ≤ a^2*x := by
          have h : x/a^2+r/a^3-1/(2*z) ≤ x/a^2 := by linarith
          calc
            _ ≤ a^4*(x/a^2) := mul_le_mul_of_nonneg_left h (by positivity)
            _ = _ := by field_simp [ne_of_gt ha]
        have hsquare : a^4 ≤ 16*z^2*x^2 := by
          nlinarith only [pow_le_pow_left₀ (sq_nonneg a) hxsc 2]
        have hgeom : a^2*x ≤ 16*(z^2/a^2)*x^3 := by
          rw [show 16*(z^2/a^2)*x^3 = (16*z^2*x^3)/a^2 by ring]
          apply (le_div_iff₀ (pow_pos ha 2)).2
          nlinarith only [mul_le_mul_of_nonneg_right hsquare hx.le]
        have hxpot : x^3 ≤ 6*potential x := by
          simpa only [abs_of_pos hx] using est_cube_potential x
        have hfrac : 0 ≤ z^2/a^2 := by positivity
        calc
          _ ≤ a^2*x := hscaled
          _ ≤ 16*(z^2/a^2)*x^3 := hgeom
          _ ≤ 16*(z^2/a^2)*(6*potential x) :=
            mul_le_mul_of_nonneg_left hxpot (by positivity)
          _ ≤ _ := by nlinarith only [mul_nonneg hfrac hp.le]

end
end FrontierRL.Tied432
namespace FrontierRL.Tied432

noncomputable section

private theorem est_up_small (z a : ℝ) (hz : 0 < z) (h : a ≤ Real.sqrt z) :
    Real.sqrt z * a ≤ z := by
  have hh := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg z)
  calc
    Real.sqrt z * a ≤ Real.sqrt z * Real.sqrt z := hh
    _ = z := by rw [← pow_two, Real.sq_sqrt hz.le]

private theorem est_up_tail (z a : ℝ) (hz : 0 < z) (ha : 0 < a)
    (h : Real.sqrt z ≤ a) : z^2 / a^2 ≤ z := by
  have hs := pow_le_pow_left₀ (Real.sqrt_nonneg z) h 2
  rw [Real.sq_sqrt hz.le] at hs
  apply (div_le_iff₀ (pow_pos ha 2)).2
  nlinarith only [mul_le_mul_of_nonneg_left hs hz.le]

private theorem est_down_small (z a : ℝ) (hz : 0 < z) (ha : 0 < a)
    (h : a ≤ Real.sqrt z) : a^2 / z^3 ≤ 1/z^2 := by
  have hs := pow_le_pow_left₀ ha.le h 2
  rw [Real.sq_sqrt hz.le] at hs
  apply (div_le_div_iff₀ (pow_pos hz 3) (pow_pos hz 2)).2
  nlinarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg z)]

private theorem est_down_tail (z a : ℝ) (hz : 0 < z) (ha : 0 < a)
    (h : Real.sqrt z ≤ a) : 1/a^4 ≤ 1/z^2 := by
  have hs := pow_le_pow_left₀ (Real.sqrt_nonneg z) h 2
  rw [Real.sq_sqrt hz.le] at hs
  apply (div_le_div_iff₀ (pow_pos ha 4) (pow_pos hz 2)).2
  nlinarith only [pow_le_pow_left₀ hz.le hs 2]

-- Bound the partial sum before the cut by a growing geometric estimate, and
-- after the cut by an absolute bound minus the remaining geometric scale.
private theorem est_up_partial (z : ℝ) (hz : 0 < z) (T : ℕ) :
    (∑ k ∈ Finset.range T, upWeight z k) ≤
      if radius T ≤ Real.sqrt z then Real.sqrt z * radius T
      else 4*z - 2*(z^2/radius T^2) := by
  induction T with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    by_cases h : radius 0 ≤ Real.sqrt z
    · rw [if_pos h]
      exact mul_nonneg (Real.sqrt_nonneg z) (est_radius_pos 0).le
    · rw [if_neg h]
      linarith [est_up_tail z (radius 0) hz (est_radius_pos 0) (le_of_not_ge h)]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    let a := radius n
    let r := Real.sqrt z
    have ha : 0 < a := est_radius_pos n
    have hr : 0 < r := Real.sqrt_pos.2 hz
    have hnext : radius (n+1) = 2*a := est_radius_succ n
    by_cases hsmall : a ≤ r
    · have hw : upWeight z n = r*a := if_pos hsmall
      rw [if_pos hsmall] at ih
      rw [hw]
      by_cases hnextsmall : radius (n+1) ≤ r
      · rw [if_pos hnextsmall, hnext]
        linarith
      · rw [if_neg hnextsmall]
        have hbefore : r*a ≤ z := est_up_small z a hz hsmall
        have hafter : z^2/radius (n+1)^2 ≤ z :=
          est_up_tail z (radius (n+1)) hz (est_radius_pos (n+1)) (le_of_not_ge hnextsmall)
        linarith
    · have hlarge : r < a := lt_of_not_ge hsmall
      have hnextlarge : ¬ radius (n+1) ≤ r := by rw [hnext]; linarith
      have hw : upWeight z n = z^2/a^2 := if_neg hsmall
      rw [if_neg hsmall] at ih
      rw [hw, if_neg hnextlarge]
      have hratio : z^2/radius (n+1)^2 = (z^2/a^2)/4 := by
        rw [hnext]
        field_simp [ne_of_gt ha]; ring
      rw [hratio]
      linarith [show 0 ≤ z^2/a^2 by positivity]

private theorem est_down_partial (z : ℝ) (hz : 0 < z) (T : ℕ) :
    (∑ k ∈ Finset.range T, downWeight z k) ≤
      if radius T ≤ Real.sqrt z then radius T^2 / z^3
      else 4*(1/z^2) - 2*(1/radius T^4) := by
  induction T with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    by_cases h : radius 0 ≤ Real.sqrt z
    · rw [if_pos h]
      positivity
    · rw [if_neg h]
      linarith [est_down_tail z (radius 0) hz (est_radius_pos 0) (le_of_not_ge h),
        show 0 ≤ 1/z^2 by positivity]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    let a := radius n
    let r := Real.sqrt z
    have ha : 0 < a := est_radius_pos n
    have hr : 0 < r := Real.sqrt_pos.2 hz
    have hnext : radius (n+1) = 2*a := est_radius_succ n
    by_cases hsmall : a ≤ r
    · have hw : downWeight z n = a^2/z^3 := if_pos hsmall
      rw [if_pos hsmall] at ih
      rw [hw]
      by_cases hnextsmall : radius (n+1) ≤ r
      · rw [if_pos hnextsmall]
        have hratio : radius (n+1)^2/z^3 = 4*(a^2/z^3) := by rw [hnext]; ring
        rw [hratio]
        linarith [show 0 ≤ a^2/z^3 by positivity]
      · rw [if_neg hnextsmall]
        have hbefore : a^2/z^3 ≤ 1/z^2 := est_down_small z a hz ha hsmall
        have hafter : 1/radius (n+1)^4 ≤ 1/z^2 :=
          est_down_tail z (radius (n+1)) hz (est_radius_pos (n+1)) (le_of_not_ge hnextsmall)
        linarith
    · have hlarge : r < a := lt_of_not_ge hsmall
      have hnextlarge : ¬ radius (n+1) ≤ r := by rw [hnext]; linarith
      have hw : downWeight z n = 1/a^4 := if_neg hsmall
      rw [if_neg hsmall] at ih
      rw [hw, if_neg hnextlarge]
      have hratio : 1/radius (n+1)^4 = (1/a^4)/16 := by
        rw [hnext]
        field_simp [ne_of_gt ha]; ring
      rw [hratio]
      linarith [show 0 ≤ 1/a^4 by positivity]

theorem upSum (z : ℝ) (hz : 0 < z) (T : ℕ) :
    (∑ k ∈ Finset.range T, upWeight z k) ≤ 10*z := by
  have h := est_up_partial z hz T
  by_cases hs : radius T ≤ Real.sqrt z
  · rw [if_pos hs] at h
    linarith [est_up_small z (radius T) hz hs]
  · rw [if_neg hs] at h
    linarith [show 0 ≤ z^2/radius T^2 by positivity]

theorem downSum (z : ℝ) (hz : 0 < z) (T : ℕ) :
    (∑ k ∈ Finset.range T, downWeight z k) ≤ 10/z^2 := by
  rw [show (10:ℝ)/z^2 = 10*(1/z^2) by ring]
  have h := est_down_partial z hz T
  by_cases hs : radius T ≤ Real.sqrt z
  · rw [if_pos hs] at h
    have hb := est_down_small z (radius T) hz (est_radius_pos T) hs
    linarith [show 0 ≤ 1/z^2 by positivity]
  · rw [if_neg hs] at h
    linarith [show 0 ≤ 1/radius T^4 by positivity, show 0 ≤ 1/z^2 by positivity]

end
end FrontierRL.Tied432

namespace FrontierRL.Tied432

open MeasureTheory Finset

noncomputable section

private theorem measurable_prefix {T : ℕ} (j : Fin T) (k : ℕ) :
    Measurable (fun r : Tape T => prefixMean (r j) k) := by
  unfold prefixMean
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro t _
  split_ifs
  · exact (measurable_pi_apply t).comp (measurable_pi_apply j)
  · exact measurable_const

private theorem measurable_shock {T : ℕ} (m : ℝ) (j : Fin T) (k : ℕ) :
    Measurable (fun r : Tape T => shock m (r j) k) := by
  unfold shock
  split_ifs
  · exact ((measurable_prefix j k).sub_const m).mul_const _
  · exact measurable_const

private theorem measurable_optimism {T : ℕ} (m z : ℝ) (j : Fin T) (k : ℕ) :
    Measurable (fun r : Tape T => optimism z k (shock m (r j) k)) := by
  unfold optimism
  exact ((measurable_shock m j k).div_const _).add_const _

private theorem measurable_over {T : ℕ} (m z : ℝ) (j : Fin T) (k : ℕ) :
    Measurable (fun r : Tape T => over z k (shock m (r j) k)) := by
  unfold over
  exact measurable_const.max ((measurable_optimism m z j k).sub_const _)

private theorem measurable_under {T : ℕ} (m z : ℝ) (j : Fin T) (k : ℕ) :
    Measurable (fun r : Tape T => under z k (shock m (r j) k)) := by
  unfold under
  exact (measurable_const.max (measurable_optimism m z j k).neg).pow_const 2

private theorem dominatedMean {T : ℕ} (μ : Measure (Tape T)) (f g : Tape T → ℝ)
    (a : ℝ) (ha : 0 ≤ a) (hf : Measurable f) (hf0 : ∀ r, 0 ≤ f r)
    (hfub : ∀ r, f r ≤ a * g r) (hg : Integrable g μ) (hmean : (∫ r, g r ∂μ) ≤ 6) :
    Integrable f μ ∧ (∫ r, f r ∂μ) ≤ 6 * a := by
  have hgi : Integrable (fun r => a * g r) μ := hg.const_mul _
  have hfi : Integrable f μ := by
    apply hgi.mono' hf.aestronglyMeasurable
    apply ae_of_all
    intro r
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 r)]
    exact hfub r
  refine ⟨hfi, ?_⟩
  calc
    (∫ r, f r ∂μ) ≤ ∫ r, a * g r ∂μ := integral_mono hfi hgi hfub
    _ = a * ∫ r, g r ∂μ := integral_const_mul _ _
    _ ≤ a * 6 := mul_le_mul_of_nonneg_left hmean ha
    _ = 6 * a := by ring

private theorem paidTerm {T : ℕ} (μ : Measure (Tape T)) (m z : ℝ) (hz : 0 < z)
    (j : Fin T) (k : ℕ)
    (hs : Integrable (fun r : Tape T => potential (shock m (r j) k)) μ ∧
      (∫ r : Tape T, potential (shock m (r j) k) ∂μ) ≤ 6) :
    Integrable (fun r : Tape T => 16 * ((16 : ℝ)^k * over z k (shock m (r j) k))) μ ∧
    (∫ r : Tape T, 16 * ((16 : ℝ)^k * over z k (shock m (r j) k)) ∂μ) ≤
      96000000 * upWeight z k := by
  have hnonneg := up_nonneg z hz k
  have h := dominatedMean μ
    (fun r : Tape T => 16 * ((16 : ℝ)^k * over z k (shock m (r j) k)))
    (fun r : Tape T => potential (shock m (r j) k)) (16000000 * upWeight z k)
    (by positivity) (((measurable_over m z j k).const_mul _).const_mul _) ?_ ?_ hs.1 hs.2
  · have heq : (6 : ℝ) * (16000000 * upWeight z k) = 96000000 * upWeight z k := by ring
    rw [heq] at h
    exact h
  · intro r
    unfold over
    positivity
  · intro r
    calc
      16 * ((16 : ℝ)^k * over z k (shock m (r j) k)) ≤
          16 * (1000000 * upWeight z k * potential (shock m (r j) k)) := by
        exact mul_le_mul_of_nonneg_left (over_bound z hz k _) (by norm_num)
      _ = (16000000 * upWeight z k) * potential (shock m (r j) k) := by ring

private theorem dangerTerm {T : ℕ} (μ : Measure (Tape T)) (m z : ℝ) (hz : 0 < z)
    (j : Fin T) (k : ℕ)
    (hs : Integrable (fun r : Tape T => potential (shock m (r j) k)) μ ∧
      (∫ r : Tape T, potential (shock m (r j) k) ∂μ) ≤ 6) :
    Integrable (fun r : Tape T => under z k (shock m (r j) k)) μ ∧
    (∫ r : Tape T, under z k (shock m (r j) k) ∂μ) ≤ 6000000 * downWeight z k := by
  have hnonneg := down_nonneg z hz k
  have h := dominatedMean μ
    (fun r : Tape T => under z k (shock m (r j) k))
    (fun r : Tape T => potential (shock m (r j) k)) (1000000 * downWeight z k)
    (by positivity) (measurable_under m z j k) (fun r => by unfold under; positivity)
    (fun r => under_bound z hz k _) hs.1 hs.2
  have heq : (6 : ℝ) * (1000000 * downWeight z k) = 6000000 * downWeight z k := by ring
  rw [heq] at h
  exact h

theorem paidMean {T : ℕ} (μ : Measure (Tape T)) [IsProbabilityMeasure μ]
    (m : Fin T → ℝ) (j : Fin T) (z : ℝ) (hz : 0 < z)
    (hs : ∀ k, Integrable (fun r : Tape T => potential (shock (m j) (r j) k)) μ ∧
      (∫ r : Tape T, potential (shock (m j) (r j) k) ∂μ) ≤ 6) :
    Integrable (fun r : Tape T => paid z (m j) (r j)) μ ∧
    (∫ r : Tape T, paid z (m j) (r j) ∂μ) ≤ 1000000000 * z := by
  have hterm (k : ℕ) := paidTerm μ (m j) z hz j k (hs k)
  have hsum : Integrable (fun r : Tape T => ∑ k ∈ range T,
      16 * ((16 : ℝ)^k * over z k (shock (m j) (r j) k))) μ :=
    integrable_finset_sum _ (fun k _ => (hterm k).1)
  have hconst : Integrable (fun _ : Tape T => 2 * z) μ := integrable_const _
  refine ⟨hconst.add hsum, ?_⟩
  calc
    (∫ r : Tape T, paid z (m j) (r j) ∂μ) = 2 * z +
        ∑ k ∈ range T, ∫ r : Tape T,
          16 * ((16 : ℝ)^k * over z k (shock (m j) (r j) k)) ∂μ := by
      unfold paid
      rw [integral_add hconst hsum, integral_finset_sum _ (fun k _ => (hterm k).1)]
      simp
    _ ≤ 2 * z + ∑ k ∈ range T, 96000000 * upWeight z k :=
      add_le_add_left (Finset.sum_le_sum (fun k _ => (hterm k).2)) _
    _ = 2 * z + 96000000 * (∑ k ∈ range T, upWeight z k) := by rw [Finset.mul_sum]
    _ ≤ 2 * z + 96000000 * (10 * z) := by
      exact add_le_add_left (mul_le_mul_of_nonneg_left (upSum z hz T) (by norm_num)) _
    _ ≤ 1000000000 * z := by linarith

theorem dangerMean {T : ℕ} (μ : Measure (Tape T)) [IsProbabilityMeasure μ]
    (m : Fin T → ℝ) (j : Fin T) (z : ℝ) (hz : 0 < z)
    (hs : ∀ k, Integrable (fun r : Tape T => potential (shock (m j) (r j) k)) μ ∧
      (∫ r : Tape T, potential (shock (m j) (r j) k) ∂μ) ≤ 6) :
    Integrable (fun r : Tape T => danger z (m j) (r j)) μ ∧
    (∫ r : Tape T, danger z (m j) (r j) ∂μ) ≤ 1000000000 / z ^ 2 := by
  have hterm (k : ℕ) := dangerTerm μ (m j) z hz j k (hs k)
  have hsum : Integrable (fun r : Tape T => ∑ k ∈ range T,
      under z k (shock (m j) (r j) k)) μ :=
    integrable_finset_sum _ (fun k _ => (hterm k).1)
  have hconst : Integrable (fun _ : Tape T => 1 / z ^ 2) μ := integrable_const _
  refine ⟨hconst.add hsum, ?_⟩
  calc
    (∫ r : Tape T, danger z (m j) (r j) ∂μ) = 1 / z ^ 2 +
        ∑ k ∈ range T, ∫ r : Tape T, under z k (shock (m j) (r j) k) ∂μ := by
      unfold danger
      rw [integral_add hconst hsum, integral_finset_sum _ (fun k _ => (hterm k).1)]
      simp
    _ ≤ 1 / z ^ 2 + ∑ k ∈ range T, 6000000 * downWeight z k :=
      add_le_add_left (Finset.sum_le_sum (fun k _ => (hterm k).2)) _
    _ = 1 / z ^ 2 + 6000000 * (∑ k ∈ range T, downWeight z k) := by rw [Finset.mul_sum]
    _ ≤ 1 / z ^ 2 + 6000000 * (10 / z ^ 2) := by
      exact add_le_add_left (mul_le_mul_of_nonneg_left (downSum z hz T) (by norm_num)) _
    _ = 60000001 * (1 / z ^ 2) := by ring
    _ ≤ 1000000000 * (1 / z ^ 2) := by
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = 1000000000 / z ^ 2 := by ring

end

end FrontierRL.Tied432

namespace FrontierRL.Tied432

open Finset

noncomputable section

private def oneCharge {T : ℕ} (z m : ℝ) (v : Fin T → ℝ) (n : ℕ) : ℝ :=
  max 0 (score z v n - m + 1 / (2 * z))

private theorem oneCharge_nonneg {T : ℕ} (z m : ℝ) (v : Fin T → ℝ) (n : ℕ) :
    0 ≤ oneCharge z m v n := le_max_left _ _

private theorem danger_nonneg {T : ℕ} (z m : ℝ) (v : Fin T → ℝ) :
    0 ≤ danger z m v := by
  unfold danger under
  positivity

private theorem spent_lt {T : ℕ} (a : Fin T → Fin T) (j t : Fin T) :
    spent a j t < T := by
  classical
  unfold spent
  have h : (univ.filter (fun i : Fin T => i < t ∧ a i = j)) ⊂ univ := by
    apply (ssubset_iff_of_subset (filter_subset _ _)).2
    exact ⟨t, mem_univ _, by simp⟩
  simpa using card_lt_card h

private theorem spent_strict {T : ℕ} (a : Fin T → Fin T) (j t u : Fin T)
    (htu : t < u) (hat : a t = j) : spent a j t < spent a j u := by
  classical
  unfold spent
  have hsub : univ.filter (fun i : Fin T => i < t ∧ a i = j) ⊆
      univ.filter (fun i : Fin T => i < u ∧ a i = j) := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact ⟨hi.1.trans htu, hi.2⟩
  exact card_lt_card ((ssubset_iff_of_subset hsub).2 ⟨t, by simp [htu, hat], by simp⟩)

private theorem chosen_charge_le {T : ℕ} (a : Fin T → Fin T) (j : Fin T)
    (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    ∑ t ∈ univ.filter (fun t => a t = j), f (spent a j t) ≤ ∑ n ∈ range T, f n := by
  classical
  have hinj : Set.InjOn (spent a j) ↑(univ.filter (fun t => a t = j)) := by
    intro t ht u hu h
    simp only [coe_filter, Set.mem_setOf_eq] at ht hu
    rcases lt_trichotomy t u with htu | htu | htu
    · exact (ne_of_lt (spent_strict a j t u htu ht.2) h).elim
    · exact htu
    · exact (ne_of_lt (spent_strict a j u t htu hu.2) h.symm).elim
  rw [← sum_image hinj]
  apply sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨t, _, rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (spent_lt a j t)
  · exact fun n _ _ => hf n

private theorem oneCharge_zero {T : ℕ} (z m : ℝ) (v : Fin T → ℝ)
    (hz : 0 < z) (hm : 0 ≤ m) : oneCharge z m v 0 ≤ 2 * z := by
  unfold oneCharge score
  simp only [if_true]
  have hd : 1 / z = 2 * (1 / (2 * z)) := by field_simp
  rw [hd]
  apply max_le
  · positivity
  · have h : 1 ≤ 2 * z + 1 / (2 * z) := by
      have hh : 0 ≤ (2*z-1)^2 := sq_nonneg _
      have hpos : 0 < 2*z := by positivity
      have h₁ : 1 - 2*z ≤ 1/(2*z) := (le_div_iff₀ hpos).2 (by nlinarith)
      linarith
    linarith

private theorem shock_optimism {T : ℕ} (z m : ℝ) (v : Fin T → ℝ) (k : ℕ)
    (h : 16 ^ k ≤ T) :
    optimism z k (shock m v k) = prefixMean v k - m + bonus z k := by
  unfold optimism shock
  rw [if_pos h]
  have hr : radius k ≠ 0 := by unfold radius; positivity
  field_simp [hr]

private theorem oneCharge_pos {T : ℕ} (z m : ℝ) (v : Fin T → ℝ) (n : ℕ)
    (hz : 0 < z) (hn : 0 < n) (hnT : n < T) :
    oneCharge z m v n = over z (Nat.log 16 n) (shock m v (Nat.log 16 n)) := by
  have hp : 16 ^ Nat.log 16 n ≤ T := (Nat.pow_log_le_self 16 hn.ne').trans hnT.le
  unfold oneCharge score over
  rw [if_neg hn.ne', shock_optimism z m v _ hp]
  congr 1
  field_simp
  ring

private theorem block_charge {T : ℕ} (z m : ℝ) (v : Fin T → ℝ) (k : ℕ) :
    (∑ n ∈ range T with n ≠ 0 ∧ Nat.log 16 n = k, over z k (shock m v k)) ≤
      16 * ((16 : ℝ)^k * over z k (shock m v k)) := by
  classical
  have hcard : (range T |>.filter (fun n => n ≠ 0 ∧ Nat.log 16 n = k)).card ≤ 16^(k+1) := by
    have hs : (range T).filter (fun n => n ≠ 0 ∧ Nat.log 16 n = k) ⊆ range (16^(k+1)) := by
      intro n hn
      obtain ⟨_, _, hlog⟩ := mem_filter.mp hn
      exact mem_range.mpr (hlog ▸ Nat.lt_pow_succ_log_self (b := 16) (by decide) n)
    simpa using card_mono hs
  rw [sum_const, nsmul_eq_mul]
  have hreal : ((range T |>.filter (fun n => n ≠ 0 ∧ Nat.log 16 n = k)).card : ℝ)
      ≤ (16 : ℝ)^(k+1) := by exact_mod_cast hcard
  have hov : 0 ≤ over z k (shock m v k) := le_max_left _ _
  calc
    _ ≤ (16 : ℝ)^(k+1) * over z k (shock m v k) := mul_le_mul_of_nonneg_right hreal hov
    _ = _ := by rw [pow_succ]; ring

private theorem sum_oneCharge_le {T : ℕ} (z m : ℝ) (v : Fin T → ℝ)
    (hz : 0 < z) (hm : 0 ≤ m) :
    ∑ n ∈ range T, oneCharge z m v n ≤ paid z m v := by
  classical
  have hsplit : (∑ n ∈ range T, oneCharge z m v n) =
      (∑ n ∈ range T with n = 0, oneCharge z m v n) +
        ∑ n ∈ range T with n ≠ 0, oneCharge z m v n := by
    rw [sum_filter, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro n hn
    by_cases h : n = 0 <;> simp [h]
  have hzero : (∑ n ∈ range T with n = 0, oneCharge z m v n) ≤ 2*z := by
    by_cases h : 0 < T
    · have heq : (range T).filter (fun n => n = 0) = {0} := by
        ext n
        simp only [mem_filter, mem_range, mem_singleton]
        exact ⟨And.right, fun hn => ⟨hn.symm ▸ h, hn⟩⟩
      rw [heq, sum_singleton]
      exact oneCharge_zero z m v hz hm
    · have hT : T = 0 := Nat.eq_zero_of_not_pos h
      simp [hT, hz.le]
  have hnz : (∑ n ∈ range T with n ≠ 0, oneCharge z m v n) ≤
      ∑ k ∈ range T, 16 * ((16 : ℝ)^k * over z k (shock m v k)) := by
    let S := (range T).filter (fun n => n ≠ 0)
    have hfilter : S.filter (fun n => Nat.log 16 n ∈ range T) = S := by
      apply filter_true_of_mem
      intro n hn
      have hnT : n < T := mem_range.mp (mem_filter.mp hn).1
      exact mem_range.mpr ((Nat.log_le_self 16 n).trans_lt hnT)
    rw [show (range T).filter (fun n => n ≠ 0) = S by rfl, ← hfilter,
      ← sum_fiberwise_eq_sum_filter S (range T) (Nat.log 16) (oneCharge z m v)]
    apply sum_le_sum
    intro k hk
    have heq : S.filter (fun n => Nat.log 16 n = k) =
        (range T).filter (fun n => n ≠ 0 ∧ Nat.log 16 n = k) := by
      ext n
      simp [S, and_assoc]
    rw [heq]
    calc
      _ = ∑ n ∈ range T with n ≠ 0 ∧ Nat.log 16 n = k, over z k (shock m v k) := by
        apply sum_congr rfl
        intro n hn
        obtain ⟨hnT, hne, hlog⟩ := mem_filter.mp hn
        rw [oneCharge_pos z m v n hz (Nat.pos_of_ne_zero hne) (mem_range.mp hnT), hlog]
      _ ≤ _ := block_charge z m v k
  rw [hsplit, paid]
  exact add_le_add hzero hnz

private def roundCharge {T : ℕ} (z m : Fin T → ℝ) (b : ℝ) (r : Tape T)
    (a : Fin T → Fin T) (t : Fin T) : ℝ :=
  if m (a t) = b then 0
  else oneCharge (z (a t)) (m (a t)) (r (a t)) (spent a (a t) t)

private theorem sum_roundCharge_le {T : ℕ} (z m : Fin T → ℝ) (b : ℝ) (r : Tape T)
    (a : Fin T → Fin T) (hz : ∀ j, 0 < z j) (hm : ∀ j, 0 ≤ m j) :
    ∑ t, roundCharge z m b r a t ≤ allPaid z m b r := by
  classical
  rw [← Finset.sum_fiberwise (univ : Finset (Fin T)) a (roundCharge z m b r a)]
  unfold allPaid subSum
  apply sum_le_sum
  intro j hj
  by_cases hbest : m j = b
  · rw [if_pos hbest, sum_eq_zero]
    intro t ht
    have h : a t = j := (mem_filter.mp ht).2
    simp [roundCharge, h, hbest]
  · rw [if_neg hbest]
    calc
      _ = ∑ t ∈ univ.filter (fun t => a t = j),
          oneCharge (z j) (m j) (r j) (spent a j t) := by
        apply sum_congr rfl
        intro t ht
        have h : a t = j := (mem_filter.mp ht).2
        simp [roundCharge, h, hbest]
      _ ≤ ∑ n ∈ range T, oneCharge (z j) (m j) (r j) n :=
        chosen_charge_le a j _ (oneCharge_nonneg _ _ _)
      _ ≤ _ := sum_oneCharge_le _ _ _ (hz j) (hm j)

private theorem short_sq_le {T : ℕ} (z b : ℝ) (v : Fin T → ℝ) (n : ℕ)
    (hz : 0 < z) (hb : b ≤ 1) (hnT : n < T) :
    (max 0 (b - score z v n))^2 ≤ 2 * danger z b v := by
  have hz' : 0 ≤ 1/z := by positivity
  have hsum : 0 ≤ ∑ k ∈ range T, under z k (shock b v k) :=
    sum_nonneg (fun k _ => by unfold under; positivity)
  by_cases hn : n = 0
  · have hB : max 0 (b - score z v n) ≤ 1/z := by
      subst n
      have hscore : score z v 0 = 1 - 1/z := rfl
      rw [hscore]
      exact max_le hz' (by linarith)
    have hs := pow_le_pow_left₀ (le_max_left 0 (b - score z v n)) hB 2
    unfold danger
    rw [div_pow, one_pow] at hs
    nlinarith [show 0 ≤ 1/z^2 by positivity]
  · let k := Nat.log 16 n
    have hk : k ∈ range T := mem_range.mpr ((Nat.log_le_self 16 n).trans_lt hnT)
    have hp : 16^k ≤ T := (Nat.pow_log_le_self 16 hn).trans hnT.le
    let U := max 0 (-optimism z k (shock b v k))
    have hU : 0 ≤ U := le_max_left _ _
    have hscore : b - score z v n = 1/z - optimism z k (shock b v k) := by
      unfold score
      rw [if_neg hn, shock_optimism z b v k hp]
      ring
    have hB : max 0 (b - score z v n) ≤ 1/z + U := by
      rw [hscore]
      have hneg : -optimism z k (shock b v k) ≤ U := le_max_right _ _
      exact max_le (add_nonneg hz' hU) (by linarith)
    have hs := pow_le_pow_left₀ (le_max_left 0 (b - score z v n)) hB 2
    have hmix : (1/z + U)^2 ≤ 2*(1/z)^2 + 2*U^2 := by
      nlinarith [sq_nonneg (1/z - U)]
    have hsingle : U^2 ≤ ∑ k ∈ range T, under z k (shock b v k) :=
      single_le_sum (f := fun l => under z l (shock b v l))
        (fun l _ => by unfold under; positivity) hk
    unfold danger
    rw [div_pow, one_pow] at hmix
    linarith

private theorem complete_charge (z B D : ℝ) (hz : 0 < z)
    (hB : (max 0 B)^2 ≤ 2*D) : B - 1/(2*z) ≤ z*D := by
  let C := max 0 B
  have hsq : 0 ≤ (z*C-1)^2 := sq_nonneg _
  have hm : z^2*C^2 ≤ z^2*(2*D) := mul_le_mul_of_nonneg_left hB (sq_nonneg z)
  have hprod : (C-z*D)*(2*z) ≤ 1 := by nlinarith [hsq, hm]
  have hle : C - z*D ≤ 1/(2*z) := (le_div_iff₀ (by positivity)).2 hprod
  have hBC : B ≤ C := le_max_right _ _
  linarith

private theorem subSum_nonneg {T : ℕ} (z m : Fin T → ℝ) (b : ℝ)
    (hz : ∀ j, 0 < z j) : 0 ≤ subSum m b z := by
  unfold subSum
  apply sum_nonneg
  intro j hj
  split
  · exact le_rfl
  · exact (hz j).le

private theorem le_subSum {T : ℕ} (z m : Fin T → ℝ) (b : ℝ)
    (hz : ∀ j, 0 < z j) (j : Fin T) (hj : m j ≠ b) : z j ≤ subSum m b z := by
  unfold subSum
  have h := single_le_sum (s := univ) (f := fun l => if m l = b then 0 else z l)
    (fun l _ => by
      dsimp
      split
      · exact le_rfl
      · exact (hz l).le) (mem_univ j)
  simpa only [if_neg hj] using h

private theorem selected_gap {T : ℕ} (z m : Fin T → ℝ) (b : ℝ) (r : Tape T)
    (a : Fin T → Fin T) (hl : legal z r a) (i t : Fin T) (ht : m (a t) ≠ b) :
    b - m (a t) ≤ roundCharge z m b r a t +
      (b - score (z i) (r i) (spent a i t) - 1/(2*z (a t))) := by
  have hc : score (z (a t)) (r (a t)) (spent a (a t) t) - m (a t) +
      1/(2*z (a t)) ≤ oneCharge (z (a t)) (m (a t)) (r (a t)) (spent a (a t) t) :=
    le_max_right _ _
  rw [roundCharge, if_neg ht]
  linarith [hl t i]

theorem chargeSparse {T : ℕ} (z m : Fin T → ℝ) (b : ℝ) (r : Tape T)
    (a : Fin T → Fin T) (hz : ∀ j, 0 < z j) (hm : ∀ j, 0 ≤ m j)
    (hb : b ≤ 1) (hmax : ∀ j, m j ≤ b) (hl : legal z r a)
    (i : Fin T) (hi : m i = b) :
    regret m b a ≤ allPaid z m b r + T * (1 / z i + z i * danger (z i) (m i) (r i)) := by
  let D := danger (z i) (m i) (r i)
  have hD : 0 ≤ D := danger_nonneg _ _ _
  have hlocal (t : Fin T) : b - m (a t) ≤ roundCharge z m b r a t + (1/z i + z i*D) := by
    rcases lt_or_eq_of_le (hmax (a t)) with hlt | heq
    · let B := b - score (z i) (r i) (spent a i t)
      have hB : (max 0 B)^2 ≤ 2*D := by
        dsimp [B, D]
        rw [hi]
        exact short_sq_le _ _ _ _ (hz i) hb (spent_lt a i t)
      have hcomplete := complete_charge (z i) B D (hz i) hB
      have hhalf : 1/(2*z i) ≤ 1/z i := by
        apply div_le_div_of_nonneg_left (by norm_num) (hz i)
        linarith [hz i]
      have hpos : 0 ≤ 1/(2*z (a t)) :=
        div_nonneg (by norm_num) (mul_nonneg (by norm_num) (hz (a t)).le)
      have hgap := selected_gap z m b r a hl i t hlt.ne
      change _ ≤ roundCharge z m b r a t + (B - 1/(2*z (a t))) at hgap
      linarith
    · rw [roundCharge, if_pos heq, heq, sub_self, zero_add]
      exact add_nonneg (div_nonneg (by norm_num) (hz i).le) (mul_nonneg (hz i).le hD)
  calc
    regret m b a ≤ ∑ t, (roundCharge z m b r a t + (1/z i + z i*D)) :=
      sum_le_sum (fun t _ => hlocal t)
    _ = (∑ t, roundCharge z m b r a t) + T*(1/z i + z i*D) := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
    _ ≤ _ := add_le_add_right (sum_roundCharge_le z m b r a hz hm) _

theorem chargeDense {T : ℕ} (z m : Fin T → ℝ) (b : ℝ) (r : Tape T)
    (a : Fin T → Fin T) (hz : ∀ j, 0 < z j) (hm : ∀ j, 0 ≤ m j)
    (hb : b ≤ 1) (hmax : ∀ j, m j ≤ b) (hl : legal z r a)
    (i : Fin T) (hi : m i = b) :
    regret m b a ≤ allPaid z m b r + T * subSum m b z * danger (z i) (m i) (r i) := by
  let D := danger (z i) (m i) (r i)
  have hD : 0 ≤ D := danger_nonneg _ _ _
  have hS := subSum_nonneg z m b hz
  have hlocal (t : Fin T) : b - m (a t) ≤ roundCharge z m b r a t + subSum m b z*D := by
    rcases lt_or_eq_of_le (hmax (a t)) with hlt | heq
    · let B := b - score (z i) (r i) (spent a i t)
      have hB : (max 0 B)^2 ≤ 2*D := by
        dsimp [B, D]
        rw [hi]
        exact short_sq_le _ _ _ _ (hz i) hb (spent_lt a i t)
      have hcomplete := complete_charge (z (a t)) B D (hz (a t)) hB
      have hlarge := mul_le_mul_of_nonneg_right (le_subSum z m b hz (a t) hlt.ne) hD
      have hgap := selected_gap z m b r a hl i t hlt.ne
      change _ ≤ roundCharge z m b r a t + (B - 1/(2*z (a t))) at hgap
      linarith
    · rw [roundCharge, if_pos heq, heq, sub_self, zero_add]
      exact mul_nonneg hS hD
  calc
    regret m b a ≤ ∑ t, (roundCharge z m b r a t + subSum m b z*D) :=
      sum_le_sum (fun t _ => hlocal t)
    _ = (∑ t, roundCharge z m b r a t) + T*(subSum m b z*D) := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
    _ ≤ allPaid z m b r + T*(subSum m b z*D) :=
      add_le_add_right (sum_roundCharge_le z m b r a hz hm) _
    _ = _ := by rw [mul_assoc]

end

end FrontierRL.Tied432
namespace FrontierRL.Tied432

open MeasureTheory Finset

noncomputable section

-- A fixed draw gives one virtual stream for each occurrence of a label.
def drawRisk {T : ℕ} (hT : 0 < T) (z m : Fin T → ℝ) (b : ℝ) (μ : Measure (Tape T)) : ℝ :=
  ∫ r, regret m b (choose hT z r) ∂μ

private theorem sum_charge_nonnegative {T : ℕ} (z m : Fin T → ℝ) (b : ℝ)
    (hz : ∀ j, 0 < z j) : 0 ≤ subSum m b z := by
  apply Finset.sum_nonneg
  intro j _
  split
  · exact le_rfl
  · exact (hz j).le

theorem regretRange {T : ℕ} (m : Fin T → ℝ) (b : ℝ)
    (hm : ∀ j, 0 ≤ m j) (hb : b ≤ 1) (hmax : ∀ j, m j ≤ b)
    (a : Fin T → Fin T) : 0 ≤ regret m b a ∧ regret m b a ≤ T := by
  refine ⟨Finset.sum_nonneg fun j _ => sub_nonneg.mpr (hmax (a j)), ?_⟩
  calc
    _ ≤ ∑ _ : Fin T, (1 : ℝ) := by
      exact Finset.sum_le_sum fun j _ => (sub_le_self _ (hm (a j))).trans hb
    _ = T := by simp

theorem regretMean {T : ℕ} (hT : 0 < T) (z m : Fin T → ℝ) (b : ℝ)
    (μ : Measure (Tape T)) [IsProbabilityMeasure μ]
    (hm : ∀ j, 0 ≤ m j) (hb : b ≤ 1) (hmax : ∀ j, m j ≤ b) :
    Integrable (fun r => regret m b (choose hT z r)) μ ∧ drawRisk hT z m b μ ≤ T := by
  have hm' : Measurable (fun r => regret m b (choose hT z r)) :=
    (measurable_of_countable (regret m b)).comp (choose_measurable hT z)
  have hi : Integrable (fun r => regret m b (choose hT z r)) μ := by
    refine Integrable.of_bound hm'.aestronglyMeasurable (T : ℝ) ?_
    filter_upwards with r
    obtain ⟨hl, hu⟩ := regretRange m b hm hb hmax (choose hT z r)
    exact (Real.norm_of_nonneg hl).trans_le hu
  refine ⟨hi, ?_⟩
  have h := integral_mono hi (integrable_const (T : ℝ)) (fun r =>
    (regretRange m b hm hb hmax (choose hT z r)).2)
  simpa [drawRisk] using h

theorem totalPaidMean {T : ℕ} (z m : Fin T → ℝ) (b : ℝ)
    (μ : Measure (Tape T)) [IsProbabilityMeasure μ]
    (hp : ∀ j, Integrable (fun r : Tape T => paid (z j) (m j) (r j)) μ ∧
      (∫ r : Tape T, paid (z j) (m j) (r j) ∂μ) ≤ 1000000000 * z j) :
    Integrable (allPaid z m b) μ ∧
    (∫ r, allPaid z m b r ∂μ) ≤ 1000000000 * subSum m b z := by
  let F (j : Fin T) (r : Tape T) := if m j = b then 0 else paid (z j) (m j) (r j)
  have hF : ∀ j ∈ (univ : Finset (Fin T)), Integrable (F j) μ := by
    intro j _
    by_cases hj : m j = b
    · simp [F, hj]
    · simpa [F, hj] using (hp j).1
  refine ⟨integrable_finset_sum _ hF, ?_⟩
  change (∫ r, ∑ j, F j r ∂μ) ≤ _
  rw [integral_finset_sum _ hF]
  unfold subSum
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : m j = b
  · simp [F, hj]
  · simpa [F, hj] using (hp j).2

end

end FrontierRL.Tied432
namespace FrontierRL.Tied432

open MeasureTheory Finset

noncomputable section

-- Both charges hold for the same policy. Choice of inequality uses only p.
theorem conditionalRisk {T : ℕ} (hT : 0 < T) (z m : Fin T → ℝ) (b : ℝ)
    (μ : Measure (Tape T)) [IsProbabilityMeasure μ]
    (hz : ∀ j, 0 < z j) (hm : ∀ j, 0 ≤ m j) (hb : b ≤ 1) (hmax : ∀ j, m j ≤ b)
    (i : Fin T)
    (hp : ∀ j, Integrable (fun r : Tape T => paid (z j) (m j) (r j)) μ ∧
      (∫ r : Tape T, paid (z j) (m j) (r j) ∂μ) ≤ 1000000000 * z j)
    (hd : Integrable (fun r : Tape T => danger (z i) (m i) (r i)) μ ∧
      (∫ r : Tape T, danger (z i) (m i) (r i) ∂μ) ≤ 1000000000 / z i ^ 2)
    (hs : ∀ r, regret m b (choose hT z r) ≤
      allPaid z m b r + T * (1 / z i + z i * danger (z i) (m i) (r i)))
    (hg : ∀ r, regret m b (choose hT z r) ≤
      allPaid z m b r + T * subSum m b z * danger (z i) (m i) (r i)) :
    drawRisk hT z m b μ ≤ 1000000001 * (subSum m b z + T / z i) ∧
    drawRisk hT z m b μ ≤ 1000000001 * (1 + T / (z i) ^ 2) * subSum m b z := by
  obtain ⟨hpaid, hsum⟩ := totalPaidMean z m b μ hp
  have hr := (regretMean hT z m b μ hm hb hmax).1
  have unit : (∫ _ : Tape T, 1 / z i ∂μ) = 1 / z i := by simp
  have hz' := hz i
  have hx := sum_charge_nonnegative z m b hz
  have ht : 0 ≤ (T : ℝ) := by positivity
  have hcap : 0 ≤ 1 + (T : ℝ) / z i ^ 2 := by positivity
  constructor
  · have he := integral_mono hr
      (hpaid.add (((integrable_const (1 / z i)).add (hd.1.const_mul (z i))).const_mul (T : ℝ)))
      (fun r => hs r)
    simp only [Pi.add_apply] at he
    rw [integral_add hpaid, integral_const_mul, integral_add (integrable_const _) (hd.1.const_mul _),
      integral_const_mul, unit] at he
    · refine he.trans ?_
      calc
        _ ≤ 1000000000 * subSum m b z +
            T * (1 / z i + z i * (1000000000 / z i ^ 2)) :=
          add_le_add hsum (mul_le_mul_of_nonneg_left
            (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd.2 hz'.le)) ht)
        _ = 1000000000 * subSum m b z + 1000000001 * (T / z i) := by field_simp; ring
        _ ≤ _ := by linarith
    · exact ((integrable_const _).add (hd.1.const_mul _)).const_mul _
  · have he := integral_mono hr (hpaid.add (hd.1.const_mul (T * subSum m b z)))
      (fun r => hg r)
    simp only [Pi.add_apply] at he
    rw [integral_add hpaid (hd.1.const_mul _), integral_const_mul] at he
    refine he.trans ?_
    calc
      _ ≤ 1000000000 * subSum m b z + T * subSum m b z * (1000000000 / z i ^ 2) :=
         add_le_add hsum (mul_le_mul_of_nonneg_left hd.2 (mul_nonneg ht hx))
      _ = 1000000000 * (1 + T / z i ^ 2) * subSum m b z := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hcap) hx

end

end FrontierRL.Tied432
namespace FrontierRL.Tied432

open MeasureTheory Finset

noncomputable section

-- The draw is uniform over all functions Fin T → Fin K. A repeated label
-- uses fresh rewards on each pull, just as it would without virtual positions.
def riskAt {K T : ℕ} (A : ℕ) (hT : 0 < T) (D : Fin K → Measure ℝ)
    (mu : Fin K → ℝ) (best : ℝ) (d : Draw K T) : ℝ :=
  drawRisk hT (sizeAt K A T) (mu ∘ d) best (streams (D ∘ d))

def expectedRegret {K T : ℕ} (A : ℕ) (hT : 0 < T) (D : Fin K → Measure ℝ)
    (mu : Fin K → ℝ) (best : ℝ) : ℝ :=
  uniformCost (riskAt A hT D mu best)

theorem size_positive {K A T : ℕ} (ha : 0 < A) (hak : A < K) (hT : 0 < T)
    (j : Fin T) : 0 < sizeAt K A T j := by
  have hK : 0 < K := ha.trans hak
  have hp : 0 < fraction K A := by unfold fraction; positivity
  have hlt : fraction K A < 1 := by
    unfold fraction
    apply (div_lt_one (by positivity : 0 < (K : ℝ))).mpr
    exact_mod_cast hak
  have hg : 0 < 1 - fraction K A / 4 := by linarith
  exact mul_pos (Real.sqrt_pos.mpr (mul_pos (by positivity) hp)) (pow_pos hg _)

theorem upper_bound {K A T : ℕ} (ha : 0 < A) (hak : A < K) (hkt : K ≤ T)
    (hT : 0 < T) (D : Fin K → Measure ℝ) [∀ j, IsProbabilityMeasure (D j)]
    (mu : Fin K → ℝ) (best : ℝ) (hm : ∀ j, 0 ≤ mu j) (hb : best ≤ 1)
    (hmax : ∀ j, mu j ≤ best) (hc : (goodSet mu best).card = A)
    (hd : ∀ j, unitTail (D j) (mu j)) :
    expectedRegret A hT D mu best ≤ 1000000001000 * benchmark K A T := by
  let z := sizeAt K A T
  have hz : ∀ j, 0 < z j := size_positive ha hak hT
  have hcond : ∀ (d : Draw K T) (i : Fin T), mu (d i) = best →
      riskAt A hT D mu best d ≤ 1000000001 * (badCost mu best d z + T / z i) ∧
      riskAt A hT D mu best d ≤ 1000000001 * (1 + T / z i ^ 2) * badCost mu best d z := by
    intro d i hi
    let m := mu ∘ d
    let P := streams (D ∘ d)
    letI hD : ∀ j, IsProbabilityMeasure ((D ∘ d) j) := fun j => by
      change IsProbabilityMeasure (D (d j))
      infer_instance
    letI hP : IsProbabilityMeasure P := by unfold P streams; infer_instance
    have hs := streamPotential (D ∘ d) m (fun j => hd (d j))
    have hlo : ∀ j, 0 ≤ m j := fun j => hm (d j)
    have hhi : ∀ j, m j ≤ best := fun j => hmax (d j)
    exact conditionalRisk hT z m best P hz hlo hb hhi i
      (fun j => paidMean P m j (z j) (hz j) (hs j))
      (dangerMean P m i (z i) (hz i) (hs i))
      (fun r => chargeSparse z m best r _ hz hlo hb hhi (choose_legal hT z r) i hi)
      (fun r => chargeDense z m best r _ hz hlo hb hhi (choose_legal hT z r) i hi)
  have trivial : ∀ d : Draw K T, riskAt A hT D mu best d ≤ T := by
    intro d
    letI hD : ∀ j, IsProbabilityMeasure ((D ∘ d) j) := fun j => by
      change IsProbabilityMeasure (D (d j))
      infer_instance
    letI hP : IsProbabilityMeasure (streams (D ∘ d)) := by unfold streams; infer_instance
    exact (regretMean hT z (mu ∘ d) best (streams (D ∘ d)) (fun j => hm (d j)) hb
      (fun j => hmax (d j))).2
  have havg := coverageBound ha hak hkt mu best hc 1000000001 (by norm_num)
    (riskAt A hT D mu best) trivial (fun d i hi => (hcond d i hi).1)
    (fun d i hi => (hcond d i hi).2)
  norm_num only [show (1000 : ℝ) * 1000000001 = 1000000001000 by norm_num] at havg
  exact havg

theorem benchmark_eq {K A T : ℕ} (ha : 0 < A) (hak : A < K) :
    benchmark K A T = ((K : ℝ) - A) / Real.sqrt ((K : ℝ) * A) * Real.sqrt T := by
  have hk : 0 < K := ha.trans hak
  have h : 0 < (K : ℝ) := by positivity
  have u : 0 < (A : ℝ) := by positivity
  unfold benchmark
  rw [Real.sqrt_div (by positivity), Real.sqrt_div u.le, Real.sqrt_mul h.le]
  field_simp
  rw [Real.sq_sqrt h.le]
  ring

end

end FrontierRL.Tied432
namespace FrontierRL.Tied432.Lower

noncomputable section

abbrev History (K : ℕ) := List (Fin K × Bool)
abbrev Strategy (K : ℕ) := History K → Fin K → ℝ

-- The history is written in reverse chronological order. Each row of the
-- strategy is a conditional action distribution, including its randomness.
def valid {K : ℕ} (π : Strategy K) : Prop :=
  ∀ h, (∀ a, 0 ≤ π h a) ∧ (∑ a, π h a) = 1

def legal {K : ℕ} (μ : Fin K → ℝ) : Prop := ∀ a, 0 < μ a ∧ μ a < 1

def null {K : ℕ} : Fin K → ℝ := fun _ => 1/2

def expect {K : ℕ} (π : Strategy K) (μ : Fin K → ℝ) (f : History K → ℝ) :
    ℕ → History K → ℝ
  | 0, h => f h
  | t+1, h => ∑ a, π h a * (μ a * expect π μ f t ((a,true)::h) +
      (1-μ a) * expect π μ f t ((a,false)::h))

def chance {K : ℕ} (π : Strategy K) (μ : Fin K → ℝ) (T : ℕ)
    (f : History K → ℝ) : ℝ := expect π μ f T []

def mark {K : ℕ} (S : Finset (Fin K)) (a : Fin K) : ℝ := if a ∈ S then 1 else 0

def count {K : ℕ} (S : Finset (Fin K)) : History K → ℝ
  | [] => 0
  | (a,_)::h => mark S a + count S h

def factor {K : ℕ} (μ : Fin K → ℝ) (a : Fin K) (b : Bool) : ℝ :=
  if b then 2 * μ a else 2 * (1-μ a)

def likelihood {K : ℕ} (μ : Fin K → ℝ) : History K → ℝ
  | [] => 1
  | (a,b)::h => factor μ a b * likelihood μ h

theorem null_legal {K : ℕ} : legal (@null K) := by
  intro a
  norm_num [null]

theorem mark_range {K : ℕ} (S : Finset (Fin K)) (a : Fin K) :
    0 ≤ mark S a ∧ mark S a ≤ 1 := by
  unfold mark
  split <;> norm_num

theorem count_range {K : ℕ} (S : Finset (Fin K)) (h : History K) :
    0 ≤ count S h ∧ count S h ≤ (h.length : ℝ) := by
  induction h with
  | nil => simp [count]
  | cons ab h ih =>
    rcases ab with ⟨a,b⟩
    simp only [count, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hm := mark_range S a
    constructor <;> linarith [hm.1, hm.2, ih.1, ih.2]

theorem factor_pos {K : ℕ} {μ : Fin K → ℝ} (hv : legal μ) (a : Fin K) (b : Bool) :
    0 < factor μ a b := by
  have h := hv a
  cases b <;> simp [factor] <;> linarith [h.1,h.2]

theorem likelihood_pos {K : ℕ} {μ : Fin K → ℝ} (hv : legal μ) (h : History K) :
    0 < likelihood μ h := by
  induction h with
  | nil => norm_num [likelihood]
  | cons ab h ih =>
    rcases ab with ⟨a,b⟩
    exact mul_pos (factor_pos hv a b) ih

theorem expect_add {K : ℕ} (π : Strategy K) (μ : Fin K → ℝ)
    (f g : History K → ℝ) (t : ℕ) (h : History K) :
    expect π μ (fun u => f u + g u) t h = expect π μ f t h + expect π μ g t h := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih =>
    simp only [expect, ih, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    ring

theorem expect_mul {K : ℕ} (π : Strategy K) (μ : Fin K → ℝ)
    (c : ℝ) (f : History K → ℝ) (t : ℕ) (h : History K) :
    expect π μ (fun u => c * f u) t h = c * expect π μ f t h := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih =>
    simp only [expect, ih, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    ring

theorem expect_const {K : ℕ} {π : Strategy K} (hv : valid π) (μ : Fin K → ℝ)
    (c : ℝ) (t : ℕ) (h : History K) : expect π μ (fun _ => c) t h = c := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih =>
    simp only [expect, ih]
    calc
      (∑ a, π h a * (μ a*c + (1-μ a)*c)) = ∑ a, π h a * c := by
        apply Finset.sum_congr rfl
        intro a ha
        ring
      _ = c := by rw [← Finset.sum_mul, (hv h).2, one_mul]

theorem expect_mono_length {K : ℕ} {π : Strategy K} {μ : Fin K → ℝ}
    (hp : valid π) (hm : legal μ) (f g : History K → ℝ) (t : ℕ) (h : History K)
    (hle : ∀ u, u.length = h.length + t → f u ≤ g u) :
    expect π μ f t h ≤ expect π μ g t h := by
  induction t generalizing h with
  | zero => exact hle h (by simp)
  | succ t ih =>
    simp only [expect]
    apply Finset.sum_le_sum
    intro a ha
    have htrue := ih ((a,true)::h) (fun u hu => hle u (by simp only [List.length_cons] at hu; omega))
    have hfalse := ih ((a,false)::h) (fun u hu => hle u (by simp only [List.length_cons] at hu; omega))
    have hpa := (hp h).1 a
    have hmu := hm a
    exact mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left htrue hmu.1.le)
        (mul_le_mul_of_nonneg_left hfalse (sub_nonneg.mpr hmu.2.le))) hpa

theorem expect_mono {K : ℕ} {π : Strategy K} {μ : Fin K → ℝ}
    (hp : valid π) (hm : legal μ) (f g : History K → ℝ) (t : ℕ) (h : History K)
    (hle : ∀ u, f u ≤ g u) : expect π μ f t h ≤ expect π μ g t h :=
  expect_mono_length hp hm f g t h (fun u _ => hle u)

theorem expect_change {K : ℕ} (π : Strategy K) (μ : Fin K → ℝ)
    (f : History K → ℝ) (t : ℕ) (h : History K) :
    expect π null (fun u => likelihood μ u * f u) t h = likelihood μ h * expect π μ f t h := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih =>
    simp only [expect, ih, likelihood, factor, null, Bool.false_eq_true, if_false, if_true,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    ring

theorem supermartingale {K : ℕ} {π : Strategy K} {μ : Fin K → ℝ}
    (hp : valid π) (hm : legal μ) (f : History K → ℝ)
    (hst : ∀ h a, μ a * f ((a,true)::h) + (1-μ a) * f ((a,false)::h) ≤ f h)
    (t : ℕ) (h : History K) : expect π μ f t h ≤ f h := by
  induction t generalizing h with
  | zero => exact le_rfl
  | succ t ih =>
    simp only [expect]
    calc
      (∑ a, π h a * (μ a * expect π μ f t ((a,true)::h) +
        (1-μ a)*expect π μ f t ((a,false)::h))) ≤ ∑ a, π h a * f h := by
        apply Finset.sum_le_sum
        intro a ha
        have hh := hm a
        apply mul_le_mul_of_nonneg_left _ ((hp h).1 a)
        exact (add_le_add (mul_le_mul_of_nonneg_left (ih _) hh.1.le)
          (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr hh.2.le))).trans (hst h a)
      _ = f h := by rw [← Finset.sum_mul, (hp h).2, one_mul]

end

end FrontierRL.Tied432.Lower
namespace FrontierRL.Tied432.Lower

noncomputable section

def tilt {K : ℕ} (S : Finset (Fin K)) (δ : ℝ) : Fin K → ℝ :=
  fun a => 1/2 + δ * mark S a

def loss {K : ℕ} (μ : Fin K → ℝ) (h : History K) : ℝ :=
  - Real.log (likelihood μ h)

def hellinger {K : ℕ} (μ : Fin K → ℝ) (h : History K) : ℝ :=
  (1 - Real.sqrt (likelihood μ h))^2

theorem tilt_legal {K : ℕ} (S : Finset (Fin K)) {δ : ℝ} (hδ : |δ| ≤ 1/4) :
    legal (tilt S δ) := by
  intro a
  have hd := abs_le.mp hδ
  unfold tilt mark
  split <;> constructor <;> linarith [hd.1,hd.2]

private theorem log_bound (δ : ℝ) (hδ : |δ| ≤ 1/4) :
    - Real.log (1-4*δ^2) ≤ 8*δ^2 := by
  have hd := abs_le.mp hδ
  have hmul : 0 ≤ (1/4+δ)*(1/4-δ) := mul_nonneg (by linarith [hd.1]) (by linarith [hd.2])
  have hs : δ^2 ≤ 1/16 := by nlinarith only [hmul]
  have hp : 0 < 1-4*δ^2 := by linarith
  calc
    - Real.log (1-4*δ^2) = Real.log (1/(1-4*δ^2)) := by rw [one_div, Real.log_inv]
    _ ≤ 1/(1-4*δ^2)-1 := Real.log_le_sub_one_of_pos (by positivity)
    _ ≤ 8*δ^2 := by
      apply sub_le_iff_le_add.mpr
      apply (div_le_iff₀ hp).2
      have hprod : 0 ≤ δ^2 * (1-8*δ^2) := mul_nonneg (sq_nonneg δ) (by linarith)
      nlinarith only [hprod]

private theorem local_loss {K : ℕ} (S : Finset (Fin K)) (δ : ℝ) (hδ : |δ| ≤ 1/4)
    (a : Fin K) :
    (-Real.log (factor (tilt S δ) a true) - Real.log (factor (tilt S δ) a false))/2
      ≤ 4*δ^2*mark S a := by
  by_cases ha : a ∈ S
  · have htrue : factor (tilt S δ) a true = 1+2*δ := by simp [factor, tilt, mark, ha]; ring
    have hfalse : factor (tilt S δ) a false = 1-2*δ := by simp [factor, tilt, mark, ha]; ring
    have h1 : 0 < 1+2*δ := by linarith [(abs_le.mp hδ).1]
    have h2 : 0 < 1-2*δ := by linarith [(abs_le.mp hδ).2]
    rw [htrue, hfalse, show -Real.log (1+2*δ) - Real.log (1-2*δ) =
      -(Real.log (1+2*δ) + Real.log (1-2*δ)) by ring, ← Real.log_mul h1.ne' h2.ne',
      show (1+2*δ)*(1-2*δ)=1-4*δ^2 by ring]
    simp only [mark, if_pos ha, mul_one]
    linarith [log_bound δ hδ]
  · norm_num [factor, tilt, mark, ha]

private theorem loss_cons {K : ℕ} {μ : Fin K → ℝ} (hm : legal μ) (a : Fin K) (b : Bool)
    (h : History K) : loss μ ((a,b)::h) = -Real.log (factor μ a b) + loss μ h := by
  unfold loss
  rw [likelihood, Real.log_mul (factor_pos hm a b).ne' (likelihood_pos hm h).ne']
  ring

theorem entropy_bound {K : ℕ} {π : Strategy K} (hp : valid π) (S : Finset (Fin K))
    (δ : ℝ) (hδ : |δ| ≤ 1/4) (T : ℕ) :
    chance π null T (loss (tilt S δ)) ≤ 4*δ^2 * chance π null T (count S) := by
  let μ := tilt S δ
  have hm : legal μ := tilt_legal S hδ
  let p : History K → ℝ := fun h => loss μ h + (-(4*δ^2))*count S h
  have hstep : ∀ h a, (@null K) a * p ((a,true)::h) +
      (1-(@null K) a)*p ((a,false)::h) ≤ p h := by
    intro h a
    have hl := local_loss S δ hδ a
    change (-Real.log (factor μ a true) - Real.log (factor μ a false))/2 ≤
      4*δ^2*mark S a at hl
    simp only [p, null, loss_cons hm, count]
    linarith
  have hs := supermartingale hp null_legal p hstep T []
  dsimp only [p] at hs
  rw [expect_add, expect_mul] at hs
  simp only [loss, likelihood, Real.log_one, neg_zero, count, mul_zero, add_zero] at hs
  change expect π null (loss μ) T [] ≤ 4*δ^2*expect π null (count S) T []
  linarith

private theorem hellinger_point (x : ℝ) (hx : 0 < x) :
    (1-Real.sqrt x)^2 ≤ x + (-1 + (-Real.log x)) := by
  have hlog := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx)
  have hsq := Real.sq_sqrt hx.le
  have hlogeq : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt hx.le]
    ring
  rw [hlogeq]
  nlinarith only [hlog,hsq]

theorem hellinger_bound {K : ℕ} {π : Strategy K} (hp : valid π) (S : Finset (Fin K))
    (δ : ℝ) (hδ : |δ| ≤ 1/4) (T : ℕ) :
    chance π null T (hellinger (tilt S δ)) ≤ 4*δ^2 * chance π null T (count S) := by
  let μ := tilt S δ
  have hm : legal μ := tilt_legal S hδ
  have hpoint : ∀ h, hellinger μ h ≤ likelihood μ h + (-1 + loss μ h) :=
    fun h => hellinger_point _ (likelihood_pos hm h)
  have he := expect_mono hp null_legal (hellinger μ)
    (fun h => likelihood μ h + (-1 + loss μ h)) T [] hpoint
  rw [expect_add, expect_add, expect_const hp] at he
  have hc := expect_change π μ (fun _ => 1) T []
  simp only [mul_one, likelihood, one_mul] at hc
  rw [expect_const hp] at hc
  rw [hc] at he
  have he' : chance π null T (hellinger μ) ≤ chance π null T (loss μ) := by
    unfold chance
    linarith
  exact he'.trans (entropy_bound hp S δ hδ T)

private theorem transfer_point {K : ℕ} {μ : Fin K → ℝ} (hm : legal μ)
    (C : Finset (Fin K)) (T : ℕ) (h : History K) (hlen : h.length = T) :
    count C h ≤ 2*(likelihood μ h * count C h) + 2*(T : ℝ)*hellinger μ h := by
  have hc := count_range C h
  rw [hlen] at hc
  have hs := Real.sq_sqrt (likelihood_pos hm h).le
  have hbase : 1 ≤ 2*likelihood μ h + 2*hellinger μ h := by
    unfold hellinger
    nlinarith only [hs, sq_nonneg (2*Real.sqrt (likelihood μ h)-1)]
  calc
    count C h = 1*count C h := by ring
    _ ≤ (2*likelihood μ h + 2*hellinger μ h)*count C h :=
      mul_le_mul_of_nonneg_right hbase hc.1
    _ = 2*(likelihood μ h*count C h) + 2*hellinger μ h*count C h := by ring
    _ ≤ 2*(likelihood μ h*count C h) + 2*hellinger μ h*(T : ℝ) :=
      add_le_add_left (mul_le_mul_of_nonneg_left hc.2 (by unfold hellinger; positivity)) _
    _ = 2*(likelihood μ h*count C h) + 2*(T : ℝ)*hellinger μ h := by ring

theorem transfer_count {K : ℕ} {π : Strategy K} (hp : valid π)
    (S C : Finset (Fin K)) (δ : ℝ) (hδ : |δ| ≤ 1/4) (T : ℕ) :
    chance π null T (count C) ≤ 2*chance π (tilt S δ) T (count C)
      + 2*(T : ℝ)*(4*δ^2*chance π null T (count S)) := by
  let μ := tilt S δ
  have hm : legal μ := tilt_legal S hδ
  have h := expect_mono_length hp null_legal (count C)
    (fun h => 2*(likelihood μ h * count C h) + 2*(T : ℝ)*hellinger μ h) T []
    (fun u hu => transfer_point hm C T u (by simpa using hu))
  rw [expect_add, expect_mul, expect_mul, expect_change] at h
  simp only [likelihood, one_mul] at h
  have hb := mul_le_mul_of_nonneg_left (hellinger_bound hp S δ hδ T)
    (show 0 ≤ 2*(T : ℝ) by positivity)
  unfold chance at *
  exact h.trans (add_le_add_left hb _)

end

end FrontierRL.Tied432.Lower

namespace FrontierRL.Tied432.Lower

noncomputable section

private theorem sum_marks {K : ℕ} (S : Finset (Fin K)) :
    (∑ a, mark S a) = (S.card : ℝ) := by
  classical
  unfold mark
  rw [← Finset.sum_filter]
  simp

private def shiftPerm {K : ℕ} [NeZero K] (j : Fin K) : Fin K ≃ Fin K where
  toFun a := a+j
  invFun a := a-j
  left_inv a := add_sub_cancel_right a j
  right_inv a := sub_add_cancel a j

private def shifted {K : ℕ} (S : Finset (Fin K)) (j : Fin K) : Finset (Fin K) :=
  Finset.univ.filter (fun a => a+j ∈ S)

private theorem shifted_mark {K : ℕ} (S : Finset (Fin K)) (j a : Fin K) :
    mark (shifted S j) a = mark S (a+j) := by simp [mark, shifted]

private theorem shifted_card {K : ℕ} [NeZero K] (S : Finset (Fin K)) (j : Fin K) :
    (shifted S j).card = S.card := by
  have hh : (∑ a, mark (shifted S j) a) = ∑ a, mark S a := by
    simp only [shifted_mark]
    exact (shiftPerm j).sum_comp (mark S)
  rw [sum_marks, sum_marks] at hh
  exact_mod_cast hh

private theorem shift_sum_mark {K : ℕ} [NeZero K] (S : Finset (Fin K)) (a : Fin K) :
    (∑ j, mark (shifted S j) a) = (S.card : ℝ) := by
  simp only [shifted_mark, add_comm a]
  rw [show (∑ j, mark S (j+a)) = ∑ j, mark S j from (shiftPerm a).sum_comp (mark S)]
  exact sum_marks S

private theorem shift_sum_count {K : ℕ} [NeZero K] (S : Finset (Fin K)) (h : History K) :
    (∑ j, count (shifted S j) h) = (S.card : ℝ) * (h.length : ℝ) := by
  induction h with
  | nil => simp [count]
  | cons ab h ih =>
    rcases ab with ⟨a,b⟩
    simp only [count, Finset.sum_add_distrib, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [shift_sum_mark, ih]
    ring

private theorem expect_sum {K : ℕ} {π : Strategy K} (hp : valid π) (μ : Fin K → ℝ)
    {ι : Type} (s : Finset ι) (f : ι → History K → ℝ) (t : ℕ) (h : History K) :
    expect π μ (fun u => ∑ j ∈ s, f j u) t h = ∑ j ∈ s, expect π μ (f j) t h := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expect_const hp]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, expect_add, ih]

private theorem shift_sum_chance {K : ℕ} [NeZero K] {π : Strategy K} (hp : valid π)
    (S : Finset (Fin K)) (T : ℕ) :
    (∑ j, chance π null T (count (shifted S j))) = (S.card : ℝ)*(T : ℝ) := by
  unfold chance
  rw [← expect_sum hp]
  have hh : ∀ u : History K, u.length = ([] : History K).length + T →
      (∑ j, count (shifted S j) u) = (S.card : ℝ)*(T : ℝ) := by
    intro u hu
    rw [shift_sum_count, show u.length = T by simpa using hu]
  have hle := expect_mono_length hp null_legal _ (fun _ => (S.card : ℝ)*(T : ℝ)) T []
    (fun u hu => (hh u hu).le)
  have hge := expect_mono_length hp null_legal (fun _ => (S.card : ℝ)*(T : ℝ)) _ T []
    (fun u hu => (hh u hu).ge)
  rw [expect_const hp] at hle hge
  exact le_antisymm hle hge

private theorem base_set {K A : ℕ} (hA : A ≤ K) :
    ∃ S : Finset (Fin K), S.card = A := by
  obtain ⟨S,_,hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin K)))
    (show A ≤ (Finset.univ : Finset (Fin K)).card by simpa using hA)
  exact ⟨S,hS⟩

theorem exists_low {K A : ℕ} [NeZero K] {π : Strategy K} (hp : valid π) (hA : A ≤ K)
    (T : ℕ) : ∃ S : Finset (Fin K), S.card = A ∧
      chance π null T (count S) ≤ (T : ℝ)*((A : ℝ)/K) := by
  obtain ⟨base,hbase⟩ := base_set hA
  have hk : (K : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne K)
  have hh : (∑ j, chance π null T (count (shifted base j))) =
      ∑ _j : Fin K, (T : ℝ)*((A : ℝ)/K) := by
    rw [shift_sum_chance hp, hbase]
    simp
    field_simp
  obtain ⟨j,_,hj⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hh.le
  exact ⟨shifted base j, (shifted_card base j).trans hbase, hj⟩

theorem exists_high {K A : ℕ} [NeZero K] {π : Strategy K} (hp : valid π) (hA : A ≤ K)
    (T : ℕ) : ∃ S : Finset (Fin K), S.card = A ∧
      (T : ℝ)*((A : ℝ)/K) ≤ chance π null T (count S) := by
  obtain ⟨base,hbase⟩ := base_set hA
  have hk : (K : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne K)
  have hh : (∑ j, chance π null T (count (shifted base j))) =
      ∑ _j : Fin K, (T : ℝ)*((A : ℝ)/K) := by
    rw [shift_sum_chance hp, hbase]
    simp
    field_simp
  obtain ⟨j,_,hj⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hh.ge
  exact ⟨shifted base j, (shifted_card base j).trans hbase, hj⟩

private theorem count_complement {K : ℕ} (S : Finset (Fin K)) (h : History K) :
    count S h + count Sᶜ h = (h.length : ℝ) := by
  induction h with
  | nil => simp [count]
  | cons ab h ih =>
    rcases ab with ⟨a,b⟩
    have hm : mark S a + mark Sᶜ a = 1 := by
      by_cases ha : a ∈ S <;> simp [mark, ha]
    simp only [count, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

theorem chance_complement {K : ℕ} {π : Strategy K} {μ : Fin K → ℝ}
    (hp : valid π) (hm : legal μ) (S : Finset (Fin K)) (T : ℕ) :
    chance π μ T (count S) + chance π μ T (count Sᶜ) = (T : ℝ) := by
  unfold chance
  rw [← expect_add]
  have hh : ∀ u : History K, u.length = ([] : History K).length + T →
      count S u + count Sᶜ u = (T : ℝ) := by
    intro u hu
    rw [count_complement, show u.length = T by simpa using hu]
  have hle := expect_mono_length hp hm _ (fun _ => (T : ℝ)) T [] (fun u hu => (hh u hu).le)
  have hge := expect_mono_length hp hm (fun _ => (T : ℝ)) _ T [] (fun u hu => (hh u hu).ge)
  rw [expect_const hp] at hle hge
  exact le_antisymm hle hge

end

end FrontierRL.Tied432.Lower
namespace FrontierRL.Tied432.Lower

noncomputable section

def optimal {K : ℕ} (μ : Fin K → ℝ) (star : ℝ) : Finset (Fin K) :=
  Finset.univ.filter (fun a => μ a = star)

def gapSum {K : ℕ} (μ : Fin K → ℝ) (star : ℝ) : History K → ℝ
  | [] => 0
  | (a,_)::h => star - μ a + gapSum μ star h

def regret {K : ℕ} (π : Strategy K) (μ : Fin K → ℝ) (star : ℝ) (T : ℕ) : ℝ :=
  chance π μ T (gapSum μ star)

private theorem positive_best {K : ℕ} (S : Finset (Fin K)) {δ : ℝ} (hd : 0 < δ) :
    (∀ a, tilt S δ a ≤ 1/2+δ) ∧ optimal (tilt S δ) (1/2+δ) = S := by
  constructor
  · intro a
    by_cases ha : a ∈ S
    · simp [tilt, mark, ha]
    · simp [tilt, mark, ha]; linarith
  · ext a
    by_cases ha : a ∈ S
    · simp [optimal, tilt, mark, ha]
    · simp [optimal, tilt, mark, ha]; linarith

private theorem negative_best {K : ℕ} (S : Finset (Fin K)) {δ : ℝ} (hd : 0 < δ) :
    (∀ a, tilt S (-δ) a ≤ 1/2) ∧ optimal (tilt S (-δ)) (1/2) = Sᶜ := by
  constructor
  · intro a
    by_cases ha : a ∈ S
    · simp [tilt, mark, ha]; linarith
    · simp [tilt, mark, ha]
  · ext a
    by_cases ha : a ∈ S
    · simp [optimal, tilt, mark, ha]; linarith
    · simp [optimal, tilt, mark, ha]

private theorem positive_gap {K : ℕ} (S : Finset (Fin K)) (δ : ℝ) (h : History K) :
    gapSum (tilt S δ) (1/2+δ) h = δ*count Sᶜ h := by
  induction h with
  | nil => simp [gapSum,count]
  | cons ab h ih =>
    rcases ab with ⟨a,b⟩
    rw [gapSum, count, ih]
    by_cases ha : a ∈ S
    · simp [tilt, mark, ha]
    · simp [tilt, mark, ha]; ring

private theorem negative_gap {K : ℕ} (S : Finset (Fin K)) (δ : ℝ) (h : History K) :
    gapSum (tilt S (-δ)) (1/2) h = δ*count S h := by
  induction h with
  | nil => simp [gapSum,count]
  | cons ab h ih =>
    rcases ab with ⟨a,b⟩
    rw [gapSum, count, ih]
    by_cases ha : a ∈ S
    · simp [tilt, mark, ha]; ring
    · simp [tilt, mark, ha]

theorem positive_regret {K : ℕ} (π : Strategy K) (S : Finset (Fin K)) (δ : ℝ) (T : ℕ) :
    regret π (tilt S δ) (1/2+δ) T = δ*chance π (tilt S δ) T (count Sᶜ) := by
  unfold regret chance
  rw [show gapSum (tilt S δ) (1/2+δ) = fun h => δ*count Sᶜ h from funext (positive_gap S δ)]
  exact expect_mul _ _ _ _ _ _

theorem negative_regret {K : ℕ} (π : Strategy K) (S : Finset (Fin K)) (δ : ℝ) (T : ℕ) :
    regret π (tilt S (-δ)) (1/2) T = δ*chance π (tilt S (-δ)) T (count S) := by
  unfold regret chance
  rw [show gapSum (tilt S (-δ)) (1/2) = fun h => δ*count S h from funext (negative_gap S δ)]
  exact expect_mul _ _ _ _ _ _

private theorem sparse_scale {T p : ℝ} (hT : 0 < T) (hP : 0 < p) (hTp : 1 ≤ T*p) :
    let δ := Real.sqrt (T/p)/(16*T)
    0 < δ ∧ |δ| ≤ 1/4 ∧ 4*δ^2*(T*p)=1/64 ∧ δ*(T/8)=Real.sqrt (T/p)/128 := by
  dsimp only
  have hroot : 0 < Real.sqrt (T/p) := Real.sqrt_pos.2 (div_pos hT hP)
  have hsq := Real.sq_sqrt (show 0 ≤ T/p by positivity)
  have hratio : T/p ≤ T^2 := by
    apply (div_le_iff₀ hP).2
    have h := mul_le_mul_of_nonneg_left hTp hT.le
    nlinarith only [h]
  have hsqrt : Real.sqrt (T/p) ≤ T := by
    calc
      Real.sqrt (T/p) ≤ Real.sqrt (T^2) := Real.sqrt_le_sqrt hratio
      _ = T := Real.sqrt_sq hT.le
  have hd : 0 < Real.sqrt (T/p)/(16*T) := by positivity
  refine ⟨hd, ?_, ?_, ?_⟩
  · rw [abs_of_pos hd]
    apply (div_le_iff₀ (by positivity)).2
    linarith
  · rw [div_pow, hsq]
    field_simp
    norm_num
  · field_simp
    norm_num

private theorem dense_scale {T : ℝ} (hT : 0 < T) (hT1 : 1 ≤ T) :
    let δ := Real.sqrt T/(16*T)
    0 < δ ∧ |-δ| ≤ 1/4 ∧ 2*T*(4*(-δ)^2)=1/32 := by
  dsimp only
  have hroot : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
  have hsq := Real.sq_sqrt hT.le
  have hratio : T ≤ T^2 := by nlinarith [mul_nonneg hT.le (sub_nonneg.mpr hT1)]
  have hsqrt : Real.sqrt T ≤ T := (Real.sqrt_le_sqrt hratio).trans_eq (Real.sqrt_sq hT.le)
  have hd : 0 < Real.sqrt T/(16*T) := by positivity
  refine ⟨hd, ?_, ?_⟩
  · rw [abs_neg, abs_of_pos hd]
    apply (div_le_iff₀ (by positivity)).2
    linarith
  · rw [neg_sq, div_pow, hsq]
    field_simp
    norm_num

private theorem sparse_chance {K : ℕ} {π : Strategy K} (hp : valid π) (S : Finset (Fin K))
    (T : ℕ) {p : ℝ} (hP : 0 < p) (hHalf : p ≤ 1/2) (hT : 0 < (T : ℝ))
    (hpT : 1 ≤ (T : ℝ)*p) (hx : chance π null T (count S) ≤ (T : ℝ)*p) :
    let δ := Real.sqrt ((T : ℝ)/p)/(16*(T : ℝ))
    (1/128 : ℝ)*(1-p)*Real.sqrt ((T : ℝ)/p) ≤ regret π (tilt S δ) (1/2+δ) T := by
  dsimp only
  let δ := Real.sqrt ((T : ℝ)/p)/(16*(T : ℝ))
  change (1/128 : ℝ)*(1-p)*Real.sqrt ((T : ℝ)/p) ≤ regret π (tilt S δ) (1/2+δ) T
  obtain ⟨hd,habs,henergy,hrate⟩ := sparse_scale hT hP hpT
  change 0 < δ at hd
  change |δ| ≤ 1/4 at habs
  change 4*δ^2*((T : ℝ)*p)=1/64 at henergy
  change δ*((T : ℝ)/8)=Real.sqrt ((T : ℝ)/p)/128 at hrate
  have hb := chance_complement hp null_legal S T
  have hbad : (T : ℝ)/2 ≤ chance π null T (count Sᶜ) := by
    have hhalf := mul_le_mul_of_nonneg_left hHalf hT.le
    linarith
  have hh : 4*δ^2*chance π null T (count S) ≤ 1/64 := by
    calc
      _ ≤ 4*δ^2*((T : ℝ)*p) := mul_le_mul_of_nonneg_left hx (by positivity)
      _ = _ := henergy
  have ht := transfer_count hp S Sᶜ δ habs T
  have hsmall := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*(T : ℝ) by positivity)
  have hy : (T : ℝ)/8 ≤ chance π (tilt S δ) T (count Sᶜ) := by linarith
  have hroot : 0 ≤ Real.sqrt ((T : ℝ)/p) := Real.sqrt_nonneg _
  calc
    _ ≤ (1/128 : ℝ)*Real.sqrt ((T : ℝ)/p) := by
      have h := mul_le_mul_of_nonneg_right (show 1-p ≤ 1 by linarith) hroot
      linarith
    _ = δ*((T : ℝ)/8) := by rw [hrate]; ring
    _ ≤ δ*chance π (tilt S δ) T (count Sᶜ) := mul_le_mul_of_nonneg_left hy hd.le
    _ = _ := (positive_regret π S δ T).symm

private theorem dense_chance {K : ℕ} {π : Strategy K} (hp : valid π) (S : Finset (Fin K))
    (T : ℕ) {p : ℝ} (hP : 1/2 < p) (hP1 : p < 1) (hT : 0 < (T : ℝ))
    (hT1 : 1 ≤ (T : ℝ)) (hx : (T : ℝ)*(1-p) ≤ chance π null T (count S)) :
    let δ := Real.sqrt (T : ℝ)/(16*(T : ℝ))
    (1/128 : ℝ)*(1-p)*Real.sqrt ((T : ℝ)/p) ≤ regret π (tilt S (-δ)) (1/2) T := by
  dsimp only
  let δ := Real.sqrt (T : ℝ)/(16*(T : ℝ))
  change (1/128 : ℝ)*(1-p)*Real.sqrt ((T : ℝ)/p) ≤ regret π (tilt S (-δ)) (1/2) T
  obtain ⟨hd,habs,henergy⟩ := dense_scale hT hT1
  change 0 < δ at hd
  change |-δ| ≤ 1/4 at habs
  change 2*(T : ℝ)*(4*(-δ)^2)=1/32 at henergy
  have ht := transfer_count hp S S (-δ) habs T
  have hrewrite : 2*(T : ℝ)*(4*(-δ)^2*chance π null T (count S)) =
      chance π null T (count S)/32 := by
    calc
      _ = (2*(T : ℝ)*(4*(-δ)^2))*chance π null T (count S) := by ring
      _ = _ := by rw [henergy]; ring
  rw [hrewrite] at ht
  have hnull : 0 ≤ chance π null T (count S) := by
    have hh := expect_mono hp null_legal (fun _ => 0) (count S) T [] (fun u => (count_range S u).1)
    rw [expect_const hp] at hh
    exact hh
  have hy : (T : ℝ)*(1-p)/4 ≤ chance π (tilt S (-δ)) T (count S) := by linarith
  have hp0 : 0 < p := by linarith
  have hr : (T : ℝ)/p ≤ 4*(T : ℝ) := by
    apply (div_le_iff₀ hp0).2
    have hh := mul_nonneg hT.le (show 0 ≤ 4*p-1 by linarith)
    nlinarith only [hh]
  have hsqrt : Real.sqrt ((T : ℝ)/p) ≤ 2*Real.sqrt (T : ℝ) := by
    calc
      _ ≤ Real.sqrt (4*(T : ℝ)) := Real.sqrt_le_sqrt hr
      _ = _ := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
        have hs4 : Real.sqrt (4:ℝ) = 2 := by
          rw [show (4:ℝ)=2^2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [hs4]
  calc
    _ ≤ (1/128 : ℝ)*(1-p)*(2*Real.sqrt (T : ℝ)) :=
      mul_le_mul_of_nonneg_left hsqrt (mul_nonneg (by norm_num) (sub_nonneg.mpr hP1.le))
    _ = δ*((T : ℝ)*(1-p)/4) := by dsimp [δ]; field_simp; ring
    _ ≤ δ*chance π (tilt S (-δ)) T (count S) := mul_le_mul_of_nonneg_left hy hd.le
    _ = _ := (negative_regret π S δ T).symm

theorem lower_bound (K A T : ℕ) (hA : 1 ≤ A) (hAK : A < K) (hKT : K ≤ T)
    (π : Strategy K) (hp : valid π) :
    ∃ (μ : Fin K → ℝ) (star : ℝ), legal μ ∧ (∀ a, μ a ≤ star) ∧
      (optimal μ star).card = A ∧
      (1/128 : ℝ)*benchmark K A T ≤ regret π μ star T := by
  have hKnat : 0 < K := by omega
  letI : NeZero K := ⟨hKnat.ne'⟩
  have hK : 0 < (K : ℝ) := by exact_mod_cast hKnat
  have hT : 0 < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hT1 : 1 ≤ (T : ℝ) := by exact_mod_cast (show 1 ≤ T by omega)
  let p : ℝ := (A : ℝ)/K
  have hA1 : 1 ≤ (A : ℝ) := by exact_mod_cast hA
  have hP : 0 < p := by dsimp [p]; positivity
  have hP1 : p < 1 := (div_lt_one hK).2 (by exact_mod_cast hAK)
  have hpT : 1 ≤ (T : ℝ)*p := by
    calc
      _ ≤ (A : ℝ) := hA1
      _ = (K : ℝ)*p := by dsimp [p]; field_simp
      _ ≤ (T : ℝ)*p := mul_le_mul_of_nonneg_right (by exact_mod_cast hKT) hP.le
  obtain ⟨S,hS,hx⟩ := exists_low hp hAK.le T
  change chance π null T (count S) ≤ (T : ℝ)*p at hx
  by_cases hhalf : p ≤ 1/2
  · let δ := Real.sqrt ((T : ℝ)/p)/(16*(T : ℝ))
    obtain ⟨hd,habs,_,_⟩ := sparse_scale hT hP hpT
    change 0 < δ at hd
    change |δ| ≤ 1/4 at habs
    obtain ⟨hbest,hopt⟩ := positive_best S hd
    refine ⟨tilt S δ, 1/2+δ, tilt_legal S habs,hbest, (by rw [hopt,hS]), ?_⟩
    simpa [benchmark, p, mul_assoc, δ] using sparse_chance hp S T hP hhalf hT hpT hx
  · let δ := Real.sqrt (T : ℝ)/(16*(T : ℝ))
    obtain ⟨hd,habs,_⟩ := dense_scale hT hT1
    change 0 < δ at hd
    change |-δ| ≤ 1/4 at habs
    have hcomp := chance_complement hp null_legal S T
    have hx' : (T : ℝ)*(1-p) ≤ chance π null T (count Sᶜ) := by linarith
    obtain ⟨hbest,hopt⟩ := negative_best Sᶜ hd
    have hcard : (optimal (tilt Sᶜ (-δ)) (1/2)).card = A := by rw [hopt, compl_compl, hS]
    refine ⟨tilt Sᶜ (-δ), 1/2, tilt_legal Sᶜ habs,hbest,hcard, ?_⟩
    simpa [benchmark, p, mul_assoc, δ] using dense_chance hp Sᶜ T (lt_of_not_ge hhalf) hP1 hT hT1 hx'

end

end FrontierRL.Tied432.Lower

namespace FrontierRL.Tied432.Lower

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

def bernoulli (m : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1-m) • Measure.dirac 0 + ENNReal.ofReal m • Measure.dirac 1

theorem bernoulli_mass (m : ℝ) (hm : 0 ≤ m) (hm' : m ≤ 1) :
    bernoulli m Set.univ = 1 := by
  have h := sub_nonneg.mpr hm'
  simp [bernoulli, Measure.add_apply, Measure.smul_apply, ← ENNReal.ofReal_add h hm]

private theorem integrable_atom (f : ℝ → ℝ) (c : ℝ) (x : ℝ) :
    Integrable f (ENNReal.ofReal c • Measure.dirac x) :=
  (integrable_dirac (by simp) : Integrable f (Measure.dirac x)).smul_measure (by simp)

theorem bernoulli_integrable (m : ℝ) (f : ℝ → ℝ) : Integrable f (bernoulli m) := by
  unfold bernoulli
  exact (integrable_atom f (1-m) 0).add_measure (integrable_atom f m 1)

theorem bernoulli_integral (m : ℝ) (hm : 0 ≤ m) (hm' : m ≤ 1) (f : ℝ → ℝ) :
    (∫ x, f x ∂bernoulli m) = (1-m)*f 0 + m*f 1 := by
  unfold bernoulli
  rw [integral_add_measure (integrable_atom f (1-m) 0) (integrable_atom f m 1),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp [ENNReal.toReal_ofReal hm, ENNReal.toReal_ofReal (sub_nonneg.mpr hm'), smul_eq_mul]

theorem bernoulli_mean (m : ℝ) (hm : 0 ≤ m) (hm' : m ≤ 1) :
    (∫ x, x ∂bernoulli m) = m := by
  rw [bernoulli_integral m hm hm']
  ring

theorem bernoulli_support (m : ℝ) : ∀ᵐ x ∂bernoulli m, x ∈ ({0,1} : Set ℝ) := by
  rw [ae_iff, bernoulli, Measure.add_apply, Measure.smul_apply, Measure.smul_apply]
  simp [Measure.dirac_apply, Set.indicator]

theorem bernoulli_unitTail (m : ℝ) (hm : 0 ≤ m) (hm' : m ≤ 1) :
    unitTail (bernoulli m) m := by
  letI : IsProbabilityMeasure (bernoulli m) := ⟨bernoulli_mass m hm hm'⟩
  have hcenter : ∀ᵐ x ∂bernoulli m, x-m ∈ Set.Icc (-1 : ℝ) 1 := by
    filter_upwards [bernoulli_support m] with x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl <;> constructor <;> linarith
  have hmean : (∫ x, x-m ∂bernoulli m) = 0 := by
    rw [bernoulli_integral m hm hm']
    ring
  have hmeas : AEMeasurable (fun x : ℝ => x-m) (bernoulli m) := by fun_prop
  have hmgf := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hmeas hcenter hmean
  intro t
  refine ⟨hmgf.integrable_exp_mul t, ?_⟩
  have h := hmgf.mgf_le t
  norm_num [ProbabilityTheory.mgf] at h
  exact h

theorem bernoulli_law (m : ℝ) (hm : 0 ≤ m) (hm' : m ≤ 1) :
    bernoulli m Set.univ = 1 ∧ (∫ x, x ∂bernoulli m) = m ∧ unitTail (bernoulli m) m :=
  ⟨bernoulli_mass m hm hm', bernoulli_mean m hm hm', bernoulli_unitTail m hm hm'⟩

end

end FrontierRL.Tied432.Lower
namespace FrontierRL.Tied432.Certificate

open MeasureTheory Finset

def adaptivePolicy : Prop :=
  ∀ (T : ℕ) (hT : 0 < T) (z : Fin T → ℝ),
    Measurable (choose hT z) ∧ (∀ r, legal z r (choose hT z r)) ∧
    ∀ (r r' : Tape T) (t : Fin T),
      (∀ j i : Fin T, i.val < spent (choose hT z r) j t → r j i = r' j i) →
      choose hT z r t = choose hT z r' t

theorem checkedPolicy : adaptivePolicy :=
  fun _ hT z => ⟨choose_measurable hT z, choose_legal hT z, choose_nonanticipating hT z⟩

def transfer : Prop :=
  ∀ (K : ℕ) (π : Lower.Strategy K), Lower.valid π →
    ∀ (S C : Finset (Fin K)) (δ : ℝ), |δ| ≤ 1/4 → ∀ T : ℕ,
      Lower.chance π Lower.null T (Lower.count C) ≤
        2 * Lower.chance π (Lower.tilt S δ) T (Lower.count C) +
        2 * (T : ℝ) * (4 * δ^2 * Lower.chance π Lower.null T (Lower.count S))

theorem checkedTransfer : transfer :=
  fun _ _ hp => Lower.transfer_count hp

def bernoulliModels : Prop :=
  ∀ m : ℝ, 0 ≤ m → m ≤ 1 →
    Lower.bernoulli m Set.univ = 1 ∧ (∫ x, x ∂Lower.bernoulli m) = m ∧
    unitTail (Lower.bernoulli m) m ∧ (∀ᵐ x ∂Lower.bernoulli m, x ∈ ({0, 1} : Set ℝ))

theorem checkedBernoulli : bernoulliModels := by
  intro m h h'
  obtain ⟨a, b, c⟩ := Lower.bernoulli_law m h h'
  exact ⟨a, b, c, Lower.bernoulli_support m⟩

def lower : Prop :=
  ∀ K A T : ℕ, 1 ≤ A → A < K → K ≤ T →
    ∀ π : Lower.Strategy K, Lower.valid π →
    ∃ (mu : Fin K → ℝ) (best : ℝ), Lower.legal mu ∧ (∀ j, mu j ≤ best) ∧
      (goodSet mu best).card = A ∧
      (1/128 : ℝ) * benchmark K A T ≤ Lower.regret π mu best T

theorem checkedLower : lower :=
  fun K A T => Lower.lower_bound K A T

def streamBounds : Prop :=
  ∀ (T : ℕ) (D : Fin T → Measure ℝ) [∀ j, IsProbabilityMeasure (D j)]
    (m : Fin T → ℝ), (∀ j, unitTail (D j) (m j)) →
    ∀ (j : Fin T) (z : ℝ), 0 < z →
      (∫ r : Tape T, paid z (m j) (r j) ∂streams D) ≤ 1000000000 * z ∧
      (∫ r : Tape T, danger z (m j) (r j) ∂streams D) ≤ 1000000000 / z ^ 2

theorem checkedStreams : streamBounds := by
  intro T D hD m h j z hz
  letI hP : IsProbabilityMeasure (streams D) := by unfold streams; infer_instance
  have hs := streamPotential D m h j
  exact ⟨(paidMean (streams D) m j z hz hs).2, (dangerMean (streams D) m j z hz hs).2⟩

def comparison : Prop :=
  ∀ (T : ℕ) (z m : Fin T → ℝ) (b : ℝ) (r : Tape T) (a : Fin T → Fin T),
    (∀ j, 0 < z j) → (∀ j, 0 ≤ m j) → b ≤ 1 → (∀ j, m j ≤ b) → legal z r a →
    ∀ i : Fin T, m i = b →
      regret m b a ≤ allPaid z m b r + T * (1 / z i + z i * danger (z i) (m i) (r i)) ∧
      regret m b a ≤ allPaid z m b r + T * subSum m b z * danger (z i) (m i) (r i)

theorem checkedComparison : comparison := by
  intro T z m b r a hz hm hb hmax hl i hi
  exact ⟨chargeSparse z m b r a hz hm hb hmax hl i hi,
    chargeDense z m b r a hz hm hb hmax hl i hi⟩

def coverage : Prop :=
  ∀ (K A T : ℕ), 0 < A → A < K → K ≤ T →
    ∀ (mu : Fin K → ℝ) (b : ℝ), (goodSet mu b).card = A →
    ∀ (C : ℝ), 1 ≤ C → ∀ (f : Draw K T → ℝ), (∀ d, f d ≤ T) →
      (∀ d (i : Fin T), mu (d i) = b →
        f d ≤ C * (badCost mu b d (sizeAt K A T) + T / sizeAt K A T i)) →
      (∀ d (i : Fin T), mu (d i) = b →
        f d ≤ C * (1 + T / (sizeAt K A T i) ^ 2) * badCost mu b d (sizeAt K A T)) →
      uniformCost f ≤ 1000 * C * benchmark K A T

theorem checkedCoverage : coverage :=
  fun _ _ _ ha hak hkt => coverageBound ha hak hkt

def upper : Prop :=
  ∀ K A T : ℕ, 0 < A → A < K → K ≤ T →
    ∀ (hT : 0 < T) (D : Fin K → Measure ℝ) [∀ j, IsProbabilityMeasure (D j)]
      (mu : Fin K → ℝ) (best : ℝ), (∀ j, 0 ≤ mu j) → best ≤ 1 →
      (∀ j, mu j ≤ best) → (goodSet mu best).card = A →
      (∀ j, unitTail (D j) (mu j)) →
      expectedRegret A hT D mu best ≤ 1000000001000 * benchmark K A T

theorem checkedUpper : upper :=
  fun _ _ _ ha hak hkt hT D _ => upper_bound ha hak hkt hT D

def scale : Prop :=
  ∀ K A T : ℕ, 0 < A → A < K →
    benchmark K A T = ((K : ℝ) - A) / Real.sqrt ((K : ℝ) * A) * Real.sqrt T

theorem checkedScale : scale :=
  fun _ _ _ ha hak => benchmark_eq ha hak

-- The upper and lower games use their own canonical randomness:
-- an independent table for the index policy and a binary history tree for the adversary.
def answer : Prop := scale ∧ adaptivePolicy ∧ upper ∧ bernoulliModels ∧ lower

theorem checkedAnswer : answer :=
  ⟨checkedScale, checkedPolicy, checkedUpper, checkedBernoulli, checkedLower⟩

end FrontierRL.Tied432.Certificate

-- Public target comparisons and axiom reports.
example : FrontierRL.Tied432.Certificate.adaptivePolicy := FrontierRL.Tied432.Certificate.checkedPolicy
#print axioms FrontierRL.Tied432.Certificate.checkedPolicy
example : FrontierRL.Tied432.Certificate.transfer := FrontierRL.Tied432.Certificate.checkedTransfer
#print axioms FrontierRL.Tied432.Certificate.checkedTransfer
example : FrontierRL.Tied432.Certificate.bernoulliModels := FrontierRL.Tied432.Certificate.checkedBernoulli
#print axioms FrontierRL.Tied432.Certificate.checkedBernoulli
example : FrontierRL.Tied432.Certificate.lower := FrontierRL.Tied432.Certificate.checkedLower
#print axioms FrontierRL.Tied432.Certificate.checkedLower
example : FrontierRL.Tied432.Certificate.streamBounds := FrontierRL.Tied432.Certificate.checkedStreams
#print axioms FrontierRL.Tied432.Certificate.checkedStreams
example : FrontierRL.Tied432.Certificate.comparison := FrontierRL.Tied432.Certificate.checkedComparison
#print axioms FrontierRL.Tied432.Certificate.checkedComparison
example : FrontierRL.Tied432.Certificate.coverage := FrontierRL.Tied432.Certificate.checkedCoverage
#print axioms FrontierRL.Tied432.Certificate.checkedCoverage
example : FrontierRL.Tied432.Certificate.upper := FrontierRL.Tied432.Certificate.checkedUpper
#print axioms FrontierRL.Tied432.Certificate.checkedUpper
example : FrontierRL.Tied432.Certificate.scale := FrontierRL.Tied432.Certificate.checkedScale
#print axioms FrontierRL.Tied432.Certificate.checkedScale
example : FrontierRL.Tied432.Certificate.answer := FrontierRL.Tied432.Certificate.checkedAnswer
#print axioms FrontierRL.Tied432.Certificate.checkedAnswer

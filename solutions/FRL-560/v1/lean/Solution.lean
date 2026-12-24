import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Kernel.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace FrontierRL.FRL560

noncomputable section

-- ============================================================================
-- Part 1: Core Definitions, Lp Norms, Weak-Variance Duality, Model and Adaptive Protocol
-- ============================================================================

section
open Finset Real MeasureTheory ProbabilityTheory
open scoped ENNReal

-- Section 1: Norm parameter and finite-dimensional lp norms

inductive LpParam where
  | finite (p : ℝ) (hp : 1 ≤ p)
  | infty

def lpNormOn {K : ℕ} (p : LpParam) (S : Finset (Fin K)) (x : Fin K → ℝ) : ℝ :=
  match p with
  | .finite q _ => (∑ k ∈ S, |x k| ^ q) ^ (1 / q)
  | .infty => if h : S.Nonempty then S.sup' h (fun k => |x k|) else 0

def lpNorm {K : ℕ} (p : LpParam) (x : Fin K → ℝ) : ℝ :=
  lpNormOn p Finset.univ x

def dualExp (p : LpParam) : LpParam :=
  match p with
  | .finite q hq =>
      if h : 1 < q then
        .finite (q / (q - 1)) (by
          have hq1 : 0 < q - 1 := sub_pos.mpr h
          rw [one_le_div hq1]
          linarith)
      else .infty
  | .infty => .finite 1 le_rfl

def weakVarExp (p : LpParam) : LpParam :=
  match p with
  | .finite q hq =>
      if h : q < 2 then
        .finite (2 * q / (2 - q)) (by
          have h2 : 0 < 2 - q := sub_pos.mpr h
          rw [one_le_div h2]
          linarith)
      else .infty
  | .infty => .infty

def dualBallOn {K : ℕ} (p : LpParam) (S : Finset (Fin K)) : Set (Fin K → ℝ) :=
  {u | (∀ k, k ∉ S → u k = 0) ∧ lpNormOn (dualExp p) S u ≤ 1}

lemma lpNormOn_nonneg {K : ℕ} (p : LpParam) (S : Finset (Fin K)) (x : Fin K → ℝ) :
    0 ≤ lpNormOn p S x := by
  cases p with
  | finite q hq =>
    dsimp only [lpNormOn]
    exact rpow_nonneg (sum_nonneg fun _ _ => rpow_nonneg (abs_nonneg _) _) _
  | infty =>
    dsimp only [lpNormOn]
    split_ifs with h
    · obtain ⟨k, hk⟩ := h
      exact le_trans (abs_nonneg (x k)) (le_sup' (fun i => |x i|) hk)
    · exact le_rfl

lemma lpNorm_nonneg {K : ℕ} (p : LpParam) (x : Fin K → ℝ) : 0 ≤ lpNorm p x :=
  lpNormOn_nonneg p Finset.univ x

lemma lpNormOn_zero {K : ℕ} (p : LpParam) (S : Finset (Fin K)) :
    lpNormOn p S (fun _ => 0) = 0 := by
  cases p with
  | finite q hq =>
    have hq0 : q ≠ 0 := by linarith
    simp [lpNormOn, zero_rpow hq0, zero_rpow (inv_ne_zero hq0)]
  | infty =>
    dsimp only [lpNormOn]
    split_ifs with h
    · apply le_antisymm
      · exact sup'_le h _ (fun _ _ => by simp)
      · obtain ⟨k, hk⟩ := h
        exact le_trans (by simp) (le_sup' (fun _ => |(0 : ℝ)|) hk)
    · rfl

lemma lpNormOn_neg {K : ℕ} (p : LpParam) (S : Finset (Fin K)) (x : Fin K → ℝ) :
    lpNormOn p S (-x) = lpNormOn p S x := by
  cases p with
  | finite q hq =>
    simp [lpNormOn]
  | infty =>
    dsimp only [lpNormOn]
    split_ifs with h
    · refine sup'_congr h rfl fun k _ => by simp
    · rfl

lemma lpNormOn_sub_comm {K : ℕ} (p : LpParam) (S : Finset (Fin K)) (x y : Fin K → ℝ) :
    lpNormOn p S (x - y) = lpNormOn p S (y - x) := by
  rw [← lpNormOn_neg, neg_sub]

lemma lpNormOn_smul {K : ℕ} (p : LpParam) (S : Finset (Fin K)) (a : ℝ) (x : Fin K → ℝ) :
    lpNormOn p S (fun k => a * x k) = |a| * lpNormOn p S x := by
  cases p with
  | finite q hq =>
    have hq0 : 0 < q := by linarith
    dsimp only [lpNormOn]
    have hsum : ∑ k ∈ S, |a * x k| ^ q = |a| ^ q * ∑ k ∈ S, |x k| ^ q := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [abs_mul, mul_rpow (abs_nonneg a) (abs_nonneg (x k))]
    rw [hsum, mul_rpow (rpow_nonneg (abs_nonneg a) q)
      (sum_nonneg fun _ _ => rpow_nonneg (abs_nonneg _) _),
      ← rpow_mul (abs_nonneg a), mul_one_div_cancel hq0.ne', rpow_one]
  | infty =>
    dsimp only [lpNormOn]
    split_ifs with h
    · apply le_antisymm
      · refine sup'_le h _ fun k hk => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (le_sup' (fun i => |x i|) hk) (abs_nonneg a)
      · rcases eq_or_lt_of_le (abs_nonneg a) with ha | ha
        · rw [← ha, zero_mul]
          obtain ⟨k, hk⟩ := h
          exact le_trans (abs_nonneg _) (le_sup' (fun i => |a * x i|) hk)
        · rw [← le_div_iff₀' ha]
          refine sup'_le h _ fun k hk => ?_
          rw [le_div_iff₀' ha, ← abs_mul]
          exact le_sup' (fun i => |a * x i|) hk
    · simp

lemma lpNormOn_mono_abs {K : ℕ} (p : LpParam) (S : Finset (Fin K)) {x y : Fin K → ℝ}
    (hxy : ∀ k ∈ S, |x k| ≤ |y k|) : lpNormOn p S x ≤ lpNormOn p S y := by
  cases p with
  | finite q hq =>
    have hq0 : 0 ≤ q := by linarith
    dsimp only [lpNormOn]
    refine rpow_le_rpow (sum_nonneg fun _ _ => rpow_nonneg (abs_nonneg _) _) ?_ (by positivity)
    exact sum_le_sum fun k hk => rpow_le_rpow (abs_nonneg _) (hxy k hk) hq0
  | infty =>
    dsimp only [lpNormOn]
    split_ifs with h
    · refine sup'_le h _ fun k hk => le_trans (hxy k hk) (le_sup' (fun i => |y i|) hk)
    · exact le_rfl

lemma abs_le_lpNormOn {K : ℕ} (p : LpParam) {S : Finset (Fin K)} {k : Fin K} (hk : k ∈ S)
    (x : Fin K → ℝ) : |x k| ≤ lpNormOn p S x := by
  cases p with
  | finite q hq =>
    have hq0 : 0 < q := by linarith
    dsimp only [lpNormOn]
    have h1 : |x k| ^ q ≤ ∑ i ∈ S, |x i| ^ q :=
      single_le_sum (f := fun i => |x i| ^ q) (fun i _ => rpow_nonneg (abs_nonneg _) _) hk
    calc |x k| = (|x k| ^ q) ^ (1 / q) := by
          rw [← rpow_mul (abs_nonneg _), mul_one_div_cancel hq0.ne', rpow_one]
      _ ≤ (∑ i ∈ S, |x i| ^ q) ^ (1 / q) :=
          rpow_le_rpow (rpow_nonneg (abs_nonneg _) _) h1 (by positivity)
  | infty =>
    dsimp only [lpNormOn]
    rw [dif_pos ⟨k, hk⟩]
    exact le_sup' (fun i => |x i|) hk

lemma lpNormOn_add_le {K : ℕ} (p : LpParam) (S : Finset (Fin K)) (x y : Fin K → ℝ) :
    lpNormOn p S (x + y) ≤ lpNormOn p S x + lpNormOn p S y := by
  cases p with
  | finite q hq =>
    dsimp only [lpNormOn]
    have h1 := Real.Lp_add_le S (fun k => |x k|) (fun k => |y k|) hq
    have h2 : (∑ k ∈ S, |x k + y k| ^ q) ^ (1 / q) ≤
        (∑ k ∈ S, |(|x k| + |y k|)| ^ q) ^ (1 / q) := by
      refine rpow_le_rpow (sum_nonneg fun _ _ => rpow_nonneg (abs_nonneg _) _) ?_ (by positivity)
      refine sum_le_sum fun k _ => rpow_le_rpow (abs_nonneg _) ?_ (by linarith)
      rw [abs_of_nonneg (add_nonneg (abs_nonneg (x k)) (abs_nonneg (y k)))]
      exact abs_add_le (x k) (y k)
    refine le_trans h2 ?_
    simpa only [abs_abs] using h1
  | infty =>
    dsimp only [lpNormOn]
    split_ifs with h
    · refine sup'_le h _ fun k hk => ?_
      exact le_trans (abs_add_le (x k) (y k))
        (add_le_add (le_sup' (fun i => |x i|) hk) (le_sup' (fun i => |y i|) hk))
    · linarith

lemma lpNormOn_sub_le_add {K : ℕ} (p : LpParam) (S : Finset (Fin K)) (x y z : Fin K → ℝ) :
    lpNormOn p S (x - z) ≤ lpNormOn p S (x - y) + lpNormOn p S (y - z) := by
  have h : x - z = (x - y) + (y - z) := by
    ext k
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  rw [h]
  exact lpNormOn_add_le p S (x - y) (y - z)

lemma lpNorm_sub_le_add {K : ℕ} (p : LpParam) (x y z : Fin K → ℝ) :
    lpNorm p (x - z) ≤ lpNorm p (x - y) + lpNorm p (y - z) :=
  lpNormOn_sub_le_add p Finset.univ x y z

lemma lpNormOn_le_card_rpow_mul_infty {K : ℕ} {q : ℝ} (hq : 1 ≤ q)
    (S : Finset (Fin K)) (x : Fin K → ℝ) :
    lpNormOn (.finite q hq) S x ≤ (S.card : ℝ) ^ (1 / q) * lpNormOn .infty S x := by
  have hq0 : 0 < q := by linarith
  by_cases hS : S.Nonempty
  · dsimp only [lpNormOn]
    rw [dif_pos hS]
    set M := S.sup' hS (fun k => |x k|)
    have hM : 0 ≤ M := by
      obtain ⟨k, hk⟩ := hS
      exact le_trans (abs_nonneg _) (le_sup' (fun i => |x i|) hk)
    have hsum : ∑ k ∈ S, |x k| ^ q ≤ (S.card : ℝ) * M ^ q := by
      calc ∑ k ∈ S, |x k| ^ q
          ≤ ∑ _k ∈ S, M ^ q :=
            sum_le_sum fun k hk => rpow_le_rpow (abs_nonneg _) (le_sup' (fun i => |x i|) hk) hq0.le
        _ = (S.card : ℝ) * M ^ q := by simp [Finset.sum_const, nsmul_eq_mul]
    calc (∑ k ∈ S, |x k| ^ q) ^ (1 / q)
        ≤ ((S.card : ℝ) * M ^ q) ^ (1 / q) :=
          rpow_le_rpow (sum_nonneg fun _ _ => rpow_nonneg (abs_nonneg _) _) hsum (by positivity)
      _ = (S.card : ℝ) ^ (1 / q) * (M ^ q) ^ (1 / q) :=
          mul_rpow (Nat.cast_nonneg _) (rpow_nonneg hM _)
      _ = (S.card : ℝ) ^ (1 / q) * M := by
          rw [← rpow_mul hM, mul_one_div_cancel hq0.ne', rpow_one]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp [lpNormOn, zero_rpow (inv_ne_zero hq0.ne')]

lemma lpNormOn_union_le {K : ℕ} (p : LpParam) (H T : Finset (Fin K)) (x : Fin K → ℝ) :
    lpNormOn p (H ∪ T) x ≤ lpNormOn p H x + lpNormOn p T x := by
  classical
  cases p with
  | finite q hq =>
    have hq0 : 0 < q := by linarith
    dsimp only [lpNormOn]
    have hsum : ∑ k ∈ H ∪ T, |x k| ^ q ≤ (∑ k ∈ H, |x k| ^ q) + (∑ k ∈ T, |x k| ^ q) := by
      rw [← Finset.union_sdiff_self_eq_union (s := H) (t := T),
        Finset.sum_union (disjoint_sdiff_self_right (x := H) (y := T))]
      gcongr
      exact Finset.sdiff_subset
    have hA : 0 ≤ ∑ k ∈ H, |x k| ^ q := sum_nonneg fun _ _ => rpow_nonneg (abs_nonneg _) _
    have hB : 0 ≤ ∑ k ∈ T, |x k| ^ q := sum_nonneg fun _ _ => rpow_nonneg (abs_nonneg _) _
    have hinv : 0 < 1 / q := by positivity
    have hinv1 : 1 / q ≤ 1 := by rw [div_le_one hq0]; exact hq
    calc (∑ k ∈ H ∪ T, |x k| ^ q) ^ (1 / q)
        ≤ ((∑ k ∈ H, |x k| ^ q) + (∑ k ∈ T, |x k| ^ q)) ^ (1 / q) :=
          rpow_le_rpow (sum_nonneg fun _ _ => rpow_nonneg (abs_nonneg _) _) hsum hinv.le
      _ ≤ (∑ k ∈ H, |x k| ^ q) ^ (1 / q) + (∑ k ∈ T, |x k| ^ q) ^ (1 / q) :=
          rpow_add_le_add_rpow hA hB hinv.le hinv1
  | infty =>
    have hHnn := lpNormOn_nonneg .infty H x
    have hTnn := lpNormOn_nonneg .infty T x
    by_cases hHT : (H ∪ T).Nonempty
    · dsimp only [lpNormOn]
      rw [dif_pos hHT]
      refine sup'_le hHT _ fun k hk => ?_
      rcases Finset.mem_union.mp hk with hkH | hkT
      · calc |x k| ≤ lpNormOn .infty H x := abs_le_lpNormOn .infty hkH x
          _ ≤ lpNormOn .infty H x + lpNormOn .infty T x := le_add_of_nonneg_right hTnn
      · calc |x k| ≤ lpNormOn .infty T x := abs_le_lpNormOn .infty hkT x
          _ ≤ lpNormOn .infty H x + lpNormOn .infty T x := le_add_of_nonneg_left hHnn
    · rw [lpNormOn, dif_neg hHT]
      exact add_nonneg hHnn hTnn

lemma lpNormOn_subset_le {K : ℕ} (p : LpParam) {S₁ S₂ : Finset (Fin K)} (hS : S₁ ⊆ S₂)
    (x : Fin K → ℝ) : lpNormOn p S₁ x ≤ lpNormOn p S₂ x := by
  cases p with
  | finite q hq =>
    dsimp only [lpNormOn]
    refine rpow_le_rpow (sum_nonneg fun _ _ => rpow_nonneg (abs_nonneg _) _) ?_ (by positivity)
    exact sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => rpow_nonneg (abs_nonneg _) _
  | infty =>
    by_cases h1 : S₁.Nonempty
    · have h2 : S₂.Nonempty := h1.mono hS
      dsimp only [lpNormOn]
      rw [dif_pos h1, dif_pos h2]
      exact sup'_le h1 _ fun k hk => le_sup' (fun i => |x i|) (hS hk)
    · rw [lpNormOn, dif_neg h1]
      exact lpNormOn_nonneg .infty S₂ x

lemma inner_le_lpNormOn_mul_dual {K : ℕ} (p : LpParam) (S : Finset (Fin K))
    (u x : Fin K → ℝ) :
    ∑ k ∈ S, u k * x k ≤ lpNormOn (dualExp p) S u * lpNormOn p S x := by
  have habs : ∑ k ∈ S, u k * x k ≤ ∑ k ∈ S, |u k| * |x k| :=
    sum_le_sum fun k _ => by rw [← abs_mul]; exact le_abs_self _
  refine le_trans habs ?_
  cases p with
  | infty =>
    dsimp only [dualExp, lpNormOn]
    simp only [rpow_one, div_one]
    by_cases hS : S.Nonempty
    · rw [dif_pos hS]
      calc ∑ k ∈ S, |u k| * |x k|
          ≤ ∑ k ∈ S, |u k| * S.sup' hS (fun i => |x i|) :=
            sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (le_sup' (fun i => |x i|) hk) (abs_nonneg _)
        _ = (∑ k ∈ S, |u k|) * S.sup' hS (fun i => |x i|) := by rw [← sum_mul]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]; simp
  | finite q hq =>
    dsimp only [dualExp]
    by_cases h1 : 1 < q
    · rw [dif_pos h1]
      have hconj : Real.HolderConjugate (q / (q - 1)) q := by
        rw [Real.holderConjugate_iff]
        have hq1 : 0 < q - 1 := sub_pos.mpr h1
        have hq0 : 0 < q := by linarith
        refine ⟨by rw [lt_div_iff₀ hq1]; linarith, ?_⟩
        field_simp
        ring
      simpa [lpNormOn, abs_abs] using Real.inner_le_Lp_mul_Lq S (fun k => |u k|) (fun k => |x k|) hconj
    · rw [dif_neg h1]
      have hq1 : q = 1 := le_antisymm (not_lt.mp h1) hq
      subst hq1
      dsimp only [lpNormOn]
      simp only [rpow_one, div_one]
      by_cases hS : S.Nonempty
      · rw [dif_pos hS]
        calc ∑ k ∈ S, |u k| * |x k|
            ≤ ∑ k ∈ S, S.sup' hS (fun i => |u i|) * |x k| :=
              sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (le_sup' (fun i => |u i|) hk) (abs_nonneg _)
          _ = S.sup' hS (fun i => |u i|) * ∑ k ∈ S, |x k| := by rw [← mul_sum]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hS]; simp

lemma inner_le_lpNormOn_of_mem_dualBall {K : ℕ} {p : LpParam} {S : Finset (Fin K)}
    {u : Fin K → ℝ} (hu : u ∈ dualBallOn p S) (x : Fin K → ℝ) :
    ∑ k ∈ S, u k * x k ≤ lpNormOn p S x := by
  calc ∑ k ∈ S, u k * x k
      ≤ lpNormOn (dualExp p) S u * lpNormOn p S x := inner_le_lpNormOn_mul_dual p S u x
    _ ≤ 1 * lpNormOn p S x := mul_le_mul_of_nonneg_right hu.2 (lpNormOn_nonneg p S x)
    _ = lpNormOn p S x := one_mul _

lemma exists_dual_achiever {K : ℕ} (p : LpParam) (S : Finset (Fin K)) (x : Fin K → ℝ) :
    ∃ u ∈ dualBallOn p S, ∑ k ∈ S, u k * x k = lpNormOn p S x := by
  classical
  by_cases hx : lpNormOn p S x = 0
  · refine ⟨fun _ => 0, ⟨fun _ _ => rfl, ?_⟩, ?_⟩
    · rw [lpNormOn_zero]; exact zero_le_one
    · simp [hx]
  have hxpos : 0 < lpNormOn p S x := lt_of_le_of_ne (lpNormOn_nonneg p S x) (Ne.symm hx)
  cases p with
  | infty =>
    have hS : S.Nonempty := by
      by_contra h
      rw [lpNormOn, dif_neg h] at hx
      exact hx rfl
    obtain ⟨k0, hk0, hmax⟩ := Finset.exists_mem_eq_sup' hS (fun k => |x k|)
    let u : Fin K → ℝ := fun k => if k = k0 then (if 0 ≤ x k0 then 1 else -1) else 0
    refine ⟨u, ⟨fun k hk => ?_, ?_⟩, ?_⟩
    · have hne : k ≠ k0 := fun heq => hk (heq ▸ hk0)
      simp only [u, if_neg hne]
    · dsimp only [dualExp, lpNormOn]
      simp only [rpow_one, div_one]
      have hsum : ∑ k ∈ S, |u k| = |u k0| := by
        refine Finset.sum_eq_single k0 ?_ ?_
        · intro k _ hne; simp [u, hne]
        · intro h; exact absurd hk0 h
      rw [hsum]
      simp only [u, ↓reduceIte]
      split_ifs <;> norm_num
    · have hsum : ∑ k ∈ S, u k * x k = u k0 * x k0 := by
        refine Finset.sum_eq_single k0 ?_ ?_
        · intro k _ hne; simp [u, hne]
        · intro h; exact absurd hk0 h
      rw [hsum, lpNormOn, dif_pos hS, hmax]
      simp only [u, ↓reduceIte]
      split_ifs with hs
      · rw [one_mul, abs_of_nonneg hs]
      · rw [neg_one_mul, abs_of_neg (not_le.mp hs)]
  | finite q hq =>
    by_cases h1 : 1 < q
    · set N := lpNormOn (.finite q hq) S x
      have hN : 0 < N := hxpos
      let u : Fin K → ℝ := fun k =>
        if k ∈ S then (if 0 ≤ x k then 1 else -1) * (|x k| / N) ^ (q - 1) else 0
      have hq1 : 0 < q - 1 := sub_pos.mpr h1
      have hq0 : 0 < q := by linarith
      refine ⟨u, ⟨fun k hk => by simp [u, hk], ?_⟩, ?_⟩
      · dsimp only [dualExp]
        rw [dif_pos h1]
        dsimp only [lpNormOn]
        have hsum : ∑ k ∈ S, |u k| ^ (q / (q - 1)) = 1 := by
          have hterm : ∀ k ∈ S, |u k| ^ (q / (q - 1)) = |x k| ^ q / N ^ q := by
            intro k hk
            have habsu : |u k| = (|x k| / N) ^ (q - 1) := by
              simp only [u, hk, ↓reduceIte, abs_mul]
              have hs : |(if 0 ≤ x k then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
              rw [hs, one_mul, abs_of_nonneg (rpow_nonneg (div_nonneg (abs_nonneg _) hN.le) _)]
            rw [habsu, ← rpow_mul (div_nonneg (abs_nonneg _) hN.le),
              mul_div_cancel₀ q hq1.ne', div_rpow (abs_nonneg _) hN.le]
          rw [sum_congr rfl hterm, ← sum_div]
          have hNq : N ^ q = ∑ k ∈ S, |x k| ^ q := by
            simp only [N, lpNormOn]
            rw [← rpow_mul (sum_nonneg fun _ _ => rpow_nonneg (abs_nonneg _) _),
              one_div_mul_cancel hq0.ne', rpow_one]
          rw [← hNq, div_self (rpow_pos_of_pos hN q).ne']
        rw [hsum, one_rpow]
      · have hterm : ∀ k ∈ S, u k * x k = |x k| ^ q / N ^ (q - 1) := by
          intro k hk
          have hsign : (if 0 ≤ x k then (1 : ℝ) else -1) * x k = |x k| := by
            split_ifs with hs
            · rw [one_mul, abs_of_nonneg hs]
            · rw [neg_one_mul, abs_of_neg (not_le.mp hs)]
          simp only [u, hk, ↓reduceIte]
          calc (if 0 ≤ x k then (1 : ℝ) else -1) * (|x k| / N) ^ (q - 1) * x k
              = ((if 0 ≤ x k then (1 : ℝ) else -1) * x k) * (|x k| / N) ^ (q - 1) := by ring
            _ = |x k| * (|x k| ^ (q - 1) / N ^ (q - 1)) := by
                rw [hsign, div_rpow (abs_nonneg _) hN.le]
            _ = (|x k| * |x k| ^ (q - 1)) / N ^ (q - 1) := by ring
            _ = |x k| ^ q / N ^ (q - 1) := by
                congr 1
                rcases eq_or_lt_of_le (abs_nonneg (x k)) with h0 | h0
                · rw [← h0, zero_mul, zero_rpow hq0.ne']
                · rw [← rpow_one_add' h0.le (by linarith)]
                  ring_nf
        rw [sum_congr rfl hterm, ← sum_div]
        have hNq : ∑ k ∈ S, |x k| ^ q = N ^ q := by
          simp only [N, lpNormOn]
          rw [← rpow_mul (sum_nonneg fun _ _ => rpow_nonneg (abs_nonneg _) _),
            one_div_mul_cancel hq0.ne', rpow_one]
        rw [hNq, ← rpow_sub hN, sub_sub_cancel, rpow_one]
    · have hq1 : q = 1 := le_antisymm (not_lt.mp h1) hq
      subst hq1
      let u : Fin K → ℝ := fun k => if k ∈ S then (if 0 ≤ x k then 1 else -1) else 0
      refine ⟨u, ⟨fun k hk => by simp [u, hk], ?_⟩, ?_⟩
      · dsimp only [dualExp]
        rw [dif_neg (lt_irrefl 1)]
        dsimp only [lpNormOn]
        split_ifs with hS
        · refine sup'_le hS _ fun k hk => ?_
          simp only [u, hk, ↓reduceIte]
          split_ifs <;> norm_num
        · exact zero_le_one
      · dsimp only [lpNormOn]
        simp only [rpow_one, div_one]
        refine sum_congr rfl fun k hk => ?_
        simp only [u, hk, ↓reduceIte]
        split_ifs with hs
        · rw [one_mul, abs_of_nonneg hs]
        · rw [neg_one_mul, abs_of_neg (not_le.mp hs)]

-- Lemma U1: Weak-Variance Norm Identity (upper bound direction used in Lemma U2)
lemma weakVar_le {K : ℕ} (p : LpParam) (S : Finset (Fin K)) {a : Fin K → ℝ}
    {u : Fin K → ℝ} (hu : u ∈ dualBallOn p S) :
    Real.sqrt (∑ k ∈ S, (u k) ^ 2 * (a k) ^ 2) ≤ lpNormOn (weakVarExp p) S a := by
  have hlhs_nn : 0 ≤ lpNormOn (weakVarExp p) S a := lpNormOn_nonneg _ _ _
  rw [Real.sqrt_le_left hlhs_nn]
  cases p with
  | infty =>
    have hu1 : ∑ k ∈ S, |u k| ≤ 1 := by
      have := hu.2
      simpa [dualExp, lpNormOn] using this
    by_cases hS : S.Nonempty
    · dsimp only [weakVarExp, lpNormOn]
      rw [dif_pos hS]
      set M := S.sup' hS (fun k => |a k|)
      have h2 : ∑ k ∈ S, (u k) ^ 2 ≤ 1 := by
        calc ∑ k ∈ S, (u k) ^ 2 = ∑ k ∈ S, |u k| * |u k| := by
              refine sum_congr rfl fun k _ => by rw [← sq_abs, sq]
          _ ≤ ∑ k ∈ S, |u k| * 1 := by
              refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              exact le_trans (single_le_sum (f := fun i => |u i|) (fun _ _ => abs_nonneg _) hk) hu1
          _ = ∑ k ∈ S, |u k| := by simp
          _ ≤ 1 := hu1
      calc ∑ k ∈ S, (u k) ^ 2 * (a k) ^ 2
          ≤ ∑ k ∈ S, (u k) ^ 2 * M ^ 2 := by
            refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            rw [← sq_abs (a k)]
            exact pow_le_pow_left₀ (abs_nonneg _) (le_sup' (fun i => |a i|) hk) 2
        _ = (∑ k ∈ S, (u k) ^ 2) * M ^ 2 := by rw [← sum_mul]
        _ ≤ 1 * M ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg M)
        _ = M ^ 2 := one_mul _
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      simp [sq_nonneg]
  | finite q hq =>
    by_cases hq2 : q < 2
    · by_cases hq1 : 1 < q
      · have hq1pos : 0 < q - 1 := sub_pos.mpr hq1
        have h2qpos : 0 < 2 - q := sub_pos.mpr hq2
        have hqpos : 0 < q := by linarith
        set r := q / (2 * (q - 1))
        set rstar := q / (2 - q)
        have hconj : Real.HolderConjugate r rstar := by
          rw [Real.holderConjugate_iff]
          refine ⟨by rw [lt_div_iff₀ (by positivity)]; linarith, ?_⟩
          simp only [r, rstar]
          field_simp
          ring
        have hhold := Real.inner_le_Lp_mul_Lq S (fun k => (u k) ^ 2) (fun k => (a k) ^ 2) hconj
        have h1 : (∑ k ∈ S, |(u k) ^ 2| ^ r) ^ (1 / r) ≤ 1 := by
          have hu2 := hu.2
          dsimp only [dualExp] at hu2
          rw [dif_pos hq1] at hu2
          dsimp only [lpNormOn] at hu2
          have hpow : ∀ k ∈ S, |(u k) ^ 2| ^ r = |u k| ^ (q / (q - 1)) := by
            intro k _
            rw [abs_of_nonneg (sq_nonneg (u k)), ← sq_abs,
              ← rpow_natCast |u k| 2, ← rpow_mul (abs_nonneg _)]
            congr 1
            simp only [r, Nat.cast_ofNat]; field_simp
          rw [sum_congr rfl hpow]
          have hle : ∑ k ∈ S, |u k| ^ (q / (q - 1)) ≤ 1 := by
            have hbase : 0 ≤ ∑ k ∈ S, |u k| ^ (q / (q - 1)) :=
              sum_nonneg fun _ _ => rpow_nonneg (abs_nonneg _) _
            calc ∑ k ∈ S, |u k| ^ (q / (q - 1))
                = ((∑ k ∈ S, |u k| ^ (q / (q - 1))) ^ (1 / (q / (q - 1)))) ^ (q / (q - 1)) := by
                  rw [← rpow_mul hbase, one_div_mul_cancel (by positivity), rpow_one]
              _ ≤ 1 ^ (q / (q - 1)) := rpow_le_rpow (rpow_nonneg hbase _) hu2 (by positivity)
              _ = 1 := one_rpow _
          calc (∑ k ∈ S, |u k| ^ (q / (q - 1))) ^ (1 / r)
              ≤ 1 ^ (1 / r) := rpow_le_rpow
                (sum_nonneg fun _ _ => rpow_nonneg (abs_nonneg _) _) hle (by positivity)
            _ = 1 := one_rpow _
        have h2 : (∑ k ∈ S, |(a k) ^ 2| ^ rstar) ^ (1 / rstar) =
            (lpNormOn (weakVarExp (.finite q hq)) S a) ^ 2 := by
          dsimp only [weakVarExp]
          rw [dif_pos hq2]
          dsimp only [lpNormOn]
          have hpow : ∀ k ∈ S, |(a k) ^ 2| ^ rstar = |a k| ^ (2 * q / (2 - q)) := by
            intro k _
            rw [abs_of_nonneg (sq_nonneg (a k)), ← sq_abs,
              ← rpow_natCast |a k| 2, ← rpow_mul (abs_nonneg _)]
            congr 1
            simp only [rstar, Nat.cast_ofNat]; ring
          rw [sum_congr rfl hpow]
          have hbase : 0 ≤ ∑ k ∈ S, |a k| ^ (2 * q / (2 - q)) :=
            sum_nonneg fun _ _ => rpow_nonneg (abs_nonneg _) _
          rw [← rpow_natCast _ 2, ← rpow_mul hbase]
          congr 1
          simp only [rstar, Nat.cast_ofNat]; field_simp
        calc ∑ k ∈ S, (u k) ^ 2 * (a k) ^ 2
            ≤ (∑ k ∈ S, |(u k) ^ 2| ^ r) ^ (1 / r) * (∑ k ∈ S, |(a k) ^ 2| ^ rstar) ^ (1 / rstar) :=
              hhold
          _ ≤ 1 * (lpNormOn (weakVarExp (.finite q hq)) S a) ^ 2 := by
              rw [h2]
              exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
          _ = (lpNormOn (weakVarExp (.finite q hq)) S a) ^ 2 := one_mul _
      · have hq1eq : q = 1 := le_antisymm (not_lt.mp hq1) hq
        subst hq1eq
        have hu1 : ∀ k ∈ S, |u k| ≤ 1 := fun k hk =>
          le_trans (abs_le_lpNormOn (dualExp (.finite 1 le_rfl)) hk u) hu.2
        dsimp only [weakVarExp]
        rw [dif_pos (by norm_num : (1 : ℝ) < 2)]
        dsimp only [lpNormOn]
        have hnorm : (∑ k ∈ S, |a k| ^ (2 * 1 / (2 - 1 : ℝ))) = ∑ k ∈ S, (a k) ^ 2 := by
          refine sum_congr rfl fun k _ => ?_
          norm_num
        rw [hnorm]
        have hbase : 0 ≤ ∑ k ∈ S, (a k) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
        have hsq : ((∑ k ∈ S, (a k) ^ 2) ^ (1 / (2 * 1 / (2 - 1 : ℝ)))) ^ 2 = ∑ k ∈ S, (a k) ^ 2 := by
          rw [← rpow_natCast _ 2, ← rpow_mul hbase]
          norm_num
        rw [hsq]
        refine sum_le_sum fun k hk => ?_
        have husq : (u k) ^ 2 ≤ 1 := by
          rw [← sq_abs]
          nlinarith [hu1 k hk, abs_nonneg (u k)]
        nlinarith [sq_nonneg (a k)]
    · have hqge2 : 2 ≤ q := not_lt.mp hq2
      have hq1 : 1 < q := by linarith
      have hu2 := hu.2
      dsimp only [dualExp] at hu2
      rw [dif_pos hq1] at hu2
      dsimp only [lpNormOn] at hu2
      have hqs_le2 : q / (q - 1) ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      have hqs_pos : 0 < q / (q - 1) := div_pos (by linarith) (by linarith)
      have husum_le1 : ∑ k ∈ S, |u k| ^ (q / (q - 1)) ≤ 1 := by
        have hbase : 0 ≤ ∑ k ∈ S, |u k| ^ (q / (q - 1)) :=
          sum_nonneg fun _ _ => rpow_nonneg (abs_nonneg _) _
        calc ∑ k ∈ S, |u k| ^ (q / (q - 1))
            = ((∑ k ∈ S, |u k| ^ (q / (q - 1))) ^ (1 / (q / (q - 1)))) ^ (q / (q - 1)) := by
              rw [← rpow_mul hbase, one_div_mul_cancel hqs_pos.ne', rpow_one]
          _ ≤ 1 ^ (q / (q - 1)) := rpow_le_rpow (rpow_nonneg hbase _) hu2 hqs_pos.le
          _ = 1 := one_rpow _
      have hu_l2_le1 : ∑ k ∈ S, (u k) ^ 2 ≤ 1 := by
        refine le_trans ?_ husum_le1
        refine sum_le_sum fun k hk => ?_
        have huk_le1 : |u k| ≤ 1 := by
          have h1 := single_le_sum (f := fun i => |u i| ^ (q / (q - 1)))
            (fun _ _ => rpow_nonneg (abs_nonneg _) _) hk
          have h2 : |u k| ^ (q / (q - 1)) ≤ 1 := le_trans h1 husum_le1
          calc |u k| = (|u k| ^ (q / (q - 1))) ^ (1 / (q / (q - 1))) := by
                rw [← rpow_mul (abs_nonneg _), mul_one_div_cancel hqs_pos.ne', rpow_one]
            _ ≤ 1 ^ (1 / (q / (q - 1))) := rpow_le_rpow (rpow_nonneg (abs_nonneg _) _) h2 (by positivity)
            _ = 1 := one_rpow _
        rw [← sq_abs, ← rpow_natCast |u k| 2]
        rcases eq_or_lt_of_le (abs_nonneg (u k)) with h0 | h0
        · rw [← h0, zero_rpow (by norm_num), zero_rpow hqs_pos.ne']
        · exact rpow_le_rpow_of_exponent_ge h0 huk_le1 (by norm_cast)
      dsimp only [weakVarExp]
      rw [dif_neg hq2]
      by_cases hS : S.Nonempty
      · dsimp only [lpNormOn]
        rw [dif_pos hS]
        set M := S.sup' hS (fun k => |a k|)
        calc ∑ k ∈ S, (u k) ^ 2 * (a k) ^ 2
            ≤ ∑ k ∈ S, (u k) ^ 2 * M ^ 2 := by
              refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              rw [← sq_abs (a k)]
              exact pow_le_pow_left₀ (abs_nonneg _) (le_sup' (fun i => |a i|) hk) 2
          _ = (∑ k ∈ S, (u k) ^ 2) * M ^ 2 := by rw [← sum_mul]
          _ ≤ 1 * M ^ 2 := mul_le_mul_of_nonneg_right hu_l2_le1 (sq_nonneg M)
          _ = M ^ 2 := one_mul _
      · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
        simp [sq_nonneg]

lemma continuous_lpNormOn {K : ℕ} (p : LpParam) (S : Finset (Fin K)) :
    Continuous (lpNormOn p S) := by
  cases p with
  | finite q hq =>
    have hq0 : 0 < q := by linarith
    change Continuous (fun x : Fin K → ℝ => (∑ k ∈ S, |x k| ^ q) ^ (1 / q))
    refine Continuous.rpow_const ?_ (fun _ => Or.inr (by positivity))
    refine continuous_finset_sum S fun k _ => ?_
    exact (continuous_abs.comp (continuous_apply k)).rpow_const (fun _ => Or.inr hq0.le)
  | infty =>
    classical
    refine Finset.induction_on S ?_ ?_
    · have heq : lpNormOn (K := K) .infty ∅ = fun _ => 0 := by ext x; simp [lpNormOn]
      rw [heq]; exact continuous_const
    · intro a s _ ih
      by_cases hs : s.Nonempty
      · have heq : lpNormOn (K := K) .infty (insert a s) =
            fun x => max |x a| (lpNormOn .infty s x) := by
          ext x
          simp only [lpNormOn, dif_pos (insert_nonempty a s), dif_pos hs]
          exact Finset.sup'_insert hs (f := fun k => |x k|)
        rw [heq]
        exact (continuous_abs.comp (continuous_apply a)).max ih
      · have hsempty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        subst hsempty
        have heq : lpNormOn (K := K) .infty (insert a ∅) = fun x => |x a| := by
          ext x
          simp [lpNormOn]
        rw [heq]
        exact continuous_abs.comp (continuous_apply a)

lemma measurable_lpNorm {K : ℕ} (p : LpParam) : Measurable (lpNorm p (K := K)) :=
  (continuous_lpNormOn p Finset.univ).measurable

-- Section 2: Cost-variance products, optimal judges, sorting, and minimax functionals

def wVec {K J : ℕ} (hJ : 0 < J) (c : Fin J → ℝ) (σ2 : Fin K → Fin J → ℝ) (k : Fin K) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ (fun j => c j * σ2 k j)

lemma wVec_le {K J : ℕ} (hJ : 0 < J) (c : Fin J → ℝ) (σ2 : Fin K → Fin J → ℝ)
    (k : Fin K) (j : Fin J) : wVec hJ c σ2 k ≤ c j * σ2 k j :=
  Finset.inf'_le (fun i => c i * σ2 k i) (Finset.mem_univ j)

lemma exists_j_achieving_wVec {K J : ℕ} (hJ : 0 < J) (c : Fin J → ℝ) (σ2 : Fin K → Fin J → ℝ)
    (k : Fin K) : ∃ j : Fin J, c j * σ2 k j = wVec hJ c σ2 k := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ)
    ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ (fun j => c j * σ2 k j)
  exact ⟨j, hj.symm⟩

def optJudges {K J : ℕ} (hJ : 0 < J) (c : Fin J → ℝ) (σ2 : Fin K → Fin J → ℝ)
    (k : Fin K) : Finset (Fin J) :=
  by classical exact Finset.univ.filter (fun j => c j * σ2 k j = wVec hJ c σ2 k)

lemma optJudges_nonempty {K J : ℕ} (hJ : 0 < J) (c : Fin J → ℝ) (σ2 : Fin K → Fin J → ℝ)
    (k : Fin K) : (optJudges hJ c σ2 k).Nonempty := by
  classical
  obtain ⟨j, hj⟩ := exists_j_achieving_wVec hJ c σ2 k
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩

def jStar {K J : ℕ} (hJ : 0 < J) (c : Fin J → ℝ) (σ2 : Fin K → Fin J → ℝ)
    (k : Fin K) : Fin J :=
  Classical.choose (Finset.exists_min_image (optJudges hJ c σ2 k) c (optJudges_nonempty hJ c σ2 k))

def cStar {K J : ℕ} (hJ : 0 < J) (c : Fin J → ℝ) (σ2 : Fin K → Fin J → ℝ)
    (k : Fin K) : ℝ :=
  c (jStar hJ c σ2 k)

lemma jStar_mem_optJudges {K J : ℕ} (hJ : 0 < J) (c : Fin J → ℝ) (σ2 : Fin K → Fin J → ℝ)
    (k : Fin K) : jStar hJ c σ2 k ∈ optJudges hJ c σ2 k :=
  (Classical.choose_spec
    (Finset.exists_min_image (optJudges hJ c σ2 k) c (optJudges_nonempty hJ c σ2 k))).1

lemma cStar_mul_sigma2_eq_wVec {K J : ℕ} (hJ : 0 < J) (c : Fin J → ℝ) (σ2 : Fin K → Fin J → ℝ)
    (k : Fin K) : cStar hJ c σ2 k * σ2 k (jStar hJ c σ2 k) = wVec hJ c σ2 k := by
  classical
  have h := jStar_mem_optJudges hJ c σ2 k
  unfold optJudges at h
  exact (Finset.mem_filter.mp h).2

lemma cStar_le_of_eq_wVec {K J : ℕ} (hJ : 0 < J) (c : Fin J → ℝ) (σ2 : Fin K → Fin J → ℝ)
    (k : Fin K) {j : Fin J} (hj : c j * σ2 k j = wVec hJ c σ2 k) :
    cStar hJ c σ2 k ≤ c j := by
  classical
  have hspec := (Classical.choose_spec
    (Finset.exists_min_image (optJudges hJ c σ2 k) c (optJudges_nonempty hJ c σ2 k))).2
  exact hspec j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)

lemma wVec_pos {K J : ℕ} (hJ : 0 < J) {c : Fin J → ℝ} (hc : ∀ j, 0 < c j)
    {σ2 : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ2 k j) (k : Fin K) :
    0 < wVec hJ c σ2 k := by
  rw [← cStar_mul_sigma2_eq_wVec hJ c σ2 k]
  exact mul_pos (hc _) (hσ _ _)

lemma cStar_pos {K J : ℕ} (hJ : 0 < J) {c : Fin J → ℝ} (hc : ∀ j, 0 < c j)
    (σ2 : Fin K → Fin J → ℝ) (k : Fin K) : 0 < cStar hJ c σ2 k :=
  hc _

lemma wVec_le_range_mul_cStar {K J : ℕ} (hJ : 0 < J) {c : Fin J → ℝ} (hc : ∀ j, 0 < c j)
    {R : ℝ} {σ2 : Fin K → Fin J → ℝ} (hσR : ∀ k j, σ2 k j ≤ R ^ 2 / 8) (k : Fin K) :
    wVec hJ c σ2 k ≤ (R ^ 2 / 8) * cStar hJ c σ2 k := by
  rw [← cStar_mul_sigma2_eq_wVec hJ c σ2 k, mul_comm]
  exact mul_le_mul_of_nonneg_right (hσR k (jStar hJ c σ2 k)) (hc _).le

def cMin {J : ℕ} (hJ : 0 < J) (c : Fin J → ℝ) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ c

lemma cMin_le {J : ℕ} (hJ : 0 < J) (c : Fin J → ℝ) (j : Fin J) : cMin hJ c ≤ c j :=
  Finset.inf'_le c (Finset.mem_univ j)

lemma cMin_pos {J : ℕ} (hJ : 0 < J) {c : Fin J → ℝ} (hc : ∀ j, 0 < c j) : 0 < cMin hJ c := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ)
    ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ c
  rw [cMin, hj]
  exact hc j

def Tmax {J : ℕ} (hJ : 0 < J) (B : ℝ) (c : Fin J → ℝ) : ℕ :=
  Nat.floor (B / cMin hJ c)

lemma exists_antitone_perm : ∀ {K : ℕ} (w : Fin K → ℝ),
    ∃ perm : Equiv.Perm (Fin K), Antitone (w ∘ perm)
  | 0, _ => ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | K + 1, w => by
      classical
      obtain ⟨k0, _, hk0⟩ := Finset.exists_max_image Finset.univ w
        ⟨0, Finset.mem_univ _⟩
      let sw : Equiv.Perm (Fin (K + 1)) := Equiv.swap 0 k0
      let w' : Fin K → ℝ := fun i => w (sw i.succ)
      obtain ⟨perm', hperm'⟩ := exists_antitone_perm w'
      let liftPerm : Equiv.Perm (Fin (K + 1)) :=
        { toFun := Fin.cases 0 (fun i => (perm' i).succ)
          invFun := Fin.cases 0 (fun i => (perm'.symm i).succ)
          left_inv := fun i => by
            refine Fin.cases ?_ ?_ i
            · rfl
            · intro j; simp
          right_inv := fun i => by
            refine Fin.cases ?_ ?_ i
            · rfl
            · intro j; simp }
      refine ⟨liftPerm.trans sw, ?_⟩
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro _; exact le_rfl
        · intro _
          simp only [Function.comp_apply, Equiv.trans_apply, liftPerm, Equiv.coe_fn_mk,
            Fin.cases_zero, Fin.cases_succ, sw, Equiv.swap_apply_left]
          exact hk0 _ (Finset.mem_univ _)
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro hij
          exact absurd hij (not_le.mpr (Fin.succ_pos i'))
        · intro hij
          simp only [Function.comp_apply, Equiv.trans_apply, liftPerm, Equiv.coe_fn_mk,
            Fin.cases_succ]
          exact hperm' (Fin.succ_le_succ_iff.mp hij)

lemma antitone_comp_perm_eq {K : ℕ} (w : Fin K → ℝ) {perm₁ perm₂ : Equiv.Perm (Fin K)}
    (h1 : Antitone (w ∘ perm₁)) (h2 : Antitone (w ∘ perm₂)) :
    w ∘ perm₁ = w ∘ perm₂ := by
  have hgt_card : ∀ (y : ℝ),
      (Finset.univ.filter (fun k : Fin K => y < w (perm₁ k))).card =
      (Finset.univ.filter (fun k : Fin K => y < w (perm₂ k))).card := by
    intro y
    have h1eq : Finset.univ.filter (fun k : Fin K => y < w (perm₁ k)) =
        (Finset.univ.filter (fun k : Fin K => y < w k)).map perm₁.symm.toEmbedding := by
      ext k
      simp
    have h2eq : Finset.univ.filter (fun k : Fin K => y < w (perm₂ k)) =
        (Finset.univ.filter (fun k : Fin K => y < w k)).map perm₂.symm.toEmbedding := by
      ext k
      simp
    rw [h1eq, h2eq, Finset.card_map, Finset.card_map]
  ext i
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- w (perm₁ i) < w (perm₂ i)
    set y := w (perm₁ i)
    have hsub1 : (Finset.univ.filter (fun k : Fin K => k ≤ i)) ⊆
        Finset.univ.filter (fun k => y < w (perm₂ k)) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact lt_of_lt_of_le hlt (h2 hk)
    have hsub2 : Finset.univ.filter (fun k => y < w (perm₁ k)) ⊆
        Finset.univ.filter (fun k : Fin K => k < i) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      by_contra hge
      exact not_lt.mpr (h1 (not_lt.mp hge)) hk
    have hc1 : i.1 + 1 ≤ (Finset.univ.filter (fun k => y < w (perm₂ k))).card := by
      calc i.1 + 1 = (Finset.univ.filter (fun k : Fin K => k ≤ i)).card := by
            have : Finset.univ.filter (fun k : Fin K => k ≤ i) = Finset.Iic i := by ext; simp
            rw [this, Fin.card_Iic]
        _ ≤ _ := Finset.card_le_card hsub1
    have hc2 : (Finset.univ.filter (fun k => y < w (perm₁ k))).card ≤ i.1 := by
      calc _ ≤ (Finset.univ.filter (fun k : Fin K => k < i)).card := Finset.card_le_card hsub2
        _ = i.1 := by
            have : Finset.univ.filter (fun k : Fin K => k < i) = Finset.Iio i := by ext; simp
            rw [this, Fin.card_Iio]
    have hEq := hgt_card y
    omega
  · -- w (perm₂ i) < w (perm₁ i)
    set y := w (perm₂ i)
    have hsub1 : (Finset.univ.filter (fun k : Fin K => k ≤ i)) ⊆
        Finset.univ.filter (fun k => y < w (perm₁ k)) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact lt_of_lt_of_le hgt (h1 hk)
    have hsub2 : Finset.univ.filter (fun k => y < w (perm₂ k)) ⊆
        Finset.univ.filter (fun k : Fin K => k < i) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      by_contra hge
      exact not_lt.mpr (h2 (not_lt.mp hge)) hk
    have hc1 : i.1 + 1 ≤ (Finset.univ.filter (fun k => y < w (perm₁ k))).card := by
      calc i.1 + 1 = (Finset.univ.filter (fun k : Fin K => k ≤ i)).card := by
            have : Finset.univ.filter (fun k : Fin K => k ≤ i) = Finset.Iic i := by ext; simp
            rw [this, Fin.card_Iic]
        _ ≤ _ := Finset.card_le_card hsub1
    have hc2 : (Finset.univ.filter (fun k => y < w (perm₂ k))).card ≤ i.1 := by
      calc _ ≤ (Finset.univ.filter (fun k : Fin K => k < i)).card := Finset.card_le_card hsub2
        _ = i.1 := by
            have : Finset.univ.filter (fun k : Fin K => k < i) = Finset.Iio i := by ext; simp
            rw [this, Fin.card_Iio]
    have hEq := hgt_card y
    omega

def lam (p : LpParam) (idx : ℕ) : ℝ :=
  match p with
  | .finite q _ => min q (Real.log (Real.exp 1 * ((idx : ℝ) + 1)))
  | .infty => Real.log (Real.exp 1 * ((idx : ℝ) + 1))

lemma one_le_log_exp_mul_succ (idx : ℕ) : 1 ≤ Real.log (Real.exp 1 * ((idx : ℝ) + 1)) := by
  have h1 : (1 : ℝ) ≤ (idx : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) idx]
  rw [Real.log_mul (Real.exp_pos 1).ne' (by linarith), Real.log_exp]
  linarith [Real.log_nonneg h1]

lemma one_le_lam (p : LpParam) (idx : ℕ) : 1 ≤ lam p idx := by
  cases p with
  | finite q hq =>
    exact le_min hq (one_le_log_exp_mul_succ idx)
  | infty =>
    exact one_le_log_exp_mul_succ idx

def headIdx {K : ℕ} (m : ℕ) : Finset (Fin K) :=
  Finset.univ.filter (fun i => i.1 < m)

def tailIdx {K : ℕ} (m : ℕ) : Finset (Fin K) :=
  Finset.univ.filter (fun i => m ≤ i.1)

def E_func {K : ℕ} (p : LpParam) (w : Fin K → ℝ) (perm : Equiv.Perm (Fin K)) : ℝ :=
  match p with
  | .finite q _ =>
      (∑ i : Fin K, (w (perm i) * lam p i.1) ^ (q / (q + 2))) ^ ((q + 2) / (2 * q))
  | .infty =>
      Real.sqrt (∑ i : Fin K, w (perm i) * Real.log (Real.exp 1 * ((i.1 : ℝ) + 1)))

def E_head_inf {K : ℕ} (w : Fin K → ℝ) (perm : Equiv.Perm (Fin K)) (m : ℕ) : ℝ :=
  Real.sqrt (∑ i ∈ headIdx m, w (perm i) * Real.log (Real.exp 1 * ((i.1 : ℝ) + 1)))

def E_head {K : ℕ} (q : ℝ) (w : Fin K → ℝ) (perm : Equiv.Perm (Fin K)) (m : ℕ) : ℝ :=
  (∑ i ∈ headIdx m,
    (w (perm i) * min q (Real.log (Real.exp 1 * ((i.1 : ℝ) + 1)))) ^ (q / (q + 2))) ^ ((q + 2) / (2 * q))

def E_tail {K : ℕ} (q : ℝ) (w : Fin K → ℝ) (perm : Equiv.Perm (Fin K)) (m : ℕ) : ℝ :=
  Real.sqrt q * (∑ i ∈ tailIdx m, (w (perm i)) ^ (q / (q + 2))) ^ ((q + 2) / (2 * q))

def C_func {K : ℕ} (p : LpParam) (w : Fin K → ℝ) : ℝ :=
  match p with
  | .finite q _ =>
      if q ≤ 2 then (∑ k : Fin K, (w k) ^ (q / 2)) ^ (1 / q)
      else Real.sqrt (∑ k : Fin K, w k)
  | .infty => Real.sqrt (∑ k : Fin K, w k)

def Psi {K : ℕ} (p : LpParam) (δ B : ℝ) (w : Fin K → ℝ) (perm : Equiv.Perm (Fin K)) : ℝ :=
  (E_func p w perm + Real.sqrt (Real.log (1 / δ)) * C_func p w) / Real.sqrt B

def LargeBudget {K J : ℕ} (hJ : 0 < J) (p : LpParam) (δ B : ℝ)
    (c : Fin J → ℝ) (σ2 : Fin K → Fin J → ℝ) (perm : Equiv.Perm (Fin K)) : Prop :=
  520 * ∑ i : Fin K, cStar hJ c σ2 (perm i) * (lam p i.1 + Real.log (1 / δ)) ≤ B

lemma E_func_eq_of_antitone {K : ℕ} (p : LpParam) (w : Fin K → ℝ)
    {perm₁ perm₂ : Equiv.Perm (Fin K)} (h1 : Antitone (w ∘ perm₁)) (h2 : Antitone (w ∘ perm₂)) :
    E_func p w perm₁ = E_func p w perm₂ := by
  have heq := antitone_comp_perm_eq w h1 h2
  cases p with
  | finite q hq =>
    dsimp only [E_func]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [show w (perm₁ i) = w (perm₂ i) from congrFun heq i]
  | infty =>
    dsimp only [E_func]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [show w (perm₁ i) = w (perm₂ i) from congrFun heq i]

lemma Psi_eq_of_antitone {K : ℕ} (p : LpParam) (δ B : ℝ) (w : Fin K → ℝ)
    {perm₁ perm₂ : Equiv.Perm (Fin K)} (h1 : Antitone (w ∘ perm₁)) (h2 : Antitone (w ∘ perm₂)) :
    Psi p δ B w perm₁ = Psi p δ B w perm₂ := by
  unfold Psi
  rw [E_func_eq_of_antitone p w h1 h2]

lemma E_func_pos {K : ℕ} (hK : 0 < K) (p : LpParam) {w : Fin K → ℝ} (hw : ∀ k, 0 < w k)
    (perm : Equiv.Perm (Fin K)) : 0 < E_func p w perm := by
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  cases p with
  | finite q hq =>
    dsimp only [E_func]
    refine rpow_pos_of_pos ?_ _
    refine sum_pos (fun i _ => rpow_pos_of_pos
      (mul_pos (hw _) (lt_of_lt_of_le zero_lt_one (one_le_lam _ _))) _) hne
  | infty =>
    dsimp only [E_func]
    refine Real.sqrt_pos.mpr ?_
    refine sum_pos (fun i _ => mul_pos (hw _)
      (lt_of_lt_of_le zero_lt_one (one_le_log_exp_mul_succ _))) hne

lemma C_func_pos {K : ℕ} (hK : 0 < K) (p : LpParam) {w : Fin K → ℝ} (hw : ∀ k, 0 < w k) :
    0 < C_func p w := by
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  cases p with
  | finite q hq =>
    dsimp only [C_func]
    split_ifs
    · exact rpow_pos_of_pos (sum_pos (fun k _ => rpow_pos_of_pos (hw k) _) hne) _
    · exact Real.sqrt_pos.mpr (sum_pos (fun k _ => hw k) hne)
  | infty =>
    exact Real.sqrt_pos.mpr (sum_pos (fun k _ => hw k) hne)

lemma log_inv_delta_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) : 0 < Real.log (1 / δ) := by
  refine Real.log_pos ?_
  rw [one_lt_div hδ0]
  linarith

lemma Psi_pos {K : ℕ} (hK : 0 < K) (p : LpParam) {δ B : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hB : 0 < B) {w : Fin K → ℝ} (hw : ∀ k, 0 < w k) (perm : Equiv.Perm (Fin K)) :
    0 < Psi p δ B w perm := by
  unfold Psi
  have hE := E_func_pos hK p hw perm
  have hC := C_func_pos hK p hw
  have hL := Real.sqrt_pos.mpr (log_inv_delta_pos hδ0 hδ4)
  exact div_pos (add_pos hE (mul_pos hL hC)) (Real.sqrt_pos.mpr hB)

-- Section 3: Model class P(sigma, R), adaptive randomized algorithms, and Q_{p, delta}

structure ModelInstance {K J : ℕ} (σ2 : Fin K → Fin J → ℝ) (R : ℝ) where
  law : Fin K → Fin J → Measure ℝ
  isProb : ∀ k j, IsProbabilityMeasure (law k j)
  support_Icc : ∀ k j, ∀ᵐ x ∂(law k j), x ∈ Set.Icc 0 R
  mean : Fin K → ℝ
  mean_eq : ∀ k j, ∫ x, x ∂(law k j) = mean k
  var_eq : ∀ k j, ∫ x, (x - mean k) ^ 2 ∂(law k j) = σ2 k j

attribute [instance] ModelInstance.isProb

lemma ModelInstance.integrable_id {K J : ℕ} {σ2 : Fin K → Fin J → ℝ} {R : ℝ}
    (P : ModelInstance σ2 R) (k : Fin K) (j : Fin J) :
    Integrable (fun x : ℝ => x) (P.law k j) := by
  refine Integrable.of_bound aestronglyMeasurable_id (max |R| 0) ?_
  filter_upwards [P.support_Icc k j] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
  exact le_trans hx.2 (le_trans (le_abs_self R) (le_max_left _ _))

lemma ModelInstance.mean_mem_Icc {K J : ℕ} {σ2 : Fin K → Fin J → ℝ} {R : ℝ} (hJ : 0 < J)
    (P : ModelInstance σ2 R) (k : Fin K) : P.mean k ∈ Set.Icc 0 R := by
  let j0 : Fin J := ⟨0, hJ⟩
  have h0 : 0 ≤ P.mean k := by
    rw [← P.mean_eq k j0]
    refine integral_nonneg_of_ae ?_
    filter_upwards [P.support_Icc k j0] with x hx using hx.1
  have hR : P.mean k ≤ R := by
    rw [← P.mean_eq k j0]
    calc ∫ x, x ∂(P.law k j0)
        ≤ ∫ _x, R ∂(P.law k j0) := by
          refine integral_mono_ae (P.integrable_id k j0) (integrable_const R) ?_
          filter_upwards [P.support_Icc k j0] with x hx using hx.2
      _ = R := by simp
  exact ⟨h0, hR⟩

inductive QueryAction (K J : ℕ) where
  | stop
  | ask (k : Fin K) (j : Fin J)
  deriving DecidableEq

instance {K J : ℕ} : MeasurableSpace (QueryAction K J) := ⊤

instance {K J : ℕ} : MeasurableSingletonClass (QueryAction K J) := ⟨fun _ => trivial⟩

instance {K J : ℕ} : Countable (QueryAction K J) := by
  let f : QueryAction K J → Option (Fin K × Fin J) := fun
    | .stop => none
    | .ask k j => some (k, j)
  refine Function.Injective.countable (f := f) ?_
  intro a b hab
  cases a <;> cases b <;> simp [f] at hab ⊢
  exact hab

def stepCost {K J : ℕ} (c : Fin J → ℝ) : QueryAction K J → ℝ
  | .stop => 0
  | .ask _ j => c j

def prefixOf {T : ℕ} (t : ℕ) (ht : t ≤ T) (x : Fin T → ℝ) : Fin t → ℝ :=
  fun s => x ⟨s.1, lt_of_lt_of_le s.2 ht⟩

structure AdaptiveAlg (K J : ℕ) (B : ℝ) (c : Fin J → ℝ) (hJ : 0 < J) where
  Ω : Type
  instMeas : MeasurableSpace Ω
  μΩ : Measure Ω
  instProb : IsProbabilityMeasure μΩ
  query : (t : Fin (Tmax hJ B c)) → Ω × (Fin t.1 → ℝ) → QueryAction K J
  query_measurable : ∀ t, @Measurable _ _ (@Prod.instMeasurableSpace _ _ instMeas _) _ (query t)
  budget_le : ∀ (ω : Ω) (x : Fin (Tmax hJ B c) → ℝ),
    (∑ t : Fin (Tmax hJ B c), stepCost c (query t (ω, prefixOf t.1 t.2.le x))) ≤ B
  est : Ω × (Fin (Tmax hJ B c) → ℝ) → (Fin K → ℝ)
  est_measurable : @Measurable _ _ (@Prod.instMeasurableSpace _ _ instMeas _) _ est

attribute [instance] AdaptiveAlg.instMeas AdaptiveAlg.instProb

def oracleKernel {K J : ℕ} {σ2 : Fin K → Fin J → ℝ} {R : ℝ}
    (P : ModelInstance σ2 R) : Kernel (QueryAction K J) ℝ where
  toFun := fun
    | .stop => Measure.dirac 0
    | .ask k j => P.law k j
  measurable' := measurable_of_countable _

instance oracleKernel_isMarkov {K J : ℕ} {σ2 : Fin K → Fin J → ℝ} {R : ℝ}
    (P : ModelInstance σ2 R) : IsMarkovKernel (oracleKernel P) where
  isProbabilityMeasure := fun q => by
    cases q with
    | stop => simp [oracleKernel]; infer_instance
    | ask k j => simp [oracleKernel]; exact P.isProb k j

def stepKernel {K J : ℕ} {B : ℝ} {c : Fin J → ℝ} {hJ : 0 < J} {σ2 : Fin K → Fin J → ℝ} {R : ℝ}
    (P : ModelInstance σ2 R) (A : AdaptiveAlg K J B c hJ) (t : Fin (Tmax hJ B c)) :
    Kernel (A.Ω × (Fin t.1 → ℝ)) ℝ :=
  (oracleKernel P).comap (A.query t) (A.query_measurable t)

instance stepKernel_isMarkov {K J : ℕ} {B : ℝ} {c : Fin J → ℝ} {hJ : 0 < J}
    {σ2 : Fin K → Fin J → ℝ} {R : ℝ} (P : ModelInstance σ2 R) (A : AdaptiveAlg K J B c hJ)
    (t : Fin (Tmax hJ B c)) : IsMarkovKernel (stepKernel P A t) := by
  unfold stepKernel
  infer_instance

lemma measurable_fin_snoc (t : ℕ) :
    Measurable (fun p : (Fin t → ℝ) × ℝ => Fin.snoc (α := fun _ => ℝ) p.1 p.2) := by
  refine measurable_pi_lambda _ fun i => ?_
  refine Fin.lastCases ?_ ?_ i
  · have heq : (fun p : (Fin t → ℝ) × ℝ => Fin.snoc (α := fun _ => ℝ) p.1 p.2 (Fin.last t)) =
        fun p => p.2 := by ext p; exact Fin.snoc_last (α := fun _ => ℝ) p.2 p.1
    rw [heq]
    exact measurable_snd
  · intro j
    have heq : (fun p : (Fin t → ℝ) × ℝ => Fin.snoc (α := fun _ => ℝ) p.1 p.2 j.castSucc) =
        fun p => p.1 j := by ext p; exact Fin.snoc_castSucc (α := fun _ => ℝ) p.2 p.1 j
    rw [heq]
    exact (measurable_pi_apply j).comp measurable_fst

def snocPair {α : Type*} (t : ℕ) (p : (α × (Fin t → ℝ)) × ℝ) : α × (Fin (t + 1) → ℝ) :=
  (p.1.1, Fin.snoc (α := fun _ => ℝ) p.1.2 p.2)

lemma measurable_snocPair {α : Type*} [MeasurableSpace α] (t : ℕ) :
    Measurable (snocPair (α := α) t) :=
  (measurable_fst.comp measurable_fst).prodMk
    ((measurable_fin_snoc t).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

def prefixLaw {K J : ℕ} {B : ℝ} {c : Fin J → ℝ} {hJ : 0 < J} {σ2 : Fin K → Fin J → ℝ} {R : ℝ}
    (P : ModelInstance σ2 R) (A : AdaptiveAlg K J B c hJ) :
    (t : ℕ) → t ≤ Tmax hJ B c → Measure (A.Ω × (Fin t → ℝ))
  | 0, _ => A.μΩ.map (fun ω => (ω, Fin.elim0))
  | t + 1, ht =>
      (prefixLaw P A t (Nat.le_of_succ_le ht) ⊗ₘ stepKernel P A ⟨t, ht⟩).map
        (snocPair t)

instance prefixLaw_isProb {K J : ℕ} {B : ℝ} {c : Fin J → ℝ} {hJ : 0 < J}
    {σ2 : Fin K → Fin J → ℝ} {R : ℝ} (P : ModelInstance σ2 R) (A : AdaptiveAlg K J B c hJ) :
    ∀ (t : ℕ) (ht : t ≤ Tmax hJ B c), IsProbabilityMeasure (prefixLaw P A t ht)
  | 0, _ => by
      unfold prefixLaw
      exact Measure.isProbabilityMeasure_map (measurable_id.prodMk measurable_const).aemeasurable
  | t + 1, ht => by
      unfold prefixLaw
      haveI : IsProbabilityMeasure (prefixLaw P A t (Nat.le_of_succ_le ht)) :=
        prefixLaw_isProb P A t (Nat.le_of_succ_le ht)
      haveI : IsMarkovKernel (stepKernel P A ⟨t, ht⟩) := stepKernel_isMarkov P A ⟨t, ht⟩
      haveI : IsProbabilityMeasure
          (prefixLaw P A t (Nat.le_of_succ_le ht) ⊗ₘ stepKernel P A ⟨t, ht⟩) :=
        ⟨by rw [Measure.compProd_apply_univ, measure_univ]⟩
      exact Measure.isProbabilityMeasure_map (measurable_snocPair t).aemeasurable

def trajLaw {K J : ℕ} {B : ℝ} {c : Fin J → ℝ} {hJ : 0 < J} {σ2 : Fin K → Fin J → ℝ} {R : ℝ}
    (P : ModelInstance σ2 R) (A : AdaptiveAlg K J B c hJ) :
    Measure (A.Ω × (Fin (Tmax hJ B c) → ℝ)) :=
  prefixLaw P A (Tmax hJ B c) le_rfl

instance trajLaw_isProb {K J : ℕ} {B : ℝ} {c : Fin J → ℝ} {hJ : 0 < J}
    {σ2 : Fin K → Fin J → ℝ} {R : ℝ} (P : ModelInstance σ2 R) (A : AdaptiveAlg K J B c hJ) :
    IsProbabilityMeasure (trajLaw P A) :=
  prefixLaw_isProb P A (Tmax hJ B c) le_rfl

def failProb {K J : ℕ} {B : ℝ} {c : Fin J → ℝ} {hJ : 0 < J} {σ2 : Fin K → Fin J → ℝ} {R : ℝ}
    (P : ModelInstance σ2 R) (A : AdaptiveAlg K J B c hJ) (p : LpParam) (r : ℝ) : ℝ :=
  (trajLaw P A {z | r < lpNorm p (A.est z - P.mean)}).toReal

def AchievableRadius {K J : ℕ} (hJ : 0 < J) (R B : ℝ) (c : Fin J → ℝ)
    (σ2 : Fin K → Fin J → ℝ) (p : LpParam) (δ : ℝ) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ A : AdaptiveAlg K J B c hJ,
    ∀ P : ModelInstance σ2 R, failProb P A p r ≤ δ

def Q_minimax {K J : ℕ} (hJ : 0 < J) (R B : ℝ) (c : Fin J → ℝ)
    (σ2 : Fin K → Fin J → ℝ) (p : LpParam) (δ : ℝ) : ℝ :=
  sInf {r : ℝ | AchievableRadius hJ R B c σ2 p δ r}

lemma achievableRadius_trivial {K J : ℕ} (hJ : 0 < J) {R B : ℝ} (hR : 0 < R) (hB : 0 ≤ B)
    (c : Fin J → ℝ) (σ2 : Fin K → Fin J → ℝ) (p : LpParam) {δ : ℝ} (hδ : 0 ≤ δ) :
    AchievableRadius hJ R B c σ2 p δ (lpNorm (K := K) p (fun _ => R)) := by
  refine ⟨lpNorm_nonneg p _, ?_⟩
  let A0 : AdaptiveAlg K J B c hJ :=
    { Ω := Unit
      instMeas := inferInstance
      μΩ := Measure.dirac ()
      instProb := inferInstance
      query := fun _ _ => .stop
      query_measurable := fun _ => measurable_const
      budget_le := fun _ _ => by simp [stepCost, hB]
      est := fun _ _ => 0
      est_measurable := measurable_const }
  refine ⟨A0, fun P => ?_⟩
  have hempty : {z : A0.Ω × (Fin (Tmax hJ B c) → ℝ) |
      lpNorm (K := K) p (fun _ => R) < lpNorm p (A0.est z - P.mean)} = ∅ := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    refine lpNormOn_mono_abs p Finset.univ fun k _ => ?_
    have hm := P.mean_mem_Icc hJ k
    simp only [A0, Pi.sub_apply, zero_sub, abs_neg]
    rw [abs_of_nonneg hm.1, abs_of_nonneg hR.le]
    exact hm.2
  simp [failProb, hempty, hδ]

lemma Q_minimax_le {K J : ℕ} (hJ : 0 < J) {R B : ℝ} {c : Fin J → ℝ}
    {σ2 : Fin K → Fin J → ℝ} {p : LpParam} {δ r : ℝ}
    (hr : AchievableRadius hJ R B c σ2 p δ r) :
    Q_minimax hJ R B c σ2 p δ ≤ r :=
  csInf_le ⟨0, fun _ hx => hx.1⟩ hr

lemma le_Q_minimax {K J : ℕ} (hJ : 0 < J) {R B : ℝ} (hR : 0 < R) (hB : 0 ≤ B)
    {c : Fin J → ℝ} {σ2 : Fin K → Fin J → ℝ} {p : LpParam} {δ r_lo : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ r < r_lo, ∀ A : AdaptiveAlg K J B c hJ,
      ∃ P : ModelInstance σ2 R, δ < failProb P A p r) :
    r_lo ≤ Q_minimax hJ R B c σ2 p δ := by
  refine le_csInf ⟨lpNorm (K := K) p (fun _ => R), achievableRadius_trivial hJ hR hB c σ2 p hδ⟩ ?_
  intro r ⟨_, A, hA⟩
  by_contra hlt
  obtain ⟨P, hP⟩ := h r (not_le.mp hlt) A
  exact not_lt.mpr (hA P) hP

end

-- ============================================================================
-- Part 2A: Analytic Inequalities, Rearrangement Lemma, and Odd Median-of-Means
-- ============================================================================

section
open Finset Real
open scoped ENNReal

-- Section 1: Numerical exponential and logarithm bounds (from exp_bound and sum_le_exp_of_nonneg)

lemma exp_one_gt : (2.718 : ℝ) < Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 7
  have hsum : (∑ k ∈ Finset.range 7, (1 : ℝ) ^ k / (Nat.factorial k : ℝ)) = 1957 / 720 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at h
  linarith

lemma exp_one_lt : Real.exp 1 < 2.7183 := by
  have h := Real.exp_bound (x := (1 : ℝ)) (n := 8) (by norm_num) (by norm_num)
  rw [abs_le] at h
  have h2 := h.2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  linarith

lemma exp_half_gt : (1.6487 : ℝ) < Real.exp (1 / 2) := by
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) 7
  have hsum : (∑ k ∈ Finset.range 7, ((1 / 2 : ℝ) ^ k) / (Nat.factorial k : ℝ)) = 75973 / 46080 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at h
  linarith

lemma exp_half_lt : Real.exp (1 / 2) < 1.6488 := by
  have h := Real.exp_bound (x := (1 / 2 : ℝ)) (n := 7) (by norm_num) (by norm_num)
  rw [abs_le] at h
  have h2 := h.2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  linarith

lemma exp_neg_half_lt : Real.exp (-(1 / 2 : ℝ)) < 0.607 := by
  rw [Real.exp_neg]
  have h1 := exp_half_gt
  rw [inv_lt_iff_one_lt_mul₀ (by linarith)]
  linarith

lemma exp_neg_four_half_lt : Real.exp (-4.5 : ℝ) < 0.0112 := by
  rw [Real.exp_neg]
  have hpow : Real.exp (4.5 : ℝ) = (Real.exp (1 / 2)) ^ (9 : ℕ) := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hgt : (90 : ℝ) < Real.exp (4.5 : ℝ) := by
    rw [hpow]
    calc (90 : ℝ) < (1.6487 : ℝ) ^ (9 : ℕ) := by norm_num
      _ ≤ (Real.exp (1 / 2)) ^ (9 : ℕ) :=
          pow_le_pow_left₀ (by norm_num) exp_half_gt.le 9
  rw [inv_lt_iff_one_lt_mul₀ (by linarith)]
  linarith

lemma log_two_gt : (0.693 : ℝ) < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h := Real.exp_bound (x := (0.693 : ℝ)) (n := 7) (by norm_num) (by norm_num)
  rw [abs_le] at h
  have h2 := h.2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  linarith

lemma log_two_lt : Real.log 2 < 0.6932 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.6932 by norm_num) 7
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma log_four_gt : (1.386 : ℝ) < Real.log 4 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  linarith [log_two_gt]

lemma log_four_lt : Real.log 4 < 1.3864 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  linarith [log_two_lt]

lemma log_sixteen_gt : (2.77 : ℝ) < Real.log 16 := by
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
    norm_num
  linarith [log_two_gt]

lemma log_three_gt : (1.098 : ℝ) < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h := Real.exp_bound (x := (0.549 : ℝ)) (n := 7) (by norm_num) (by norm_num)
  rw [abs_le] at h
  have h2 := h.2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  have hexp : Real.exp (1.098 : ℝ) = (Real.exp 0.549) ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hexp]
  have hpos : 0 ≤ Real.exp 0.549 := (Real.exp_pos _).le
  nlinarith

lemma log_inv_exp_half_sub_one_gt : (0.432 : ℝ) < Real.log (1 / (Real.exp (1 / 2) - 1)) := by
  have hpos : 0 < Real.exp (1 / 2) - 1 := by linarith [exp_half_gt]
  rw [Real.lt_log_iff_exp_lt (one_div_pos.mpr hpos), lt_div_iff₀ hpos]
  have h := Real.exp_bound (x := (0.432 : ℝ)) (n := 6) (by norm_num) (by norm_num)
  rw [abs_le] at h
  have h2 := h.2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  have he2 := exp_half_lt
  nlinarith

-- Section 2: Lemma U3 (Gamma(x+1) <= x^x for x >= 1) and elementary inequalities

lemma gamma_add_one_le_rpow_Icc {x : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ 2) :
    Real.Gamma (x + 1) ≤ x ^ x := by
  have hpos : 0 < x := by linarith
  have hGpos : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by linarith)
  rw [← Real.log_le_log_iff hGpos (rpow_pos_of_pos hpos x), Real.log_rpow hpos]
  -- By convexity of log ∘ Gamma on (0, ∞), log Γ(x + 1) ≤ (x - 1) * log 2
  have hconv := Real.convexOn_log_Gamma
  have ht1 : 0 ≤ 2 - x := by linarith
  have ht2 : 0 ≤ x - 1 := by linarith
  have htsum : (2 - x) + (x - 1) = 1 := by ring
  have hcomb : (2 - x) • (2 : ℝ) + (x - 1) • (3 : ℝ) = x + 1 := by simp; ring
  have hle_conv := hconv.2 (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (3 : ℝ) ∈ Set.Ioi 0 by norm_num) ht1 ht2 htsum
  rw [hcomb] at hle_conv
  have hG2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hG3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  simp only [Function.comp_apply, hG2, hG3, Real.log_one, smul_eq_mul, mul_zero, zero_add] at hle_conv
  -- Now show (x - 1) * log 2 ≤ x * log x on [1, 2]
  have hstep : (x - 1) * Real.log 2 ≤ x * Real.log x := by
    let g : ℝ → ℝ := fun t => t * Real.log t - (t - 1) * Real.log 2
    have hg1 : g 1 = 0 := by simp [g]
    have hmono : MonotoneOn g (Set.Ici 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
      · refine ContinuousOn.sub ?_ ?_
        · exact continuousOn_id.mul (Real.continuousOn_log.mono (fun t ht => by
            have : (1 : ℝ) ≤ t := ht
            exact Set.mem_compl_singleton_iff.mpr (by linarith)))
        · exact (continuousOn_id.sub continuousOn_const).mul continuousOn_const
      · intro t ht
        rw [interior_Ici] at ht
        have htpos : 0 < t := by have : (1 : ℝ) < t := ht; linarith
        exact ((differentiableAt_id.mul (Real.differentiableAt_log htpos.ne')).sub
          ((differentiableAt_id.sub (differentiableAt_const _)).mul
            (differentiableAt_const _))).differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        have ht1' : 1 < t := ht
        have htpos : 0 < t := by linarith
        have hderiv : HasDerivAt g (1 * Real.log t + t * t⁻¹ - 1 * Real.log 2) t := by
          have h1 : HasDerivAt (fun u => u * Real.log u) (1 * Real.log t + t * t⁻¹) t :=
            (hasDerivAt_id t).mul (Real.hasDerivAt_log htpos.ne')
          have h2 : HasDerivAt (fun u => (u - 1) * Real.log 2) (1 * Real.log 2) t := by
            simpa using ((hasDerivAt_id t).sub_const 1).mul_const (Real.log 2)
          exact h1.sub h2
        rw [hderiv.deriv, one_mul, mul_inv_cancel₀ htpos.ne', one_mul]
        have hlogt : 0 ≤ Real.log t := Real.log_nonneg ht1'.le
        linarith [log_two_lt]
    have hg_ge : g 1 ≤ g x := hmono (Set.left_mem_Ici) hx1 hx1
    simp only [g, hg1] at hg_ge
    linarith
  exact le_trans hle_conv hstep

lemma gamma_add_one_le_rpow {x : ℝ} (hx : 1 ≤ x) : Real.Gamma (x + 1) ≤ x ^ x := by
  have haux : ∀ n : ℕ, ∀ y : ℝ, (n : ℝ) + 1 ≤ y → y ≤ (n : ℝ) + 2 → Real.Gamma (y + 1) ≤ y ^ y := by
    intro n
    induction n with
    | zero =>
      intro y hy1 hy2
      push_cast at hy1 hy2
      exact gamma_add_one_le_rpow_Icc (by linarith) (by linarith)
    | succ n ih =>
      intro y hy1 hy2
      have hy_sub1 : (n : ℝ) + 1 ≤ y - 1 := by push_cast at hy1; linarith
      have hy_sub2 : y - 1 ≤ (n : ℝ) + 2 := by push_cast at hy2; linarith
      have hprev := ih (y - 1) hy_sub1 hy_sub2
      have hy1pos : 0 < y - 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hypos : 0 < y := by linarith
      have hrec : Real.Gamma (y + 1) = y * Real.Gamma y := Real.Gamma_add_one hypos.ne'
      rw [hrec, show y = (y - 1) + 1 by ring]
      calc ((y - 1) + 1) * Real.Gamma ((y - 1) + 1)
          ≤ ((y - 1) + 1) * (y - 1) ^ (y - 1) :=
            mul_le_mul_of_nonneg_left hprev (by linarith)
        _ ≤ ((y - 1) + 1) * ((y - 1) + 1) ^ (y - 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (by linarith)
            exact rpow_le_rpow hy1pos.le (by linarith) (by linarith)
        _ = ((y - 1) + 1) ^ ((y - 1) + 1) := by
            rw [← rpow_one_add' (by linarith) (by linarith)]
            ring_nf
  set n := Nat.floor (x - 1)
  have hxn : 0 ≤ x - 1 := sub_nonneg.mpr hx
  have h1 : (n : ℝ) ≤ x - 1 := Nat.floor_le hxn
  have h2 : x - 1 < (n : ℝ) + 1 := Nat.lt_floor_add_one (x - 1)
  exact haux n x (by linarith) (by linarith)

-- Telescoping bound: sum_{i=0}^{m-1} 1/(i+1)^2 <= 2
lemma sum_inv_sq_le_two (m : ℕ) :
    ∑ i ∈ Finset.range m, (1 : ℝ) / ((i : ℝ) + 1) ^ 2 ≤ 2 := by
  have haux : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1) ^ 2 ≤
      if n = 0 then 0 else 2 - 1 / (n : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      cases n with
      | zero => norm_num
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte] at ih ⊢
        have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have hstep : (1 : ℝ) / ((k : ℝ) + 2) ^ 2 ≤ 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := by
          rw [div_sub_div _ _ hk.ne' hk2.ne']
          have hnum : 1 * ((k : ℝ) + 2) - ((k : ℝ) + 1) * 1 = 1 := by ring
          rw [hnum]
          refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
          nlinarith
        push_cast at ih ⊢
        have h2eq : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
        rw [h2eq]
        linarith
  have h := haux m
  split_ifs at h with hm
  · linarith
  · have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have : 0 < 1 / (m : ℝ) := one_div_pos.mpr hmpos
    linarith

-- Elementary log/exp bounds for Lower Bound (Lemmas L1, L2, Props L4, L5, L6, L7)

lemma log_le_half_sub_inv {x : ℝ} (hx : 1 ≤ x) : Real.log x ≤ (x - x⁻¹) / 2 := by
  let f : ℝ → ℝ := fun t => (t - t⁻¹) / 2 - Real.log t
  have hf1 : f 1 = 0 := by simp [f]
  have hmono : MonotoneOn f (Set.Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
    · refine ContinuousOn.sub ?_ ?_
      · exact (continuousOn_id.sub (continuousOn_inv₀.mono (fun t ht => by
          have : (1 : ℝ) ≤ t := ht
          exact Set.mem_compl_singleton_iff.mpr (by linarith)))).div_const 2
      · exact Real.continuousOn_log.mono (fun t ht => by
          have : (1 : ℝ) ≤ t := ht
          exact Set.mem_compl_singleton_iff.mpr (by linarith))
    · intro t ht
      rw [interior_Ici] at ht
      have htpos : 0 < t := by have : (1 : ℝ) < t := ht; linarith
      exact (((differentiableAt_id.sub (differentiableAt_inv htpos.ne')).div_const 2).sub
        (Real.differentiableAt_log htpos.ne')).differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have htpos : 0 < t := by have : (1 : ℝ) < t := ht; linarith
      have hd : HasDerivAt f ((1 - (-(t ^ 2)⁻¹)) / 2 - t⁻¹) t :=
        (((hasDerivAt_id t).sub (hasDerivAt_inv htpos.ne')).div_const 2).sub
          (Real.hasDerivAt_log htpos.ne')
      rw [hd.deriv]
      have heq : (1 - -(t ^ 2)⁻¹) / 2 - t⁻¹ = (t - 1) ^ 2 / (2 * t ^ 2) := by
        field_simp
        ring
      rw [heq]
      positivity
  have hge := hmono Set.left_mem_Ici hx hx
  simp only [f, hf1] at hge
  linarith

lemma log_four_mul_le_three_mul {u : ℝ} (hu : 1 / 2 ≤ u) : Real.log (4 * u) ≤ 3 * u := by
  have hpos : 0 < 4 * u := by linarith
  have hlog : Real.log (4 * u) = Real.log 2 + Real.log (2 * u) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    ring_nf
  have h1 : Real.log (2 * u) ≤ 2 * u - 1 := Real.log_le_sub_one_of_pos (by linarith)
  linarith [log_two_lt]

def klBinary (p q : ℝ) : ℝ :=
  p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))

lemma klBinary_ge_two_mul_sq {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    2 * (p - q) ^ 2 ≤ klBinary p q := by
  let f : ℝ → ℝ := fun t => p * Real.log (p / t) + (1 - p) * Real.log ((1 - p) / (1 - t)) - 2 * (p - t) ^ 2
  have hfp : f p = 0 := by
    simp [f, div_self hp0.ne', div_self (sub_pos.mpr hp1).ne']
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt f ((t - p) * (1 / (t * (1 - t)) - 4)) t := by
    intro t ⟨ht0, ht1⟩
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    have hd1 : HasDerivAt (fun u => p * Real.log (p / u)) (-(p / t)) t := by
      have heq : (fun u => p * Real.log (p / u)) =ᶠ[nhds t]
          (fun u => p * Real.log p - p * Real.log u) := by
        filter_upwards [eventually_gt_nhds ht0] with u hu
        rw [Real.log_div hp0.ne' hu.ne']; ring
      refine HasDerivAt.congr_of_eventuallyEq ?_ heq
      have h0 := (hasDerivAt_const t (p * Real.log p)).sub
        ((Real.hasDerivAt_log ht0.ne').const_mul p)
      convert h0 using 1
      field_simp
      ring
    have hd2 : HasDerivAt (fun u => (1 - p) * Real.log ((1 - p) / (1 - u)))
        ((1 - p) / (1 - t)) t := by
      have heq : (fun u => (1 - p) * Real.log ((1 - p) / (1 - u))) =ᶠ[nhds t]
          (fun u => (1 - p) * Real.log (1 - p) - (1 - p) * Real.log (1 - u)) := by
        filter_upwards [eventually_lt_nhds ht1] with u hu
        rw [Real.log_div (sub_pos.mpr hp1).ne' (sub_pos.mpr hu).ne']; ring
      refine HasDerivAt.congr_of_eventuallyEq ?_ heq
      have hsub : HasDerivAt (fun u => 1 - u) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      have hlog : HasDerivAt (fun u => Real.log (1 - u)) ((-1) / (1 - t)) t :=
        hsub.log h1t.ne'
      have h0 := (hasDerivAt_const t ((1 - p) * Real.log (1 - p))).sub (hlog.const_mul (1 - p))
      convert h0 using 1
      ring
    have hd3 : HasDerivAt (fun u => 2 * (p - u) ^ 2) (-4 * (p - t)) t := by
      have hsub : HasDerivAt (fun u => p - u) (-1) t := by
        simpa using (hasDerivAt_const t p).sub (hasDerivAt_id t)
      have hsq : HasDerivAt (fun u => (p - u) ^ 2) (2 * (p - t) ^ (2 - 1) * (-1)) t :=
        hsub.pow 2
      convert hsq.const_mul 2 using 1
      ring
    convert (hd1.add hd2).sub hd3 using 1
    field_simp
    ring
  have hfactor : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ 1 / (t * (1 - t)) - 4 := by
    intro t ⟨ht0, ht1⟩
    have hprod : 0 < t * (1 - t) := mul_pos ht0 (sub_pos.mpr ht1)
    rw [sub_nonneg, le_div_iff₀ hprod]
    nlinarith [sq_nonneg (t - 1 / 2)]
  rcases le_total p q with hpq | hqp
  · -- q ≥ p: f is monotone on [p, q]
    have hmono : MonotoneOn f (Set.Icc p q) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc p q) ?_ ?_ ?_
      · intro t ht
        exact (hderiv t ⟨lt_of_lt_of_le hp0 ht.1, lt_of_le_of_lt ht.2 hq1⟩).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact (hderiv t ⟨lt_trans hp0 ht.1, lt_trans ht.2 hq1⟩).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht01 : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hp0 ht.1, lt_trans ht.2 hq1⟩
        rw [(hderiv t ht01).deriv]
        exact mul_nonneg (sub_nonneg.mpr ht.1.le) (hfactor t ht01)
    have hle := hmono (Set.left_mem_Icc.mpr hpq) (Set.right_mem_Icc.mpr hpq) hpq
    simp only [f, hfp] at hle
    unfold klBinary
    linarith
  · -- q ≤ p: f is antitone on [q, p]
    have hanti : AntitoneOn f (Set.Icc q p) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc q p) ?_ ?_ ?_
      · intro t ht
        exact (hderiv t ⟨lt_of_lt_of_le hq0 ht.1, lt_of_le_of_lt ht.2 hp1⟩).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact (hderiv t ⟨lt_trans hq0 ht.1, lt_trans ht.2 hp1⟩).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht01 : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hq0 ht.1, lt_trans ht.2 hp1⟩
        rw [(hderiv t ht01).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.2.le) (hfactor t ht01)
    have hle := hanti (Set.left_mem_Icc.mpr hqp) (Set.right_mem_Icc.mpr hqp) hqp
    simp only [f, hfp] at hle
    unfold klBinary
    linarith

lemma klBinary_mono {p0 p1 q0 q1 : ℝ}
    (hp0_lo : q0 ≤ p0) (hp0_hi : p0 < 1) (hq0_pos : 0 < q0)
    (hp1_pos : 0 < p1) (hp1_hi : p1 ≤ q1) (hq1_lt : q1 < 1) (hsep : q1 ≤ q0) :
    klBinary q0 q1 ≤ klBinary p0 p1 := by
  have hp0_pos : 0 < p0 := lt_of_lt_of_le hq0_pos hp0_lo
  have hq0_lt : q0 < 1 := lt_of_le_of_lt hp0_lo hp0_hi
  have hq1_pos : 0 < q1 := lt_of_lt_of_le hp1_pos hp1_hi
  -- Step 1: klBinary q0 q1 ≤ klBinary p0 q1 (increasing in first arg on [q1, 1))
  have hstep1 : klBinary q0 q1 ≤ klBinary p0 q1 := by
    let g : ℝ → ℝ := fun t => klBinary t q1
    have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt g (Real.log (t / q1) - Real.log ((1 - t) / (1 - q1))) t := by
      intro t ⟨ht0, ht1⟩
      have h1t : 0 < 1 - t := sub_pos.mpr ht1
      have h1q : 0 < 1 - q1 := sub_pos.mpr hq1_lt
      have hd1 : HasDerivAt (fun u => u * Real.log (u / q1)) (Real.log (t / q1) + 1) t := by
        have heq : (fun u => u * Real.log (u / q1)) =ᶠ[nhds t]
            (fun u => u * Real.log u - u * Real.log q1) := by
          filter_upwards [eventually_gt_nhds ht0] with u hu
          rw [Real.log_div hu.ne' hq1_pos.ne']; ring
        refine HasDerivAt.congr_of_eventuallyEq ?_ heq
        have h1 := ((hasDerivAt_id t).mul (Real.hasDerivAt_log ht0.ne')).sub
          ((hasDerivAt_id t).mul_const (Real.log q1))
        convert h1 using 1
        simp only [id_eq]
        rw [Real.log_div ht0.ne' hq1_pos.ne', one_mul, mul_inv_cancel₀ ht0.ne']
        ring
      have hd2 : HasDerivAt (fun u => (1 - u) * Real.log ((1 - u) / (1 - q1)))
          (-(Real.log ((1 - t) / (1 - q1)) + 1)) t := by
        have heq : (fun u => (1 - u) * Real.log ((1 - u) / (1 - q1))) =ᶠ[nhds t]
            (fun u => (1 - u) * Real.log (1 - u) - (1 - u) * Real.log (1 - q1)) := by
          filter_upwards [eventually_lt_nhds ht1] with u hu
          rw [Real.log_div (sub_pos.mpr hu).ne' h1q.ne']; ring
        refine HasDerivAt.congr_of_eventuallyEq ?_ heq
        have hsub : HasDerivAt (fun u => 1 - u) (-1) t := by
          simpa using (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
        have h1 := (hsub.mul (hsub.log h1t.ne')).sub (hsub.mul_const (Real.log (1 - q1)))
        convert h1 using 1
        rw [Real.log_div h1t.ne' h1q.ne']
        field_simp
        ring
      convert hd1.add hd2 using 1
      ring
    have hmono : MonotoneOn g (Set.Icc q0 p0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc q0 p0) ?_ ?_ ?_
      · intro t ht
        exact (hderiv t ⟨lt_of_lt_of_le hq0_pos ht.1, lt_of_le_of_lt ht.2 hp0_hi⟩).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact (hderiv t ⟨lt_trans hq0_pos ht.1, lt_trans ht.2 hp0_hi⟩).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht01 : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hq0_pos ht.1, lt_trans ht.2 hp0_hi⟩
        rw [(hderiv t ht01).deriv, sub_nonneg]
        refine Real.log_le_log (div_pos (sub_pos.mpr ht01.2) (sub_pos.mpr hq1_lt)) ?_
        have hqt : q1 ≤ t := le_trans hsep ht.1.le
        rw [div_le_div_iff₀ (sub_pos.mpr hq1_lt) hq1_pos]
        nlinarith
    exact hmono (Set.left_mem_Icc.mpr hp0_lo) (Set.right_mem_Icc.mpr hp0_lo) hp0_lo
  -- Step 2: klBinary p0 q1 ≤ klBinary p0 p1 (decreasing in second arg on (0, p0])
  have hstep2 : klBinary p0 q1 ≤ klBinary p0 p1 := by
    let h : ℝ → ℝ := fun t => klBinary p0 t
    have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt h ((t - p0) / (t * (1 - t))) t := by
      intro t ⟨ht0, ht1⟩
      have h1t : 0 < 1 - t := sub_pos.mpr ht1
      have hd1 : HasDerivAt (fun u => p0 * Real.log (p0 / u)) (-(p0 / t)) t := by
        have heq : (fun u => p0 * Real.log (p0 / u)) =ᶠ[nhds t]
            (fun u => p0 * Real.log p0 - p0 * Real.log u) := by
          filter_upwards [eventually_gt_nhds ht0] with u hu
          rw [Real.log_div hp0_pos.ne' hu.ne']; ring
        refine HasDerivAt.congr_of_eventuallyEq ?_ heq
        have h0 := (hasDerivAt_const t (p0 * Real.log p0)).sub
          ((Real.hasDerivAt_log ht0.ne').const_mul p0)
        convert h0 using 1
        field_simp
        ring
      have hd2 : HasDerivAt (fun u => (1 - p0) * Real.log ((1 - p0) / (1 - u)))
          ((1 - p0) / (1 - t)) t := by
        have heq : (fun u => (1 - p0) * Real.log ((1 - p0) / (1 - u))) =ᶠ[nhds t]
            (fun u => (1 - p0) * Real.log (1 - p0) - (1 - p0) * Real.log (1 - u)) := by
          filter_upwards [eventually_lt_nhds ht1] with u hu
          rw [Real.log_div (sub_pos.mpr hp0_hi).ne' (sub_pos.mpr hu).ne']; ring
        refine HasDerivAt.congr_of_eventuallyEq ?_ heq
        have hsub : HasDerivAt (fun u => 1 - u) (-1) t := by
          simpa using (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
        have h0 := (hasDerivAt_const t ((1 - p0) * Real.log (1 - p0))).sub
          ((hsub.log h1t.ne').const_mul (1 - p0))
        convert h0 using 1
        ring
      convert hd1.add hd2 using 1
      field_simp
      ring
    have hanti : AntitoneOn h (Set.Icc p1 q1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc p1 q1) ?_ ?_ ?_
      · intro t ht
        exact (hderiv t ⟨lt_of_lt_of_le hp1_pos ht.1, lt_of_le_of_lt ht.2 hq1_lt⟩).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact (hderiv t ⟨lt_trans hp1_pos ht.1, lt_trans ht.2 hq1_lt⟩).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht01 : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hp1_pos ht.1, lt_trans ht.2 hq1_lt⟩
        rw [(hderiv t ht01).deriv]
        refine div_nonpos_of_nonpos_of_nonneg ?_ (mul_pos ht01.1 (sub_pos.mpr ht01.2)).le
        have : t ≤ p0 := le_trans ht.2.le (le_trans hsep hp0_lo)
        linarith
    exact hanti (Set.left_mem_Icc.mpr hp1_hi) (Set.right_mem_Icc.mpr hp1_hi) hp1_hi
  exact le_trans hstep1 hstep2

lemma klBinary_one_sub_delta_gt {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    (1 / 3) * Real.log (1 / δ) < klBinary (1 - δ) δ := by
  have h1d : 0 < 1 - δ := by linarith
  have h12d : 1 / 2 ≤ 1 - 2 * δ := by linarith
  have hkl : klBinary (1 - δ) δ = (1 - 2 * δ) * Real.log ((1 - δ) / δ) := by
    unfold klBinary
    rw [show 1 - (1 - δ) = δ by ring, Real.log_div hδ0.ne' h1d.ne',
      Real.log_div h1d.ne' hδ0.ne']
    ring
  rw [hkl]
  have hlog_eq : Real.log ((1 - δ) / δ) = Real.log (1 / δ) + Real.log (1 - δ) := by
    rw [← Real.log_mul (one_div_pos.mpr hδ0).ne' h1d.ne']
    congr 1; ring
  -- Since 1 - δ ≥ 3/4, (1-δ)/δ = (1/δ) * (1-δ), and log((1-δ)/δ) / log(1/δ) ≥ log 3 / log 4 > 2/3
  have hlog34 : (2 / 3 : ℝ) * Real.log (1 / δ) < Real.log ((1 - δ) / δ) := by
    -- Equivalently log(1 - δ) > -(1/3) * log(1/δ)
    -- Since δ ≤ 1/4: 1 - δ ≥ 3/4 and log(1/δ) ≥ log 4
    -- We have log(3/4) = log 3 - log 4 > 1.098 - 1.3864 = -0.2884
    -- while -(1/3) * log 4 < -(1/3) * 1.386 = -0.462
    have h1 : Real.log (3 / 4 : ℝ) ≤ Real.log (1 - δ) :=
      Real.log_le_log (by norm_num) (by linarith)
    have h2 : Real.log (3 / 4 : ℝ) = Real.log 3 - Real.log 4 :=
      Real.log_div (by norm_num) (by norm_num)
    have h3 : Real.log 4 ≤ Real.log (1 / δ) :=
      Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ0]; linarith)
    rw [hlog_eq]
    linarith [log_three_gt, log_four_lt, log_four_gt]
  have hpos_log : 0 < Real.log ((1 - δ) / δ) := by
    refine Real.log_pos ?_
    rw [one_lt_div hδ0]
    linarith
  calc (1 / 3 : ℝ) * Real.log (1 / δ)
      = (1 / 2) * ((2 / 3) * Real.log (1 / δ)) := by ring
    _ < (1 / 2) * Real.log ((1 - δ) / δ) := mul_lt_mul_of_pos_left hlog34 (by norm_num)
    _ ≤ (1 - 2 * δ) * Real.log ((1 - δ) / δ) :=
        mul_le_mul_of_nonneg_right h12d hpos_log.le

-- Log-factorial sum lower bound: m * log m <= sum_{r=0}^{m-1} log(e*(r+1))
lemma mul_log_le_sum_log_exp_mul_succ {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * Real.log (m : ℝ) ≤
      ∑ r ∈ Finset.range m, Real.log (Real.exp 1 * ((r : ℝ) + 1)) := by
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsum : ∑ r ∈ Finset.range m, Real.log (Real.exp 1 * ((r : ℝ) + 1)) =
      (m : ℝ) + Real.log (Nat.factorial m : ℝ) := by
    have hsplit : ∀ r ∈ Finset.range m,
        Real.log (Real.exp 1 * ((r : ℝ) + 1)) = 1 + Real.log ((r : ℝ) + 1) := by
      intro r _
      rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
    rw [sum_congr rfl hsplit, sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    congr 1
    clear hsplit hm hmpos
    induction m with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
      ring
  rw [hsum]
  have hpow := Real.pow_div_factorial_le_exp (m : ℝ) hmpos.le m
  have hlog_le : Real.log ((m : ℝ) ^ m / (Nat.factorial m : ℝ)) ≤ (m : ℝ) := by
    calc Real.log ((m : ℝ) ^ m / (Nat.factorial m : ℝ))
        ≤ Real.log (Real.exp (m : ℝ)) :=
          Real.log_le_log (div_pos (pow_pos hmpos m) (Nat.cast_pos.mpr (Nat.factorial_pos m))) hpow
      _ = (m : ℝ) := Real.log_exp _
  rw [Real.log_div (pow_pos hmpos m).ne' (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)),
    Real.log_pow] at hlog_le
  linarith

-- Rearrangement inequality: antitone w paired with monotone x minimizes sum w_r * x_{perm r}
lemma rearrangement_anti_mono : ∀ {m : ℕ} (w x : Fin m → ℝ),
    Antitone w → Monotone x → ∀ perm : Equiv.Perm (Fin m),
    ∑ r : Fin m, w r * x r ≤ ∑ r : Fin m, w r * x (perm r)
  | 0, _, _, _, _, _ => by simp
  | m + 1, w, x, hw, hx, perm => by
      classical
      let k0 : Fin (m + 1) := perm.symm 0
      -- Step 1: swap k0 and 0 in perm so that the new perm' fixes 0
      let sw : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 k0
      let perm1 : Equiv.Perm (Fin (m + 1)) := sw.trans perm
      have hperm1_0 : perm1 0 = 0 := by
        simp [perm1, sw, k0]
      have hswap_le : ∑ r : Fin (m + 1), w r * x (perm1 r) ≤ ∑ r : Fin (m + 1), w r * x (perm r) := by
        by_cases hk0 : k0 = 0
        · have hsw : sw = Equiv.refl _ := by simp [sw, hk0]
          have : perm1 = perm := by ext r; simp [perm1, hsw]
          rw [this]
        · have hdiff : (∑ r : Fin (m + 1), w r * x (perm r)) -
              (∑ r : Fin (m + 1), w r * x (perm1 r)) =
              (w 0 - w k0) * (x (perm 0) - x 0) := by
            rw [← Finset.sum_sub_distrib]
            have hterm : ∀ r : Fin (m + 1), r ∉ ({0, k0} : Finset (Fin (m + 1))) →
                w r * x (perm r) - w r * x (perm1 r) = 0 := by
              intro r hr
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
              have hswr : sw r = r := Equiv.swap_apply_of_ne_of_ne hr.1 hr.2
              simp [perm1, hswr]
            rw [← Finset.sum_subset (Finset.subset_univ ({0, k0} : Finset (Fin (m + 1))))
              (fun r _ hr => hterm r hr)]
            rw [Finset.sum_pair (Ne.symm hk0)]
            have h1 : perm1 0 = 0 := hperm1_0
            have h2 : perm1 k0 = perm 0 := by simp [perm1, sw]
            have h3 : perm k0 = 0 := by simp [k0]
            rw [h1, h2, h3]
            ring
          have hw0 : w k0 ≤ w 0 := hw (Fin.zero_le k0)
          have hx0 : x 0 ≤ x (perm 0) := hx (Fin.zero_le (perm 0))
          have hnn : 0 ≤ (w 0 - w k0) * (x (perm 0) - x 0) :=
            mul_nonneg (sub_nonneg.mpr hw0) (sub_nonneg.mpr hx0)
          linarith
      -- Step 2: apply IH on Fin m via perm1 restricted to Fin.succ
      have hsucc : ∀ i : Fin m, perm1 i.succ ≠ 0 := by
        intro i h
        have := perm1.injective (h.trans hperm1_0.symm)
        exact Fin.succ_ne_zero i this
      let perm' : Equiv.Perm (Fin m) :=
        { toFun := fun i => (perm1 i.succ).pred (hsucc i)
          invFun := fun j => (perm1.symm j.succ).pred (by
            intro h
            have h1 : perm1 0 = j.succ := by rw [← h, Equiv.apply_symm_apply]
            exact Fin.succ_ne_zero j (h1.symm.trans hperm1_0))
          left_inv := fun i => by
            apply Fin.succ_injective
            simp only [Fin.succ_pred]
            exact perm1.symm_apply_apply i.succ
          right_inv := fun j => by
            apply Fin.succ_injective
            simp only [Fin.succ_pred]
            exact perm1.apply_symm_apply j.succ }
      have hih := rearrangement_anti_mono (fun i : Fin m => w i.succ) (fun i : Fin m => x i.succ)
        (fun i j hij => hw (Fin.succ_le_succ_iff.mpr hij))
        (fun i j hij => hx (Fin.succ_le_succ_iff.mpr hij)) perm'
      have hlhs : ∑ r : Fin (m + 1), w r * x r =
          w 0 * x 0 + ∑ i : Fin m, w i.succ * x i.succ := Fin.sum_univ_succ _
      have hrhs : ∑ r : Fin (m + 1), w r * x (perm1 r) =
          w 0 * x 0 + ∑ i : Fin m, w i.succ * x (perm' i).succ := by
        rw [Fin.sum_univ_succ, hperm1_0]
        congr 1
        refine sum_congr rfl fun i _ => ?_
        simp [perm']
      linarith

-- Concavity of u -> 1 - sqrt(u) for convex combination
lemma sum_mul_sqrt_le_sqrt_sum {ι : Type*} (S : Finset ι) {β u : ι → ℝ}
    (hβ : ∀ i ∈ S, 0 ≤ β i) (hβ1 : ∑ i ∈ S, β i = 1) (hu : ∀ i ∈ S, 0 ≤ u i) :
    ∑ i ∈ S, β i * Real.sqrt (u i) ≤ Real.sqrt (∑ i ∈ S, β i * u i) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun i => Real.sqrt (β i))
    (fun i => Real.sqrt (β i * u i))
  have h1 : ∑ i ∈ S, Real.sqrt (β i) * Real.sqrt (β i * u i) = ∑ i ∈ S, β i * Real.sqrt (u i) := by
    refine sum_congr rfl fun i hi => ?_
    rw [Real.sqrt_mul (hβ i hi), ← mul_assoc, Real.mul_self_sqrt (hβ i hi)]
  have h2 : ∑ i ∈ S, Real.sqrt (β i) ^ 2 = 1 := by
    rw [sum_congr rfl (fun i hi => Real.sq_sqrt (hβ i hi)), hβ1]
  have h3 : ∑ i ∈ S, Real.sqrt (β i * u i) ^ 2 = ∑ i ∈ S, β i * u i :=
    sum_congr rfl fun i hi => Real.sq_sqrt (mul_nonneg (hβ i hi) (hu i hi))
  rw [h1, h2, h3, one_mul] at hcs
  exact Real.le_sqrt_of_sq_le hcs

-- Section 3: Median of an odd number of reals (oddMed)

lemma powersetCard_half_nonempty (h : ℕ) :
    (Finset.powersetCard (h + 1) (Finset.univ : Finset (Fin (2 * h + 1)))).Nonempty := by
  rw [Finset.powersetCard_nonempty]
  simp
  omega

def oddMed (h : ℕ) (y : Fin (2 * h + 1) → ℝ) : ℝ :=
  (Finset.powersetCard (h + 1) (Finset.univ : Finset (Fin (2 * h + 1)))).inf'
    (powersetCard_half_nonempty h)
    (fun A => if hA : A.Nonempty then A.sup' hA y else 0)

lemma oddMed_le_iff (h : ℕ) (y : Fin (2 * h + 1) → ℝ) (r : ℝ) :
    oddMed h y ≤ r ↔ (Finset.univ.filter (fun b => r < y b)).card ≤ h := by
  classical
  unfold oddMed
  rw [Finset.inf'_le_iff]
  constructor
  · rintro ⟨A, hA_mem, hA_le⟩
    obtain ⟨_, hA_card⟩ := Finset.mem_powersetCard.mp hA_mem
    have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
    rw [dif_pos hA_ne, Finset.sup'_le_iff] at hA_le
    have hdisj : Disjoint A (Finset.univ.filter (fun b => r < y b)) := by
      rw [Finset.disjoint_left]
      intro b hbA hbF
      have h1 := hA_le b hbA
      have h2 := (Finset.mem_filter.mp hbF).2
      linarith
    have htot := Finset.card_union_of_disjoint hdisj
    have hle : (A ∪ Finset.univ.filter (fun b => r < y b)).card ≤ 2 * h + 1 := by
      calc (A ∪ Finset.univ.filter (fun b => r < y b)).card
          ≤ (Finset.univ : Finset (Fin (2 * h + 1))).card := Finset.card_le_univ _
        _ = 2 * h + 1 := by simp
    omega
  · intro hcard
    let B := Finset.univ.filter (fun b : Fin (2 * h + 1) => y b ≤ r)
    have hcompl : B ∪ Finset.univ.filter (fun b => r < y b) = Finset.univ := by
      ext b
      simp only [B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact le_or_gt (y b) r
    have hdisj : Disjoint B (Finset.univ.filter (fun b => r < y b)) := by
      rw [Finset.disjoint_left]
      intro b hb1 hb2
      have h1 := (Finset.mem_filter.mp hb1).2
      have h2 := (Finset.mem_filter.mp hb2).2
      linarith
    have hBcard : h + 1 ≤ B.card := by
      have htot := Finset.card_union_of_disjoint hdisj
      rw [hcompl, Finset.card_univ, Fintype.card_fin] at htot
      omega
    obtain ⟨A, hAB, hAcard⟩ := Finset.exists_subset_card_eq hBcard
    have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
    refine ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hAcard⟩, ?_⟩
    rw [dif_pos hA_ne, Finset.sup'_le_iff]
    intro b hb
    exact (Finset.mem_filter.mp (hAB hb)).2

lemma lt_oddMed_iff (h : ℕ) (y : Fin (2 * h + 1) → ℝ) (r : ℝ) :
    r < oddMed h y ↔ h + 1 ≤ (Finset.univ.filter (fun b => r < y b)).card := by
  rw [← not_le, oddMed_le_iff]
  omega

lemma oddMed_lt_iff (h : ℕ) (y : Fin (2 * h + 1) → ℝ) (r : ℝ) :
    oddMed h y < r ↔ h + 1 ≤ (Finset.univ.filter (fun b => y b < r)).card := by
  classical
  unfold oddMed
  rw [Finset.inf'_lt_iff]
  constructor
  · rintro ⟨A, hA_mem, hA_lt⟩
    obtain ⟨_, hA_card⟩ := Finset.mem_powersetCard.mp hA_mem
    have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
    rw [dif_pos hA_ne, Finset.sup'_lt_iff] at hA_lt
    have hsub : A ⊆ Finset.univ.filter (fun b => y b < r) := by
      intro b hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, hA_lt b hb⟩
    calc h + 1 = A.card := hA_card.symm
      _ ≤ (Finset.univ.filter (fun b => y b < r)).card := Finset.card_le_card hsub
  · intro hcard
    obtain ⟨A, hAB, hAcard⟩ := Finset.exists_subset_card_eq hcard
    have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
    refine ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hAcard⟩, ?_⟩
    rw [dif_pos hA_ne, Finset.sup'_lt_iff]
    intro b hb
    exact (Finset.mem_filter.mp (hAB hb)).2

lemma abs_oddMed_sub_gt_imp (h : ℕ) (y : Fin (2 * h + 1) → ℝ) (s r : ℝ)
    (hr : r < |oddMed h y - s|) :
    h + 1 ≤ (Finset.univ.filter (fun b => r < |y b - s|)).card := by
  classical
  rcases lt_abs.mp hr with hgt | hlt
  · have h1 := (lt_oddMed_iff h y (s + r)).mp (by linarith)
    refine le_trans h1 (Finset.card_le_card ?_)
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact lt_abs.mpr (Or.inl (by linarith))
  · have h1 := (oddMed_lt_iff h y (s - r)).mp (by linarith)
    refine le_trans h1 (Finset.card_le_card ?_)
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact lt_abs.mpr (Or.inr (by linarith))

lemma oddMed_add_const (h : ℕ) (y : Fin (2 * h + 1) → ℝ) (c : ℝ) :
    oddMed h (fun b => y b + c) = oddMed h y + c := by
  apply le_antisymm
  · rw [oddMed_le_iff]
    have hle : oddMed h y ≤ oddMed h y := le_rfl
    have hcard := (oddMed_le_iff h y (oddMed h y)).mp hle
    have hfeq : Finset.univ.filter (fun b => oddMed h y + c < y b + c) =
        Finset.univ.filter (fun b => oddMed h y < y b) := by
      ext b; simp
    rw [hfeq]
    exact hcard
  · by_contra hlt
    have hlt' : oddMed h (fun b => y b + c) - c < oddMed h y := by linarith
    have h1 := (lt_oddMed_iff h y (oddMed h (fun b => y b + c) - c)).mp hlt'
    have h2 := (oddMed_le_iff h (fun b => y b + c) (oddMed h (fun b => y b + c))).mp le_rfl
    have hfeq : Finset.univ.filter (fun b => oddMed h (fun b => y b + c) - c < y b) =
        Finset.univ.filter (fun b => oddMed h (fun b => y b + c) < y b + c) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> intro hb <;> linarith
    rw [hfeq] at h1
    omega

lemma oddMed_mono (h : ℕ) {y z : Fin (2 * h + 1) → ℝ} (hyz : ∀ b, y b ≤ z b) :
    oddMed h y ≤ oddMed h z := by
  rw [oddMed_le_iff]
  have hz := (oddMed_le_iff h z (oddMed h z)).mp le_rfl
  refine le_trans (Finset.card_le_card ?_) hz
  intro b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
  exact lt_of_lt_of_le hb (hyz b)

lemma abs_oddMed_sub_le (h : ℕ) (y z : Fin (2 * h + 1) → ℝ) :
    |oddMed h y - oddMed h z| ≤
      Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun b => |y b - z b|) := by
  set d := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun b => |y b - z b|)
  have hy1 : ∀ b, y b ≤ z b + d := fun b => by
    have hb : |y b - z b| ≤ d := Finset.le_sup' (fun i => |y i - z i|) (Finset.mem_univ b)
    linarith [(abs_le.mp hb).2]
  have hz1 : ∀ b, z b ≤ y b + d := fun b => by
    have hb : |y b - z b| ≤ d := Finset.le_sup' (fun i => |y i - z i|) (Finset.mem_univ b)
    linarith [(abs_le.mp hb).1]
  have h1 : oddMed h y ≤ oddMed h z + d := by
    rw [← oddMed_add_const]
    exact oddMed_mono h hy1
  have h2 : oddMed h z ≤ oddMed h y + d := by
    rw [← oddMed_add_const]
    exact oddMed_mono h hz1
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

lemma oddMed_mem_Icc (h : ℕ) {y : Fin (2 * h + 1) → ℝ} {a b : ℝ}
    (hy : ∀ i, y i ∈ Set.Icc a b) : oddMed h y ∈ Set.Icc a b := by
  have hconst : ∀ c : ℝ, oddMed h (fun _ => c) = c := by
    intro c
    apply le_antisymm
    · rw [oddMed_le_iff]; simp
    · by_contra hlt
      have := (oddMed_lt_iff h (fun _ => c) c).mp (not_le.mp hlt)
      simp at this
  constructor
  · rw [← hconst a]; exact oddMed_mono h (fun i => (hy i).1)
  · rw [← hconst b]; exact oddMed_mono h (fun i => (hy i).2)

lemma continuous_oddMed (h : ℕ) : Continuous (oddMed h) := by
  rw [Metric.continuous_iff]
  intro y ε hε
  refine ⟨ε, hε, fun z hz => ?_⟩
  rw [Real.dist_eq]
  have hle := abs_oddMed_sub_le h z y
  refine lt_of_le_of_lt hle ?_
  rw [Finset.sup'_lt_iff]
  intro b _
  have hb := dist_le_pi_dist z y b
  rw [Real.dist_eq] at hb
  exact lt_of_le_of_lt hb hz

lemma measurable_oddMed (h : ℕ) : Measurable (oddMed h) :=
  (continuous_oddMed h).measurable

end

-- ============================================================================
-- Part 2B: Non-Adaptive Product-Measure Bridge, Rademacher Symmetrization, and Bernstein Moments
-- ============================================================================

section
open Finset Real MeasureTheory ProbabilityTheory
open scoped ENNReal

-- Section 1: Non-adaptive schedule bridge to Measure.pi

def nonAdaptiveAlg {K J : ℕ} {B : ℝ} {c : Fin J → ℝ} {hJ : 0 < J}
    (sched : Fin (Tmax hJ B c) → QueryAction K J)
    (hcost : ∑ t : Fin (Tmax hJ B c), stepCost c (sched t) ≤ B)
    (est : (Fin (Tmax hJ B c) → ℝ) → (Fin K → ℝ))
    (hest : Measurable est) : AdaptiveAlg K J B c hJ where
  Ω := Unit
  instMeas := inferInstance
  μΩ := Measure.dirac ()
  instProb := inferInstance
  query := fun t _ => sched t
  query_measurable := fun _ => measurable_const
  budget_le := fun _ _ => hcost
  est := fun p => est p.2
  est_measurable := hest.comp measurable_snd

lemma pi_fin_snoc_eq {n : ℕ} (μ : Fin (n + 1) → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] :
    ((Measure.pi (fun i : Fin n => μ i.castSucc)).prod (μ (Fin.last n))).map
      (fun p : (Fin n → ℝ) × ℝ => Fin.snoc (α := fun _ => ℝ) p.1 p.2) =
    Measure.pi μ := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (measurable_fin_snoc n) (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (Fin n → ℝ) × ℝ => Fin.snoc (α := fun _ => ℝ) p.1 p.2) ⁻¹'
      Set.univ.pi s = (Set.univ.pi fun i : Fin n => s i.castSucc) ×ˢ (s (Fin.last n)) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, ?_⟩
      · simpa only [Fin.snoc_castSucc] using h i.castSucc
      · simpa only [Fin.snoc_last] using h (Fin.last n)
    · rintro ⟨hx, hy⟩ i
      refine Fin.lastCases ?_ ?_ i
      · simpa only [Fin.snoc_last] using hy
      · intro j; simpa only [Fin.snoc_castSucc] using hx j
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Fin.prod_univ_castSucc]

lemma prefixLaw_nonadaptive_eq {K J : ℕ} {B : ℝ} {c : Fin J → ℝ} {hJ : 0 < J}
    {σ2 : Fin K → Fin J → ℝ} {R : ℝ} (P : ModelInstance σ2 R)
    (sched : Fin (Tmax hJ B c) → QueryAction K J)
    (hcost : ∑ t : Fin (Tmax hJ B c), stepCost c (sched t) ≤ B)
    (est : (Fin (Tmax hJ B c) → ℝ) → (Fin K → ℝ))
    (hest : Measurable est) :
    ∀ (t : ℕ) (ht : t ≤ Tmax hJ B c),
      prefixLaw P (nonAdaptiveAlg sched hcost est hest) t ht =
        (Measure.dirac ()).prod
          (Measure.pi (fun i : Fin t => oracleKernel P (sched ⟨i.1, lt_of_lt_of_le i.2 ht⟩)))
  | 0, _ => by
      unfold prefixLaw
      dsimp only [nonAdaptiveAlg]
      have hpi : Measure.pi (fun i : Fin 0 => oracleKernel P (sched ⟨i.1, Fin.elim0 i⟩)) =
          Measure.dirac (Fin.elim0 : Fin 0 → ℝ) := by
        refine Measure.pi_eq fun t _ => ?_
        have hmem : (Fin.elim0 : Fin 0 → ℝ) ∈ Set.univ.pi t := fun i => Fin.elim0 i
        rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi (fun i => Fin.elim0 i)),
          Set.indicator_of_mem hmem]
        simp
      rw [hpi]
      refine (Measure.prod_eq fun s₁ s₂ hs₁ hs₂ => ?_).symm
      rw [Measure.map_apply (measurable_id.prodMk measurable_const) (hs₁.prod hs₂),
        Measure.dirac_apply' _ ((measurable_id.prodMk measurable_const) (hs₁.prod hs₂)),
        Measure.dirac_apply' _ hs₁, Measure.dirac_apply' _ hs₂]
      by_cases h1 : () ∈ s₁ <;> by_cases h2 : (Fin.elim0 : Fin 0 → ℝ) ∈ s₂ <;> simp [h1, h2]
  | t + 1, ht => by
      have ih := prefixLaw_nonadaptive_eq P sched hcost est hest t (Nat.le_of_succ_le ht)
      unfold prefixLaw
      rw [ih]
      have hstep : stepKernel P (nonAdaptiveAlg sched hcost est hest) ⟨t, ht⟩ =
          Kernel.const _ (oracleKernel P (sched ⟨t, ht⟩)) := by
        ext z s _
        simp [stepKernel, nonAdaptiveAlg]
      rw [hstep, Measure.compProd_const]
      set μt : Fin (t + 1) → Measure ℝ :=
        fun i => oracleKernel P (sched ⟨i.1, lt_of_lt_of_le i.2 ht⟩)
      haveI : ∀ i, IsProbabilityMeasure (μt i) := fun i =>
        oracleKernel_isMarkov P |>.isProbabilityMeasure _
      have hsnoc := pi_fin_snoc_eq μt
      have hcast : (fun i : Fin t => oracleKernel P (sched ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le ht)⟩)) =
          (fun i : Fin t => μt i.castSucc) := rfl
      have hlast : oracleKernel P (sched ⟨t, ht⟩) = μt (Fin.last t) := rfl
      rw [hcast, hlast, ← hsnoc]
      refine (Measure.prod_eq fun s₁ s₂ hs₁ hs₂ => ?_).symm
      rw [Measure.map_apply (measurable_snocPair t) (hs₁.prod hs₂),
        Measure.map_apply (measurable_fin_snoc t) hs₂]
      set ν1 := Measure.pi (fun i : Fin t => μt i.castSucc)
      set ν2 := μt (Fin.last t)
      set T2 : Set ((Fin t → ℝ) × ℝ) :=
        (fun p : (Fin t → ℝ) × ℝ => Fin.snoc (α := fun _ => ℝ) p.1 p.2) ⁻¹' s₂
      have hT2 : MeasurableSet T2 := (measurable_fin_snoc t) hs₂
      have hpre : snocPair (α := Unit) t ⁻¹' (s₁ ×ˢ s₂) =
          {p : (Unit × (Fin t → ℝ)) × ℝ | p.1.1 ∈ s₁ ∧ (p.1.2, p.2) ∈ T2} := by
        ext ⟨⟨u, x⟩, y⟩; simp [snocPair, T2]
      change (((Measure.dirac ()).prod ν1).prod ν2) (snocPair (α := Unit) t ⁻¹' (s₁ ×ˢ s₂)) =
        (Measure.dirac ()) s₁ * (ν1.prod ν2) T2
      rw [Measure.prod_apply (μ := (Measure.dirac ()).prod ν1) (ν := ν2)
        ((measurable_snocPair (α := Unit) t) (hs₁.prod hs₂)),
        Measure.prod_apply (μ := ν1) (ν := ν2) hT2]
      have hinner : ∀ p : Unit × (Fin t → ℝ),
          ν2 (Prod.mk p ⁻¹' (snocPair (α := Unit) t ⁻¹' (s₁ ×ˢ s₂))) =
          s₁.indicator (fun _ => ν2 (Prod.mk p.2 ⁻¹' T2)) p.1 := by
        intro ⟨u, x⟩
        by_cases hu : u ∈ s₁
        · simp only [Set.indicator_of_mem hu]
          congr 1; ext y; simp [snocPair, T2, hu]
        · simp only [Set.indicator_of_notMem hu]
          have hempty : Prod.mk (u, x) ⁻¹' (snocPair (α := Unit) t ⁻¹' (s₁ ×ˢ s₂)) = ∅ := by
            ext y; simp [snocPair, hu]
          rw [hempty, measure_empty]
      simp_rw [hinner]
      rw [lintegral_prod _ (by
        refine Measurable.aemeasurable ?_
        have h1 : Measurable (fun x : Fin t → ℝ => ν2 (Prod.mk x ⁻¹' T2)) :=
          measurable_measure_prodMk_left hT2
        exact (h1.comp measurable_snd).indicator (measurable_fst hs₁))]
      have houter : ∀ u : Unit,
          ∫⁻ x, s₁.indicator (fun _ => ν2 (Prod.mk x ⁻¹' T2)) u ∂ν1 =
          s₁.indicator (fun _ => ∫⁻ x, ν2 (Prod.mk x ⁻¹' T2) ∂ν1) u := by
        intro u
        by_cases hu : u ∈ s₁ <;> simp [hu]
      simp_rw [houter]
      rw [lintegral_dirac]
      by_cases hu : () ∈ s₁ <;> simp [hu]

lemma failProb_nonadaptive_eq {K J : ℕ} {B : ℝ} {c : Fin J → ℝ} {hJ : 0 < J}
    {σ2 : Fin K → Fin J → ℝ} {R : ℝ} (P : ModelInstance σ2 R)
    (sched : Fin (Tmax hJ B c) → QueryAction K J)
    (hcost : ∑ t : Fin (Tmax hJ B c), stepCost c (sched t) ≤ B)
    (est : (Fin (Tmax hJ B c) → ℝ) → (Fin K → ℝ))
    (hest : Measurable est) (p : LpParam) (r : ℝ) :
    failProb P (nonAdaptiveAlg sched hcost est hest) p r =
      (Measure.pi (fun t : Fin (Tmax hJ B c) => oracleKernel P (sched t))
        {x | r < lpNorm p (est x - P.mean)}).toReal := by
  unfold failProb trajLaw
  rw [prefixLaw_nonadaptive_eq]
  have hset : {z : Unit × (Fin (Tmax hJ B c) → ℝ) |
      r < lpNorm p ((nonAdaptiveAlg sched hcost est hest).est z - P.mean)} =
      (Set.univ : Set Unit) ×ˢ {x | r < lpNorm p (est x - P.mean)} := by
    ext ⟨u, x⟩; simp [nonAdaptiveAlg]
  change (((Measure.dirac ()).prod (Measure.pi fun i : Fin (Tmax hJ B c) =>
      oracleKernel P (sched i)))
      {z : Unit × (Fin (Tmax hJ B c) → ℝ) |
        r < lpNorm p ((nonAdaptiveAlg sched hcost est hest).est z - P.mean)}).toReal = _
  rw [hset, Measure.prod_prod, Measure.dirac_apply_of_mem (Set.mem_univ ()), one_mul]

-- Section 2: General probability & product-measure utilities

-- Clean Markov without Measurable assumption (using mul_meas_ge_le_integral_of_nonneg)
lemma markov_real' {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Integrable f μ) (hf_nn : 0 ≤ᵐ[μ] f) {t : ℝ} (ht : 0 < t) :
    μ.real {a | t < f a} ≤ (∫ a, f a ∂μ) / t := by
  have hsub : {a | t < f a} ⊆ {a | t ≤ f a} := fun _ (h : t < f _) => le_of_lt h
  have h1 : μ.real {a | t < f a} ≤ μ.real {a | t ≤ f a} :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)
  have h2 := mul_meas_ge_le_integral_of_nonneg hf_nn hf t
  rw [le_div_iff₀' ht]
  exact le_trans (mul_le_mul_of_nonneg_left h1 ht.le) h2

lemma chebyshev_real {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {X : α → ℝ} (hX2 : Integrable (fun a => (X a) ^ 2) μ) {r : ℝ} (hr : 0 < r) :
    μ.real {a | r < |X a|} ≤ (∫ a, (X a) ^ 2 ∂μ) / r ^ 2 := by
  have heq : {a | r < |X a|} = {a | r ^ 2 < (X a) ^ 2} := by
    ext a
    simp only [Set.mem_setOf_eq, ← sq_abs (X a)]
    constructor
    · intro h; exact pow_lt_pow_left₀ h hr.le (by norm_num)
    · intro h
      by_contra hle
      exact not_lt.mpr (pow_le_pow_left₀ (abs_nonneg _) (not_lt.mp hle) 2) h
  rw [heq]
  exact markov_real' hX2 (ae_of_all _ fun _ => sq_nonneg _) (sq_pos_of_pos hr)

lemma integral_pi_fin_snoc_eq {α : Type*} [MeasurableSpace α] {n : ℕ}
    (μ : Fin (n + 1) → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (Fin (n + 1) → α) → ℝ} (hf : Integrable f (Measure.pi μ)) :
    ∫ z, f z ∂Measure.pi μ =
      ∫ x, (∫ y, f (Fin.snoc (α := fun _ => α) x y) ∂μ (Fin.last n))
        ∂Measure.pi (fun i : Fin n => μ i.castSucc) := by
  have hmeas_snoc : Measurable (fun p : (Fin n → α) × α => Fin.snoc (α := fun _ => α) p.1 p.2) := by
    refine measurable_pi_lambda _ fun i => ?_
    refine Fin.lastCases ?_ ?_ i
    · have heq : (fun p : (Fin n → α) × α => Fin.snoc (α := fun _ => α) p.1 p.2 (Fin.last n)) =
          fun p => p.2 := by ext p; exact Fin.snoc_last (α := fun _ => α) p.2 p.1
      rw [heq]; exact measurable_snd
    · intro j
      have heq : (fun p : (Fin n → α) × α => Fin.snoc (α := fun _ => α) p.1 p.2 j.castSucc) =
          fun p => p.1 j := by ext p; exact Fin.snoc_castSucc (α := fun _ => α) p.2 p.1 j
      rw [heq]; exact (measurable_pi_apply j).comp measurable_fst
  have hpi : ((Measure.pi (fun i : Fin n => μ i.castSucc)).prod (μ (Fin.last n))).map
      (fun p : (Fin n → α) × α => Fin.snoc (α := fun _ => α) p.1 p.2) = Measure.pi μ := by
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply hmeas_snoc (MeasurableSet.univ_pi hs)]
    have hpre : (fun p : (Fin n → α) × α => Fin.snoc (α := fun _ => α) p.1 p.2) ⁻¹'
        Set.univ.pi s = (Set.univ.pi fun i : Fin n => s i.castSucc) ×ˢ (s (Fin.last n)) := by
      ext ⟨x, y⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
      constructor
      · intro h
        exact ⟨fun i => by simpa only [Fin.snoc_castSucc] using h i.castSucc,
          by simpa only [Fin.snoc_last] using h (Fin.last n)⟩
      · rintro ⟨hx, hy⟩ i
        refine Fin.lastCases ?_ ?_ i
        · simpa only [Fin.snoc_last] using hy
        · intro j; simpa only [Fin.snoc_castSucc] using hx j
    rw [hpre, Measure.prod_prod, Measure.pi_pi, Fin.prod_univ_castSucc]
  rw [← hpi, integral_map hmeas_snoc.aemeasurable (hpi.symm ▸ hf.aestronglyMeasurable)]
  rw [integral_prod _ (by
    change Integrable (f ∘ fun p : (Fin n → α) × α => Fin.snoc (α := fun _ => α) p.1 p.2) _
    rw [← integrable_map_measure (hpi.symm ▸ hf.aestronglyMeasurable) hmeas_snoc.aemeasurable, hpi]
    exact hf)]

lemma blockMean_mean_var {m : ℕ} (hm : 0 < m) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {R s σ2 : ℝ} (hsupp : ∀ᵐ x ∂ν, x ∈ Set.Icc 0 R)
    (hmean : ∫ x, x ∂ν = s) (hvar : ∫ x, (x - s) ^ 2 ∂ν = σ2) :
    (∀ᵐ x ∂Measure.pi (fun _ : Fin m => ν), ((1 / (m : ℝ)) * ∑ i : Fin m, x i) ∈ Set.Icc 0 R) ∧
    (∫ x, ((1 / (m : ℝ)) * ∑ i : Fin m, x i) ∂Measure.pi (fun _ : Fin m => ν) = s) ∧
    (∫ x, (((1 / (m : ℝ)) * ∑ i : Fin m, x i) - s) ^ 2 ∂Measure.pi (fun _ : Fin m => ν) =
      σ2 / (m : ℝ)) := by
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set μ := Measure.pi (fun _ : Fin m => ν)
  have hint_id : Integrable (fun x : ℝ => x) ν := by
    refine Integrable.of_bound aestronglyMeasurable_id (max |R| 0) ?_
    filter_upwards [hsupp] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact le_trans hx.2 (le_trans (le_abs_self R) (le_max_left _ _))
  have hint_c : Integrable (fun x : ℝ => x - s) ν := hint_id.sub (integrable_const s)
  have hint_c2 : Integrable (fun x : ℝ => (x - s) ^ 2) ν := by
    refine Integrable.of_bound ((measurable_id.sub measurable_const).pow_const 2).aestronglyMeasurable
      ((max |R| 0 + |s|) ^ 2) ?_
    filter_upwards [hsupp] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hxabs : |x| ≤ max |R| 0 := by
      rw [abs_of_nonneg hx.1]; exact le_trans hx.2 (le_trans (le_abs_self R) (le_max_left _ _))
    have hsub : |x - s| ≤ max |R| 0 + |s| := le_trans (abs_sub x s) (add_le_add_right hxabs _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hsub 2
  refine ⟨?_, ?_, ?_⟩
  · have hae : ∀ᵐ x : Fin m → ℝ ∂μ, ∀ i : Fin m, x i ∈ Set.Icc 0 R := by
      rw [ae_all_iff]
      intro i
      exact Measure.tendsto_eval_ae_ae (i := i) hsupp
    filter_upwards [hae] with x hx
    constructor
    · exact mul_nonneg (by positivity) (sum_nonneg fun i _ => (hx i).1)
    · calc (1 / (m : ℝ)) * ∑ i : Fin m, x i
          ≤ (1 / (m : ℝ)) * ∑ _i : Fin m, R :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => (hx i).2) (by positivity)
        _ = R := by simp [Finset.sum_const, nsmul_eq_mul, hmpos.ne']
  · rw [integral_const_mul, integral_finset_sum]
    · have hterm : ∀ i : Fin m, ∫ x, x i ∂μ = s := fun i => by
        dsimp only [μ]
        rw [MeasureTheory.integral_comp_eval (μ := fun _ : Fin m => ν) (i := i) (f := fun y => y)
          hint_id.aestronglyMeasurable, hmean]
      simp [hterm, Finset.sum_const, nsmul_eq_mul, hmpos.ne']
    · intro i _
      dsimp only [μ]
      exact MeasureTheory.integrable_comp_eval (μ := fun _ : Fin m => ν) (i := i) (f := id) hint_id
  · have hrew : ∀ x : Fin m → ℝ,
        (((1 / (m : ℝ)) * ∑ i : Fin m, x i) - s) ^ 2 =
        (1 / (m : ℝ) ^ 2) * ∑ i : Fin m, ∑ j : Fin m, (x i - s) * (x j - s) := by
      intro x
      have h1 : (1 / (m : ℝ)) * ∑ i : Fin m, x i - s = (1 / (m : ℝ)) * ∑ i : Fin m, (x i - s) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
      rw [h1, mul_pow, one_div_pow, sq (∑ i : Fin m, (x i - s)), Finset.sum_mul_sum]
    simp_rw [hrew]
    rw [integral_const_mul]
    have hint_pair : ∀ i j : Fin m, Integrable (fun x : Fin m → ℝ => (x i - s) * (x j - s)) μ := by
      intro i j
      have hbd : ∀ᵐ x : Fin m → ℝ ∂μ, ‖(x i - s) * (x j - s)‖ ≤ (max |R| 0 + |s|) ^ 2 := by
        have hi := Measure.tendsto_eval_ae_ae (μ := fun _ : Fin m => ν) (i := i) hsupp
        have hj := Measure.tendsto_eval_ae_ae (μ := fun _ : Fin m => ν) (i := j) hsupp
        filter_upwards [hi, hj] with x hxi hxj
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |x i - s| ≤ max |R| 0 + |s| := by
          refine le_trans (abs_sub _ _) (add_le_add_right ?_ _)
          rw [abs_of_nonneg hxi.1]; exact le_trans hxi.2 (le_trans (le_abs_self R) (le_max_left _ _))
        have h2 : |x j - s| ≤ max |R| 0 + |s| := by
          refine le_trans (abs_sub _ _) (add_le_add_right ?_ _)
          rw [abs_of_nonneg hxj.1]; exact le_trans hxj.2 (le_trans (le_abs_self R) (le_max_left _ _))
        rw [sq]
        exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      exact Integrable.of_bound
        ((((measurable_pi_apply i).sub measurable_const).mul
          ((measurable_pi_apply j).sub measurable_const)).aestronglyMeasurable) _ hbd
    rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hint_pair i j))]
    have hinner : ∀ i : Fin m, ∫ x, ∑ j : Fin m, (x i - s) * (x j - s) ∂μ = σ2 := by
      intro i
      rw [integral_finset_sum _ (fun j _ => hint_pair i j)]
      rw [Finset.sum_eq_single i]
      · simp_rw [← sq]
        dsimp only [μ]
        rw [MeasureTheory.integral_comp_eval (μ := fun _ : Fin m => ν) (i := i) (f := fun y => (y - s) ^ 2)
          hint_c2.aestronglyMeasurable, hvar]
      · intro j _ hji
        -- Product of two distinct coordinates on Measure.pi factors
        have hprod : (fun x : Fin m → ℝ => (x i - s) * (x j - s)) =
            fun x => ∏ k : Fin m, (if k = i then x k - s else if k = j then x k - s else 1) := by
          ext x
          have hsub : ∀ k : Fin m, k ∉ ({i, j} : Finset (Fin m)) →
              (if k = i then x k - s else if k = j then x k - s else 1) = 1 := by
            intro k hk
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            rw [if_neg hk.1, if_neg hk.2]
          rw [← Finset.prod_subset (Finset.subset_univ ({i, j} : Finset (Fin m)))
            (fun k _ hk => hsub k hk), Finset.prod_pair (Ne.symm hji)]
          simp [hji]
        dsimp only [μ]
        rw [hprod, MeasureTheory.integral_fintype_prod_eq_prod (f := fun k y =>
          if k = i then y - s else if k = j then y - s else 1)]
        have hi0 : ∫ y, (if i = i then y - s else if i = j then y - s else 1) ∂ν = 0 := by
          simp only [↓reduceIte]
          rw [integral_sub hint_id (integrable_const s), hmean]
          simp
        exact Finset.prod_eq_zero (Finset.mem_univ i) hi0
      · intro h; exact absurd (Finset.mem_univ i) h
    simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

-- Section 3: McDiarmid's Inequality on Measure.pi (by induction on M via Hoeffding's lemma)

lemma bddDiff_bound {α : Type*} : ∀ {M : ℕ} {W : (Fin M → α) → ℝ},
    (∀ z b a, |W (Function.update z b a) - W z| ≤ 1) →
    ∀ z₀ z : Fin M → α, |W z - W z₀| ≤ (M : ℝ)
  | 0, W, _, z₀, z => by
      have : z = z₀ := funext fun i => Fin.elim0 i
      rw [this]; simp
  | M + 1, W, hW, z₀, z => by
      let z' : Fin (M + 1) → α := Function.update z (Fin.last M) (z₀ (Fin.last M))
      have hstep : |W z - W z'| ≤ 1 := by
        have h := hW z (Fin.last M) (z₀ (Fin.last M))
        rw [abs_sub_comm] at h
        exact h
      let W' : (Fin M → α) → ℝ := fun u => W (Fin.snoc (α := fun _ => α) u (z₀ (Fin.last M)))
      have hW' : ∀ u b a, |W' (Function.update u b a) - W' u| ≤ 1 := by
        intro u b a
        have heq : Fin.snoc (α := fun _ => α) (Function.update u b a) (z₀ (Fin.last M)) =
            Function.update (Fin.snoc (α := fun _ => α) u (z₀ (Fin.last M))) b.castSucc a := by
          ext i
          refine Fin.lastCases ?_ ?_ i
          · simp only [Fin.snoc_last, Function.update]
            rw [dif_neg (Fin.castSucc_ne_last b).symm]
          · intro j
            simp only [Fin.snoc_castSucc, Function.update]
            by_cases hjb : j = b
            · subst hjb; simp
            · have hne : j.castSucc ≠ b.castSucc := fun h => hjb (Fin.castSucc_injective M h)
              simp [hjb, hne]
        simp only [W', heq]
        exact hW _ b.castSucc a
      have hih := bddDiff_bound hW' (fun i : Fin M => z₀ i.castSucc) (fun i : Fin M => z i.castSucc)
      have hz'eq : z' = Fin.snoc (α := fun _ => α) (fun i : Fin M => z i.castSucc) (z₀ (Fin.last M)) := by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp [z', Fin.snoc_last]
        · intro j
          simp [z', Fin.snoc_castSucc, Fin.castSucc_ne_last]
      have hz0eq : z₀ = Fin.snoc (α := fun _ => α) (fun i : Fin M => z₀ i.castSucc) (z₀ (Fin.last M)) := by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp [Fin.snoc_last]
        · intro j; simp [Fin.snoc_castSucc]
      have htr : |W z - W z₀| ≤ |W z - W z'| + |W z' - W z₀| := abs_sub_le _ _ _
      have hW'1 : W' (fun i => z i.castSucc) = W z' := congrArg W hz'eq.symm
      have hW'0 : W' (fun i => z₀ i.castSucc) = W z₀ := congrArg W hz0eq.symm
      have hstep2 : |W z' - W z₀| ≤ (M : ℝ) := by
        rw [← hW'1, ← hW'0]
        exact hih
      push_cast
      linarith

lemma mcdiarmid_mgf_pi {α : Type*} [MeasurableSpace α] :
    ∀ (M : ℕ) (μ : Fin M → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
      (W : (Fin M → α) → ℝ) (_hWm : Measurable W)
      (_hW : ∀ z b a, |W (Function.update z b a) - W z| ≤ 1) (t : ℝ),
      ∫ z, Real.exp (t * (W z - ∫ w, W w ∂Measure.pi μ)) ∂Measure.pi μ ≤
        Real.exp ((M : ℝ) * t ^ 2 / 8)
  | 0, μ, _, W, _, _, t => by
      have hconst : ∀ z w : Fin 0 → α, W z = W w := fun z w => by
        congr 1; ext i; exact Fin.elim0 i
      have hmean : ∫ w, W w ∂Measure.pi μ = W Fin.elim0 := by
        simp_rw [hconst _ Fin.elim0]
        simp
      have hzero : ∀ z : Fin 0 → α, W z - ∫ w, W w ∂Measure.pi μ = 0 := fun z => by
        rw [hmean, hconst z Fin.elim0, sub_self]
      simp [hzero]
  | M + 1, μ, hprob, W, hWm, hW, t => by
      have hne_last : Nonempty α := by
        by_contra h
        rw [not_nonempty_iff] at h
        have h0 : μ (Fin.last M) Set.univ = 0 := by simp [Set.eq_empty_of_isEmpty]
        rw [measure_univ] at h0
        exact one_ne_zero h0
      obtain ⟨a0⟩ := hne_last
      have hne_all : Nonempty (Fin (M + 1) → α) := ⟨fun _ => a0⟩
      obtain ⟨z0⟩ := hne_all
      have hW_bd : ∀ z, |W z| ≤ |W z0| + ((M + 1 : ℕ) : ℝ) := fun z => by
        have h := bddDiff_bound hW z0 z
        linarith [abs_sub_abs_le_abs_sub (W z) (W z0)]
      have hW_int : Integrable W (Measure.pi μ) :=
        Integrable.of_bound hWm.aestronglyMeasurable (|W z0| + ((M + 1 : ℕ) : ℝ))
          (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hW_bd z)
      set mW := ∫ w, W w ∂Measure.pi μ
      have hexp_int : Integrable (fun z => Real.exp (t * (W z - mW))) (Measure.pi μ) := by
        refine Integrable.of_bound
          (Real.continuous_exp.measurable.comp (measurable_const.mul (hWm.sub measurable_const))).aestronglyMeasurable
          (Real.exp (|t| * (|W z0| + ((M + 1 : ℕ) : ℝ) + |mW|))) (ae_of_all _ fun z => ?_)
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_exp.mpr ?_
        calc t * (W z - mW) ≤ |t * (W z - mW)| := le_abs_self _
          _ = |t| * |W z - mW| := abs_mul _ _
          _ ≤ |t| * (|W z| + |mW|) := mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
          _ ≤ |t| * (|W z0| + ((M + 1 : ℕ) : ℝ) + |mW|) :=
              mul_le_mul_of_nonneg_left (by linarith [hW_bd z]) (abs_nonneg _)
      -- Split integral via Fin.snoc
      rw [integral_pi_fin_snoc_eq μ hexp_int]
      set μ' : Fin M → Measure α := fun i => μ i.castSucc
      set ν := μ (Fin.last M)
      let g : (Fin M → α) → ℝ := fun x => ∫ y, W (Fin.snoc (α := fun _ => α) x y) ∂ν
      have hg_mean : ∫ x, g x ∂Measure.pi μ' = mW :=
        (integral_pi_fin_snoc_eq μ hW_int).symm
      have hg_meas : Measurable g := by
        have hsnoc_m : Measurable (fun p : (Fin M → α) × α => W (Fin.snoc (α := fun _ => α) p.1 p.2)) := by
          refine hWm.comp (measurable_pi_lambda _ fun i => ?_)
          refine Fin.lastCases ?_ ?_ i
          · have : (fun p : (Fin M → α) × α => Fin.snoc (α := fun _ => α) p.1 p.2 (Fin.last M)) =
                fun p => p.2 := by ext p; exact Fin.snoc_last (α := fun _ => α) p.2 p.1
            rw [this]; exact measurable_snd
          · intro j
            have : (fun p : (Fin M → α) × α => Fin.snoc (α := fun _ => α) p.1 p.2 j.castSucc) =
                fun p => p.1 j := by ext p; exact Fin.snoc_castSucc (α := fun _ => α) p.2 p.1 j
            rw [this]; exact (measurable_pi_apply j).comp measurable_fst
        exact hsnoc_m.stronglyMeasurable.integral_prod_right.measurable
      have hg_bdd : ∀ x b a, |g (Function.update x b a) - g x| ≤ 1 := by
        intro x b a
        have heq : ∀ y, Fin.snoc (α := fun _ => α) (Function.update x b a) y =
            Function.update (Fin.snoc (α := fun _ => α) x y) b.castSucc a := by
          intro y; ext i
          refine Fin.lastCases ?_ ?_ i
          · simp only [Fin.snoc_last, Function.update]
            rw [dif_neg (Fin.castSucc_ne_last b).symm]
          · intro j
            simp only [Fin.snoc_castSucc, Function.update]
            by_cases hjb : j = b
            · subst hjb; simp
            · have hne : j.castSucc ≠ b.castSucc := fun h => hjb (Fin.castSucc_injective M h)
              simp [hjb, hne]
        have hint1 : Integrable (fun y => W (Fin.snoc (α := fun _ => α) (Function.update x b a) y)) ν := by
          refine Integrable.of_bound ?_ (|W z0| + ((M + 1 : ℕ) : ℝ))
            (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hW_bd _)
          refine (hWm.comp (measurable_pi_lambda _ fun i => ?_)).aestronglyMeasurable
          refine Fin.lastCases ?_ ?_ i
          · simp only [Fin.snoc_last]; exact measurable_id
          · intro j; simp only [Fin.snoc_castSucc]; exact measurable_const
        have hint2 : Integrable (fun y => W (Fin.snoc (α := fun _ => α) x y)) ν := by
          refine Integrable.of_bound ?_ (|W z0| + ((M + 1 : ℕ) : ℝ))
            (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hW_bd _)
          refine (hWm.comp (measurable_pi_lambda _ fun i => ?_)).aestronglyMeasurable
          refine Fin.lastCases ?_ ?_ i
          · simp only [Fin.snoc_last]; exact measurable_id
          · intro j; simp only [Fin.snoc_castSucc]; exact measurable_const
        dsimp only [g]
        rw [← integral_sub hint1 hint2]
        calc |∫ y, (W (Fin.snoc (α := fun _ => α) (Function.update x b a) y) -
              W (Fin.snoc (α := fun _ => α) x y)) ∂ν|
            ≤ ∫ y, |W (Fin.snoc (α := fun _ => α) (Function.update x b a) y) -
              W (Fin.snoc (α := fun _ => α) x y)| ∂ν := abs_integral_le_integral_abs
          _ ≤ ∫ _y, (1 : ℝ) ∂ν := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
                (integrable_const 1) (ae_of_all _ fun y => ?_)
              dsimp only
              rw [heq y]; exact hW _ b.castSucc a
          _ = 1 := by simp
      -- For every fixed x, Hoeffding's lemma gives inner integral ≤ exp(t^2 / 8) * exp(t * (g x - mW))
      have hinner : ∀ x : Fin M → α,
          ∫ y, Real.exp (t * (W (Fin.snoc (α := fun _ => α) x y) - mW)) ∂ν ≤
            Real.exp (t ^ 2 / 8) * Real.exp (t * (g x - mW)) := by
        intro x
        let h : α → ℝ := fun y => W (Fin.snoc (α := fun _ => α) x y)
        have hh_meas : Measurable h := by
          refine hWm.comp (measurable_pi_lambda _ fun i => ?_)
          refine Fin.lastCases ?_ ?_ i
          · simp only [Fin.snoc_last]; exact measurable_id
          · intro j; simp only [Fin.snoc_castSucc]; exact measurable_const
        have hh_diff : ∀ y₁ y₂, |h y₁ - h y₂| ≤ 1 := by
          intro y₁ y₂
          have heq : Fin.snoc (α := fun _ => α) x y₁ =
              Function.update (Fin.snoc (α := fun _ => α) x y₂) (Fin.last M) y₁ := by
            ext i
            refine Fin.lastCases ?_ ?_ i
            · simp [Fin.snoc_last]
            · intro j; simp [Fin.snoc_castSucc, Fin.castSucc_ne_last]
          dsimp only [h]
          rw [heq]
          exact hW _ (Fin.last M) y₁
        have hbdd : BddBelow (Set.range h) := ⟨h a0 - 1, by
          rintro _ ⟨y, rfl⟩
          linarith [(abs_le.mp (hh_diff a0 y)).2]⟩
        set L := sInf (Set.range h)
        have hh_Icc : ∀ y, h y ∈ Set.Icc L (L + 1) := by
          intro y
          refine ⟨csInf_le hbdd ⟨y, rfl⟩, ?_⟩
          have hle : h y - 1 ≤ L := le_csInf ⟨h a0, ⟨a0, rfl⟩⟩ (by
            rintro _ ⟨y', rfl⟩
            linarith [(abs_le.mp (hh_diff y y')).2])
          linarith
        have hsubg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := ν) (X := h)
          (a := L) (b := L + 1) hh_meas.aemeasurable (ae_of_all _ hh_Icc)
        have hmgf := hsubg.mgf_le t
        have hnorm : ((‖(L + 1) - L‖₊ / 2) ^ 2 : NNReal) = (1 / 4 : NNReal) := by
          ext; simp; norm_num
        simp only [ProbabilityTheory.mgf, hnorm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at hmgf
        have hrew : ∀ y, Real.exp (t * (h y - mW)) =
            Real.exp (t * (g x - mW)) * Real.exp (t * (h y - g x)) := by
          intro y; rw [← Real.exp_add]; congr 1; ring
        simp_rw [show ∀ y, W (Fin.snoc (α := fun _ => α) x y) = h y from fun _ => rfl, hrew]
        rw [integral_const_mul, mul_comm (Real.exp (t ^ 2 / 8))]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have hgx : ν[h] = g x := rfl
        rw [hgx] at hmgf
        refine le_trans hmgf (Real.exp_le_exp.mpr ?_)
        linarith
      have hexp_g_int : Integrable (fun x => Real.exp (t * (g x - mW))) (Measure.pi μ') := by
        have hg_bd : ∀ x, |g x| ≤ |W z0| + ((M + 1 : ℕ) : ℝ) := fun x => by
          calc |g x| ≤ ∫ y, |W (Fin.snoc (α := fun _ => α) x y)| ∂ν := abs_integral_le_integral_abs
            _ ≤ ∫ _y, (|W z0| + ((M + 1 : ℕ) : ℝ)) ∂ν :=
                integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
                  (integrable_const _) (ae_of_all _ fun y => hW_bd _)
            _ = |W z0| + ((M + 1 : ℕ) : ℝ) := by simp
        refine Integrable.of_bound
          (Real.continuous_exp.measurable.comp (measurable_const.mul (hg_meas.sub measurable_const))).aestronglyMeasurable
          (Real.exp (|t| * (|W z0| + ((M + 1 : ℕ) : ℝ) + |mW|))) (ae_of_all _ fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_exp.mpr ?_
        calc t * (g x - mW) ≤ |t * (g x - mW)| := le_abs_self _
          _ = |t| * |g x - mW| := abs_mul _ _
          _ ≤ |t| * (|g x| + |mW|) := mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
          _ ≤ |t| * (|W z0| + ((M + 1 : ℕ) : ℝ) + |mW|) :=
              mul_le_mul_of_nonneg_left (by linarith [hg_bd x]) (abs_nonneg _)
      have hih := mcdiarmid_mgf_pi M μ' g hg_meas hg_bdd t
      rw [hg_mean] at hih
      calc ∫ x, (∫ y, Real.exp (t * (W (Fin.snoc (α := fun _ => α) x y) - mW)) ∂ν) ∂Measure.pi μ'
          ≤ ∫ x, (Real.exp (t ^ 2 / 8) * Real.exp (t * (g x - mW))) ∂Measure.pi μ' := by
            refine integral_mono_of_nonneg (ae_of_all _ fun x => integral_nonneg fun _ => (Real.exp_pos _).le)
              (hexp_g_int.const_mul _) (ae_of_all _ hinner)
        _ = Real.exp (t ^ 2 / 8) * ∫ x, Real.exp (t * (g x - mW)) ∂Measure.pi μ' :=
            integral_const_mul _ _
        _ ≤ Real.exp (t ^ 2 / 8) * Real.exp ((M : ℝ) * t ^ 2 / 8) :=
            mul_le_mul_of_nonneg_left hih (Real.exp_pos _).le
        _ = Real.exp ((((M + 1 : ℕ) : ℝ)) * t ^ 2 / 8) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring

lemma mcdiarmid_pi {α : Type*} [MeasurableSpace α] {M : ℕ} (hM : 0 < M)
    (μ : Fin M → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    {W : (Fin M → α) → ℝ} (hWm : Measurable W)
    (hW : ∀ z b a, |W (Function.update z b a) - W z| ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi μ {z | (∫ w, W w ∂Measure.pi μ) + ε < W z}).toReal ≤
      Real.exp (-2 * ε ^ 2 / (M : ℝ)) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rcases eq_or_lt_of_le hε with rfl | hεpos
  · simp only [sq, mul_zero, zero_div, Real.exp_zero]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  set mW := ∫ w, W w ∂Measure.pi μ
  set t := 4 * ε / (M : ℝ)
  have ht : 0 < t := by positivity
  have hne_a : Nonempty α := by
    by_contra h
    have : IsEmpty α := not_nonempty_iff.mp h
    have h0 : μ ⟨0, hM⟩ Set.univ = 0 := by simp [Set.eq_empty_of_isEmpty]
    rw [measure_univ] at h0
    exact one_ne_zero h0
  obtain ⟨a0⟩ := hne_a
  let z0 : Fin M → α := fun _ => a0
  have hW_bd : ∀ z, |W z| ≤ |W z0| + (M : ℝ) := fun z => by
    have h := bddDiff_bound hW z0 z
    linarith [abs_sub_abs_le_abs_sub (W z) (W z0)]
  have hexp_int : Integrable (fun z => Real.exp (t * (W z - mW))) (Measure.pi μ) := by
    refine Integrable.of_bound
      (Real.continuous_exp.measurable.comp (measurable_const.mul (hWm.sub measurable_const))).aestronglyMeasurable
      (Real.exp (|t| * (|W z0| + (M : ℝ) + |mW|))) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    calc t * (W z - mW) ≤ |t * (W z - mW)| := le_abs_self _
      _ = |t| * |W z - mW| := abs_mul _ _
      _ ≤ |t| * (|W z| + |mW|) := mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
      _ ≤ |t| * (|W z0| + (M : ℝ) + |mW|) :=
          mul_le_mul_of_nonneg_left (by linarith [hW_bd z]) (abs_nonneg _)
  have hset : {z | mW + ε < W z} = {z | Real.exp (t * ε) < Real.exp (t * (W z - mW))} := by
    ext z
    simp only [Set.mem_setOf_eq, Real.exp_lt_exp]
    constructor <;> intro h
    · exact mul_lt_mul_of_pos_left (by linarith) ht
    · have := lt_of_mul_lt_mul_left h ht.le; linarith
  rw [hset]
  have hmark := markov_real' (μ := Measure.pi μ) hexp_int (ae_of_all _ fun _ => (Real.exp_pos _).le)
    (Real.exp_pos (t * ε))
  have hmgf := mcdiarmid_mgf_pi M μ W hWm hW t
  calc (Measure.pi μ {z | Real.exp (t * ε) < Real.exp (t * (W z - mW))}).toReal
      ≤ (∫ z, Real.exp (t * (W z - mW)) ∂Measure.pi μ) / Real.exp (t * ε) := hmark
    _ ≤ Real.exp ((M : ℝ) * t ^ 2 / 8) / Real.exp (t * ε) :=
        div_le_div_of_nonneg_right hmgf (Real.exp_pos _).le
    _ = Real.exp ((M : ℝ) * t ^ 2 / 8 - t * ε) := (Real.exp_sub _ _).symm
    _ = Real.exp (-2 * ε ^ 2 / (M : ℝ)) := by
        congr 1; simp only [t]; field_simp; ring

-- Section 4: One-sided Rademacher Contraction and Symmetrization

def rsign (b : Bool) : ℝ := if b then 1 else -1

lemma rsign_not (b : Bool) : rsign (!b) = -rsign b := by cases b <;> simp [rsign]

lemma contraction_step {ι : Type*} {U : Set ι} (hU : U.Nonempty)
    {f g : ι → ℝ} (hf : ∃ C, ∀ u ∈ U, |f u| ≤ C) (hg : ∃ C, ∀ u ∈ U, |g u| ≤ C)
    {φ : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hφ : ∀ x y, |φ x - φ y| ≤ L * |x - y|) :
    sSup {r | ∃ u ∈ U, r = f u + φ (g u)} + sSup {r | ∃ u ∈ U, r = f u - φ (g u)} ≤
    sSup {r | ∃ u ∈ U, r = f u + L * g u} + sSup {r | ∃ u ∈ U, r = f u - L * g u} := by
  obtain ⟨Cf, hCf⟩ := hf
  obtain ⟨Cg, hCg⟩ := hg
  have hφ_bd : ∀ u ∈ U, |φ (g u)| ≤ |φ 0| + L * Cg := fun u hu => by
    have h1 := hφ (g u) 0
    rw [sub_zero] at h1
    have h2 : |φ (g u)| - |φ 0| ≤ |φ (g u) - φ 0| := abs_sub_abs_le_abs_sub _ _
    have h3 : L * |g u| ≤ L * Cg := mul_le_mul_of_nonneg_left (hCg u hu) hL
    linarith
  have hne1 : {r | ∃ u ∈ U, r = f u + φ (g u)}.Nonempty :=
    let ⟨u0, hu0⟩ := hU; ⟨_, u0, hu0, rfl⟩
  have hne2 : {r | ∃ u ∈ U, r = f u - φ (g u)}.Nonempty :=
    let ⟨u0, hu0⟩ := hU; ⟨_, u0, hu0, rfl⟩
  have hbdd3 : BddAbove {r | ∃ u ∈ U, r = f u + L * g u} :=
    ⟨Cf + L * Cg, by
      rintro _ ⟨u, hu, rfl⟩
      have h1 := (abs_le.mp (hCf u hu)).2
      have h2 := mul_le_mul_of_nonneg_left (abs_le.mp (hCg u hu)).2 hL
      linarith⟩
  have hbdd4 : BddAbove {r | ∃ u ∈ U, r = f u - L * g u} :=
    ⟨Cf + L * Cg, by
      rintro _ ⟨u, hu, rfl⟩
      have h1 := (abs_le.mp (hCf u hu)).2
      have h2 := mul_le_mul_of_nonneg_left (abs_le.mp (hCg u hu)).1 hL
      linarith⟩
  set R1 := sSup {r | ∃ u ∈ U, r = f u + L * g u}
  set R2 := sSup {r | ∃ u ∈ U, r = f u - L * g u}
  -- Show for all u, v ∈ U: (f u + φ(g u)) + (f v - φ(g v)) ≤ R1 + R2
  have hpair : ∀ u ∈ U, ∀ v ∈ U, (f u + φ (g u)) + (f v - φ (g v)) ≤ R1 + R2 := by
    intro u hu v hv
    have hlip := hφ (g u) (g v)
    rcases le_total (g v) (g u) with hge | hlt
    · -- Branch 1: g u ≥ g v
      have h1 : φ (g u) - φ (g v) ≤ L * (g u - g v) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hge)] at hlip
        exact le_trans (le_abs_self _) hlip
      have hR1 : f u + L * g u ≤ R1 := le_csSup hbdd3 ⟨u, hu, rfl⟩
      have hR2 : f v - L * g v ≤ R2 := le_csSup hbdd4 ⟨v, hv, rfl⟩
      linarith
    · -- Branch 2: g u ≤ g v (symmetric branch)
      have h1 : φ (g u) - φ (g v) ≤ L * (g v - g u) := by
        rw [abs_sub_comm (g u) (g v), abs_of_nonneg (sub_nonneg.mpr hlt)] at hlip
        exact le_trans (le_abs_self _) hlip
      have hR1 : f v + L * g v ≤ R1 := le_csSup hbdd3 ⟨v, hv, rfl⟩
      have hR2 : f u - L * g u ≤ R2 := le_csSup hbdd4 ⟨u, hu, rfl⟩
      linarith
  have hstep1 : ∀ u ∈ U, sSup {r | ∃ v ∈ U, r = f v - φ (g v)} ≤ R1 + R2 - (f u + φ (g u)) := by
    intro u hu
    refine csSup_le hne2 ?_
    rintro _ ⟨v, hv, rfl⟩
    linarith [hpair u hu v hv]
  have hstep2 : sSup {r | ∃ u ∈ U, r = f u + φ (g u)} ≤ R1 + R2 - sSup {r | ∃ v ∈ U, r = f v - φ (g v)} := by
    refine csSup_le hne1 ?_
    rintro _ ⟨u, hu, rfl⟩
    linarith [hstep1 u hu]
  linarith

lemma rademacher_contraction {M : ℕ} {ι : Type*} {U : Set ι} (hU : U.Nonempty)
    (t : ι → Fin M → ℝ) (ht : ∃ C, ∀ u ∈ U, ∀ b, |t u b| ≤ C)
    {φ : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hφ : ∀ x y, |φ x - φ y| ≤ L * |x - y|) :
    ∑ ε : Fin M → Bool, sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε b) * φ (t u b)} ≤
    L * ∑ ε : Fin M → Bool, sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε b) * t u b} := by
  obtain ⟨C, hC⟩ := ht
  have hstep : ∀ k : ℕ, k ≤ M →
      ∑ ε : Fin M → Bool,
        sSup {r | ∃ u ∈ U, r = ∑ b : Fin M,
          rsign (ε b) * (if b.1 < k then φ (t u b) else L * t u b)} ≤
      ∑ ε : Fin M → Bool,
        sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε b) * (L * t u b)} := by
    intro k
    induction k with
    | zero =>
      intro _; simp
    | succ k ih =>
      intro hk
      refine le_trans ?_ (ih (Nat.le_of_succ_le hk))
      let bk : Fin M := ⟨k, hk⟩
      -- Pair each ε with flip at bk
      let S_true := Finset.univ.filter (fun ε : Fin M → Bool => ε bk = true)
      let S_false := Finset.univ.filter (fun ε : Fin M → Bool => ε bk = false)
      have hunion : S_true ∪ S_false = Finset.univ := by
        ext ε; simp [S_true, S_false]
      have hdisj : Disjoint S_true S_false := by
        rw [Finset.disjoint_left]; intro ε h1 h2
        simp only [S_true, S_false, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        rw [h1] at h2; exact Bool.noConfusion h2
      have hsplit : ∀ F : (Fin M → Bool) → ℝ,
          ∑ ε : Fin M → Bool, F ε = ∑ ε ∈ S_true, (F ε + F (Function.update ε bk false)) := by
        intro F
        rw [← hunion, Finset.sum_union hdisj, Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_bij (fun ε _ => Function.update ε bk true) ?_ ?_ ?_ ?_
        · intro ε _; simp [S_true]
        · intro ε₁ h₁ ε₂ h₂ heq
          simp only [S_false, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
          ext b
          by_cases hb : b = bk
          · subst hb; rw [h₁, h₂]
          · have := congrFun heq b
            simpa [Function.update, hb] using this
        · intro ε hε
          simp only [S_true, Finset.mem_filter, Finset.mem_univ, true_and] at hε
          refine ⟨Function.update ε bk false, by simp [S_false], ?_⟩
          ext b
          by_cases hb : b = bk
          · subst hb; simp [hε]
          · simp [Function.update, hb]
        · intro ε hε
          simp only [S_false, Finset.mem_filter, Finset.mem_univ, true_and] at hε
          congr 1
          ext b
          by_cases hb : b = bk
          · subst hb; simp [hε]
          · simp [Function.update, hb]
      rw [hsplit, hsplit]
      refine sum_le_sum fun ε hε => ?_
      simp only [S_true, Finset.mem_filter, Finset.mem_univ, true_and] at hε
      let f : ι → ℝ := fun u => ∑ b ∈ Finset.univ.erase bk,
        rsign (ε b) * (if b.1 < k then φ (t u b) else L * t u b)
      have hf_bd : ∃ Cf, ∀ u ∈ U, |f u| ≤ Cf := by
        have hCnn : 0 ≤ C := by
          obtain ⟨u0, hu0⟩ := hU
          exact le_trans (abs_nonneg _) (hC u0 hu0 bk)
        refine ⟨(M : ℝ) * (|φ 0| + L * C), fun u hu => ?_⟩
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        calc ∑ b ∈ Finset.univ.erase bk, |rsign (ε b) * (if b.1 < k then φ (t u b) else L * t u b)|
            ≤ ∑ _b ∈ Finset.univ.erase bk, (|φ 0| + L * C) := by
              refine sum_le_sum fun b _ => ?_
              have hrs : |rsign (ε b)| = 1 := by cases ε b <;> simp [rsign]
              rw [abs_mul, hrs, one_mul]
              split_ifs
              · have h1 := hφ (t u b) 0; rw [sub_zero] at h1
                have h2 := abs_sub_abs_le_abs_sub (φ (t u b)) (φ 0)
                have h3 := mul_le_mul_of_nonneg_left (hC u hu b) hL
                linarith
              · rw [abs_mul, abs_of_nonneg hL]
                have h3 := mul_le_mul_of_nonneg_left (hC u hu b) hL
                linarith [abs_nonneg (φ 0)]
          _ ≤ (M : ℝ) * (|φ 0| + L * C) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              refine mul_le_mul_of_nonneg_right ?_ (add_nonneg (abs_nonneg _) (mul_nonneg hL hCnn))
              have hc : (Finset.univ.erase bk).card ≤ M := by
                calc (Finset.univ.erase bk).card ≤ (Finset.univ : Finset (Fin M)).card :=
                      Finset.card_le_univ _
                  _ = M := by simp
              exact_mod_cast hc
      have hterm_true_succ : ∀ u, ∑ b : Fin M,
          rsign (ε b) * (if b.1 < k + 1 then φ (t u b) else L * t u b) =
          f u + φ (t u bk) := by
        intro u
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ bk)]
        have hhead : rsign (ε bk) * (if bk.1 < k + 1 then φ (t u bk) else L * t u bk) = φ (t u bk) := by
          simp [hε, rsign, bk]
        have hrest : ∑ b ∈ Finset.univ.erase bk,
            rsign (ε b) * (if b.1 < k + 1 then φ (t u b) else L * t u b) = f u := by
          refine sum_congr rfl fun b hb => ?_
          have hne : b.1 ≠ k := fun heq => (Finset.mem_erase.mp hb).1 (Fin.ext heq)
          have hiff : b.1 < k + 1 ↔ b.1 < k := by omega
          simp only [hiff]
        rw [hhead, hrest, add_comm]
      have hterm_false_succ : ∀ u, ∑ b : Fin M,
          rsign (Function.update ε bk false b) * (if b.1 < k + 1 then φ (t u b) else L * t u b) =
          f u - φ (t u bk) := by
        intro u
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ bk)]
        have hhead : rsign (Function.update ε bk false bk) *
            (if bk.1 < k + 1 then φ (t u bk) else L * t u bk) = -φ (t u bk) := by
          simp [rsign, bk]
        have hrest : ∑ b ∈ Finset.univ.erase bk,
            rsign (Function.update ε bk false b) * (if b.1 < k + 1 then φ (t u b) else L * t u b) =
            f u := by
          refine sum_congr rfl fun b hb => ?_
          have hne : b ≠ bk := (Finset.mem_erase.mp hb).1
          have hne1 : b.1 ≠ k := fun heq => hne (Fin.ext heq)
          have hiff : b.1 < k + 1 ↔ b.1 < k := by omega
          rw [Function.update_of_ne hne]
          simp only [hiff]
        rw [hhead, hrest]; ring
      have hterm_true_k : ∀ u, ∑ b : Fin M,
          rsign (ε b) * (if b.1 < k then φ (t u b) else L * t u b) =
          f u + L * t u bk := by
        intro u
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ bk)]
        have hhead : rsign (ε bk) * (if bk.1 < k then φ (t u bk) else L * t u bk) = L * t u bk := by
          simp [hε, rsign, bk]
        rw [hhead]; ring
      have hterm_false_k : ∀ u, ∑ b : Fin M,
          rsign (Function.update ε bk false b) * (if b.1 < k then φ (t u b) else L * t u b) =
          f u - L * t u bk := by
        intro u
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ bk)]
        have hhead : rsign (Function.update ε bk false bk) *
            (if bk.1 < k then φ (t u bk) else L * t u bk) = -(L * t u bk) := by
          simp [rsign, bk]
        have hrest : ∑ b ∈ Finset.univ.erase bk,
            rsign (Function.update ε bk false b) * (if b.1 < k then φ (t u b) else L * t u b) =
            f u := by
          refine sum_congr rfl fun b hb => ?_
          rw [Function.update_of_ne (Finset.mem_erase.mp hb).1]
        rw [hhead, hrest]; ring
      simp_rw [hterm_true_succ, hterm_false_succ, hterm_true_k, hterm_false_k]
      exact contraction_step hU hf_bd ⟨C, fun u hu => hC u hu bk⟩ hL hφ
  have hM := hstep M le_rfl
  have hlhs : ∑ ε : Fin M → Bool,
      sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε b) * (if b.1 < M then φ (t u b) else L * t u b)} =
      ∑ ε : Fin M → Bool, sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε b) * φ (t u b)} := by
    refine sum_congr rfl fun ε _ => ?_
    congr 1; ext r; simp only [Set.mem_setOf_eq]
    constructor <;> (rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, sum_congr rfl fun b _ => by simp [b.2]⟩)
  have hrhs : ∑ ε : Fin M → Bool,
      sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε b) * (L * t u b)} =
      L * ∑ ε : Fin M → Bool, sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε b) * t u b} := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun ε _ => ?_
    have hset : {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε b) * (L * t u b)} =
        (fun x => L * x) '' {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε b) * t u b} := by
      ext r; simp only [Set.mem_setOf_eq, Set.mem_image]
      constructor
      · rintro ⟨u, hu, rfl⟩
        refine ⟨∑ b : Fin M, rsign (ε b) * t u b, ⟨u, hu, rfl⟩, ?_⟩
        rw [Finset.mul_sum]; refine sum_congr rfl fun b _ => by ring
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        refine ⟨u, hu, ?_⟩
        rw [Finset.mul_sum]; refine sum_congr rfl fun b _ => by ring
    rw [hset]
    exact Real.sSup_smul_of_nonneg hL _
  rw [← hlhs, ← hrhs]
  exact hM

-- Symmetrization + contraction on Measure.pi (fun _ : Fin M => ν)
lemma symmetrization_contraction_pi {α ι : Type*} [MeasurableSpace α] {M : ℕ}
    {ν : Measure α} [IsProbabilityMeasure ν]
    {U : Set ι} (hU : U.Nonempty)
    (f : ι → α → ℝ) (hf_meas : ∀ u, Measurable (f u))
    (hf_bd : ∃ B0, ∀ u ∈ U, ∀ a, |f u a| ≤ B0)
    {φ : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hφ : ∀ x y, |φ x - φ y| ≤ L * |x - y|)
    (hφ_meas : Measurable φ)
    (hsup1_meas : Measurable (fun z : Fin M → α =>
      sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, (φ (f u (z b)) - ∫ y, φ (f u y) ∂ν)}))
    (hsup2_meas : ∀ ε : Fin M → Bool, Measurable (fun z : Fin M → α =>
      sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε b) * f u (z b)}))
    (hsup3_meas : ∀ ε : Fin M → Bool, Measurable (fun p : (Fin M → α) × (Fin M → α) =>
      sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε b) * (φ (f u (p.1 b)) - φ (f u (p.2 b)))}))
    (hsup4_meas : ∀ ε : Fin M → Bool, Measurable (fun z : Fin M → α =>
      sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε b) * φ (f u (z b))})) :
    ∫ z, sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, (φ (f u (z b)) - ∫ y, φ (f u y) ∂ν)}
      ∂Measure.pi (fun _ : Fin M => ν) ≤
    2 * L * ((2 : ℝ) ^ M)⁻¹ * ∑ ε : Fin M → Bool,
      ∫ z, sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε b) * f u (z b)}
        ∂Measure.pi (fun _ : Fin M => ν) := by
  obtain ⟨B0, hB0⟩ := hf_bd
  have hB0nn : 0 ≤ B0 := by
    obtain ⟨u0, hu0⟩ := hU
    have hne : Nonempty α := by
      by_contra h
      have : ν Set.univ = 0 := by
        have := not_nonempty_iff.mp h; simp [Set.eq_empty_of_isEmpty]
      rw [measure_univ] at this; exact one_ne_zero this
    obtain ⟨a0⟩ := hne
    exact le_trans (abs_nonneg _) (hB0 u0 hu0 a0)
  set νM := Measure.pi (fun _ : Fin M => ν)
  have hφ_bd : ∀ u ∈ U, ∀ a, |φ (f u a)| ≤ |φ 0| + L * B0 := fun u hu a => by
    have h1 := hφ (f u a) 0; rw [sub_zero] at h1
    have h2 := abs_sub_abs_le_abs_sub (φ (f u a)) (φ 0)
    have h3 := mul_le_mul_of_nonneg_left (hB0 u hu a) hL
    linarith
  set Cφ := |φ 0| + L * B0
  have hCφ_nn : 0 ≤ Cφ := by positivity
  have hφ_int : ∀ u ∈ U, Integrable (fun a => φ (f u a)) ν := fun u hu =>
    Integrable.of_bound (hφ_meas.comp (hf_meas u)).aestronglyMeasurable Cφ
      (ae_of_all _ fun a => by rw [Real.norm_eq_abs]; exact hφ_bd u hu a)
  -- Helper: integrability of each sSup function via uniform bound
  have hsup1_int : Integrable (fun z =>
      sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, (φ (f u (z b)) - ∫ y, φ (f u y) ∂ν)}) νM := by
    refine Integrable.of_bound hsup1_meas.aestronglyMeasurable ((M : ℝ) * (2 * Cφ))
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_le]
    have hne : {r | ∃ u ∈ U, r = ∑ b : Fin M, (φ (f u (z b)) - ∫ y, φ (f u y) ∂ν)}.Nonempty :=
      let ⟨u0, hu0⟩ := hU; ⟨_, u0, hu0, rfl⟩
    have hterm_bd : ∀ u ∈ U, |∑ b : Fin M, (φ (f u (z b)) - ∫ y, φ (f u y) ∂ν)| ≤ (M : ℝ) * (2 * Cφ) := by
      intro u hu
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      calc ∑ b : Fin M, |φ (f u (z b)) - ∫ y, φ (f u y) ∂ν|
          ≤ ∑ _b : Fin M, (2 * Cφ) := by
            refine sum_le_sum fun b _ => ?_
            have h1 := hφ_bd u hu (z b)
            have h2 : |∫ y, φ (f u y) ∂ν| ≤ Cφ := by
              calc |∫ y, φ (f u y) ∂ν| ≤ ∫ y, |φ (f u y)| ∂ν := abs_integral_le_integral_abs
                _ ≤ ∫ _y, Cφ ∂ν := integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
                    (integrable_const Cφ) (ae_of_all _ fun y => hφ_bd u hu y)
                _ = Cφ := by simp
            linarith [abs_sub (φ (f u (z b))) (∫ y, φ (f u y) ∂ν)]
        _ = (M : ℝ) * (2 * Cφ) := by simp [Finset.sum_const, nsmul_eq_mul]
    have hbdd : BddAbove {r | ∃ u ∈ U, r = ∑ b : Fin M, (φ (f u (z b)) - ∫ y, φ (f u y) ∂ν)} :=
      ⟨(M : ℝ) * (2 * Cφ), by rintro _ ⟨u, hu, rfl⟩; exact (abs_le.mp (hterm_bd u hu)).2⟩
    constructor
    · obtain ⟨u0, hu0⟩ := hU
      exact le_trans (abs_le.mp (hterm_bd u0 hu0)).1 (le_csSup hbdd ⟨u0, hu0, rfl⟩)
    · exact csSup_le hne (by rintro _ ⟨u, hu, rfl⟩; exact (abs_le.mp (hterm_bd u hu)).2)
  have hsup3_int : ∀ ε : Fin M → Bool, Integrable (fun p : (Fin M → α) × (Fin M → α) =>
      sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε b) * (φ (f u (p.1 b)) - φ (f u (p.2 b)))})
      (νM.prod νM) := by
    intro ε
    refine Integrable.of_bound (hsup3_meas ε).aestronglyMeasurable ((M : ℝ) * (2 * Cφ))
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_le]
    have hne : {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε b) * (φ (f u (p.1 b)) - φ (f u (p.2 b)))}.Nonempty :=
      let ⟨u0, hu0⟩ := hU; ⟨_, u0, hu0, rfl⟩
    have hterm_bd : ∀ u ∈ U, |∑ b : Fin M, rsign (ε b) * (φ (f u (p.1 b)) - φ (f u (p.2 b)))| ≤
        (M : ℝ) * (2 * Cφ) := by
      intro u hu
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      calc ∑ b : Fin M, |rsign (ε b) * (φ (f u (p.1 b)) - φ (f u (p.2 b)))|
          ≤ ∑ _b : Fin M, (2 * Cφ) := by
            refine sum_le_sum fun b _ => ?_
            have hrs : |rsign (ε b)| = 1 := by cases ε b <;> simp [rsign]
            rw [abs_mul, hrs, one_mul]
            linarith [abs_sub (φ (f u (p.1 b))) (φ (f u (p.2 b))), hφ_bd u hu (p.1 b), hφ_bd u hu (p.2 b)]
        _ = (M : ℝ) * (2 * Cφ) := by simp [Finset.sum_const, nsmul_eq_mul]
    have hbdd : BddAbove {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε b) * (φ (f u (p.1 b)) - φ (f u (p.2 b)))} :=
      ⟨(M : ℝ) * (2 * Cφ), by rintro _ ⟨u, hu, rfl⟩; exact (abs_le.mp (hterm_bd u hu)).2⟩
    constructor
    · obtain ⟨u0, hu0⟩ := hU
      exact le_trans (abs_le.mp (hterm_bd u0 hu0)).1 (le_csSup hbdd ⟨u0, hu0, rfl⟩)
    · exact csSup_le hne (by rintro _ ⟨u, hu, rfl⟩; exact (abs_le.mp (hterm_bd u hu)).2)
  have hsup4_int : ∀ ε : Fin M → Bool, Integrable (fun z : Fin M → α =>
      sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε b) * φ (f u (z b))}) νM := by
    intro ε
    refine Integrable.of_bound (hsup4_meas ε).aestronglyMeasurable ((M : ℝ) * Cφ)
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_le]
    have hne : {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε b) * φ (f u (z b))}.Nonempty :=
      let ⟨u0, hu0⟩ := hU; ⟨_, u0, hu0, rfl⟩
    have hterm_bd : ∀ u ∈ U, |∑ b : Fin M, rsign (ε b) * φ (f u (z b))| ≤ (M : ℝ) * Cφ := by
      intro u hu
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      calc ∑ b : Fin M, |rsign (ε b) * φ (f u (z b))|
          ≤ ∑ _b : Fin M, Cφ := by
            refine sum_le_sum fun b _ => ?_
            have hrs : |rsign (ε b)| = 1 := by cases ε b <;> simp [rsign]
            rw [abs_mul, hrs, one_mul]; exact hφ_bd u hu (z b)
        _ = (M : ℝ) * Cφ := by simp [Finset.sum_const, nsmul_eq_mul]
    have hbdd : BddAbove {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε b) * φ (f u (z b))} :=
      ⟨(M : ℝ) * Cφ, by rintro _ ⟨u, hu, rfl⟩; exact (abs_le.mp (hterm_bd u hu)).2⟩
    constructor
    · obtain ⟨u0, hu0⟩ := hU
      exact le_trans (abs_le.mp (hterm_bd u0 hu0)).1 (le_csSup hbdd ⟨u0, hu0, rfl⟩)
    · exact csSup_le hne (by rintro _ ⟨u, hu, rfl⟩; exact (abs_le.mp (hterm_bd u hu)).2)
  have hsup2_int : ∀ ε : Fin M → Bool, Integrable (fun z : Fin M → α =>
      sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε b) * f u (z b)}) νM := by
    intro ε
    refine Integrable.of_bound (hsup2_meas ε).aestronglyMeasurable ((M : ℝ) * B0)
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_le]
    have hne : {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε b) * f u (z b)}.Nonempty :=
      let ⟨u0, hu0⟩ := hU; ⟨_, u0, hu0, rfl⟩
    have hterm_bd : ∀ u ∈ U, |∑ b : Fin M, rsign (ε b) * f u (z b)| ≤ (M : ℝ) * B0 := by
      intro u hu
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      calc ∑ b : Fin M, |rsign (ε b) * f u (z b)|
          ≤ ∑ _b : Fin M, B0 := by
            refine sum_le_sum fun b _ => ?_
            have hrs : |rsign (ε b)| = 1 := by cases ε b <;> simp [rsign]
            rw [abs_mul, hrs, one_mul]; exact hB0 u hu (z b)
        _ = (M : ℝ) * B0 := by simp [Finset.sum_const, nsmul_eq_mul]
    have hbdd : BddAbove {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε b) * f u (z b)} :=
      ⟨(M : ℝ) * B0, by rintro _ ⟨u, hu, rfl⟩; exact (abs_le.mp (hterm_bd u hu)).2⟩
    constructor
    · obtain ⟨u0, hu0⟩ := hU
      exact le_trans (abs_le.mp (hterm_bd u0 hu0)).1 (le_csSup hbdd ⟨u0, hu0, rfl⟩)
    · exact csSup_le hne (by rintro _ ⟨u, hu, rfl⟩; exact (abs_le.mp (hterm_bd u hu)).2)
  -- Step 1: Jensen (pull out ghost sample Z')
  let ε0 : Fin M → Bool := fun _ => true
  have hstep1 : ∫ z, sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, (φ (f u (z b)) - ∫ y, φ (f u y) ∂ν)} ∂νM ≤
      ∫ p, sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε0 b) * (φ (f u (p.1 b)) - φ (f u (p.2 b)))}
        ∂(νM.prod νM) := by
    rw [integral_prod _ (hsup3_int ε0)]
    refine integral_mono hsup1_int (hsup3_int ε0).integral_prod_left fun z => ?_
    have hne : {r | ∃ u ∈ U, r = ∑ b : Fin M, (φ (f u (z b)) - ∫ y, φ (f u y) ∂ν)}.Nonempty :=
      let ⟨u0, hu0⟩ := hU; ⟨_, u0, hu0, rfl⟩
    refine csSup_le hne ?_
    rintro _ ⟨u, hu, rfl⟩
    have hghost : ∑ b : Fin M, (φ (f u (z b)) - ∫ y, φ (f u y) ∂ν) =
        ∫ z', ∑ b : Fin M, (φ (f u (z b)) - φ (f u (z' b))) ∂νM := by
      have hint_term : ∀ b : Fin M, Integrable (fun z' : Fin M → α => φ (f u (z b)) - φ (f u (z' b))) νM := by
        intro b
        exact (integrable_const _).sub
          (MeasureTheory.integrable_comp_eval (μ := fun _ : Fin M => ν) (i := b) (hφ_int u hu))
      rw [integral_finset_sum _ (fun b _ => hint_term b)]
      refine sum_congr rfl fun b _ => ?_
      rw [integral_sub (integrable_const _)
        (MeasureTheory.integrable_comp_eval (μ := fun _ : Fin M => ν) (i := b) (hφ_int u hu))]
      change φ (f u (z b)) - ∫ y, φ (f u y) ∂ν =
        (∫ _ : Fin M → α, φ (f u (z b)) ∂Measure.pi (fun _ : Fin M => ν)) -
        (∫ z' : Fin M → α, φ (f u (z' b)) ∂Measure.pi (fun _ : Fin M => ν))
      rw [MeasureTheory.integral_comp_eval (μ := fun _ : Fin M => ν) (i := b) (f := fun y => φ (f u y))
        (hφ_int u hu).aestronglyMeasurable]
      simp
    rw [hghost]
    have hinner_int : Integrable (fun z' =>
        sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε0 b) * (φ (f u (z b)) - φ (f u (z' b)))}) νM := by
      refine Integrable.of_bound ((hsup3_meas ε0).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        ((M : ℝ) * (2 * Cφ)) (ae_of_all _ fun z' => ?_)
      rw [Real.norm_eq_abs, abs_le]
      have hne' : {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε0 b) * (φ (f u (z b)) - φ (f u (z' b)))}.Nonempty :=
        let ⟨u0, hu0⟩ := hU; ⟨_, u0, hu0, rfl⟩
      have hterm_bd : ∀ u' ∈ U, |∑ b : Fin M, rsign (ε0 b) * (φ (f u' (z b)) - φ (f u' (z' b)))| ≤
          (M : ℝ) * (2 * Cφ) := by
        intro u' hu'
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        calc ∑ b : Fin M, |rsign (ε0 b) * (φ (f u' (z b)) - φ (f u' (z' b)))|
            ≤ ∑ _b : Fin M, (2 * Cφ) := sum_le_sum fun b _ => by
              simp only [ε0, rsign, ↓reduceIte, one_mul]
              linarith [abs_sub (φ (f u' (z b))) (φ (f u' (z' b))), hφ_bd u' hu' (z b), hφ_bd u' hu' (z' b)]
          _ = (M : ℝ) * (2 * Cφ) := by simp [Finset.sum_const, nsmul_eq_mul]
      have hbdd' : BddAbove {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε0 b) * (φ (f u (z b)) - φ (f u (z' b)))} :=
        ⟨(M : ℝ) * (2 * Cφ), by rintro _ ⟨u', hu', rfl⟩; exact (abs_le.mp (hterm_bd u' hu')).2⟩
      constructor
      · obtain ⟨u0, hu0⟩ := hU
        exact le_trans (abs_le.mp (hterm_bd u0 hu0)).1 (le_csSup hbdd' ⟨u0, hu0, rfl⟩)
      · exact csSup_le hne' (by rintro _ ⟨u', hu', rfl⟩; exact (abs_le.mp (hterm_bd u' hu')).2)
    refine integral_mono (integrable_finset_sum _ fun b _ =>
      (integrable_const _).sub
        (MeasureTheory.integrable_comp_eval (μ := fun _ : Fin M => ν) (i := b) (hφ_int u hu)))
      hinner_int fun z' => ?_
    have hbdd' : BddAbove {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε0 b) * (φ (f u (z b)) - φ (f u (z' b)))} :=
      ⟨(M : ℝ) * (2 * Cφ), by
        rintro _ ⟨u', hu', rfl⟩
        refine le_trans (le_abs_self _) (le_trans (Finset.abs_sum_le_sum_abs _ _) ?_)
        calc ∑ b : Fin M, |rsign (ε0 b) * (φ (f u' (z b)) - φ (f u' (z' b)))|
            ≤ ∑ _b : Fin M, (2 * Cφ) := sum_le_sum fun b _ => by
              simp only [ε0, rsign, ↓reduceIte, one_mul]
              linarith [abs_sub (φ (f u' (z b))) (φ (f u' (z' b))), hφ_bd u' hu' (z b), hφ_bd u' hu' (z' b)]
          _ = (M : ℝ) * (2 * Cφ) := by simp [Finset.sum_const, nsmul_eq_mul]⟩
    refine le_csSup hbdd' ⟨u, hu, ?_⟩
    refine sum_congr rfl fun b _ => by simp [ε0, rsign]
  -- Step 2: Sign-swap invariance on (νM.prod νM)
  have hswap : ∀ ε : Fin M → Bool,
      ∫ p, sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε0 b) * (φ (f u (p.1 b)) - φ (f u (p.2 b)))}
        ∂(νM.prod νM) =
      ∫ p, sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε b) * (φ (f u (p.1 b)) - φ (f u (p.2 b)))}
        ∂(νM.prod νM) := by
    intro ε
    -- Coordinatewise swap map on (Fin M → α) × (Fin M → α) preserves νM.prod νM
    let sw : (Fin M → α) × (Fin M → α) → (Fin M → α) × (Fin M → α) :=
      fun p => (fun b => if ε b then p.1 b else p.2 b, fun b => if ε b then p.2 b else p.1 b)
    have hsw_meas : Measurable sw := by
      refine Measurable.prodMk ?_ ?_
      · refine measurable_pi_lambda _ fun b => ?_
        by_cases h : ε b
        · simp only [h, ↓reduceIte]; exact (measurable_pi_apply b).comp measurable_fst
        · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact (measurable_pi_apply b).comp measurable_snd
      · refine measurable_pi_lambda _ fun b => ?_
        by_cases h : ε b
        · simp only [h, ↓reduceIte]; exact (measurable_pi_apply b).comp measurable_snd
        · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact (measurable_pi_apply b).comp measurable_fst
    have hsw_mp : MeasurePreserving sw (νM.prod νM) (νM.prod νM) := by
      refine ⟨hsw_meas, ?_⟩
      -- Show map sw (νM.prod νM) = νM.prod νM by checking on rectangles (Set.univ.pi s₁) ×ˢ (Set.univ.pi s₂)
      let e1 : (Fin M → α) × (Fin M → α) ≃ᵐ (Fin M → α × α) := MeasurableEquiv.arrowProdEquivProdArrow α α (Fin M) |>.symm
      -- Simpler: use Measure.prod_eq on measurable rectangles s ×ˢ t, or pi_eq via e1!
      have he1_mp : MeasurePreserving e1 (νM.prod νM) (Measure.pi (fun _ : Fin M => ν.prod ν)) := by
        have h := MeasureTheory.measurePreserving_arrowProdEquivProdArrow (μ := fun _ : Fin M => ν)
          (ν := fun _ : Fin M => ν)
        exact h.symm
      let sw_pi : (Fin M → α × α) → (Fin M → α × α) :=
        fun q b => if ε b then q b else Prod.swap (q b)
      have hsw_pi_mp : MeasurePreserving sw_pi (Measure.pi (fun _ : Fin M => ν.prod ν))
          (Measure.pi (fun _ : Fin M => ν.prod ν)) := by
        have hmap := Measure.pi_map_pi (μ := fun _ : Fin M => ν.prod ν)
          (f := fun b : Fin M => fun x : α × α => if ε b then x else Prod.swap x)
          (fun b => by
            by_cases h : ε b
            · simp only [h, ↓reduceIte]; exact measurable_id.aemeasurable
            · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact measurable_swap.aemeasurable)
        refine ⟨measurable_pi_lambda _ fun b => ?_, ?_⟩
        · by_cases h : ε b
          · simp only [sw_pi, h, ↓reduceIte]; exact measurable_pi_apply b
          · simp only [sw_pi, h, Bool.false_eq_true, ↓reduceIte]
            exact measurable_swap.comp (measurable_pi_apply b)
        · rw [show sw_pi = fun q b => (if ε b then q b else Prod.swap (q b)) from rfl, hmap]
          congr 1; funext b
          by_cases h : ε b
          · simp [h]
          · simp only [h, Bool.false_eq_true, ↓reduceIte]
            exact Measure.prod_swap
      have hcomm : sw = e1.symm ∘ sw_pi ∘ e1 := by
        ext ⟨z1, z2⟩ b
        · by_cases h : ε b <;> simp [sw, sw_pi, e1, h, MeasurableEquiv.arrowProdEquivProdArrow]
        · by_cases h : ε b <;> simp [sw, sw_pi, e1, h, MeasurableEquiv.arrowProdEquivProdArrow]
      rw [hcomm]
      exact (he1_mp.symm.comp (hsw_pi_mp.comp he1_mp)).map_eq
    have hcomp : ∀ p : (Fin M → α) × (Fin M → α),
        sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε0 b) * (φ (f u ((sw p).1 b)) - φ (f u ((sw p).2 b)))} =
        sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε b) * (φ (f u (p.1 b)) - φ (f u (p.2 b)))} := by
      intro p
      congr 1; ext r; simp only [Set.mem_setOf_eq]
      constructor
      · rintro ⟨u, hu, rfl⟩
        refine ⟨u, hu, sum_congr rfl fun b _ => ?_⟩
        cases h : ε b
        · simp [sw, ε0, rsign, h]
        · simp [sw, ε0, rsign, h]
      · rintro ⟨u, hu, rfl⟩
        refine ⟨u, hu, sum_congr rfl fun b _ => ?_⟩
        cases h : ε b
        · simp [sw, ε0, rsign, h]
        · simp [sw, ε0, rsign, h]
    have hint_map := integral_map (μ := νM.prod νM) (φ := sw) hsw_meas.aemeasurable
      (f := fun p => sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε0 b) * (φ (f u (p.1 b)) - φ (f u (p.2 b)))})
      (hsup3_meas ε0).aestronglyMeasurable
    rw [hsw_mp.map_eq] at hint_map
    rw [hint_map]
    simp_rw [hcomp]
  -- Step 3: Triangle inequality on sSup(A - B) ≤ sSup(A) + sSup(-B) and average over ε
  have hstep3 : ∀ ε : Fin M → Bool,
      ∫ p, sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε b) * (φ (f u (p.1 b)) - φ (f u (p.2 b)))}
        ∂(νM.prod νM) ≤
      (∫ z, sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε b) * φ (f u (z b))} ∂νM) +
      (∫ z, sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (!(ε b)) * φ (f u (z b))} ∂νM) := by
    intro ε
    have hpt : ∀ p : (Fin M → α) × (Fin M → α),
        sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε b) * (φ (f u (p.1 b)) - φ (f u (p.2 b)))} ≤
        sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε b) * φ (f u (p.1 b))} +
        sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (!(ε b)) * φ (f u (p.2 b))} := by
      intro p
      have hne : {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε b) * (φ (f u (p.1 b)) - φ (f u (p.2 b)))}.Nonempty :=
        let ⟨u0, hu0⟩ := hU; ⟨_, u0, hu0, rfl⟩
      have hb1 : BddAbove {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε b) * φ (f u (p.1 b))} :=
        ⟨(M : ℝ) * Cφ, by
          rintro _ ⟨u, hu, rfl⟩
          refine le_trans (le_abs_self _) (le_trans (Finset.abs_sum_le_sum_abs _ _) ?_)
          calc ∑ b : Fin M, |rsign (ε b) * φ (f u (p.1 b))|
              ≤ ∑ _b : Fin M, Cφ := sum_le_sum fun b _ => by
                have hrs : |rsign (ε b)| = 1 := by cases ε b <;> simp [rsign]
                rw [abs_mul, hrs, one_mul]; exact hφ_bd u hu (p.1 b)
            _ = (M : ℝ) * Cφ := by simp [Finset.sum_const, nsmul_eq_mul]⟩
      have hb2 : BddAbove {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (!(ε b)) * φ (f u (p.2 b))} :=
        ⟨(M : ℝ) * Cφ, by
          rintro _ ⟨u, hu, rfl⟩
          refine le_trans (le_abs_self _) (le_trans (Finset.abs_sum_le_sum_abs _ _) ?_)
          calc ∑ b : Fin M, |rsign (!(ε b)) * φ (f u (p.2 b))|
              ≤ ∑ _b : Fin M, Cφ := sum_le_sum fun b _ => by
                have hrs : |rsign (!(ε b))| = 1 := by cases ε b <;> simp [rsign]
                rw [abs_mul, hrs, one_mul]; exact hφ_bd u hu (p.2 b)
            _ = (M : ℝ) * Cφ := by simp [Finset.sum_const, nsmul_eq_mul]⟩
      refine csSup_le hne ?_
      rintro _ ⟨u, hu, rfl⟩
      have hsplit : ∑ b : Fin M, rsign (ε b) * (φ (f u (p.1 b)) - φ (f u (p.2 b))) =
          (∑ b : Fin M, rsign (ε b) * φ (f u (p.1 b))) +
          (∑ b : Fin M, rsign (!(ε b)) * φ (f u (p.2 b))) := by
        rw [← Finset.sum_add_distrib]
        refine sum_congr rfl fun b _ => by rw [rsign_not]; ring
      rw [hsplit]
      exact add_le_add (le_csSup hb1 ⟨u, hu, rfl⟩) (le_csSup hb2 ⟨u, hu, rfl⟩)
    have hcomp1 : Integrable (fun p : (Fin M → α) × (Fin M → α) =>
        sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε b) * φ (f u (p.1 b))}) (νM.prod νM) :=
      (hsup4_int ε).comp_fst νM
    have hcomp2 : Integrable (fun p : (Fin M → α) × (Fin M → α) =>
        sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (!(ε b)) * φ (f u (p.2 b))}) (νM.prod νM) :=
      (hsup4_int (fun b => !(ε b))).comp_snd νM
    calc ∫ p, sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε b) * (φ (f u (p.1 b)) - φ (f u (p.2 b)))}
          ∂(νM.prod νM)
        ≤ ∫ p, (sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε b) * φ (f u (p.1 b))} +
            sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (!(ε b)) * φ (f u (p.2 b))})
          ∂(νM.prod νM) := integral_mono (hsup3_int ε) (hcomp1.add hcomp2) hpt
      _ = (∫ p, sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε b) * φ (f u (p.1 b))} ∂(νM.prod νM)) +
          (∫ p, sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (!(ε b)) * φ (f u (p.2 b))} ∂(νM.prod νM)) :=
          integral_add hcomp1 hcomp2
      _ = (∫ z, sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε b) * φ (f u (z b))} ∂νM) +
          (∫ z, sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (!(ε b)) * φ (f u (z b))} ∂νM) := by
          rw [integral_prod _ hcomp1, integral_prod _ hcomp2]
          simp [integral_const]
  -- Average over all 2^M sign vectors ε and apply rademacher_contraction pointwise in z!
  have hcard : ((Finset.univ : Finset (Fin M → Bool)).card : ℝ) = (2 : ℝ) ^ M := by
    simp
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have havg : (2 : ℝ) ^ M *
      ∫ p, sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε0 b) * (φ (f u (p.1 b)) - φ (f u (p.2 b)))}
        ∂(νM.prod νM) ≤
      2 * ∑ ε : Fin M → Bool,
        ∫ z, sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε b) * φ (f u (z b))} ∂νM := by
    calc (2 : ℝ) ^ M *
          ∫ p, sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε0 b) * (φ (f u (p.1 b)) - φ (f u (p.2 b)))}
            ∂(νM.prod νM)
        = ∑ ε : Fin M → Bool,
            ∫ p, sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε b) * (φ (f u (p.1 b)) - φ (f u (p.2 b)))}
              ∂(νM.prod νM) := by
          simp_rw [← hswap]
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ ≤ ∑ ε : Fin M → Bool,
            ((∫ z, sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε b) * φ (f u (z b))} ∂νM) +
             (∫ z, sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (!(ε b)) * φ (f u (z b))} ∂νM)) :=
          sum_le_sum fun ε _ => hstep3 ε
      _ = (∑ ε : Fin M → Bool,
            ∫ z, sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε b) * φ (f u (z b))} ∂νM) +
          (∑ ε : Fin M → Bool,
            ∫ z, sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (!(ε b)) * φ (f u (z b))} ∂νM) :=
          Finset.sum_add_distrib
      _ = 2 * ∑ ε : Fin M → Bool,
            ∫ z, sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε b) * φ (f u (z b))} ∂νM := by
          have hbij : ∑ ε : Fin M → Bool,
              ∫ z, sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (!(ε b)) * φ (f u (z b))} ∂νM =
              ∑ ε : Fin M → Bool,
              ∫ z, sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε b) * φ (f u (z b))} ∂νM := by
            refine Finset.sum_bij (fun ε _ => fun b => !(ε b)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
            · intro ε₁ _ ε₂ _ heq; ext b; have := congrFun heq b; simpa using this
            · intro ε _; exact ⟨fun b => !(ε b), Finset.mem_univ _, by ext b; simp⟩
            · intro _ _; rfl
          rw [hbij]; ring
  have hcontr : ∑ ε : Fin M → Bool,
      ∫ z, sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε b) * φ (f u (z b))} ∂νM ≤
      L * ∑ ε : Fin M → Bool,
      ∫ z, sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε b) * f u (z b)} ∂νM := by
    rw [← integral_finset_sum _ (fun ε _ => hsup4_int ε),
      ← integral_finset_sum _ (fun ε _ => hsup2_int ε), ← integral_const_mul]
    refine integral_mono (integrable_finset_sum _ (fun ε _ => hsup4_int ε))
      ((integrable_finset_sum _ (fun ε _ => hsup2_int ε)).const_mul L) fun z => ?_
    exact rademacher_contraction hU (fun u b => f u (z b)) ⟨B0, fun u hu b => hB0 u hu (z b)⟩ hL hφ
  have hcomb : (2 : ℝ) ^ M *
      ∫ z, sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, (φ (f u (z b)) - ∫ y, φ (f u y) ∂ν)} ∂νM ≤
      2 * L * ∑ ε : Fin M → Bool,
        ∫ z, sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε b) * f u (z b)} ∂νM := by
    calc _ ≤ (2 : ℝ) ^ M *
          ∫ p, sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε0 b) * (φ (f u (p.1 b)) - φ (f u (p.2 b)))}
            ∂(νM.prod νM) := mul_le_mul_of_nonneg_left hstep1 h2pos.le
      _ ≤ 2 * ∑ ε : Fin M → Bool,
            ∫ z, sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε b) * φ (f u (z b))} ∂νM := havg
      _ ≤ 2 * (L * ∑ ε : Fin M → Bool,
            ∫ z, sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε b) * f u (z b)} ∂νM) :=
          mul_le_mul_of_nonneg_left hcontr (by norm_num)
      _ = _ := by ring
  calc ∫ z, sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, (φ (f u (z b)) - ∫ y, φ (f u y) ∂ν)} ∂νM
      = ((2 : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M *
          ∫ z, sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, (φ (f u (z b)) - ∫ y, φ (f u y) ∂ν)} ∂νM) := by
        rw [← mul_assoc, inv_mul_cancel₀ h2pos.ne', one_mul]
    _ ≤ ((2 : ℝ) ^ M)⁻¹ * (2 * L * ∑ ε : Fin M → Bool,
          ∫ z, sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε b) * f u (z b)} ∂νM) :=
        mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr h2pos.le)
    _ = 2 * L * ((2 : ℝ) ^ M)⁻¹ * ∑ ε : Fin M → Bool,
          ∫ z, sSup {r | ∃ u ∈ U, r = ∑ b : Fin M, rsign (ε b) * f u (z b)} ∂νM := by ring

-- Section 5: Median tail bounds (Hoeffding and PowersetCard) on Measure.pi

lemma oddMed_hoeffding_pi {α : Type*} [MeasurableSpace α] (h : ℕ)
    (μ : Fin (2 * h + 1) → Measure α) [∀ b, IsProbabilityMeasure (μ b)]
    (Y : Fin (2 * h + 1) → α → ℝ) (hY : ∀ b, Measurable (Y b))
    {s r : ℝ} (hp : ∀ b, (μ b).real {a | r < |Y b a - s|} ≤ 1 / 4) :
    (Measure.pi μ {z | r < |oddMed h (fun b => Y b (z b)) - s|}).toReal ≤
      Real.exp (-((2 * h + 1 : ℕ) : ℝ) / 8) := by
  classical
  let E : Fin (2 * h + 1) → Set α := fun b => {a | r < |Y b a - s|}
  have hEm : ∀ b, MeasurableSet (E b) := fun b =>
    measurableSet_lt measurable_const
      (continuous_abs.measurable.comp ((hY b).sub (measurable_const (a := s))))
  let I : Fin (2 * h + 1) → (Fin (2 * h + 1) → α) → ℝ :=
    fun b z => (E b).indicator (fun _ => (1 : ℝ)) (z b)
  let p_b : Fin (2 * h + 1) → ℝ := fun b => (μ b).real (E b)
  let X : Fin (2 * h + 1) → (Fin (2 * h + 1) → α) → ℝ := fun b z => I b z - p_b b
  have hI_meas : ∀ b, Measurable (I b) := fun b =>
    (measurable_const.indicator (hEm b)).comp (measurable_pi_apply b)
  have hX_indep : iIndepFun X (Measure.pi μ) := by
    exact ProbabilityTheory.iIndepFun_pi (μ := μ)
      (X := fun b a => (E b).indicator (fun _ => (1 : ℝ)) a - p_b b)
      (fun b => ((measurable_const.indicator (hEm b)).sub measurable_const).aemeasurable)
  have hX_subg : ∀ b ∈ (Finset.univ : Finset (Fin (2 * h + 1))),
      HasSubgaussianMGF (X b) ((1 / 4 : NNReal)) (Measure.pi μ) := by
    intro b _
    have hmean : ∫ z, I b z ∂(Measure.pi μ) = p_b b := by
      have hint : Integrable (fun a => (E b).indicator (fun _ => (1 : ℝ)) a) (μ b) :=
        (integrable_const (1 : ℝ)).indicator (hEm b)
      rw [MeasureTheory.integral_comp_eval (μ := μ) (i := b)
        (f := fun a => (E b).indicator (fun _ => (1 : ℝ)) a) hint.aestronglyMeasurable,
        integral_indicator_const _ (hEm b)]
      simp [p_b, Measure.real]
    have hIcc : ∀ z, I b z ∈ Set.Icc (0 : ℝ) 1 := fun z => by
      dsimp only [I]
      by_cases hz : z b ∈ E b <;> simp [hz]
    have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := Measure.pi μ) (X := I b)
      (a := 0) (b := 1) (hI_meas b).aemeasurable (ae_of_all _ hIcc)
    have hc : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal) = 1 / 4 := by ext; simp; norm_num
    rw [hc] at hsg
    exact hsg.congr (ae_of_all _ fun z => by simp [X, hmean])
  have hsub : {z : Fin (2 * h + 1) → α | r < |oddMed h (fun b => Y b (z b)) - s|} ⊆
      {z | (((2 * h + 1 : ℕ) : ℝ) / 4) ≤ ∑ b : Fin (2 * h + 1), X b z} := by
    intro z hz
    have hcard := abs_oddMed_sub_gt_imp h (fun b => Y b (z b)) s r hz
    have hsumI : ∑ b : Fin (2 * h + 1), I b z =
        ((Finset.univ.filter (fun b => r < |Y b (z b) - s|)).card : ℝ) := by
      have heq : ∀ b : Fin (2 * h + 1), I b z = if r < |Y b (z b) - s| then 1 else 0 := fun b => by
        simp [I, E, Set.indicator]
      simp_rw [heq, Finset.sum_boole]
    have hsumP : ∑ b : Fin (2 * h + 1), p_b b ≤ ((2 * h + 1 : ℕ) : ℝ) / 4 := by
      calc ∑ b : Fin (2 * h + 1), p_b b ≤ ∑ _b : Fin (2 * h + 1), (1 / 4 : ℝ) :=
            sum_le_sum fun b _ => hp b
        _ = ((2 * h + 1 : ℕ) : ℝ) / 4 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hM2 : ((2 * h + 1 : ℕ) : ℝ) / 2 ≤
        ((Finset.univ.filter (fun b => r < |Y b (z b) - s|)).card : ℝ) := by
      have : ((h + 1 : ℕ) : ℝ) ≤ ((Finset.univ.filter (fun b => r < |Y b (z b) - s|)).card : ℝ) := by
        exact_mod_cast hcard
      push_cast at this ⊢
      linarith
    simp only [Set.mem_setOf_eq, X, Finset.sum_sub_distrib, hsumI]
    linarith
  have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hX_indep hX_subg
    (ε := ((2 * h + 1 : ℕ) : ℝ) / 4) (by positivity)
  have hle : (Measure.pi μ).real {z | r < |oddMed h (fun b => Y b (z b)) - s|} ≤
      (Measure.pi μ).real {z | (((2 * h + 1 : ℕ) : ℝ) / 4) ≤ ∑ b : Fin (2 * h + 1), X b z} :=
    ENNReal.toReal_mono (measure_ne_top (Measure.pi μ) _) (measure_mono hsub)
  refine le_trans hle (le_trans hhoeff (Real.exp_le_exp.mpr ?_))
  have hsumc : (∑ _b ∈ (Finset.univ : Finset (Fin (2 * h + 1))), ((1 / 4 : NNReal) : ℝ)) =
      ((2 * h + 1 : ℕ) : ℝ) / 4 := by
    simp [Finset.sum_const, nsmul_eq_mul]; ring
  rw [NNReal.coe_sum, hsumc]
  have hMpos : (0 : ℝ) < ((2 * h + 1 : ℕ) : ℝ) := by positivity
  field_simp
  ring_nf
  linarith

lemma oddMed_powerset_pi {α : Type*} [MeasurableSpace α] (h : ℕ)
    (μ : Fin (2 * h + 1) → Measure α) [∀ b, IsProbabilityMeasure (μ b)]
    (Y : Fin (2 * h + 1) → α → ℝ)
    {s t η : ℝ} (hη : 0 ≤ η) (hp : ∀ b, (μ b).real {a | t < |Y b a - s|} ≤ η) :
    (Measure.pi μ {z | t < |oddMed h (fun b => Y b (z b)) - s|}).toReal ≤
      (4 * η) ^ (((2 * h + 1 : ℕ) : ℝ) / 2) := by
  classical
  by_cases h4η : 1 ≤ 4 * η
  · have hone : 1 ≤ (4 * η) ^ (((2 * h + 1 : ℕ) : ℝ) / 2) := Real.one_le_rpow h4η (by positivity)
    exact le_trans (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)) hone
  have h4ηlt : 4 * η < 1 := not_le.mp h4η
  have hηle1 : η ≤ 1 := by linarith
  let E : Fin (2 * h + 1) → Set α := fun b => {a | t < |Y b a - s|}
  let Pset := Finset.powersetCard (h + 1) (Finset.univ : Finset (Fin (2 * h + 1)))
  have hsub : {z : Fin (2 * h + 1) → α | t < |oddMed h (fun b => Y b (z b)) - s|} ⊆
      ⋃ A ∈ Pset, Set.univ.pi (fun b => if b ∈ A then E b else Set.univ) := by
    intro z hz
    have hcard := abs_oddMed_sub_gt_imp h (fun b => Y b (z b)) s t hz
    obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hcard
    refine Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hAcard⟩) ?_
    intro b _
    dsimp only
    by_cases hb : b ∈ A
    · rw [if_pos hb]; exact (Finset.mem_filter.mp (hAsub hb)).2
    · rw [if_neg hb]; exact Set.mem_univ _
  have hbound : Measure.pi μ {z | t < |oddMed h (fun b => Y b (z b)) - s|} ≤
      ∑ A ∈ Pset, Measure.pi μ (Set.univ.pi (fun b => if b ∈ A then E b else Set.univ)) :=
    le_trans (measure_mono hsub) (measure_biUnion_finset_le _ _)
  have hterm : ∀ A ∈ Pset,
      (Measure.pi μ (Set.univ.pi (fun b => if b ∈ A then E b else Set.univ))).toReal ≤ η ^ (h + 1) := by
    intro A hA
    have hAcard := (Finset.mem_powersetCard.mp hA).2
    rw [Measure.pi_pi, ENNReal.toReal_prod]
    have hprod : ∏ b : Fin (2 * h + 1), (μ b (if b ∈ A then E b else Set.univ)).toReal =
        ∏ b ∈ A, (μ b).real (E b) := by
      rw [← Finset.prod_subset (Finset.subset_univ A)]
      · refine Finset.prod_congr rfl fun b hb => by simp [hb, Measure.real]
      · intro b _ hb; simp [hb]
    rw [hprod]
    calc ∏ b ∈ A, (μ b).real (E b)
        ≤ ∏ _b ∈ A, η := Finset.prod_le_prod (fun b _ => ENNReal.toReal_nonneg) (fun b _ => hp b)
      _ = η ^ (h + 1) := by rw [Finset.prod_const, hAcard]
  have hreal : (Measure.pi μ {z | t < |oddMed h (fun b => Y b (z b)) - s|}).toReal ≤
      ∑ A ∈ Pset, (Measure.pi μ (Set.univ.pi (fun b => if b ∈ A then E b else Set.univ))).toReal := by
    rw [← ENNReal.toReal_sum (fun A _ => measure_ne_top (Measure.pi μ) _)]
    exact ENNReal.toReal_mono
      (ENNReal.sum_lt_top.mpr fun A _ => measure_lt_top (Measure.pi μ) _).ne hbound
  have hcard_le : (Pset.card : ℝ) ≤ (2 : ℝ) ^ (2 * h + 1) := by
    have h1 : Pset.card = Nat.choose (2 * h + 1) (h + 1) := by
      simp [Pset, Finset.card_powersetCard]
    have h2 : Nat.choose (2 * h + 1) (h + 1) ≤ 2 ^ (2 * h + 1) := by
      calc Nat.choose (2 * h + 1) (h + 1) ≤
            ∑ k ∈ Finset.range (2 * h + 1 + 1), Nat.choose (2 * h + 1) k :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _)
              (Finset.mem_range.mpr (by omega))
        _ = 2 ^ (2 * h + 1) := Nat.sum_range_choose (2 * h + 1)
    rw [h1]; exact_mod_cast h2
  have hηpow : η ^ (h + 1) ≤ η ^ (((2 * h + 1 : ℕ) : ℝ) / 2) := by
    rcases eq_or_lt_of_le hη with rfl | hηpos
    · rw [zero_pow (Nat.succ_ne_zero h), Real.zero_rpow (by positivity)]
    · rw [← Real.rpow_natCast η (h + 1)]
      refine Real.rpow_le_rpow_of_exponent_ge hηpos hηle1 ?_
      push_cast
      linarith
  calc (Measure.pi μ {z | t < |oddMed h (fun b => Y b (z b)) - s|}).toReal
      ≤ ∑ A ∈ Pset, (Measure.pi μ (Set.univ.pi (fun b => if b ∈ A then E b else Set.univ))).toReal := hreal
    _ ≤ ∑ _A ∈ Pset, η ^ (h + 1) := sum_le_sum hterm
    _ = (Pset.card : ℝ) * η ^ (h + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ (2 * h + 1) * η ^ (((2 * h + 1 : ℕ) : ℝ) / 2) :=
        mul_le_mul hcard_le hηpow (pow_nonneg hη _) (by positivity)
    _ = (4 : ℝ) ^ (((2 * h + 1 : ℕ) : ℝ) / 2) * η ^ (((2 * h + 1 : ℕ) : ℝ) / 2) := by
        congr 1
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
          mul_div_cancel₀ _ (by norm_num), Real.rpow_natCast]
    _ = (4 * η) ^ (((2 * h + 1 : ℕ) : ℝ) / 2) := (Real.mul_rpow (by norm_num) hη).symm

-- Section 6: Bernstein Inequality and Layercake Gamma Moment Integrals

lemma factorial_ge_two_mul_three_pow : ∀ k : ℕ, 2 ≤ k → (2 : ℝ) * 3 ^ (k - 2) ≤ (Nat.factorial k : ℝ)
  | 0, h => absurd h (by omega)
  | 1, h => absurd h (by omega)
  | 2, _ => by norm_num [Nat.factorial]
  | k + 3, _ => by
      have ih := factorial_ge_two_mul_three_pow (k + 2) (by omega)
      rw [show k + 3 - 2 = (k + 2 - 2) + 1 by omega, pow_succ, Nat.factorial_succ, Nat.cast_mul]
      have hk : (3 : ℝ) ≤ ((k + 2 + 1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ k + 2 + 1 by omega)
      have hpos : (0 : ℝ) ≤ 2 * 3 ^ (k + 2 - 2) := by positivity
      calc 2 * (3 ^ (k + 2 - 2) * 3) = 3 * (2 * 3 ^ (k + 2 - 2)) := by ring
        _ ≤ ((k + 2 + 1 : ℕ) : ℝ) * (Nat.factorial (k + 2) : ℝ) :=
            mul_le_mul hk ih hpos (by positivity)

lemma exp_le_bernstein {y M0 lam : ℝ} (hy : |y| ≤ M0) (hlam : 0 ≤ lam) (hM : lam * M0 < 3) :
    Real.exp (lam * y) ≤ 1 + lam * y + lam ^ 2 * y ^ 2 / (2 * (1 - lam * M0 / 3)) := by
  set u := lam * y
  have hu : |u| ≤ lam * M0 := by
    rw [abs_mul, abs_of_nonneg hlam]
    exact mul_le_mul_of_nonneg_left hy hlam
  have hr_lt : |u| / 3 < 1 := by rw [div_lt_one (by norm_num)]; linarith
  have h1m_pos : 0 < 1 - lam * M0 / 3 := by linarith
  have hexp : HasSum (fun n : ℕ => u ^ n / (Nat.factorial n : ℝ)) (Real.exp u) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ℝ u
  have htail := (hasSum_nat_add_iff' 2).mpr hexp
  have hsum2 : ∑ n ∈ Finset.range 2, u ^ n / (Nat.factorial n : ℝ) = 1 + u := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum2] at htail
  have hgeom : HasSum (fun k : ℕ => (u ^ 2 / 2) * (|u| / 3) ^ k)
      ((u ^ 2 / 2) * (1 - |u| / 3)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) hr_lt).mul_left (u ^ 2 / 2)
  have hle_term : ∀ k : ℕ, u ^ (k + 2) / (Nat.factorial (k + 2) : ℝ) ≤
      (u ^ 2 / 2) * (|u| / 3) ^ k := by
    intro k
    have hfac := factorial_ge_two_mul_three_pow (k + 2) (by omega)
    simp only [Nat.add_sub_cancel] at hfac
    calc u ^ (k + 2) / (Nat.factorial (k + 2) : ℝ)
        ≤ |u ^ (k + 2)| / (Nat.factorial (k + 2) : ℝ) :=
          div_le_div_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _)
      _ = u ^ 2 * |u| ^ k / (Nat.factorial (k + 2) : ℝ) := by
          rw [abs_pow, pow_add, sq_abs]; ring
      _ ≤ u ^ 2 * |u| ^ k / (2 * 3 ^ k) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
      _ = (u ^ 2 / 2) * (|u| / 3) ^ k := by rw [div_pow]; ring
  have hle_sum := hasSum_le hle_term htail hgeom
  have hmono : (u ^ 2 / 2) * (1 - |u| / 3)⁻¹ ≤ u ^ 2 / (2 * (1 - lam * M0 / 3)) := by
    rw [← div_eq_mul_inv, div_div]
    refine div_le_div_of_nonneg_left (sq_nonneg u) (by positivity) ?_
    linarith
  have hu2 : u ^ 2 = lam ^ 2 * y ^ 2 := by simp [u]; ring
  rw [hu2] at hmono
  linarith [hle_sum, hmono]

lemma bernstein_avg_pi {α : Type*} [MeasurableSpace α] {N : ℕ} (hN : 0 < N)
    (μ : Fin N → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    (X : Fin N → α → ℝ) (hXm : ∀ i, Measurable (X i))
    {M0 v : ℝ} (hM0 : 0 < M0) (hv : 0 < v)
    (hbd : ∀ i, ∀ᵐ a ∂(μ i), |X i a| ≤ M0)
    (hmean : ∀ i, ∫ a, X i a ∂(μ i) = 0)
    (hvar : ∀ i, ∫ a, (X i a) ^ 2 ∂(μ i) ≤ v)
    {t : ℝ} (ht : 0 < t) :
    (Measure.pi μ {z | t < |(1 / (N : ℝ)) * ∑ i : Fin N, X i (z i)|}).toReal ≤
      2 * Real.exp (-t ^ 2 / (2 * (v / (N : ℝ)) + (2 * M0 / (3 * (N : ℝ))) * t)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hone_side : ∀ (Y : Fin N → α → ℝ), (∀ i, Measurable (Y i)) →
      (∀ i, ∀ᵐ a ∂(μ i), |Y i a| ≤ M0) →
      (∀ i, ∫ a, Y i a ∂(μ i) = 0) →
      (∀ i, ∫ a, (Y i a) ^ 2 ∂(μ i) ≤ v) →
      (Measure.pi μ {z | t < (1 / (N : ℝ)) * ∑ i : Fin N, Y i (z i)}).toReal ≤
        Real.exp (-t ^ 2 / (2 * (v / (N : ℝ)) + (2 * M0 / (3 * (N : ℝ))) * t)) := by
    intro Y hYm hYbd hYmean hYvar
    set V := (N : ℝ) * v
    set u := (N : ℝ) * t
    set lam := u / (V + M0 * u / 3)
    have hV : 0 < V := mul_pos hNpos hv
    have hu : 0 < u := mul_pos hNpos ht
    have hden : 0 < V + M0 * u / 3 := by positivity
    have hlam_pos : 0 < lam := div_pos hu hden
    have hlamM : lam * M0 < 3 := by
      simp only [lam]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
      linarith
    have h1m : 1 - lam * M0 / 3 = V / (V + M0 * u / 3) := by
      simp only [lam]; field_simp; ring
    have h1m_pos : 0 < 1 - lam * M0 / 3 := by linarith
    have hmgf_i : ∀ i : Fin N,
        ∫ a, Real.exp (lam * Y i a) ∂(μ i) ≤
          Real.exp (lam ^ 2 * v / (2 * (1 - lam * M0 / 3))) := by
      intro i
      have hYint : Integrable (Y i) (μ i) :=
        Integrable.of_bound (hYm i).aestronglyMeasurable M0
          (by filter_upwards [hYbd i] with a ha; rwa [Real.norm_eq_abs])
      have hY2int : Integrable (fun a => (Y i a) ^ 2) (μ i) :=
        Integrable.of_bound ((hYm i).pow_const 2).aestronglyMeasurable (M0 ^ 2)
          (by filter_upwards [hYbd i] with a ha
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) ha 2)
      have hexp_int : Integrable (fun a => Real.exp (lam * Y i a)) (μ i) :=
        Integrable.of_bound (Real.continuous_exp.measurable.comp (measurable_const.mul (hYm i))).aestronglyMeasurable
          (Real.exp (lam * M0))
          (by filter_upwards [hYbd i] with a ha
              rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
              exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) ha) hlam_pos.le))
      have hrhs_int : Integrable (fun a => 1 + lam * Y i a +
          lam ^ 2 * (Y i a) ^ 2 / (2 * (1 - lam * M0 / 3))) (μ i) :=
        ((integrable_const 1).add (hYint.const_mul lam)).add
          ((hY2int.const_mul (lam ^ 2)).div_const _)
      have h1 : ∫ a, Real.exp (lam * Y i a) ∂(μ i) ≤
          ∫ a, (1 + lam * Y i a + lam ^ 2 * (Y i a) ^ 2 / (2 * (1 - lam * M0 / 3))) ∂(μ i) := by
        refine integral_mono_ae hexp_int hrhs_int ?_
        filter_upwards [hYbd i] with a ha
        exact exp_le_bernstein ha hlam_pos.le hlamM
      have h2 : ∫ a, (1 + lam * Y i a + lam ^ 2 * (Y i a) ^ 2 / (2 * (1 - lam * M0 / 3))) ∂(μ i) =
          1 + lam ^ 2 * (∫ a, (Y i a) ^ 2 ∂(μ i)) / (2 * (1 - lam * M0 / 3)) := by
        have h_1 : Integrable (fun _ : α => (1 : ℝ)) (μ i) := integrable_const 1
        have h_2 : Integrable (fun a => lam * Y i a) (μ i) := hYint.const_mul lam
        have h_12 : Integrable (fun a => 1 + lam * Y i a) (μ i) := h_1.add h_2
        have h_3 : Integrable (fun a => lam ^ 2 * (Y i a) ^ 2 / (2 * (1 - lam * M0 / 3))) (μ i) :=
          (hY2int.const_mul (lam ^ 2)).div_const _
        rw [integral_add h_12 h_3, integral_add h_1 h_2,
          integral_const, integral_const_mul, hYmean i, integral_div, integral_const_mul]
        simp
      rw [h2] at h1
      have h3 : 1 + lam ^ 2 * (∫ a, (Y i a) ^ 2 ∂(μ i)) / (2 * (1 - lam * M0 / 3)) ≤
          1 + lam ^ 2 * v / (2 * (1 - lam * M0 / 3)) := by
        gcongr
        exact hYvar i
      exact le_trans (le_trans h1 h3) (by linarith [Real.add_one_le_exp (lam ^ 2 * v / (2 * (1 - lam * M0 / 3)))])
    -- Product MGF
    have hprod_eq : ∀ z : Fin N → α,
        Real.exp (lam * ∑ i : Fin N, Y i (z i)) = ∏ i : Fin N, Real.exp (lam * Y i (z i)) := by
      intro z; rw [Finset.mul_sum, Real.exp_sum]
    have hprod_int : Integrable (fun z : Fin N → α => Real.exp (lam * ∑ i : Fin N, Y i (z i)))
        (Measure.pi μ) := by
      have hae : ∀ᵐ z : Fin N → α ∂Measure.pi μ, ∀ i : Fin N, |Y i (z i)| ≤ M0 := by
        rw [ae_all_iff]; intro i
        exact Measure.tendsto_eval_ae_ae (i := i) (hYbd i)
      refine Integrable.of_bound
        (Real.continuous_exp.measurable.comp (measurable_const.mul
          (Finset.measurable_sum Finset.univ fun i _ => (hYm i).comp (measurable_pi_apply i)))).aestronglyMeasurable
        (Real.exp (lam * (N : ℝ) * M0)) ?_
      filter_upwards [hae] with z hz
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      have hsum : ∑ i : Fin N, Y i (z i) ≤ (N : ℝ) * M0 := by
        calc ∑ i : Fin N, Y i (z i) ≤ ∑ _i : Fin N, M0 :=
              sum_le_sum fun i _ => le_trans (le_abs_self _) (hz i)
          _ = (N : ℝ) * M0 := by simp [Finset.sum_const, nsmul_eq_mul]
      nlinarith
    have hset : {z : Fin N → α | t < (1 / (N : ℝ)) * ∑ i : Fin N, Y i (z i)} =
        {z | Real.exp (lam * u) < Real.exp (lam * ∑ i : Fin N, Y i (z i))} := by
      ext z
      simp only [Set.mem_setOf_eq, Real.exp_lt_exp, u]
      constructor <;> intro h
      · refine mul_lt_mul_of_pos_left ?_ hlam_pos
        have := mul_lt_mul_of_pos_left h hNpos
        rw [← mul_assoc, mul_one_div_cancel hNpos.ne', one_mul] at this
        exact this
      · have h1 := lt_of_mul_lt_mul_left h hlam_pos.le
        have h2 := mul_lt_mul_of_pos_left h1 (one_div_pos.mpr hNpos)
        rw [← mul_assoc, one_div_mul_cancel hNpos.ne', one_mul] at h2
        exact h2
    rw [hset]
    have hmark := markov_real' (μ := Measure.pi μ) hprod_int
      (ae_of_all _ fun _ => (Real.exp_pos _).le) (Real.exp_pos (lam * u))
    have hprod_le : ∫ z, Real.exp (lam * ∑ i : Fin N, Y i (z i)) ∂Measure.pi μ ≤
        Real.exp ((N : ℝ) * (lam ^ 2 * v / (2 * (1 - lam * M0 / 3)))) := by
      simp_rw [hprod_eq]
      rw [MeasureTheory.integral_fintype_prod_eq_prod (f := fun i a => Real.exp (lam * Y i a))]
      calc ∏ i : Fin N, ∫ a, Real.exp (lam * Y i a) ∂(μ i)
          ≤ ∏ _i : Fin N, Real.exp (lam ^ 2 * v / (2 * (1 - lam * M0 / 3))) :=
            Finset.prod_le_prod (fun i _ => integral_nonneg fun _ => (Real.exp_pos _).le)
              (fun i _ => hmgf_i i)
        _ = (Real.exp (lam ^ 2 * v / (2 * (1 - lam * M0 / 3)))) ^ N := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = Real.exp ((N : ℝ) * (lam ^ 2 * v / (2 * (1 - lam * M0 / 3)))) :=
            (Real.exp_nat_mul _ N).symm
    calc (Measure.pi μ {z | Real.exp (lam * u) < Real.exp (lam * ∑ i : Fin N, Y i (z i))}).toReal
        ≤ (∫ z, Real.exp (lam * ∑ i : Fin N, Y i (z i)) ∂Measure.pi μ) / Real.exp (lam * u) := hmark
      _ ≤ Real.exp ((N : ℝ) * (lam ^ 2 * v / (2 * (1 - lam * M0 / 3)))) / Real.exp (lam * u) :=
          div_le_div_of_nonneg_right hprod_le (Real.exp_pos _).le
      _ = Real.exp ((N : ℝ) * (lam ^ 2 * v / (2 * (1 - lam * M0 / 3))) - lam * u) :=
          (Real.exp_sub _ _).symm
      _ = Real.exp (-t ^ 2 / (2 * (v / (N : ℝ)) + (2 * M0 / (3 * (N : ℝ))) * t)) := by
          congr 1
          rw [h1m]
          simp only [lam, V, u]
          field_simp
          ring
  have hpos_side := hone_side X hXm hbd hmean hvar
  have hneg_side := hone_side (fun i a => -X i a) (fun i => (hXm i).neg)
    (fun i => by filter_upwards [hbd i] with a ha; simpa using ha)
    (fun i => by rw [integral_neg, hmean i, neg_zero])
    (fun i => by simpa using hvar i)
  have hunion : {z : Fin N → α | t < |(1 / (N : ℝ)) * ∑ i : Fin N, X i (z i)|} ⊆
      {z | t < (1 / (N : ℝ)) * ∑ i : Fin N, X i (z i)} ∪
      {z | t < (1 / (N : ℝ)) * ∑ i : Fin N, (-X i (z i))} := by
    intro z hz
    simp only [Set.mem_setOf_eq, Set.mem_union] at hz ⊢
    rcases lt_abs.mp hz with h1 | h2
    · exact Or.inl h1
    · refine Or.inr ?_
      rw [Finset.sum_neg_distrib, mul_neg]
      exact h2
  have hle : (Measure.pi μ {z | t < |(1 / (N : ℝ)) * ∑ i : Fin N, X i (z i)|}).toReal ≤
      (Measure.pi μ {z | t < (1 / (N : ℝ)) * ∑ i : Fin N, X i (z i)}).toReal +
      (Measure.pi μ {z | t < (1 / (N : ℝ)) * ∑ i : Fin N, (-X i (z i))}).toReal := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
      (le_trans (measure_mono hunion) (measure_union_le _ _))
  linarith

-- Layercake formula for rpow of bounded nonnegative function
lemma layercake_rpow_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {g : α → ℝ} (hg : Measurable g) (hg_nn : ∀ a, 0 ≤ g a) {B0 : ℝ} (hbd : ∀ a, g a ≤ B0)
    {q : ℝ} (hq : 0 < q) :
    ∫ a, (g a) ^ q ∂μ = ∫ t in Set.Ioi (0 : ℝ), q * t ^ (q - 1) * μ.real {a | t < g a} := by
  have hint : Integrable (fun a => (g a) ^ q) μ :=
    Integrable.of_bound (hg.pow_const q).aestronglyMeasurable ((max B0 0) ^ q)
      (ae_of_all _ fun a => by
        rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (hg_nn a) q)]
        exact rpow_le_rpow (hg_nn a) (le_trans (hbd a) (le_max_left _ _)) hq.le)
  rw [hint.integral_eq_integral_meas_lt (ae_of_all _ fun a => rpow_nonneg (hg_nn a) q)]
  rw [← MeasureTheory.integral_comp_rpow_Ioi_of_pos (g := fun y => μ.real {a | y < (g a) ^ q}) hq]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have htpos : 0 < t := ht
  simp only [smul_eq_mul]
  congr 2
  ext a
  simp only [Set.mem_setOf_eq]
  constructor
  · intro h
    by_contra hle
    exact not_lt.mpr (rpow_le_rpow (hg_nn a) (not_lt.mp hle) hq.le) h
  · intro h; exact rpow_lt_rpow htpos.le h hq

-- Gamma integrals for Stage 2 Bernstein moment bound
lemma integral_rpow_exp_neg_lin {p B : ℝ} (hp : 0 < p) (hB : 0 < B) :
    ∫ t in Set.Ioi (0 : ℝ), p * t ^ (p - 1) * Real.exp (-t / B) =
      B ^ p * Real.Gamma (p + 1) := by
  have h1 := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ => u ^ (p - 1) * Real.exp (-u)) 0 (one_div_pos.mpr hB)
  rw [mul_zero] at h1
  have hGamma : ∫ u in Set.Ioi (0 : ℝ), u ^ (p - 1) * Real.exp (-u) = Real.Gamma p := by
    rw [Real.Gamma_eq_integral hp]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => mul_comm _ _
  rw [hGamma] at h1
  have hrew : ∀ t ∈ Set.Ioi (0 : ℝ),
      p * t ^ (p - 1) * Real.exp (-t / B) =
      (p * B ^ (p - 1)) * (((1 / B) * t) ^ (p - 1) * Real.exp (-((1 / B) * t))) := by
    intro t ht
    have htpos : 0 < t := ht
    rw [mul_rpow (one_div_nonneg.mpr hB.le) htpos.le, div_rpow zero_le_one hB.le, one_rpow]
    have hmul : B ^ (p - 1) * (1 / B ^ (p - 1)) = 1 := by
      rw [mul_one_div_cancel (rpow_pos_of_pos hB _).ne']
    have hexp : -((1 / B) * t) = -t / B := by ring
    rw [hexp]
    calc p * t ^ (p - 1) * Real.exp (-t / B)
        = p * (B ^ (p - 1) * (1 / B ^ (p - 1))) * t ^ (p - 1) * Real.exp (-t / B) := by
          rw [hmul, mul_one]
      _ = p * B ^ (p - 1) * (1 / B ^ (p - 1) * t ^ (p - 1) * Real.exp (-t / B)) := by ring
  rw [setIntegral_congr_fun measurableSet_Ioi hrew, integral_const_mul, h1]
  simp only [smul_eq_mul, one_div, inv_inv]
  rw [Real.Gamma_add_one hp.ne']
  have hBp : B ^ (p - 1) * B = B ^ p := by
    rw [← rpow_add_one hB.ne', sub_add_cancel]
  calc p * B ^ (p - 1) * (B * Real.Gamma p) = (B ^ (p - 1) * B) * (p * Real.Gamma p) := by ring
    _ = B ^ p * (p * Real.Gamma p) := by rw [hBp]

lemma integral_rpow_exp_neg_sq {p A : ℝ} (hp : 0 < p) (hA : 0 < A) :
    ∫ t in Set.Ioi (0 : ℝ), p * t ^ (p - 1) * Real.exp (-t ^ 2 / A) =
      A ^ (p / 2) * Real.Gamma (p / 2 + 1) := by
  have hlin := integral_rpow_exp_neg_lin (p := p / 2) (B := A) (by positivity) hA
  rw [← MeasureTheory.integral_comp_rpow_Ioi_of_pos
    (g := fun y => (p / 2) * y ^ (p / 2 - 1) * Real.exp (-y / A)) (p := 2) (by norm_num)] at hlin
  rw [← hlin]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have htpos : 0 < t := ht
  simp only [smul_eq_mul]
  rw [← rpow_mul htpos.le]
  have h1 : t ^ (2 - 1 : ℝ) * t ^ (2 * (p / 2 - 1)) = t ^ (p - 1) := by
    rw [← rpow_add htpos]
    congr 1; ring
  have h2 : t ^ (2 : ℝ) = t ^ (2 : ℕ) := rpow_two t
  rw [h2]
  calc p * t ^ (p - 1) * Real.exp (-t ^ 2 / A)
      = 2 * (p / 2) * (t ^ (2 - 1 : ℝ) * t ^ (2 * (p / 2 - 1))) * Real.exp (-t ^ 2 / A) := by
        rw [h1]; ring
    _ = 2 * t ^ (2 - 1 : ℝ) * (p / 2 * t ^ (2 * (p / 2 - 1)) * Real.exp (-t ^ 2 / A)) := by ring

lemma integrableOn_rpow_exp_neg_lin {p B : ℝ} (hp : 0 < p) (hB : 0 < B) :
    IntegrableOn (fun t : ℝ => p * t ^ (p - 1) * Real.exp (-t / B)) (Set.Ioi 0) := by
  have hGamma_int : IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ (p - 1)) (Set.Ioi 0) :=
    Real.GammaIntegral_convergent hp
  have h1 : IntegrableOn (fun t : ℝ => Real.exp (-((1 / B) * t)) * ((1 / B) * t) ^ (p - 1)) (Set.Ioi 0) := by
    have hcomp := MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ => Real.exp (-u) * u ^ (p - 1)) 0 (one_div_pos.mpr hB)
    rw [mul_zero] at hcomp
    exact hcomp.mpr hGamma_int
  have h2 : IntegrableOn (fun t : ℝ => (p * B ^ (p - 1)) *
      (Real.exp (-((1 / B) * t)) * ((1 / B) * t) ^ (p - 1))) (Set.Ioi 0) :=
    h1.const_mul (p * B ^ (p - 1))
  refine h2.congr_fun (fun t ht => ?_) measurableSet_Ioi
  have htpos : 0 < t := ht
  rw [mul_rpow (one_div_nonneg.mpr hB.le) htpos.le, div_rpow zero_le_one hB.le, one_rpow]
  have hmul : B ^ (p - 1) * (1 / B ^ (p - 1)) = 1 :=
    mul_one_div_cancel (rpow_pos_of_pos hB _).ne'
  have hexp : -((1 / B) * t) = -t / B := by ring
  rw [hexp]
  calc p * B ^ (p - 1) * (Real.exp (-t / B) * (1 / B ^ (p - 1) * t ^ (p - 1)))
      = p * (B ^ (p - 1) * (1 / B ^ (p - 1))) * t ^ (p - 1) * Real.exp (-t / B) := by ring
    _ = p * t ^ (p - 1) * Real.exp (-t / B) := by rw [hmul, mul_one]

lemma integrableOn_rpow_exp_neg_sq {p A : ℝ} (hp : 0 < p) (hA : 0 < A) :
    IntegrableOn (fun t : ℝ => p * t ^ (p - 1) * Real.exp (-t ^ 2 / A)) (Set.Ioi 0) := by
  have hlin := integrableOn_rpow_exp_neg_lin (p := p / 2) (B := A) (by positivity) hA
  have hr : IntegrableOn (fun t : ℝ => (2 : ℝ) * (t ^ ((2 : ℝ) - 1) *
      ((p / 2) * (t ^ (2 : ℝ)) ^ (p / 2 - 1) * Real.exp (-(t ^ (2 : ℝ)) / A)))) (Set.Ioi 0) :=
    ((MeasureTheory.integrableOn_Ioi_comp_rpow_iff'
      (fun y : ℝ => (p / 2) * y ^ (p / 2 - 1) * Real.exp (-y / A)) (p := 2) (by norm_num)).mpr hlin).const_mul 2
  refine hr.congr_fun (fun t ht => ?_) measurableSet_Ioi
  have htpos : 0 < t := ht
  rw [← rpow_mul htpos.le]
  have h1 : t ^ (2 - 1 : ℝ) * t ^ (2 * (p / 2 - 1)) = t ^ (p - 1) := by
    rw [← rpow_add htpos]; congr 1; ring
  have h2 : t ^ (2 : ℝ) = t ^ (2 : ℕ) := rpow_two t
  rw [h2]
  calc 2 * (t ^ (2 - 1 : ℝ) * (p / 2 * t ^ (2 * (p / 2 - 1)) * Real.exp (-t ^ 2 / A)))
      = 2 * (p / 2) * (t ^ (2 - 1 : ℝ) * t ^ (2 * (p / 2 - 1))) * Real.exp (-t ^ 2 / A) := by ring
    _ = p * t ^ (p - 1) * Real.exp (-t ^ 2 / A) := by rw [h1]; ring

-- Stage 2 Bernstein moment bound: (E[|V|^p])^(1/p) <= 35 * sqrt(p) * a
lemma bernstein_rpow_moment_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {V : α → ℝ} (hVm : Measurable V)
    {B0 p a : ℝ} (hbd : ∀ z, |V z| ≤ B0) (hp : 2 < p) (ha : 0 < a)
    (htail : ∀ t > 0, μ.real {z | t < |V z|} ≤
      2 * Real.exp (-t ^ 2 / (8 * a ^ 2 + (32 * a / (3 * Real.sqrt p)) * t))) :
    (∫ z, |V z| ^ p ∂μ) ^ (1 / p) ≤ 35 * Real.sqrt p * a := by
  have hp0 : 0 < p := by linarith
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  have hlc : ∫ z, |V z| ^ p ∂μ = ∫ t in Set.Ioi (0 : ℝ), p * t ^ (p - 1) * μ.real {z | t < |V z|} :=
    layercake_rpow_eq (μ := μ) (g := fun z => |V z|) (continuous_abs.measurable.comp hVm)
      (fun _ => abs_nonneg _) hbd hp0
  set A := 16 * a ^ 2
  set B := 64 * a / (3 * Real.sqrt p)
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  have hsplit_tail : ∀ t > 0, μ.real {z | t < |V z|} ≤
      2 * Real.exp (-t ^ 2 / A) + 2 * Real.exp (-t / B) := by
    intro t ht
    refine le_trans (htail t ht) ?_
    have hdenom1 : 0 < 8 * a ^ 2 := by positivity
    have hdenom2 : 0 < (32 * a / (3 * Real.sqrt p)) * t := by positivity
    rcases le_total ((32 * a / (3 * Real.sqrt p)) * t) (8 * a ^ 2) with hle | hge
    · have h1 : Real.exp (-t ^ 2 / (8 * a ^ 2 + (32 * a / (3 * Real.sqrt p)) * t)) ≤
          Real.exp (-t ^ 2 / A) := by
        refine Real.exp_le_exp.mpr ?_
        rw [neg_div, neg_div, neg_le_neg_iff]
        refine div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) ?_
        simp only [A]; linarith
      linarith [Real.exp_pos (-t / B)]
    · have h1 : Real.exp (-t ^ 2 / (8 * a ^ 2 + (32 * a / (3 * Real.sqrt p)) * t)) ≤
          Real.exp (-t / B) := by
        refine Real.exp_le_exp.mpr ?_
        rw [neg_div, neg_div, neg_le_neg_iff]
        have hsum : 8 * a ^ 2 + (32 * a / (3 * Real.sqrt p)) * t ≤
            2 * ((32 * a / (3 * Real.sqrt p)) * t) := by linarith
        have heq : t / B = t ^ 2 / (2 * ((32 * a / (3 * Real.sqrt p)) * t)) := by
          simp only [B]; field_simp; ring
        rw [heq]
        exact div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) hsum
      linarith [Real.exp_pos (-t ^ 2 / A)]
  have hint_sq := (integrableOn_rpow_exp_neg_sq hp0 hA).const_mul 2
  have hint_lin := (integrableOn_rpow_exp_neg_lin hp0 hB).const_mul 2
  have hint_lhs : IntegrableOn (fun t : ℝ => p * t ^ (p - 1) * μ.real {z | t < |V z|}) (Set.Ioi 0) := by
    have hmeas : Measurable (fun t : ℝ => p * t ^ (p - 1) * μ.real {z | t < |V z|}) := by
      refine (measurable_const.mul (measurable_id.pow_const (p - 1))).mul ?_
      exact Measurable.ennreal_toReal
        (Antitone.measurable fun s t hst => measure_mono fun z hz => lt_of_le_of_lt hst hz)
    refine Integrable.mono' (hint_sq.add hint_lin) hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htpos : 0 < t := ht
    have hnn : 0 ≤ p * t ^ (p - 1) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn measureReal_nonneg)]
    show p * t ^ (p - 1) * μ.real {z | t < |V z|} ≤
      2 * (p * t ^ (p - 1) * Real.exp (-t ^ 2 / A)) +
      2 * (p * t ^ (p - 1) * Real.exp (-t / B))
    calc p * t ^ (p - 1) * μ.real {z | t < |V z|}
        ≤ p * t ^ (p - 1) * (2 * Real.exp (-t ^ 2 / A) + 2 * Real.exp (-t / B)) :=
          mul_le_mul_of_nonneg_left (hsplit_tail t htpos) hnn
      _ = 2 * (p * t ^ (p - 1) * Real.exp (-t ^ 2 / A)) +
          2 * (p * t ^ (p - 1) * Real.exp (-t / B)) := by ring
  have hmom_le : ∫ z, |V z| ^ p ∂μ ≤
      2 * (A ^ (p / 2) * Real.Gamma (p / 2 + 1)) + 2 * (B ^ p * Real.Gamma (p + 1)) := by
    rw [hlc, ← integral_rpow_exp_neg_sq hp0 hA, ← integral_rpow_exp_neg_lin hp0 hB,
      ← integral_const_mul, ← integral_const_mul, ← integral_add hint_sq hint_lin]
    refine setIntegral_mono_on hint_lhs (hint_sq.add hint_lin) measurableSet_Ioi fun t ht => ?_
    have htpos : 0 < t := ht
    have hnn : 0 ≤ p * t ^ (p - 1) := mul_nonneg hp0.le (rpow_nonneg htpos.le _)
    calc p * t ^ (p - 1) * μ.real {z | t < |V z|}
        ≤ p * t ^ (p - 1) * (2 * Real.exp (-t ^ 2 / A) + 2 * Real.exp (-t / B)) :=
          mul_le_mul_of_nonneg_left (hsplit_tail t ht) hnn
      _ = 2 * (p * t ^ (p - 1) * Real.exp (-t ^ 2 / A)) +
          2 * (p * t ^ (p - 1) * Real.exp (-t / B)) := by ring
  -- Apply Lemma U3: Gamma(p/2 + 1) ≤ (p/2)^(p/2) and Gamma(p + 1) ≤ p^p
  have hG1 : Real.Gamma (p / 2 + 1) ≤ (p / 2) ^ (p / 2) :=
    gamma_add_one_le_rpow (by linarith)
  have hG2 : Real.Gamma (p + 1) ≤ p ^ p :=
    gamma_add_one_le_rpow (by linarith)
  have hterm1 : A ^ (p / 2) * Real.Gamma (p / 2 + 1) ≤ (2 * Real.sqrt 2 * Real.sqrt p * a) ^ p := by
    calc A ^ (p / 2) * Real.Gamma (p / 2 + 1)
        ≤ A ^ (p / 2) * (p / 2) ^ (p / 2) :=
          mul_le_mul_of_nonneg_left hG1 (rpow_nonneg hA.le _)
      _ = (A * (p / 2)) ^ (p / 2) := (mul_rpow hA.le (by positivity)).symm
      _ = ((2 * Real.sqrt 2 * Real.sqrt p * a) ^ (2 : ℝ)) ^ (p / 2) := by
          congr 1
          rw [rpow_two]
          simp only [A]
          have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have hsqp : (Real.sqrt p) ^ 2 = p := Real.sq_sqrt hp0.le
          calc 16 * a ^ 2 * (p / 2) = 4 * 2 * p * a ^ 2 := by ring
            _ = 4 * (Real.sqrt 2) ^ 2 * (Real.sqrt p) ^ 2 * a ^ 2 := by rw [hsq2, hsqp]
            _ = (2 * Real.sqrt 2 * Real.sqrt p * a) ^ 2 := by ring
      _ = (2 * Real.sqrt 2 * Real.sqrt p * a) ^ p := by
          rw [← rpow_mul (by positivity)]; congr 1; ring
  have hterm2 : B ^ p * Real.Gamma (p + 1) ≤ (64 / 3 * Real.sqrt p * a) ^ p := by
    calc B ^ p * Real.Gamma (p + 1)
        ≤ B ^ p * p ^ p := mul_le_mul_of_nonneg_left hG2 (rpow_nonneg hB.le _)
      _ = (B * p) ^ p := (mul_rpow hB.le hp0.le).symm
      _ = (64 / 3 * Real.sqrt p * a) ^ p := by
          congr 1
          simp only [B]
          have hsqp : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp0.le
          field_simp
          nlinarith
  have h2rpow : (2 : ℝ) ^ (1 / p) ≤ Real.sqrt 2 := by
    rw [Real.sqrt_eq_rpow]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    rw [one_div_le_one_div hp0 (by norm_num)]
    linarith
  have hinv_le1 : 1 / p ≤ 1 := by rw [div_le_one hp0]; linarith
  have h1 : (∫ z, |V z| ^ p ∂μ) ^ (1 / p) ≤
      (2 * (2 * Real.sqrt 2 * Real.sqrt p * a) ^ p + 2 * (64 / 3 * Real.sqrt p * a) ^ p) ^ (1 / p) := by
    refine rpow_le_rpow (integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) _) ?_ (by positivity)
    linarith [hmom_le, hterm1, hterm2]
  have h2 := rpow_add_le_add_rpow
    (show 0 ≤ 2 * (2 * Real.sqrt 2 * Real.sqrt p * a) ^ p by positivity)
    (show 0 ≤ 2 * (64 / 3 * Real.sqrt p * a) ^ p by positivity)
    (by positivity : 0 ≤ 1 / p) hinv_le1
  have hr1 : (2 * (2 * Real.sqrt 2 * Real.sqrt p * a) ^ p) ^ (1 / p) ≤
      4 * Real.sqrt p * a := by
    rw [mul_rpow (by norm_num) (rpow_nonneg (by positivity) p),
      ← rpow_mul (by positivity), mul_one_div_cancel hp0.ne', rpow_one]
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc (2 : ℝ) ^ (1 / p) * (2 * Real.sqrt 2 * Real.sqrt p * a)
        ≤ Real.sqrt 2 * (2 * Real.sqrt 2 * Real.sqrt p * a) :=
          mul_le_mul_of_nonneg_right h2rpow (by positivity)
      _ = 2 * (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt p * a := by ring
      _ = 4 * Real.sqrt p * a := by rw [hsq2]; ring
  have hr2 : (2 * (64 / 3 * Real.sqrt p * a) ^ p) ^ (1 / p) ≤
      31 * Real.sqrt p * a := by
    rw [mul_rpow (by norm_num) (rpow_nonneg (by positivity) p),
      ← rpow_mul (by positivity), mul_one_div_cancel hp0.ne', rpow_one]
    have hsq2 : Real.sqrt 2 < 1.42 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    calc (2 : ℝ) ^ (1 / p) * (64 / 3 * Real.sqrt p * a)
        ≤ Real.sqrt 2 * (64 / 3 * Real.sqrt p * a) :=
          mul_le_mul_of_nonneg_right h2rpow (by positivity)
      _ ≤ 1.42 * (64 / 3 * Real.sqrt p * a) :=
          mul_le_mul_of_nonneg_right hsq2.le (by positivity)
      _ ≤ 31 * Real.sqrt p * a := by
          have hpa : 0 ≤ Real.sqrt p * a := by positivity
          nlinarith
  linarith [le_trans h1 h2, hr1, hr2]

end

-- ============================================================================
-- Part 3A: Schedule Packing, Lugosi-Mendelson Estimator (Lemma U2), and Head MoM (Lemma U4)
-- ============================================================================

section
open Finset Real MeasureTheory ProbabilityTheory
open scoped ENNReal

-- Section 1: Schedule packing utility (decoupling sample counts from Fin Tmax)

lemma sum_counts_le_Tmax {K J : ℕ} (hJ : 0 < J) {B : ℝ} {c : Fin J → ℝ} (hc : ∀ j, 0 < c j)
    (σ2 : Fin K → Fin J → ℝ) (n : Fin K → ℕ)
    (hcost : ∑ k : Fin K, cStar hJ c σ2 k * (n k : ℝ) ≤ B) :
    ∑ k : Fin K, n k ≤ Tmax hJ B c := by
  have hcmin : 0 < cMin hJ c := cMin_pos hJ hc
  unfold Tmax
  refine Nat.le_floor ?_
  rw [le_div_iff₀ hcmin, Nat.cast_sum, Finset.sum_mul]
  refine le_trans ?_ hcost
  refine sum_le_sum fun k _ => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (cMin_le hJ c (jStar hJ c σ2 k)) (Nat.cast_nonneg _)

def cumOffset {K : ℕ} (n : Fin K → ℕ) (k : Fin K) : ℕ :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin K => r.1 < k.1), n r

lemma cumOffset_add_lt {K : ℕ} (n : Fin K → ℕ) (k : Fin K) (i : Fin (n k)) :
    cumOffset n k + i.1 < ∑ r : Fin K, n r := by
  have hsub : insert k (Finset.univ.filter (fun r : Fin K => r.1 < k.1)) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hnotmem : k ∉ Finset.univ.filter (fun r : Fin K => r.1 < k.1) := by simp
  have hle : n k + cumOffset n k ≤ ∑ r : Fin K, n r := by
    calc n k + cumOffset n k
        = ∑ r ∈ insert k (Finset.univ.filter (fun r : Fin K => r.1 < k.1)), n r := by
          rw [Finset.sum_insert hnotmem]; rfl
      _ ≤ ∑ r : Fin K, n r := Finset.sum_le_sum_of_subset hsub
  omega

lemma cumOffset_le_of_lt {K : ℕ} (n : Fin K → ℕ) {k₁ k₂ : Fin K} (h : k₁.1 < k₂.1) :
    cumOffset n k₁ + n k₁ ≤ cumOffset n k₂ := by
  have hsub : insert k₁ (Finset.univ.filter (fun r : Fin K => r.1 < k₁.1)) ⊆
      Finset.univ.filter (fun r : Fin K => r.1 < k₂.1) := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    rcases hr with rfl | hr
    · exact h
    · omega
  have hnotmem : k₁ ∉ Finset.univ.filter (fun r : Fin K => r.1 < k₁.1) := by simp
  calc cumOffset n k₁ + n k₁
      = ∑ r ∈ insert k₁ (Finset.univ.filter (fun r : Fin K => r.1 < k₁.1)), n r := by
        rw [Finset.sum_insert hnotmem, add_comm]; rfl
    _ ≤ cumOffset n k₂ := Finset.sum_le_sum_of_subset hsub

def packIdx {K J : ℕ} (hJ : 0 < J) {B : ℝ} {c : Fin J → ℝ} (n : Fin K → ℕ)
    (hsum : ∑ k : Fin K, n k ≤ Tmax hJ B c) (k : Fin K) (i : Fin (n k)) :
    Fin (Tmax hJ B c) :=
  ⟨cumOffset n k + i.1, lt_of_lt_of_le (cumOffset_add_lt n k i) hsum⟩

lemma packIdx_injective {K J : ℕ} (hJ : 0 < J) {B : ℝ} {c : Fin J → ℝ} (n : Fin K → ℕ)
    (hsum : ∑ k : Fin K, n k ≤ Tmax hJ B c) :
    Function.Injective (fun p : Σ k : Fin K, Fin (n k) => packIdx hJ n hsum p.1 p.2) := by
  rintro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ heq
  have hval : cumOffset n k₁ + i₁.1 = cumOffset n k₂ + i₂.1 := congrArg Fin.val heq
  rcases lt_trichotomy k₁.1 k₂.1 with hlt | heqk | hgt
  · have := cumOffset_le_of_lt n hlt; omega
  · have hk : k₁ = k₂ := Fin.ext heqk
    subst hk
    have hi : i₁ = i₂ := Fin.ext (by omega)
    subst hi; rfl
  · have := cumOffset_le_of_lt n hgt; omega

def packSched {K J : ℕ} (hJ : 0 < J) {B : ℝ} {c : Fin J → ℝ} (σ2 : Fin K → Fin J → ℝ)
    (n : Fin K → ℕ) (hsum : ∑ k : Fin K, n k ≤ Tmax hJ B c) :
    Fin (Tmax hJ B c) → QueryAction K J := by
  classical
  exact fun t =>
    if h : ∃ p : Σ k : Fin K, Fin (n k), packIdx hJ n hsum p.1 p.2 = t then
      .ask (Classical.choose h).1 (jStar hJ c σ2 (Classical.choose h).1)
    else .stop

lemma packSched_apply_packIdx {K J : ℕ} (hJ : 0 < J) {B : ℝ} {c : Fin J → ℝ}
    (σ2 : Fin K → Fin J → ℝ) (n : Fin K → ℕ)
    (hsum : ∑ k : Fin K, n k ≤ Tmax hJ B c) (k : Fin K) (i : Fin (n k)) :
    packSched hJ σ2 n hsum (packIdx hJ n hsum k i) = .ask k (jStar hJ c σ2 k) := by
  classical
  unfold packSched
  have hex : ∃ p : Σ k' : Fin K, Fin (n k'), packIdx hJ n hsum p.1 p.2 = packIdx hJ n hsum k i :=
    ⟨⟨k, i⟩, rfl⟩
  rw [dif_pos hex]
  have hp : Classical.choose hex = ⟨k, i⟩ :=
    packIdx_injective hJ n hsum (Classical.choose_spec hex)
  rw [hp]

lemma packSched_cost {K J : ℕ} (hJ : 0 < J) {B : ℝ} {c : Fin J → ℝ}
    (σ2 : Fin K → Fin J → ℝ) (n : Fin K → ℕ)
    (hsum : ∑ k : Fin K, n k ≤ Tmax hJ B c) :
    ∑ t : Fin (Tmax hJ B c), stepCost c (packSched hJ σ2 n hsum t) =
      ∑ k : Fin K, cStar hJ c σ2 k * (n k : ℝ) := by
  classical
  let img := Finset.univ.image (fun p : Σ k : Fin K, Fin (n k) => packIdx hJ n hsum p.1 p.2)
  have hzero : ∀ t : Fin (Tmax hJ B c), t ∉ img → stepCost c (packSched hJ σ2 n hsum t) = 0 := by
    intro t ht
    unfold packSched
    have hnex : ¬ ∃ p : Σ k : Fin K, Fin (n k), packIdx hJ n hsum p.1 p.2 = t := by
      rintro ⟨p, hp⟩
      exact ht (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hp⟩)
    rw [dif_neg hnex]; rfl
  rw [← Finset.sum_subset (Finset.subset_univ img) (fun t _ ht => hzero t ht)]
  rw [Finset.sum_image (fun p₁ _ p₂ _ h => packIdx_injective hJ n hsum h)]
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun k _ => ?_
  have hterm : ∀ i : Fin (n k), stepCost c (packSched hJ σ2 n hsum (packIdx hJ n hsum k i)) =
      cStar hJ c σ2 k := fun i => by
    rw [packSched_apply_packIdx]; rfl
  simp [hterm, Finset.sum_const, nsmul_eq_mul, mul_comm]

lemma measure_pi_curry_eq {K : ℕ} (n : Fin K → ℕ) (ν : Fin K → Measure ℝ)
    [∀ k, IsProbabilityMeasure (ν k)] :
    (Measure.pi (fun p : Σ k : Fin K, Fin (n k) => ν p.1)).map
      (MeasurableEquiv.piCurry (fun _ _ => ℝ)) =
    Measure.pi (fun k : Fin K => Measure.pi (fun _ : Fin (n k) => ν k)) := by
  let e : ((p : Σ k : Fin K, Fin (n k)) → ℝ) ≃ᵐ ((k : Fin K) → Fin (n k) → ℝ) :=
    MeasurableEquiv.piCurry (fun _ _ => ℝ)
  have hinv : (Measure.pi (fun k : Fin K => Measure.pi (fun _ : Fin (n k) => ν k))).map e.symm =
      Measure.pi (fun p : Σ k : Fin K, Fin (n k) => ν p.1) := by
    symm
    refine Measure.pi_eq fun u hu => ?_
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hu)]
    have hpre : e.symm ⁻¹' Set.univ.pi u =
        Set.univ.pi (fun k : Fin K => Set.univ.pi (fun i : Fin (n k) => u ⟨k, i⟩)) := by
      ext X
      simp only [Set.mem_preimage, Set.mem_univ_pi]
      constructor
      · intro h k i; exact h ⟨k, i⟩
      · intro h ⟨k, i⟩; exact h k i
    rw [hpre, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    rw [Fintype.prod_sigma]
  rw [← hinv, Measure.map_map e.measurable e.symm.measurable]
  have hcomp : (⇑e ∘ ⇑e.symm) = id := by ext X k i; rfl
  rw [hcomp, Measure.map_id]

lemma achievableRadius_of_packed_est {K J : ℕ} (hJ : 0 < J) {R B : ℝ} {c : Fin J → ℝ}
    (hc : ∀ j, 0 < c j) {σ2 : Fin K → Fin J → ℝ} {p : LpParam} {δ r : ℝ} (hr : 0 ≤ r)
    (n : Fin K → ℕ)
    (hcost : ∑ k : Fin K, cStar hJ c σ2 k * (n k : ℝ) ≤ B)
    (est : ((k : Fin K) → Fin (n k) → ℝ) → (Fin K → ℝ))
    (hest : Measurable est)
    (hfail : ∀ P : ModelInstance σ2 R,
      (Measure.pi (fun k : Fin K => Measure.pi (fun _ : Fin (n k) => P.law k (jStar hJ c σ2 k)))
        {X | r < lpNorm p (est X - P.mean)}).toReal ≤ δ) :
    AchievableRadius hJ R B c σ2 p δ r := by
  classical
  have hsum := sum_counts_le_Tmax hJ hc σ2 n hcost
  let sched := packSched hJ σ2 n hsum
  have hsched_cost : ∑ t : Fin (Tmax hJ B c), stepCost c (sched t) ≤ B := by
    rw [packSched_cost]; exact hcost
  let extract : (Fin (Tmax hJ B c) → ℝ) → ((k : Fin K) → Fin (n k) → ℝ) :=
    fun x k i => x (packIdx hJ n hsum k i)
  have hextract_meas : Measurable extract :=
    measurable_pi_lambda _ fun k => measurable_pi_lambda _ fun i =>
      measurable_pi_apply (packIdx hJ n hsum k i)
  refine ⟨hr, nonAdaptiveAlg sched hsched_cost (est ∘ extract) (hest.comp hextract_meas), fun P => ?_⟩
  rw [failProb_nonadaptive_eq]
  set μ_t : Fin (Tmax hJ B c) → Measure ℝ := fun t => oracleKernel P (sched t)
  set μ_X : (k : Fin K) → Measure (Fin (n k) → ℝ) :=
    fun k => Measure.pi (fun _ : Fin (n k) => P.law k (jStar hJ c σ2 k))
  haveI : ∀ t, IsProbabilityMeasure (μ_t t) := fun t =>
    (oracleKernel_isMarkov P).isProbabilityMeasure (sched t)
  haveI : ∀ k, IsProbabilityMeasure (μ_X k) := fun k => inferInstance
  have hsigma : (Measure.pi μ_t).map
      (fun x (p : Σ k : Fin K, Fin (n k)) => x (packIdx hJ n hsum p.1 p.2)) =
      Measure.pi (fun p : Σ k : Fin K, Fin (n k) => P.law p.1 (jStar hJ c σ2 p.1)) := by
    symm
    refine Measure.pi_eq fun u hu => ?_
    have hmeas_p : Measurable (fun x : Fin (Tmax hJ B c) → ℝ =>
        fun p : Σ k : Fin K, Fin (n k) => x (packIdx hJ n hsum p.1 p.2)) :=
      measurable_pi_lambda _ fun p => measurable_pi_apply _
    rw [Measure.map_apply hmeas_p (MeasurableSet.univ_pi hu)]
    let rect : Fin (Tmax hJ B c) → Set ℝ := fun t =>
      if h : ∃ p : Σ k : Fin K, Fin (n k), packIdx hJ n hsum p.1 p.2 = t then
        u (Classical.choose h)
      else Set.univ
    have hpre : (fun x : Fin (Tmax hJ B c) → ℝ =>
        fun p : Σ k : Fin K, Fin (n k) => x (packIdx hJ n hsum p.1 p.2)) ⁻¹' Set.univ.pi u =
        Set.univ.pi rect := by
      ext x
      simp only [Set.mem_preimage, Set.mem_univ_pi]
      constructor
      · intro hx t
        dsimp only [rect]
        split_ifs with h
        · have hc_eq : packIdx hJ n hsum (Classical.choose h).1 (Classical.choose h).2 = t :=
            Classical.choose_spec h
          have hx1 := hx (Classical.choose h)
          rwa [hc_eq] at hx1
        · exact Set.mem_univ _
      · intro hx p
        have h1 := hx (packIdx hJ n hsum p.1 p.2)
        dsimp only [rect] at h1
        have hex : ∃ q : Σ k : Fin K, Fin (n k), packIdx hJ n hsum q.1 q.2 = packIdx hJ n hsum p.1 p.2 :=
          ⟨p, rfl⟩
        rw [dif_pos hex] at h1
        have hq : Classical.choose hex = p := packIdx_injective hJ n hsum (Classical.choose_spec hex)
        rwa [hq] at h1
    rw [hpre, Measure.pi_pi]
    let img := Finset.univ.image (fun p : Σ k : Fin K, Fin (n k) => packIdx hJ n hsum p.1 p.2)
    have hone : ∀ t : Fin (Tmax hJ B c), t ∉ img → μ_t t (rect t) = 1 := by
      intro t ht
      have hnex : ¬ ∃ p : Σ k : Fin K, Fin (n k), packIdx hJ n hsum p.1 p.2 = t := by
        rintro ⟨p, hp⟩; exact ht (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hp⟩)
      dsimp only [rect]
      rw [dif_neg hnex]
      exact measure_univ
    rw [← Finset.prod_subset (Finset.subset_univ img) (fun t _ ht => hone t ht)]
    rw [Finset.prod_image (fun p₁ _ p₂ _ h => packIdx_injective hJ n hsum h)]
    refine Finset.prod_congr rfl fun p _ => ?_
    have hex : ∃ q : Σ k : Fin K, Fin (n k), packIdx hJ n hsum q.1 q.2 = packIdx hJ n hsum p.1 p.2 :=
      ⟨p, rfl⟩
    have hq : Classical.choose hex = p := packIdx_injective hJ n hsum (Classical.choose_spec hex)
    simp only [rect, dif_pos hex, hq, μ_t, sched, packSched_apply_packIdx, oracleKernel]
    rfl
  let eCurry : ((p : Σ k : Fin K, Fin (n k)) → ℝ) ≃ᵐ ((k : Fin K) → Fin (n k) → ℝ) :=
    MeasurableEquiv.piCurry (fun _ _ => ℝ)
  have hcurry_mp : (Measure.pi (fun p : Σ k : Fin K, Fin (n k) => P.law p.1 (jStar hJ c σ2 p.1))).map
      eCurry = Measure.pi μ_X :=
    measure_pi_curry_eq n (fun k => P.law k (jStar hJ c σ2 k))
  have hcomp : extract = eCurry ∘ (fun x (p : Σ k : Fin K, Fin (n k)) => x (packIdx hJ n hsum p.1 p.2)) := rfl
  have hpush : (Measure.pi μ_t).map extract = Measure.pi μ_X := by
    rw [hcomp, ← Measure.map_map eCurry.measurable
      (measurable_pi_lambda _ fun p => measurable_pi_apply _), hsigma, hcurry_mp]
  have hmeas_set : MeasurableSet {X : (k : Fin K) → Fin (n k) → ℝ | r < lpNorm p (est X - P.mean)} :=
    measurableSet_lt measurable_const ((measurable_lpNorm p).comp (hest.sub measurable_const))
  have hmeas_eq : Measure.pi μ_t {x | r < lpNorm p ((est ∘ extract) x - P.mean)} =
      Measure.pi μ_X {X | r < lpNorm p (est X - P.mean)} := by
    rw [← hpush, Measure.map_apply hextract_meas hmeas_set]
    rfl
  rw [hmeas_eq]
  exact hfail P

-- Section 2: Countable dense rational approximation of dualBallOn and measurability of sSup

lemma exists_rat_approx_dualBall {K : ℕ} (p : LpParam) (S : Finset (Fin K))
    {u : Fin K → ℝ} (hu : u ∈ dualBallOn p S) (n : ℕ) :
    ∃ q : Fin K → ℚ, (fun k => (q k : ℝ)) ∈ dualBallOn p S ∧
      ∀ k, |(q k : ℝ) - u k| ≤ 1 / ((n : ℝ) + 1) := by
  have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let m : Fin K → ℕ := fun k => Nat.floor (|u k| * ((n : ℝ) + 1))
  let q : Fin K → ℚ := fun k =>
    if 0 ≤ u k then (m k : ℚ) / ((n + 1 : ℕ) : ℚ) else -((m k : ℚ) / ((n + 1 : ℕ) : ℚ))
  have hq_abs : ∀ k, |(q k : ℝ)| = (m k : ℝ) / ((n : ℝ) + 1) := by
    intro k
    dsimp only [q]
    split_ifs
    · push_cast; rw [abs_of_nonneg (by positivity)]
    · push_cast; rw [abs_neg, abs_of_nonneg (by positivity)]
  have hq_le : ∀ k, |(q k : ℝ)| ≤ |u k| := by
    intro k
    rw [hq_abs k, div_le_iff₀ hnpos]
    exact Nat.floor_le (mul_nonneg (abs_nonneg _) hnpos.le)
  refine ⟨q, ⟨fun k hk => ?_, ?_⟩, fun k => ?_⟩
  · have hu0 : u k = 0 := hu.1 k hk
    have hle := hq_le k
    rw [hu0, abs_zero] at hle
    exact abs_nonpos_iff.mp hle
  · exact le_trans (lpNormOn_mono_abs (dualExp p) S (fun k _ => hq_le k)) hu.2
  · have hfl1 : (m k : ℝ) ≤ |u k| * ((n : ℝ) + 1) :=
      Nat.floor_le (mul_nonneg (abs_nonneg _) hnpos.le)
    have hfl2 : |u k| * ((n : ℝ) + 1) < (m k : ℝ) + 1 := Nat.lt_floor_add_one _
    dsimp only [q]
    split_ifs with hpos
    · push_cast
      rw [abs_of_nonneg hpos] at hfl1 hfl2
      have h1 : (m k : ℝ) / ((n : ℝ) + 1) ≤ u k := (div_le_iff₀ hnpos).mpr hfl1
      have h2 : u k - (m k : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
        rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hnpos]; linarith
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      exact h2
    · push_cast
      have hneg : u k < 0 := not_le.mp hpos
      rw [abs_of_neg hneg] at hfl1 hfl2
      have h1 : (m k : ℝ) / ((n : ℝ) + 1) ≤ -u k := (div_le_iff₀ hnpos).mpr hfl1
      have h2 : -u k - (m k : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
        rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hnpos]; linarith
      have hdiff : -((m k : ℝ) / ((n : ℝ) + 1)) - u k = -u k - (m k : ℝ) / ((n : ℝ) + 1) := by ring
      rw [hdiff, abs_of_nonneg (by linarith)]
      exact h2

lemma sSup_dualBall_eq_iSup_rat {K : ℕ} (p : LpParam) (S : Finset (Fin K))
    (F : (Fin K → ℝ) → ℝ) (hFcont : Continuous F) :
    let Q := {q : Fin K → ℚ // (fun k => (q k : ℝ)) ∈ dualBallOn p S}
    sSup {r | ∃ u ∈ dualBallOn p S, r = F u} = ⨆ q : Q, F (fun k => (q.1 k : ℝ)) := by
  intro Q
  have h0mem : (fun _ : Fin K => (0 : ℝ)) ∈ dualBallOn p S :=
    ⟨fun _ _ => rfl, by rw [lpNormOn_zero]; exact zero_le_one⟩
  haveI : Nonempty Q := ⟨⟨fun _ => 0, by simpa using h0mem⟩⟩
  have hball_bd : ∀ u ∈ dualBallOn p S, ∀ k, |u k| ≤ 1 := by
    intro u hu k
    by_cases hk : k ∈ S
    · exact le_trans (abs_le_lpNormOn (dualExp p) hk u) hu.2
    · rw [hu.1 k hk, abs_zero]; exact zero_le_one
  have hcomp : IsCompact (Set.pi Set.univ (fun _ : Fin K => Set.Icc (-1 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨M, hM⟩ := (hcomp.image hFcont).bddAbove
  have hbdd_U : BddAbove {r | ∃ u ∈ dualBallOn p S, r = F u} :=
    ⟨M, by
      rintro _ ⟨u, hu, rfl⟩
      exact hM ⟨u, fun k _ => abs_le.mp (hball_bd u hu k), rfl⟩⟩
  have hbdd_Q : BddAbove (Set.range fun q : Q => F (fun k => (q.1 k : ℝ))) :=
    ⟨M, by
      rintro _ ⟨q, rfl⟩
      exact hM ⟨fun k => (q.1 k : ℝ), fun k _ => abs_le.mp (hball_bd _ q.2 k), rfl⟩⟩
  apply le_antisymm
  · refine csSup_le ⟨F (fun _ => 0), fun _ => 0, h0mem, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    choose qn hqn_mem hqn_dist using fun n : ℕ => exists_rat_approx_dualBall p S hu n
    have htend : Filter.Tendsto (fun n : ℕ => fun k => (qn n k : ℝ)) Filter.atTop (nhds u) := by
      rw [tendsto_pi_nhds]
      intro k
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq]
      calc |(qn n k : ℝ) - u k| ≤ 1 / ((n : ℝ) + 1) := hqn_dist n k
        _ < 1 / (1 / ε) := by
            refine one_div_lt_one_div_of_lt (one_div_pos.mpr hε) ?_
            have hnN : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
            linarith
        _ = ε := one_div_one_div ε
    have hFtend := (hFcont.tendsto u).comp htend
    refine le_of_tendsto hFtend (Filter.Eventually.of_forall fun n => ?_)
    exact le_ciSup hbdd_Q ⟨qn n, hqn_mem n⟩
  · refine ciSup_le fun q => ?_
    exact le_csSup hbdd_U ⟨fun k => (q.1 k : ℝ), q.2, rfl⟩

lemma measurable_sSup_dualBall {α : Type*} [MeasurableSpace α] {K : ℕ}
    (p : LpParam) (S : Finset (Fin K)) (F : (Fin K → ℝ) → α → ℝ)
    (hFcont : ∀ a, Continuous (fun u => F u a))
    (hFmeas : ∀ u, Measurable (fun a => F u a)) :
    Measurable (fun a => sSup {r | ∃ u ∈ dualBallOn p S, r = F u a}) := by
  let Q := {q : Fin K → ℚ // (fun k => (q k : ℝ)) ∈ dualBallOn p S}
  have heq : (fun a => sSup {r | ∃ u ∈ dualBallOn p S, r = F u a}) =
      fun a => ⨆ q : Q, F (fun k => (q.1 k : ℝ)) a := by
    ext a
    exact sSup_dualBall_eq_iSup_rat p S (fun u => F u a) (hFcont a)
  rw [heq]
  haveI : Countable Q := Subtype.countable
  exact Measurable.iSup fun q => hFmeas (fun k => (q.1 k : ℝ))

-- Section 3: Explicit finite epsilon-net in [0, R]^S and measurable finite-list argmin

def epsNetList {K : ℕ} (S : Finset (Fin K)) (R ε : ℝ) : List (Fin K → ℝ) :=
  let N : ℕ := Nat.ceil (R * (S.card : ℝ) / ε) + 1
  (Finset.univ : Finset (Fin K → Fin (N + 1))).toList.map fun g k =>
    if k ∈ S then ((g k).1 : ℝ) / (N : ℝ) * R else 0

lemma epsNetList_nonempty {K : ℕ} (S : Finset (Fin K)) (R ε : ℝ) :
    epsNetList S R ε ≠ [] := by
  unfold epsNetList
  simp only [ne_eq, List.map_eq_nil_iff, Finset.toList_eq_nil, Finset.univ_eq_empty_iff,
    not_isEmpty_iff]
  exact ⟨fun _ => 0⟩

lemma epsNetList_cover {K : ℕ} (S : Finset (Fin K)) {R q ε : ℝ}
    (hR : 0 < R) (hq : 1 ≤ q) (hε : 0 < ε)
    {μ : Fin K → ℝ} (hμ : ∀ k ∈ S, μ k ∈ Set.Icc 0 R) :
    ∃ x ∈ epsNetList S R ε, lpNormOn (.finite q hq) S (x - μ) ≤ ε := by
  let N : ℕ := Nat.ceil (R * (S.card : ℝ) / ε) + 1
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNge : R * (S.card : ℝ) / ε ≤ (N : ℝ) := by
    have h1 := Nat.le_ceil (R * (S.card : ℝ) / ε)
    have h2 : (Nat.ceil (R * (S.card : ℝ) / ε) : ℝ) ≤ (N : ℝ) := by
      simp only [N, Nat.cast_add, Nat.cast_one]; linarith
    exact le_trans h1 h2
  let g : Fin K → Fin (N + 1) := fun k =>
    if hk : k ∈ S then
      ⟨min N (Nat.floor (μ k / R * (N : ℝ))), Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩
    else 0
  let x : Fin K → ℝ := fun k => if k ∈ S then ((g k).1 : ℝ) / (N : ℝ) * R else 0
  have hx_mem : x ∈ epsNetList S R ε := by
    unfold epsNetList
    exact List.mem_map.mpr ⟨g, Finset.mem_toList.mpr (Finset.mem_univ g), rfl⟩
  refine ⟨x, hx_mem, ?_⟩
  by_cases hS : S.Nonempty
  · have hcoord : ∀ k ∈ S, |x k - μ k| ≤ R / (N : ℝ) := by
      intro k hk
      have hμk := hμ k hk
      have hratio : 0 ≤ μ k / R * (N : ℝ) := mul_nonneg (div_nonneg hμk.1 hR.le) hNpos.le
      have hratio_le : μ k / R * (N : ℝ) ≤ (N : ℝ) := by
        calc μ k / R * (N : ℝ) ≤ R / R * (N : ℝ) :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hμk.2 hR.le) hNpos.le
          _ = (N : ℝ) := by rw [div_self hR.ne', one_mul]
      have hfl_le : Nat.floor (μ k / R * (N : ℝ)) ≤ N := Nat.floor_le_of_le hratio_le
      have hgk : (g k).1 = Nat.floor (μ k / R * (N : ℝ)) := by
        simp [g, hk, Nat.min_eq_right hfl_le]
      have hxk : x k = (Nat.floor (μ k / R * (N : ℝ)) : ℝ) / (N : ℝ) * R := by
        simp [x, hk, hgk]
      rw [hxk]
      have h1 : (Nat.floor (μ k / R * (N : ℝ)) : ℝ) ≤ μ k / R * (N : ℝ) := Nat.floor_le hratio
      have h2 : μ k / R * (N : ℝ) < (Nat.floor (μ k / R * (N : ℝ)) : ℝ) + 1 := Nat.lt_floor_add_one _
      have hle_mu : (Nat.floor (μ k / R * (N : ℝ)) : ℝ) / (N : ℝ) * R ≤ μ k := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hNpos]
        have := mul_le_mul_of_nonneg_right h1 hR.le
        have hrhs : μ k / R * (N : ℝ) * R = μ k * (N : ℝ) := by field_simp
        linarith
      have hdiff_le : μ k - (Nat.floor (μ k / R * (N : ℝ)) : ℝ) / (N : ℝ) * R ≤ R / (N : ℝ) := by
        have h3 : μ k * (N : ℝ) < ((Nat.floor (μ k / R * (N : ℝ)) : ℝ) + 1) * R := by
          have := mul_lt_mul_of_pos_right h2 hR
          have hlhs : μ k / R * (N : ℝ) * R = μ k * (N : ℝ) := by field_simp
          linarith
        rw [sub_le_iff_le_add, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hNpos]
        linarith
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle_mu)]
      exact hdiff_le
    have hinf : lpNormOn .infty S (x - μ) ≤ R / (N : ℝ) := by
      rw [lpNormOn, dif_pos hS]
      exact Finset.sup'_le hS _ fun k hk => hcoord k hk
    have hScard_pos : (1 : ℝ) ≤ (S.card : ℝ) := Nat.one_le_cast.mpr hS.card_pos
    have hcard_rpow : (S.card : ℝ) ^ (1 / q) ≤ (S.card : ℝ) := by
      calc (S.card : ℝ) ^ (1 / q) ≤ (S.card : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hScard_pos (by rw [div_le_one (by linarith)]; exact hq)
        _ = (S.card : ℝ) := rpow_one _
    calc lpNormOn (.finite q hq) S (x - μ)
        ≤ (S.card : ℝ) ^ (1 / q) * lpNormOn .infty S (x - μ) :=
          lpNormOn_le_card_rpow_mul_infty hq S (x - μ)
      _ ≤ (S.card : ℝ) * (R / (N : ℝ)) :=
          mul_le_mul hcard_rpow hinf (lpNormOn_nonneg .infty S _) (by positivity)
      _ = R * (S.card : ℝ) / (N : ℝ) := by ring
      _ ≤ ε := by
          rw [div_le_iff₀ hNpos]
          have := (div_le_iff₀ hε).mp hNge
          linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    have hq0 : (0 : ℝ) < q := by linarith
    simp [lpNormOn, Real.zero_rpow (inv_ne_zero hq0.ne'), hε.le]

def listArgmin {β : Type*} (score : β → ℝ) : (l : List β) → l ≠ [] → β
  | [x], _ => x
  | x :: y :: rest, _ =>
      let best := listArgmin score (y :: rest) (List.cons_ne_nil _ _)
      if score x ≤ score best then x else best

lemma listArgmin_le {β : Type*} (score : β → ℝ) :
    ∀ (l : List β) (hl : l ≠ []) (x : β), x ∈ l → score (listArgmin score l hl) ≤ score x
  | [a], _, x, hx => by
      rw [List.mem_singleton.mp hx]; exact le_rfl
  | a :: b :: rest, _, x, hx => by
      simp only [listArgmin]
      have ih := listArgmin_le score (b :: rest) (List.cons_ne_nil _ _)
      split_ifs with hle
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact le_rfl
        · exact le_trans hle (ih x hx')
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact le_of_not_ge hle
        · exact ih x hx'

lemma measurable_listArgmin_and_score {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (score : β → α → ℝ) (hscore : ∀ x, Measurable (score x)) :
    ∀ (l : List β) (hl : l ≠ []),
      Measurable (fun a => listArgmin (fun x => score x a) l hl) ∧
      Measurable (fun a => score (listArgmin (fun x => score x a) l hl) a)
  | [x], _ => ⟨measurable_const, hscore x⟩
  | x :: y :: rest, _ => by
      obtain ⟨ih_arg, ih_val⟩ :=
        measurable_listArgmin_and_score score hscore (y :: rest) (List.cons_ne_nil _ _)
      have hset : MeasurableSet {a | score x a ≤ score (listArgmin (fun z => score z a)
          (y :: rest) (List.cons_ne_nil _ _)) a} :=
        measurableSet_le (hscore x) ih_val
      refine ⟨Measurable.ite hset measurable_const ih_arg, ?_⟩
      have heq : (fun a => score (listArgmin (fun z => score z a) (x :: y :: rest)
            (List.cons_ne_nil _ _)) a) =
          fun a => min (score x a) (score (listArgmin (fun z => score z a) (y :: rest)
            (List.cons_ne_nil _ _)) a) := by
        ext a
        simp only [listArgmin]
        split_ifs with h
        · exact (min_eq_left h).symm
        · exact (min_eq_right (le_of_not_ge h)).symm
      rw [heq]
      exact (hscore x).min ih_val

-- Section 4: Lemma U2 (Finite-Net Lugosi-Mendelson MoM Estimator in lp)

lemma continuous_inner_finset {K : ℕ} (S : Finset (Fin K)) (v : Fin K → ℝ) :
    Continuous (fun u : Fin K → ℝ => ∑ k ∈ S, u k * v k) :=
  continuous_finset_sum S fun k _ => (continuous_apply k).mul continuous_const

def lmObj {K : ℕ} (q : ℝ) (hq : 1 ≤ q) (S : Finset (Fin K)) (h : ℕ)
    (Z : Fin (2 * h + 1) → (Fin K → ℝ)) (x : Fin K → ℝ) : ℝ :=
  sSup {r | ∃ u ∈ dualBallOn (.finite q hq) S,
    r = oddMed h (fun b => ∑ k ∈ S, u k * (Z b k - x k))}

def lmEst {K : ℕ} (q : ℝ) (hq : 1 ≤ q) (S : Finset (Fin K)) (R ε : ℝ) (h : ℕ)
    (Z : Fin (2 * h + 1) → (Fin K → ℝ)) : Fin K → ℝ :=
  listArgmin (fun x => lmObj q hq S h Z x) (epsNetList S R ε) (epsNetList_nonempty S R ε)

lemma measurable_lmObj {K : ℕ} (q : ℝ) (hq : 1 ≤ q) (S : Finset (Fin K)) (h : ℕ)
    (x : Fin K → ℝ) : Measurable (fun Z : Fin (2 * h + 1) → (Fin K → ℝ) => lmObj q hq S h Z x) := by
  refine measurable_sSup_dualBall (α := Fin (2 * h + 1) → (Fin K → ℝ)) (.finite q hq) S
    (fun u Z => oddMed h (fun b => ∑ k ∈ S, u k * (Z b k - x k))) ?_ ?_
  · intro Z
    exact (continuous_oddMed h).comp (continuous_pi fun b => continuous_inner_finset S (fun k => Z b k - x k))
  · intro u
    refine (measurable_oddMed h).comp (measurable_pi_lambda _ fun b => ?_)
    refine Finset.measurable_sum S fun k _ => ?_
    exact measurable_const.mul (((measurable_pi_apply k).comp (measurable_pi_apply b)).sub measurable_const)

lemma measurable_lmEst {K : ℕ} (q : ℝ) (hq : 1 ≤ q) (S : Finset (Fin K)) (R ε : ℝ) (h : ℕ) :
    Measurable (lmEst q hq S R ε h) :=
  (measurable_listArgmin_and_score (fun x Z => lmObj q hq S h Z x)
    (fun x => measurable_lmObj q hq S h x) (epsNetList S R ε) (epsNetList_nonempty S R ε)).1

def clipIcc (R x : ℝ) : ℝ := max 0 (min R x)

lemma clipIcc_mem {R x : ℝ} (hR : 0 ≤ R) : clipIcc R x ∈ Set.Icc 0 R :=
  ⟨le_max_left _ _, max_le hR (min_le_left _ _)⟩

lemma clipIcc_eq_self {R x : ℝ} (hx : x ∈ Set.Icc 0 R) : clipIcc R x = x := by
  unfold clipIcc
  rw [min_eq_right hx.2, max_eq_right hx.1]

lemma measurable_clipIcc (R : ℝ) : Measurable (clipIcc R) :=
  measurable_const.max (measurable_const.min measurable_id)

def rampPhi (r t : ℝ) : ℝ := min 1 (max 0 (2 * t / r - 1))

lemma rampPhi_mem_Icc (r t : ℝ) : rampPhi r t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

lemma rampPhi_lipschitz {r : ℝ} (hr : 0 < r) (x y : ℝ) :
    |rampPhi r x - rampPhi r y| ≤ (2 / r) * |x - y| := by
  unfold rampPhi
  have h1 : |min 1 (max 0 (2 * x / r - 1)) - min 1 (max 0 (2 * y / r - 1))| ≤
      |max 0 (2 * x / r - 1) - max 0 (2 * y / r - 1)| :=
    (abs_min_sub_min_le_max _ _ _ _).trans (by simp)
  have h2 : |max 0 (2 * x / r - 1) - max 0 (2 * y / r - 1)| ≤
      |(2 * x / r - 1) - (2 * y / r - 1)| := by
    rcases le_total 0 (2 * x / r - 1) with hx | hx <;>
    rcases le_total 0 (2 * y / r - 1) with hy | hy
    · rw [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy, sub_zero, abs_of_nonneg hx]
      exact le_trans (by linarith) (le_abs_self _)
    · rw [max_eq_left hx, max_eq_right hy, zero_sub, abs_neg, abs_of_nonneg hy]
      rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
    · rw [max_eq_left hx, max_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _
  have h3 : |(2 * x / r - 1) - (2 * y / r - 1)| = (2 / r) * |x - y| := by
    rw [show (2 * x / r - 1) - (2 * y / r - 1) = (2 / r) * (x - y) by ring,
      abs_mul, abs_of_pos (by positivity)]
  linarith

lemma rampPhi_eq_one_of_gt {r t : ℝ} (hr : 0 < r) (ht : r < t) : rampPhi r t = 1 := by
  unfold rampPhi
  have hge : 1 ≤ 2 * t / r - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hr]; linarith
  rw [max_eq_right (by linarith), min_eq_left hge]

lemma rampPhi_eq_zero_of_le_half {r t : ℝ} (hr : 0 < r) (ht : t ≤ r / 2) : rampPhi r t = 0 := by
  unfold rampPhi
  have hle : 2 * t / r - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_one hr]; linarith
  rw [max_eq_left hle, min_eq_right zero_le_one]

lemma continuous_rampPhi (r : ℝ) : Continuous (rampPhi r) :=
  continuous_const.min (continuous_const.max (((continuous_const.mul continuous_id).div_const r).sub continuous_const))

-- Factored helper 1: Deterministic reduction for Lemma U2
lemma lmEst_det_reduction {K : ℕ} {S : Finset (Fin K)} {q R ε : ℝ}
    (hq : 1 ≤ q) (hR : 0 < R) (hε : 0 < ε) (h : ℕ)
    {μ : Fin K → ℝ} (hμ_Icc : ∀ k ∈ S, μ k ∈ Set.Icc 0 R)
    (Z : Fin (2 * h + 1) → (Fin K → ℝ)) {r : ℝ} (hGμ : lmObj q hq S h Z μ ≤ r) :
    lpNormOn (.finite q hq) S (lmEst q hq S R ε h Z - μ) ≤ 2 * r + ε := by
  have h0mem : (fun _ : Fin K => (0 : ℝ)) ∈ dualBallOn (.finite q hq) S :=
    ⟨fun _ _ => rfl, by rw [lpNormOn_zero]; exact zero_le_one⟩
  have hbdd_at : ∀ x : Fin K → ℝ, BddAbove {s | ∃ v ∈ dualBallOn (.finite q hq) S,
      s = oddMed h (fun b => ∑ k ∈ S, v k * (Z b k - x k))} := by
    intro x
    have hcont : Continuous (fun v : Fin K → ℝ => oddMed h (fun b => ∑ k ∈ S, v k * (Z b k - x k))) :=
      (continuous_oddMed h).comp (continuous_pi fun b => continuous_inner_finset S (fun k => Z b k - x k))
    obtain ⟨M0, hM0⟩ := ((isCompact_univ_pi fun _ : Fin K => isCompact_Icc (a := (-1 : ℝ)) (b := 1)).image
      hcont).bddAbove
    refine ⟨M0, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    refine hM0 ⟨v, fun k _ => abs_le.mp ?_, rfl⟩
    by_cases hk : k ∈ S
    · exact le_trans (abs_le_lpNormOn (dualExp (.finite q hq)) hk v) hv.2
    · rw [hv.1 k hk, abs_zero]; exact zero_le_one
  have hlip : ∀ x x' : Fin K → ℝ,
      lmObj q hq S h Z x ≤ lmObj q hq S h Z x' + lpNormOn (.finite q hq) S (x' - x) := by
    intro x x'
    refine csSup_le ⟨_, fun _ => 0, h0mem, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    have hshift : (fun b => ∑ k ∈ S, u k * (Z b k - x k)) =
        fun b => (∑ k ∈ S, u k * (Z b k - x' k)) + ∑ k ∈ S, u k * (x' k - x k) := by
      ext b; rw [← Finset.sum_add_distrib]
      refine sum_congr rfl fun k _ => by ring
    rw [hshift, oddMed_add_const]
    have h1 : oddMed h (fun b => ∑ k ∈ S, u k * (Z b k - x' k)) ≤ lmObj q hq S h Z x' :=
      le_csSup (hbdd_at x') ⟨u, hu, rfl⟩
    have h2 : ∑ k ∈ S, u k * (x' k - x k) ≤ lpNormOn (.finite q hq) S (x' - x) :=
      inner_le_lpNormOn_of_mem_dualBall hu (x' - x)
    linarith
  obtain ⟨x0, hx0_mem, hx0_dist⟩ := epsNetList_cover S hR hq hε hμ_Icc
  have hGest : lmObj q hq S h Z (lmEst q hq S R ε h Z) ≤ r + ε := by
    have h1 : lmObj q hq S h Z (lmEst q hq S R ε h Z) ≤ lmObj q hq S h Z x0 :=
      listArgmin_le (fun x => lmObj q hq S h Z x) (epsNetList S R ε)
        (epsNetList_nonempty S R ε) x0 hx0_mem
    have h2 := hlip x0 μ
    rw [lpNormOn_sub_comm] at h2
    linarith
  obtain ⟨u, hu, hu_eq⟩ := exists_dual_achiever (.finite q hq) S (lmEst q hq S R ε h Z - μ)
  have hneg_u : (-u) ∈ dualBallOn (.finite q hq) S :=
    ⟨fun k hk => by simp [hu.1 k hk], by rw [lpNormOn_neg]; exact hu.2⟩
  have hm1 : oddMed h (fun b => ∑ k ∈ S, u k * (Z b k - μ k)) ≤ r :=
    le_trans (le_csSup (hbdd_at μ) ⟨u, hu, rfl⟩) hGμ
  have hm2 : oddMed h (fun b => ∑ k ∈ S, (-u) k * (Z b k - lmEst q hq S R ε h Z k)) ≤ r + ε :=
    le_trans (le_csSup (hbdd_at (lmEst q hq S R ε h Z)) ⟨-u, hneg_u, rfl⟩) hGest
  let A1 := Finset.univ.filter (fun b : Fin (2 * h + 1) => r < ∑ k ∈ S, u k * (Z b k - μ k))
  let A2 := Finset.univ.filter (fun b : Fin (2 * h + 1) =>
    r + ε < ∑ k ∈ S, (-u) k * (Z b k - lmEst q hq S R ε h Z k))
  have hA1 : A1.card ≤ h := (oddMed_le_iff h _ r).mp hm1
  have hA2 : A2.card ≤ h := (oddMed_le_iff h _ (r + ε)).mp hm2
  have hunion_lt : (A1 ∪ A2).card < (Finset.univ : Finset (Fin (2 * h + 1))).card := by
    have h1 : (A1 ∪ A2).card ≤ A1.card + A2.card := Finset.card_union_le A1 A2
    have h2 : (Finset.univ : Finset (Fin (2 * h + 1))).card = 2 * h + 1 := by simp
    omega
  have hex_b : ∃ b : Fin (2 * h + 1), b ∉ A1 ∪ A2 := by
    by_contra hall
    push_neg at hall
    rw [Finset.eq_univ_iff_forall.mpr hall] at hunion_lt
    exact lt_irrefl _ hunion_lt
  obtain ⟨b, hb⟩ := hex_b
  simp only [Finset.mem_union, not_or, A1, A2, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hb
  rw [← hu_eq]
  have hadd : ∑ k ∈ S, u k * (lmEst q hq S R ε h Z k - μ k) =
      (∑ k ∈ S, (-u) k * (Z b k - lmEst q hq S R ε h Z k)) + (∑ k ∈ S, u k * (Z b k - μ k)) := by
    rw [← Finset.sum_add_distrib]
    refine sum_congr rfl fun k _ => by simp only [Pi.neg_apply]; ring
  have hsum_le : ∑ k ∈ S, u k * (lmEst q hq S R ε h Z k - μ k) ≤ 2 * r + ε := by
    linarith [hb.1, hb.2]
  simpa only [Pi.sub_apply] using hsum_le

-- Factored helper 2: ae quantifier over Finset
lemma ae_forall_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (S : Finset ι) {P : ι → α → Prop} (hP : ∀ k ∈ S, ∀ᵐ a ∂μ, P k a) :
    ∀ᵐ a ∂μ, ∀ k ∈ S, P k a := by
  classical
  revert hP
  refine Finset.induction_on S ?_ ?_
  · intro _; exact ae_of_all _ fun _ _ hk => absurd hk (Finset.notMem_empty _)
  · intro k s _ ih hP
    have h1 := hP k (Finset.mem_insert_self k s)
    have h2 := ih (fun k' hk' => hP k' (Finset.mem_insert_of_mem hk'))
    filter_upwards [h1, h2] with a ha1 ha2 k' hk'
    rcases Finset.mem_insert.mp hk' with rfl | hk''
    · exact ha1
    · exact ha2 k' hk''

-- Factored helper 3: Single-block Chebyshev + Lemma U1 bound for Lemma U2
lemma lm_single_block_bound {K : ℕ} {S : Finset (Fin K)} {q R r_rad : ℝ}
    (hq : 1 ≤ q) (hR : 0 < R) (hr_pos : 0 < r_rad)
    (ν_k : Fin K → Measure ℝ) [∀ k, IsProbabilityMeasure (ν_k k)]
    {μ v : Fin K → ℝ}
    (hμ_Icc : ∀ k ∈ S, μ k ∈ Set.Icc 0 R)
    (hsupp : ∀ k ∈ S, ∀ᵐ x ∂(ν_k k), x ∈ Set.Icc 0 R)
    (hmean : ∀ k ∈ S, ∫ x, x ∂(ν_k k) = μ k)
    (hvar : ∀ k ∈ S, ∫ x, (x - μ k) ^ 2 ∂(ν_k k) ≤ (v k) ^ 2)
    (hr8 : 8 * lpNormOn (weakVarExp (.finite q hq)) S v ≤ r_rad)
    {u : Fin K → ℝ} (hu : u ∈ dualBallOn (.finite q hq) S) :
    ∫ y, rampPhi r_rad (∑ k ∈ S, u k * (clipIcc R (y k) - μ k)) ∂(Measure.pi ν_k) ≤ 1 / 16 := by
  let f : (Fin K → ℝ) → ℝ := fun y => ∑ k ∈ S, u k * (clipIcc R (y k) - μ k)
  have hball_bd : ∀ k, |u k| ≤ 1 := fun k => by
    by_cases hk : k ∈ S
    · exact le_trans (abs_le_lpNormOn (dualExp (.finite q hq)) hk u) hu.2
    · rw [hu.1 k hk, abs_zero]; exact zero_le_one
  have hf_bd : ∀ y, |f y| ≤ (S.card : ℝ) * R := fun y => by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc ∑ k ∈ S, |u k * (clipIcc R (y k) - μ k)|
        ≤ ∑ _k ∈ S, R := sum_le_sum fun k hk => by
          rw [abs_mul]
          have h1 := hball_bd k
          have h2 : |clipIcc R (y k) - μ k| ≤ R := abs_le.mpr
            ⟨by linarith [(clipIcc_mem (x := y k) hR.le).1, (hμ_Icc k hk).2],
             by linarith [(clipIcc_mem (x := y k) hR.le).2, (hμ_Icc k hk).1]⟩
          nlinarith [abs_nonneg (u k), abs_nonneg (clipIcc R (y k) - μ k)]
      _ = (S.card : ℝ) * R := by simp [Finset.sum_const, nsmul_eq_mul]
  have hf_meas : Measurable f :=
    Finset.measurable_sum S fun k _ =>
      measurable_const.mul (((measurable_clipIcc R).comp (measurable_pi_apply k)).sub measurable_const)
  have hint_phi : Integrable (fun y => rampPhi r_rad (f y)) (Measure.pi ν_k) :=
    Integrable.of_bound ((continuous_rampPhi r_rad).measurable.comp hf_meas).aestronglyMeasurable 1
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (rampPhi_mem_Icc _ _).1]
        exact (rampPhi_mem_Icc _ _).2)
  let E : Set (Fin K → ℝ) := {y | r_rad / 2 < |f y|}
  have hEm : MeasurableSet E :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hf_meas)
  have hle_ind : ∫ y, rampPhi r_rad (f y) ∂(Measure.pi ν_k) ≤ (Measure.pi ν_k).real E := by
    have hind_int : Integrable (E.indicator (fun _ => (1 : ℝ))) (Measure.pi ν_k) :=
      (integrable_const (1 : ℝ)).indicator hEm
    calc ∫ y, rampPhi r_rad (f y) ∂(Measure.pi ν_k)
        ≤ ∫ y, E.indicator (fun _ => (1 : ℝ)) y ∂(Measure.pi ν_k) := by
          refine integral_mono hint_phi hind_int fun y => ?_
          by_cases hy : y ∈ E
          · rw [Set.indicator_of_mem hy]; exact (rampPhi_mem_Icc _ _).2
          · rw [Set.indicator_of_notMem hy]
            rw [rampPhi_eq_zero_of_le_half hr_pos (le_trans (le_abs_self _) (not_lt.mp hy))]
      _ = (Measure.pi ν_k).real E := by rw [integral_indicator_const _ hEm]; simp [Measure.real]
  have hcheb : (Measure.pi ν_k).real E ≤ (∫ y, (f y) ^ 2 ∂(Measure.pi ν_k)) / (r_rad / 2) ^ 2 := by
    have hint_f2 : Integrable (fun y => (f y) ^ 2) (Measure.pi ν_k) :=
      Integrable.of_bound (hf_meas.pow_const 2).aestronglyMeasurable (((S.card : ℝ) * R) ^ 2)
        (ae_of_all _ fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hf_bd y) 2)
    exact chebyshev_real hint_f2 (by positivity)
  have hvar_sum : ∫ y, (f y) ^ 2 ∂(Measure.pi ν_k) ≤ ∑ k ∈ S, (u k) ^ 2 * (v k) ^ 2 := by
    have hrew : ∀ y : Fin K → ℝ, (f y) ^ 2 =
        ∑ k₁ ∈ S, ∑ k₂ ∈ S, (u k₁ * (clipIcc R (y k₁) - μ k₁)) * (u k₂ * (clipIcc R (y k₂) - μ k₂)) := by
      intro y; dsimp only [f]; rw [sq, Finset.sum_mul_sum]
    simp_rw [hrew]
    have hint_pair : ∀ k₁ ∈ S, ∀ k₂ ∈ S,
        Integrable (fun y : Fin K → ℝ =>
          (u k₁ * (clipIcc R (y k₁) - μ k₁)) * (u k₂ * (clipIcc R (y k₂) - μ k₂))) (Measure.pi ν_k) := by
      intro k₁ hk₁ k₂ hk₂
      have hm1 : Measurable (fun y : Fin K → ℝ => u k₁ * (clipIcc R (y k₁) - μ k₁)) :=
        measurable_const.mul (((measurable_clipIcc R).comp (measurable_pi_apply k₁)).sub measurable_const)
      have hm2 : Measurable (fun y : Fin K → ℝ => u k₂ * (clipIcc R (y k₂) - μ k₂)) :=
        measurable_const.mul (((measurable_clipIcc R).comp (measurable_pi_apply k₂)).sub measurable_const)
      refine Integrable.of_bound (hm1.mul hm2).aestronglyMeasurable (R ^ 2) (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have ha1 : |u k₁ * (clipIcc R (y k₁) - μ k₁)| ≤ R := by
        rw [abs_mul]
        have h1 := hball_bd k₁
        have h2 : |clipIcc R (y k₁) - μ k₁| ≤ R := abs_le.mpr
          ⟨by linarith [(clipIcc_mem (x := y k₁) hR.le).1, (hμ_Icc k₁ hk₁).2],
           by linarith [(clipIcc_mem (x := y k₁) hR.le).2, (hμ_Icc k₁ hk₁).1]⟩
        nlinarith [abs_nonneg (u k₁), abs_nonneg (clipIcc R (y k₁) - μ k₁)]
      have ha2 : |u k₂ * (clipIcc R (y k₂) - μ k₂)| ≤ R := by
        rw [abs_mul]
        have h1 := hball_bd k₂
        have h2 : |clipIcc R (y k₂) - μ k₂| ≤ R := abs_le.mpr
          ⟨by linarith [(clipIcc_mem (x := y k₂) hR.le).1, (hμ_Icc k₂ hk₂).2],
           by linarith [(clipIcc_mem (x := y k₂) hR.le).2, (hμ_Icc k₂ hk₂).1]⟩
        nlinarith [abs_nonneg (u k₂), abs_nonneg (clipIcc R (y k₂) - μ k₂)]
      rw [sq]; exact mul_le_mul ha1 ha2 (abs_nonneg _) hR.le
    rw [integral_finset_sum _ (fun k₁ hk₁ => integrable_finset_sum _ (fun k₂ hk₂ => hint_pair k₁ hk₁ k₂ hk₂))]
    refine sum_le_sum fun k₁ hk₁ => ?_
    rw [integral_finset_sum _ (fun k₂ hk₂ => hint_pair k₁ hk₁ k₂ hk₂)]
    rw [Finset.sum_eq_single k₁]
    · have hterm_eq : (fun y : Fin K → ℝ =>
          (u k₁ * (clipIcc R (y k₁) - μ k₁)) * (u k₁ * (clipIcc R (y k₁) - μ k₁))) =
          fun y => (u k₁) ^ 2 * (clipIcc R (y k₁) - μ k₁) ^ 2 := by ext y; ring
      rw [hterm_eq, integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have hm_c : Measurable (fun x : ℝ => (clipIcc R x - μ k₁) ^ 2) :=
        ((measurable_clipIcc R).sub measurable_const).pow_const 2
      rw [MeasureTheory.integral_comp_eval (μ := ν_k) (i := k₁)
        (f := fun x : ℝ => (clipIcc R x - μ k₁) ^ 2) hm_c.aestronglyMeasurable]
      have hae_c : (fun x : ℝ => (clipIcc R x - μ k₁) ^ 2) =ᵐ[ν_k k₁] fun x => (x - μ k₁) ^ 2 := by
        filter_upwards [hsupp k₁ hk₁] with x hx; rw [clipIcc_eq_self hx]
      rw [integral_congr_ae hae_c]
      exact hvar k₁ hk₁
    · intro k₂ hk₂ hne
      classical
      have hprod : (fun y : Fin K → ℝ =>
          (u k₁ * (clipIcc R (y k₁) - μ k₁)) * (u k₂ * (clipIcc R (y k₂) - μ k₂))) =
          fun y => ∏ k : Fin K,
            (if k = k₁ then u k₁ * (clipIcc R (y k) - μ k₁)
             else if k = k₂ then u k₂ * (clipIcc R (y k) - μ k₂) else 1) := by
        ext y
        have hsub : ∀ k : Fin K, k ∉ ({k₁, k₂} : Finset (Fin K)) →
            (if k = k₁ then u k₁ * (clipIcc R (y k) - μ k₁)
             else if k = k₂ then u k₂ * (clipIcc R (y k) - μ k₂) else 1) = 1 := by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          rw [if_neg hk.1, if_neg hk.2]
        rw [← Finset.prod_subset (Finset.subset_univ ({k₁, k₂} : Finset (Fin K)))
          (fun k _ hk => hsub k hk), Finset.prod_pair (Ne.symm hne)]
        simp [hne]
      rw [hprod, MeasureTheory.integral_fintype_prod_eq_prod
        (f := fun k x => if k = k₁ then u k₁ * (clipIcc R x - μ k₁)
          else if k = k₂ then u k₂ * (clipIcc R x - μ k₂) else 1)]
      have hk1_zero : ∫ x, (if k₁ = k₁ then u k₁ * (clipIcc R x - μ k₁)
          else if k₁ = k₂ then u k₂ * (clipIcc R x - μ k₂) else 1) ∂(ν_k k₁) = 0 := by
        simp only [↓reduceIte]
        rw [integral_const_mul]
        have hae_c : (fun x : ℝ => clipIcc R x - μ k₁) =ᵐ[ν_k k₁] fun x => x - μ k₁ := by
          filter_upwards [hsupp k₁ hk₁] with x hx; rw [clipIcc_eq_self hx]
        rw [integral_congr_ae hae_c]
        have hint_id : Integrable (fun x : ℝ => x) (ν_k k₁) :=
          Integrable.of_bound aestronglyMeasurable_id R (by
            filter_upwards [hsupp k₁ hk₁] with x hx
            rw [Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2)
        rw [integral_sub hint_id (integrable_const _), hmean k₁ hk₁]; simp
      exact Finset.prod_eq_zero (Finset.mem_univ k₁) hk1_zero
    · intro hmem; exact absurd hk₁ hmem
  have hU1 := weakVar_le (.finite q hq) S (a := v) hu
  have hU1_sq : ∑ k ∈ S, (u k) ^ 2 * (v k) ^ 2 ≤ (lpNormOn (weakVarExp (.finite q hq)) S v) ^ 2 := by
    have hnn : 0 ≤ ∑ k ∈ S, (u k) ^ 2 * (v k) ^ 2 := sum_nonneg fun _ _ => by positivity
    rw [← Real.sq_sqrt hnn]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hU1 2
  calc ∫ y, rampPhi r_rad (f y) ∂(Measure.pi ν_k)
      ≤ (∫ y, (f y) ^ 2 ∂(Measure.pi ν_k)) / (r_rad / 2) ^ 2 := le_trans hle_ind hcheb
    _ ≤ (lpNormOn (weakVarExp (.finite q hq)) S v) ^ 2 / (r_rad / 2) ^ 2 :=
        div_le_div_of_nonneg_right (le_trans hvar_sum hU1_sq) (by positivity)
    _ ≤ 1 / 16 := by
        rw [div_le_iff₀ (by positivity)]
        have h1 : (8 * lpNormOn (weakVarExp (.finite q hq)) S v) ^ 2 ≤ r_rad ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (by norm_num) (lpNormOn_nonneg _ _ _)) hr8 2
        linarith

-- Lemma U2: Finite-net Lugosi-Mendelson Median-of-Means bound
lemma lemma_U2 {K : ℕ} {S : Finset (Fin K)} (_hS : S.Nonempty)
    {q R δ' ε : ℝ} (hq : 1 ≤ q) (hR : 0 < R) (hδ'0 : 0 < δ') (hδ'4 : δ' ≤ 1 / 4) (hε : 0 < ε)
    (ν_k : Fin K → Measure ℝ) [∀ k, IsProbabilityMeasure (ν_k k)]
    {μ v : Fin K → ℝ}
    (hsupp : ∀ k ∈ S, ∀ᵐ x ∂(ν_k k), x ∈ Set.Icc 0 R)
    (hmean : ∀ k ∈ S, ∫ x, x ∂(ν_k k) = μ k)
    (hvar : ∀ k ∈ S, ∫ x, (x - μ k) ^ 2 ∂(ν_k k) ≤ (v k) ^ 2) :
    let h := Nat.ceil (16 * Real.log (1 / δ'))
    let M := 2 * h + 1
    let ν := Measure.pi ν_k
    let νM := Measure.pi (fun _ : Fin M => ν)
    let radExp := ((2 : ℝ) ^ M)⁻¹ * ∑ signVec : Fin M → Bool,
      ∫ Z, lpNormOn (.finite q hq) S
        (fun k => (1 / (M : ℝ)) * ∑ b : Fin M, rsign (signVec b) * (Z b k - μ k)) ∂νM
    (νM {Z | 16 * lpNormOn (weakVarExp (.finite q hq)) S v + 64 * radExp + ε <
        lpNormOn (.finite q hq) S (lmEst q hq S R ε h Z - μ)}).toReal ≤ δ' := by
  intro h M ν νM radExp
  have hlog_pos : 0 < Real.log (1 / δ') := log_inv_delta_pos hδ'0 hδ'4
  have hM_ge : 32 * Real.log (1 / δ') + 1 ≤ (M : ℝ) := by
    have h1 : 16 * Real.log (1 / δ') ≤ (h : ℝ) := Nat.le_ceil _
    have hMdef : (M : ℝ) = 2 * (h : ℝ) + 1 := by simp [M]
    linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hh_ge1 : 1 ≤ h :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hμ_Icc : ∀ k ∈ S, μ k ∈ Set.Icc 0 R := by
    intro k hk
    have hint_id : Integrable (fun x : ℝ => x) (ν_k k) :=
      Integrable.of_bound aestronglyMeasurable_id R (by
        filter_upwards [hsupp k hk] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2)
    constructor
    · rw [← hmean k hk]
      exact integral_nonneg_of_ae (by filter_upwards [hsupp k hk] with x hx using hx.1)
    · rw [← hmean k hk]
      calc ∫ x, x ∂(ν_k k) ≤ ∫ _x, R ∂(ν_k k) :=
            integral_mono_ae hint_id (integrable_const R) (by filter_upwards [hsupp k hk] with x hx using hx.2)
        _ = R := by simp
  set r_rad := 8 * lpNormOn (weakVarExp (.finite q hq)) S v + 32 * radExp
  have hrad_nn : 0 ≤ radExp :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => integral_nonneg fun _ => lpNormOn_nonneg _ _ _)
  have hr_nn : 0 ≤ r_rad := add_nonneg (mul_nonneg (by norm_num) (lpNormOn_nonneg _ _ _))
    (mul_nonneg (by norm_num) hrad_nn)
  have hgoal_rew : 16 * lpNormOn (weakVarExp (.finite q hq)) S v + 64 * radExp + ε = 2 * r_rad + ε := by
    simp only [r_rad]; ring
  rw [hgoal_rew]
  rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
  · -- Case r_rad = 0
    have hv0 : lpNormOn (weakVarExp (.finite q hq)) S v = 0 := by
      linarith [lpNormOn_nonneg (weakVarExp (.finite q hq)) S v]
    have hae_eq : ∀ᵐ Z : Fin M → (Fin K → ℝ) ∂νM, ∀ b : Fin M, ∀ k ∈ S, Z b k = μ k := by
      rw [ae_all_iff]; intro b
      refine ae_forall_finset S fun k hk => ?_
      have hvk0 : v k = 0 := by
        have hle := abs_le_lpNormOn (weakVarExp (.finite q hq)) hk v
        rw [hv0] at hle
        exact abs_nonpos_iff.mp hle
      have hvar0 : ∫ x, (x - μ k) ^ 2 ∂(ν_k k) = 0 :=
        le_antisymm (by simpa [hvk0] using hvar k hk) (integral_nonneg fun _ => sq_nonneg _)
      have hint_sq : Integrable (fun x : ℝ => (x - μ k) ^ 2) (ν_k k) := by
        refine Integrable.of_bound ((measurable_id.sub measurable_const).pow_const 2).aestronglyMeasurable
          (R ^ 2) ?_
        filter_upwards [hsupp k hk] with x hx
        have hμk := hμ_Icc k hk
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [hx.1, hμk.2], by linarith [hx.2, hμk.1]⟩) 2
      have hsq_ae : (fun x : ℝ => (x - μ k) ^ 2) =ᵐ[ν_k k] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) hint_sq).mp hvar0
      have hx_ae : ∀ᵐ x ∂(ν_k k), x = μ k := by
        filter_upwards [hsq_ae] with x hx
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
      exact Measure.tendsto_eval_ae_ae (μ := fun _ : Fin M => ν) (i := b)
        (Measure.tendsto_eval_ae_ae (μ := ν_k) (i := k) hx_ae)
    have hnull : νM {Z | 2 * r_rad + ε < lpNormOn (.finite q hq) S (lmEst q hq S R ε h Z - μ)} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae_eq] with Z hZ
      simp only [not_lt]
      refine lmEst_det_reduction hq hR hε h hμ_Icc Z ?_
      have hG0 : lmObj q hq S h Z μ = 0 := by
        unfold lmObj
        have hconst0 : ∀ u : Fin K → ℝ, oddMed h (fun b => ∑ k ∈ S, u k * (Z b k - μ k)) = 0 := by
          intro u
          have hsum0 : (fun b => ∑ k ∈ S, u k * (Z b k - μ k)) = fun _ => 0 := by
            ext b; exact Finset.sum_eq_zero fun k hk => by rw [hZ b k hk, sub_self, mul_zero]
          rw [hsum0]
          have hIcc := oddMed_mem_Icc h (y := fun _ => (0 : ℝ)) (a := 0) (b := 0) (fun _ => ⟨le_rfl, le_rfl⟩)
          exact le_antisymm hIcc.2 hIcc.1
        have hset : {s | ∃ u ∈ dualBallOn (.finite q hq) S,
            s = oddMed h (fun b => ∑ k ∈ S, u k * (Z b k - μ k))} = {0} := by
          ext s; simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
          constructor
          · rintro ⟨u, _, rfl⟩; exact hconst0 u
          · rintro rfl; exact ⟨fun _ => 0, ⟨fun _ _ => rfl, by rw [lpNormOn_zero]; exact zero_le_one⟩,
              (hconst0 _).symm⟩
        rw [hset, csSup_singleton]
      rw [hG0]; exact hr_nn
    rw [hnull, ENNReal.toReal_zero]; exact hδ'0.le
  · -- Case r_rad > 0
    have h0mem : (fun _ : Fin K => (0 : ℝ)) ∈ dualBallOn (.finite q hq) S :=
      ⟨fun _ _ => rfl, by rw [lpNormOn_zero]; exact zero_le_one⟩
    let f : (Fin K → ℝ) → (Fin K → ℝ) → ℝ := fun u y => ∑ k ∈ S, u k * (clipIcc R (y k) - μ k)
    let W : (Fin M → (Fin K → ℝ)) → ℝ := fun Z =>
      sSup {s | ∃ u ∈ dualBallOn (.finite q hq) S, s = ∑ b : Fin M, rampPhi r_rad (f u (Z b))}
    have hball_bd : ∀ u ∈ dualBallOn (.finite q hq) S, ∀ k, |u k| ≤ 1 := fun u hu k => by
      by_cases hk : k ∈ S
      · exact le_trans (abs_le_lpNormOn (dualExp (.finite q hq)) hk u) hu.2
      · rw [hu.1 k hk, abs_zero]; exact zero_le_one
    have hf_bd : ∀ u ∈ dualBallOn (.finite q hq) S, ∀ y, |f u y| ≤ (S.card : ℝ) * R := fun u hu y => by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      calc ∑ k ∈ S, |u k * (clipIcc R (y k) - μ k)|
          ≤ ∑ _k ∈ S, R := sum_le_sum fun k hk => by
            rw [abs_mul]
            have h1 := hball_bd u hu k
            have h2 : |clipIcc R (y k) - μ k| ≤ R := abs_le.mpr
              ⟨by linarith [(clipIcc_mem (x := y k) hR.le).1, (hμ_Icc k hk).2],
               by linarith [(clipIcc_mem (x := y k) hR.le).2, (hμ_Icc k hk).1]⟩
            nlinarith [abs_nonneg (u k), abs_nonneg (clipIcc R (y k) - μ k)]
        _ = (S.card : ℝ) * R := by simp [Finset.sum_const, nsmul_eq_mul]
    have hf_meas : ∀ u, Measurable (f u) := fun u =>
      Finset.measurable_sum S fun k _ =>
        measurable_const.mul (((measurable_clipIcc R).comp (measurable_pi_apply k)).sub measurable_const)
    have hf_cont : ∀ y, Continuous (fun u : Fin K → ℝ => f u y) := fun y =>
      continuous_inner_finset S (fun k => clipIcc R (y k) - μ k)
    have hW_meas : Measurable W := by
      refine measurable_sSup_dualBall (α := Fin M → (Fin K → ℝ)) (.finite q hq) S
        (fun u Z => ∑ b : Fin M, rampPhi r_rad (f u (Z b))) ?_ ?_
      · intro Z
        exact continuous_finset_sum Finset.univ fun b _ => (continuous_rampPhi r_rad).comp (hf_cont (Z b))
      · intro u
        exact Finset.measurable_sum Finset.univ fun b _ =>
          (continuous_rampPhi r_rad).measurable.comp ((hf_meas u).comp (measurable_pi_apply b))
    have hW_bddDiff : ∀ Z b a, |W (Function.update Z b a) - W Z| ≤ 1 := by
      have hle_one : ∀ Z b a, W (Function.update Z b a) - W Z ≤ 1 := by
        intro Z b a
        have hbdd : BddAbove {s | ∃ u ∈ dualBallOn (.finite q hq) S,
            s = ∑ i : Fin M, rampPhi r_rad (f u (Z i))} :=
          ⟨(M : ℝ), by
            rintro _ ⟨u, _, rfl⟩
            calc ∑ i : Fin M, rampPhi r_rad (f u (Z i)) ≤ ∑ _i : Fin M, (1 : ℝ) :=
                  sum_le_sum fun _ _ => (rampPhi_mem_Icc _ _).2
              _ = (M : ℝ) := by simp⟩
        rw [sub_le_iff_le_add]
        refine csSup_le ⟨_, fun _ => 0, h0mem, rfl⟩ ?_
        rintro _ ⟨u, hu, rfl⟩
        have hdiff : (∑ i : Fin M, rampPhi r_rad (f u (Function.update Z b a i))) -
            (∑ i : Fin M, rampPhi r_rad (f u (Z i))) ≤ 1 := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single b]
          · simp only [Function.update_self]
            linarith [(rampPhi_mem_Icc r_rad (f u a)).2, (rampPhi_mem_Icc r_rad (f u (Z b))).1]
          · intro i _ hib; rw [Function.update_of_ne hib, sub_self]
          · intro hmem; exact absurd (Finset.mem_univ b) hmem
        linarith [le_csSup hbdd ⟨u, hu, rfl⟩]
      intro Z b a
      refine abs_sub_le_iff.mpr ⟨hle_one Z b a, ?_⟩
      have hrev : Z = Function.update (Function.update Z b a) b (Z b) := by
        ext i; by_cases hi : i = b <;> simp [hi]
      have h2 := hle_one (Function.update Z b a) b (Z b)
      rwa [← hrev] at h2
    -- Measurability of the 4 suprema for symmetrization_contraction_pi
    have hsup1_meas : Measurable (fun Z : Fin M → (Fin K → ℝ) =>
        sSup {s | ∃ u ∈ dualBallOn (.finite q hq) S,
          s = ∑ b : Fin M, (rampPhi r_rad (f u (Z b)) - ∫ y, rampPhi r_rad (f u y) ∂ν)}) := by
      refine measurable_sSup_dualBall (α := Fin M → (Fin K → ℝ)) (.finite q hq) S
        (fun u Z => ∑ b : Fin M, (rampPhi r_rad (f u (Z b)) - ∫ y, rampPhi r_rad (f u y) ∂ν)) ?_ ?_
      · intro Z
        refine continuous_finset_sum Finset.univ fun b _ =>
          ((continuous_rampPhi r_rad).comp (hf_cont (Z b))).sub ?_
        refine MeasureTheory.continuous_of_dominated
          (F := fun u y => rampPhi r_rad (f u y)) (bound := fun _ => (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
        · intro u; exact ((continuous_rampPhi r_rad).measurable.comp (hf_meas u)).aestronglyMeasurable
        · intro u; exact ae_of_all _ fun y => by
            rw [Real.norm_eq_abs, abs_of_nonneg (rampPhi_mem_Icc _ _).1]; exact (rampPhi_mem_Icc _ _).2
        · exact ae_of_all _ fun y => (continuous_rampPhi r_rad).comp (hf_cont y)
      · intro u
        exact Finset.measurable_sum Finset.univ fun b _ =>
          ((continuous_rampPhi r_rad).measurable.comp ((hf_meas u).comp (measurable_pi_apply b))).sub
            measurable_const
    have hsup2_meas : ∀ signVec : Fin M → Bool, Measurable (fun Z : Fin M → (Fin K → ℝ) =>
        sSup {s | ∃ u ∈ dualBallOn (.finite q hq) S, s = ∑ b : Fin M, rsign (signVec b) * f u (Z b)}) := by
      intro signVec
      refine measurable_sSup_dualBall (α := Fin M → (Fin K → ℝ)) (.finite q hq) S
        (fun u Z => ∑ b : Fin M, rsign (signVec b) * f u (Z b)) ?_ ?_
      · intro Z
        exact continuous_finset_sum Finset.univ fun b _ => continuous_const.mul (hf_cont (Z b))
      · intro u
        exact Finset.measurable_sum Finset.univ fun b _ =>
          measurable_const.mul ((hf_meas u).comp (measurable_pi_apply b))
    have hsup3_meas : ∀ signVec : Fin M → Bool,
        Measurable (fun p : (Fin M → (Fin K → ℝ)) × (Fin M → (Fin K → ℝ)) =>
          sSup {s | ∃ u ∈ dualBallOn (.finite q hq) S,
            s = ∑ b : Fin M, rsign (signVec b) * (rampPhi r_rad (f u (p.1 b)) - rampPhi r_rad (f u (p.2 b)))}) := by
      intro signVec
      refine measurable_sSup_dualBall (α := (Fin M → (Fin K → ℝ)) × (Fin M → (Fin K → ℝ))) (.finite q hq) S
        (fun u p => ∑ b : Fin M, rsign (signVec b) *
          (rampPhi r_rad (f u (p.1 b)) - rampPhi r_rad (f u (p.2 b)))) ?_ ?_
      · intro p
        exact continuous_finset_sum Finset.univ fun b _ => continuous_const.mul
          (((continuous_rampPhi r_rad).comp (hf_cont (p.1 b))).sub
            ((continuous_rampPhi r_rad).comp (hf_cont (p.2 b))))
      · intro u
        exact Finset.measurable_sum Finset.univ fun b _ => measurable_const.mul
          (((continuous_rampPhi r_rad).measurable.comp
            ((hf_meas u).comp ((measurable_pi_apply b).comp measurable_fst))).sub
           ((continuous_rampPhi r_rad).measurable.comp
            ((hf_meas u).comp ((measurable_pi_apply b).comp measurable_snd))))
    have hsup4_meas : ∀ signVec : Fin M → Bool, Measurable (fun Z : Fin M → (Fin K → ℝ) =>
        sSup {s | ∃ u ∈ dualBallOn (.finite q hq) S, s = ∑ b : Fin M, rsign (signVec b) * rampPhi r_rad (f u (Z b))}) := by
      intro signVec
      refine measurable_sSup_dualBall (α := Fin M → (Fin K → ℝ)) (.finite q hq) S
        (fun u Z => ∑ b : Fin M, rsign (signVec b) * rampPhi r_rad (f u (Z b))) ?_ ?_
      · intro Z
        exact continuous_finset_sum Finset.univ fun b _ =>
          continuous_const.mul ((continuous_rampPhi r_rad).comp (hf_cont (Z b)))
      · intro u
        exact Finset.measurable_sum Finset.univ fun b _ =>
          measurable_const.mul ((continuous_rampPhi r_rad).measurable.comp ((hf_meas u).comp (measurable_pi_apply b)))
    have hsym := symmetrization_contraction_pi (M := M) (ν := ν) (U := dualBallOn (.finite q hq) S)
      ⟨fun _ => 0, h0mem⟩ f hf_meas ⟨(S.card : ℝ) * R, hf_bd⟩
      (L := 2 / r_rad) (by positivity) (rampPhi_lipschitz hr_pos)
      (continuous_rampPhi r_rad).measurable hsup1_meas hsup2_meas hsup3_meas hsup4_meas
    have hae_clip : ∀ᵐ Z : Fin M → (Fin K → ℝ) ∂νM, ∀ b : Fin M, ∀ k ∈ S, clipIcc R (Z b k) = Z b k := by
      rw [ae_all_iff]; intro b
      refine ae_forall_finset S fun k hk => ?_
      have h1 := Measure.tendsto_eval_ae_ae (μ := fun _ : Fin M => ν) (i := b)
        (Measure.tendsto_eval_ae_ae (μ := ν_k) (i := k) (hsupp k hk))
      filter_upwards [h1] with Z hZ
      exact clipIcc_eq_self hZ
    have hrad_id : ∀ signVec : Fin M → Bool,
        ∫ Z, sSup {s | ∃ u ∈ dualBallOn (.finite q hq) S, s = ∑ b : Fin M, rsign (signVec b) * f u (Z b)} ∂νM =
        (M : ℝ) * ∫ Z, lpNormOn (.finite q hq) S
          (fun k => (1 / (M : ℝ)) * ∑ b : Fin M, rsign (signVec b) * (Z b k - μ k)) ∂νM := by
      intro signVec
      have hpt : ∀ Z : Fin M → (Fin K → ℝ),
          sSup {s | ∃ u ∈ dualBallOn (.finite q hq) S, s = ∑ b : Fin M, rsign (signVec b) * f u (Z b)} =
          (M : ℝ) * lpNormOn (.finite q hq) S
            (fun k => (1 / (M : ℝ)) * ∑ b : Fin M, rsign (signVec b) * (clipIcc R (Z b k) - μ k)) := by
        intro Z
        let vec : Fin K → ℝ := fun k => ∑ b : Fin M, rsign (signVec b) * (clipIcc R (Z b k) - μ k)
        have hswap_sum : ∀ u : Fin K → ℝ,
            ∑ b : Fin M, rsign (signVec b) * f u (Z b) = ∑ k ∈ S, u k * vec k := by
          intro u; dsimp only [f, vec]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine sum_congr rfl fun k _ => ?_
          refine sum_congr rfl fun b _ => by ring
        have hsSup_eq : sSup {s | ∃ u ∈ dualBallOn (.finite q hq) S, s = ∑ b : Fin M, rsign (signVec b) * f u (Z b)} =
            lpNormOn (.finite q hq) S vec := by
          apply le_antisymm
          · refine csSup_le ⟨_, fun _ => 0, h0mem, rfl⟩ ?_
            rintro _ ⟨u, hu, rfl⟩; rw [hswap_sum u]; exact inner_le_lpNormOn_of_mem_dualBall hu vec
          · obtain ⟨u, hu, hueq⟩ := exists_dual_achiever (.finite q hq) S vec
            rw [← hueq, ← hswap_sum u]
            refine le_csSup ⟨lpNormOn (.finite q hq) S vec, ?_⟩ ⟨u, hu, rfl⟩
            rintro _ ⟨u', hu', rfl⟩; rw [hswap_sum u']; exact inner_le_lpNormOn_of_mem_dualBall hu' vec
        rw [hsSup_eq]
        have hsmul : (fun k => (1 / (M : ℝ)) * ∑ b : Fin M, rsign (signVec b) * (clipIcc R (Z b k) - μ k)) =
            fun k => (1 / (M : ℝ)) * vec k := rfl
        rw [hsmul, lpNormOn_smul, abs_of_pos (one_div_pos.mpr hM_pos), ← mul_assoc,
          mul_one_div_cancel hM_pos.ne', one_mul]
      simp_rw [hpt]
      rw [integral_const_mul]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hae_clip] with Z hZ
      dsimp only [lpNormOn]
      congr 1; refine sum_congr rfl fun k hk => ?_; congr 2; congr 1
      refine sum_congr rfl fun b _ => by rw [hZ b k hk]
    have hI2_le : ∫ Z, sSup {s | ∃ u ∈ dualBallOn (.finite q hq) S,
        s = ∑ b : Fin M, (rampPhi r_rad (f u (Z b)) - ∫ y, rampPhi r_rad (f u y) ∂ν)} ∂νM ≤
        (M : ℝ) / 8 := by
      have h1 : 2 * (2 / r_rad) * ((2 : ℝ) ^ M)⁻¹ * ∑ signVec : Fin M → Bool,
          ∫ Z, sSup {s | ∃ u ∈ dualBallOn (.finite q hq) S, s = ∑ b : Fin M, rsign (signVec b) * f u (Z b)} ∂νM =
          (4 * (M : ℝ) / r_rad) * radExp := by
        simp_rw [hrad_id, ← Finset.mul_sum]; dsimp only [radExp]; ring
      rw [h1] at hsym
      have hr32 : 32 * radExp ≤ r_rad := by linarith [lpNormOn_nonneg (weakVarExp (.finite q hq)) S v]
      calc _ ≤ (4 * (M : ℝ) / r_rad) * radExp := hsym
        _ ≤ (4 * (M : ℝ) / r_rad) * (r_rad / 32) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (M : ℝ) / 8 := by field_simp; ring
    have hr8 : 8 * lpNormOn (weakVarExp (.finite q hq)) S v ≤ r_rad := by linarith
    have hI1 : ∀ u ∈ dualBallOn (.finite q hq) S, ∫ y, rampPhi r_rad (f u y) ∂ν ≤ 1 / 16 :=
      fun u hu => lm_single_block_bound hq hR hr_pos ν_k hμ_Icc hsupp hmean hvar hr8 hu
    have hEW_le : ∫ Z, W Z ∂νM ≤ (3 / 16 : ℝ) * (M : ℝ) := by
      have hW_int : Integrable W νM :=
        Integrable.of_bound hW_meas.aestronglyMeasurable (M : ℝ) (ae_of_all _ fun Z => by
          have hbddW : BddAbove {s | ∃ u ∈ dualBallOn (.finite q hq) S,
              s = ∑ b : Fin M, rampPhi r_rad (f u (Z b))} :=
            ⟨(M : ℝ), by
              rintro _ ⟨u, _, rfl⟩
              calc ∑ b : Fin M, rampPhi r_rad (f u (Z b)) ≤ ∑ _b : Fin M, (1 : ℝ) :=
                    sum_le_sum fun _ _ => (rampPhi_mem_Icc _ _).2
                _ = (M : ℝ) := by simp⟩
          rw [Real.norm_eq_abs, abs_of_nonneg]
          · exact csSup_le ⟨_, fun _ => 0, h0mem, rfl⟩ (by
              rintro _ ⟨u, _, rfl⟩
              calc ∑ b : Fin M, rampPhi r_rad (f u (Z b)) ≤ ∑ _b : Fin M, (1 : ℝ) :=
                    sum_le_sum fun _ _ => (rampPhi_mem_Icc _ _).2
                _ = (M : ℝ) := by simp)
          · exact le_trans (sum_nonneg fun _ _ => (rampPhi_mem_Icc _ _).1)
              (le_csSup hbddW ⟨fun _ => 0, h0mem, rfl⟩))
      have hsup1_int : Integrable (fun Z : Fin M → (Fin K → ℝ) =>
          sSup {s | ∃ u ∈ dualBallOn (.finite q hq) S,
            s = ∑ b : Fin M, (rampPhi r_rad (f u (Z b)) - ∫ y, rampPhi r_rad (f u y) ∂ν)}) νM := by
        refine Integrable.of_bound hsup1_meas.aestronglyMeasurable (2 * (M : ℝ)) (ae_of_all _ fun Z => ?_)
        rw [Real.norm_eq_abs, abs_le]
        have hterm_bd : ∀ u ∈ dualBallOn (.finite q hq) S,
            |∑ b : Fin M, (rampPhi r_rad (f u (Z b)) - ∫ y, rampPhi r_rad (f u y) ∂ν)| ≤ 2 * (M : ℝ) := by
          intro u _
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
          calc ∑ b : Fin M, |rampPhi r_rad (f u (Z b)) - ∫ y, rampPhi r_rad (f u y) ∂ν|
              ≤ ∑ _b : Fin M, (2 : ℝ) := sum_le_sum fun b _ => by
                have h1 := rampPhi_mem_Icc r_rad (f u (Z b))
                have h2 : ∫ y, rampPhi r_rad (f u y) ∂ν ∈ Set.Icc (0 : ℝ) 1 :=
                  ⟨integral_nonneg fun _ => (rampPhi_mem_Icc _ _).1,
                   (integral_mono_of_nonneg (ae_of_all _ fun _ => (rampPhi_mem_Icc _ _).1)
                     (integrable_const 1) (ae_of_all _ fun _ => (rampPhi_mem_Icc _ _).2)).trans (by simp)⟩
                exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
            _ = 2 * (M : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
        have hbdd : BddAbove {s | ∃ u ∈ dualBallOn (.finite q hq) S,
            s = ∑ b : Fin M, (rampPhi r_rad (f u (Z b)) - ∫ y, rampPhi r_rad (f u y) ∂ν)} :=
          ⟨2 * (M : ℝ), by rintro _ ⟨u, hu, rfl⟩; exact (abs_le.mp (hterm_bd u hu)).2⟩
        exact ⟨le_trans (abs_le.mp (hterm_bd (fun _ => 0) h0mem)).1 (le_csSup hbdd ⟨fun _ => 0, h0mem, rfl⟩),
          csSup_le ⟨_, fun _ => 0, h0mem, rfl⟩ (by rintro _ ⟨u, hu, rfl⟩; exact (abs_le.mp (hterm_bd u hu)).2)⟩
      have hpt : ∀ Z, W Z ≤ (M : ℝ) / 16 +
          sSup {s | ∃ u ∈ dualBallOn (.finite q hq) S,
            s = ∑ b : Fin M, (rampPhi r_rad (f u (Z b)) - ∫ y, rampPhi r_rad (f u y) ∂ν)} := by
        intro Z
        have hbdd : BddAbove {s | ∃ u ∈ dualBallOn (.finite q hq) S,
            s = ∑ b : Fin M, (rampPhi r_rad (f u (Z b)) - ∫ y, rampPhi r_rad (f u y) ∂ν)} :=
          ⟨2 * (M : ℝ), by
            rintro _ ⟨u, _, rfl⟩
            refine le_trans (le_abs_self _) (le_trans (Finset.abs_sum_le_sum_abs _ _) ?_)
            calc ∑ b : Fin M, |rampPhi r_rad (f u (Z b)) - ∫ y, rampPhi r_rad (f u y) ∂ν|
                ≤ ∑ _b : Fin M, (2 : ℝ) := sum_le_sum fun b _ => by
                  have h1 := rampPhi_mem_Icc r_rad (f u (Z b))
                  have h2 : ∫ y, rampPhi r_rad (f u y) ∂ν ∈ Set.Icc (0 : ℝ) 1 :=
                    ⟨integral_nonneg fun _ => (rampPhi_mem_Icc _ _).1,
                     (integral_mono_of_nonneg (ae_of_all _ fun _ => (rampPhi_mem_Icc _ _).1)
                       (integrable_const 1) (ae_of_all _ fun _ => (rampPhi_mem_Icc _ _).2)).trans (by simp)⟩
                  exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
              _ = 2 * (M : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]; ring⟩
        refine csSup_le ⟨_, fun _ => 0, h0mem, rfl⟩ ?_
        rintro _ ⟨u, hu, rfl⟩
        have hsplit : ∑ b : Fin M, rampPhi r_rad (f u (Z b)) =
            (∑ _b : Fin M, ∫ y, rampPhi r_rad (f u y) ∂ν) +
            (∑ b : Fin M, (rampPhi r_rad (f u (Z b)) - ∫ y, rampPhi r_rad (f u y) ∂ν)) := by
          rw [← Finset.sum_add_distrib]
          refine sum_congr rfl fun b _ => by ring
        rw [hsplit]
        have h1 : ∑ _b : Fin M, ∫ y, rampPhi r_rad (f u y) ∂ν ≤ (M : ℝ) / 16 := by
          calc ∑ _b : Fin M, ∫ y, rampPhi r_rad (f u y) ∂ν
              ≤ ∑ _b : Fin M, (1 / 16 : ℝ) := sum_le_sum fun _ _ => hI1 u hu
            _ = (M : ℝ) / 16 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
        linarith [le_csSup hbdd ⟨u, hu, rfl⟩]
      calc ∫ Z, W Z ∂νM
          ≤ ∫ Z, ((M : ℝ) / 16 + sSup {s | ∃ u ∈ dualBallOn (.finite q hq) S,
              s = ∑ b : Fin M, (rampPhi r_rad (f u (Z b)) - ∫ y, rampPhi r_rad (f u y) ∂ν)}) ∂νM :=
            integral_mono hW_int ((integrable_const _).add hsup1_int) hpt
        _ = (M : ℝ) / 16 + ∫ Z, sSup {s | ∃ u ∈ dualBallOn (.finite q hq) S,
              s = ∑ b : Fin M, (rampPhi r_rad (f u (Z b)) - ∫ y, rampPhi r_rad (f u y) ∂ν)} ∂νM := by
            rw [integral_add (integrable_const _) hsup1_int]; simp
        _ ≤ (M : ℝ) / 16 + (M : ℝ) / 8 := by linarith [hI2_le]
        _ = (3 / 16 : ℝ) * (M : ℝ) := by ring
    set t_mc := Real.sqrt ((M : ℝ) / 2 * Real.log (1 / δ'))
    have ht_mc_lt : t_mc < (M : ℝ) / 8 := by
      rw [Real.sqrt_lt' (by positivity)]; nlinarith
    have hsum_le_h : (∫ w, W w ∂νM) + t_mc ≤ (h : ℝ) := by
      have hMdef : (M : ℝ) = 2 * (h : ℝ) + 1 := by simp [M]
      have hh1 : (1 : ℝ) ≤ (h : ℝ) := Nat.one_le_cast.mpr hh_ge1
      linarith [hEW_le, ht_mc_lt]
    have hsub_ae : ∀ᵐ Z : Fin M → (Fin K → ℝ) ∂νM,
        2 * r_rad + ε < lpNormOn (.finite q hq) S (lmEst q hq S R ε h Z - μ) →
        (∫ w, W w ∂νM) + t_mc < W Z := by
      filter_upwards [hae_clip] with Z hZ herr
      have hGgt : r_rad < lmObj q hq S h Z μ := by
        by_contra hle
        exact not_lt.mpr (lmEst_det_reduction hq hR hε h hμ_Icc Z (not_lt.mp hle)) herr
      have hWgt : (h : ℝ) < W Z := by
        by_contra hWle
        have hWle' : W Z ≤ (h : ℝ) := not_lt.mp hWle
        have hGle : lmObj q hq S h Z μ ≤ r_rad := by
          refine csSup_le ⟨_, fun _ => 0, h0mem, rfl⟩ ?_
          rintro _ ⟨u, hu, rfl⟩
          rw [oddMed_le_iff]
          have hbddW : BddAbove {s | ∃ v ∈ dualBallOn (.finite q hq) S,
              s = ∑ b : Fin M, rampPhi r_rad (f v (Z b))} :=
            ⟨(M : ℝ), by
              rintro _ ⟨v, _, rfl⟩
              calc ∑ b : Fin M, rampPhi r_rad (f v (Z b)) ≤ ∑ _b : Fin M, (1 : ℝ) :=
                    sum_le_sum fun _ _ => (rampPhi_mem_Icc _ _).2
                _ = (M : ℝ) := by simp⟩
          have hsum_le : ∑ b : Fin M, rampPhi r_rad (f u (Z b)) ≤ (h : ℝ) :=
            le_trans (le_csSup hbddW ⟨u, hu, rfl⟩) hWle'
          have hcard_le : ((Finset.univ.filter (fun b : Fin M => r_rad < ∑ k ∈ S, u k * (Z b k - μ k))).card : ℝ) ≤
              ∑ b : Fin M, rampPhi r_rad (f u (Z b)) := by
            rw [← Finset.sum_boole]
            refine sum_le_sum fun b _ => ?_
            split_ifs with hb
            · have hfeq : f u (Z b) = ∑ k ∈ S, u k * (Z b k - μ k) :=
                sum_congr rfl fun k hk => by rw [hZ b k hk]
              rw [rampPhi_eq_one_of_gt hr_pos (hfeq.symm ▸ hb)]
            · exact (rampPhi_mem_Icc _ _).1
          exact_mod_cast le_trans hcard_le hsum_le
        exact not_le.mpr hGgt hGle
      linarith
    have hmeas_le : νM {Z | 2 * r_rad + ε < lpNormOn (.finite q hq) S (lmEst q hq S R ε h Z - μ)} ≤
        νM {Z | (∫ w, W w ∂νM) + t_mc < W Z} := by
      refine measure_mono_ae ?_
      filter_upwards [hsub_ae] with Z hZ herr using hZ herr
    have hmcd := mcdiarmid_pi (M := M) (by omega) (fun _ : Fin M => ν) hW_meas hW_bddDiff
      (ε := t_mc) (Real.sqrt_nonneg _)
    have hexp_eq : Real.exp (-2 * t_mc ^ 2 / (M : ℝ)) = δ' := by
      rw [Real.sq_sqrt (by positivity)]
      have hsimp : -2 * ((M : ℝ) / 2 * Real.log (1 / δ')) / (M : ℝ) = Real.log δ' := by
        rw [Real.log_div one_ne_zero hδ'0.ne', Real.log_one]; field_simp; ring
      rw [hsimp, Real.exp_log hδ'0]
    calc (νM {Z | 2 * r_rad + ε < lpNormOn (.finite q hq) S (lmEst q hq S R ε h Z - μ)}).toReal
        ≤ (νM {Z | (∫ w, W w ∂νM) + t_mc < W Z}).toReal :=
          ENNReal.toReal_mono (measure_ne_top νM _) hmeas_le
      _ ≤ Real.exp (-2 * t_mc ^ 2 / (M : ℝ)) := hmcd
      _ = δ' := hexp_eq

-- Corollary of Lemma U2 with deterministic Rademacher upper bound
lemma lemma_U2_of_rad_le {K : ℕ} {S : Finset (Fin K)} (hS : S.Nonempty)
    {q R δ' ε radBound : ℝ} (hq : 1 ≤ q) (hR : 0 < R) (hδ'0 : 0 < δ') (hδ'4 : δ' ≤ 1 / 4) (hε : 0 < ε)
    (ν_k : Fin K → Measure ℝ) [∀ k, IsProbabilityMeasure (ν_k k)]
    {μ v : Fin K → ℝ}
    (hsupp : ∀ k ∈ S, ∀ᵐ x ∂(ν_k k), x ∈ Set.Icc 0 R)
    (hmean : ∀ k ∈ S, ∫ x, x ∂(ν_k k) = μ k)
    (hvar : ∀ k ∈ S, ∫ x, (x - μ k) ^ 2 ∂(ν_k k) ≤ (v k) ^ 2)
    (hrad :
      let h := Nat.ceil (16 * Real.log (1 / δ'))
      let M := 2 * h + 1
      let νM := Measure.pi (fun _ : Fin M => Measure.pi ν_k)
      ((2 : ℝ) ^ M)⁻¹ * ∑ signVec : Fin M → Bool,
        ∫ Z, lpNormOn (.finite q hq) S
          (fun k => (1 / (M : ℝ)) * ∑ b : Fin M, rsign (signVec b) * (Z b k - μ k)) ∂νM ≤ radBound) :
    let h := Nat.ceil (16 * Real.log (1 / δ'))
    let M := 2 * h + 1
    let νM := Measure.pi (fun _ : Fin M => Measure.pi ν_k)
    (νM {Z | 16 * lpNormOn (weakVarExp (.finite q hq)) S v + 64 * radBound + ε <
        lpNormOn (.finite q hq) S (lmEst q hq S R ε h Z - μ)}).toReal ≤ δ' := by
  intro h M νM
  have hU2 := lemma_U2 hS hq hR hδ'0 hδ'4 hε ν_k hsupp hmean hvar
  dsimp only at hrad hU2
  refine le_trans (ENNReal.toReal_mono (measure_ne_top νM _) (measure_mono ?_)) hU2
  intro Z hZ
  simp only [Set.mem_setOf_eq] at hZ ⊢
  exact lt_of_le_of_lt
    (add_le_add_right (add_le_add_left (mul_le_mul_of_nonneg_left hrad (by norm_num)) _) _) hZ

-- Section 5: Lemma U4 (Non-Uniform Coordinatewise Median-of-Means on Head H)

def headBlockH (idx : ℕ) (δ_H : ℝ) : ℕ :=
  Nat.ceil (4 * Real.log (4 * (((idx : ℝ) + 1) ^ 2) / δ_H))

def headBlockM (idx : ℕ) (δ_H : ℝ) : ℕ :=
  2 * headBlockH idx δ_H + 1

lemma headBlockM_le {idx : ℕ} {δ δ_H : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hδH : δ / 2 ≤ δ_H) (hδH_hi : δ_H ≤ 1) :
    (headBlockM idx δ_H : ℝ) ≤
      16 * Real.log (Real.exp 1 * ((idx : ℝ) + 1)) + 20 * Real.log (1 / δ) := by
  have hδH_pos : 0 < δ_H := by linarith
  have hidx_pos : (0 : ℝ) < (idx : ℝ) + 1 := by positivity
  have hlog_le : Real.log (4 * (((idx : ℝ) + 1) ^ 2) / δ_H) ≤
      2 * Real.log (Real.exp 1 * ((idx : ℝ) + 1)) - 2 + 2.5 * Real.log (1 / δ) := by
    have h1 : 4 * (((idx : ℝ) + 1) ^ 2) / δ_H ≤ 8 * (((idx : ℝ) + 1) ^ 2) / δ := by
      rw [div_le_div_iff₀ hδH_pos hδ0]; nlinarith
    have h2 : Real.log (4 * (((idx : ℝ) + 1) ^ 2) / δ_H) ≤
        Real.log (8 * (((idx : ℝ) + 1) ^ 2) / δ) :=
      Real.log_le_log (by positivity) h1
    have h3 : Real.log (8 * (((idx : ℝ) + 1) ^ 2) / δ) =
        Real.log 8 + 2 * Real.log ((idx : ℝ) + 1) + Real.log (1 / δ) := by
      rw [show 8 * (((idx : ℝ) + 1) ^ 2) / δ = 8 * (((idx : ℝ) + 1) ^ 2) * (1 / δ) by ring,
        Real.log_mul (by positivity) (one_div_pos.mpr hδ0).ne',
        Real.log_mul (by norm_num) (pow_pos hidx_pos 2).ne', Real.log_pow]
      norm_num
    have h4 : Real.log (Real.exp 1 * ((idx : ℝ) + 1)) = 1 + Real.log ((idx : ℝ) + 1) := by
      rw [Real.log_mul (Real.exp_pos 1).ne' hidx_pos.ne', Real.log_exp]
    have hlog8 : Real.log 8 ≤ 1.5 * Real.log (1 / δ) := by
      have h8 : Real.log 8 = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
      have h4 : Real.log 4 ≤ Real.log (1 / δ) :=
        Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ0]; linarith)
      have h4eq : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      linarith
    linarith
  have hceil : (headBlockH idx δ_H : ℝ) < 4 * Real.log (4 * (((idx : ℝ) + 1) ^ 2) / δ_H) + 1 :=
    Nat.ceil_lt_add_one (by
      have : 1 ≤ 4 * (((idx : ℝ) + 1) ^ 2) / δ_H := by
        rw [one_le_div hδH_pos]
        have hidx1 : (1 : ℝ) ≤ (idx : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) idx]
        nlinarith
      exact mul_nonneg (by norm_num) (Real.log_nonneg this))
  have hMdef : (headBlockM idx δ_H : ℝ) = 2 * (headBlockH idx δ_H : ℝ) + 1 := by
    simp [headBlockM]
  linarith

def coordMoMEst (h g : ℕ) (x : Fin ((2 * h + 1) * g) → ℝ) : ℝ :=
  oddMed h fun b : Fin (2 * h + 1) =>
    (1 / (g : ℝ)) * ∑ i : Fin g, x ⟨b.1 * g + i.1, by
      have hb := b.2; have hi := i.2; nlinarith⟩

lemma measurable_coordMoMEst (h g : ℕ) : Measurable (coordMoMEst h g) := by
  unfold coordMoMEst
  refine (measurable_oddMed h).comp (measurable_pi_lambda _ fun b => ?_)
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply _)

lemma coordMoMEst_hoeffding {h g : ℕ} (hg : 0 < g) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {R s σ2 r : ℝ} (hsupp : ∀ᵐ x ∂ν, x ∈ Set.Icc 0 R)
    (hmean : ∫ x, x ∂ν = s) (hvar : ∫ x, (x - s) ^ 2 ∂ν = σ2)
    (hr_pos : 0 < r) (hr : 4 * (σ2 / (g : ℝ)) ≤ r ^ 2) :
    (Measure.pi (fun _ : Fin ((2 * h + 1) * g) => ν)
      {x | r < |coordMoMEst h g x - s|}).toReal ≤
      Real.exp (-((2 * h + 1 : ℕ) : ℝ) / 8) := by
  let pack : (Fin ((2 * h + 1) * g) → ℝ) → (Fin (2 * h + 1) → Fin g → ℝ) :=
    fun x b i => x ⟨b.1 * g + i.1, by have hb := b.2; have hi := i.2; nlinarith⟩
  have hpack_meas : Measurable pack :=
    measurable_pi_lambda _ fun b => measurable_pi_lambda _ fun i => measurable_pi_apply _
  have hpack_mp : (Measure.pi (fun _ : Fin ((2 * h + 1) * g) => ν)).map pack =
      Measure.pi (fun _ : Fin (2 * h + 1) => Measure.pi (fun _ : Fin g => ν)) := by
    let e0 : (Σ _ : Fin (2 * h + 1), Fin g) ≃ Fin ((2 * h + 1) * g) :=
      (Equiv.sigmaEquivProd (Fin (2 * h + 1)) (Fin g)).trans finProdFinEquiv
    let e1 : (Fin ((2 * h + 1) * g) → ℝ) ≃ᵐ ((p : Σ _ : Fin (2 * h + 1), Fin g) → ℝ) :=
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e0).symm
    let e2 : ((p : Σ _ : Fin (2 * h + 1), Fin g) → ℝ) ≃ᵐ (Fin (2 * h + 1) → Fin g → ℝ) :=
      MeasurableEquiv.piCurry (fun _ _ => ℝ)
    have hcomp : pack = e2 ∘ e1 := by
      ext x b i
      change x ⟨b.1 * g + i.1, _⟩ = x (finProdFinEquiv (b, i))
      congr 1
      exact Fin.ext (by simp [finProdFinEquiv, Nat.add_comm, Nat.mul_comm])
    rw [hcomp, ← Measure.map_map e2.measurable e1.measurable]
    have hmp1 : (Measure.pi (fun _ : Fin ((2 * h + 1) * g) => ν)).map e1 =
        Measure.pi (fun _ : Σ _ : Fin (2 * h + 1), Fin g => ν) := by
      have hmp := MeasureTheory.measurePreserving_piCongrLeft
        (fun _ : Fin ((2 * h + 1) * g) => ν) e0
      exact hmp.symm.map_eq
    rw [hmp1]
    exact measure_pi_curry_eq (fun _ : Fin (2 * h + 1) => g) (fun _ => ν)
  let Y : Fin (2 * h + 1) → (Fin g → ℝ) → ℝ := fun _ z => (1 / (g : ℝ)) * ∑ i : Fin g, z i
  have hY_meas : ∀ b, Measurable (Y b) := fun _ =>
    measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i)
  have hmeas_target : MeasurableSet {z : Fin (2 * h + 1) → Fin g → ℝ |
      r < |oddMed h (fun b => Y b (z b)) - s|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp
      (((measurable_oddMed h).comp (measurable_pi_lambda _ fun b =>
        (hY_meas b).comp (measurable_pi_apply b))).sub measurable_const))
  have hset_eq : (Measure.pi (fun _ : Fin ((2 * h + 1) * g) => ν)
      {x | r < |coordMoMEst h g x - s|}) =
      (Measure.pi (fun _ : Fin (2 * h + 1) => Measure.pi (fun _ : Fin g => ν))
      {z | r < |oddMed h (fun b => Y b (z b)) - s|}) := by
    rw [← hpack_mp, Measure.map_apply hpack_meas hmeas_target]
    rfl
  rw [hset_eq]
  refine oddMed_hoeffding_pi h (fun _ => Measure.pi (fun _ : Fin g => ν)) Y hY_meas (s := s) (r := r) ?_
  intro b
  obtain ⟨hbm_supp, _, hbm_var⟩ := blockMean_mean_var hg hsupp hmean hvar
  have hint_sq : Integrable (fun z : Fin g → ℝ => (Y b z - s) ^ 2) (Measure.pi (fun _ : Fin g => ν)) := by
    refine Integrable.of_bound (((hY_meas b).sub measurable_const).pow_const 2).aestronglyMeasurable
      ((max |R| 0 + |s|) ^ 2) ?_
    filter_upwards [hbm_supp] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    have h1 : |Y b z - s| ≤ max |R| 0 + |s| := by
      refine le_trans (abs_sub _ _) (add_le_add_right ?_ _)
      rw [abs_of_nonneg hz.1]; exact le_trans hz.2 (le_trans (le_abs_self R) (le_max_left _ _))
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  calc (Measure.pi (fun _ : Fin g => ν)).real {z | r < |Y b z - s|}
      ≤ (∫ z, (Y b z - s) ^ 2 ∂Measure.pi (fun _ : Fin g => ν)) / r ^ 2 :=
        chebyshev_real hint_sq hr_pos
    _ = (σ2 / (g : ℝ)) / r ^ 2 := by rw [hbm_var]
    _ ≤ 1 / 4 := by rw [div_le_iff₀ (sq_pos_of_pos hr_pos)]; linarith

-- Lemma U4: Head coordinatewise MoM theorem
lemma lemma_U4 {K J : ℕ} (hJ : 0 < J) {R δ δ_H B_H : ℝ}
    (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hδH_lo : δ / 2 ≤ δ_H) (hδH_hi : δ_H ≤ 1)
    (hδH_pos : 0 < δ_H) (hBH : 0 < B_H)
    {c : Fin J → ℝ} (hc : ∀ j, 0 < c j)
    {σ2 : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ2 k j)
    (perm : Equiv.Perm (Fin K)) (m : ℕ) (hm : 1 ≤ m) (hmK : m ≤ K)
    (n : Fin K → ℕ)
    (hn_ge : ∀ i ∈ headIdx (K := K) m,
      let k := perm i
      let M_i := headBlockM i.1 δ_H
      let denom := ∑ r ∈ headIdx (K := K) m, (headBlockM r.1 δ_H : ℝ) * wVec hJ c σ2 (perm r)
      let b_k := B_H * ((M_i : ℝ) * wVec hJ c σ2 k / denom)
      let g_k := 1 + Nat.floor (b_k / ((M_i : ℝ) * cStar hJ c σ2 k))
      M_i * g_k ≤ n k) :
    let w := wVec hJ c σ2
    let r_H := (2 / Real.sqrt B_H) *
      (4 * E_head_inf w perm m +
        Real.sqrt (20 * Real.log (1 / δ)) * Real.sqrt (∑ i ∈ headIdx (K := K) m, w (perm i)))
    ∃ est_H : ((k : Fin K) → Fin (n k) → ℝ) → (Fin K → ℝ),
      Measurable est_H ∧
      ∀ P : ModelInstance σ2 R,
        (Measure.pi (fun k : Fin K => Measure.pi (fun _ : Fin (n k) => P.law k (jStar hJ c σ2 k)))
          {X | r_H < lpNormOn .infty ((headIdx (K := K) m).image perm) (est_H X - P.mean)}).toReal ≤
          δ_H := by
  classical
  intro w r_H
  set denom := ∑ r ∈ headIdx (K := K) m, (headBlockM r.1 δ_H : ℝ) * w (perm r)
  have hhead_ne : (headIdx (K := K) m).Nonempty :=
    ⟨⟨0, lt_of_lt_of_le hm hmK⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
  have hw_pos : ∀ k, 0 < w k := fun k => wVec_pos hJ hc hσ k
  have hdenom_pos : 0 < denom := by
    refine sum_pos (fun i _ => mul_pos ?_ (hw_pos _)) hhead_ne
    simp only [headBlockM]; positivity
  let b_of : Fin K → ℝ := fun i =>
    B_H * ((headBlockM i.1 δ_H : ℝ) * w (perm i) / denom)
  let g_of : Fin K → ℕ := fun i =>
    1 + Nat.floor (b_of i / ((headBlockM i.1 δ_H : ℝ) * cStar hJ c σ2 (perm i)))
  let est_H : ((k : Fin K) → Fin (n k) → ℝ) → (Fin K → ℝ) := fun X k =>
    if hi : perm.symm k ∈ headIdx (K := K) m then
      have hlen : headBlockM (perm.symm k).1 δ_H * g_of (perm.symm k) ≤ n k := by
        have h1 := hn_ge (perm.symm k) hi
        simpa [b_of, g_of, denom, w] using h1
      coordMoMEst (headBlockH (perm.symm k).1 δ_H) (g_of (perm.symm k))
        (fun t => X k ⟨t.1, lt_of_lt_of_le t.2 hlen⟩)
    else 0
  have hest_meas : Measurable est_H := by
    refine measurable_pi_lambda _ fun k => ?_
    dsimp only [est_H]
    split_ifs with hi
    · exact (measurable_coordMoMEst _ _).comp (measurable_pi_lambda _ fun t =>
        (measurable_pi_apply _).comp (measurable_pi_apply k))
    · exact measurable_const
  refine ⟨est_H, hest_meas, fun P => ?_⟩
  set μ_X := Measure.pi (fun k : Fin K => Measure.pi (fun _ : Fin (n k) => P.law k (jStar hJ c σ2 k)))
  set V_H := denom / B_H
  set r0 := 2 * Real.sqrt V_H
  have hV_pos : 0 < V_H := div_pos hdenom_pos hBH
  have hr0_pos : 0 < r0 := by positivity
  have hr0_le : r0 ≤ r_H := by
    have hdenom_le : denom ≤
        16 * (∑ i ∈ headIdx (K := K) m, w (perm i) * Real.log (Real.exp 1 * ((i.1 : ℝ) + 1))) +
        20 * Real.log (1 / δ) * (∑ i ∈ headIdx (K := K) m, w (perm i)) := by
      calc denom = ∑ i ∈ headIdx (K := K) m, (headBlockM i.1 δ_H : ℝ) * w (perm i) := rfl
        _ ≤ ∑ i ∈ headIdx (K := K) m,
              (16 * Real.log (Real.exp 1 * ((i.1 : ℝ) + 1)) + 20 * Real.log (1 / δ)) * w (perm i) :=
            sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (headBlockM_le hδ0 hδ4 hδH_lo hδH_hi) (hw_pos _).le
        _ = 16 * (∑ i ∈ headIdx (K := K) m, w (perm i) * Real.log (Real.exp 1 * ((i.1 : ℝ) + 1))) +
            20 * Real.log (1 / δ) * (∑ i ∈ headIdx (K := K) m, w (perm i)) := by
            simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
            exact congrArg₂ (· + ·)
              (sum_congr rfl fun i _ => by ring)
              (sum_congr rfl fun i _ => by ring)
    have hsqrt_le : Real.sqrt denom ≤
        4 * E_head_inf w perm m +
        Real.sqrt (20 * Real.log (1 / δ)) * Real.sqrt (∑ i ∈ headIdx (K := K) m, w (perm i)) := by
      have hA : 0 ≤ 16 * (∑ i ∈ headIdx (K := K) m, w (perm i) * Real.log (Real.exp 1 * ((i.1 : ℝ) + 1))) :=
        mul_nonneg (by norm_num) (sum_nonneg fun i _ =>
          mul_nonneg (hw_pos _).le (le_trans zero_le_one (one_le_log_exp_mul_succ _)))
      have hB : 0 ≤ 20 * Real.log (1 / δ) * (∑ i ∈ headIdx (K := K) m, w (perm i)) :=
        mul_nonneg (mul_nonneg (by norm_num) (log_inv_delta_pos hδ0 hδ4).le)
          (sum_nonneg fun i _ => (hw_pos _).le)
      have hsq16 : Real.sqrt 16 = 4 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      calc Real.sqrt denom
          ≤ Real.sqrt (16 * (∑ i ∈ headIdx (K := K) m, w (perm i) * Real.log (Real.exp 1 * ((i.1 : ℝ) + 1))) +
              20 * Real.log (1 / δ) * (∑ i ∈ headIdx (K := K) m, w (perm i))) := Real.sqrt_le_sqrt hdenom_le
        _ ≤ Real.sqrt (16 * (∑ i ∈ headIdx (K := K) m, w (perm i) * Real.log (Real.exp 1 * ((i.1 : ℝ) + 1)))) +
            Real.sqrt (20 * Real.log (1 / δ) * (∑ i ∈ headIdx (K := K) m, w (perm i))) := by
            refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
            rw [add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]
            nlinarith [Real.sqrt_nonneg (16 * ∑ i ∈ headIdx (K := K) m, w (perm i) * Real.log (Real.exp 1 * ((i.1 : ℝ) + 1))),
              Real.sqrt_nonneg (20 * Real.log (1 / δ) * ∑ i ∈ headIdx (K := K) m, w (perm i))]
        _ = 4 * E_head_inf w perm m +
            Real.sqrt (20 * Real.log (1 / δ)) * Real.sqrt (∑ i ∈ headIdx (K := K) m, w (perm i)) := by
            rw [Real.sqrt_mul (by norm_num), hsq16,
              Real.sqrt_mul (mul_nonneg (by norm_num) (log_inv_delta_pos hδ0 hδ4).le)]
            rfl
    dsimp only [r0, r_H, V_H]
    rw [Real.sqrt_div hdenom_pos.le]
    calc 2 * (Real.sqrt denom / Real.sqrt B_H)
        = (2 / Real.sqrt B_H) * Real.sqrt denom := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
  have hsub : {X : (k : Fin K) → Fin (n k) → ℝ |
      r_H < lpNormOn .infty ((headIdx (K := K) m).image perm) (est_H X - P.mean)} ⊆
      ⋃ i ∈ headIdx (K := K) m, {X | r0 < |est_H X (perm i) - P.mean (perm i)|} := by
    intro X hX
    simp only [Set.mem_setOf_eq] at hX
    have hgt : r0 < lpNormOn .infty ((headIdx (K := K) m).image perm) (est_H X - P.mean) :=
      lt_of_le_of_lt hr0_le hX
    rw [lpNormOn, dif_pos (hhead_ne.image perm), Finset.lt_sup'_iff] at hgt
    obtain ⟨k, hk, hgk⟩ := hgt
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    exact Set.mem_biUnion hi hgk
  have hcoord_prob : ∀ i ∈ headIdx (K := K) m,
      (μ_X {X | r0 < |est_H X (perm i) - P.mean (perm i)|}).toReal ≤
        δ_H / (4 * ((i.1 : ℝ) + 1) ^ 2) := by
    intro i hi
    set k := perm i
    have hlen : headBlockM i.1 δ_H * g_of i ≤ n k := by
      simpa [k, b_of, g_of, denom, w] using hn_ge i hi
    let proj : ((k' : Fin K) → Fin (n k') → ℝ) → (Fin (headBlockM i.1 δ_H * g_of i) → ℝ) :=
      fun X t => X k ⟨t.1, lt_of_lt_of_le t.2 hlen⟩
    have hproj_meas : Measurable proj :=
      measurable_pi_lambda _ fun t => (measurable_pi_apply _).comp (measurable_pi_apply k)
    have hproj_mp : μ_X.map proj =
        Measure.pi (fun _ : Fin (headBlockM i.1 δ_H * g_of i) => P.law k (jStar hJ c σ2 k)) := by
      let slice : (Fin (n k) → ℝ) → (Fin (headBlockM i.1 δ_H * g_of i) → ℝ) :=
        fun x t => x ⟨t.1, lt_of_lt_of_le t.2 hlen⟩
      have hslice_meas : Measurable slice :=
        measurable_pi_lambda _ fun t => measurable_pi_apply _
      have hcomp : proj = slice ∘ Function.eval k := rfl
      rw [hcomp, ← Measure.map_map hslice_meas (measurable_pi_apply k),
        (MeasureTheory.measurePreserving_eval _ k).map_eq]
      symm
      refine Measure.pi_eq fun s hs => ?_
      rw [Measure.map_apply hslice_meas (MeasurableSet.univ_pi hs)]
      let rect : Fin (n k) → Set ℝ := fun t =>
        if h : t.1 < headBlockM i.1 δ_H * g_of i then s ⟨t.1, h⟩ else Set.univ
      have hpre : slice ⁻¹' Set.univ.pi s = Set.univ.pi rect := by
        ext x
        simp only [Set.mem_preimage, Set.mem_univ_pi]
        constructor
        · intro hx t; dsimp only [rect]; split_ifs with h
          · exact hx ⟨t.1, h⟩
          · exact Set.mem_univ _
        · intro hx t
          have h1 := hx ⟨t.1, lt_of_lt_of_le t.2 hlen⟩
          simpa [rect, t.2] using h1
      rw [hpre, Measure.pi_pi]
      let subFin := Finset.univ.filter (fun t : Fin (n k) => t.1 < headBlockM i.1 δ_H * g_of i)
      have hone : ∀ t : Fin (n k), t ∉ subFin → P.law k (jStar hJ c σ2 k) (rect t) = 1 := by
        intro t ht
        have hnot : ¬ t.1 < headBlockM i.1 δ_H * g_of i := by simpa [subFin] using ht
        simp [rect, hnot]
      rw [← Finset.prod_subset (Finset.subset_univ subFin) (fun t _ ht => hone t ht)]
      refine Finset.prod_bij (fun t ht => ⟨t.1, (Finset.mem_filter.mp ht).2⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro t₁ _ t₂ _ heq; exact Fin.ext (Fin.mk.inj heq)
      · intro t _; exact ⟨⟨t.1, lt_of_lt_of_le t.2 hlen⟩, by simp [subFin, t.2], Fin.ext rfl⟩
      · intro t ht; simp [rect, (Finset.mem_filter.mp ht).2]
    have hest_at : ∀ X, est_H X k = coordMoMEst (headBlockH i.1 δ_H) (g_of i) (proj X) := by
      intro X
      have hsymm : perm.symm k = i := perm.symm_apply_apply i
      dsimp only [est_H]
      have hmem : perm.symm k ∈ headIdx (K := K) m := hsymm.symm ▸ hi
      rw [dif_pos hmem]
      generalize_proofs hp1
      revert hp1
      rw [hsymm]
      intro _
      rfl
    have hmeas_c : MeasurableSet {x : Fin (headBlockM i.1 δ_H * g_of i) → ℝ |
        r0 < |coordMoMEst (headBlockH i.1 δ_H) (g_of i) x - P.mean k|} :=
      measurableSet_lt measurable_const
        (continuous_abs.measurable.comp ((measurable_coordMoMEst _ _).sub measurable_const))
    have hmeq : μ_X {X | r0 < |est_H X k - P.mean k|} =
        (Measure.pi (fun _ : Fin (headBlockM i.1 δ_H * g_of i) => P.law k (jStar hJ c σ2 k)))
          {x | r0 < |coordMoMEst (headBlockH i.1 δ_H) (g_of i) x - P.mean k|} := by
      rw [← hproj_mp, Measure.map_apply hproj_meas hmeas_c]
      congr 1; ext X; simp [hest_at X]
    rw [hmeq]
    have hgk_pos : 0 < g_of i := by simp only [g_of]; omega
    have hvar_le : 4 * (σ2 k (jStar hJ c σ2 k) / (g_of i : ℝ)) ≤ r0 ^ 2 := by
      have hgk_gt : b_of i / ((headBlockM i.1 δ_H : ℝ) * cStar hJ c σ2 k) < (g_of i : ℝ) := by
        simp only [g_of, Nat.cast_add, Nat.cast_one]
        linarith [Nat.lt_floor_add_one (b_of i / ((headBlockM i.1 δ_H : ℝ) * cStar hJ c σ2 k))]
      have hM_pos : (0 : ℝ) < (headBlockM i.1 δ_H : ℝ) := by simp only [headBlockM]; positivity
      have hc_pos : 0 < cStar hJ c σ2 k := cStar_pos hJ hc σ2 k
      have hprod_gt : b_of i < (headBlockM i.1 δ_H : ℝ) * cStar hJ c σ2 k * (g_of i : ℝ) := by
        have := mul_lt_mul_of_pos_left hgk_gt (mul_pos hM_pos hc_pos)
        rw [mul_div_cancel₀ _ (mul_pos hM_pos hc_pos).ne'] at this
        linarith
      have hfrac : σ2 k (jStar hJ c σ2 k) / (g_of i : ℝ) ≤ V_H := by
        have hcw : cStar hJ c σ2 k * σ2 k (jStar hJ c σ2 k) = w k :=
          cStar_mul_sigma2_eq_wVec hJ c σ2 k
        have hb_pos : 0 < b_of i := by
          dsimp only [b_of]; exact mul_pos hBH (div_pos (mul_pos hM_pos (hw_pos _)) hdenom_pos)
        calc σ2 k (jStar hJ c σ2 k) / (g_of i : ℝ)
            = (headBlockM i.1 δ_H : ℝ) * w k / ((headBlockM i.1 δ_H : ℝ) * cStar hJ c σ2 k * (g_of i : ℝ)) := by
              rw [← hcw]; field_simp
          _ ≤ (headBlockM i.1 δ_H : ℝ) * w k / b_of i :=
              div_le_div_of_nonneg_left (mul_nonneg hM_pos.le (hw_pos _).le) hb_pos hprod_gt.le
          _ = V_H := by
              dsimp only [b_of, V_H, k]
              have hwk : w (perm i) ≠ 0 := (hw_pos (perm i)).ne'
              field_simp
      dsimp only [r0]
      rw [mul_pow, Real.sq_sqrt hV_pos.le]
      linarith
    have hhoeff := coordMoMEst_hoeffding (h := headBlockH i.1 δ_H) hgk_pos
      (P.support_Icc k (jStar hJ c σ2 k)) (P.mean_eq k (jStar hJ c σ2 k))
      (P.var_eq k (jStar hJ c σ2 k)) hr0_pos hvar_le
    refine le_trans hhoeff ?_
    have hexp_le : -((headBlockM i.1 δ_H : ℝ)) / 8 ≤ Real.log (δ_H / (4 * ((i.1 : ℝ) + 1) ^ 2)) := by
      have hceil : 4 * Real.log (4 * (((i.1 : ℝ) + 1) ^ 2) / δ_H) ≤ (headBlockH i.1 δ_H : ℝ) :=
        Nat.le_ceil _
      have hMdef : (headBlockM i.1 δ_H : ℝ) = 2 * (headBlockH i.1 δ_H : ℝ) + 1 := by simp [headBlockM]
      have hneg : Real.log (δ_H / (4 * ((i.1 : ℝ) + 1) ^ 2)) =
          -Real.log (4 * (((i.1 : ℝ) + 1) ^ 2) / δ_H) := by
        rw [← Real.log_inv, inv_div]
      rw [hneg]
      linarith
    calc Real.exp (-((headBlockM i.1 δ_H : ℝ)) / 8)
        ≤ Real.exp (Real.log (δ_H / (4 * ((i.1 : ℝ) + 1) ^ 2))) := Real.exp_le_exp.mpr hexp_le
      _ = δ_H / (4 * ((i.1 : ℝ) + 1) ^ 2) := Real.exp_log (by positivity)
  have hsum_le : (μ_X {X | r_H < lpNormOn .infty ((headIdx (K := K) m).image perm) (est_H X - P.mean)}).toReal ≤
      ∑ i ∈ headIdx (K := K) m, (μ_X {X | r0 < |est_H X (perm i) - P.mean (perm i)|}).toReal := by
    rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top μ_X _)]
    exact ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr fun _ _ => measure_lt_top μ_X _).ne
      (le_trans (measure_mono hsub) (measure_biUnion_finset_le _ _))
  have hbasel : ∑ i ∈ headIdx (K := K) m, δ_H / (4 * ((i.1 : ℝ) + 1) ^ 2) ≤ δ_H / 2 := by
    have hrew : ∑ i ∈ headIdx (K := K) m, δ_H / (4 * ((i.1 : ℝ) + 1) ^ 2) =
        (δ_H / 4) * ∑ i ∈ headIdx (K := K) m, (1 : ℝ) / ((i.1 : ℝ) + 1) ^ 2 := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun i _ => by field_simp
    rw [hrew]
    have hbij : ∑ i ∈ headIdx (K := K) m, (1 : ℝ) / ((i.1 : ℝ) + 1) ^ 2 =
        ∑ r ∈ Finset.range m, (1 : ℝ) / ((r : ℝ) + 1) ^ 2 := by
      refine Finset.sum_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
      · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro r hr
        have hrm := Finset.mem_range.mp hr
        exact ⟨⟨r, lt_of_lt_of_le hrm hmK⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrm⟩, rfl⟩
      · intro _ _; rfl
    rw [hbij]
    have h2 := sum_inv_sq_le_two m
    nlinarith
  calc (μ_X {X | r_H < lpNormOn .infty ((headIdx (K := K) m).image perm) (est_H X - P.mean)}).toReal
      ≤ ∑ i ∈ headIdx (K := K) m, (μ_X {X | r0 < |est_H X (perm i) - P.mean (perm i)|}).toReal := hsum_le
    _ ≤ ∑ i ∈ headIdx (K := K) m, δ_H / (4 * ((i.1 : ℝ) + 1) ^ 2) := sum_le_sum hcoord_prob
    _ ≤ δ_H / 2 := hbasel
    _ ≤ δ_H := by linarith

end

-- ============================================================================
-- Part 3B: Complete Minimax Upper Bound for all p in [1, infty]
-- ============================================================================

section
open Finset Real MeasureTheory ProbabilityTheory
open scoped ENNReal

-- Section 1: Analytic and measure-theoretic helpers for Part3B

lemma largeBudget_pos {K J : ℕ} (hK : 0 < K) (hJ : 0 < J) {δ B : ℝ}
    (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) {c : Fin J → ℝ} (hc : ∀ j, 0 < c j)
    (σ2 : Fin K → Fin J → ℝ) (p : LpParam) (perm : Equiv.Perm (Fin K))
    (hB : LargeBudget hJ p δ B c σ2 perm) : 0 < B := by
  have hlog := log_inv_delta_pos hδ0 hδ4
  have hsum : 0 < ∑ i : Fin K, cStar hJ c σ2 (perm i) * (lam p i.1 + Real.log (1 / δ)) := by
    refine sum_pos (fun i _ => mul_pos (cStar_pos hJ hc σ2 _) ?_) ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    linarith [one_le_lam p i.1]
  unfold LargeBudget at hB
  linarith

lemma rpow_sum_le_sum_rpow_of_le_one {ι : Type*} (S : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ S, 0 ≤ f i) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (∑ i ∈ S, f i) ^ α ≤ ∑ i ∈ S, (f i) ^ α := by
  classical
  revert hf
  refine Finset.induction_on S ?_ ?_
  · intro _; simp [Real.zero_rpow hα0.ne']
  · intro a s has ih hf
    rw [Finset.sum_insert has, Finset.sum_insert has]
    have ha : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs : 0 ≤ ∑ i ∈ s, f i := sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have h1 := Real.rpow_add_le_add_rpow ha hs hα0.le hα1
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    linarith

lemma sum_le_rpow_sum_rpow_of_le_one {ι : Type*} (S : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ S, 0 ≤ f i) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∑ i ∈ S, f i ≤ (∑ i ∈ S, (f i) ^ α) ^ (1 / α) := by
  have hnn : 0 ≤ ∑ i ∈ S, f i := sum_nonneg hf
  have h1 := rpow_sum_le_sum_rpow_of_le_one S hf hα0 hα1
  calc ∑ i ∈ S, f i = ((∑ i ∈ S, f i) ^ α) ^ (1 / α) := by
        rw [← rpow_mul hnn, mul_one_div_cancel hα0.ne', rpow_one]
    _ ≤ (∑ i ∈ S, (f i) ^ α) ^ (1 / α) :=
        rpow_le_rpow (rpow_nonneg hnn _) h1 (by positivity)

lemma jensen_rpow_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ a, 0 ≤ f a) {B0 : ℝ} (hf_bd : ∀ᵐ a ∂μ, f a ≤ B0)
    {r : ℝ} (hr : 1 ≤ r) :
    (∫ a, f a ∂μ) ^ r ≤ ∫ a, (f a) ^ r ∂μ := by
  have hr_pos : 0 < r := by linarith
  have hf_int : Integrable f μ :=
    Integrable.of_bound hf_meas.aestronglyMeasurable (max B0 0) (by
      filter_upwards [hf_bd] with a ha
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn a)]
      exact le_trans ha (le_max_left _ _))
  have hfr_int : Integrable (fun a => (f a) ^ r) μ :=
    Integrable.of_bound (hf_meas.pow_const r).aestronglyMeasurable ((max B0 0) ^ r) (by
      filter_upwards [hf_bd] with a ha
      rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (hf_nn a) r)]
      exact rpow_le_rpow (hf_nn a) (le_trans ha (le_max_left _ _)) hr_pos.le)
  rcases eq_or_lt_of_le hr with rfl | hr_gt
  · simp
  set m := ∫ a, f a ∂μ
  have hm_nn : 0 ≤ m := integral_nonneg hf_nn
  rcases eq_or_lt_of_le hm_nn with hm0 | hm_pos
  · rw [← hm0, Real.zero_rpow hr_pos.ne']
    exact integral_nonneg fun a => rpow_nonneg (hf_nn a) r
  have hpoint : ∀ a, r * m ^ (r - 1) * f a ≤ (f a) ^ r + (r - 1) * m ^ r := by
    intro a
    have hw1 : (0 : ℝ) ≤ 1 / r := by positivity
    have hw2 : (0 : ℝ) ≤ (r - 1) / r := div_nonneg (sub_nonneg.mpr hr) hr_pos.le
    have hwsum : 1 / r + (r - 1) / r = 1 := by field_simp; ring
    have hy := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
      (rpow_nonneg (hf_nn a) r) (rpow_nonneg hm_nn r) hwsum
    rw [← rpow_mul (hf_nn a), mul_one_div_cancel hr_pos.ne', rpow_one,
      ← rpow_mul hm_nn, mul_div_cancel₀ _ hr_pos.ne'] at hy
    have hmul := mul_le_mul_of_nonneg_left hy hr_pos.le
    have hlhs : r * (f a * m ^ (r - 1)) = r * m ^ (r - 1) * f a := by ring
    have hrhs : r * (1 / r * f a ^ r + (r - 1) / r * m ^ r) = f a ^ r + (r - 1) * m ^ r := by
      field_simp
    linarith
  have hint_lhs : Integrable (fun a => r * m ^ (r - 1) * f a) μ := hf_int.const_mul _
  have hint_rhs : Integrable (fun a => (f a) ^ r + (r - 1) * m ^ r) μ :=
    hfr_int.add (integrable_const ((r - 1) * m ^ r))
  have hint := integral_mono hint_lhs hint_rhs hpoint
  rw [integral_const_mul, integral_add hfr_int (integrable_const _), integral_const] at hint
  simp only [measureReal_univ_eq_one, one_smul] at hint
  have hmr : m ^ (r - 1) * m = m ^ r := by
    rw [← rpow_add_one hm_pos.ne', sub_add_cancel]
  have hrew : r * m ^ (r - 1) * m = r * m ^ r := by rw [mul_assoc, hmr]
  linarith

lemma integral_rpow_inv_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ a, 0 ≤ f a) {B0 : ℝ} (hf_bd : ∀ᵐ a ∂μ, f a ≤ B0)
    {r : ℝ} (hr : 1 ≤ r) :
    ∫ a, (f a) ^ (1 / r) ∂μ ≤ (∫ a, f a ∂μ) ^ (1 / r) := by
  have hr_pos : 0 < r := by linarith
  have h1 := jensen_rpow_integral (μ := μ) (f := fun a => (f a) ^ (1 / r))
    (hf_meas.pow_const (1 / r)) (fun a => rpow_nonneg (hf_nn a) _)
    (B0 := (max B0 0) ^ (1 / r))
    (by
      filter_upwards [hf_bd] with a ha
      exact rpow_le_rpow (hf_nn a) (le_trans ha (le_max_left _ _)) (by positivity)) hr
  have hrew : (fun a => ((f a) ^ (1 / r)) ^ r) = f := by
    ext a; rw [← rpow_mul (hf_nn a), one_div_mul_cancel hr_pos.ne', rpow_one]
  rw [hrew] at h1
  have hnn : 0 ≤ ∫ a, (f a) ^ (1 / r) ∂μ := integral_nonneg fun a => rpow_nonneg (hf_nn a) _
  calc ∫ a, (f a) ^ (1 / r) ∂μ = ((∫ a, (f a) ^ (1 / r) ∂μ) ^ r) ^ (1 / r) := by
        rw [← rpow_mul hnn, mul_one_div_cancel hr_pos.ne', rpow_one]
    _ ≤ (∫ a, f a ∂μ) ^ (1 / r) := rpow_le_rpow (rpow_nonneg hnn r) h1 (by positivity)

lemma minkowski_finset_rpow {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] (S : Finset ι) {f : ι → α → ℝ}
    (hf_meas : ∀ k ∈ S, Measurable (f k))
    (hf_nn : ∀ k ∈ S, ∀ a, 0 ≤ f k a)
    {B0 : ℝ} (hf_bd : ∀ k ∈ S, ∀ᵐ a ∂μ, f k a ≤ B0)
    {r : ℝ} (hr : 1 ≤ r) :
    (∫ a, (∑ k ∈ S, f k a) ^ r ∂μ) ^ (1 / r) ≤
      ∑ k ∈ S, (∫ a, (f k a) ^ r ∂μ) ^ (1 / r) := by
  have hr_pos : 0 < r := by linarith
  have hfr_int : ∀ k ∈ S, Integrable (fun a => (f k a) ^ r) μ := fun k hk =>
    Integrable.of_bound ((hf_meas k hk).pow_const r).aestronglyMeasurable ((max B0 0) ^ r) (by
      filter_upwards [hf_bd k hk] with a ha
      rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (hf_nn k hk a) r)]
      exact rpow_le_rpow (hf_nn k hk a) (le_trans ha (le_max_left _ _)) hr_pos.le)
  have hsum_meas : Measurable (fun a => ∑ k ∈ S, f k a) :=
    Finset.measurable_sum S fun k hk => hf_meas k hk
  have hsum_nn : ∀ a, 0 ≤ ∑ k ∈ S, f k a := fun a => sum_nonneg fun k hk => hf_nn k hk a
  have hsum_bd : ∀ᵐ a ∂μ, ∑ k ∈ S, f k a ≤ (S.card : ℝ) * max B0 0 := by
    filter_upwards [ae_forall_finset S hf_bd] with a ha
    calc ∑ k ∈ S, f k a ≤ ∑ _k ∈ S, max B0 0 :=
          sum_le_sum fun k hk => le_trans (ha k hk) (le_max_left _ _)
      _ = (S.card : ℝ) * max B0 0 := by simp [Finset.sum_const, nsmul_eq_mul]
  have hsumr_int : Integrable (fun a => (∑ k ∈ S, f k a) ^ r) μ :=
    Integrable.of_bound (hsum_meas.pow_const r).aestronglyMeasurable (((S.card : ℝ) * max B0 0) ^ r) (by
      filter_upwards [hsum_bd] with a ha
      rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (hsum_nn a) r)]
      exact rpow_le_rpow (hsum_nn a) ha hr_pos.le)
  let c : ι → ℝ := fun k => (∫ a, (f k a) ^ r ∂μ) ^ (1 / r)
  by_cases hS : S.Nonempty
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    let δ := ε / (S.card : ℝ)
    have hδ : 0 < δ := div_pos hε (Nat.cast_pos.mpr hS.card_pos)
    let c' : ι → ℝ := fun k => c k + δ
    have hc'_pos : ∀ k ∈ S, 0 < c' k := fun k hk => by
      have : 0 ≤ c k := rpow_nonneg (integral_nonneg fun a => rpow_nonneg (hf_nn k hk a) r) _
      linarith
    set C := ∑ k ∈ S, c' k
    have hC_pos : 0 < C := sum_pos hc'_pos hS
    have hC_eq : C = (∑ k ∈ S, c k) + ε := by
      simp only [C, c', Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, δ]
      have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
      field_simp
    rw [← hC_eq]
    have hconv := convexOn_rpow hr
    have hpt : ∀ a, ((∑ k ∈ S, f k a) / C) ^ r ≤
        ∑ k ∈ S, (c' k / C) * (f k a / c' k) ^ r := by
      intro a
      have hsum_eq : (∑ k ∈ S, f k a) / C = ∑ k ∈ S, (c' k / C) * (f k a / c' k) := by
        rw [Finset.sum_div]
        refine sum_congr rfl fun k hk => ?_
        have hck : c' k ≠ 0 := (hc'_pos k hk).ne'
        field_simp
      rw [hsum_eq]
      have h1 := hconv.map_sum_le (t := S) (w := fun k => c' k / C) (p := fun k => f k a / c' k)
        (fun k hk => div_nonneg (hc'_pos k hk).le hC_pos.le)
        (by rw [← Finset.sum_div, div_self hC_pos.ne'])
        (fun k hk => div_nonneg (hf_nn k hk a) (hc'_pos k hk).le)
      simpa only [smul_eq_mul] using h1
    have hint_lhs : Integrable (fun a => ((∑ k ∈ S, f k a) / C) ^ r) μ := by
      have heq : (fun a => ((∑ k ∈ S, f k a) / C) ^ r) =
          fun a => (1 / C ^ r) * (∑ k ∈ S, f k a) ^ r := by
        ext a; rw [div_rpow (hsum_nn a) hC_pos.le]; ring
      rw [heq]; exact hsumr_int.const_mul _
    have hint_rhs : Integrable (fun a => ∑ k ∈ S, (c' k / C) * (f k a / c' k) ^ r) μ := by
      refine integrable_finset_sum S fun k hk => ?_
      have heq : (fun a => (c' k / C) * (f k a / c' k) ^ r) =
          fun a => ((c' k / C) / (c' k) ^ r) * (f k a) ^ r := by
        ext a; rw [div_rpow (hf_nn k hk a) (hc'_pos k hk).le]; ring
      rw [heq]; exact (hfr_int k hk).const_mul _
    have hint_le := integral_mono hint_lhs hint_rhs hpt
    have hlhs_eq : ∫ a, ((∑ k ∈ S, f k a) / C) ^ r ∂μ =
        (∫ a, (∑ k ∈ S, f k a) ^ r ∂μ) / C ^ r := by
      have heq : (fun a => ((∑ k ∈ S, f k a) / C) ^ r) =
          fun a => (1 / C ^ r) * (∑ k ∈ S, f k a) ^ r := by
        ext a; rw [div_rpow (hsum_nn a) hC_pos.le]; ring
      rw [heq, integral_const_mul]; ring
    have hrhs_le : ∫ a, (∑ k ∈ S, (c' k / C) * (f k a / c' k) ^ r) ∂μ ≤ 1 := by
      rw [integral_finset_sum S fun k hk => by
        have heq : (fun a => (c' k / C) * (f k a / c' k) ^ r) =
            fun a => ((c' k / C) / (c' k) ^ r) * (f k a) ^ r := by
          ext a; rw [div_rpow (hf_nn k hk a) (hc'_pos k hk).le]; ring
        rw [heq]; exact (hfr_int k hk).const_mul _]
      calc ∑ k ∈ S, ∫ a, (c' k / C) * (f k a / c' k) ^ r ∂μ
          ≤ ∑ k ∈ S, c' k / C := by
            refine sum_le_sum fun k hk => ?_
            have heq : (fun a => (c' k / C) * (f k a / c' k) ^ r) =
                fun a => (c' k / C) * ((1 / (c' k) ^ r) * (f k a) ^ r) := by
              ext a; rw [div_rpow (hf_nn k hk a) (hc'_pos k hk).le]; ring
            rw [heq, integral_const_mul, integral_const_mul]
            have hck_r : ∫ a, (f k a) ^ r ∂μ ≤ (c' k) ^ r := by
              have hnn_int : 0 ≤ ∫ a, (f k a) ^ r ∂μ :=
                integral_nonneg fun a => rpow_nonneg (hf_nn k hk a) r
              calc ∫ a, (f k a) ^ r ∂μ = (c k) ^ r := by
                    simp only [c, ← rpow_mul hnn_int, one_div_mul_cancel hr_pos.ne', rpow_one]
                _ ≤ (c' k) ^ r := rpow_le_rpow (rpow_nonneg hnn_int _) (by simp [c']; linarith) hr_pos.le
            have hfrac : (1 / (c' k) ^ r) * ∫ a, (f k a) ^ r ∂μ ≤ 1 := by
              rw [one_div_mul_eq_div, div_le_one (rpow_pos_of_pos (hc'_pos k hk) r)]
              exact hck_r
            calc (c' k / C) * ((1 / (c' k) ^ r) * ∫ a, (f k a) ^ r ∂μ)
                ≤ (c' k / C) * 1 := mul_le_mul_of_nonneg_left hfrac (div_nonneg (hc'_pos k hk).le hC_pos.le)
              _ = c' k / C := mul_one _
        _ = 1 := by rw [← Finset.sum_div, div_self hC_pos.ne']
    have hdiv_le : (∫ a, (∑ k ∈ S, f k a) ^ r ∂μ) / C ^ r ≤ 1 := by linarith
    have hmul_le : ∫ a, (∑ k ∈ S, f k a) ^ r ∂μ ≤ C ^ r :=
      (div_le_one (rpow_pos_of_pos hC_pos r)).mp hdiv_le
    calc (∫ a, (∑ k ∈ S, f k a) ^ r ∂μ) ^ (1 / r)
        ≤ (C ^ r) ^ (1 / r) := rpow_le_rpow (integral_nonneg fun a => rpow_nonneg (hsum_nn a) r)
            hmul_le (by positivity)
      _ = C := by rw [← rpow_mul hC_pos.le, mul_one_div_cancel hr_pos.ne', rpow_one]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp [Real.zero_rpow hr_pos.ne', Real.zero_rpow (inv_ne_zero hr_pos.ne')]

-- Product measure pushforward utilities

lemma measurePreserving_pi_flip {K M : ℕ} (ν : Fin K → Fin M → Measure ℝ)
    [∀ k b, IsProbabilityMeasure (ν k b)] :
    (Measure.pi (fun k : Fin K => Measure.pi (fun b : Fin M => ν k b))).map
      (fun (f : Fin K → Fin M → ℝ) (b : Fin M) (k : Fin K) => f k b) =
    Measure.pi (fun b : Fin M => Measure.pi (fun k : Fin K => ν k b)) := by
  let e1 : ((p : Fin K × Fin M) → ℝ) ≃ᵐ (Fin K → Fin M → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (Equiv.sigmaEquivProd (Fin K) (Fin M))).symm.trans
      (MeasurableEquiv.piCurry (fun _ _ => ℝ))
  let e2 : ((p : Fin K × Fin M) → ℝ) ≃ᵐ (Fin M → Fin K → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ)
      ((Equiv.sigmaEquivProd (Fin M) (Fin K)).trans (Equiv.prodComm (Fin M) (Fin K)))).symm.trans
      (MeasurableEquiv.piCurry (fun _ _ => ℝ))
  have h1 : (Measure.pi (fun k : Fin K => Measure.pi (fun b : Fin M => ν k b))).map e1.symm =
      Measure.pi (fun p : Fin K × Fin M => ν p.1 p.2) := by
    symm
    refine Measure.pi_eq fun u hu => ?_
    rw [Measure.map_apply e1.symm.measurable (MeasurableSet.univ_pi hu)]
    have hpre : e1.symm ⁻¹' Set.univ.pi u =
        Set.univ.pi (fun k : Fin K => Set.univ.pi (fun b : Fin M => u (k, b))) := by
      ext f; simp only [Set.mem_preimage, Set.mem_univ_pi]
      constructor
      · intro h k b; exact h (k, b)
      · intro h ⟨k, b⟩; exact h k b
    rw [hpre, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_prod_type (fun p : Fin K × Fin M => ν p.1 p.2 (u p))).symm
  have h2 : (Measure.pi (fun b : Fin M => Measure.pi (fun k : Fin K => ν k b))).map e2.symm =
      Measure.pi (fun p : Fin K × Fin M => ν p.1 p.2) := by
    symm
    refine Measure.pi_eq fun u hu => ?_
    rw [Measure.map_apply e2.symm.measurable (MeasurableSet.univ_pi hu)]
    have hpre : e2.symm ⁻¹' Set.univ.pi u =
        Set.univ.pi (fun b : Fin M => Set.univ.pi (fun k : Fin K => u (k, b))) := by
      ext f; simp only [Set.mem_preimage, Set.mem_univ_pi]
      constructor
      · intro h b k; exact h (k, b)
      · intro h ⟨k, b⟩; exact h b k
    rw [hpre, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    rw [Finset.prod_comm]
    exact (Fintype.prod_prod_type (fun p : Fin K × Fin M => ν p.1 p.2 (u p))).symm
  have hcomp : (fun (f : Fin K → Fin M → ℝ) (b : Fin M) (k : Fin K) => f k b) = e2 ∘ e1.symm := by
    ext f b k; rfl
  rw [hcomp, ← Measure.map_map e2.measurable e1.symm.measurable, h1, ← h2,
    Measure.map_map e2.measurable e2.symm.measurable]
  have hid : (⇑e2 ∘ ⇑e2.symm) = id := by ext f b k; simp
  rw [hid, Measure.map_id]

lemma measurePreserving_pi_blockMap {n M g : ℕ} (hMg : M * g ≤ n)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (φ : ℝ → ℝ) (hφ : Measurable φ) :
    let blockAvg : (Fin g → ℝ) → ℝ := fun z => (1 / (g : ℝ)) * ∑ i : Fin g, φ (z i)
    let toBlocks : (Fin n → ℝ) → (Fin M → ℝ) := fun x b =>
      (1 / (g : ℝ)) * ∑ i : Fin g, φ (x ⟨b.1 * g + i.1, by have hb := b.2; have hi := i.2; nlinarith⟩)
    (Measure.pi (fun _ : Fin n => ν)).map toBlocks =
      Measure.pi (fun _ : Fin M => (Measure.pi (fun _ : Fin g => ν)).map blockAvg) := by
  intro blockAvg toBlocks
  let slice : (Fin n → ℝ) → (Fin M → Fin g → ℝ) := fun x b i =>
    x ⟨b.1 * g + i.1, by have hb := b.2; have hi := i.2; nlinarith⟩
  have hslice_meas : Measurable slice :=
    measurable_pi_lambda _ fun b => measurable_pi_lambda _ fun i => measurable_pi_apply _
  have hbm_meas : Measurable blockAvg :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ => hφ.comp (measurable_pi_apply i))
  have hslice_mp : (Measure.pi (fun _ : Fin n => ν)).map slice =
      Measure.pi (fun _ : Fin M => Measure.pi (fun _ : Fin g => ν)) := by
    let flat : (Fin n → ℝ) → (Fin (M * g) → ℝ) := fun x t => x ⟨t.1, lt_of_lt_of_le t.2 hMg⟩
    have hflat_meas : Measurable flat := measurable_pi_lambda _ fun t => measurable_pi_apply _
    have hflat_mp : (Measure.pi (fun _ : Fin n => ν)).map flat = Measure.pi (fun _ : Fin (M * g) => ν) := by
      symm
      refine Measure.pi_eq fun s hs => ?_
      rw [Measure.map_apply hflat_meas (MeasurableSet.univ_pi hs)]
      let rect : Fin n → Set ℝ := fun t => if h : t.1 < M * g then s ⟨t.1, h⟩ else Set.univ
      have hpre : flat ⁻¹' Set.univ.pi s = Set.univ.pi rect := by
        ext x; simp only [Set.mem_preimage, Set.mem_univ_pi]
        constructor
        · intro hx t; dsimp only [rect]; split_ifs with h
          · exact hx ⟨t.1, h⟩
          · exact Set.mem_univ _
        · intro hx t; simpa [rect, t.2] using hx ⟨t.1, lt_of_lt_of_le t.2 hMg⟩
      rw [hpre, Measure.pi_pi]
      let subFin := Finset.univ.filter (fun t : Fin n => t.1 < M * g)
      have hone : ∀ t : Fin n, t ∉ subFin → ν (rect t) = 1 := fun t ht => by
        have hnot : ¬ t.1 < M * g := by simpa [subFin] using ht
        simp [rect, hnot]
      rw [← Finset.prod_subset (Finset.subset_univ subFin) (fun t _ ht => hone t ht)]
      refine Finset.prod_bij (fun t ht => ⟨t.1, (Finset.mem_filter.mp ht).2⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro t₁ _ t₂ _ heq; exact Fin.ext (Fin.mk.inj heq)
      · intro t _; exact ⟨⟨t.1, lt_of_lt_of_le t.2 hMg⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩, rfl⟩
      · intro t ht; simp [rect, (Finset.mem_filter.mp ht).2]
    let e0 : (Σ _ : Fin M, Fin g) ≃ Fin (M * g) :=
      (Equiv.sigmaEquivProd (Fin M) (Fin g)).trans finProdFinEquiv
    let e1 : (Fin (M * g) → ℝ) ≃ᵐ ((p : Σ _ : Fin M, Fin g) → ℝ) :=
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e0).symm
    let e2 : ((p : Σ _ : Fin M, Fin g) → ℝ) ≃ᵐ (Fin M → Fin g → ℝ) :=
      MeasurableEquiv.piCurry (fun _ _ => ℝ)
    have hcomp : slice = e2 ∘ e1 ∘ flat := by
      ext x b i
      change x ⟨b.1 * g + i.1, _⟩ = x ⟨(finProdFinEquiv (b, i)).1, _⟩
      congr 1; exact Fin.ext (by simp [finProdFinEquiv, Nat.add_comm, Nat.mul_comm])
    rw [hcomp, ← Measure.map_map e2.measurable (e1.measurable.comp hflat_meas),
      ← Measure.map_map e1.measurable hflat_meas, hflat_mp]
    have hmp1 := (MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin (M * g) => ν) e0).symm.map_eq
    rw [hmp1]
    exact measure_pi_curry_eq (fun _ : Fin M => g) (fun _ => ν)
  haveI : IsProbabilityMeasure ((Measure.pi (fun _ : Fin g => ν)).map blockAvg) :=
    Measure.isProbabilityMeasure_map hbm_meas.aemeasurable
  let applyBlock : (Fin M → Fin g → ℝ) → (Fin M → ℝ) := fun z b => blockAvg (z b)
  have happly_meas : Measurable applyBlock :=
    measurable_pi_lambda _ fun b => hbm_meas.comp (measurable_pi_apply b)
  have hcomp2 : toBlocks = applyBlock ∘ slice := rfl
  rw [hcomp2, ← Measure.map_map happly_meas hslice_meas, hslice_mp]
  exact Measure.pi_map_pi (μ := fun _ : Fin M => Measure.pi (fun _ : Fin g => ν))
    (f := fun _ => blockAvg) (fun _ : Fin M => hbm_meas.aemeasurable)

lemma measurePreserving_pi_split2 {K : ℕ} (n n1 n2 : Fin K → ℕ)
    (hsum : ∀ k, n1 k + n2 k = n k) (ν : Fin K → Measure ℝ) [∀ k, IsProbabilityMeasure (ν k)] :
    let split12 : ((k : Fin K) → Fin (n k) → ℝ) →
        ((k : Fin K) → Fin (n1 k) → ℝ) × ((k : Fin K) → Fin (n2 k) → ℝ) :=
      fun X =>
        (fun k i => X k ⟨i.1, by have hi := i.2; have hs := hsum k; omega⟩,
         fun k i => X k ⟨n1 k + i.1, by have hi := i.2; have hs := hsum k; omega⟩)
    (Measure.pi (fun k : Fin K => Measure.pi (fun _ : Fin (n k) => ν k))).map split12 =
      (Measure.pi (fun k : Fin K => Measure.pi (fun _ : Fin (n1 k) => ν k))).prod
      (Measure.pi (fun k : Fin K => Measure.pi (fun _ : Fin (n2 k) => ν k))) := by
  intro split12
  let I := Σ k : Fin K, Fin (n k)
  let I1 := Σ k : Fin K, Fin (n1 k)
  let I2 := Σ k : Fin K, Fin (n2 k)
  let eIdx : I1 ⊕ I2 ≃ I :=
    { toFun := fun
        | Sum.inl ⟨k, i⟩ => ⟨k, ⟨i.1, by have hi := i.2; have hs := hsum k; omega⟩⟩
        | Sum.inr ⟨k, i⟩ => ⟨k, ⟨n1 k + i.1, by have hi := i.2; have hs := hsum k; omega⟩⟩
      invFun := fun ⟨k, i⟩ =>
        if h : i.1 < n1 k then Sum.inl ⟨k, ⟨i.1, h⟩⟩
        else Sum.inr ⟨k, ⟨i.1 - n1 k, by have hi := i.2; have hs := hsum k; omega⟩⟩
      left_inv := fun s => by
        cases s with
        | inl p =>
          rcases p with ⟨k, i⟩
          simp [i.2]
        | inr p =>
          rcases p with ⟨k, i⟩
          have hnot : ¬ (n1 k + i.1 < n1 k) := by omega
          simp [hnot]
      right_inv := fun ⟨k, i⟩ => by
        by_cases h : i.1 < n1 k
        · simp [h]
        · simp only [h, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp; omega }
  let eCurry : (I → ℝ) ≃ᵐ ((k : Fin K) → Fin (n k) → ℝ) := MeasurableEquiv.piCurry (fun _ _ => ℝ)
  let eCurry1 : (I1 → ℝ) ≃ᵐ ((k : Fin K) → Fin (n1 k) → ℝ) := MeasurableEquiv.piCurry (fun _ _ => ℝ)
  let eCurry2 : (I2 → ℝ) ≃ᵐ ((k : Fin K) → Fin (n2 k) → ℝ) := MeasurableEquiv.piCurry (fun _ _ => ℝ)
  let eSum : (I → ℝ) ≃ᵐ (I1 ⊕ I2 → ℝ) := (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eIdx).symm
  let eProd : (I1 ⊕ I2 → ℝ) ≃ᵐ (I1 → ℝ) × (I2 → ℝ) :=
    { toFun := fun f => (fun p => f (Sum.inl p), fun p => f (Sum.inr p))
      invFun := fun pq => Sum.elim pq.1 pq.2
      left_inv := fun f => by ext s; cases s <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl
      measurable_toFun := (measurable_pi_lambda _ fun p => measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun p => measurable_pi_apply _)
      measurable_invFun := measurable_pi_lambda _ fun s => by
        cases s with
        | inl p => exact (measurable_pi_apply p).comp measurable_fst
        | inr p => exact (measurable_pi_apply p).comp measurable_snd }
  have hcomp : split12 = (Prod.map eCurry1 eCurry2) ∘ eProd ∘ eSum ∘ eCurry.symm := by
    ext X k i
    · rfl
    · rfl
  have hmp_uncurry : (Measure.pi (fun k : Fin K => Measure.pi (fun _ : Fin (n k) => ν k))).map eCurry.symm =
      Measure.pi (fun p : I => ν p.1) := by
    rw [← measure_pi_curry_eq n ν, Measure.map_map eCurry.symm.measurable eCurry.measurable]
    have hid : (⇑eCurry.symm ∘ ⇑eCurry) = id := by ext f p; rfl
    rw [hid, Measure.map_id]
  let νSum : I1 ⊕ I2 → Measure ℝ := fun s => match s with
    | Sum.inl p => ν p.1
    | Sum.inr p => ν p.1
  haveI : ∀ s : I1 ⊕ I2, IsProbabilityMeasure (νSum s) := fun s => by cases s <;> infer_instance
  have hν_comp : ∀ s : I1 ⊕ I2, ν (eIdx s).1 = νSum s := fun s => by cases s <;> rfl
  have hmp_sum : (Measure.pi (fun p : I => ν p.1)).map eSum = Measure.pi νSum := by
    have h1 := (MeasureTheory.measurePreserving_piCongrLeft (fun p : I => ν p.1) eIdx).symm.map_eq
    convert h1 using 2
    funext s; exact (hν_comp s).symm
  have hmp_prod : (Measure.pi νSum).map eProd =
      (Measure.pi (fun p : I1 => ν p.1)).prod (Measure.pi (fun p : I2 => ν p.1)) := by
    have hinv : ((Measure.pi (fun p : I1 => ν p.1)).prod (Measure.pi (fun p : I2 => ν p.1))).map eProd.symm =
        Measure.pi νSum := by
      symm
      refine Measure.pi_eq fun u hu => ?_
      rw [Measure.map_apply eProd.symm.measurable (MeasurableSet.univ_pi hu)]
      have hpre : eProd.symm ⁻¹' Set.univ.pi u =
          (Set.univ.pi (fun p : I1 => u (Sum.inl p))) ×ˢ (Set.univ.pi (fun p : I2 => u (Sum.inr p))) := by
        ext ⟨f1, f2⟩
        simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, eProd]
        constructor
        · intro h; exact ⟨fun p => h (Sum.inl p), fun p => h (Sum.inr p)⟩
        · rintro ⟨h1, h2⟩ s; cases s with
          | inl p => exact h1 p
          | inr p => exact h2 p
      rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, Fintype.prod_sum_type]
    rw [← hinv, Measure.map_map eProd.measurable eProd.symm.measurable]
    have hid : (⇑eProd ∘ ⇑eProd.symm) = id := by ext ⟨f1, f2⟩ <;> rfl
    rw [hid, Measure.map_id]
  have hmp_curries : MeasurePreserving (Prod.map eCurry1 eCurry2)
      ((Measure.pi (fun p : I1 => ν p.1)).prod (Measure.pi (fun p : I2 => ν p.1)))
      ((Measure.pi (fun k : Fin K => Measure.pi (fun _ : Fin (n1 k) => ν k))).prod
       (Measure.pi (fun k : Fin K => Measure.pi (fun _ : Fin (n2 k) => ν k)))) :=
    MeasurePreserving.prod
      ⟨eCurry1.measurable, measure_pi_curry_eq n1 ν⟩
      ⟨eCurry2.measurable, measure_pi_curry_eq n2 ν⟩
  rw [hcomp, ← Measure.map_map (eCurry1.measurable.prodMap eCurry2.measurable)
      (eProd.measurable.comp (eSum.measurable.comp eCurry.symm.measurable)),
    ← Measure.map_map eProd.measurable (eSum.measurable.comp eCurry.symm.measurable),
    ← Measure.map_map eSum.measurable eCurry.symm.measurable,
    hmp_uncurry, hmp_sum, hmp_prod, hmp_curries.map_eq]

-- Section 2: Upper Bound Case 2 (p = ∞)

lemma upper_bound_infty {K J : ℕ} (hK : 0 < K) (hJ : 0 < J)
    {R B δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    {c : Fin J → ℝ} (hc : ∀ j, 0 < c j)
    {σ2 : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ2 k j)
    (perm : Equiv.Perm (Fin K))
    (hB : LargeBudget hJ .infty δ B c σ2 perm) :
    Q_minimax hJ R B c σ2 .infty δ ≤ 5600 * Psi .infty δ B (wVec hJ c σ2) perm := by
  have hBpos : 0 < B := largeBudget_pos hK hJ hδ0 hδ4 hc σ2 .infty perm hB
  set w := wVec hJ c σ2
  have hw_pos : ∀ k, 0 < w k := fun k => wVec_pos hJ hc hσ k
  have hhead_univ : headIdx (K := K) K = Finset.univ := by
    ext i; simp [headIdx]
  set denom := ∑ r ∈ headIdx (K := K) K, (headBlockM r.1 δ : ℝ) * w (perm r)
  have hhead_ne : (headIdx (K := K) K).Nonempty := ⟨⟨0, hK⟩, by simp [headIdx]⟩
  have hdenom_pos : 0 < denom := by
    refine sum_pos (fun i _ => mul_pos ?_ (hw_pos _)) hhead_ne
    simp only [headBlockM]; positivity
  let b_of : Fin K → ℝ := fun i => (B / 2) * ((headBlockM i.1 δ : ℝ) * w (perm i) / denom)
  let g_of : Fin K → ℕ := fun i =>
    1 + Nat.floor (b_of i / ((headBlockM i.1 δ : ℝ) * cStar hJ c σ2 (perm i)))
  let n : Fin K → ℕ := fun k => headBlockM (perm.symm k).1 δ * g_of (perm.symm k)
  have hcost : ∑ k : Fin K, cStar hJ c σ2 k * (n k : ℝ) ≤ B := by
    have hrew : ∑ k : Fin K, cStar hJ c σ2 k * (n k : ℝ) =
        ∑ i : Fin K, cStar hJ c σ2 (perm i) * ((headBlockM i.1 δ : ℝ) * (g_of i : ℝ)) := by
      refine Fintype.sum_equiv perm.symm _ _ fun k => ?_
      simp [n]
    rw [hrew]
    have hterm : ∀ i : Fin K, cStar hJ c σ2 (perm i) * ((headBlockM i.1 δ : ℝ) * (g_of i : ℝ)) ≤
        cStar hJ c σ2 (perm i) * (headBlockM i.1 δ : ℝ) + b_of i := by
      intro i
      have hMpos : (0 : ℝ) < (headBlockM i.1 δ : ℝ) := by simp [headBlockM]; positivity
      have hcpos : 0 < cStar hJ c σ2 (perm i) := cStar_pos hJ hc σ2 _
      have hb_nn : 0 ≤ b_of i :=
        mul_nonneg (by positivity) (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hw_pos _).le) hdenom_pos.le)
      have hfl : (g_of i : ℝ) ≤ 1 + b_of i / ((headBlockM i.1 δ : ℝ) * cStar hJ c σ2 (perm i)) := by
        dsimp only [g_of]
        push_cast
        linarith [Nat.floor_le (div_nonneg hb_nn (mul_pos hMpos hcpos).le)]
      have h1 := mul_le_mul_of_nonneg_left hfl (mul_pos hcpos hMpos).le
      have hlhs : cStar hJ c σ2 (perm i) * ((headBlockM i.1 δ : ℝ) * (g_of i : ℝ)) =
          (cStar hJ c σ2 (perm i) * (headBlockM i.1 δ : ℝ)) * (g_of i : ℝ) := by ring
      have hrhs : (cStar hJ c σ2 (perm i) * (headBlockM i.1 δ : ℝ)) *
          (1 + b_of i / ((headBlockM i.1 δ : ℝ) * cStar hJ c σ2 (perm i))) =
          cStar hJ c σ2 (perm i) * (headBlockM i.1 δ : ℝ) + b_of i := by
        field_simp
      linarith
    have hsum_b : ∑ i : Fin K, b_of i = B / 2 := by
      dsimp only [b_of]
      rw [← Finset.mul_sum, ← Finset.sum_div, ← hhead_univ]
      change (B / 2) * (denom / denom) = B / 2
      rw [div_self hdenom_pos.ne', mul_one]
    have hbase : ∑ i : Fin K, cStar hJ c σ2 (perm i) * (headBlockM i.1 δ : ℝ) ≤ B / 2 := by
      have h1 : ∑ i : Fin K, cStar hJ c σ2 (perm i) * (headBlockM i.1 δ : ℝ) ≤
          20 * ∑ i : Fin K, cStar hJ c σ2 (perm i) * (lam .infty i.1 + Real.log (1 / δ)) := by
        rw [Finset.mul_sum]
        refine sum_le_sum fun i _ => ?_
        have hMle := headBlockM_le (idx := i.1) hδ0 hδ4 (by linarith : δ / 2 ≤ δ) (by linarith)
        have hlog1 : 0 ≤ Real.log (Real.exp 1 * ((i.1 : ℝ) + 1)) :=
          le_trans zero_le_one (one_le_log_exp_mul_succ i.1)
        have hcpos := (cStar_pos hJ hc σ2 (perm i)).le
        have h2 : (headBlockM i.1 δ : ℝ) ≤ 20 * (lam .infty i.1 + Real.log (1 / δ)) := by
          dsimp only [lam]; linarith
        nlinarith
      unfold LargeBudget at hB
      linarith
    calc ∑ i : Fin K, cStar hJ c σ2 (perm i) * ((headBlockM i.1 δ : ℝ) * (g_of i : ℝ))
        ≤ ∑ i : Fin K, (cStar hJ c σ2 (perm i) * (headBlockM i.1 δ : ℝ) + b_of i) :=
          sum_le_sum fun i _ => hterm i
      _ = (∑ i : Fin K, cStar hJ c σ2 (perm i) * (headBlockM i.1 δ : ℝ)) + ∑ i : Fin K, b_of i :=
          Finset.sum_add_distrib
      _ ≤ B / 2 + B / 2 := by linarith [hbase, hsum_b]
      _ = B := by ring
  obtain ⟨est_H, hest_meas, hfail⟩ := lemma_U4 (K := K) (J := J) hJ (R := R) (δ := δ) (δ_H := δ)
    (B_H := B / 2) hδ0 hδ4 (by linarith) (by linarith) hδ0 (by linarith) hc hσ perm K hK le_rfl n
    (fun i _ => by simp [n, g_of, b_of, denom, w])
  set r_H := (2 / Real.sqrt (B / 2)) *
    (4 * E_head_inf w perm K +
      Real.sqrt (20 * Real.log (1 / δ)) * Real.sqrt (∑ i ∈ headIdx (K := K) K, w (perm i)))
  have hrH_le : r_H ≤ 5600 * Psi .infty δ B w perm := by
    have hEeq : E_head_inf w perm K = E_func .infty w perm := by
      simp [E_head_inf, E_func, hhead_univ]
    have hCeq : Real.sqrt (∑ i ∈ headIdx (K := K) K, w (perm i)) = C_func .infty w := by
      simp only [C_func, hhead_univ]
      congr 1
      exact Fintype.sum_equiv perm _ _ fun _ => rfl
    have hB2 : 2 / Real.sqrt (B / 2) = 2 * Real.sqrt 2 / Real.sqrt B := by
      rw [Real.sqrt_div hBpos.le]
      have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hsqB : 0 < Real.sqrt B := Real.sqrt_pos.mpr hBpos
      field_simp
    have hsq2_lt : Real.sqrt 2 < 1.42 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsq20_lt : Real.sqrt 20 < 4.5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hEpos : 0 ≤ E_func .infty w perm := (E_func_pos hK .infty hw_pos perm).le
    have hCpos : 0 ≤ C_func .infty w := (C_func_pos hK .infty hw_pos).le
    have hLpos : 0 ≤ Real.sqrt (Real.log (1 / δ)) := Real.sqrt_nonneg _
    have hconst1 : 2 * Real.sqrt 2 * 4 ≤ 5600 := by linarith
    have hconst2 : 2 * Real.sqrt 2 * Real.sqrt 20 ≤ 5600 := by
      nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 20]
    dsimp only [r_H, Psi]
    rw [hEeq, hCeq, hB2, Real.sqrt_mul (by norm_num)]
    rw [div_mul_eq_mul_div, mul_div_assoc', div_le_div_iff_of_pos_right (Real.sqrt_pos.mpr hBpos)]
    have hLC : 0 ≤ Real.sqrt (Real.log (1 / δ)) * C_func .infty w := mul_nonneg hLpos hCpos
    have hrew : 2 * Real.sqrt 2 * (4 * E_func .infty w perm +
        Real.sqrt 20 * Real.sqrt (Real.log (1 / δ)) * C_func .infty w) =
        (2 * Real.sqrt 2 * 4) * E_func .infty w perm +
        (2 * Real.sqrt 2 * Real.sqrt 20) * (Real.sqrt (Real.log (1 / δ)) * C_func .infty w) := by ring
    rw [hrew]
    nlinarith [hconst1, hconst2, hEpos, hLC]
  refine Q_minimax_le hJ (achievableRadius_of_packed_est hJ hc
    (mul_nonneg (by norm_num) (Psi_pos hK .infty hδ0 hδ4 hBpos hw_pos perm).le) n hcost est_H hest_meas
    fun P => ?_)
  have himg : (headIdx (K := K) K).image perm = Finset.univ := by
    rw [hhead_univ]; ext k; simp
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)) (hfail P)
  intro X hX
  simp only [Set.mem_setOf_eq, lpNorm, himg] at hX ⊢
  exact lt_of_le_of_lt hrH_le hX

-- Section 3: Upper Bound Case 1 (1 <= p <= 2)

lemma rad_second_moment_pi {K M : ℕ} (hM : 0 < M)
    (ν_k : Fin K → Measure ℝ) [∀ k, IsProbabilityMeasure (ν_k k)]
    {R : ℝ} (hR : 0 < R) {μ v : Fin K → ℝ}
    (k : Fin K) (hsupp : ∀ᵐ x ∂(ν_k k), x ∈ Set.Icc 0 R)
    (hmean : ∫ x, x ∂(ν_k k) = μ k) (hvar : ∫ x, (x - μ k) ^ 2 ∂(ν_k k) ≤ (v k) ^ 2)
    (signVec : Fin M → Bool) :
    let νM := Measure.pi (fun _ : Fin M => Measure.pi ν_k)
    ∫ Z, ((1 / (M : ℝ)) * ∑ b : Fin M, rsign (signVec b) * (Z b k - μ k)) ^ 2 ∂νM ≤
      (v k) ^ 2 / (M : ℝ) := by
  intro νM
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hμ_Icc : μ k ∈ Set.Icc 0 R := by
    have hint_id : Integrable (fun x : ℝ => x) (ν_k k) :=
      Integrable.of_bound aestronglyMeasurable_id R (by
        filter_upwards [hsupp] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2)
    exact ⟨by rw [← hmean]; exact integral_nonneg_of_ae (by filter_upwards [hsupp] with x hx using hx.1),
      by rw [← hmean]; exact (integral_mono_ae hint_id (integrable_const R)
        (by filter_upwards [hsupp] with x hx using hx.2)).trans (by simp)⟩
  have hrew : ∀ Z : Fin M → (Fin K → ℝ),
      ((1 / (M : ℝ)) * ∑ b : Fin M, rsign (signVec b) * (Z b k - μ k)) ^ 2 =
      (1 / (M : ℝ) ^ 2) * ∑ b₁ : Fin M, ∑ b₂ : Fin M,
        (rsign (signVec b₁) * (Z b₁ k - μ k)) * (rsign (signVec b₂) * (Z b₂ k - μ k)) := by
    intro Z
    rw [mul_pow, one_div_pow, sq (∑ b : Fin M, _), Finset.sum_mul_sum]
  simp_rw [hrew]
  rw [integral_const_mul]
  have hint_pair : ∀ b₁ b₂ : Fin M,
      Integrable (fun Z : Fin M → (Fin K → ℝ) =>
        (rsign (signVec b₁) * (Z b₁ k - μ k)) * (rsign (signVec b₂) * (Z b₂ k - μ k))) νM := by
    intro b₁ b₂
    have hm : ∀ b : Fin M, Measurable (fun Z : Fin M → (Fin K → ℝ) => rsign (signVec b) * (Z b k - μ k)) :=
      fun b => measurable_const.mul (((measurable_pi_apply k).comp (measurable_pi_apply b)).sub measurable_const)
    have hbd_b : ∀ b : Fin M, ∀ᵐ Z : Fin M → (Fin K → ℝ) ∂νM, |rsign (signVec b) * (Z b k - μ k)| ≤ R := by
      intro b
      have h1 := Measure.tendsto_eval_ae_ae (μ := fun _ : Fin M => Measure.pi ν_k) (i := b)
        (Measure.tendsto_eval_ae_ae (μ := ν_k) (i := k) hsupp)
      filter_upwards [h1] with Z hZ
      have hrs : |rsign (signVec b)| = 1 := by cases signVec b <;> simp [rsign]
      rw [abs_mul, hrs, one_mul]
      exact abs_le.mpr ⟨by linarith [hZ.1, hμ_Icc.2], by linarith [hZ.2, hμ_Icc.1]⟩
    refine Integrable.of_bound ((hm b₁).mul (hm b₂)).aestronglyMeasurable (R ^ 2) ?_
    filter_upwards [hbd_b b₁, hbd_b b₂] with Z h1 h2
    rw [Real.norm_eq_abs, abs_mul, sq]
    exact mul_le_mul h1 h2 (abs_nonneg _) hR.le
  rw [integral_finset_sum _ (fun b₁ _ => integrable_finset_sum _ (fun b₂ _ => hint_pair b₁ b₂))]
  have hinner : ∀ b₁ : Fin M,
      ∫ Z, ∑ b₂ : Fin M,
        (rsign (signVec b₁) * (Z b₁ k - μ k)) * (rsign (signVec b₂) * (Z b₂ k - μ k)) ∂νM ≤
      (v k) ^ 2 := by
    intro b₁
    rw [integral_finset_sum _ (fun b₂ _ => hint_pair b₁ b₂)]
    rw [Finset.sum_eq_single b₁]
    · have hsq_eq : (fun Z : Fin M → (Fin K → ℝ) =>
          (rsign (signVec b₁) * (Z b₁ k - μ k)) * (rsign (signVec b₁) * (Z b₁ k - μ k))) =
          fun Z => (Z b₁ k - μ k) ^ 2 := by
        ext Z
        have hrs : rsign (signVec b₁) * rsign (signVec b₁) = 1 := by cases signVec b₁ <;> simp [rsign]
        calc (rsign (signVec b₁) * (Z b₁ k - μ k)) * (rsign (signVec b₁) * (Z b₁ k - μ k))
            = (rsign (signVec b₁) * rsign (signVec b₁)) * (Z b₁ k - μ k) ^ 2 := by ring
          _ = (Z b₁ k - μ k) ^ 2 := by rw [hrs, one_mul]
      rw [hsq_eq]
      dsimp only [νM]
      rw [MeasureTheory.integral_comp_eval (μ := fun _ : Fin M => Measure.pi ν_k) (i := b₁)
          (f := fun y : Fin K → ℝ => (y k - μ k) ^ 2)
          (((measurable_pi_apply k).sub measurable_const).pow_const 2).aestronglyMeasurable,
        MeasureTheory.integral_comp_eval (μ := ν_k) (i := k)
          (f := fun x : ℝ => (x - μ k) ^ 2)
          ((measurable_id.sub measurable_const).pow_const 2).aestronglyMeasurable]
      exact hvar
    · intro b₂ _ hne
      classical
      have hprod : (fun Z : Fin M → (Fin K → ℝ) =>
          (rsign (signVec b₁) * (Z b₁ k - μ k)) * (rsign (signVec b₂) * (Z b₂ k - μ k))) =
          fun Z => ∏ b : Fin M,
            (if b = b₁ then rsign (signVec b₁) * (Z b k - μ k)
             else if b = b₂ then rsign (signVec b₂) * (Z b k - μ k) else 1) := by
        ext Z
        have hsub : ∀ b : Fin M, b ∉ ({b₁, b₂} : Finset (Fin M)) →
            (if b = b₁ then rsign (signVec b₁) * (Z b k - μ k)
             else if b = b₂ then rsign (signVec b₂) * (Z b k - μ k) else 1) = 1 := by
          intro b hb
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
          rw [if_neg hb.1, if_neg hb.2]
        rw [← Finset.prod_subset (Finset.subset_univ ({b₁, b₂} : Finset (Fin M)))
          (fun b _ hb => hsub b hb), Finset.prod_pair (Ne.symm hne)]
        simp [hne]
      dsimp only [νM]
      rw [hprod, MeasureTheory.integral_fintype_prod_eq_prod
        (f := fun (b : Fin M) (y : Fin K → ℝ) =>
          if b = b₁ then rsign (signVec b₁) * (y k - μ k)
          else if b = b₂ then rsign (signVec b₂) * (y k - μ k) else 1)]
      have hb1_zero : ∫ y : Fin K → ℝ, (if b₁ = b₁ then rsign (signVec b₁) * (y k - μ k)
          else if b₁ = b₂ then rsign (signVec b₂) * (y k - μ k) else 1) ∂(Measure.pi ν_k) = 0 := by
        simp only [↓reduceIte]
        rw [integral_const_mul,
          MeasureTheory.integral_comp_eval (μ := ν_k) (i := k) (f := fun x : ℝ => x - μ k)
            (measurable_id.sub measurable_const).aestronglyMeasurable]
        have hint_id : Integrable (fun x : ℝ => x) (ν_k k) :=
          Integrable.of_bound aestronglyMeasurable_id R (by
            filter_upwards [hsupp] with x hx
            rw [Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2)
        rw [integral_sub hint_id (integrable_const _), hmean]; simp
      exact Finset.prod_eq_zero (Finset.mem_univ b₁) hb1_zero
    · intro hmem; exact absurd (Finset.mem_univ b₁) hmem
  calc (1 / (M : ℝ) ^ 2) * ∑ b₁ : Fin M,
        ∫ Z, ∑ b₂ : Fin M,
          (rsign (signVec b₁) * (Z b₁ k - μ k)) * (rsign (signVec b₂) * (Z b₂ k - μ k)) ∂νM
      ≤ (1 / (M : ℝ) ^ 2) * ∑ _b₁ : Fin M, (v k) ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun b₁ _ => hinner b₁) (by positivity)
    _ = (v k) ^ 2 / (M : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

lemma upper_bound_le2 {K J : ℕ} (hK : 0 < K) (hJ : 0 < J)
    {R B δ q : ℝ} (hR : 0 < R) (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hq1 : 1 ≤ q) (hq2 : q ≤ 2)
    {c : Fin J → ℝ} (hc : ∀ j, 0 < c j)
    {σ2 : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ2 k j)
    (perm : Equiv.Perm (Fin K))
    (hB : LargeBudget hJ (.finite q hq1) δ B c σ2 perm) :
    Q_minimax hJ R B c σ2 (.finite q hq1) δ ≤
      5600 * Psi (.finite q hq1) δ B (wVec hJ c σ2) perm := by
  have hBpos : 0 < B := largeBudget_pos hK hJ hδ0 hδ4 hc σ2 (.finite q hq1) perm hB
  have hqpos : 0 < q := by linarith
  have hlog_pos : 0 < Real.log (1 / δ) := log_inv_delta_pos hδ0 hδ4
  set w := wVec hJ c σ2
  have hw_pos : ∀ k, 0 < w k := fun k => wVec_pos hJ hc hσ k
  have huniv_ne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  let h := Nat.ceil (16 * Real.log (1 / δ))
  let M := 2 * h + 1
  have hM_pos : 0 < M := by simp [M]
  have hM_le : (M : ℝ) ≤ 35 * Real.log (1 / δ) := by
    have hlog4 : Real.log 4 ≤ Real.log (1 / δ) :=
      Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ0]; linarith)
    have hceil : (h : ℝ) < 16 * Real.log (1 / δ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hMdef : (M : ℝ) = 2 * (h : ℝ) + 1 := by simp [M]
    linarith [log_four_gt]
  set S1 := ∑ r : Fin K, (w r) ^ (q / (q + 2))
  set S2 := ∑ r : Fin K, (w r) ^ (q / 2)
  have hS1_pos : 0 < S1 := sum_pos (fun r _ => rpow_pos_of_pos (hw_pos r) _) huniv_ne
  have hS2_pos : 0 < S2 := sum_pos (fun r _ => rpow_pos_of_pos (hw_pos r) _) huniv_ne
  let b1 : Fin K → ℝ := fun k => (B / 4) * (w k) ^ (q / (q + 2)) / S1
  let b2 : Fin K → ℝ := fun k => (B / 4) * (w k) ^ (q / 2) / S2
  have hb1_pos : ∀ k, 0 < b1 k := fun k => div_pos (mul_pos (by positivity) (rpow_pos_of_pos (hw_pos k) _)) hS1_pos
  have hb2_pos : ∀ k, 0 < b2 k := fun k => div_pos (mul_pos (by positivity) (rpow_pos_of_pos (hw_pos k) _)) hS2_pos
  let m_k : Fin K → ℕ := fun k => 1 + Nat.floor ((b1 k + b2 k) / ((M : ℝ) * cStar hJ c σ2 k))
  let n : Fin K → ℕ := fun k => M * m_k k
  have hm_pos : ∀ k, 0 < m_k k := fun k => by simp [m_k]
  have hcost : ∑ k : Fin K, cStar hJ c σ2 k * (n k : ℝ) ≤ B := by
    have hterm : ∀ k : Fin K, cStar hJ c σ2 k * (n k : ℝ) ≤
        (M : ℝ) * cStar hJ c σ2 k + (b1 k + b2 k) := by
      intro k
      have hcpos : 0 < cStar hJ c σ2 k := cStar_pos hJ hc σ2 k
      have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
      have hfl : (m_k k : ℝ) ≤ 1 + (b1 k + b2 k) / ((M : ℝ) * cStar hJ c σ2 k) := by
        dsimp only [m_k]; push_cast
        linarith [Nat.floor_le (div_nonneg (add_pos (hb1_pos k) (hb2_pos k)).le (mul_pos hMr hcpos).le)]
      have h1 := mul_le_mul_of_nonneg_left hfl (mul_pos hcpos hMr).le
      have hlhs : cStar hJ c σ2 k * (n k : ℝ) = (cStar hJ c σ2 k * (M : ℝ)) * (m_k k : ℝ) := by
        simp [n]; ring
      have hrhs : (cStar hJ c σ2 k * (M : ℝ)) * (1 + (b1 k + b2 k) / ((M : ℝ) * cStar hJ c σ2 k)) =
          (M : ℝ) * cStar hJ c σ2 k + (b1 k + b2 k) := by field_simp
      linarith
    have hbase : (M : ℝ) * ∑ k : Fin K, cStar hJ c σ2 k ≤ B / 2 := by
      have hsum_le : (M : ℝ) * ∑ k : Fin K, cStar hJ c σ2 k ≤
          35 * ∑ i : Fin K, cStar hJ c σ2 (perm i) * (lam (.finite q hq1) i.1 + Real.log (1 / δ)) := by
        have hperm : ∑ k : Fin K, cStar hJ c σ2 k = ∑ i : Fin K, cStar hJ c σ2 (perm i) :=
          Fintype.sum_equiv perm.symm _ _ fun k => by simp
        rw [hperm, Finset.mul_sum, Finset.mul_sum]
        refine sum_le_sum fun i _ => ?_
        have hcpos := (cStar_pos hJ hc σ2 (perm i)).le
        have hlam := one_le_lam (.finite q hq1) i.1
        nlinarith [hM_le]
      unfold LargeBudget at hB
      linarith
    have hsum1 : ∑ k : Fin K, b1 k = B / 4 := by
      dsimp only [b1]
      rw [← Finset.sum_div, ← Finset.mul_sum]
      change (B / 4) * S1 / S1 = B / 4
      rw [mul_div_cancel_right₀ _ hS1_pos.ne']
    have hsum2 : ∑ k : Fin K, b2 k = B / 4 := by
      dsimp only [b2]
      rw [← Finset.sum_div, ← Finset.mul_sum]
      change (B / 4) * S2 / S2 = B / 4
      rw [mul_div_cancel_right₀ _ hS2_pos.ne']
    calc ∑ k : Fin K, cStar hJ c σ2 k * (n k : ℝ)
        ≤ ∑ k : Fin K, ((M : ℝ) * cStar hJ c σ2 k + (b1 k + b2 k)) := sum_le_sum fun k _ => hterm k
      _ = (M : ℝ) * (∑ k : Fin K, cStar hJ c σ2 k) + (∑ k : Fin K, b1 k) + ∑ k : Fin K, b2 k := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, add_assoc]
      _ ≤ B / 2 + B / 4 + B / 4 := by linarith [hbase, hsum1, hsum2]
      _ = B := by ring
  -- Variance dominance
  let a : Fin K → ℝ := fun k => Real.sqrt (w k / (cStar hJ c σ2 k * (n k : ℝ)))
  let v : Fin K → ℝ := fun k => Real.sqrt (M : ℝ) * a k
  have hcn_gt : ∀ k, b1 k + b2 k < cStar hJ c σ2 k * (n k : ℝ) := by
    intro k
    have hcpos : 0 < cStar hJ c σ2 k := cStar_pos hJ hc σ2 k
    have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hlt : (b1 k + b2 k) / ((M : ℝ) * cStar hJ c σ2 k) < (m_k k : ℝ) := by
      dsimp only [m_k]; push_cast
      linarith [Nat.lt_floor_add_one ((b1 k + b2 k) / ((M : ℝ) * cStar hJ c σ2 k))]
    have h1 := (div_lt_iff₀ (mul_pos hMr hcpos)).mp hlt
    have heq : cStar hJ c σ2 k * (n k : ℝ) = (m_k k : ℝ) * ((M : ℝ) * cStar hJ c σ2 k) := by
      simp [n]; ring
    linarith
  have ha_lp_le : lpNormOn (.finite q hq1) Finset.univ a ≤
      (2 / Real.sqrt B) * E_func (.finite q hq1) w perm := by
    have ha_le1 : ∀ k, |a k| ^ q ≤ (4 / B) ^ (q / 2) * S1 ^ (q / 2) * (w k) ^ (q / (q + 2)) := by
      intro k
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      have hle : a k ≤ Real.sqrt (w k / b1 k) := by
        refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (hw_pos k).le (hb1_pos k) ?_)
        linarith [hcn_gt k, hb2_pos k]
      have hwb1 : w k / b1 k = (4 / B) * S1 * (w k) ^ (2 / (q + 2)) := by
        dsimp only [b1]
        have hwk_eq : w k / (w k) ^ (q / (q + 2)) = (w k) ^ (2 / (q + 2)) := by
          calc w k / (w k) ^ (q / (q + 2))
              = (w k) ^ (1 : ℝ) / (w k) ^ (q / (q + 2)) := by rw [rpow_one]
            _ = (w k) ^ (1 - q / (q + 2)) := (rpow_sub (hw_pos k) _ _).symm
            _ = (w k) ^ (2 / (q + 2)) := by congr 1; field_simp; ring
        have hrew : w k / ((B / 4) * (w k) ^ (q / (q + 2)) / S1) =
            (4 / B) * S1 * (w k / (w k) ^ (q / (q + 2))) := by field_simp
        rw [hrew, hwk_eq]
      calc (a k) ^ q ≤ (Real.sqrt (w k / b1 k)) ^ q :=
            rpow_le_rpow (Real.sqrt_nonneg _) hle hqpos.le
        _ = (w k / b1 k) ^ (q / 2) := by
            rw [Real.sqrt_eq_rpow, ← rpow_mul (div_nonneg (hw_pos k).le (hb1_pos k).le)]
            congr 1; ring
        _ = ((4 / B) * S1 * (w k) ^ (2 / (q + 2))) ^ (q / 2) := by rw [hwb1]
        _ = (4 / B) ^ (q / 2) * S1 ^ (q / 2) * ((w k) ^ (2 / (q + 2))) ^ (q / 2) := by
            rw [mul_rpow (by positivity) (rpow_nonneg (hw_pos k).le _),
              mul_rpow (by positivity) hS1_pos.le]
        _ = (4 / B) ^ (q / 2) * S1 ^ (q / 2) * (w k) ^ (q / (q + 2)) := by
            rw [← rpow_mul (hw_pos k).le]
            congr 2; ring
    have hsum_le : ∑ k : Fin K, |a k| ^ q ≤ (4 / B) ^ (q / 2) * S1 ^ ((q + 2) / 2) := by
      calc ∑ k : Fin K, |a k| ^ q
          ≤ ∑ k : Fin K, (4 / B) ^ (q / 2) * S1 ^ (q / 2) * (w k) ^ (q / (q + 2)) :=
            sum_le_sum fun k _ => ha_le1 k
        _ = (4 / B) ^ (q / 2) * (S1 ^ (q / 2) * S1) := by rw [← Finset.mul_sum]; ring
        _ = (4 / B) ^ (q / 2) * S1 ^ ((q + 2) / 2) := by
            congr 1
            rw [← rpow_add_one hS1_pos.ne']
            congr 1; ring
    have hS1_le_E : S1 ^ ((q + 2) / (2 * q)) ≤ E_func (.finite q hq1) w perm := by
      dsimp only [E_func]
      refine rpow_le_rpow hS1_pos.le ?_ (by positivity)
      have hS1_perm : S1 = ∑ i : Fin K, (w (perm i)) ^ (q / (q + 2)) :=
        Fintype.sum_equiv perm.symm _ _ fun k => by simp
      rw [hS1_perm]
      refine sum_le_sum fun i _ => rpow_le_rpow (hw_pos _).le ?_ (by positivity)
      calc w (perm i) = w (perm i) * 1 := (mul_one _).symm
        _ ≤ w (perm i) * lam (.finite q hq1) i.1 :=
            mul_le_mul_of_nonneg_left (one_le_lam _ _) (hw_pos _).le
    dsimp only [lpNormOn]
    calc (∑ k : Fin K, |a k| ^ q) ^ (1 / q)
        ≤ ((4 / B) ^ (q / 2) * S1 ^ ((q + 2) / 2)) ^ (1 / q) :=
          rpow_le_rpow (sum_nonneg fun _ _ => rpow_nonneg (abs_nonneg _) _) hsum_le (by positivity)
      _ = ((4 / B) ^ (q / 2)) ^ (1 / q) * (S1 ^ ((q + 2) / 2)) ^ (1 / q) :=
          mul_rpow (by positivity) (rpow_nonneg hS1_pos.le _)
      _ = (2 / Real.sqrt B) * S1 ^ ((q + 2) / (2 * q)) := by
          congr 1
          · rw [← rpow_mul (by positivity), show q / 2 * (1 / q) = 1 / 2 by field_simp,
              ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num),
              show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          · rw [← rpow_mul hS1_pos.le]; congr 1; ring
      _ ≤ (2 / Real.sqrt B) * E_func (.finite q hq1) w perm :=
          mul_le_mul_of_nonneg_left hS1_le_E (by positivity)
  have ha_wv_le : lpNormOn (weakVarExp (.finite q hq1)) Finset.univ a ≤
      (2 / Real.sqrt B) * C_func (.finite q hq1) w := by
    have ha_le2 : ∀ k, a k ≤ Real.sqrt (w k / b2 k) := fun k =>
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (hw_pos k).le (hb2_pos k) (by linarith [hcn_gt k, hb1_pos k]))
    dsimp only [C_func]
    rw [if_pos hq2]
    dsimp only [weakVarExp]
    by_cases hq_lt2 : q < 2
    · rw [dif_pos hq_lt2]
      have h2q : 0 < 2 - q := sub_pos.mpr hq_lt2
      set r := 2 * q / (2 - q)
      have hr_pos : 0 < r := by positivity
      have hterm : ∀ k : Fin K, |a k| ^ r ≤ (4 / B) ^ (q / (2 - q)) * S2 ^ (q / (2 - q)) * (w k) ^ (q / 2) := by
        intro k
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        have hwb2 : w k / b2 k = (4 / B) * S2 * (w k) ^ ((2 - q) / 2) := by
          dsimp only [b2]
          have hwk_eq : w k / (w k) ^ (q / 2) = (w k) ^ ((2 - q) / 2) := by
            calc w k / (w k) ^ (q / 2)
                = (w k) ^ (1 : ℝ) / (w k) ^ (q / 2) := by rw [rpow_one]
              _ = (w k) ^ (1 - q / 2) := (rpow_sub (hw_pos k) _ _).symm
              _ = (w k) ^ ((2 - q) / 2) := by congr 1; ring
          have hrew : w k / ((B / 4) * (w k) ^ (q / 2) / S2) =
              (4 / B) * S2 * (w k / (w k) ^ (q / 2)) := by field_simp
          rw [hrew, hwk_eq]
        calc (a k) ^ r ≤ (Real.sqrt (w k / b2 k)) ^ r :=
              rpow_le_rpow (Real.sqrt_nonneg _) (ha_le2 k) hr_pos.le
          _ = (w k / b2 k) ^ (q / (2 - q)) := by
              rw [Real.sqrt_eq_rpow, ← rpow_mul (div_nonneg (hw_pos k).le (hb2_pos k).le)]
              congr 1; simp only [r]; field_simp
          _ = ((4 / B) * S2 * (w k) ^ ((2 - q) / 2)) ^ (q / (2 - q)) := by rw [hwb2]
          _ = (4 / B) ^ (q / (2 - q)) * S2 ^ (q / (2 - q)) *
              ((w k) ^ ((2 - q) / 2)) ^ (q / (2 - q)) := by
              rw [mul_rpow (by positivity) (rpow_nonneg (hw_pos k).le _),
                mul_rpow (by positivity) hS2_pos.le]
          _ = (4 / B) ^ (q / (2 - q)) * S2 ^ (q / (2 - q)) * (w k) ^ (q / 2) := by
              rw [← rpow_mul (hw_pos k).le]
              congr 2; field_simp
      have hsum_le : ∑ k : Fin K, |a k| ^ r ≤ (4 / B) ^ (q / (2 - q)) * S2 ^ (2 / (2 - q)) := by
        calc ∑ k : Fin K, |a k| ^ r
            ≤ ∑ k : Fin K, (4 / B) ^ (q / (2 - q)) * S2 ^ (q / (2 - q)) * (w k) ^ (q / 2) :=
              sum_le_sum fun k _ => hterm k
          _ = (4 / B) ^ (q / (2 - q)) * (S2 ^ (q / (2 - q)) * S2) := by rw [← Finset.mul_sum]; ring
          _ = (4 / B) ^ (q / (2 - q)) * S2 ^ (2 / (2 - q)) := by
              congr 1
              rw [← rpow_add_one hS2_pos.ne']
              congr 1; field_simp; ring
      dsimp only [lpNormOn]
      calc (∑ k : Fin K, |a k| ^ r) ^ (1 / r)
          ≤ ((4 / B) ^ (q / (2 - q)) * S2 ^ (2 / (2 - q))) ^ (1 / r) :=
            rpow_le_rpow (sum_nonneg fun _ _ => rpow_nonneg (abs_nonneg _) _) hsum_le (by positivity)
        _ = ((4 / B) ^ (q / (2 - q))) ^ (1 / r) * (S2 ^ (2 / (2 - q))) ^ (1 / r) :=
            mul_rpow (by positivity) (rpow_nonneg hS2_pos.le _)
        _ = (2 / Real.sqrt B) * S2 ^ (1 / q) := by
            congr 1
            · rw [← rpow_mul (by positivity),
                show q / (2 - q) * (1 / r) = 1 / 2 by simp only [r]; field_simp,
                ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num),
                show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
            · rw [← rpow_mul hS2_pos.le]; congr 1; simp only [r]; field_simp
    · rw [dif_neg hq_lt2]
      have hqeq2 : q = 2 := le_antisymm hq2 (not_lt.mp hq_lt2)
      dsimp only [lpNormOn]
      rw [dif_pos huniv_ne]
      refine Finset.sup'_le huniv_ne _ fun k _ => ?_
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      have hwb2 : w k / b2 k = (4 / B) * S2 := by
        dsimp only [b2]
        rw [hqeq2]
        simp only [show (2 : ℝ) / 2 = 1 by norm_num, rpow_one]
        have hwk : w k ≠ 0 := (hw_pos k).ne'
        field_simp
      have hS2_rpow : S2 ^ (1 / q) = Real.sqrt S2 := by
        rw [hqeq2, Real.sqrt_eq_rpow]
      calc a k ≤ Real.sqrt (w k / b2 k) := ha_le2 k
        _ = Real.sqrt ((4 / B) * S2) := by rw [hwb2]
        _ = Real.sqrt (4 / B) * Real.sqrt S2 := Real.sqrt_mul (by positivity) _
        _ = (2 / Real.sqrt B) * S2 ^ (1 / q) := by
            rw [hS2_rpow, Real.sqrt_div (by norm_num),
              show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  -- Define estimator via block averages and Lugosi-Mendelson lmEst
  set ε := 0.01 * Psi (.finite q hq1) δ B w perm
  have hε_pos : 0 < ε := mul_pos (by norm_num) (Psi_pos hK (.finite q hq1) hδ0 hδ4 hBpos hw_pos perm)
  let toBlocksK : (k : Fin K) → (Fin (n k) → ℝ) → (Fin M → ℝ) :=
    fun k x b => (1 / (m_k k : ℝ)) * ∑ i : Fin (m_k k),
      x ⟨b.1 * m_k k + i.1, by have hb := b.2; have hi := i.2; dsimp only [n]; nlinarith⟩
  let toBlocks : ((k : Fin K) → Fin (n k) → ℝ) → (Fin K → Fin M → ℝ) :=
    fun X k => toBlocksK k (X k)
  let Z_of : ((k : Fin K) → Fin (n k) → ℝ) → (Fin M → (Fin K → ℝ)) :=
    fun X b k => toBlocks X k b
  let est : ((k : Fin K) → Fin (n k) → ℝ) → (Fin K → ℝ) :=
    fun X => lmEst q hq1 Finset.univ R ε h (Z_of X)
  have htoBlocksK_meas : ∀ k, Measurable (toBlocksK k) := fun k =>
    measurable_pi_lambda _ fun b =>
      measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply _)
  have htoBlocks_meas : Measurable toBlocks :=
    measurable_pi_lambda _ fun k => (htoBlocksK_meas k).comp (measurable_pi_apply k)
  have hZ_meas : Measurable Z_of :=
    measurable_pi_lambda _ fun b => measurable_pi_lambda _ fun k =>
      (measurable_pi_apply b).comp ((measurable_pi_apply k).comp htoBlocks_meas)
  have hest_meas : Measurable est := (measurable_lmEst q hq1 Finset.univ R ε h).comp hZ_meas
  refine Q_minimax_le hJ (achievableRadius_of_packed_est hJ hc
    (mul_nonneg (by norm_num) (Psi_pos hK (.finite q hq1) hδ0 hδ4 hBpos hw_pos perm).le)
    n hcost est hest_meas fun P => ?_)
  set μ_X := Measure.pi (fun k : Fin K => Measure.pi (fun _ : Fin (n k) => P.law k (jStar hJ c σ2 k)))
  let blockAvg : (k : Fin K) → (Fin (m_k k) → ℝ) → ℝ :=
    fun k z => (1 / (m_k k : ℝ)) * ∑ i : Fin (m_k k), z i
  let ν_k : Fin K → Measure ℝ :=
    fun k => (Measure.pi (fun _ : Fin (m_k k) => P.law k (jStar hJ c σ2 k))).map (blockAvg k)
  have hbm_meas : ∀ k, Measurable (blockAvg k) := fun k =>
    measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i)
  haveI : ∀ k, IsProbabilityMeasure (ν_k k) := fun k =>
    Measure.isProbabilityMeasure_map (hbm_meas k).aemeasurable
  set νM := Measure.pi (fun _ : Fin M => Measure.pi ν_k)
  have hpush_Z : μ_X.map Z_of = νM := by
    have h1 : μ_X.map toBlocks = Measure.pi (fun k : Fin K => Measure.pi (fun _ : Fin M => ν_k k)) := by
      have hmp_k : ∀ k : Fin K,
          (Measure.pi (fun _ : Fin (n k) => P.law k (jStar hJ c σ2 k))).map (toBlocksK k) =
          Measure.pi (fun _ : Fin M => ν_k k) := fun k =>
        measurePreserving_pi_blockMap (n := n k) (M := M) (g := m_k k) le_rfl
          (P.law k (jStar hJ c σ2 k)) id measurable_id
      have hpi := Measure.pi_map_pi (μ := fun k : Fin K => Measure.pi (fun _ : Fin (n k) => P.law k (jStar hJ c σ2 k)))
        (f := toBlocksK) (fun k => (htoBlocksK_meas k).aemeasurable)
      change (Measure.pi (fun k : Fin K => Measure.pi (fun _ : Fin (n k) => P.law k (jStar hJ c σ2 k)))).map
        (fun X k => toBlocksK k (X k)) = _
      rw [hpi]
      congr 1; funext k; exact hmp_k k
    have hcomp : Z_of = (fun (f : Fin K → Fin M → ℝ) (b : Fin M) (k : Fin K) => f k b) ∘ toBlocks := rfl
    have hflip_meas : Measurable (fun (f : Fin K → Fin M → ℝ) (b : Fin M) (k : Fin K) => f k b) :=
      measurable_pi_lambda _ fun b => measurable_pi_lambda _ fun k =>
        (measurable_pi_apply b).comp (measurable_pi_apply k)
    rw [hcomp, ← Measure.map_map hflip_meas htoBlocks_meas, h1]
    exact measurePreserving_pi_flip (fun k _ => ν_k k)
  -- Properties of ν_k
  have hν_supp : ∀ k ∈ (Finset.univ : Finset (Fin K)), ∀ᵐ x ∂(ν_k k), x ∈ Set.Icc 0 R := by
    intro k _
    obtain ⟨hs, _, _⟩ := blockMean_mean_var (hm_pos k) (P.support_Icc k (jStar hJ c σ2 k))
      (P.mean_eq k (jStar hJ c σ2 k)) (P.var_eq k (jStar hJ c σ2 k))
    exact (ae_map_iff (hbm_meas k).aemeasurable measurableSet_Icc).mpr hs
  have hν_mean : ∀ k ∈ (Finset.univ : Finset (Fin K)), ∫ x, x ∂(ν_k k) = P.mean k := by
    intro k _
    obtain ⟨_, hm, _⟩ := blockMean_mean_var (hm_pos k) (P.support_Icc k (jStar hJ c σ2 k))
      (P.mean_eq k (jStar hJ c σ2 k)) (P.var_eq k (jStar hJ c σ2 k))
    dsimp only [ν_k]
    rw [integral_map (hbm_meas k).aemeasurable (f := fun x : ℝ => x) aestronglyMeasurable_id]
    exact hm
  have hν_var : ∀ k ∈ (Finset.univ : Finset (Fin K)), ∫ x, (x - P.mean k) ^ 2 ∂(ν_k k) ≤ (v k) ^ 2 := by
    intro k _
    obtain ⟨_, _, hv⟩ := blockMean_mean_var (hm_pos k) (P.support_Icc k (jStar hJ c σ2 k))
      (P.mean_eq k (jStar hJ c σ2 k)) (P.var_eq k (jStar hJ c σ2 k))
    dsimp only [ν_k]
    rw [integral_map (hbm_meas k).aemeasurable (f := fun x : ℝ => (x - P.mean k) ^ 2)
      ((measurable_id.sub measurable_const).pow_const 2).aestronglyMeasurable, hv]
    have hvsq : (v k) ^ 2 = σ2 k (jStar hJ c σ2 k) / (m_k k : ℝ) := by
      dsimp only [v, a, w]
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg M),
        Real.sq_sqrt (div_nonneg (wVec_pos hJ hc hσ k).le (mul_nonneg (cStar_pos hJ hc σ2 k).le (Nat.cast_nonneg _))),
        ← cStar_mul_sigma2_eq_wVec hJ c σ2 k]
      have hcne : cStar hJ c σ2 k ≠ 0 := (cStar_pos hJ hc σ2 k).ne'
      have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
      simp only [n, Nat.cast_mul]
      field_simp
    rw [hvsq]
  -- Rademacher expectation bound for 1 <= q <= 2
  have hrad_le : ((2 : ℝ) ^ M)⁻¹ * ∑ signVec : Fin M → Bool,
      ∫ Z, lpNormOn (.finite q hq1) Finset.univ
        (fun k => (1 / (M : ℝ)) * ∑ b : Fin M, rsign (signVec b) * (Z b k - P.mean k)) ∂νM ≤
      lpNormOn (.finite q hq1) Finset.univ a := by
    have hterm_rad : ∀ signVec : Fin M → Bool,
        ∫ Z, lpNormOn (.finite q hq1) Finset.univ
          (fun k => (1 / (M : ℝ)) * ∑ b : Fin M, rsign (signVec b) * (Z b k - P.mean k)) ∂νM ≤
        lpNormOn (.finite q hq1) Finset.univ a := by
      intro signVec
      let V : Fin K → (Fin M → (Fin K → ℝ)) → ℝ :=
        fun k Z => (1 / (M : ℝ)) * ∑ b : Fin M, rsign (signVec b) * (Z b k - P.mean k)
      have hV_meas : ∀ k, Measurable (V k) := fun k =>
        measurable_const.mul (Finset.measurable_sum Finset.univ fun b _ =>
          measurable_const.mul (((measurable_pi_apply k).comp (measurable_pi_apply b)).sub measurable_const))
      have hV_bd : ∀ k, ∀ᵐ Z : Fin M → (Fin K → ℝ) ∂νM, |V k Z| ≤ R := by
        intro k
        have hae_b : ∀ᵐ Z : Fin M → (Fin K → ℝ) ∂νM, ∀ b : Fin M, Z b k ∈ Set.Icc 0 R := by
          rw [ae_all_iff]; intro b
          exact Measure.tendsto_eval_ae_ae (μ := fun _ : Fin M => Measure.pi ν_k) (i := b)
            (Measure.tendsto_eval_ae_ae (μ := ν_k) (i := k) (hν_supp k (Finset.mem_univ k)))
        filter_upwards [hae_b] with Z hZ
        dsimp only [V]
        rw [abs_mul, abs_of_pos (one_div_pos.mpr (Nat.cast_pos.mpr hM_pos))]
        refine le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)) ?_
        have hμk := P.mean_mem_Icc hJ k
        calc (1 / (M : ℝ)) * ∑ b : Fin M, |rsign (signVec b) * (Z b k - P.mean k)|
            ≤ (1 / (M : ℝ)) * ∑ _b : Fin M, R := by
              refine mul_le_mul_of_nonneg_left (sum_le_sum fun b _ => ?_) (by positivity)
              have hrs : |rsign (signVec b)| = 1 := by cases signVec b <;> simp [rsign]
              rw [abs_mul, hrs, one_mul]
              exact abs_le.mpr ⟨by linarith [(hZ b).1, hμk.2], by linarith [(hZ b).2, hμk.1]⟩
          _ = R := by simp [Finset.sum_const, nsmul_eq_mul, (Nat.cast_ne_zero.mpr hM_pos.ne')]
      have hsum_bd : ∀ᵐ Z : Fin M → (Fin K → ℝ) ∂νM, ∑ k : Fin K, |V k Z| ^ q ≤ (K : ℝ) * R ^ q := by
        filter_upwards [ae_forall_finset Finset.univ (fun k _ => hV_bd k)] with Z hZ
        calc ∑ k : Fin K, |V k Z| ^ q ≤ ∑ _k : Fin K, R ^ q :=
              sum_le_sum fun k _ => rpow_le_rpow (abs_nonneg _) (hZ k (Finset.mem_univ k)) hqpos.le
          _ = (K : ℝ) * R ^ q := by simp [Finset.sum_const, nsmul_eq_mul]
      have hJ1 := integral_rpow_inv_le (μ := νM) (f := fun Z => ∑ k : Fin K, |V k Z| ^ q)
        (Finset.measurable_sum Finset.univ fun k _ => (continuous_abs.measurable.comp (hV_meas k)).pow_const q)
        (fun Z => sum_nonneg fun k _ => rpow_nonneg (abs_nonneg _) _) hsum_bd hq1
      have hcoord_q : ∀ k : Fin K, ∫ Z, |V k Z| ^ q ∂νM ≤ |a k| ^ q := by
        intro k
        have hV2_bd : ∀ᵐ Z : Fin M → (Fin K → ℝ) ∂νM, (V k Z) ^ 2 ≤ R ^ 2 := by
          filter_upwards [hV_bd k] with Z hZ
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hZ 2
        have h2q : 1 ≤ 2 / q := by rw [one_le_div hqpos]; exact hq2
        have hJ2 := integral_rpow_inv_le (μ := νM) (f := fun Z => (V k Z) ^ 2)
          ((hV_meas k).pow_const 2) (fun Z => sq_nonneg _) hV2_bd h2q
        have heq_rpow : (fun Z => ((V k Z) ^ 2) ^ (1 / (2 / q))) = fun Z => |V k Z| ^ q := by
          ext Z
          rw [← sq_abs, ← rpow_natCast |V k Z| 2, ← rpow_mul (abs_nonneg _)]
          congr 1; simp; field_simp
        rw [heq_rpow] at hJ2
        have hsec := rad_second_moment_pi hM_pos ν_k hR k (hν_supp k (Finset.mem_univ k))
          (hν_mean k (Finset.mem_univ k)) (hν_var k (Finset.mem_univ k)) signVec
        have hvm : (v k) ^ 2 / (M : ℝ) = (a k) ^ 2 := by
          dsimp only [v]
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
          have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
          field_simp
        rw [hvm] at hsec
        calc ∫ Z, |V k Z| ^ q ∂νM
            ≤ (∫ Z, (V k Z) ^ 2 ∂νM) ^ (1 / (2 / q)) := hJ2
          _ ≤ ((a k) ^ 2) ^ (1 / (2 / q)) :=
              rpow_le_rpow (integral_nonneg fun _ => sq_nonneg _) hsec (by positivity)
          _ = |a k| ^ q := by
              rw [← sq_abs, ← rpow_natCast |a k| 2, ← rpow_mul (abs_nonneg _)]
              congr 1; simp; field_simp
      have hint_k : ∀ k : Fin K, Integrable (fun Z => |V k Z| ^ q) νM := fun k =>
        Integrable.of_bound ((continuous_abs.measurable.comp (hV_meas k)).pow_const q).aestronglyMeasurable
          (R ^ q) (by
            filter_upwards [hV_bd k] with Z hZ
            rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
            exact rpow_le_rpow (abs_nonneg _) hZ hqpos.le)
      dsimp only [lpNormOn]
      calc ∫ Z, (∑ k : Fin K, |V k Z| ^ q) ^ (1 / q) ∂νM
          ≤ (∫ Z, ∑ k : Fin K, |V k Z| ^ q ∂νM) ^ (1 / q) := hJ1
        _ = (∑ k : Fin K, ∫ Z, |V k Z| ^ q ∂νM) ^ (1 / q) := by
            rw [integral_finset_sum _ (fun k _ => hint_k k)]
        _ ≤ (∑ k : Fin K, |a k| ^ q) ^ (1 / q) :=
            rpow_le_rpow (sum_nonneg fun _ _ => integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) _)
              (sum_le_sum fun k _ => hcoord_q k) (by positivity)
    calc ((2 : ℝ) ^ M)⁻¹ * ∑ signVec : Fin M → Bool,
          ∫ Z, lpNormOn (.finite q hq1) Finset.univ
            (fun k => (1 / (M : ℝ)) * ∑ b : Fin M, rsign (signVec b) * (Z b k - P.mean k)) ∂νM
        ≤ ((2 : ℝ) ^ M)⁻¹ * ∑ _signVec : Fin M → Bool, lpNormOn (.finite q hq1) Finset.univ a :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun signVec _ => hterm_rad signVec) (by positivity)
      _ = lpNormOn (.finite q hq1) Finset.univ a := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
            Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  -- Apply Lemma U2
  have hU2 := lemma_U2_of_rad_le huniv_ne hq1 hR hδ0 hδ4 hε_pos ν_k hν_supp hν_mean hν_var hrad_le
  -- Radius comparison: 16 * ||v||_{q(p)} + 64 * ||a||_p + 0.01 * Psi <= 5600 * Psi
  have hrad_cmp : 16 * lpNormOn (weakVarExp (.finite q hq1)) Finset.univ v +
      64 * lpNormOn (.finite q hq1) Finset.univ a + ε ≤
      5600 * Psi (.finite q hq1) δ B w perm := by
    have hv_norm : lpNormOn (weakVarExp (.finite q hq1)) Finset.univ v =
        Real.sqrt (M : ℝ) * lpNormOn (weakVarExp (.finite q hq1)) Finset.univ a := by
      dsimp only [v]
      rw [lpNormOn_smul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsqM : Real.sqrt (M : ℝ) ≤ 6 * Real.sqrt (Real.log (1 / δ)) := by
      calc Real.sqrt (M : ℝ) ≤ Real.sqrt (35 * Real.log (1 / δ)) := Real.sqrt_le_sqrt hM_le
        _ = Real.sqrt 35 * Real.sqrt (Real.log (1 / δ)) := Real.sqrt_mul (by norm_num) _
        _ ≤ 6 * Real.sqrt (Real.log (1 / δ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
            rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h1 : 16 * lpNormOn (weakVarExp (.finite q hq1)) Finset.univ v ≤
        192 * (Real.sqrt (Real.log (1 / δ)) * C_func (.finite q hq1) w / Real.sqrt B) := by
      rw [hv_norm]
      have ha_nn : 0 ≤ lpNormOn (weakVarExp (.finite q hq1)) Finset.univ a := lpNormOn_nonneg _ _ _
      calc 16 * (Real.sqrt (M : ℝ) * lpNormOn (weakVarExp (.finite q hq1)) Finset.univ a)
          ≤ 16 * (6 * Real.sqrt (Real.log (1 / δ)) * ((2 / Real.sqrt B) * C_func (.finite q hq1) w)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact mul_le_mul hsqM ha_wv_le ha_nn (by positivity)
        _ = 192 * (Real.sqrt (Real.log (1 / δ)) * C_func (.finite q hq1) w / Real.sqrt B) := by ring
    have h2 : 64 * lpNormOn (.finite q hq1) Finset.univ a ≤
        128 * (E_func (.finite q hq1) w perm / Real.sqrt B) := by
      calc 64 * lpNormOn (.finite q hq1) Finset.univ a
          ≤ 64 * ((2 / Real.sqrt B) * E_func (.finite q hq1) w perm) :=
            mul_le_mul_of_nonneg_left ha_lp_le (by norm_num)
        _ = 128 * (E_func (.finite q hq1) w perm / Real.sqrt B) := by ring
    have hE_nn : 0 ≤ E_func (.finite q hq1) w perm / Real.sqrt B := by
      exact div_nonneg (E_func_pos hK _ hw_pos perm).le (Real.sqrt_nonneg _)
    have hC_nn : 0 ≤ Real.sqrt (Real.log (1 / δ)) * C_func (.finite q hq1) w / Real.sqrt B := by
      exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (C_func_pos hK _ hw_pos).le) (Real.sqrt_nonneg _)
    have hPsi_eq : Psi (.finite q hq1) δ B w perm =
        E_func (.finite q hq1) w perm / Real.sqrt B +
        Real.sqrt (Real.log (1 / δ)) * C_func (.finite q hq1) w / Real.sqrt B := by
      unfold Psi; ring
    dsimp only [ε]
    linarith [h1, h2, hE_nn, hC_nn, hPsi_eq]
  have hmeas_set : MeasurableSet {Z : Fin M → (Fin K → ℝ) |
      5600 * Psi (.finite q hq1) δ B w perm <
        lpNormOn (.finite q hq1) Finset.univ (lmEst q hq1 Finset.univ R ε h Z - P.mean)} :=
    measurableSet_lt measurable_const
      ((continuous_lpNormOn (.finite q hq1) Finset.univ).measurable.comp
        ((measurable_lmEst q hq1 Finset.univ R ε h).sub measurable_const))
  have heq_prob : μ_X {X | 5600 * Psi (.finite q hq1) δ B w perm < lpNorm (.finite q hq1) (est X - P.mean)} =
      νM {Z | 5600 * Psi (.finite q hq1) δ B w perm <
        lpNormOn (.finite q hq1) Finset.univ (lmEst q hq1 Finset.univ R ε h Z - P.mean)} := by
    rw [← hpush_Z, Measure.map_apply hZ_meas hmeas_set]
    rfl
  rw [heq_prob]
  refine le_trans (ENNReal.toReal_mono (measure_ne_top νM _) (measure_mono ?_)) hU2
  intro Z hZ
  simp only [Set.mem_setOf_eq] at hZ ⊢
  exact lt_of_le_of_lt hrad_cmp hZ

-- Section 4: Upper Bound Case 3 (2 < p < ∞) — Clipping, Stage 1, Stage 2, and Head/Tail merge

def clip2 (s0 tau x : ℝ) : ℝ := max (s0 - 2 * tau) (min (s0 + 2 * tau) x)

lemma clip2_mem_Icc_band {s0 tau : ℝ} (htau : 0 ≤ tau) (x : ℝ) :
    clip2 s0 tau x ∈ Set.Icc (s0 - 2 * tau) (s0 + 2 * tau) :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma clip2_mem_Icc_range {R s0 tau x : ℝ} (hs0 : s0 ∈ Set.Icc 0 R)
    (htau : 0 ≤ tau) (hx : x ∈ Set.Icc 0 R) :
    clip2 s0 tau x ∈ Set.Icc 0 R := by
  unfold clip2
  exact ⟨le_trans (le_min (by linarith [hs0.1]) hx.1) (le_max_right _ _),
    max_le (by linarith [hs0.2]) (le_trans (min_le_right _ _) hx.2)⟩

lemma clipIcc_lipschitz (R x y : ℝ) : |clipIcc R x - clipIcc R y| ≤ |x - y| := by
  unfold clipIcc
  have h1 : |max 0 (min R x) - max 0 (min R y)| ≤ |min R x - min R y| := by
    simpa using abs_max_sub_max_le_max 0 (min R x) 0 (min R y)
  have h2 : |min R x - min R y| ≤ |x - y| := by
    simpa using abs_min_sub_min_le_max R x R y
  linarith

lemma clip2_eq_self {s0 tau x : ℝ} (hx : x ∈ Set.Icc (s0 - 2 * tau) (s0 + 2 * tau)) :
    clip2 s0 tau x = x := by
  unfold clip2
  rw [min_eq_right hx.2, max_eq_right hx.1]

lemma clip2_lipschitz_x (s0 tau x y : ℝ) : |clip2 s0 tau x - clip2 s0 tau y| ≤ |x - y| := by
  unfold clip2
  have h1 : |max (s0 - 2 * tau) (min (s0 + 2 * tau) x) - max (s0 - 2 * tau) (min (s0 + 2 * tau) y)| ≤
      |min (s0 + 2 * tau) x - min (s0 + 2 * tau) y| := by
    simpa using abs_max_sub_max_le_max (s0 - 2 * tau) (min (s0 + 2 * tau) x)
      (s0 - 2 * tau) (min (s0 + 2 * tau) y)
  have h2 : |min (s0 + 2 * tau) x - min (s0 + 2 * tau) y| ≤ |x - y| := by
    simpa using abs_min_sub_min_le_max (s0 + 2 * tau) x (s0 + 2 * tau) y
  linarith

lemma clip2_lipschitz_s0 (s0 s0' tau x : ℝ) : |clip2 s0 tau x - clip2 s0' tau x| ≤ |s0 - s0'| := by
  unfold clip2
  have h1 := abs_max_sub_max_le_max (s0 - 2 * tau) (min (s0 + 2 * tau) x)
    (s0' - 2 * tau) (min (s0' + 2 * tau) x)
  have h2 := abs_min_sub_min_le_max (s0 + 2 * tau) x (s0' + 2 * tau) x
  have h3 : |(s0 - 2 * tau) - (s0' - 2 * tau)| = |s0 - s0'| := by congr 1; ring
  have h4 : |(s0 + 2 * tau) - (s0' + 2 * tau)| = |s0 - s0'| := by congr 1; ring
  rw [h3] at h1
  rw [h4, sub_self, abs_zero, max_eq_left (abs_nonneg _)] at h2
  exact le_trans h1 (max_le le_rfl h2)

lemma measurable_clip2 (tau : ℝ) : Measurable (fun p : ℝ × ℝ => clip2 p.1 tau p.2) :=
  (measurable_fst.sub measurable_const).max ((measurable_fst.add measurable_const).min measurable_snd)

lemma clip2_mean_continuous {ν : Measure ℝ} [IsProbabilityMeasure ν] {tau : ℝ}
    (htau : 0 ≤ tau) :
    Continuous (fun s0 : ℝ => ∫ x, clip2 s0 tau x ∂ν) := by
  rw [Metric.continuous_iff]
  intro s0 ε hε
  refine ⟨ε, hε, fun s0' hs' => ?_⟩
  rw [Real.dist_eq] at hs' ⊢
  have hint : ∀ u : ℝ, Integrable (fun x : ℝ => clip2 u tau x) ν := fun u =>
    Integrable.of_bound ((measurable_clip2 tau).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (|u| + 2 * tau) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]
        have hb := clip2_mem_Icc_band htau (s0 := u) x
        exact abs_le.mpr ⟨by linarith [hb.1, neg_abs_le u], by linarith [hb.2, le_abs_self u]⟩)
  rw [← integral_sub (hint s0') (hint s0)]
  calc |∫ x, (clip2 s0' tau x - clip2 s0 tau x) ∂ν|
      ≤ ∫ x, |clip2 s0' tau x - clip2 s0 tau x| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ _x, |s0' - s0| ∂ν :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const _)
          (ae_of_all _ fun x => clip2_lipschitz_s0 s0' s0 tau x)
    _ = |s0' - s0| := by simp
    _ < ε := hs'

lemma clip2_stats {ν : Measure ℝ} [IsProbabilityMeasure ν] {R s σ2 s0 tau : ℝ}
    (hs0 : s0 ∈ Set.Icc 0 R) (htau : 0 < tau)
    (hsupp : ∀ᵐ x ∂ν, x ∈ Set.Icc 0 R)
    (hmean : ∫ x, x ∂ν = s) (hvar : ∫ x, (x - s) ^ 2 ∂ν = σ2) :
    let μc := ∫ x, clip2 s0 tau x ∂ν
    (∀ᵐ x ∂ν, clip2 s0 tau x ∈ Set.Icc 0 R) ∧
    (μc ∈ Set.Icc 0 R) ∧
    (∀ x, |clip2 s0 tau x - μc| ≤ 4 * tau) ∧
    (∫ x, (clip2 s0 tau x - μc) ^ 2 ∂ν ≤ σ2) ∧
    (|μc - s| ≤ σ2 / tau + 3 * (if tau < |s0 - s| then |s0 - s| else 0)) := by
  intro μc
  have hm_c : Measurable (fun x : ℝ => clip2 s0 tau x) :=
    (measurable_clip2 tau).comp (measurable_const.prodMk measurable_id)
  have hbd_c : ∀ x, |clip2 s0 tau x| ≤ |s0| + 2 * tau := fun x => by
    have hb := clip2_mem_Icc_band htau.le (s0 := s0) x
    exact abs_le.mpr ⟨by linarith [hb.1, neg_abs_le s0], by linarith [hb.2, le_abs_self s0]⟩
  have hint_c : Integrable (fun x : ℝ => clip2 s0 tau x) ν :=
    Integrable.of_bound hm_c.aestronglyMeasurable (|s0| + 2 * tau)
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hbd_c x)
  have hsupp_c : ∀ᵐ x ∂ν, clip2 s0 tau x ∈ Set.Icc 0 R := by
    filter_upwards [hsupp] with x hx
    exact clip2_mem_Icc_range hs0 htau.le hx
  have hμc_Icc : μc ∈ Set.Icc 0 R := ⟨
    integral_nonneg_of_ae (by filter_upwards [hsupp_c] with x hx using hx.1),
    (integral_mono_ae hint_c (integrable_const R)
      (by filter_upwards [hsupp_c] with x hx using hx.2)).trans (by simp)⟩
  have hμc_band : μc ∈ Set.Icc (s0 - 2 * tau) (s0 + 2 * tau) := ⟨
    (by simp : s0 - 2 * tau = ∫ _x, (s0 - 2 * tau) ∂ν) ▸
      integral_mono (integrable_const _) hint_c (fun x => (clip2_mem_Icc_band htau.le x).1),
    (integral_mono hint_c (integrable_const _) (fun x => (clip2_mem_Icc_band htau.le x).2)).trans (by simp)⟩
  have hdiff_4tau : ∀ x, |clip2 s0 tau x - μc| ≤ 4 * tau := fun x => by
    have hb := clip2_mem_Icc_band htau.le (s0 := s0) x
    exact abs_le.mpr ⟨by linarith [hb.1, hμc_band.2], by linarith [hb.2, hμc_band.1]⟩
  have hvar_le : ∫ x, (clip2 s0 tau x - μc) ^ 2 ∂ν ≤ σ2 := by
    let c0 := clip2 s0 tau s
    have hint_c2 : Integrable (fun x : ℝ => (clip2 s0 tau x - μc) ^ 2) ν :=
      Integrable.of_bound ((hm_c.sub measurable_const).pow_const 2).aestronglyMeasurable ((4 * tau) ^ 2)
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hdiff_4tau x) 2)
    have hint_s2 : Integrable (fun x : ℝ => (clip2 s0 tau x - c0) ^ 2) ν :=
      Integrable.of_bound ((hm_c.sub measurable_const).pow_const 2).aestronglyMeasurable ((4 * tau) ^ 2)
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          have hb1 := clip2_mem_Icc_band htau.le (s0 := s0) x
          have hb2 := clip2_mem_Icc_band htau.le (s0 := s0) s
          exact pow_le_pow_left₀ (abs_nonneg _)
            (abs_le.mpr ⟨by linarith [hb1.1, hb2.2], by linarith [hb1.2, hb2.1]⟩) 2)
    have hint_orig : Integrable (fun x : ℝ => (x - s) ^ 2) ν :=
      Integrable.of_bound ((measurable_id.sub measurable_const).pow_const 2).aestronglyMeasurable
        ((R + |s|) ^ 2) (by
          filter_upwards [hsupp] with x hx
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          have hxabs : |x| ≤ R := by rw [abs_of_nonneg hx.1]; exact hx.2
          exact pow_le_pow_left₀ (abs_nonneg _) (le_trans (abs_sub x s) (add_le_add_right hxabs _)) 2)
    have hexpand : ∀ x, (clip2 s0 tau x - c0) ^ 2 =
        (clip2 s0 tau x - μc) ^ 2 + (2 * (μc - c0) * (clip2 s0 tau x - μc) + (μc - c0) ^ 2) := fun x => by ring
    have hcross : ∫ x, (clip2 s0 tau x - μc) ∂ν = 0 := by
      rw [integral_sub hint_c (integrable_const μc)]; simp [μc]
    have hle1 : ∫ x, (clip2 s0 tau x - μc) ^ 2 ∂ν ≤ ∫ x, (clip2 s0 tau x - c0) ^ 2 ∂ν := by
      have hint_lin : Integrable (fun x : ℝ => 2 * (μc - c0) * (clip2 s0 tau x - μc)) ν :=
        (hint_c.sub (integrable_const μc)).const_mul _
      have hint_rest : Integrable (fun x : ℝ => 2 * (μc - c0) * (clip2 s0 tau x - μc) + (μc - c0) ^ 2) ν :=
        hint_lin.add (integrable_const _)
      simp_rw [hexpand]
      rw [integral_add hint_c2 hint_rest, integral_add hint_lin (integrable_const _),
        integral_const_mul, hcross, mul_zero, zero_add, integral_const]
      simp only [measureReal_univ_eq_one, one_smul]
      linarith [sq_nonneg (μc - c0)]
    have hle2 : ∫ x, (clip2 s0 tau x - c0) ^ 2 ∂ν ≤ ∫ x, (x - s) ^ 2 ∂ν := by
      refine integral_mono hint_s2 hint_orig fun x => ?_
      rw [← sq_abs (clip2 s0 tau x - c0), ← sq_abs (x - s)]
      exact pow_le_pow_left₀ (abs_nonneg _) (clip2_lipschitz_x s0 tau x s) 2
    linarith [hvar]
  have hbias : |μc - s| ≤ σ2 / tau + 3 * (if tau < |s0 - s| then |s0 - s| else 0) := by
    by_cases hfar : tau < |s0 - s|
    · rw [if_pos hfar]
      have h1 : |μc - s0| ≤ 2 * tau := abs_le.mpr ⟨by linarith [hμc_band.1], by linarith [hμc_band.2]⟩
      have h2 : |μc - s| ≤ |μc - s0| + |s0 - s| := abs_sub_le μc s0 s
      have hσ_nn : 0 ≤ σ2 := by rw [← hvar]; exact integral_nonneg fun _ => sq_nonneg _
      have hdiv_nn : 0 ≤ σ2 / tau := div_nonneg hσ_nn htau.le
      linarith
    · rw [if_neg hfar, mul_zero, add_zero]
      have hnear : |s0 - s| ≤ tau := not_lt.mp hfar
      have hs_in : s ∈ Set.Icc (s0 - tau) (s0 + tau) :=
        ⟨by linarith [(abs_le.mp hnear).2], by linarith [(abs_le.mp hnear).1]⟩
      have hint_id : Integrable (fun x : ℝ => x) ν :=
        Integrable.of_bound aestronglyMeasurable_id R (by
          filter_upwards [hsupp] with x hx; rw [Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2)
      have hint_orig : Integrable (fun x : ℝ => (x - s) ^ 2 / tau) ν :=
        (Integrable.of_bound ((measurable_id.sub measurable_const).pow_const 2).aestronglyMeasurable
          ((R + |s|) ^ 2) (by
            filter_upwards [hsupp] with x hx
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            have hxabs : |x| ≤ R := by rw [abs_of_nonneg hx.1]; exact hx.2
            exact pow_le_pow_left₀ (abs_nonneg _) (le_trans (abs_sub x s) (add_le_add_right hxabs _)) 2)).div_const tau
      have hpt : ∀ x, |clip2 s0 tau x - x| ≤ (x - s) ^ 2 / tau := by
        intro x
        by_cases hx : |x - s| ≤ tau
        · have hx_band : x ∈ Set.Icc (s0 - 2 * tau) (s0 + 2 * tau) :=
            ⟨by linarith [(abs_le.mp hx).1, hs_in.1], by linarith [(abs_le.mp hx).2, hs_in.2]⟩
          rw [clip2_eq_self hx_band, sub_self, abs_zero]
          exact div_nonneg (sq_nonneg _) htau.le
        · have hx_gt : tau < |x - s| := not_le.mp hx
          have hmove : |clip2 s0 tau x - x| ≤ |x - s| := by
            unfold clip2
            rcases le_total x (s0 + 2 * tau) with hhi | hhi
            · rw [min_eq_right hhi]
              rcases le_total (s0 - 2 * tau) x with hlo | hlo
              · rw [max_eq_right hlo, sub_self, abs_zero]; exact abs_nonneg _
              · rw [max_eq_left hlo, abs_of_nonneg (by linarith)]
                have : s - x ≤ |x - s| := by rw [abs_sub_comm]; exact le_abs_self _
                linarith [hs_in.1]
            · rw [min_eq_left hhi, max_eq_right (by linarith : s0 - 2 * tau ≤ s0 + 2 * tau),
                abs_sub_comm, abs_of_nonneg (by linarith)]
              have : x - s ≤ |x - s| := le_abs_self _
              linarith [hs_in.2]
          calc |clip2 s0 tau x - x| ≤ |x - s| := hmove
            _ ≤ |x - s| ^ 2 / tau := by
                rw [le_div_iff₀ htau, sq]; nlinarith [abs_nonneg (x - s)]
            _ = (x - s) ^ 2 / tau := by rw [sq_abs]
      have hdiff_eq : μc - s = ∫ x, (clip2 s0 tau x - x) ∂ν := by
        dsimp only [μc]; rw [← hmean, ← integral_sub hint_c hint_id]
      rw [hdiff_eq]
      calc |∫ x, (clip2 s0 tau x - x) ∂ν|
          ≤ ∫ x, |clip2 s0 tau x - x| ∂ν := abs_integral_le_integral_abs
        _ ≤ ∫ x, (x - s) ^ 2 / tau ∂ν :=
            integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hint_orig (ae_of_all _ hpt)
        _ = σ2 / tau := by rw [integral_div, hvar]
  exact ⟨hsupp_c, hμc_Icc, hdiff_4tau, hvar_le, hbias⟩

-- Stage 1 tail probability via powerset median bound
lemma stage1_sTilde_tail {q_ord R s σ2 : ℝ} {n_k : ℕ}
    (hq_lo : 2.77 < q_ord) (hσ : 0 < σ2) (hn : 128 * q_ord ≤ (n_k : ℝ))
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ∀ᵐ x ∂ν, x ∈ Set.Icc 0 R) (hmean : ∫ x, x ∂ν = s) (hvar : ∫ x, (x - s) ^ 2 ∂ν = σ2) :
    let hL := Nat.ceil (2 * q_ord)
    let L := 2 * hL + 1
    let n1 := n_k / 2
    let g1 := n1 / L
    let sTilde : (Fin n1 → ℝ) → ℝ := fun x1 =>
      clipIcc R (coordMoMEst hL g1 (fun t => x1 ⟨t.1, lt_of_lt_of_le t.2 (Nat.mul_div_le n1 L)⟩))
    ∀ t > 0, (Measure.pi (fun _ : Fin n1 => ν)).real {x1 | t < |sTilde x1 - s|} ≤
      (24 * (L : ℝ) * σ2 / ((n_k : ℝ) * t ^ 2)) ^ ((L : ℝ) / 2) := by
  intro hL L n1 g1 sTilde t ht
  have hqord_pos : 0 < q_ord := by linarith
  have hn_gt : (354 : ℝ) < (n_k : ℝ) := by linarith
  have hL_ge : 4 * q_ord + 1 ≤ (L : ℝ) := by
    have h1 : 2 * q_ord ≤ (hL : ℝ) := Nat.le_ceil _
    have hLdef : (L : ℝ) = 2 * (hL : ℝ) + 1 := by simp [L]
    linarith
  have hL_le : (L : ℝ) ≤ 5.1 * q_ord := by
    have h1 : (hL : ℝ) < 2 * q_ord + 1 := Nat.ceil_lt_add_one (by positivity)
    have hLdef : (L : ℝ) = 2 * (hL : ℝ) + 1 := by simp [L]
    linarith
  have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith
  have hn1_ge : (n_k : ℝ) / 3 ≤ (n1 : ℝ) := by
    have h2 : n_k ≤ 2 * n1 + 1 := by dsimp only [n1]; omega
    have h2r : (n_k : ℝ) ≤ 2 * (n1 : ℝ) + 1 := by exact_mod_cast h2
    linarith
  have hg1_ge : (n_k : ℝ) / (6 * (L : ℝ)) ≤ (g1 : ℝ) := by
    have hdiv : n1 < (g1 + 1) * L := by
      have hL_nat : 0 < L := by simp [L]
      dsimp only [g1]
      have h1 := Nat.lt_div_mul_add (a := n1) hL_nat
      linarith
    have hdivr : (n1 : ℝ) < ((g1 : ℝ) + 1) * (L : ℝ) := by exact_mod_cast hdiv
    have hratio : 2 * (L : ℝ) ≤ (n1 : ℝ) := by nlinarith [hn, hL_le, hn1_ge]
    have hg1_ge1 : (1 : ℝ) ≤ (g1 : ℝ) := by nlinarith
    have h2g : (n1 : ℝ) ≤ 2 * (g1 : ℝ) * (L : ℝ) := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hn1_ge, h2g]
  have hg1_pos : 0 < g1 := by
    have : (0 : ℝ) < (g1 : ℝ) := lt_of_lt_of_le (by positivity) hg1_ge
    exact Nat.cast_pos.mp this
  have hs_Icc : s ∈ Set.Icc 0 R := by
    have hint_id : Integrable (fun x : ℝ => x) ν :=
      Integrable.of_bound aestronglyMeasurable_id R (by
        filter_upwards [hsupp] with x hx; rw [Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2)
    exact ⟨by rw [← hmean]; exact integral_nonneg_of_ae (by filter_upwards [hsupp] with x hx using hx.1),
      by rw [← hmean]; exact (integral_mono_ae hint_id (integrable_const R)
        (by filter_upwards [hsupp] with x hx using hx.2)).trans (by simp)⟩
  set μ1 := Measure.pi (fun _ : Fin n1 => ν)
  have hsub_clip : {x1 : Fin n1 → ℝ | t < |sTilde x1 - s|} ⊆
      {x1 | t < |coordMoMEst hL g1 (fun i => x1 ⟨i.1, lt_of_lt_of_le i.2 (Nat.mul_div_le n1 L)⟩) - s|} := by
    intro x1 hx1
    simp only [Set.mem_setOf_eq, sTilde] at hx1 ⊢
    have hlip : |clipIcc R (coordMoMEst hL g1 (fun i => x1 ⟨i.1, lt_of_lt_of_le i.2 (Nat.mul_div_le n1 L)⟩)) - s| ≤
        |coordMoMEst hL g1 (fun i => x1 ⟨i.1, lt_of_lt_of_le i.2 (Nat.mul_div_le n1 L)⟩) - s| := by
      calc |clipIcc R (coordMoMEst hL g1 (fun i => x1 ⟨i.1, lt_of_lt_of_le i.2 (Nat.mul_div_le n1 L)⟩)) - s|
          = |clipIcc R (coordMoMEst hL g1 (fun i => x1 ⟨i.1, lt_of_lt_of_le i.2 (Nat.mul_div_le n1 L)⟩)) - clipIcc R s| := by
            rw [clipIcc_eq_self hs_Icc]
        _ ≤ |coordMoMEst hL g1 (fun i => x1 ⟨i.1, lt_of_lt_of_le i.2 (Nat.mul_div_le n1 L)⟩) - s| :=
            clipIcc_lipschitz R _ s
    exact lt_of_lt_of_le hx1 hlip
  let toBlocks : (Fin n1 → ℝ) → (Fin L → ℝ) := fun x1 b =>
    (1 / (g1 : ℝ)) * ∑ i : Fin g1,
      x1 ⟨b.1 * g1 + i.1, by
        have hb := b.2; have hi := i.2
        have h1 : b.1 * g1 + i.1 < L * g1 := by nlinarith
        exact lt_of_lt_of_le h1 (Nat.mul_div_le n1 L)⟩
  have htoBlocks_meas : Measurable toBlocks :=
    measurable_pi_lambda _ fun b =>
      measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply _)
  let blockAvg : (Fin g1 → ℝ) → ℝ := fun z => (1 / (g1 : ℝ)) * ∑ i : Fin g1, z i
  have hbm_meas : Measurable blockAvg :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i)
  let νbm := (Measure.pi (fun _ : Fin g1 => ν)).map blockAvg
  haveI : IsProbabilityMeasure νbm := Measure.isProbabilityMeasure_map hbm_meas.aemeasurable
  have hmp : μ1.map toBlocks = Measure.pi (fun _ : Fin L => νbm) :=
    measurePreserving_pi_blockMap (n := n1) (M := L) (g := g1) (Nat.mul_div_le n1 L) ν id measurable_id
  have hmeas_med : MeasurableSet {y : Fin L → ℝ | t < |oddMed hL y - s|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp ((measurable_oddMed hL).sub measurable_const))
  have hpre_eq : μ1 {x1 | t < |coordMoMEst hL g1 (fun i => x1 ⟨i.1, lt_of_lt_of_le i.2 (Nat.mul_div_le n1 L)⟩) - s|} =
      (Measure.pi (fun _ : Fin L => νbm)) {y | t < |oddMed hL y - s|} := by
    rw [← hmp, Measure.map_apply htoBlocks_meas hmeas_med]; rfl
  have hprob_bm : νbm.real {a | t < |a - s|} ≤ 6 * (L : ℝ) * σ2 / ((n_k : ℝ) * t ^ 2) := by
    obtain ⟨hbm_supp, _, hbm_var⟩ := blockMean_mean_var hg1_pos hsupp hmean hvar
    have hmeas_a : MeasurableSet {a : ℝ | t < |a - s|} :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_id.sub measurable_const))
    have heq_m : νbm {a | t < |a - s|} = (Measure.pi (fun _ : Fin g1 => ν)) {z | t < |blockAvg z - s|} := by
      dsimp only [νbm]; rw [Measure.map_apply hbm_meas hmeas_a]; rfl
    have hint_sq : Integrable (fun z : Fin g1 → ℝ => (blockAvg z - s) ^ 2) (Measure.pi (fun _ : Fin g1 => ν)) := by
      refine Integrable.of_bound ((hbm_meas.sub measurable_const).pow_const 2).aestronglyMeasurable (R ^ 2) ?_
      filter_upwards [hbm_supp] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_le.mpr ⟨by linarith [hz.1, hs_Icc.2], by linarith [hz.2, hs_Icc.1]⟩) 2
    have hcheb := chebyshev_real hint_sq ht
    rw [hbm_var] at hcheb
    have hdiv_le : σ2 / (g1 : ℝ) / t ^ 2 ≤ 6 * (L : ℝ) * σ2 / ((n_k : ℝ) * t ^ 2) := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (n_k : ℝ) ≤ (g1 : ℝ) * (6 * (L : ℝ)) := by
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < 6 * (L : ℝ))).mp hg1_ge
        linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hσ.le (sq_nonneg t))
      linarith
    calc νbm.real {a | t < |a - s|} = (Measure.pi (fun _ : Fin g1 => ν)).real {z | t < |blockAvg z - s|} := by
          simp only [Measure.real, heq_m]
      _ ≤ σ2 / (g1 : ℝ) / t ^ 2 := hcheb
      _ ≤ 6 * (L : ℝ) * σ2 / ((n_k : ℝ) * t ^ 2) := hdiv_le
  have hpow := oddMed_powerset_pi hL (fun _ => νbm) (fun _ y => y) (s := s) (t := t)
    (η := 6 * (L : ℝ) * σ2 / ((n_k : ℝ) * t ^ 2)) (by positivity) (fun _ => hprob_bm)
  have h4eq : 4 * (6 * (L : ℝ) * σ2 / ((n_k : ℝ) * t ^ 2)) = 24 * (L : ℝ) * σ2 / ((n_k : ℝ) * t ^ 2) := by ring
  rw [h4eq] at hpow
  calc μ1.real {x1 | t < |sTilde x1 - s|}
      ≤ μ1.real {x1 | t < |coordMoMEst hL g1 (fun i => x1 ⟨i.1, lt_of_lt_of_le i.2 (Nat.mul_div_le n1 L)⟩) - s|} :=
        ENNReal.toReal_mono (measure_ne_top μ1 _) (measure_mono hsub_clip)
    _ = (Measure.pi (fun _ : Fin L => νbm) {y | t < |oddMed hL y - s|}).toReal := by
        simp only [Measure.real, hpre_eq]
    _ ≤ (24 * (L : ℝ) * σ2 / ((n_k : ℝ) * t ^ 2)) ^ ((L : ℝ) / 2) := by
        simpa only [L] using hpow

-- Pure arithmetic tail of Stage 1 moment bound
lemma stage1_moment_arith {q q_ord σ2 L_r n_r I : ℝ}
    (hq2 : 2 < q) (hqq : q ≤ q_ord) (hq_lo : 2.77 < q_ord) (hσ : 0 < σ2)
    (hn : 128 * q_ord ≤ n_r) (hL_ge : 4 * q_ord + 1 ≤ L_r) (hL_le : L_r ≤ 5.1 * q_ord)
    (hI_nn : 0 ≤ I)
    (hI_le : I ≤ 2 * (Real.sqrt σ2 * Real.sqrt (n_r / q)) ^ q_ord *
      (24 * L_r * q / n_r ^ 2) ^ (L_r / 2)) :
    I ^ (1 / q_ord) ≤ 0.02 * Real.sqrt q * Real.sqrt (σ2 / n_r) := by
  have hq_pos : 0 < q := by linarith
  have hqord_pos : 0 < q_ord := by linarith
  have hn_pos : 0 < n_r := by linarith
  have hL_pos : 0 < L_r := by linarith
  set τ := Real.sqrt σ2 * Real.sqrt (n_r / q)
  set a := Real.sqrt (σ2 / n_r)
  set base := 122.4 * q_ord * q / n_r ^ 2
  have hτ_pos : 0 < τ := mul_pos (Real.sqrt_pos.mpr hσ) (Real.sqrt_pos.mpr (div_pos hn_pos hq_pos))
  have hbase_pos : 0 < base := by dsimp only [base]; positivity
  have hbase_le : 24 * L_r * q / n_r ^ 2 ≤ base := by
    dsimp only [base]; refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith [hL_le, hq_pos]
  have hbase_lt1 : base ≤ 1 := by
    dsimp only [base]; rw [div_le_one (sq_pos_of_pos hn_pos)]
    nlinarith [hn, hqq, hqord_pos]
  have hp0_le : (24 * L_r * q / n_r ^ 2) ^ (L_r / 2) ≤ base ^ (2 * q_ord) := by
    calc (24 * L_r * q / n_r ^ 2) ^ (L_r / 2)
        ≤ base ^ (L_r / 2) := rpow_le_rpow (by positivity) hbase_le (by positivity)
      _ ≤ base ^ (2 * q_ord) := rpow_le_rpow_of_exponent_ge hbase_pos hbase_lt1 (by linarith)
  have h2rpow : (2 : ℝ) ^ (1 / q_ord) ≤ 2 := by
    calc (2 : ℝ) ^ (1 / q_ord) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          rpow_le_rpow_of_exponent_le (by norm_num) (by rw [div_le_one hqord_pos]; linarith)
      _ = 2 := rpow_one 2
  have h1 : I ≤ 2 * τ ^ q_ord * base ^ (2 * q_ord) :=
    le_trans hI_le (mul_le_mul_of_nonneg_left hp0_le (mul_nonneg (by norm_num) (rpow_nonneg hτ_pos.le _)))
  have hτ_pow : (τ ^ q_ord) ^ (1 / q_ord) = τ := by
    rw [← rpow_mul hτ_pos.le, mul_one_div_cancel hqord_pos.ne', rpow_one]
  have hbase_pow : (base ^ (2 * q_ord)) ^ (1 / q_ord) = base ^ 2 := by
    rw [← rpow_mul hbase_pos.le, show 2 * q_ord * (1 / q_ord) = (2 : ℝ) by field_simp, rpow_two]
  have hroot : I ^ (1 / q_ord) ≤ 2 * τ * base ^ 2 := by
    calc I ^ (1 / q_ord)
        ≤ (2 * τ ^ q_ord * base ^ (2 * q_ord)) ^ (1 / q_ord) :=
          rpow_le_rpow hI_nn h1 (one_div_nonneg.mpr hqord_pos.le)
      _ = (2 * τ ^ q_ord) ^ (1 / q_ord) * (base ^ (2 * q_ord)) ^ (1 / q_ord) :=
          mul_rpow (mul_nonneg (by norm_num) (rpow_nonneg hτ_pos.le _)) (rpow_nonneg hbase_pos.le _)
      _ = (2 : ℝ) ^ (1 / q_ord) * (τ ^ q_ord) ^ (1 / q_ord) * (base ^ (2 * q_ord)) ^ (1 / q_ord) := by
          rw [mul_rpow (by norm_num) (rpow_nonneg hτ_pos.le _)]
      _ = (2 : ℝ) ^ (1 / q_ord) * τ * base ^ 2 := by rw [hτ_pow, hbase_pow]
      _ ≤ 2 * τ * base ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2rpow hτ_pos.le) (sq_nonneg _)
  have hτ_eq : τ = (n_r / Real.sqrt q) * a := by
    dsimp only [τ, a]
    rw [Real.sqrt_div hn_pos.le, Real.sqrt_div hσ.le]
    have hsqn : Real.sqrt n_r * Real.sqrt n_r = n_r := Real.mul_self_sqrt hn_pos.le
    have hsqn_ne : Real.sqrt n_r ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have hsqq_ne : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
    field_simp
    nlinarith
  have hfinal : 2 * τ * base ^ 2 ≤ 0.02 * Real.sqrt q * a := by
    rw [hτ_eq]
    have hsqq : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq_pos.le
    have ha_pos : 0 < a := Real.sqrt_pos.mpr (div_pos hσ hn_pos)
    have hsimp : 2 * (n_r / Real.sqrt q * a) * base ^ 2 =
        (2 * 122.4 ^ 2 * q_ord ^ 2 * q / n_r ^ 3) * (Real.sqrt q * a) := by
      dsimp only [base]
      have hsqq_ne : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
      field_simp
      exact (Real.sq_sqrt hq_pos.le).symm
    rw [hsimp, show (0.02 : ℝ) * Real.sqrt q * a = 0.02 * (Real.sqrt q * a) by ring]
    refine mul_le_mul_of_nonneg_right ?_ (mul_pos (Real.sqrt_pos.mpr hq_pos) ha_pos).le
    rw [div_le_iff₀ (pow_pos hn_pos 3)]
    have hn3 : (128 * q_ord) ^ 3 ≤ n_r ^ 3 := pow_le_pow_left₀ (by positivity) hn 3
    have hq_le : q_ord ^ 2 * q ≤ q_ord ^ 3 := by nlinarith [hqq, sq_nonneg q_ord]
    nlinarith [pow_pos hqord_pos 3]
  exact le_trans hroot hfinal

-- Stage 1 single-coordinate q_ord-th moment bound
lemma stage1_coord_moment_bound {q q_ord R s σ2 : ℝ} {n_k : ℕ}
    (hq2 : 2 < q) (hqq : q ≤ q_ord) (hq_lo : 2.77 < q_ord) (hR : 0 < R) (hσ : 0 < σ2)
    (hn : 128 * q_ord ≤ (n_k : ℝ))
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ∀ᵐ x ∂ν, x ∈ Set.Icc 0 R) (hmean : ∫ x, x ∂ν = s) (hvar : ∫ x, (x - s) ^ 2 ∂ν = σ2) :
    let hL := Nat.ceil (2 * q_ord)
    let L := 2 * hL + 1
    let n1 := n_k / 2
    let g1 := n1 / L
    let τ := Real.sqrt σ2 * Real.sqrt ((n_k : ℝ) / q)
    let a := Real.sqrt (σ2 / (n_k : ℝ))
    let sTilde : (Fin n1 → ℝ) → ℝ := fun x1 =>
      clipIcc R (coordMoMEst hL g1 (fun t => x1 ⟨t.1, lt_of_lt_of_le t.2 (Nat.mul_div_le n1 L)⟩))
    let W : (Fin n1 → ℝ) → ℝ := fun x1 => if τ < |sTilde x1 - s| then |sTilde x1 - s| else 0
    (∫ x1, (W x1) ^ q_ord ∂Measure.pi (fun _ : Fin n1 => ν)) ^ (1 / q_ord) ≤
      0.02 * Real.sqrt q * a := by
  intro hL L n1 g1 τ a sTilde W
  have hq_pos : 0 < q := by linarith
  have hqord_pos : 0 < q_ord := by linarith
  have hn_pos : (0 : ℝ) < (n_k : ℝ) := by linarith
  have hL_ge : 4 * q_ord + 1 ≤ (L : ℝ) := by
    have h1 : 2 * q_ord ≤ (hL : ℝ) := Nat.le_ceil _
    have hLdef : (L : ℝ) = 2 * (hL : ℝ) + 1 := by simp [L]
    linarith
  have hL_le : (L : ℝ) ≤ 5.1 * q_ord := by
    have h1 : (hL : ℝ) < 2 * q_ord + 1 := Nat.ceil_lt_add_one (by positivity)
    have hLdef : (L : ℝ) = 2 * (hL : ℝ) + 1 := by simp [L]
    linarith
  have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith
  have hτ_pos : 0 < τ := mul_pos (Real.sqrt_pos.mpr hσ) (Real.sqrt_pos.mpr (div_pos hn_pos hq_pos))
  have hs_Icc : s ∈ Set.Icc 0 R := by
    have hint_id : Integrable (fun x : ℝ => x) ν :=
      Integrable.of_bound aestronglyMeasurable_id R (by
        filter_upwards [hsupp] with x hx; rw [Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2)
    exact ⟨by rw [← hmean]; exact integral_nonneg_of_ae (by filter_upwards [hsupp] with x hx using hx.1),
      by rw [← hmean]; exact (integral_mono_ae hint_id (integrable_const R)
        (by filter_upwards [hsupp] with x hx using hx.2)).trans (by simp)⟩
  set μ1 := Measure.pi (fun _ : Fin n1 => ν)
  have htail : ∀ t > 0, μ1.real {x1 | t < |sTilde x1 - s|} ≤
      (24 * (L : ℝ) * σ2 / ((n_k : ℝ) * t ^ 2)) ^ ((L : ℝ) / 2) :=
    stage1_sTilde_tail hq_lo hσ hn hsupp hmean hvar
  -- Layercake integral of W^q_ord
  have hsTilde_meas : Measurable sTilde :=
    (measurable_clipIcc R).comp ((measurable_coordMoMEst hL g1).comp (measurable_pi_lambda _ fun _ => measurable_pi_apply _))
  have hW_meas : Measurable W :=
    Measurable.ite (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hsTilde_meas.sub measurable_const)))
      (continuous_abs.measurable.comp (hsTilde_meas.sub measurable_const)) measurable_const
  have hW_nn : ∀ x1, 0 ≤ W x1 := fun x1 => by dsimp only [W]; split_ifs <;> [exact abs_nonneg _; exact le_rfl]
  have hW_bd : ∀ x1, W x1 ≤ R := fun x1 => by
    dsimp only [W]; split_ifs
    · have h1 := clipIcc_mem (R := R) (x := coordMoMEst hL g1 (fun i => x1 ⟨i.1, lt_of_lt_of_le i.2 (Nat.mul_div_le n1 L)⟩)) hR.le
      exact abs_le.mpr ⟨by linarith [h1.1, hs_Icc.2], by linarith [h1.2, hs_Icc.1]⟩
    · exact hR.le
  have hlc := layercake_rpow_eq (μ := μ1) hW_meas hW_nn hW_bd hqord_pos
  set p0 := (24 * (L : ℝ) * q / (n_k : ℝ) ^ 2) ^ ((L : ℝ) / 2)
  have hτ_ratio : 24 * (L : ℝ) * σ2 / ((n_k : ℝ) * τ ^ 2) = 24 * (L : ℝ) * q / (n_k : ℝ) ^ 2 := by
    dsimp only [τ]
    rw [mul_pow, Real.sq_sqrt hσ.le, Real.sq_sqrt (div_nonneg hn_pos.le hq_pos.le)]
    field_simp
  have hIoi_split : Set.Ioi (0 : ℝ) = Set.Ioc 0 τ ∪ Set.Ioi τ := (Set.Ioc_union_Ioi_eq_Ioi hτ_pos.le).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) τ) (Set.Ioi τ) := Set.Ioc_disjoint_Ioi_same
  have hmeas_g : Measurable (fun t : ℝ => q_ord * t ^ (q_ord - 1) * μ1.real {x1 | t < W x1}) :=
    (measurable_const.mul (measurable_id.pow_const (q_ord - 1))).mul
      (Measurable.ennreal_toReal (Antitone.measurable fun s t hst => measure_mono fun x hx => lt_of_le_of_lt hst hx))
  have hint_Ioc : IntegrableOn (fun t : ℝ => q_ord * t ^ (q_ord - 1) * μ1.real {x1 | t < W x1}) (Set.Ioc 0 τ) := by
    have hdom : IntegrableOn (fun t : ℝ => q_ord * t ^ (q_ord - 1)) (Set.Ioc 0 τ) := by
      have h1 : IntervalIntegrable (fun t : ℝ => t ^ (q_ord - 1)) volume 0 τ :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hτ_pos.le).mp h1).const_mul q_ord
    refine Integrable.mono' hdom hmeas_g.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hnn : 0 ≤ q_ord * t ^ (q_ord - 1) := mul_nonneg hqord_pos.le (rpow_nonneg ht.1.le _)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn measureReal_nonneg)]
    have hprob1 : μ1.real {x1 | t < W x1} ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    exact mul_le_of_le_one_right hnn hprob1
  set Ctail := (24 * (L : ℝ) * σ2 / (n_k : ℝ)) ^ ((L : ℝ) / 2)
  have hdom_Ioi : IntegrableOn (fun t : ℝ => (q_ord * Ctail) * t ^ (q_ord - (L : ℝ) - 1)) (Set.Ioi τ) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : q_ord - (L : ℝ) - 1 < -1) hτ_pos).const_mul (q_ord * Ctail)
  have hbound_Ioi : ∀ t ∈ Set.Ioi τ,
      q_ord * t ^ (q_ord - 1) * μ1.real {x1 | t < W x1} ≤ (q_ord * Ctail) * t ^ (q_ord - (L : ℝ) - 1) := by
    intro t ht
    have ht_gt : τ < t := ht
    have ht_pos : 0 < t := lt_trans hτ_pos ht_gt
    have hset_eq : {x1 | t < W x1} = {x1 | t < |sTilde x1 - s|} := by
      ext x1; simp only [Set.mem_setOf_eq, W]
      split_ifs with h
      · rfl
      · constructor <;> intro h1
        · linarith
        · exact absurd (lt_trans ht_gt h1) h
    rw [hset_eq]
    have h1 := htail t ht_pos
    have h2 : (24 * (L : ℝ) * σ2 / ((n_k : ℝ) * t ^ 2)) ^ ((L : ℝ) / 2) =
        Ctail * t ^ (-(L : ℝ)) := by
      rw [show 24 * (L : ℝ) * σ2 / ((n_k : ℝ) * t ^ 2) =
          (24 * (L : ℝ) * σ2 / (n_k : ℝ)) * (t ^ (2 : ℝ))⁻¹ by rw [rpow_two]; ring,
        mul_rpow (by positivity) (by positivity), ← rpow_neg ht_pos.le,
        ← rpow_mul ht_pos.le]
      congr 2; ring
    rw [h2] at h1
    have hnn : 0 ≤ q_ord * t ^ (q_ord - 1) := mul_nonneg hqord_pos.le (rpow_nonneg ht_pos.le _)
    calc q_ord * t ^ (q_ord - 1) * μ1.real {x1 | t < |sTilde x1 - s|}
        ≤ q_ord * t ^ (q_ord - 1) * (Ctail * t ^ (-(L : ℝ))) := mul_le_mul_of_nonneg_left h1 hnn
      _ = (q_ord * Ctail) * (t ^ (q_ord - 1) * t ^ (-(L : ℝ))) := by ring
      _ = (q_ord * Ctail) * t ^ (q_ord - (L : ℝ) - 1) := by
          rw [← rpow_add ht_pos]; congr 2; ring
  have hint_Ioi : IntegrableOn (fun t : ℝ => q_ord * t ^ (q_ord - 1) * μ1.real {x1 | t < W x1}) (Set.Ioi τ) := by
    refine Integrable.mono' hdom_Ioi hmeas_g.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := lt_trans hτ_pos ht
    have hnn : 0 ≤ q_ord * t ^ (q_ord - 1) := mul_nonneg hqord_pos.le (rpow_nonneg ht_pos.le _)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn measureReal_nonneg)]
    exact hbound_Ioi t ht
  have hint_part1 : ∫ t in Set.Ioc 0 τ, q_ord * t ^ (q_ord - 1) * μ1.real {x1 | t < W x1} ≤ τ ^ q_ord * p0 := by
    have hdom : IntegrableOn (fun t : ℝ => (q_ord * p0) * t ^ (q_ord - 1)) (Set.Ioc 0 τ) := by
      have h1 : IntervalIntegrable (fun t : ℝ => t ^ (q_ord - 1)) volume 0 τ :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hτ_pos.le).mp h1).const_mul (q_ord * p0)
    have hle1 : ∫ t in Set.Ioc 0 τ, q_ord * t ^ (q_ord - 1) * μ1.real {x1 | t < W x1} ≤
        ∫ t in Set.Ioc 0 τ, (q_ord * p0) * t ^ (q_ord - 1) := by
      refine setIntegral_mono_on hint_Ioc hdom measurableSet_Ioc fun t ht => ?_
      have hset_eq : {x1 | t < W x1} = {x1 | τ < |sTilde x1 - s|} := by
        ext x1; simp only [Set.mem_setOf_eq, W]
        split_ifs with h
        · exact ⟨fun _ => h, fun _ => lt_of_le_of_lt ht.2 h⟩
        · exact ⟨fun h1 => absurd h1 (not_lt.mpr ht.1.le), fun h1 => absurd h1 h⟩
      rw [hset_eq]
      have hp := htail τ hτ_pos
      rw [hτ_ratio] at hp
      have hnn : 0 ≤ q_ord * t ^ (q_ord - 1) := mul_nonneg hqord_pos.le (rpow_nonneg ht.1.le _)
      calc q_ord * t ^ (q_ord - 1) * μ1.real {x1 | τ < |sTilde x1 - s|}
          ≤ q_ord * t ^ (q_ord - 1) * p0 := mul_le_mul_of_nonneg_left hp hnn
        _ = (q_ord * p0) * t ^ (q_ord - 1) := by ring
    have heval : ∫ t in Set.Ioc 0 τ, (q_ord * p0) * t ^ (q_ord - 1) = τ ^ q_ord * p0 := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hτ_pos.le,
        integral_rpow (Or.inl (by linarith only [hqord_pos] : -1 < q_ord - 1))]
      rw [sub_add_cancel, Real.zero_rpow hqord_pos.ne', sub_zero]
      field_simp
    exact heval ▸ hle1
  have hint_part2 : ∫ t in Set.Ioi τ, q_ord * t ^ (q_ord - 1) * μ1.real {x1 | t < W x1} ≤ τ ^ q_ord * p0 := by
    have hle1 : ∫ t in Set.Ioi τ, q_ord * t ^ (q_ord - 1) * μ1.real {x1 | t < W x1} ≤
        ∫ t in Set.Ioi τ, (q_ord * Ctail) * t ^ (q_ord - (L : ℝ) - 1) :=
      setIntegral_mono_on hint_Ioi hdom_Ioi measurableSet_Ioi hbound_Ioi
    have heval : ∫ t in Set.Ioi τ, (q_ord * Ctail) * t ^ (q_ord - (L : ℝ) - 1) =
        (q_ord / ((L : ℝ) - q_ord)) * (τ ^ q_ord * p0) := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith only [hL_ge, hqord_pos] : q_ord - (L : ℝ) - 1 < -1) hτ_pos]
      have hexp1 : q_ord - (L : ℝ) - 1 + 1 = q_ord - (L : ℝ) := by ring
      rw [hexp1]
      have hCeq : Ctail * τ ^ (q_ord - (L : ℝ)) = τ ^ q_ord * p0 := by
        have hτL : τ ^ (-(L : ℝ)) = ((τ ^ (2 : ℕ))⁻¹) ^ ((L : ℝ) / 2) := by
          rw [← rpow_natCast τ 2, ← rpow_neg hτ_pos.le, ← rpow_mul hτ_pos.le]
          congr 1; simp only [Nat.cast_ofNat]; ring
        have hsplit : τ ^ (q_ord - (L : ℝ)) = τ ^ q_ord * τ ^ (-(L : ℝ)) := by
          rw [sub_eq_add_neg, rpow_add hτ_pos]
        rw [hsplit, hτL]
        have hmul : Ctail * ((τ ^ (2 : ℕ))⁻¹) ^ ((L : ℝ) / 2) = p0 := by
          dsimp only [Ctail, p0]
          have h1 : 0 ≤ 24 * (L : ℝ) * σ2 / (n_k : ℝ) :=
            div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL_pos.le) hσ.le) hn_pos.le
          have h2 : 0 ≤ (τ ^ (2 : ℕ))⁻¹ := inv_nonneg.mpr (sq_nonneg τ)
          rw [← mul_rpow h1 h2, ← hτ_ratio]
          congr 1; ring
        calc Ctail * (τ ^ q_ord * ((τ ^ (2 : ℕ))⁻¹) ^ ((L : ℝ) / 2))
            = τ ^ q_ord * (Ctail * ((τ ^ (2 : ℕ))⁻¹) ^ ((L : ℝ) / 2)) := by ring
          _ = τ ^ q_ord * p0 := by rw [hmul]
      have hdiv_eq : -τ ^ (q_ord - (L : ℝ)) / (q_ord - (L : ℝ)) =
          τ ^ (q_ord - (L : ℝ)) / ((L : ℝ) - q_ord) := by
        rw [neg_div, ← div_neg, neg_sub]
      calc q_ord * Ctail * (-τ ^ (q_ord - (L : ℝ)) / (q_ord - (L : ℝ)))
          = q_ord * Ctail * (τ ^ (q_ord - (L : ℝ)) / ((L : ℝ) - q_ord)) := by rw [hdiv_eq]
        _ = (q_ord / ((L : ℝ) - q_ord)) * (Ctail * τ ^ (q_ord - (L : ℝ))) := by ring
        _ = (q_ord / ((L : ℝ) - q_ord)) * (τ ^ q_ord * p0) := by rw [hCeq]
    have hfrac_le1 : q_ord / ((L : ℝ) - q_ord) ≤ 1 := by
      rw [div_le_one (by linarith only [hL_ge, hqord_pos])]; linarith only [hL_ge, hqord_pos]
    have hp0_nn : 0 ≤ τ ^ q_ord * p0 := by positivity
    calc ∫ t in Set.Ioi τ, q_ord * t ^ (q_ord - 1) * μ1.real {x1 | t < W x1}
        ≤ (q_ord / ((L : ℝ) - q_ord)) * (τ ^ q_ord * p0) := heval ▸ hle1
      _ ≤ 1 * (τ ^ q_ord * p0) := mul_le_mul_of_nonneg_right hfrac_le1 hp0_nn
      _ = τ ^ q_ord * p0 := one_mul _
  have hmom : ∫ x1, (W x1) ^ q_ord ∂μ1 ≤ 2 * τ ^ q_ord * p0 := by
    rw [hlc, hIoi_split, setIntegral_union hdisj measurableSet_Ioi hint_Ioc hint_Ioi]
    linarith only [hint_part1, hint_part2]
  exact stage1_moment_arith hq2 hqq hq_lo hσ hn hL_ge hL_le
    (integral_nonneg fun x1 => rpow_nonneg (hW_nn x1) _) hmom

-- Stage 2 single-coordinate Bernstein moment bound
lemma stage2_coord_bernstein_moment {M m2 n_k : ℕ} (hM : 0 < M) (hm2 : 0 < m2) (hn : 0 < n_k)
    (hN4 : (n_k : ℝ) / 4 ≤ ((M * m2 : ℕ) : ℝ))
    {R s σ2 s0 q : ℝ} (hs0 : s0 ∈ Set.Icc 0 R) (hσ : 0 < σ2) (hq2 : 2 < q)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ∀ᵐ x ∂ν, x ∈ Set.Icc 0 R) (hmean : ∫ x, x ∂ν = s) (hvar : ∫ x, (x - s) ^ 2 ∂ν = σ2)
    (signVec : Fin M → Bool) :
    let τ := Real.sqrt σ2 * Real.sqrt ((n_k : ℝ) / q)
    let a := Real.sqrt (σ2 / (n_k : ℝ))
    let μc := ∫ x, clip2 s0 τ x ∂ν
    let blockAvg : (Fin m2 → ℝ) → ℝ := fun z => (1 / (m2 : ℝ)) * ∑ i : Fin m2, clip2 s0 τ (z i)
    let ν_bm := (Measure.pi (fun _ : Fin m2 => ν)).map blockAvg
    (∫ y, |(1 / (M : ℝ)) * ∑ b : Fin M, rsign (signVec b) * (y b - μc)| ^ q
      ∂Measure.pi (fun _ : Fin M => ν_bm)) ^ (1 / q) ≤ 35 * Real.sqrt q * a := by
  intro τ a μc blockAvg ν_bm
  have hq_pos : 0 < q := by linarith
  have hn_rpos : (0 : ℝ) < (n_k : ℝ) := Nat.cast_pos.mpr hn
  have hτ_pos : 0 < τ := mul_pos (Real.sqrt_pos.mpr hσ) (Real.sqrt_pos.mpr (div_pos hn_rpos hq_pos))
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (div_pos hσ hn_rpos)
  set N2 := M * m2
  have hN2_pos : 0 < N2 := mul_pos hM hm2
  have hN2_rpos : (0 : ℝ) < (N2 : ℝ) := Nat.cast_pos.mpr hN2_pos
  have hclip_meas : Measurable (fun x : ℝ => clip2 s0 τ x) :=
    (measurable_clip2 τ).comp (measurable_const.prodMk measurable_id)
  have hN2_lt : ∀ (b : Fin M) (i : Fin m2), b.1 * m2 + i.1 < N2 := fun b i => by
    dsimp only [N2]; have hb := b.2; have hi := i.2; nlinarith
  let μ_flat := Measure.pi (fun _ : Fin N2 => ν)
  let toBk : (Fin N2 → ℝ) → (Fin M → ℝ) := fun x b =>
    (1 / (m2 : ℝ)) * ∑ i : Fin m2, clip2 s0 τ (x ⟨b.1 * m2 + i.1, hN2_lt b i⟩)
  have htoBk_meas : Measurable toBk :=
    measurable_pi_lambda _ fun b =>
      measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ =>
        hclip_meas.comp (measurable_pi_apply _))
  have htoBk_mp : μ_flat.map toBk = Measure.pi (fun _ : Fin M => ν_bm) :=
    measurePreserving_pi_blockMap (n := N2) (M := M) (g := m2) le_rfl ν (fun x => clip2 s0 τ x) hclip_meas
  let X_term : Fin N2 → ℝ → ℝ := fun t x =>
    rsign (signVec ⟨t.1 / m2, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact t.2)⟩) *
      (clip2 s0 τ x - μc)
  let V_flat : (Fin N2 → ℝ) → ℝ := fun x =>
    (1 / (N2 : ℝ)) * ∑ t : Fin N2, X_term t (x t)
  have hVflat_eq : ∀ x : Fin N2 → ℝ,
      (1 / (M : ℝ)) * ∑ b : Fin M, rsign (signVec b) * (toBk x b - μc) = V_flat x := by
    intro x
    have hsub_avg : ∀ b : Fin M, toBk x b - μc =
        (1 / (m2 : ℝ)) * ∑ i : Fin m2, (clip2 s0 τ (x ⟨b.1 * m2 + i.1, hN2_lt b i⟩) - μc) := by
      intro b
      dsimp only [toBk]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hm2_ne : (m2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm2.ne'
      field_simp
    simp_rw [hsub_avg]
    have hdouble : (1 / (M : ℝ)) * ∑ b : Fin M, rsign (signVec b) *
        ((1 / (m2 : ℝ)) * ∑ i : Fin m2, (clip2 s0 τ (x ⟨b.1 * m2 + i.1, hN2_lt b i⟩) - μc)) =
        (1 / (N2 : ℝ)) * ∑ b : Fin M, ∑ i : Fin m2,
          rsign (signVec b) * (clip2 s0 τ (x ⟨b.1 * m2 + i.1, hN2_lt b i⟩) - μc) := by
      have h1 : ∀ b : Fin M, rsign (signVec b) * ((1 / (m2 : ℝ)) * ∑ i : Fin m2,
          (clip2 s0 τ (x ⟨b.1 * m2 + i.1, hN2_lt b i⟩) - μc)) =
          (1 / (m2 : ℝ)) * ∑ i : Fin m2, rsign (signVec b) *
            (clip2 s0 τ (x ⟨b.1 * m2 + i.1, hN2_lt b i⟩) - μc) := by
        intro b
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine sum_congr rfl fun i _ => by ring
      simp_rw [h1, ← Finset.mul_sum, ← mul_assoc]
      congr 1; simp only [N2, Nat.cast_mul]; ring
    rw [hdouble]
    dsimp only [V_flat, X_term]
    congr 1
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun (bi : Fin M × Fin m2) _ => (⟨bi.1.1 * m2 + bi.2.1, hN2_lt bi.1 bi.2⟩ : Fin N2))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · rintro ⟨b₁, i₁⟩ _ ⟨b₂, i₂⟩ _ heq
      have hval : b₁.1 * m2 + i₁.1 = b₂.1 * m2 + i₂.1 := congrArg Fin.val heq
      have hdiv : b₁.1 = b₂.1 := by
        have h1 : (b₁.1 * m2 + i₁.1) / m2 = b₁.1 := by
          rw [Nat.mul_comm, Nat.mul_add_div hm2, Nat.div_eq_of_lt i₁.2, Nat.add_zero]
        have h2 : (b₂.1 * m2 + i₂.1) / m2 = b₂.1 := by
          rw [Nat.mul_comm, Nat.mul_add_div hm2, Nat.div_eq_of_lt i₂.2, Nat.add_zero]
        rw [← h1, ← h2, hval]
      have hrem : i₁.1 = i₂.1 := by rw [hdiv] at hval; exact Nat.add_left_cancel hval
      exact Prod.ext (Fin.ext hdiv) (Fin.ext hrem)
    · intro t _
      refine ⟨(⟨t.1 / m2, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact t.2)⟩,
        ⟨t.1 % m2, Nat.mod_lt t.1 hm2⟩), Finset.mem_univ _, ?_⟩
      apply Fin.ext; dsimp
      rw [Nat.mul_comm, Nat.div_add_mod]
    · rintro ⟨b, i⟩ _
      have hdiv : (b.1 * m2 + i.1) / m2 = b.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hm2, Nat.div_eq_of_lt i.2, Nat.add_zero]
      have hfin : (⟨(b.1 * m2 + i.1) / m2,
          Nat.div_lt_of_lt_mul (by
            have h := hN2_lt b i; dsimp only [N2] at h; rw [Nat.mul_comm m2 M]; exact h)⟩ : Fin M) = b :=
        Fin.ext hdiv
      rw [hfin]
  have hint_eq : ∫ y, |(1 / (M : ℝ)) * ∑ b : Fin M, rsign (signVec b) * (y b - μc)| ^ q
      ∂Measure.pi (fun _ : Fin M => ν_bm) = ∫ x, |V_flat x| ^ q ∂μ_flat := by
    let gM : (Fin M → ℝ) → ℝ := fun y => |(1 / (M : ℝ)) * ∑ b : Fin M, rsign (signVec b) * (y b - μc)| ^ q
    have hgM_meas : Measurable gM :=
      (continuous_abs.measurable.comp (measurable_const.mul (Finset.measurable_sum Finset.univ fun b _ =>
        measurable_const.mul ((measurable_pi_apply b).sub measurable_const)))).pow_const q
    rw [← htoBk_mp, integral_map htoBk_meas.aemeasurable hgM_meas.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only [gM]; rw [hVflat_eq x]
  rw [hint_eq]
  obtain ⟨_, _, hdiff4, hcvar, _⟩ := clip2_stats hs0 hτ_pos hsupp hmean hvar
  have hX_meas : ∀ t, Measurable (X_term t) := fun t =>
    measurable_const.mul (hclip_meas.sub measurable_const)
  have hVflat_meas : Measurable V_flat :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun t _ =>
      (hX_meas t).comp (measurable_pi_apply t))
  have hX_bd : ∀ t x, |X_term t x| ≤ 4 * τ := fun t x => by
    dsimp only [X_term]
    have hrs : |rsign (signVec ⟨t.1 / m2, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact t.2)⟩)| = 1 := by
      cases signVec _ <;> simp [rsign]
    rw [abs_mul, hrs, one_mul]; exact hdiff4 x
  have hVflat_bd : ∀ x, |V_flat x| ≤ 4 * τ := fun x => by
    dsimp only [V_flat]
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hN2_rpos)]
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)) ?_
    calc (1 / (N2 : ℝ)) * ∑ t : Fin N2, |X_term t (x t)|
        ≤ (1 / (N2 : ℝ)) * ∑ _t : Fin N2, (4 * τ) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => hX_bd t (x t)) (by positivity)
      _ = 4 * τ := by simp [Finset.sum_const, nsmul_eq_mul, hN2_rpos.ne']
  have hX_mean : ∀ t, ∫ x, X_term t x ∂ν = 0 := fun t => by
    dsimp only [X_term]
    rw [integral_const_mul]
    have hint_c : Integrable (fun x : ℝ => clip2 s0 τ x) ν :=
      Integrable.of_bound hclip_meas.aestronglyMeasurable (|s0| + 2 * τ)
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs]
          have hb := clip2_mem_Icc_band hτ_pos.le (s0 := s0) x
          exact abs_le.mpr ⟨by linarith [hb.1, neg_abs_le s0], by linarith [hb.2, le_abs_self s0]⟩)
    rw [integral_sub hint_c (integrable_const _)]; simp [μc]
  have hX_var : ∀ t, ∫ x, (X_term t x) ^ 2 ∂ν ≤ σ2 := fun t => by
    dsimp only [X_term]
    have hrs : (rsign (signVec ⟨t.1 / m2, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact t.2)⟩)) ^ 2 = 1 := by
      cases signVec _ <;> simp [rsign]
    simp_rw [mul_pow, hrs, one_mul]
    exact hcvar
  refine bernstein_rpow_moment_le hVflat_meas hVflat_bd hq2 ha_pos fun t ht => ?_
  have hbern := bernstein_avg_pi hN2_pos (fun _ => ν) X_term hX_meas
    (M0 := 4 * τ) (v := σ2) (by linarith [hτ_pos]) hσ (fun i => ae_of_all _ (hX_bd i)) hX_mean hX_var ht
  refine le_trans hbern (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  rw [neg_div, neg_div, neg_le_neg_iff]
  refine div_le_div_of_nonneg_left (sq_nonneg t)
    (add_pos (mul_pos (by norm_num) (div_pos hσ hN2_rpos))
      (mul_pos (div_pos (mul_pos (by norm_num) (mul_pos (by norm_num) hτ_pos))
        (mul_pos (by norm_num) hN2_rpos)) ht)) ?_
  have h4N : (n_k : ℝ) ≤ 4 * (N2 : ℝ) := by linarith only [hN4]
  have hterm1 : 2 * (σ2 / (N2 : ℝ)) ≤ 8 * a ^ 2 := by
    dsimp only [a]
    rw [Real.sq_sqrt (div_nonneg hσ.le hn_rpos.le),
      show 2 * (σ2 / (N2 : ℝ)) = 2 * σ2 / (N2 : ℝ) by ring,
      show 8 * (σ2 / (n_k : ℝ)) = 8 * σ2 / (n_k : ℝ) by ring,
      div_le_div_iff₀ hN2_rpos hn_rpos]
    calc 2 * σ2 * (n_k : ℝ) ≤ 2 * σ2 * (4 * (N2 : ℝ)) :=
          mul_le_mul_of_nonneg_left h4N (by linarith only [hσ])
      _ = 8 * σ2 * (N2 : ℝ) := by ring
  have hterm2 : (2 * (4 * τ) / (3 * (N2 : ℝ))) * t ≤ (32 * a / (3 * Real.sqrt q)) * t := by
    refine mul_le_mul_of_nonneg_right ?_ ht.le
    have hτa : τ = ((n_k : ℝ) / Real.sqrt q) * a := by
      dsimp only [τ, a]
      rw [Real.sqrt_div hn_rpos.le, Real.sqrt_div hσ.le]
      have hsqn_ne : Real.sqrt (n_k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_rpos).ne'
      have hsqq_ne : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
      field_simp; rw [Real.sq_sqrt hn_rpos.le]
    rw [hτa, div_le_div_iff₀ (mul_pos (by norm_num) hN2_rpos) (mul_pos (by norm_num) (Real.sqrt_pos.mpr hq_pos))]
    have h1 : 2 * (4 * ((n_k : ℝ) / Real.sqrt q * a)) * (3 * Real.sqrt q) = 24 * (n_k : ℝ) * a := by
      have hsqq_ne : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
      field_simp; ring
    rw [h1]
    calc 24 * (n_k : ℝ) * a ≤ 24 * (4 * (N2 : ℝ)) * a :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4N (by norm_num)) ha_pos.le
      _ = 32 * a * (3 * (N2 : ℝ)) := by ring
  linarith only [hterm1, hterm2]

-- Stage 2 fixed-pilot conditional bound on tail T
lemma stage2_fixed_pilot_bound {K J : ℕ} (hJ : 0 < J) {R δ q ε : ℝ}
    (hR : 0 < R) (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hq1 : 1 ≤ q) (hq2 : 2 < q) (hε : 0 < ε)
    {c : Fin J → ℝ} (hc : ∀ j, 0 < c j)
    {σ2 : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ2 k j)
    (T : Finset (Fin K)) (hT : T.Nonempty)
    (n n2 m2 : Fin K → ℕ)
    (P : ModelInstance σ2 R)
    (s0 : Fin K → ℝ) (hs0 : ∀ k ∈ T, s0 k ∈ Set.Icc 0 R)
    (hM_def : let hM := Nat.ceil (16 * Real.log (4 / δ)); let M := 2 * hM + 1;
      ∀ k ∈ T, 0 < n k ∧ 0 < m2 k ∧ M * m2 k ≤ n2 k ∧ (n k : ℝ) / 4 ≤ ((M * m2 k : ℕ) : ℝ)) :
    let hM := Nat.ceil (16 * Real.log (4 / δ))
    let M := 2 * hM + 1
    let τ : Fin K → ℝ := fun k => Real.sqrt (σ2 k (jStar hJ c σ2 k)) * Real.sqrt ((n k : ℝ) / q)
    let a : Fin K → ℝ := fun k => Real.sqrt (wVec hJ c σ2 k / (cStar hJ c σ2 k * (n k : ℝ)))
    let μ_clip : Fin K → ℝ := fun k => ∫ x, clip2 (s0 k) (τ k) x ∂(P.law k (jStar hJ c σ2 k))
    let Z_of : ((k : Fin K) → Fin (n2 k) → ℝ) → (Fin M → (Fin K → ℝ)) := fun X2 b k =>
      if hk : k ∈ T then
        (1 / (m2 k : ℝ)) * ∑ i : Fin (m2 k),
          clip2 (s0 k) (τ k) (X2 k ⟨b.1 * m2 k + i.1, by
            have hb := b.2; have hi := i.2
            have hle := (hM_def k hk).2.2.1
            have h1 : b.1 * m2 k + i.1 < M * m2 k := by nlinarith
            exact lt_of_lt_of_le h1 hle⟩)
      else 0
    let μ2 := Measure.pi (fun k : Fin K => Measure.pi (fun _ : Fin (n2 k) => P.law k (jStar hJ c σ2 k)))
    (μ2 {X2 | 32 * Real.sqrt (M : ℝ) * lpNormOn .infty T a +
        2240 * Real.sqrt q * lpNormOn (.finite q hq1) T a + ε <
        lpNormOn (.finite q hq1) T (lmEst q hq1 T R ε hM (Z_of X2) - μ_clip)}).toReal ≤ δ / 4 := by
  intro hM M τ a μ_clip Z_of μ2
  have hM_pos : 0 < M := by simp [M]
  have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hq_pos : 0 < q := by linarith
  have hδ4_pos : 0 < δ / 4 := by linarith
  have hδ4_le : δ / 4 ≤ 1 / 4 := by linarith
  have h1_div_δ4 : 1 / (δ / 4) = 4 / δ := by field_simp
  have ha_eq : ∀ k ∈ T, a k = Real.sqrt (σ2 k (jStar hJ c σ2 k) / (n k : ℝ)) := by
    intro k _
    dsimp only [a]
    rw [← cStar_mul_sigma2_eq_wVec hJ c σ2 k]
    have hcne : cStar hJ c σ2 k ≠ 0 := (cStar_pos hJ hc σ2 k).ne'
    congr 1; field_simp
  have hτ_pos : ∀ k ∈ T, 0 < τ k := fun k hk =>
    mul_pos (Real.sqrt_pos.mpr (hσ k _))
      (Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr (hM_def k hk).1) hq_pos))
  have ha_pos : ∀ k ∈ T, 0 < a k := fun k hk => by
    rw [ha_eq k hk]
    exact Real.sqrt_pos.mpr (div_pos (hσ k _) (Nat.cast_pos.mpr (hM_def k hk).1))
  -- Build clipped block-mean distributions ν_k
  let toBlocksK : (k : Fin K) → (Fin (n2 k) → ℝ) → (Fin M → ℝ) := fun k x b =>
    if hk : k ∈ T then
      (1 / (m2 k : ℝ)) * ∑ i : Fin (m2 k),
        clip2 (s0 k) (τ k) (x ⟨b.1 * m2 k + i.1, by
          have hb := b.2; have hi := i.2
          have hle := (hM_def k hk).2.2.1
          have h1 : b.1 * m2 k + i.1 < M * m2 k := by nlinarith
          exact lt_of_lt_of_le h1 hle⟩)
    else 0
  let toBlocks : ((k : Fin K) → Fin (n2 k) → ℝ) → (Fin K → Fin M → ℝ) :=
    fun X2 k => toBlocksK k (X2 k)
  let blockAvg : (k : Fin K) → (Fin (m2 k) → ℝ) → ℝ :=
    fun k z => (1 / (m2 k : ℝ)) * ∑ i : Fin (m2 k), clip2 (s0 k) (τ k) (z i)
  let ν_k : Fin K → Measure ℝ := fun k =>
    if k ∈ T then (Measure.pi (fun _ : Fin (m2 k) => P.law k (jStar hJ c σ2 k))).map (blockAvg k)
    else Measure.dirac 0
  have hclip_meas : ∀ k, Measurable (fun x : ℝ => clip2 (s0 k) (τ k) x) := fun k =>
    (measurable_clip2 (τ k)).comp (measurable_const.prodMk measurable_id)
  have hbm_meas : ∀ k, Measurable (blockAvg k) := fun k =>
    measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ =>
      (hclip_meas k).comp (measurable_pi_apply i))
  haveI : ∀ k, IsProbabilityMeasure (ν_k k) := fun k => by
    dsimp only [ν_k]; split_ifs
    · exact Measure.isProbabilityMeasure_map (hbm_meas k).aemeasurable
    · infer_instance
  have htoBlocksK_meas : ∀ k, Measurable (toBlocksK k) := fun k => by
    refine measurable_pi_lambda _ fun b => ?_
    dsimp only [toBlocksK]
    split_ifs with hk
    · exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ =>
        (hclip_meas k).comp (measurable_pi_apply _))
    · exact measurable_const
  have htoBlocks_meas : Measurable toBlocks :=
    measurable_pi_lambda _ fun k => (htoBlocksK_meas k).comp (measurable_pi_apply k)
  have hZ_meas : Measurable Z_of :=
    measurable_pi_lambda _ fun b => measurable_pi_lambda _ fun k =>
      (measurable_pi_apply b).comp ((measurable_pi_apply k).comp htoBlocks_meas)
  set νM := Measure.pi (fun _ : Fin M => Measure.pi ν_k)
  have hpush_Z : μ2.map Z_of = νM := by
    have h1 : μ2.map toBlocks = Measure.pi (fun k : Fin K => Measure.pi (fun _ : Fin M => ν_k k)) := by
      have hmp_k : ∀ k : Fin K,
          (Measure.pi (fun _ : Fin (n2 k) => P.law k (jStar hJ c σ2 k))).map (toBlocksK k) =
          Measure.pi (fun _ : Fin M => ν_k k) := by
        intro k
        by_cases hk : k ∈ T
        · have hfn : toBlocksK k = fun x b => (1 / (m2 k : ℝ)) * ∑ i : Fin (m2 k),
              clip2 (s0 k) (τ k) (x ⟨b.1 * m2 k + i.1, by
                have hb := b.2; have hi := i.2
                have hle := (hM_def k hk).2.2.1
                have h1 : b.1 * m2 k + i.1 < M * m2 k :=
                calc b.1 * m2 k + i.1 < b.1 * m2 k + m2 k := Nat.add_lt_add_left hi _
                  _ = (b.1 + 1) * m2 k := by rw [Nat.add_mul, one_mul]
                  _ ≤ M * m2 k := Nat.mul_le_mul_right _ hb
                exact lt_of_lt_of_le h1 hle⟩) := by
            ext x b; simp [toBlocksK, hk]
          rw [hfn]
          have hbm := measurePreserving_pi_blockMap (n := n2 k) (M := M) (g := m2 k)
            (hM_def k hk).2.2.1 (P.law k (jStar hJ c σ2 k)) (fun x => clip2 (s0 k) (τ k) x) (hclip_meas k)
          simpa [ν_k, hk, blockAvg] using hbm
        · have hfn : toBlocksK k = fun _ _ => (0 : ℝ) := by ext x b; simp [toBlocksK, hk]
          rw [hfn, Measure.map_const, measure_univ, one_smul]
          symm
          refine Measure.pi_eq fun s hs => ?_
          rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
          by_cases h0 : (fun _ : Fin M => (0 : ℝ)) ∈ Set.univ.pi s
          · rw [Set.indicator_of_mem h0]
            have hmem : ∀ b : Fin M, (0 : ℝ) ∈ s b := fun b => h0 b (Set.mem_univ b)
            simp [ν_k, hk, Measure.dirac_apply_of_mem (hmem _)]
          · rw [Set.indicator_of_notMem h0]
            have hex : ∃ b : Fin M, (0 : ℝ) ∉ s b := by
              by_contra hall; push_neg at hall; exact h0 fun b _ => hall b
            obtain ⟨b0, hb0⟩ := hex
            refine (Finset.prod_eq_zero (Finset.mem_univ b0) ?_).symm
            simp [ν_k, hk, Measure.dirac_apply' _ (hs b0), hb0]
      have hpi := Measure.pi_map_pi
        (μ := fun k : Fin K => Measure.pi (fun _ : Fin (n2 k) => P.law k (jStar hJ c σ2 k)))
        (f := toBlocksK) (fun k => (htoBlocksK_meas k).aemeasurable)
      change (Measure.pi (fun k : Fin K => Measure.pi (fun _ : Fin (n2 k) => P.law k (jStar hJ c σ2 k)))).map
        (fun X2 k => toBlocksK k (X2 k)) = _
      rw [hpi]
      congr 1; funext k; exact hmp_k k
    have hcomp : Z_of = (fun (f : Fin K → Fin M → ℝ) (b : Fin M) (k : Fin K) => f k b) ∘ toBlocks := by
      ext X2 b k; rfl
    have hflip_meas : Measurable (fun (f : Fin K → Fin M → ℝ) (b : Fin M) (k : Fin K) => f k b) :=
      measurable_pi_lambda _ fun b => measurable_pi_lambda _ fun k =>
        (measurable_pi_apply b).comp (measurable_pi_apply k)
    rw [hcomp, ← Measure.map_map hflip_meas htoBlocks_meas, h1]
    exact measurePreserving_pi_flip (fun k _ => ν_k k)
  -- Properties of ν_k for k ∈ T
  let v : Fin K → ℝ := fun k => 2 * Real.sqrt (M : ℝ) * a k
  have hν_props : ∀ k ∈ T,
      (∀ᵐ x ∂(ν_k k), x ∈ Set.Icc 0 R) ∧
      (∫ x, x ∂(ν_k k) = μ_clip k) ∧
      (∫ x, (x - μ_clip k) ^ 2 ∂(ν_k k) ≤ (v k) ^ 2) := by
    intro k hk
    obtain ⟨hcsupp, _, _, hcvar, _⟩ := clip2_stats (hs0 k hk) (hτ_pos k hk)
      (P.support_Icc k (jStar hJ c σ2 k)) (P.mean_eq k (jStar hJ c σ2 k)) (P.var_eq k (jStar hJ c σ2 k))
    let νc := (P.law k (jStar hJ c σ2 k)).map (fun x => clip2 (s0 k) (τ k) x)
    haveI : IsProbabilityMeasure νc := Measure.isProbabilityMeasure_map (hclip_meas k).aemeasurable
    have hνc_supp : ∀ᵐ y ∂νc, y ∈ Set.Icc 0 R :=
      (ae_map_iff (hclip_meas k).aemeasurable measurableSet_Icc).mpr hcsupp
    have hνc_mean : ∫ y, y ∂νc = μ_clip k := by
      dsimp only [νc, μ_clip]
      exact integral_map (hclip_meas k).aemeasurable (f := fun x : ℝ => x) aestronglyMeasurable_id
    set σc := ∫ y, (y - μ_clip k) ^ 2 ∂νc
    have hσc_le : σc ≤ σ2 k (jStar hJ c σ2 k) := by
      dsimp only [σc, νc]
      rw [integral_map (hclip_meas k).aemeasurable (f := fun x : ℝ => (x - μ_clip k) ^ 2)
        ((measurable_id.sub measurable_const).pow_const 2).aestronglyMeasurable]
      exact hcvar
    obtain ⟨hbm_supp, hbm_mean, hbm_var⟩ := blockMean_mean_var (hM_def k hk).2.1 hνc_supp hνc_mean rfl
    have hνk_eq : ν_k k = (Measure.pi (fun _ : Fin (m2 k) => νc)).map
        (fun z => (1 / (m2 k : ℝ)) * ∑ i : Fin (m2 k), z i) := by
      dsimp only [ν_k]
      rw [if_pos hk]
      have hcomp : blockAvg k = (fun z : Fin (m2 k) → ℝ => (1 / (m2 k : ℝ)) * ∑ i : Fin (m2 k), z i) ∘
          (fun z i => clip2 (s0 k) (τ k) (z i)) := rfl
      have havg_m : Measurable (fun z : Fin (m2 k) → ℝ => (1 / (m2 k : ℝ)) * ∑ i : Fin (m2 k), z i) :=
        measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i)
      have hcl_m : Measurable (fun (z : Fin (m2 k) → ℝ) (i : Fin (m2 k)) => clip2 (s0 k) (τ k) (z i)) :=
        measurable_pi_lambda _ fun i => (hclip_meas k).comp (measurable_pi_apply i)
      rw [hcomp, ← Measure.map_map havg_m hcl_m]
      congr 1
      exact Measure.pi_map_pi (μ := fun _ : Fin (m2 k) => P.law k (jStar hJ c σ2 k))
        (f := fun _ => fun x => clip2 (s0 k) (τ k) x) (fun _ => (hclip_meas k).aemeasurable)
    have havg_m : Measurable (fun z : Fin (m2 k) → ℝ => (1 / (m2 k : ℝ)) * ∑ i : Fin (m2 k), z i) :=
      measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i)
    refine ⟨?_, ?_, ?_⟩
    · rw [hνk_eq]; exact (ae_map_iff havg_m.aemeasurable measurableSet_Icc).mpr hbm_supp
    · rw [hνk_eq, integral_map havg_m.aemeasurable (f := fun x : ℝ => x) aestronglyMeasurable_id]; exact hbm_mean
    · rw [hνk_eq, integral_map havg_m.aemeasurable (f := fun x : ℝ => (x - μ_clip k) ^ 2)
        ((measurable_id.sub measurable_const).pow_const 2).aestronglyMeasurable, hbm_var]
      have hv_ge : σ2 k (jStar hJ c σ2 k) / (m2 k : ℝ) ≤ (v k) ^ 2 := by
        dsimp only [v]
        rw [ha_eq k hk, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg M),
          Real.sq_sqrt (div_nonneg (hσ k _).le (Nat.cast_nonneg _))]
        have hN4 : (n k : ℝ) / 4 ≤ ((M * m2 k : ℕ) : ℝ) := (hM_def k hk).2.2.2
        rw [Nat.cast_mul] at hN4
        have hN4' : (n k : ℝ) ≤ 4 * ((M : ℝ) * (m2 k : ℝ)) := by linarith only [hN4]
        have hm2_pos : (0 : ℝ) < (m2 k : ℝ) := Nat.cast_pos.mpr (hM_def k hk).2.1
        have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (hM_def k hk).1
        rw [show (2 : ℝ) ^ 2 * (M : ℝ) * (σ2 k (jStar hJ c σ2 k) / (n k : ℝ)) =
            4 * (M : ℝ) * σ2 k (jStar hJ c σ2 k) / (n k : ℝ) by ring,
          div_le_div_iff₀ hm2_pos hn_pos]
        calc σ2 k (jStar hJ c σ2 k) * (n k : ℝ)
            ≤ σ2 k (jStar hJ c σ2 k) * (4 * ((M : ℝ) * (m2 k : ℝ))) :=
              mul_le_mul_of_nonneg_left hN4' (hσ k _).le
          _ = 4 * (M : ℝ) * σ2 k (jStar hJ c σ2 k) * (m2 k : ℝ) := by ring
      exact le_trans (div_le_div_of_nonneg_right hσc_le (Nat.cast_nonneg _)) hv_ge
  -- Rademacher expectation bound for 2 < q using Bernstein + Lemma U3
  have hrad_le : ((2 : ℝ) ^ M)⁻¹ * ∑ signVec : Fin M → Bool,
      ∫ Z, lpNormOn (.finite q hq1) T
        (fun k => (1 / (M : ℝ)) * ∑ b : Fin M, rsign (signVec b) * (Z b k - μ_clip k)) ∂νM ≤
      35 * Real.sqrt q * lpNormOn (.finite q hq1) T a := by
    have hterm_rad : ∀ signVec : Fin M → Bool,
        ∫ Z, lpNormOn (.finite q hq1) T
          (fun k => (1 / (M : ℝ)) * ∑ b : Fin M, rsign (signVec b) * (Z b k - μ_clip k)) ∂νM ≤
        35 * Real.sqrt q * lpNormOn (.finite q hq1) T a := by
      intro signVec
      let V : Fin K → (Fin M → (Fin K → ℝ)) → ℝ :=
        fun k Z => (1 / (M : ℝ)) * ∑ b : Fin M, rsign (signVec b) * (Z b k - μ_clip k)
      have hV_meas : ∀ k, Measurable (V k) := fun k =>
        measurable_const.mul (Finset.measurable_sum Finset.univ fun b _ =>
          measurable_const.mul (((measurable_pi_apply k).comp (measurable_pi_apply b)).sub measurable_const))
      have hV_bd : ∀ k ∈ T, ∀ᵐ Z : Fin M → (Fin K → ℝ) ∂νM, |V k Z| ≤ R := by
        intro k hk
        have hμk := (clip2_stats (hs0 k hk) (hτ_pos k hk)
          (P.support_Icc k (jStar hJ c σ2 k)) (P.mean_eq k (jStar hJ c σ2 k)) (P.var_eq k (jStar hJ c σ2 k))).2.1
        have hae_b : ∀ᵐ Z : Fin M → (Fin K → ℝ) ∂νM, ∀ b : Fin M, Z b k ∈ Set.Icc 0 R := by
          rw [ae_all_iff]; intro b
          exact Measure.tendsto_eval_ae_ae (μ := fun _ : Fin M => Measure.pi ν_k) (i := b)
            (Measure.tendsto_eval_ae_ae (μ := ν_k) (i := k) (hν_props k hk).1)
        filter_upwards [hae_b] with Z hZ
        dsimp only [V]
        rw [abs_mul, abs_of_pos (one_div_pos.mpr hM_rpos)]
        refine le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)) ?_
        calc (1 / (M : ℝ)) * ∑ b : Fin M, |rsign (signVec b) * (Z b k - μ_clip k)|
            ≤ (1 / (M : ℝ)) * ∑ _b : Fin M, R := by
              refine mul_le_mul_of_nonneg_left (sum_le_sum fun b _ => ?_) (by positivity)
              have hrs : |rsign (signVec b)| = 1 := by cases signVec b <;> simp [rsign]
              rw [abs_mul, hrs, one_mul]
              exact abs_le.mpr ⟨by linarith [(hZ b).1, hμk.2], by linarith [(hZ b).2, hμk.1]⟩
          _ = R := by simp [Finset.sum_const, nsmul_eq_mul, hM_rpos.ne']
      have hcoord_q : ∀ k ∈ T, (∫ Z, |V k Z| ^ q ∂νM) ^ (1 / q) ≤ 35 * Real.sqrt q * a k := by
        intro k hk
        let projK : (Fin M → (Fin K → ℝ)) → (Fin M → ℝ) := fun Z b => Z b k
        have hprojK_meas : Measurable projK :=
          measurable_pi_lambda _ fun b => (measurable_pi_apply k).comp (measurable_pi_apply b)
        have hprojK_mp : νM.map projK = Measure.pi (fun _ : Fin M => ν_k k) := by
          have hpi := Measure.pi_map_pi (μ := fun _ : Fin M => Measure.pi ν_k)
            (f := fun _ : Fin M => Function.eval k) (fun _ => (measurable_pi_apply k).aemeasurable)
          change (Measure.pi (fun _ : Fin M => Measure.pi ν_k)).map (fun Z b => Z b k) = _
          rw [hpi]
          congr 1; funext b
          exact (MeasureTheory.measurePreserving_eval ν_k k).map_eq
        let gM : (Fin M → ℝ) → ℝ := fun y => |(1 / (M : ℝ)) * ∑ b : Fin M, rsign (signVec b) * (y b - μ_clip k)| ^ q
        have hgM_meas : Measurable gM :=
          (continuous_abs.measurable.comp (measurable_const.mul (Finset.measurable_sum Finset.univ fun b _ =>
            measurable_const.mul ((measurable_pi_apply b).sub measurable_const)))).pow_const q
        have hint_eq : ∫ Z, |V k Z| ^ q ∂νM = ∫ y, gM y ∂(Measure.pi (fun _ : Fin M => ν_k k)) := by
          rw [← hprojK_mp, integral_map hprojK_meas.aemeasurable hgM_meas.aestronglyMeasurable]
        rw [hint_eq, ha_eq k hk]
        have hνk_def : ν_k k = (Measure.pi (fun _ : Fin (m2 k) => P.law k (jStar hJ c σ2 k))).map (blockAvg k) := by
          simp [ν_k, hk]
        rw [hνk_def]
        exact stage2_coord_bernstein_moment hM_pos (hM_def k hk).2.1 (hM_def k hk).1 (hM_def k hk).2.2.2
          (hs0 k hk) (hσ k _) hq2 (P.support_Icc k (jStar hJ c σ2 k))
          (P.mean_eq k (jStar hJ c σ2 k)) (P.var_eq k (jStar hJ c σ2 k)) signVec
      -- Combine coordinates via Jensen
      have hsum_bd : ∀ᵐ Z : Fin M → (Fin K → ℝ) ∂νM, ∑ k ∈ T, |V k Z| ^ q ≤ (T.card : ℝ) * R ^ q := by
        filter_upwards [ae_forall_finset T hV_bd] with Z hZ
        calc ∑ k ∈ T, |V k Z| ^ q ≤ ∑ _k ∈ T, R ^ q :=
              sum_le_sum fun k hk => rpow_le_rpow (abs_nonneg _) (hZ k hk) hq_pos.le
          _ = (T.card : ℝ) * R ^ q := by simp [Finset.sum_const, nsmul_eq_mul]
      have hJ1 := integral_rpow_inv_le (μ := νM) (f := fun Z => ∑ k ∈ T, |V k Z| ^ q)
        (Finset.measurable_sum T fun k _ => (continuous_abs.measurable.comp (hV_meas k)).pow_const q)
        (fun Z => sum_nonneg fun k _ => rpow_nonneg (abs_nonneg _) _) hsum_bd hq1
      have hint_k : ∀ k ∈ T, Integrable (fun Z => |V k Z| ^ q) νM := fun k hk =>
        Integrable.of_bound ((continuous_abs.measurable.comp (hV_meas k)).pow_const q).aestronglyMeasurable
          (R ^ q) (by
            filter_upwards [hV_bd k hk] with Z hZ
            rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
            exact rpow_le_rpow (abs_nonneg _) hZ hq_pos.le)
      have hcoord_pow : ∀ k ∈ T, ∫ Z, |V k Z| ^ q ∂νM ≤ (35 * Real.sqrt q) ^ q * |a k| ^ q := by
        intro k hk
        have hnn : 0 ≤ ∫ Z, |V k Z| ^ q ∂νM := integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) _
        calc ∫ Z, |V k Z| ^ q ∂νM = ((∫ Z, |V k Z| ^ q ∂νM) ^ (1 / q)) ^ q := by
              rw [← rpow_mul hnn, one_div_mul_cancel hq_pos.ne', rpow_one]
          _ ≤ (35 * Real.sqrt q * a k) ^ q :=
              rpow_le_rpow (rpow_nonneg hnn _) (hcoord_q k hk) hq_pos.le
          _ = (35 * Real.sqrt q) ^ q * |a k| ^ q := by
              rw [mul_rpow (by positivity) (ha_pos k hk).le, abs_of_pos (ha_pos k hk)]
      dsimp only [lpNormOn]
      calc ∫ Z, (∑ k ∈ T, |V k Z| ^ q) ^ (1 / q) ∂νM
          ≤ (∫ Z, ∑ k ∈ T, |V k Z| ^ q ∂νM) ^ (1 / q) := hJ1
        _ = (∑ k ∈ T, ∫ Z, |V k Z| ^ q ∂νM) ^ (1 / q) := by
            rw [integral_finset_sum T hint_k]
        _ ≤ (∑ k ∈ T, (35 * Real.sqrt q) ^ q * |a k| ^ q) ^ (1 / q) :=
            rpow_le_rpow (sum_nonneg fun _ _ => integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) _)
              (sum_le_sum hcoord_pow) (by positivity)
        _ = ((35 * Real.sqrt q) ^ q * ∑ k ∈ T, |a k| ^ q) ^ (1 / q) := by rw [← Finset.mul_sum]
        _ = 35 * Real.sqrt q * (∑ k ∈ T, |a k| ^ q) ^ (1 / q) := by
            rw [mul_rpow (by positivity) (sum_nonneg fun _ _ => rpow_nonneg (abs_nonneg _) _),
              ← rpow_mul (by positivity), mul_one_div_cancel hq_pos.ne', rpow_one]
    calc ((2 : ℝ) ^ M)⁻¹ * ∑ signVec : Fin M → Bool,
          ∫ Z, lpNormOn (.finite q hq1) T
            (fun k => (1 / (M : ℝ)) * ∑ b : Fin M, rsign (signVec b) * (Z b k - μ_clip k)) ∂νM
        ≤ ((2 : ℝ) ^ M)⁻¹ * ∑ _signVec : Fin M → Bool, 35 * Real.sqrt q * lpNormOn (.finite q hq1) T a :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun signVec _ => hterm_rad signVec) (by positivity)
      _ = 35 * Real.sqrt q * lpNormOn (.finite q hq1) T a := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
            Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  -- Apply Lemma U2 with δ' = δ / 4
  have hrad_le' : ((2 : ℝ) ^ (2 * Nat.ceil (16 * Real.log (1 / (δ / 4))) + 1))⁻¹ *
      ∑ signVec : Fin (2 * Nat.ceil (16 * Real.log (1 / (δ / 4))) + 1) → Bool,
        ∫ Z, lpNormOn (.finite q hq1) T
          (fun k => (1 / ((2 * Nat.ceil (16 * Real.log (1 / (δ / 4))) + 1 : ℕ) : ℝ)) *
            ∑ b : Fin (2 * Nat.ceil (16 * Real.log (1 / (δ / 4))) + 1),
              rsign (signVec b) * (Z b k - μ_clip k))
          ∂Measure.pi (fun _ : Fin (2 * Nat.ceil (16 * Real.log (1 / (δ / 4))) + 1) => Measure.pi ν_k) ≤
      35 * Real.sqrt q * lpNormOn (.finite q hq1) T a := by
    rw [h1_div_δ4]
    exact hrad_le
  have hU2 := lemma_U2_of_rad_le hT hq1 hR hδ4_pos hδ4_le hε ν_k
    (fun k hk => (hν_props k hk).1) (fun k hk => (hν_props k hk).2.1) (fun k hk => (hν_props k hk).2.2)
    hrad_le'
  have hwv_eq : weakVarExp (.finite q hq1) = .infty := by
    dsimp only [weakVarExp]; rw [dif_neg (not_lt.mpr hq2.le)]
  have hv_norm : lpNormOn (weakVarExp (.finite q hq1)) T v = 2 * Real.sqrt (M : ℝ) * lpNormOn .infty T a := by
    rw [hwv_eq]
    dsimp only [v]
    rw [lpNormOn_smul, abs_of_nonneg (by positivity)]
  have hrad_eq : 16 * lpNormOn (weakVarExp (.finite q hq1)) T v +
      64 * (35 * Real.sqrt q * lpNormOn (.finite q hq1) T a) + ε =
      32 * Real.sqrt (M : ℝ) * lpNormOn .infty T a +
      2240 * Real.sqrt q * lpNormOn (.finite q hq1) T a + ε := by
    rw [hv_norm]; ring
  have hmeas_set : MeasurableSet {Z : Fin M → (Fin K → ℝ) |
      32 * Real.sqrt (M : ℝ) * lpNormOn .infty T a +
        2240 * Real.sqrt q * lpNormOn (.finite q hq1) T a + ε <
        lpNormOn (.finite q hq1) T (lmEst q hq1 T R ε hM Z - μ_clip)} :=
    measurableSet_lt measurable_const
      ((continuous_lpNormOn (.finite q hq1) T).measurable.comp
        ((measurable_lmEst q hq1 T R ε hM).sub measurable_const))
  have heq_prob : μ2 {X2 | 32 * Real.sqrt (M : ℝ) * lpNormOn .infty T a +
        2240 * Real.sqrt q * lpNormOn (.finite q hq1) T a + ε <
        lpNormOn (.finite q hq1) T (lmEst q hq1 T R ε hM (Z_of X2) - μ_clip)} =
      νM {Z | 32 * Real.sqrt (M : ℝ) * lpNormOn .infty T a +
        2240 * Real.sqrt q * lpNormOn (.finite q hq1) T a + ε <
        lpNormOn (.finite q hq1) T (lmEst q hq1 T R ε hM Z - μ_clip)} := by
    rw [← hpush_Z, Measure.map_apply hZ_meas hmeas_set]
    rfl
  rw [heq_prob]
  dsimp only [νM, M, hM]
  dsimp only [M, hM] at hrad_eq
  rw [← h1_div_δ4] at hrad_eq ⊢
  simpa only [hrad_eq] using hU2

-- Head norm comparison for 2 < q
lemma E_head_inf_le_E_func_gt2 {K : ℕ} {q : ℝ} (hq1 : 1 ≤ q) (hq2 : 2 < q) {w : Fin K → ℝ} (hw : ∀ k, 0 < w k)
    (perm : Equiv.Perm (Fin K)) (m : ℕ) (hm_exp : (m : ℝ) ≤ Real.exp q) :
    E_head_inf w perm m ≤ Real.sqrt (3 / 2) * E_func (.finite q hq1) w perm := by
  have hqpos : 0 < q := by linarith
  have hlog_le : ∀ i ∈ headIdx (K := K) m,
      Real.log (Real.exp 1 * ((i.1 : ℝ) + 1)) ≤ (3 / 2) * lam (.finite q hq1) i.1 := by
    intro i hi
    have hi_lt : i.1 < m := (Finset.mem_filter.mp hi).2
    have hi1_le : (i.1 : ℝ) + 1 ≤ Real.exp q := by
      have : ((i.1 + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hi_lt
      push_cast at this; linarith
    have hlog1 : Real.log (Real.exp 1 * ((i.1 : ℝ) + 1)) ≤ 1 + q := by
      rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
      have h2 : Real.log ((i.1 : ℝ) + 1) ≤ q := by
        calc Real.log ((i.1 : ℝ) + 1) ≤ Real.log (Real.exp q) := Real.log_le_log (by positivity) hi1_le
          _ = q := Real.log_exp q
      linarith
    dsimp only [lam]
    rcases le_total q (Real.log (Real.exp 1 * ((i.1 : ℝ) + 1))) with hle | hge
    · rw [min_eq_left hle]; linarith
    · rw [min_eq_right hge]
      linarith [one_le_log_exp_mul_succ i.1]
  have hα0 : 0 < q / (q + 2) := by positivity
  have hα1 : q / (q + 2) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hsum_le : ∑ i ∈ headIdx (K := K) m, w (perm i) * Real.log (Real.exp 1 * ((i.1 : ℝ) + 1)) ≤
      (3 / 2) * (∑ i : Fin K, (w (perm i) * lam (.finite q hq1) i.1) ^ (q / (q + 2))) ^ ((q + 2) / q) := by
    calc ∑ i ∈ headIdx (K := K) m, w (perm i) * Real.log (Real.exp 1 * ((i.1 : ℝ) + 1))
        ≤ ∑ i ∈ headIdx (K := K) m, (3 / 2) * (w (perm i) * lam (.finite q hq1) i.1) :=
          sum_le_sum fun i hi => by
            have := mul_le_mul_of_nonneg_left (hlog_le i hi) (hw (perm i)).le
            linarith
      _ = (3 / 2) * ∑ i ∈ headIdx (K := K) m, w (perm i) * lam (.finite q hq1) i.1 := by
          rw [← Finset.mul_sum]
      _ ≤ (3 / 2) * (∑ i ∈ headIdx (K := K) m, (w (perm i) * lam (.finite q hq1) i.1) ^ (q / (q + 2))) ^
            (1 / (q / (q + 2))) :=
          mul_le_mul_of_nonneg_left (sum_le_rpow_sum_rpow_of_le_one (headIdx m)
            (fun i _ => mul_nonneg (hw _).le (le_trans zero_le_one (one_le_lam _ _))) hα0 hα1) (by norm_num)
      _ ≤ (3 / 2) * (∑ i : Fin K, (w (perm i) * lam (.finite q hq1) i.1) ^ (q / (q + 2))) ^ ((q + 2) / q) := by
          rw [one_div_div]
          refine mul_le_mul_of_nonneg_left (rpow_le_rpow
            (sum_nonneg fun _ _ => rpow_nonneg (mul_nonneg (hw _).le (le_trans zero_le_one (one_le_lam _ _))) _)
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
              rpow_nonneg (mul_nonneg (hw _).le (le_trans zero_le_one (one_le_lam _ _))) _) (by positivity))
            (by norm_num)
  dsimp only [E_head_inf, E_func]
  calc Real.sqrt (∑ i ∈ headIdx (K := K) m, w (perm i) * Real.log (Real.exp 1 * ((i.1 : ℝ) + 1)))
      ≤ Real.sqrt ((3 / 2) * (∑ i : Fin K, (w (perm i) * lam (.finite q hq1) i.1) ^ (q / (q + 2))) ^ ((q + 2) / q)) :=
        Real.sqrt_le_sqrt hsum_le
    _ = Real.sqrt (3 / 2) *
        Real.sqrt ((∑ i : Fin K, (w (perm i) * lam (.finite q hq1) i.1) ^ (q / (q + 2))) ^ ((q + 2) / q)) :=
        Real.sqrt_mul (by norm_num) _
    _ = Real.sqrt (3 / 2) *
        (∑ i : Fin K, (w (perm i) * lam (.finite q hq1) i.1) ^ (q / (q + 2))) ^ ((q + 2) / (2 * q)) := by
        congr 1
        rw [Real.sqrt_eq_rpow, ← rpow_mul (sum_nonneg fun _ _ =>
          rpow_nonneg (mul_nonneg (hw _).le (le_trans zero_le_one (one_le_lam _ _))) _)]
        congr 1; ring

lemma upper_bound_gt2_no_tail {K J : ℕ} (hK : 0 < K) (hJ : 0 < J)
    {R B δ q : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hq1 : 1 ≤ q) (hq2 : 2 < q)
    {c : Fin J → ℝ} (hc : ∀ j, 0 < c j)
    {σ2 : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ2 k j)
    (perm : Equiv.Perm (Fin K))
    (hB : LargeBudget hJ (.finite q hq1) δ B c σ2 perm)
    (hT_empty : tailIdx (K := K) (min K (Nat.floor (Real.exp q))) = ∅) :
    Q_minimax hJ R B c σ2 (.finite q hq1) δ ≤
      5600 * Psi (.finite q hq1) δ B (wVec hJ c σ2) perm := by
  classical
  have hBpos : 0 < B := largeBudget_pos hK hJ hδ0 hδ4 hc σ2 (.finite q hq1) perm hB
  have hqpos : 0 < q := by linarith
  have hlog_pos : 0 < Real.log (1 / δ) := log_inv_delta_pos hδ0 hδ4
  set w := wVec hJ c σ2
  have hw_pos : ∀ k, 0 < w k := fun k => wVec_pos hJ hc hσ k
  let m := min K (Nat.floor (Real.exp q))
  have hexp_ge2 : (2 : ℝ) ≤ Real.exp q := by
    have h1 : Real.exp 1 ≤ Real.exp q := Real.exp_le_exp.mpr (by linarith)
    linarith [exp_one_gt]
  have hm_ge1 : 1 ≤ m := by
    refine le_min hK ?_
    exact Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr (by linarith)).ne'
  have hm_leK : m ≤ K := min_le_left _ _
  have hm_exp : (m : ℝ) ≤ Real.exp q :=
    le_trans (Nat.cast_le.mpr (min_le_right _ _)) (Nat.floor_le (Real.exp_pos q).le)
  have hm_rpow_le : (m : ℝ) ^ (1 / q) ≤ Real.exp 1 := by
    calc (m : ℝ) ^ (1 / q) ≤ (Real.exp q) ^ (1 / q) := rpow_le_rpow (Nat.cast_nonneg _) hm_exp (by positivity)
      _ = Real.exp (q * (1 / q)) := (Real.exp_mul q (1 / q)).symm
      _ = Real.exp 1 := by rw [mul_one_div_cancel hqpos.ne']
  have hC_eq : C_func (.finite q hq1) w = Real.sqrt (∑ k : Fin K, w k) := by
    dsimp only [C_func]; rw [if_neg (not_le.mpr hq2)]
  have hE_head := E_head_inf_le_E_func_gt2 hq1 hq2 hw_pos perm m hm_exp
  have hlog_head_le : ∀ i ∈ headIdx (K := K) m,
      Real.log (Real.exp 1 * ((i.1 : ℝ) + 1)) ≤ (3 / 2) * lam (.finite q hq1) i.1 := by
    intro i hi
    have hi_lt : i.1 < m := (Finset.mem_filter.mp hi).2
    have hi1_le : (i.1 : ℝ) + 1 ≤ Real.exp q := by
      have : ((i.1 + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hi_lt
      push_cast at this; linarith
    have hlog1 : Real.log (Real.exp 1 * ((i.1 : ℝ) + 1)) ≤ 1 + q := by
      rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
      have h2 : Real.log ((i.1 : ℝ) + 1) ≤ q :=
        (Real.log_le_log (by positivity) hi1_le).trans (by rw [Real.log_exp])
      linarith
    dsimp only [lam]
    rcases le_total q (Real.log (Real.exp 1 * ((i.1 : ℝ) + 1))) with hle | hge
    · rw [min_eq_left hle]; linarith
    · rw [min_eq_right hge]; linarith [one_le_log_exp_mul_succ i.1]
  have hm_eqK : m = K := by
    by_contra hne
    have hlt : m < K := lt_of_le_of_ne hm_leK hne
    have hmem : (⟨m, hlt⟩ : Fin K) ∈ tailIdx (K := K) m := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
    rw [hT_empty] at hmem; exact Finset.notMem_empty _ hmem
  have hhead_univ : headIdx (K := K) m = Finset.univ := by
    ext i; simp [headIdx, hm_eqK]
  set denom := ∑ r ∈ headIdx (K := K) m, (headBlockM r.1 δ : ℝ) * w (perm r)
  have hhead_ne : (headIdx (K := K) m).Nonempty := ⟨⟨0, lt_of_lt_of_le hm_ge1 hm_leK⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_ge1⟩⟩
  have hdenom_pos : 0 < denom := by
    refine sum_pos (fun i _ => mul_pos ?_ (hw_pos _)) hhead_ne
    simp only [headBlockM]; positivity
  let b_of : Fin K → ℝ := fun i => (B / 2) * ((headBlockM i.1 δ : ℝ) * w (perm i) / denom)
  let g_of : Fin K → ℕ := fun i => 1 + Nat.floor (b_of i / ((headBlockM i.1 δ : ℝ) * cStar hJ c σ2 (perm i)))
  let n : Fin K → ℕ := fun k => headBlockM (perm.symm k).1 δ * g_of (perm.symm k)
  have hcost : ∑ k : Fin K, cStar hJ c σ2 k * (n k : ℝ) ≤ B := by
    have hrew : ∑ k : Fin K, cStar hJ c σ2 k * (n k : ℝ) =
        ∑ i : Fin K, cStar hJ c σ2 (perm i) * ((headBlockM i.1 δ : ℝ) * (g_of i : ℝ)) := by
      refine Fintype.sum_equiv perm.symm _ _ fun k => by simp [n]
    rw [hrew]
    have hterm : ∀ i : Fin K, cStar hJ c σ2 (perm i) * ((headBlockM i.1 δ : ℝ) * (g_of i : ℝ)) ≤
        cStar hJ c σ2 (perm i) * (headBlockM i.1 δ : ℝ) + b_of i := by
      intro i
      have hMpos : (0 : ℝ) < (headBlockM i.1 δ : ℝ) := by simp [headBlockM]; positivity
      have hcpos : 0 < cStar hJ c σ2 (perm i) := cStar_pos hJ hc σ2 _
      have hb_nn : 0 ≤ b_of i :=
        mul_nonneg (by positivity) (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hw_pos _).le) hdenom_pos.le)
      have hfl : (g_of i : ℝ) ≤ 1 + b_of i / ((headBlockM i.1 δ : ℝ) * cStar hJ c σ2 (perm i)) := by
        dsimp only [g_of]; push_cast
        linarith [Nat.floor_le (div_nonneg hb_nn (mul_pos hMpos hcpos).le)]
      have h1 := mul_le_mul_of_nonneg_left hfl (mul_pos hcpos hMpos).le
      have hlhs : cStar hJ c σ2 (perm i) * ((headBlockM i.1 δ : ℝ) * (g_of i : ℝ)) =
          (cStar hJ c σ2 (perm i) * (headBlockM i.1 δ : ℝ)) * (g_of i : ℝ) := by ring
      have hrhs : (cStar hJ c σ2 (perm i) * (headBlockM i.1 δ : ℝ)) *
          (1 + b_of i / ((headBlockM i.1 δ : ℝ) * cStar hJ c σ2 (perm i))) =
          cStar hJ c σ2 (perm i) * (headBlockM i.1 δ : ℝ) + b_of i := by field_simp
      linarith only [h1, hlhs, hrhs]
    have hsum_b : ∑ i : Fin K, b_of i = B / 2 := by
      dsimp only [b_of]; rw [← Finset.mul_sum, ← Finset.sum_div, ← hhead_univ]
      change (B / 2) * (denom / denom) = B / 2; rw [div_self hdenom_pos.ne', mul_one]
    have hbase : ∑ i : Fin K, cStar hJ c σ2 (perm i) * (headBlockM i.1 δ : ℝ) ≤ B / 2 := by
      have h1 : ∑ i : Fin K, cStar hJ c σ2 (perm i) * (headBlockM i.1 δ : ℝ) ≤
          24 * ∑ i : Fin K, cStar hJ c σ2 (perm i) * (lam (.finite q hq1) i.1 + Real.log (1 / δ)) := by
        rw [Finset.mul_sum]
        refine sum_le_sum fun i _ => ?_
        have hMle := headBlockM_le (idx := i.1) hδ0 hδ4 (by linarith : δ / 2 ≤ δ) (by linarith)
        have hll := hlog_head_le i (by rw [hhead_univ]; exact Finset.mem_univ i)
        have hcpos := (cStar_pos hJ hc σ2 (perm i)).le
        nlinarith [hlog_pos]
      unfold LargeBudget at hB; linarith
    calc ∑ i : Fin K, cStar hJ c σ2 (perm i) * ((headBlockM i.1 δ : ℝ) * (g_of i : ℝ))
        ≤ ∑ i : Fin K, (cStar hJ c σ2 (perm i) * (headBlockM i.1 δ : ℝ) + b_of i) :=
          sum_le_sum fun i _ => hterm i
      _ = (∑ i : Fin K, cStar hJ c σ2 (perm i) * (headBlockM i.1 δ : ℝ)) + ∑ i : Fin K, b_of i :=
          Finset.sum_add_distrib
      _ ≤ B / 2 + B / 2 := by linarith only [hbase, hsum_b]
      _ = B := by ring
  obtain ⟨est_H, hest_meas, hfail⟩ := lemma_U4 (K := K) (J := J) hJ (R := R) (δ := δ) (δ_H := δ)
    (B_H := B / 2) hδ0 hδ4 (by linarith) (by linarith) hδ0 (by linarith) hc hσ perm m hm_ge1 hm_leK n
    (fun i _ => by simp [n, g_of, b_of, denom, w])
  set r_H := (2 / Real.sqrt (B / 2)) *
    (4 * E_head_inf w perm m +
      Real.sqrt (20 * Real.log (1 / δ)) * Real.sqrt (∑ i ∈ headIdx (K := K) m, w (perm i)))
  have hr_le : Real.exp 1 * r_H ≤ 5600 * Psi (.finite q hq1) δ B w perm := by
    have hC_sub : Real.sqrt (∑ i ∈ headIdx (K := K) m, w (perm i)) ≤ C_func (.finite q hq1) w := by
      rw [hC_eq, hhead_univ]
      exact le_of_eq (congrArg Real.sqrt (Fintype.sum_equiv perm _ _ fun _ => rfl))
    have hB2 : 2 / Real.sqrt (B / 2) = 2 * Real.sqrt 2 / Real.sqrt B := by
      rw [Real.sqrt_div hBpos.le]
      have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hsqB : 0 < Real.sqrt B := Real.sqrt_pos.mpr hBpos
      field_simp
    have he_lt := exp_one_lt
    have hsq2_lt : Real.sqrt 2 < 1.42 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsq32_lt : Real.sqrt (3 / 2) < 1.23 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsq20_lt : Real.sqrt 20 < 4.5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hEpos : 0 ≤ E_func (.finite q hq1) w perm := (E_func_pos hK _ hw_pos perm).le
    have hCpos : 0 ≤ C_func (.finite q hq1) w := (C_func_pos hK _ hw_pos).le
    have hLC_nn : 0 ≤ Real.sqrt (Real.log (1 / δ)) * C_func (.finite q hq1) w :=
      mul_nonneg (Real.sqrt_nonneg _) hCpos
    have hc1 : Real.exp 1 * (2 * Real.sqrt 2) * (4 * Real.sqrt (3 / 2)) ≤ 5600 := by
      have h1 : Real.exp 1 * (2 * Real.sqrt 2) ≤ 2.7183 * (2 * 1.42) :=
        mul_le_mul he_lt.le (by linarith) (by positivity) (by norm_num)
      have h2 : 4 * Real.sqrt (3 / 2) ≤ 4 * 1.23 := by linarith
      nlinarith [Real.exp_pos 1, Real.sqrt_nonneg 2, Real.sqrt_nonneg (3 / 2)]
    have hc2 : Real.exp 1 * (2 * Real.sqrt 2) * Real.sqrt 20 ≤ 5600 := by
      have h1 : Real.exp 1 * (2 * Real.sqrt 2) ≤ 2.7183 * (2 * 1.42) :=
        mul_le_mul he_lt.le (by linarith) (by positivity) (by norm_num)
      nlinarith [Real.exp_pos 1, Real.sqrt_nonneg 2, Real.sqrt_nonneg 20]
    set E1 := E_head_inf w perm m
    set E2 := E_func (.finite q hq1) w perm
    set C1 := Real.sqrt (∑ i ∈ headIdx (K := K) m, w (perm i))
    set C2 := C_func (.finite q hq1) w
    set L1 := Real.sqrt (Real.log (1 / δ))
    have hsum_in : 4 * E1 + Real.sqrt 20 * L1 * C1 ≤ 4 * Real.sqrt (3 / 2) * E2 + Real.sqrt 20 * (L1 * C2) := by
      have h1 : 4 * E1 ≤ 4 * Real.sqrt (3 / 2) * E2 := by linarith only [hE_head]
      have h2 : Real.sqrt 20 * L1 * C1 ≤ Real.sqrt 20 * (L1 * C2) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hC_sub (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      exact add_le_add h1 h2
    have hmul := mul_le_mul_of_nonneg_left hsum_in
      (mul_nonneg (Real.exp_pos 1).le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg 2)))
    dsimp only [r_H, Psi]
    rw [hB2, Real.sqrt_mul (by norm_num)]
    change Real.exp 1 * (2 * Real.sqrt 2 / Real.sqrt B * (4 * E1 + Real.sqrt 20 * L1 * C1)) ≤
      5600 * ((E2 + L1 * C2) / Real.sqrt B)
    rw [show Real.exp 1 * (2 * Real.sqrt 2 / Real.sqrt B * (4 * E1 + Real.sqrt 20 * L1 * C1)) =
        (Real.exp 1 * (2 * Real.sqrt 2) * (4 * E1 + Real.sqrt 20 * L1 * C1)) / Real.sqrt B by ring,
      mul_div_assoc', div_le_div_iff_of_pos_right (Real.sqrt_pos.mpr hBpos)]
    calc Real.exp 1 * (2 * Real.sqrt 2) * (4 * E1 + Real.sqrt 20 * L1 * C1)
        ≤ Real.exp 1 * (2 * Real.sqrt 2) * (4 * Real.sqrt (3 / 2) * E2 + Real.sqrt 20 * (L1 * C2)) := hmul
      _ = (Real.exp 1 * (2 * Real.sqrt 2) * (4 * Real.sqrt (3 / 2))) * E2 +
          (Real.exp 1 * (2 * Real.sqrt 2) * Real.sqrt 20) * (L1 * C2) := by ring
      _ ≤ 5600 * E2 + 5600 * (L1 * C2) :=
          add_le_add (mul_le_mul_of_nonneg_right hc1 hEpos) (mul_le_mul_of_nonneg_right hc2 hLC_nn)
      _ = 5600 * (E2 + L1 * C2) := by ring
  refine Q_minimax_le hJ (achievableRadius_of_packed_est hJ hc
    (mul_nonneg (by norm_num) (Psi_pos hK (.finite q hq1) hδ0 hδ4 hBpos hw_pos perm).le) n hcost est_H hest_meas
    fun P => ?_)
  have himg : (headIdx (K := K) m).image perm = Finset.univ := by rw [hhead_univ]; ext k; simp
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)) (hfail P)
  intro X hX
  simp only [Set.mem_setOf_eq, lpNorm] at hX ⊢
  by_contra hle
  have hinf_le : lpNormOn .infty ((headIdx (K := K) m).image perm) (est_H X - P.mean) ≤ r_H := not_lt.mp hle
  have hlp_le : lpNormOn (.finite q hq1) Finset.univ (est_H X - P.mean) ≤ Real.exp 1 * r_H := by
    have hcardK : (Finset.univ : Finset (Fin K)).card = m := by simp [hm_eqK]
    calc lpNormOn (.finite q hq1) Finset.univ (est_H X - P.mean)
        ≤ ((Finset.univ : Finset (Fin K)).card : ℝ) ^ (1 / q) * lpNormOn .infty Finset.univ (est_H X - P.mean) :=
          lpNormOn_le_card_rpow_mul_infty hq1 Finset.univ _
      _ ≤ Real.exp 1 * r_H := by
          rw [hcardK, ← himg]
          exact mul_le_mul hm_rpow_le hinf_le (lpNormOn_nonneg _ _ _) (Real.exp_pos 1).le
  linarith only [hr_le, hlp_le, hX]

-- Stage 1 tail-wide failure probability (Minkowski + Markov at order q_ord)
lemma stage1_tail_fail_prob {K J : ℕ} (hJ : 0 < J)
    {R δ q : ℝ} (hR : 0 < R) (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hq1 : 1 ≤ q) (hq2 : 2 < q)
    {c : Fin J → ℝ} (hc : ∀ j, 0 < c j)
    {σ2 : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ2 k j)
    (T : Finset (Fin K)) (hT_ne : T.Nonempty) (n : Fin K → ℕ)
    (P : ModelInstance σ2 R)
    (hnk_ge : ∀ k ∈ T, 128 * max q (Real.log (4 / δ)) ≤ (n k : ℝ)) :
    let q_ord := max q (Real.log (4 / δ))
    let hL := Nat.ceil (2 * q_ord)
    let L := 2 * hL + 1
    let n1 : Fin K → ℕ := fun k => n k / 2
    let g1 : Fin K → ℕ := fun k => n1 k / L
    let τ : Fin K → ℝ := fun k => Real.sqrt (σ2 k (jStar hJ c σ2 k)) * Real.sqrt ((n k : ℝ) / q)
    let a : Fin K → ℝ := fun k => Real.sqrt (wVec hJ c σ2 k / (cStar hJ c σ2 k * (n k : ℝ)))
    let sTilde_of : ((k : Fin K) → Fin (n1 k) → ℝ) → (Fin K → ℝ) := fun X1 k =>
      if k ∈ T then
        clipIcc R (coordMoMEst hL (g1 k) (fun t => X1 k ⟨t.1, lt_of_lt_of_le t.2 (Nat.mul_div_le (n1 k) L)⟩))
      else 0
    let W_of : ((k : Fin K) → Fin (n1 k) → ℝ) → (Fin K → ℝ) := fun X1 k =>
      if τ k < |sTilde_of X1 k - P.mean k| then |sTilde_of X1 k - P.mean k| else 0
    (Measure.pi (fun k : Fin K => Measure.pi (fun _ : Fin (n1 k) => P.law k (jStar hJ c σ2 k)))).real
      {X1 | 0.06 * Real.sqrt q * lpNormOn (.finite q hq1) T a < lpNormOn (.finite q hq1) T (W_of X1)} ≤
      δ / 4 := by
  intro q_ord hL L n1 g1 τ a sTilde_of W_of
  have hqpos : 0 < q := by linarith
  have hlog4δ_gt : 2.77 < Real.log (4 / δ) := by
    have h16 : (16 : ℝ) ≤ 4 / δ := by rw [le_div_iff₀ hδ0]; linarith
    have hlog16 : Real.log 16 ≤ Real.log (4 / δ) := Real.log_le_log (by norm_num) h16
    linarith [log_sixteen_gt]
  have hqord_gt : 2.77 < q_ord := lt_of_lt_of_le hlog4δ_gt (le_max_right _ _)
  have hqq : q ≤ q_ord := le_max_left _ _
  have hlog4δ_le_qord : Real.log (4 / δ) ≤ q_ord := le_max_right _ _
  set μ1 := Measure.pi (fun k : Fin K => Measure.pi (fun _ : Fin (n1 k) => P.law k (jStar hJ c σ2 k)))
  set r_T1 := 0.06 * Real.sqrt q * lpNormOn (.finite q hq1) T a
  have hsTilde_meas : Measurable sTilde_of := by
    refine measurable_pi_lambda _ fun k => ?_
    dsimp only [sTilde_of]; split_ifs
    · exact (measurable_clipIcc R).comp ((measurable_coordMoMEst hL (g1 k)).comp
        (measurable_pi_lambda _ fun _ => (measurable_pi_apply _).comp (measurable_pi_apply k)))
    · exact measurable_const
  have hW_meas : ∀ k ∈ T, Measurable (fun X1 : (k : Fin K) → Fin (n1 k) → ℝ => (W_of X1 k) ^ q) := fun k _ => by
    have hWk : Measurable (fun X1 : (k : Fin K) → Fin (n1 k) → ℝ => W_of X1 k) :=
      Measurable.ite (measurableSet_lt measurable_const (continuous_abs.measurable.comp
        (((measurable_pi_apply k).comp hsTilde_meas).sub measurable_const)))
        (continuous_abs.measurable.comp (((measurable_pi_apply k).comp hsTilde_meas).sub measurable_const))
        measurable_const
    exact hWk.pow_const q
  have hW_nn : ∀ k ∈ T, ∀ X1, 0 ≤ (W_of X1 k) ^ q := fun k _ X1 =>
    rpow_nonneg (by dsimp only [W_of]; split_ifs <;> [exact abs_nonneg _; exact le_rfl]) q
  have hW_bd : ∀ k ∈ T, ∀ X1, (W_of X1 k) ^ q ≤ R ^ q := fun k hk X1 => by
    have h1 : W_of X1 k ≤ R := by
      dsimp only [W_of]; split_ifs
      · have hs1 : sTilde_of X1 k ∈ Set.Icc 0 R := by
          dsimp only [sTilde_of]; rw [if_pos hk]; exact clipIcc_mem hR.le
        have hmk := P.mean_mem_Icc hJ k
        exact abs_le.mpr ⟨by linarith [hs1.1, hmk.2], by linarith [hs1.2, hmk.1]⟩
      · exact hR.le
    exact rpow_le_rpow (by dsimp only [W_of]; split_ifs <;> [exact abs_nonneg _; exact le_rfl]) h1 hqpos.le
  have hqord_div : 1 ≤ q_ord / q := by rw [one_le_div hqpos]; exact hqq
  have hmink := minkowski_finset_rpow (μ := μ1) T (f := fun k X1 => (W_of X1 k) ^ q)
    hW_meas hW_nn (B0 := R ^ q) (fun k hk => ae_of_all _ (hW_bd k hk)) hqord_div
  have hcoord_mom : ∀ k ∈ T,
      (∫ X1, ((W_of X1 k) ^ q) ^ (q_ord / q) ∂μ1) ^ (1 / (q_ord / q)) ≤
        (0.02 * Real.sqrt q) ^ q * |a k| ^ q := by
    intro k hk
    have hpow_eq : ∀ X1, ((W_of X1 k) ^ q) ^ (q_ord / q) = (W_of X1 k) ^ q_ord := fun X1 => by
      rw [← rpow_mul (by dsimp only [W_of]; split_ifs <;> [exact abs_nonneg _; exact le_rfl])]
      congr 1; field_simp
    simp_rw [hpow_eq]
    have h1 := stage1_coord_moment_bound (q := q) (q_ord := q_ord) (R := R) (s := P.mean k)
      (σ2 := σ2 k (jStar hJ c σ2 k)) (n_k := n k) hq2 hqq hqord_gt hR (hσ k _)
      (hnk_ge k hk)
      (P.support_Icc k (jStar hJ c σ2 k)) (P.mean_eq k (jStar hJ c σ2 k)) (P.var_eq k (jStar hJ c σ2 k))
    have heval : ∫ X1, (W_of X1 k) ^ q_ord ∂μ1 =
        ∫ x1, (if τ k < |clipIcc R (coordMoMEst hL (g1 k)
          (fun t => x1 ⟨t.1, lt_of_lt_of_le t.2 (Nat.mul_div_le (n1 k) L)⟩)) - P.mean k|
          then |clipIcc R (coordMoMEst hL (g1 k)
          (fun t => x1 ⟨t.1, lt_of_lt_of_le t.2 (Nat.mul_div_le (n1 k) L)⟩)) - P.mean k| else 0) ^ q_ord
          ∂Measure.pi (fun _ : Fin (n1 k) => P.law k (jStar hJ c σ2 k)) := by
      have hmeas_x : Measurable (fun x1 : Fin (n1 k) → ℝ =>
          (if τ k < |clipIcc R (coordMoMEst hL (g1 k)
            (fun t => x1 ⟨t.1, lt_of_lt_of_le t.2 (Nat.mul_div_le (n1 k) L)⟩)) - P.mean k|
            then |clipIcc R (coordMoMEst hL (g1 k)
            (fun t => x1 ⟨t.1, lt_of_lt_of_le t.2 (Nat.mul_div_le (n1 k) L)⟩)) - P.mean k| else 0) ^ q_ord) := by
        have hs_m : Measurable (fun x1 : Fin (n1 k) → ℝ => clipIcc R (coordMoMEst hL (g1 k)
            (fun t => x1 ⟨t.1, lt_of_lt_of_le t.2 (Nat.mul_div_le (n1 k) L)⟩))) :=
          (measurable_clipIcc R).comp ((measurable_coordMoMEst hL (g1 k)).comp
            (measurable_pi_lambda _ fun _ => measurable_pi_apply _))
        exact (Measurable.ite (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hs_m.sub measurable_const)))
          (continuous_abs.measurable.comp (hs_m.sub measurable_const)) measurable_const).pow_const q_ord
      have hfun_eq : (fun X1 : (k' : Fin K) → Fin (n1 k') → ℝ => (W_of X1 k) ^ q_ord) =
          fun X1 => (if τ k < |clipIcc R (coordMoMEst hL (g1 k)
            (fun t => X1 k ⟨t.1, lt_of_lt_of_le t.2 (Nat.mul_div_le (n1 k) L)⟩)) - P.mean k|
            then |clipIcc R (coordMoMEst hL (g1 k)
            (fun t => X1 k ⟨t.1, lt_of_lt_of_le t.2 (Nat.mul_div_le (n1 k) L)⟩)) - P.mean k| else 0) ^ q_ord := by
        ext X1; simp [W_of, sTilde_of, hk]
      rw [hfun_eq]
      exact MeasureTheory.integral_comp_eval (μ := fun k' : Fin K =>
        Measure.pi (fun _ : Fin (n1 k') => P.law k' (jStar hJ c σ2 k'))) (i := k) hmeas_x.aestronglyMeasurable
    rw [heval]
    have ha_k_eq : Real.sqrt (σ2 k (jStar hJ c σ2 k) / (n k : ℝ)) = a k := by
      dsimp only [a]; rw [← cStar_mul_sigma2_eq_wVec hJ c σ2 k]
      have hcne : cStar hJ c σ2 k ≠ 0 := (cStar_pos hJ hc σ2 k).ne'
      congr 1; field_simp
    rw [ha_k_eq] at h1
    have hnn : 0 ≤ ∫ x1, (if τ k < |clipIcc R (coordMoMEst hL (g1 k)
        (fun t => x1 ⟨t.1, lt_of_lt_of_le t.2 (Nat.mul_div_le (n1 k) L)⟩)) - P.mean k|
        then |clipIcc R (coordMoMEst hL (g1 k)
        (fun t => x1 ⟨t.1, lt_of_lt_of_le t.2 (Nat.mul_div_le (n1 k) L)⟩)) - P.mean k| else 0) ^ q_ord
        ∂Measure.pi (fun _ : Fin (n1 k) => P.law k (jStar hJ c σ2 k)) :=
      integral_nonneg fun _ => rpow_nonneg (by split_ifs <;> [exact abs_nonneg _; exact le_rfl]) _
    calc (∫ x1, _ ∂Measure.pi (fun _ : Fin (n1 k) => P.law k (jStar hJ c σ2 k))) ^ (1 / (q_ord / q))
        = ((∫ x1, _ ∂Measure.pi (fun _ : Fin (n1 k) => P.law k (jStar hJ c σ2 k))) ^ (1 / q_ord)) ^ q := by
          rw [← rpow_mul hnn]; congr 1; field_simp
      _ ≤ (0.02 * Real.sqrt q * a k) ^ q := rpow_le_rpow (rpow_nonneg hnn _) h1 hqpos.le
      _ = (0.02 * Real.sqrt q) ^ q * |a k| ^ q := by
          rw [mul_rpow (by positivity) (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
  have hmom_lp : ∫ X1, (lpNormOn (.finite q hq1) T (W_of X1)) ^ q_ord ∂μ1 ≤
      (0.02 * Real.sqrt q * lpNormOn (.finite q hq1) T a) ^ q_ord := by
    have hrew : ∀ X1, (lpNormOn (.finite q hq1) T (W_of X1)) ^ q_ord =
        (∑ k ∈ T, (W_of X1 k) ^ q) ^ (q_ord / q) := fun X1 => by
      dsimp only [lpNormOn]
      have habs : ∀ k ∈ T, |W_of X1 k| = W_of X1 k := fun k _ =>
        abs_of_nonneg (by dsimp only [W_of]; split_ifs <;> [exact abs_nonneg _; exact le_rfl])
      rw [sum_congr rfl (fun k hk => by rw [habs k hk]),
        ← rpow_mul (sum_nonneg fun k hk => hW_nn k hk X1)]
      congr 1; ring
    simp_rw [hrew]
    have hsum_bd_mink : (∫ X1, (∑ k ∈ T, (W_of X1 k) ^ q) ^ (q_ord / q) ∂μ1) ^ (1 / (q_ord / q)) ≤
        (0.02 * Real.sqrt q) ^ q * ∑ k ∈ T, |a k| ^ q := by
      calc _ ≤ ∑ k ∈ T, (∫ X1, ((W_of X1 k) ^ q) ^ (q_ord / q) ∂μ1) ^ (1 / (q_ord / q)) := hmink
        _ ≤ ∑ k ∈ T, (0.02 * Real.sqrt q) ^ q * |a k| ^ q := sum_le_sum hcoord_mom
        _ = (0.02 * Real.sqrt q) ^ q * ∑ k ∈ T, |a k| ^ q := (Finset.mul_sum _ _ _).symm
    have hnn_int : 0 ≤ ∫ X1, (∑ k ∈ T, (W_of X1 k) ^ q) ^ (q_ord / q) ∂μ1 :=
      integral_nonneg fun X1 => rpow_nonneg (sum_nonneg fun k hk => hW_nn k hk X1) _
    have hqord_q_pos : 0 < q_ord / q := div_pos (by linarith) hqpos
    calc ∫ X1, (∑ k ∈ T, (W_of X1 k) ^ q) ^ (q_ord / q) ∂μ1
        = ((∫ X1, (∑ k ∈ T, (W_of X1 k) ^ q) ^ (q_ord / q) ∂μ1) ^ (1 / (q_ord / q))) ^ (q_ord / q) := by
          rw [← rpow_mul hnn_int, one_div_mul_cancel hqord_q_pos.ne', rpow_one]
      _ ≤ ((0.02 * Real.sqrt q) ^ q * ∑ k ∈ T, |a k| ^ q) ^ (q_ord / q) :=
          rpow_le_rpow (rpow_nonneg hnn_int _) hsum_bd_mink hqord_q_pos.le
      _ = (0.02 * Real.sqrt q * lpNormOn (.finite q hq1) T a) ^ q_ord := by
          dsimp only [lpNormOn]
          rw [mul_rpow (by positivity) (sum_nonneg fun _ _ => rpow_nonneg (abs_nonneg _) _),
            mul_rpow (by positivity) (rpow_nonneg (sum_nonneg fun _ _ => rpow_nonneg (abs_nonneg _) _) _),
            ← rpow_mul (by positivity), ← rpow_mul (sum_nonneg fun _ _ => rpow_nonneg (abs_nonneg _) _)]
          congr 1
          · congr 1; field_simp
          · congr 1; ring
  have hrT1_pos : 0 < r_T1 := by
    obtain ⟨k0, hk0⟩ := hT_ne
    have hnk0_pos : (0 : ℝ) < (n k0 : ℝ) := by linarith [hnk_ge k0 hk0, hqord_gt]
    have ha0 : 0 < a k0 := Real.sqrt_pos.mpr (div_pos (wVec_pos hJ hc hσ k0)
      (mul_pos (cStar_pos hJ hc σ2 k0) hnk0_pos))
    have hnorm_pos : 0 < lpNormOn (.finite q hq1) T a :=
      lt_of_lt_of_le ha0 (by have := abs_le_lpNormOn (.finite q hq1) hk0 a; rwa [abs_of_pos ha0] at this)
    dsimp only [r_T1]; positivity
  have hset_rpow : {X1 | r_T1 < lpNormOn (.finite q hq1) T (W_of X1)} =
      {X1 | r_T1 ^ q_ord < (lpNormOn (.finite q hq1) T (W_of X1)) ^ q_ord} := by
    ext X1; simp only [Set.mem_setOf_eq]
    constructor
    · intro h; exact rpow_lt_rpow hrT1_pos.le h (by linarith)
    · intro h; by_contra hle
      exact not_lt.mpr (rpow_le_rpow (lpNormOn_nonneg _ _ _) (not_lt.mp hle) (by linarith)) h
  have hint_lp : Integrable (fun X1 => (lpNormOn (.finite q hq1) T (W_of X1)) ^ q_ord) μ1 := by
    have hW_vec_meas : Measurable W_of := measurable_pi_lambda _ fun k =>
      Measurable.ite (measurableSet_lt measurable_const (continuous_abs.measurable.comp
        (((measurable_pi_apply k).comp hsTilde_meas).sub measurable_const)))
        (continuous_abs.measurable.comp (((measurable_pi_apply k).comp hsTilde_meas).sub measurable_const))
        measurable_const
    refine Integrable.of_bound (((continuous_lpNormOn (.finite q hq1) T).measurable.comp hW_vec_meas).pow_const q_ord).aestronglyMeasurable
      (((T.card : ℝ) * R ^ q) ^ (q_ord / q)) (ae_of_all _ fun X1 => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (lpNormOn_nonneg _ _ _) _)]
    dsimp only [lpNormOn]
    rw [← rpow_mul (sum_nonneg fun _ _ => rpow_nonneg (abs_nonneg _) _),
      show 1 / q * q_ord = q_ord / q by ring]
    refine rpow_le_rpow (sum_nonneg fun _ _ => rpow_nonneg (abs_nonneg _) _) ?_ (by positivity)
    calc ∑ k ∈ T, |W_of X1 k| ^ q ≤ ∑ _k ∈ T, R ^ q :=
          sum_le_sum fun k hk => by
            have h1 := hW_bd k hk X1
            rwa [abs_of_nonneg (by dsimp only [W_of]; split_ifs <;> [exact abs_nonneg _; exact le_rfl])]
      _ = (T.card : ℝ) * R ^ q := by simp [Finset.sum_const, nsmul_eq_mul]
  have hmark := markov_real' (μ := μ1) hint_lp
    (ae_of_all _ fun _ => rpow_nonneg (lpNormOn_nonneg _ _ _) _) (rpow_pos_of_pos hrT1_pos q_ord)
  calc μ1.real {X1 | r_T1 < lpNormOn (.finite q hq1) T (W_of X1)}
      = μ1.real {X1 | r_T1 ^ q_ord < (lpNormOn (.finite q hq1) T (W_of X1)) ^ q_ord} := by rw [hset_rpow]
    _ ≤ (∫ X1, (lpNormOn (.finite q hq1) T (W_of X1)) ^ q_ord ∂μ1) / r_T1 ^ q_ord := hmark
    _ ≤ (0.02 * Real.sqrt q * lpNormOn (.finite q hq1) T a) ^ q_ord / r_T1 ^ q_ord :=
        div_le_div_of_nonneg_right hmom_lp (rpow_pos_of_pos hrT1_pos q_ord).le
    _ = (1 / 3 : ℝ) ^ q_ord := by
        rw [← div_rpow (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg q)) (lpNormOn_nonneg _ _ _)) hrT1_pos.le]
        congr 1; dsimp only [r_T1]
        have hsq_ne : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hqpos).ne'
        have hlp_ne : lpNormOn (.finite q hq1) T a ≠ 0 := by
          intro h0; simp only [r_T1, h0, mul_zero] at hrT1_pos; linarith
        field_simp; ring
    _ ≤ Real.exp (-q_ord) := by
        rw [Real.exp_neg, one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 3),
          inv_le_inv₀ (rpow_pos_of_pos (by norm_num) _) (Real.exp_pos _)]
        rw [← Real.log_le_log_iff (Real.exp_pos _) (rpow_pos_of_pos (by norm_num) _),
          Real.log_exp, Real.log_rpow (by norm_num)]
        nlinarith [log_three_gt, hqord_gt]
    _ ≤ δ / 4 := by
        calc Real.exp (-q_ord) ≤ Real.exp (-Real.log (4 / δ)) :=
              Real.exp_le_exp.mpr (neg_le_neg hlog4δ_le_qord)
          _ = (4 / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
          _ = δ / 4 := by rw [inv_div]

-- Tail variance dominance helper for p > 2 with nonempty tail
lemma gt2_tail_var_bounds {K J : ℕ} (hJ : 0 < J)
    {B q : ℝ} (hBpos : 0 < B) (hq1 : 1 ≤ q) (hq2 : 2 < q)
    {c : Fin J → ℝ} (hc : ∀ j, 0 < c j)
    {σ2 : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ2 k j)
    (perm : Equiv.Perm (Fin K)) (m : ℕ)
    (hTidx_ne : (tailIdx (K := K) m).Nonempty)
    (hlam_tail : ∀ i ∈ tailIdx (K := K) m, lam (.finite q hq1) i.1 = q)
    (n : Fin K → ℕ)
    (hn_tail_ge : ∀ k ∈ (tailIdx (K := K) m).image perm,
      (B / 6) * (wVec hJ c σ2 k) ^ (q / (q + 2)) / (∑ r ∈ (tailIdx (K := K) m).image perm, (wVec hJ c σ2 r) ^ (q / (q + 2))) +
      (B / 6) * wVec hJ c σ2 k / (∑ r ∈ (tailIdx (K := K) m).image perm, wVec hJ c σ2 r) <
      cStar hJ c σ2 k * (n k : ℝ)) :
    let w := wVec hJ c σ2
    let T := (tailIdx (K := K) m).image perm
    let a : Fin K → ℝ := fun k => Real.sqrt (w k / (cStar hJ c σ2 k * (n k : ℝ)))
    Real.sqrt q * lpNormOn (.finite q hq1) T a ≤ Real.sqrt 6 * (E_func (.finite q hq1) w perm / Real.sqrt B) ∧
    lpNormOn .infty T a ≤ Real.sqrt 6 * (C_func (.finite q hq1) w / Real.sqrt B) := by
  intro w T a
  have hqpos : 0 < q := by linarith
  have hw_pos : ∀ k, 0 < w k := fun k => wVec_pos hJ hc hσ k
  have hT_ne : T.Nonempty := hTidx_ne.image perm
  set ST1 := ∑ k ∈ T, (w k) ^ (q / (q + 2))
  set ST2 := ∑ k ∈ T, w k
  have hST1_pos : 0 < ST1 := sum_pos (fun k _ => rpow_pos_of_pos (hw_pos k) _) hT_ne
  have hST2_pos : 0 < ST2 := sum_pos (fun k _ => hw_pos k) hT_ne
  let bT1 : Fin K → ℝ := fun k => (B / 6) * (w k) ^ (q / (q + 2)) / ST1
  let bT2 : Fin K → ℝ := fun k => (B / 6) * w k / ST2
  have hbT1_pos : ∀ k, 0 < bT1 k := fun k => div_pos (mul_pos (by positivity) (rpow_pos_of_pos (hw_pos k) _)) hST1_pos
  have hbT2_pos : ∀ k, 0 < bT2 k := fun k => div_pos (mul_pos (by positivity) (hw_pos k)) hST2_pos
  have hC_eq : C_func (.finite q hq1) w = Real.sqrt (∑ k : Fin K, w k) := by
    dsimp only [C_func]; rw [if_neg (not_le.mpr hq2)]
  constructor
  · have ha_le1 : ∀ k ∈ T, |a k| ^ q ≤ (6 / B) ^ (q / 2) * ST1 ^ (q / 2) * (w k) ^ (q / (q + 2)) := by
      intro k hk
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      have hle : a k ≤ Real.sqrt (w k / bT1 k) := by
        refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (hw_pos k).le (hbT1_pos k) ?_)
        linarith only [hn_tail_ge k hk, hbT2_pos k]
      have hwb1 : w k / bT1 k = (6 / B) * ST1 * (w k) ^ (2 / (q + 2)) := by
        dsimp only [bT1]
        have hwk_eq : w k / (w k) ^ (q / (q + 2)) = (w k) ^ (2 / (q + 2)) := by
          calc w k / (w k) ^ (q / (q + 2))
              = (w k) ^ (1 : ℝ) / (w k) ^ (q / (q + 2)) := by rw [rpow_one]
            _ = (w k) ^ (1 - q / (q + 2)) := (rpow_sub (hw_pos k) _ _).symm
            _ = (w k) ^ (2 / (q + 2)) := by congr 1; field_simp; ring
        have hrew : w k / ((B / 6) * (w k) ^ (q / (q + 2)) / ST1) =
            (6 / B) * ST1 * (w k / (w k) ^ (q / (q + 2))) := by field_simp
        rw [hrew, hwk_eq]
      calc (a k) ^ q ≤ (Real.sqrt (w k / bT1 k)) ^ q := rpow_le_rpow (Real.sqrt_nonneg _) hle hqpos.le
        _ = (w k / bT1 k) ^ (q / 2) := by
            rw [Real.sqrt_eq_rpow, ← rpow_mul (div_nonneg (hw_pos k).le (hbT1_pos k).le)]; congr 1; ring
        _ = ((6 / B) * ST1 * (w k) ^ (2 / (q + 2))) ^ (q / 2) := by rw [hwb1]
        _ = (6 / B) ^ (q / 2) * ST1 ^ (q / 2) * ((w k) ^ (2 / (q + 2))) ^ (q / 2) := by
            rw [mul_rpow (by positivity) (rpow_nonneg (hw_pos k).le _), mul_rpow (by positivity) hST1_pos.le]
        _ = (6 / B) ^ (q / 2) * ST1 ^ (q / 2) * (w k) ^ (q / (q + 2)) := by
            rw [← rpow_mul (hw_pos k).le]; congr 2; ring
    have hsum_le : ∑ k ∈ T, |a k| ^ q ≤ (6 / B) ^ (q / 2) * ST1 ^ ((q + 2) / 2) := by
      calc ∑ k ∈ T, |a k| ^ q
          ≤ ∑ k ∈ T, (6 / B) ^ (q / 2) * ST1 ^ (q / 2) * (w k) ^ (q / (q + 2)) := sum_le_sum ha_le1
        _ = (6 / B) ^ (q / 2) * (ST1 ^ (q / 2) * ST1) := by rw [← Finset.mul_sum]; ring
        _ = (6 / B) ^ (q / 2) * ST1 ^ ((q + 2) / 2) := by
            congr 1; rw [← rpow_add_one hST1_pos.ne']; congr 1; ring
    have hST1_le_E : Real.sqrt q * ST1 ^ ((q + 2) / (2 * q)) ≤ E_func (.finite q hq1) w perm := by
      have hq_fac : Real.sqrt q * ST1 ^ ((q + 2) / (2 * q)) =
          (∑ i ∈ tailIdx (K := K) m, (w (perm i) * q) ^ (q / (q + 2))) ^ ((q + 2) / (2 * q)) := by
        have hST1_img : ST1 = ∑ i ∈ tailIdx (K := K) m, (w (perm i)) ^ (q / (q + 2)) :=
          Finset.sum_image (fun _ _ _ _ h => perm.injective h)
        have hsum_q : ∑ i ∈ tailIdx (K := K) m, (w (perm i) * q) ^ (q / (q + 2)) =
            q ^ (q / (q + 2)) * ST1 := by
          rw [hST1_img, Finset.mul_sum]
          refine sum_congr rfl fun i _ => by rw [mul_rpow (hw_pos _).le hqpos.le, mul_comm]
        rw [hsum_q, mul_rpow (by positivity) hST1_pos.le, ← rpow_mul hqpos.le]
        congr 1
        rw [Real.sqrt_eq_rpow]; congr 1; field_simp
      rw [hq_fac]
      dsimp only [E_func]
      refine rpow_le_rpow (sum_nonneg fun i _ => rpow_nonneg (mul_nonneg (hw_pos _).le hqpos.le) _) ?_ (by positivity)
      have hcongr : ∑ i ∈ tailIdx (K := K) m, (w (perm i) * q) ^ (q / (q + 2)) =
          ∑ i ∈ tailIdx (K := K) m, (w (perm i) * lam (.finite q hq1) i.1) ^ (q / (q + 2)) :=
        sum_congr rfl fun i hi => by rw [hlam_tail i hi]
      rw [hcongr]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
        rpow_nonneg (mul_nonneg (hw_pos _).le (le_trans zero_le_one (one_le_lam _ _))) _
    dsimp only [lpNormOn]
    have hlp : (∑ k ∈ T, |a k| ^ q) ^ (1 / q) ≤ (Real.sqrt 6 / Real.sqrt B) * ST1 ^ ((q + 2) / (2 * q)) := by
      calc (∑ k ∈ T, |a k| ^ q) ^ (1 / q)
          ≤ ((6 / B) ^ (q / 2) * ST1 ^ ((q + 2) / 2)) ^ (1 / q) :=
            rpow_le_rpow (sum_nonneg fun _ _ => rpow_nonneg (abs_nonneg _) _) hsum_le (by positivity)
        _ = ((6 / B) ^ (q / 2)) ^ (1 / q) * (ST1 ^ ((q + 2) / 2)) ^ (1 / q) :=
            mul_rpow (by positivity) (rpow_nonneg hST1_pos.le _)
        _ = (Real.sqrt 6 / Real.sqrt B) * ST1 ^ ((q + 2) / (2 * q)) := by
            congr 1
            · rw [← rpow_mul (by positivity), show q / 2 * (1 / q) = 1 / 2 by field_simp,
                ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num)]
            · rw [← rpow_mul hST1_pos.le]; congr 1; ring
    calc Real.sqrt q * (∑ k ∈ T, |a k| ^ q) ^ (1 / q)
        ≤ Real.sqrt q * ((Real.sqrt 6 / Real.sqrt B) * ST1 ^ ((q + 2) / (2 * q))) :=
          mul_le_mul_of_nonneg_left hlp (Real.sqrt_nonneg _)
      _ = (Real.sqrt 6 / Real.sqrt B) * (Real.sqrt q * ST1 ^ ((q + 2) / (2 * q))) := by ring
      _ ≤ (Real.sqrt 6 / Real.sqrt B) * E_func (.finite q hq1) w perm :=
          mul_le_mul_of_nonneg_left hST1_le_E (by positivity)
      _ = Real.sqrt 6 * (E_func (.finite q hq1) w perm / Real.sqrt B) := by ring
  · dsimp only [lpNormOn]
    rw [dif_pos hT_ne]
    refine Finset.sup'_le hT_ne _ fun k hk => ?_
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    have hle : a k ≤ Real.sqrt (w k / bT2 k) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (hw_pos k).le (hbT2_pos k)
        (by linarith only [hn_tail_ge k hk, hbT1_pos k]))
    have hwb2 : w k / bT2 k = (6 / B) * ST2 := by
      dsimp only [bT2]; have hwk : w k ≠ 0 := (hw_pos k).ne'; field_simp
    have hST2_le : ST2 ≤ ∑ r : Fin K, w r :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) fun r _ _ => (hw_pos r).le
    calc a k ≤ Real.sqrt ((6 / B) * ST2) := by rw [← hwb2]; exact hle
      _ ≤ Real.sqrt ((6 / B) * ∑ r : Fin K, w r) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hST2_le (by positivity))
      _ = Real.sqrt (6 / B) * Real.sqrt (∑ r : Fin K, w r) := Real.sqrt_mul (by positivity) _
      _ = Real.sqrt 6 * (C_func (.finite q hq1) w / Real.sqrt B) := by
          rw [Real.sqrt_div (by norm_num), hC_eq]; ring

-- Pure real radius combination helper for p > 2 with nonempty tail
lemma gt2_tail_rad_arith {K : ℕ} (hK : 0 < K)
    {B δ q M_r N_lp N_inf : ℝ} (hBpos : 0 < B) (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hq1 : 1 ≤ q) (hq2 : 2 < q)
    {w : Fin K → ℝ} (hw_pos : ∀ k, 0 < w k) (perm : Equiv.Perm (Fin K)) (m : ℕ)
    (hE_head : E_head_inf w perm m ≤ Real.sqrt (3 / 2) * E_func (.finite q hq1) w perm)
    (hM_le : M_r ≤ 67 * Real.log (1 / δ))
    (hN_inf_nn : 0 ≤ N_inf)
    (ha_T_lp : Real.sqrt q * N_lp ≤ Real.sqrt 6 * (E_func (.finite q hq1) w perm / Real.sqrt B))
    (ha_T_inf : N_inf ≤ Real.sqrt 6 * (C_func (.finite q hq1) w / Real.sqrt B)) :
    let r_H := (2 / Real.sqrt (B / 6)) *
      (4 * E_head_inf w perm m +
        Real.sqrt (20 * Real.log (1 / δ)) * Real.sqrt (∑ i ∈ headIdx (K := K) m, w (perm i)))
    let r_T1 := 0.06 * Real.sqrt q * N_lp
    let r_T2 := 32 * Real.sqrt M_r * N_inf + 2240 * Real.sqrt q * N_lp +
      0.01 * Psi (.finite q hq1) δ B w perm
    Real.exp 1 * r_H + r_T2 + (Real.sqrt q * N_lp + 3 * r_T1) ≤
      5600 * Psi (.finite q hq1) δ B w perm := by
  intro r_H r_T1 r_T2
  have hlog_pos : 0 < Real.log (1 / δ) := log_inv_delta_pos hδ0 hδ4
  have hC_eq : C_func (.finite q hq1) w = Real.sqrt (∑ k : Fin K, w k) := by
    dsimp only [C_func]; rw [if_neg (not_le.mpr hq2)]
  have hEpos : 0 ≤ E_func (.finite q hq1) w perm / Real.sqrt B :=
    div_nonneg (E_func_pos hK _ hw_pos perm).le (Real.sqrt_nonneg _)
  have hCpos : 0 ≤ Real.sqrt (Real.log (1 / δ)) * C_func (.finite q hq1) w / Real.sqrt B :=
    div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (C_func_pos hK _ hw_pos).le) (Real.sqrt_nonneg _)
  have hPsi_eq : Psi (.finite q hq1) δ B w perm =
      E_func (.finite q hq1) w perm / Real.sqrt B +
      Real.sqrt (Real.log (1 / δ)) * C_func (.finite q hq1) w / Real.sqrt B := by unfold Psi; ring
  have hHead_bd : Real.exp 1 * r_H ≤ 66 * Psi (.finite q hq1) δ B w perm := by
    have hC_sub : Real.sqrt (∑ i ∈ headIdx (K := K) m, w (perm i)) ≤ C_func (.finite q hq1) w := by
      rw [hC_eq]
      refine Real.sqrt_le_sqrt ?_
      have h1 : ∑ i ∈ headIdx (K := K) m, w (perm i) ≤ ∑ i : Fin K, w (perm i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => (hw_pos _).le
      exact h1.trans (le_of_eq (Fintype.sum_equiv perm _ _ fun _ => rfl))
    have hB6 : 2 / Real.sqrt (B / 6) = 2 * Real.sqrt 6 / Real.sqrt B := by
      rw [Real.sqrt_div hBpos.le]
      have hsq6 : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
      have hsqB : 0 < Real.sqrt B := Real.sqrt_pos.mpr hBpos
      field_simp
    have he_lt := exp_one_lt
    have hsq6_lt : Real.sqrt 6 < 2.45 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsq20_lt : Real.sqrt 20 < 4.48 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hc1 : Real.exp 1 * (2 * Real.sqrt 6) * (4 * Real.sqrt (3 / 2)) ≤ 66 := by
      have hsq9 : Real.sqrt 6 * Real.sqrt (3 / 2) = 3 := by
        rw [← Real.sqrt_mul (by norm_num), show (6 : ℝ) * (3 / 2) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have : Real.exp 1 * (2 * Real.sqrt 6) * (4 * Real.sqrt (3 / 2)) = 24 * Real.exp 1 := by
        calc Real.exp 1 * (2 * Real.sqrt 6) * (4 * Real.sqrt (3 / 2))
            = 8 * Real.exp 1 * (Real.sqrt 6 * Real.sqrt (3 / 2)) := by ring
          _ = 8 * Real.exp 1 * 3 := by rw [hsq9]
          _ = 24 * Real.exp 1 := by ring
      linarith [he_lt]
    have hc2 : Real.exp 1 * (2 * Real.sqrt 6) * Real.sqrt 20 ≤ 66 := by
      have h1 : Real.exp 1 * (2 * Real.sqrt 6) ≤ 2.7183 * (2 * 2.45) :=
        mul_le_mul he_lt.le (by linarith) (by positivity) (by norm_num)
      have h2 : Real.exp 1 * (2 * Real.sqrt 6) * Real.sqrt 20 ≤ 2.7183 * (2 * 2.45) * 4.48 :=
        mul_le_mul h1 hsq20_lt.le (Real.sqrt_nonneg _) (by norm_num)
      linarith
    dsimp only [r_H]
    rw [hB6, Real.sqrt_mul (by norm_num), hPsi_eq]
    have hstep : Real.exp 1 * (2 * Real.sqrt 6 / Real.sqrt B *
        (4 * E_head_inf w perm m +
          Real.sqrt 20 * Real.sqrt (Real.log (1 / δ)) * Real.sqrt (∑ i ∈ headIdx (K := K) m, w (perm i)))) ≤
        Real.exp 1 * (2 * Real.sqrt 6) * (4 * Real.sqrt (3 / 2)) * (E_func (.finite q hq1) w perm / Real.sqrt B) +
        Real.exp 1 * (2 * Real.sqrt 6) * Real.sqrt 20 *
          (Real.sqrt (Real.log (1 / δ)) * C_func (.finite q hq1) w / Real.sqrt B) := by
      have h1 : 4 * E_head_inf w perm m ≤ 4 * Real.sqrt (3 / 2) * E_func (.finite q hq1) w perm := by
        linarith only [hE_head]
      have h2 : Real.sqrt 20 * Real.sqrt (Real.log (1 / δ)) * Real.sqrt (∑ i ∈ headIdx (K := K) m, w (perm i)) ≤
          Real.sqrt 20 * (Real.sqrt (Real.log (1 / δ)) * C_func (.finite q hq1) w) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hC_sub (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2)
        (div_nonneg (mul_nonneg (Real.exp_pos 1).le (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 6)) (Real.sqrt_nonneg B))
      have hlhs : Real.exp 1 * (2 * Real.sqrt 6 / Real.sqrt B *
          (4 * E_head_inf w perm m +
            Real.sqrt 20 * Real.sqrt (Real.log (1 / δ)) * Real.sqrt (∑ i ∈ headIdx (K := K) m, w (perm i)))) =
          (Real.exp 1 * (2 * Real.sqrt 6) / Real.sqrt B) *
          (4 * E_head_inf w perm m +
            Real.sqrt 20 * Real.sqrt (Real.log (1 / δ)) * Real.sqrt (∑ i ∈ headIdx (K := K) m, w (perm i))) := by ring
      have hrhs : (Real.exp 1 * (2 * Real.sqrt 6) / Real.sqrt B) *
          (4 * Real.sqrt (3 / 2) * E_func (.finite q hq1) w perm +
            Real.sqrt 20 * (Real.sqrt (Real.log (1 / δ)) * C_func (.finite q hq1) w)) =
          Real.exp 1 * (2 * Real.sqrt 6) * (4 * Real.sqrt (3 / 2)) * (E_func (.finite q hq1) w perm / Real.sqrt B) +
          Real.exp 1 * (2 * Real.sqrt 6) * Real.sqrt 20 *
            (Real.sqrt (Real.log (1 / δ)) * C_func (.finite q hq1) w / Real.sqrt B) := by ring
      linarith only [h3, hlhs, hrhs]
    calc Real.exp 1 * (2 * Real.sqrt 6 / Real.sqrt B *
          (4 * E_head_inf w perm m +
            Real.sqrt 20 * Real.sqrt (Real.log (1 / δ)) * Real.sqrt (∑ i ∈ headIdx (K := K) m, w (perm i))))
        ≤ Real.exp 1 * (2 * Real.sqrt 6) * (4 * Real.sqrt (3 / 2)) * (E_func (.finite q hq1) w perm / Real.sqrt B) +
          Real.exp 1 * (2 * Real.sqrt 6) * Real.sqrt 20 *
            (Real.sqrt (Real.log (1 / δ)) * C_func (.finite q hq1) w / Real.sqrt B) := hstep
      _ ≤ 66 * (E_func (.finite q hq1) w perm / Real.sqrt B) +
          66 * (Real.sqrt (Real.log (1 / δ)) * C_func (.finite q hq1) w / Real.sqrt B) :=
          add_le_add (mul_le_mul_of_nonneg_right hc1 hEpos) (mul_le_mul_of_nonneg_right hc2 hCpos)
      _ = 66 * (E_func (.finite q hq1) w perm / Real.sqrt B +
            Real.sqrt (Real.log (1 / δ)) * C_func (.finite q hq1) w / Real.sqrt B) := by ring
  have hsq6_lt : Real.sqrt 6 < 2.45 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq67_lt : Real.sqrt 67 < 8.19 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hTail_C : 32 * Real.sqrt M_r * N_inf ≤
      650 * (Real.sqrt (Real.log (1 / δ)) * C_func (.finite q hq1) w / Real.sqrt B) := by
    have hsqM : Real.sqrt M_r ≤ Real.sqrt 67 * Real.sqrt (Real.log (1 / δ)) := by
      calc Real.sqrt M_r ≤ Real.sqrt (67 * Real.log (1 / δ)) := Real.sqrt_le_sqrt hM_le
        _ = Real.sqrt 67 * Real.sqrt (Real.log (1 / δ)) := Real.sqrt_mul (by norm_num) _
    have hmul : 32 * Real.sqrt M_r * N_inf ≤
        32 * (Real.sqrt 67 * Real.sqrt 6) *
          (Real.sqrt (Real.log (1 / δ)) * C_func (.finite q hq1) w / Real.sqrt B) := by
      have h1 : Real.sqrt M_r * N_inf ≤
          (Real.sqrt 67 * Real.sqrt (Real.log (1 / δ))) *
            (Real.sqrt 6 * (C_func (.finite q hq1) w / Real.sqrt B)) :=
        mul_le_mul hsqM ha_T_inf hN_inf_nn (by positivity)
      calc 32 * Real.sqrt M_r * N_inf = 32 * (Real.sqrt M_r * N_inf) := by ring
        _ ≤ 32 * ((Real.sqrt 67 * Real.sqrt (Real.log (1 / δ))) *
              (Real.sqrt 6 * (C_func (.finite q hq1) w / Real.sqrt B))) :=
            mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = 32 * (Real.sqrt 67 * Real.sqrt 6) *
              (Real.sqrt (Real.log (1 / δ)) * C_func (.finite q hq1) w / Real.sqrt B) := by ring
    have hc : 32 * (Real.sqrt 67 * Real.sqrt 6) ≤ 650 := by
      have h1 : Real.sqrt 67 * Real.sqrt 6 ≤ 8.19 * 2.45 :=
        mul_le_mul hsq67_lt.le hsq6_lt.le (Real.sqrt_nonneg _) (by norm_num)
      linarith only [h1]
    exact le_trans hmul (mul_le_mul_of_nonneg_right hc hCpos)
  have hTail_E : (2240 + 1 + 3 * 0.06) * (Real.sqrt q * N_lp) ≤
      5500 * (E_func (.finite q hq1) w perm / Real.sqrt B) := by
    have h1 : (2240 + 1 + 3 * 0.06) * (Real.sqrt q * N_lp) ≤
        (2240 + 1 + 3 * 0.06) * Real.sqrt 6 * (E_func (.finite q hq1) w perm / Real.sqrt B) := by
      have h2 := mul_le_mul_of_nonneg_left ha_T_lp (by norm_num : (0 : ℝ) ≤ 2240 + 1 + 3 * 0.06)
      linarith only [h2]
    have hc : (2240 + 1 + 3 * 0.06) * Real.sqrt 6 ≤ 5500 := by linarith only [hsq6_lt]
    exact le_trans h1 (mul_le_mul_of_nonneg_right hc hEpos)
  dsimp only [r_T1, r_T2]
  linarith only [hHead_bd, hTail_C, hTail_E, hPsi_eq, hEpos, hCpos]

lemma measurable_comp₂ {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ]
    {f : β → γ → δ} {g : α → β} {h : α → γ}
    (hf : Measurable (fun p : β × γ => f p.1 p.2)) (hg : Measurable g) (hh : Measurable h) :
    Measurable (fun x => f (g x) (h x)) :=
  hf.comp (hg.prodMk hh)

-- Combined Head + Stage-1 + Stage-2 failure probability for p > 2 with nonempty tail
lemma gt2_tail_fail_prob {K J : ℕ} (hK : 0 < K) (hJ : 0 < J)
    {R B δ q : ℝ} (hR : 0 < R) (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hq1 : 1 ≤ q) (hq2 : 2 < q)
    (hBpos : 0 < B)
    {c : Fin J → ℝ} (hc : ∀ j, 0 < c j)
    {σ2 : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ2 k j)
    (perm : Equiv.Perm (Fin K)) (m : ℕ)
    (hH_card : ((headIdx (K := K) m).image perm).card = m)
    (hm_rpow_le : (m : ℝ) ^ (1 / q) ≤ Real.exp 1)
    (hE_head : E_head_inf (wVec hJ c σ2) perm m ≤ Real.sqrt (3 / 2) * E_func (.finite q hq1) (wVec hJ c σ2) perm)
    (hT_ne : ((tailIdx (K := K) m).image perm).Nonempty)
    (hHT_union : (headIdx (K := K) m).image perm ∪ (tailIdx (K := K) m).image perm = Finset.univ)
    (n : Fin K → ℕ)
    (hn_tail_min : ∀ k ∈ (tailIdx (K := K) m).image perm, 128 * max q (Real.log (4 / δ)) ≤ (n k : ℝ))
    (hM_cond : ∀ k ∈ (tailIdx (K := K) m).image perm,
      0 < n k ∧ 0 < (n k - n k / 2) / (2 * Nat.ceil (16 * Real.log (4 / δ)) + 1) ∧
      (2 * Nat.ceil (16 * Real.log (4 / δ)) + 1) * ((n k - n k / 2) / (2 * Nat.ceil (16 * Real.log (4 / δ)) + 1)) ≤ n k - n k / 2 ∧
      (n k : ℝ) / 4 ≤ (((2 * Nat.ceil (16 * Real.log (4 / δ)) + 1) * ((n k - n k / 2) / (2 * Nat.ceil (16 * Real.log (4 / δ)) + 1)) : ℕ) : ℝ))
    (hM_le : ((2 * Nat.ceil (16 * Real.log (4 / δ)) + 1 : ℕ) : ℝ) ≤ 67 * Real.log (1 / δ))
    (ha_T_lp : Real.sqrt q * lpNormOn (.finite q hq1) ((tailIdx (K := K) m).image perm)
      (fun k => Real.sqrt (wVec hJ c σ2 k / (cStar hJ c σ2 k * (n k : ℝ)))) ≤
      Real.sqrt 6 * (E_func (.finite q hq1) (wVec hJ c σ2) perm / Real.sqrt B))
    (ha_T_inf : lpNormOn .infty ((tailIdx (K := K) m).image perm)
      (fun k => Real.sqrt (wVec hJ c σ2 k / (cStar hJ c σ2 k * (n k : ℝ)))) ≤
      Real.sqrt 6 * (C_func (.finite q hq1) (wVec hJ c σ2) / Real.sqrt B))
    (est_H : ((k : Fin K) → Fin (n k) → ℝ) → (Fin K → ℝ))
    (hestH_meas : Measurable est_H)
    (hfail_H : ∀ P : ModelInstance σ2 R,
      (Measure.pi (fun k : Fin K => Measure.pi (fun _ : Fin (n k) => P.law k (jStar hJ c σ2 k)))).real
        {X | (2 / Real.sqrt (B / 6)) *
            (4 * E_head_inf (wVec hJ c σ2) perm m +
              Real.sqrt (20 * Real.log (1 / δ)) * Real.sqrt (∑ i ∈ headIdx (K := K) m, wVec hJ c σ2 (perm i))) <
          lpNormOn .infty ((headIdx (K := K) m).image perm) (est_H X - P.mean)} ≤ δ / 2) :
    ∃ est : ((k : Fin K) → Fin (n k) → ℝ) → (Fin K → ℝ), Measurable est ∧
      ∀ P : ModelInstance σ2 R,
        (Measure.pi (fun k : Fin K => Measure.pi (fun _ : Fin (n k) => P.law k (jStar hJ c σ2 k)))
          {X | 5600 * Psi (.finite q hq1) δ B (wVec hJ c σ2) perm <
            lpNorm (.finite q hq1) (est X - P.mean)}).toReal ≤ δ := by
  classical
  have hqpos : 0 < q := by linarith
  set w := wVec hJ c σ2
  have hw_pos : ∀ k, 0 < w k := fun k => wVec_pos hJ hc hσ k
  set H := (headIdx (K := K) m).image perm
  set T := (tailIdx (K := K) m).image perm
  set q_ord := max q (Real.log (4 / δ))
  let n1 : Fin K → ℕ := fun k => n k / 2
  let n2 : Fin K → ℕ := fun k => n k - n1 k
  have hn_sum : ∀ k, n1 k + n2 k = n k := fun k => by dsimp only [n1, n2]; omega
  let hL := Nat.ceil (2 * q_ord)
  let L := 2 * hL + 1
  let g1 : Fin K → ℕ := fun k => n1 k / L
  let hM := Nat.ceil (16 * Real.log (4 / δ))
  let M := 2 * hM + 1
  let m2 : Fin K → ℕ := fun k => n2 k / M
  let a : Fin K → ℝ := fun k => Real.sqrt (w k / (cStar hJ c σ2 k * (n k : ℝ)))
  let τ : Fin K → ℝ := fun k => Real.sqrt (σ2 k (jStar hJ c σ2 k)) * Real.sqrt ((n k : ℝ) / q)
  set ε := 0.01 * Psi (.finite q hq1) δ B w perm
  have hε_pos : 0 < ε := mul_pos (by norm_num) (Psi_pos hK (.finite q hq1) hδ0 hδ4 hBpos hw_pos perm)
  let split12 : ((k : Fin K) → Fin (n k) → ℝ) →
      ((k : Fin K) → Fin (n1 k) → ℝ) × ((k : Fin K) → Fin (n2 k) → ℝ) :=
    fun X =>
      (fun k i => X k ⟨i.1, by have hi := i.2; have hs := hn_sum k; omega⟩,
       fun k i => X k ⟨n1 k + i.1, by have hi := i.2; have hs := hn_sum k; omega⟩)
  let sTilde_of : ((k : Fin K) → Fin (n1 k) → ℝ) → (Fin K → ℝ) := fun X1 k =>
    if k ∈ T then
      clipIcc R (coordMoMEst hL (g1 k) (fun t => X1 k ⟨t.1, lt_of_lt_of_le t.2 (Nat.mul_div_le (n1 k) L)⟩))
    else 0
  let Z_of : (Fin K → ℝ) → ((k : Fin K) → Fin (n2 k) → ℝ) → (Fin M → (Fin K → ℝ)) :=
    fun s0 X2 b k =>
      if hk : k ∈ T then
        (1 / (m2 k : ℝ)) * ∑ i : Fin (m2 k),
          clip2 (s0 k) (τ k) (X2 k ⟨b.1 * m2 k + i.1,
            lt_of_lt_of_le (calc b.1 * m2 k + i.1 < b.1 * m2 k + m2 k := Nat.add_lt_add_left i.2 _
              _ = (b.1 + 1) * m2 k := by rw [Nat.add_mul, one_mul]
              _ ≤ M * m2 k := Nat.mul_le_mul_right _ b.2) (hM_cond k hk).2.2.1⟩)
      else 0
  let est_T2 : (Fin K → ℝ) → ((k : Fin K) → Fin (n2 k) → ℝ) → (Fin K → ℝ) :=
    fun s0 X2 => lmEst q hq1 T R ε hM (Z_of s0 X2)
  let est : ((k : Fin K) → Fin (n k) → ℝ) → (Fin K → ℝ) := fun X k =>
    if k ∈ H then est_H X k else est_T2 (sTilde_of (split12 X).1) (split12 X).2 k
  have hsplit_meas : Measurable split12 :=
    (measurable_pi_lambda _ fun k => measurable_pi_lambda _ fun _ =>
      (measurable_pi_apply _).comp (measurable_pi_apply k)).prodMk
    (measurable_pi_lambda _ fun k => measurable_pi_lambda _ fun _ =>
      (measurable_pi_apply _).comp (measurable_pi_apply k))
  have hsTilde_meas : Measurable sTilde_of := by
    refine measurable_pi_lambda _ fun k => ?_
    dsimp only [sTilde_of]; split_ifs
    · exact (measurable_clipIcc R).comp ((measurable_coordMoMEst hL (g1 k)).comp
        (measurable_pi_lambda _ fun _ => (measurable_pi_apply _).comp (measurable_pi_apply k)))
    · exact measurable_const
  have hZ_joint_meas : Measurable (fun p : (Fin K → ℝ) × ((k : Fin K) → Fin (n2 k) → ℝ) => Z_of p.1 p.2) := by
    refine measurable_pi_lambda _ fun b => measurable_pi_lambda _ fun k => ?_
    dsimp only [Z_of]; split_ifs with hk
    · refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ => ?_)
      let idx : Fin (n2 k) := ⟨b.1 * m2 k + i.1,
        lt_of_lt_of_le (calc b.1 * m2 k + i.1 < b.1 * m2 k + m2 k := Nat.add_lt_add_left i.2 _
          _ = (b.1 + 1) * m2 k := by rw [Nat.add_mul, one_mul]
          _ ≤ M * m2 k := Nat.mul_le_mul_right _ b.2) (hM_cond k hk).2.2.1⟩
      have h1 : Measurable (fun p : (Fin K → ℝ) × ((k : Fin K) → Fin (n2 k) → ℝ) => p.1 k) :=
        (measurable_pi_apply k).comp measurable_fst
      have h2 : Measurable (fun p : (Fin K → ℝ) × ((k : Fin K) → Fin (n2 k) → ℝ) => p.2 k idx) :=
        (measurable_pi_apply idx).comp
          ((measurable_pi_apply (X := fun k : Fin K => Fin (n2 k) → ℝ) k).comp measurable_snd)
      exact (measurable_clip2 (τ k)).comp (h1.prodMk h2)
    · exact measurable_const
  have hestT2_joint_meas : Measurable (fun p : (Fin K → ℝ) × ((k : Fin K) → Fin (n2 k) → ℝ) => est_T2 p.1 p.2) :=
    (measurable_lmEst q hq1 T R ε hM).comp hZ_joint_meas
  have hest_meas : Measurable est := by
    have hT2X : Measurable (fun X => est_T2 (sTilde_of (split12 X).1) (split12 X).2) :=
      measurable_comp₂ (f := est_T2) hestT2_joint_meas
        (hsTilde_meas.comp (measurable_fst.comp hsplit_meas)) (measurable_snd.comp hsplit_meas)
    refine measurable_pi_lambda _ fun k => ?_
    by_cases hk : k ∈ H
    · have : (fun X => est X k) = fun X => est_H X k := by ext X; simp [est, hk]
      rw [this]; exact (measurable_pi_apply k).comp hestH_meas
    · have : (fun X => est X k) = fun X => est_T2 (sTilde_of (split12 X).1) (split12 X).2 k := by
        ext X; simp [est, hk]
      rw [this]; exact (measurable_pi_apply k).comp hT2X
  refine ⟨est, hest_meas, fun P => ?_⟩
  set μ_X := Measure.pi (fun k : Fin K => Measure.pi (fun _ : Fin (n k) => P.law k (jStar hJ c σ2 k)))
  set μ1 := Measure.pi (fun k : Fin K => Measure.pi (fun _ : Fin (n1 k) => P.law k (jStar hJ c σ2 k)))
  set μ2 := Measure.pi (fun k : Fin K => Measure.pi (fun _ : Fin (n2 k) => P.law k (jStar hJ c σ2 k)))
  have hsplit_mp : μ_X.map split12 = μ1.prod μ2 :=
    measurePreserving_pi_split2 n n1 n2 hn_sum (fun k => P.law k (jStar hJ c σ2 k))
  set r_H := (2 / Real.sqrt (B / 6)) *
    (4 * E_head_inf w perm m +
      Real.sqrt (20 * Real.log (1 / δ)) * Real.sqrt (∑ i ∈ headIdx (K := K) m, w (perm i)))
  set r_T1 := 0.06 * Real.sqrt q * lpNormOn (.finite q hq1) T a
  set r_T2 := 32 * Real.sqrt (M : ℝ) * lpNormOn .infty T a +
    2240 * Real.sqrt q * lpNormOn (.finite q hq1) T a + ε
  let μ_clip : (Fin K → ℝ) → (Fin K → ℝ) := fun s0 k =>
    ∫ x, clip2 (s0 k) (τ k) x ∂(P.law k (jStar hJ c σ2 k))
  let W_of : ((k : Fin K) → Fin (n1 k) → ℝ) → (Fin K → ℝ) := fun X1 k =>
    if τ k < |sTilde_of X1 k - P.mean k| then |sTilde_of X1 k - P.mean k| else 0
  let E_H : Set ((k : Fin K) → Fin (n k) → ℝ) :=
    {X | r_H < lpNormOn .infty H (est_H X - P.mean)}
  let E_1 : Set ((k : Fin K) → Fin (n k) → ℝ) :=
    {X | r_T1 < lpNormOn (.finite q hq1) T (W_of (split12 X).1)}
  let E_2 : Set ((k : Fin K) → Fin (n k) → ℝ) :=
    {X | r_T2 < lpNormOn (.finite q hq1) T (est_T2 (sTilde_of (split12 X).1) (split12 X).2 -
      μ_clip (sTilde_of (split12 X).1))}
  have hprob_H : μ_X.real E_H ≤ δ / 2 := hfail_H P
  have hprob_1 : μ_X.real E_1 ≤ δ / 4 := by
    have hmeas_E1_on1 : MeasurableSet {X1 : (k : Fin K) → Fin (n1 k) → ℝ |
        r_T1 < lpNormOn (.finite q hq1) T (W_of X1)} := by
      have hW_vec_meas : Measurable W_of := measurable_pi_lambda _ fun k =>
        Measurable.ite (measurableSet_lt measurable_const (continuous_abs.measurable.comp
          (((measurable_pi_apply k).comp hsTilde_meas).sub measurable_const)))
          (continuous_abs.measurable.comp (((measurable_pi_apply k).comp hsTilde_meas).sub measurable_const))
          measurable_const
      exact measurableSet_lt measurable_const ((continuous_lpNormOn (.finite q hq1) T).measurable.comp hW_vec_meas)
    have hprob_eq1 : μ_X E_1 = μ1 {X1 | r_T1 < lpNormOn (.finite q hq1) T (W_of X1)} := by
      have hfst_mp : μ_X.map (Prod.fst ∘ split12) = μ1 := by
        rw [← Measure.map_map measurable_fst hsplit_meas, hsplit_mp, Measure.map_fst_prod, measure_univ, one_smul]
      rw [← hfst_mp, Measure.map_apply (measurable_fst.comp hsplit_meas) hmeas_E1_on1]
      rfl
    simp only [Measure.real, hprob_eq1]
    exact stage1_tail_fail_prob hJ hR hδ0 hδ4 hq1 hq2 hc hσ T hT_ne n P hn_tail_min
  have hprob_2 : μ_X.real E_2 ≤ δ / 4 := by
    let E2_prod : Set (((k : Fin K) → Fin (n1 k) → ℝ) × ((k : Fin K) → Fin (n2 k) → ℝ)) :=
      {p | r_T2 < lpNormOn (.finite q hq1) T (est_T2 (sTilde_of p.1) p.2 - μ_clip (sTilde_of p.1))}
    have hμclip_meas : Measurable μ_clip := by
      refine measurable_pi_lambda _ fun k => ?_
      have hcont := clip2_mean_continuous (ν := P.law k (jStar hJ c σ2 k)) (tau := τ k)
        (by dsimp only [τ]; positivity)
      exact hcont.measurable.comp (measurable_pi_apply k)
    have hE2_prod_meas : MeasurableSet E2_prod := by
      have hm1 : Measurable (fun p : ((k : Fin K) → Fin (n1 k) → ℝ) × ((k : Fin K) → Fin (n2 k) → ℝ) =>
          est_T2 (sTilde_of p.1) p.2) :=
        measurable_comp₂ (f := est_T2) hestT2_joint_meas (hsTilde_meas.comp measurable_fst) measurable_snd
      exact measurableSet_lt measurable_const ((continuous_lpNormOn (.finite q hq1) T).measurable.comp
        (hm1.sub (hμclip_meas.comp (hsTilde_meas.comp measurable_fst))))
    have hE2_eq : μ_X E_2 = (μ1.prod μ2) E2_prod := by
      rw [← hsplit_mp, Measure.map_apply hsplit_meas hE2_prod_meas]; rfl
    have hslice_le : ∀ X1, μ2 (Prod.mk X1 ⁻¹' E2_prod) ≤ ENNReal.ofReal (δ / 4) := by
      intro X1
      have hs0 : ∀ k ∈ T, sTilde_of X1 k ∈ Set.Icc 0 R := fun k hk => by
        dsimp only [sTilde_of]; rw [if_pos hk]; exact clipIcc_mem hR.le
      have hst2 := stage2_fixed_pilot_bound hJ hR hδ0 hδ4 hq1 hq2 hε_pos hc hσ T hT_ne n n2 m2 P
        (sTilde_of X1) hs0 hM_cond
      have hst2' : (μ2 (Prod.mk X1 ⁻¹' E2_prod)).toReal ≤ δ / 4 := by
        refine le_trans (le_of_eq (congrArg ENNReal.toReal (congrArg μ2 ?_))) hst2
        ext X2
        refine iff_of_eq (congrArg (fun z => r_T2 < lpNormOn (.finite q hq1) T (lmEst q hq1 T R ε hM z - μ_clip (sTilde_of X1))) ?_)
        ext b k; dsimp only [Z_of]; split_ifs <;> simp [τ]
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ2 _)]
      exact ENNReal.ofReal_le_ofReal hst2'
    have hprod_le : (μ1.prod μ2) E2_prod ≤ ENNReal.ofReal (δ / 4) := by
      rw [Measure.prod_apply hE2_prod_meas]
      calc ∫⁻ X1, μ2 (Prod.mk X1 ⁻¹' E2_prod) ∂μ1
          ≤ ∫⁻ _X1, ENNReal.ofReal (δ / 4) ∂μ1 := lintegral_mono hslice_le
        _ = ENNReal.ofReal (δ / 4) := by simp
    simp only [Measure.real, hE2_eq]
    exact ENNReal.toReal_le_of_le_ofReal (by linarith only [hδ0]) hprod_le
  have hrad_total : Real.exp 1 * r_H + r_T2 + (Real.sqrt q * lpNormOn (.finite q hq1) T a + 3 * r_T1) ≤
      5600 * Psi (.finite q hq1) δ B w perm :=
    gt2_tail_rad_arith hK hBpos hδ0 hδ4 hq1 hq2 hw_pos perm m hE_head hM_le
      (lpNormOn_nonneg .infty T a) ha_T_lp ha_T_inf
  have hsub_union : {X : (k : Fin K) → Fin (n k) → ℝ |
      5600 * Psi (.finite q hq1) δ B w perm < lpNorm (.finite q hq1) (est X - P.mean)} ⊆
      E_H ∪ (E_1 ∪ E_2) := by
    intro X hX
    by_contra hnot
    simp only [Set.mem_union, not_or, E_H, E_1, E_2, Set.mem_setOf_eq, not_lt] at hnot
    obtain ⟨hH_ok, h1_ok, h2_ok⟩ := hnot
    have hH_err : lpNormOn (.finite q hq1) H (est X - P.mean) ≤ Real.exp 1 * r_H := by
      have heq_H : lpNormOn (.finite q hq1) H (est X - P.mean) =
          lpNormOn (.finite q hq1) H (est_H X - P.mean) := by
        dsimp only [lpNormOn]; congr 1
        refine sum_congr rfl fun k hk => by simp [est, hk]
      rw [heq_H]
      calc lpNormOn (.finite q hq1) H (est_H X - P.mean)
          ≤ (H.card : ℝ) ^ (1 / q) * lpNormOn .infty H (est_H X - P.mean) :=
            lpNormOn_le_card_rpow_mul_infty hq1 H _
        _ ≤ Real.exp 1 * r_H := by
            rw [hH_card]
            exact mul_le_mul hm_rpow_le hH_ok (lpNormOn_nonneg _ _ _) (Real.exp_pos 1).le
    have hT_err : lpNormOn (.finite q hq1) T (est X - P.mean) ≤
        r_T2 + (Real.sqrt q * lpNormOn (.finite q hq1) T a + 3 * r_T1) := by
      have hH_disj : ∀ k ∈ T, k ∉ H := by
        intro k hkT hkH
        obtain ⟨i1, hi1, rfl⟩ := Finset.mem_image.mp hkT
        obtain ⟨i2, hi2, heq⟩ := Finset.mem_image.mp hkH
        have hi_eq := perm.injective heq
        subst hi_eq
        have := (Finset.mem_filter.mp hi1).2; have := (Finset.mem_filter.mp hi2).2; omega
      have heq_T : lpNormOn (.finite q hq1) T (est X - P.mean) =
          lpNormOn (.finite q hq1) T (est_T2 (sTilde_of (split12 X).1) (split12 X).2 - P.mean) := by
        dsimp only [lpNormOn]; congr 1
        refine sum_congr rfl fun k hk => by simp [est, hH_disj k hk]
      rw [heq_T]
      have htri := lpNormOn_sub_le_add (.finite q hq1) T
        (est_T2 (sTilde_of (split12 X).1) (split12 X).2)
        (μ_clip (sTilde_of (split12 X).1)) P.mean
      have hbias_norm : lpNormOn (.finite q hq1) T (μ_clip (sTilde_of (split12 X).1) - P.mean) ≤
          Real.sqrt q * lpNormOn (.finite q hq1) T a + 3 * r_T1 := by
        have hcoord_bias : ∀ k ∈ T, |μ_clip (sTilde_of (split12 X).1) k - P.mean k| ≤
            |(Real.sqrt q * a k) + 3 * W_of (split12 X).1 k| := by
          intro k hk
          have hs0 : sTilde_of (split12 X).1 k ∈ Set.Icc 0 R := by
            dsimp only [sTilde_of]; rw [if_pos hk]; exact clipIcc_mem hR.le
          have hτk_pos : 0 < τ k := mul_pos (Real.sqrt_pos.mpr (hσ k _))
            (Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr (hM_cond k hk).1) hqpos))
          have hb := (clip2_stats hs0 hτk_pos (P.support_Icc k (jStar hJ c σ2 k))
            (P.mean_eq k (jStar hJ c σ2 k)) (P.var_eq k (jStar hJ c σ2 k))).2.2.2.2
          have hστ : σ2 k (jStar hJ c σ2 k) / τ k = Real.sqrt q * a k := by
            dsimp only [τ, a, w]
            rw [← cStar_mul_sigma2_eq_wVec hJ c σ2 k]
            have hcne : cStar hJ c σ2 k ≠ 0 := (cStar_pos hJ hc σ2 k).ne'
            have hn_rpos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (hM_cond k hk).1
            rw [show cStar hJ c σ2 k * σ2 k (jStar hJ c σ2 k) / (cStar hJ c σ2 k * (n k : ℝ)) =
                σ2 k (jStar hJ c σ2 k) / (n k : ℝ) by field_simp,
              Real.sqrt_div (hσ k _).le, Real.sqrt_div hn_rpos.le]
            have hsqσ : Real.sqrt (σ2 k (jStar hJ c σ2 k)) * Real.sqrt (σ2 k (jStar hJ c σ2 k)) =
                σ2 k (jStar hJ c σ2 k) := Real.mul_self_sqrt (hσ k _).le
            have hsqσ_ne : Real.sqrt (σ2 k (jStar hJ c σ2 k)) ≠ 0 := (Real.sqrt_pos.mpr (hσ k _)).ne'
            have hsqn_ne : Real.sqrt (n k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_rpos).ne'
            have hsqq_ne : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hqpos).ne'
            field_simp
            exact (Real.sq_sqrt (hσ k _).le).symm
          rw [hστ] at hb
          have hnn : 0 ≤ Real.sqrt q * a k + 3 * W_of (split12 X).1 k :=
            add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
              (mul_nonneg (by norm_num) (by dsimp only [W_of]; split_ifs <;> [exact abs_nonneg _; exact le_rfl]))
          rw [abs_of_nonneg hnn]; exact hb
        calc lpNormOn (.finite q hq1) T (μ_clip (sTilde_of (split12 X).1) - P.mean)
            ≤ lpNormOn (.finite q hq1) T ((fun k => Real.sqrt q * a k) + (fun k => 3 * W_of (split12 X).1 k)) :=
              lpNormOn_mono_abs (.finite q hq1) T hcoord_bias
          _ ≤ lpNormOn (.finite q hq1) T (fun k => Real.sqrt q * a k) +
              lpNormOn (.finite q hq1) T (fun k => 3 * W_of (split12 X).1 k) :=
              lpNormOn_add_le (.finite q hq1) T _ _
          _ = Real.sqrt q * lpNormOn (.finite q hq1) T a +
              3 * lpNormOn (.finite q hq1) T (W_of (split12 X).1) := by
              rw [lpNormOn_smul, lpNormOn_smul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (by norm_num)]
          _ ≤ Real.sqrt q * lpNormOn (.finite q hq1) T a + 3 * r_T1 := by linarith only [h1_ok]
      linarith only [htri, h2_ok, hbias_norm]
    have htot : lpNorm (.finite q hq1) (est X - P.mean) ≤
        lpNormOn (.finite q hq1) H (est X - P.mean) + lpNormOn (.finite q hq1) T (est X - P.mean) := by
      unfold lpNorm; rw [← hHT_union]; exact lpNormOn_union_le (.finite q hq1) H T _
    simp only [Set.mem_setOf_eq] at hX
    linarith only [htot, hH_err, hT_err, hrad_total, hX]
  have hunion_le : (μ_X {X | 5600 * Psi (.finite q hq1) δ B w perm <
      lpNorm (.finite q hq1) (est X - P.mean)}).toReal ≤
      μ_X.real E_H + μ_X.real E_1 + μ_X.real E_2 := by
    have h1 : μ_X {X | 5600 * Psi (.finite q hq1) δ B w perm < lpNorm (.finite q hq1) (est X - P.mean)} ≤
        μ_X E_H + (μ_X E_1 + μ_X E_2) :=
      le_trans (measure_mono hsub_union) (le_trans (measure_union_le _ _)
        (add_le_add_left (measure_union_le _ _) _))
    have hne : μ_X E_H + (μ_X E_1 + μ_X E_2) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩⟩
    have h2 := ENNReal.toReal_mono hne h1
    rw [ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h2
    simp only [Measure.real] at *; linarith only [h2]
  linarith only [hunion_le, hprob_H, hprob_1, hprob_2]

lemma upper_bound_gt2_with_tail {K J : ℕ} (hK : 0 < K) (hJ : 0 < J)
    {R B δ q : ℝ} (hR : 0 < R) (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hq1 : 1 ≤ q) (hq2 : 2 < q)
    {c : Fin J → ℝ} (hc : ∀ j, 0 < c j)
    {σ2 : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ2 k j)
    (perm : Equiv.Perm (Fin K))
    (hB : LargeBudget hJ (.finite q hq1) δ B c σ2 perm)
    (hT_empty : tailIdx (K := K) (min K (Nat.floor (Real.exp q))) ≠ ∅) :
    Q_minimax hJ R B c σ2 (.finite q hq1) δ ≤
      5600 * Psi (.finite q hq1) δ B (wVec hJ c σ2) perm := by
  classical
  have hBpos : 0 < B := largeBudget_pos hK hJ hδ0 hδ4 hc σ2 (.finite q hq1) perm hB
  have hqpos : 0 < q := by linarith
  have hlog_pos : 0 < Real.log (1 / δ) := log_inv_delta_pos hδ0 hδ4
  set w := wVec hJ c σ2
  have hw_pos : ∀ k, 0 < w k := fun k => wVec_pos hJ hc hσ k
  let m := min K (Nat.floor (Real.exp q))
  have hexp_ge2 : (2 : ℝ) ≤ Real.exp q := by
    have h1 : Real.exp 1 ≤ Real.exp q := Real.exp_le_exp.mpr (by linarith)
    linarith [exp_one_gt]
  have hm_ge1 : 1 ≤ m := by
    refine le_min hK ?_
    exact Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr (by linarith)).ne'
  have hm_leK : m ≤ K := min_le_left _ _
  have hm_exp : (m : ℝ) ≤ Real.exp q :=
    le_trans (Nat.cast_le.mpr (min_le_right _ _)) (Nat.floor_le (Real.exp_pos q).le)
  have hm_rpow_le : (m : ℝ) ^ (1 / q) ≤ Real.exp 1 := by
    calc (m : ℝ) ^ (1 / q) ≤ (Real.exp q) ^ (1 / q) := rpow_le_rpow (Nat.cast_nonneg _) hm_exp (by positivity)
      _ = Real.exp (q * (1 / q)) := (Real.exp_mul q (1 / q)).symm
      _ = Real.exp 1 := by rw [mul_one_div_cancel hqpos.ne']
  have hH_card : ((headIdx (K := K) m).image perm).card = m := by
    rw [Finset.card_image_of_injective _ perm.injective]
    have hbij : (headIdx (K := K) m).card = (Finset.range m).card := by
      refine Finset.card_bij (fun i _ => i.1) (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun i₁ _ i₂ _ h => Fin.ext h) (fun r hr => ⟨⟨r, lt_of_lt_of_le (Finset.mem_range.mp hr) hm_leK⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩)
    rw [hbij, Finset.card_range]
  have hC_eq : C_func (.finite q hq1) w = Real.sqrt (∑ k : Fin K, w k) := by
    dsimp only [C_func]; rw [if_neg (not_le.mpr hq2)]
  have hE_head := E_head_inf_le_E_func_gt2 hq1 hq2 hw_pos perm m hm_exp
  have hlog_head_le : ∀ i ∈ headIdx (K := K) m,
      Real.log (Real.exp 1 * ((i.1 : ℝ) + 1)) ≤ (3 / 2) * lam (.finite q hq1) i.1 := by
    intro i hi
    have hi_lt : i.1 < m := (Finset.mem_filter.mp hi).2
    have hi1_le : (i.1 : ℝ) + 1 ≤ Real.exp q := by
      have : ((i.1 + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hi_lt
      push_cast at this; linarith
    have hlog1 : Real.log (Real.exp 1 * ((i.1 : ℝ) + 1)) ≤ 1 + q := by
      rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
      have h2 : Real.log ((i.1 : ℝ) + 1) ≤ q :=
        (Real.log_le_log (by positivity) hi1_le).trans (by rw [Real.log_exp])
      linarith
    dsimp only [lam]
    rcases le_total q (Real.log (Real.exp 1 * ((i.1 : ℝ) + 1))) with hle | hge
    · rw [min_eq_left hle]; linarith
    · rw [min_eq_right hge]; linarith [one_le_log_exp_mul_succ i.1]
  have hTidx_ne : (tailIdx (K := K) m).Nonempty := Finset.nonempty_iff_ne_empty.mpr hT_empty
  · -- Subcase 3b body
    set H := (headIdx (K := K) m).image perm
    set T := (tailIdx (K := K) m).image perm
    have hT_ne : T.Nonempty := hTidx_ne.image perm
    have hHT_union : H ∪ T = Finset.univ := by
      ext k; simp only [H, T, Finset.mem_union, Finset.mem_image, headIdx, tailIdx,
        Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases lt_or_ge (perm.symm k).1 m with hlt | hge
      · exact Or.inl ⟨perm.symm k, hlt, perm.apply_symm_apply k⟩
      · exact Or.inr ⟨perm.symm k, hge, perm.apply_symm_apply k⟩
    have hm_ltK : m < K := by
      obtain ⟨i, hi⟩ := hTidx_ne
      have : m ≤ i.1 := (Finset.mem_filter.mp hi).2
      omega
    have hm_eq_floor : m = Nat.floor (Real.exp q) := by
      dsimp only [m]
      have hle : Nat.floor (Real.exp q) ≤ K := by
        by_contra hgt
        have hKlt : K < Nat.floor (Real.exp q) := not_le.mp hgt
        have : min K (Nat.floor (Real.exp q)) = K := min_eq_left hKlt.le
        omega
      exact min_eq_right hle
    have hlam_tail : ∀ i ∈ tailIdx (K := K) m, lam (.finite q hq1) i.1 = q := by
      intro i hi
      have hmi : m ≤ i.1 := (Finset.mem_filter.mp hi).2
      have hexp_lt : Real.exp q < (i.1 : ℝ) + 1 := by
        have h1 : Real.exp q < (Nat.floor (Real.exp q) : ℝ) + 1 := Nat.lt_floor_add_one (Real.exp q)
        have h2 : (m : ℝ) ≤ (i.1 : ℝ) := Nat.cast_le.mpr hmi
        rw [← hm_eq_floor] at h1; linarith
      have hq_lt_log : q < Real.log (Real.exp 1 * ((i.1 : ℝ) + 1)) := by
        rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
        have h1 : q < Real.log ((i.1 : ℝ) + 1) := by
          rw [Real.lt_log_iff_exp_lt (by positivity)]; exact hexp_lt
        linarith
      dsimp only [lam]; exact min_eq_left hq_lt_log.le
    -- Parameters for Tail Stage 1 and Stage 2
    set q_ord := max q (Real.log (4 / δ))
    have hlog4δ_gt : 2.77 < Real.log (4 / δ) := by
      have h16 : (16 : ℝ) ≤ 4 / δ := by rw [le_div_iff₀ hδ0]; linarith
      have hlog16 : Real.log 16 ≤ Real.log (4 / δ) := Real.log_le_log (by norm_num) h16
      linarith [log_sixteen_gt]
    have hqord_gt : 2.77 < q_ord := lt_of_lt_of_le hlog4δ_gt (le_max_right _ _)
    have hqq : q ≤ q_ord := le_max_left _ _
    have hlog4δ_le_qord : Real.log (4 / δ) ≤ q_ord := le_max_right _ _
    have hlog4δ_le2 : Real.log (4 / δ) ≤ 2 * Real.log (1 / δ) := by
      have h4 : Real.log (4 / δ) = Real.log 4 + Real.log (1 / δ) := by
        rw [show 4 / δ = 4 * (1 / δ) by ring, Real.log_mul (by norm_num) (one_div_pos.mpr hδ0).ne']
      have hlog4_le : Real.log 4 ≤ Real.log (1 / δ) :=
        Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ0]; linarith)
      linarith
    have hqord_le : q_ord ≤ 2 * (q + Real.log (1 / δ)) := by
      refine max_le (by linarith) (by linarith)
    let N_min := Nat.ceil (128 * q_ord)
    have hNmin_le : (N_min : ℝ) ≤ 257 * (q + Real.log (1 / δ)) := by
      have hceil : (N_min : ℝ) < 128 * q_ord + 1 := Nat.ceil_lt_add_one (by linarith)
      linarith [hqord_le, hq2, hlog_pos]
    have hNmin_ge : 128 * q_ord ≤ (N_min : ℝ) := Nat.le_ceil _
    -- Budget allocations on H and T
    set denomH := ∑ r ∈ headIdx (K := K) m, (headBlockM r.1 (δ / 2) : ℝ) * w (perm r)
    have hhead_ne : (headIdx (K := K) m).Nonempty := ⟨⟨0, lt_of_lt_of_le hm_ge1 hm_leK⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_ge1⟩⟩
    have hdenomH_pos : 0 < denomH := by
      refine sum_pos (fun i _ => mul_pos ?_ (hw_pos _)) hhead_ne
      simp only [headBlockM]; positivity
    let bH : Fin K → ℝ := fun i => (B / 6) * ((headBlockM i.1 (δ / 2) : ℝ) * w (perm i) / denomH)
    let gH : Fin K → ℕ := fun i => 1 + Nat.floor (bH i / ((headBlockM i.1 (δ / 2) : ℝ) * cStar hJ c σ2 (perm i)))
    set ST1 := ∑ k ∈ T, (w k) ^ (q / (q + 2))
    set ST2 := ∑ k ∈ T, w k
    have hST1_pos : 0 < ST1 := sum_pos (fun k _ => rpow_pos_of_pos (hw_pos k) _) hT_ne
    have hST2_pos : 0 < ST2 := sum_pos (fun k _ => hw_pos k) hT_ne
    let bT1 : Fin K → ℝ := fun k => (B / 6) * (w k) ^ (q / (q + 2)) / ST1
    let bT2 : Fin K → ℝ := fun k => (B / 6) * w k / ST2
    have hbT1_pos : ∀ k, 0 < bT1 k := fun k => div_pos (mul_pos (by positivity) (rpow_pos_of_pos (hw_pos k) _)) hST1_pos
    have hbT2_pos : ∀ k, 0 < bT2 k := fun k => div_pos (mul_pos (by positivity) (hw_pos k)) hST2_pos
    let n : Fin K → ℕ := fun k =>
      if perm.symm k ∈ headIdx (K := K) m then
        headBlockM (perm.symm k).1 (δ / 2) * gH (perm.symm k)
      else N_min + Nat.floor ((bT1 k + bT2 k) / cStar hJ c σ2 k)
    -- Total budget check
    have hcost : ∑ k : Fin K, cStar hJ c σ2 k * (n k : ℝ) ≤ B := by
      have hsplit : ∑ k : Fin K, cStar hJ c σ2 k * (n k : ℝ) =
          (∑ i ∈ headIdx (K := K) m, cStar hJ c σ2 (perm i) * (n (perm i) : ℝ)) +
          (∑ i ∈ tailIdx (K := K) m, cStar hJ c σ2 (perm i) * (n (perm i) : ℝ)) := by
        have hperm := Fintype.sum_equiv perm.symm (fun k => cStar hJ c σ2 k * (n k : ℝ))
          (fun i => cStar hJ c σ2 (perm i) * (n (perm i) : ℝ)) (fun k => by simp)
        rw [hperm]
        have hun : headIdx (K := K) m ∪ tailIdx (K := K) m = Finset.univ := by
          ext i; simp only [headIdx, tailIdx, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, iff_true]; omega
        have hdj : Disjoint (headIdx (K := K) m) (tailIdx (K := K) m) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
        rw [← hun, Finset.sum_union hdj]
      rw [hsplit]
      have hH_cost : ∑ i ∈ headIdx (K := K) m, cStar hJ c σ2 (perm i) * (n (perm i) : ℝ) ≤
          (∑ i ∈ headIdx (K := K) m, cStar hJ c σ2 (perm i) * (headBlockM i.1 (δ / 2) : ℝ)) + B / 6 := by
        have hsum_bH : ∑ i ∈ headIdx (K := K) m, bH i = B / 6 := by
          dsimp only [bH]; rw [← Finset.mul_sum, ← Finset.sum_div]
          change (B / 6) * (denomH / denomH) = B / 6; rw [div_self hdenomH_pos.ne', mul_one]
        rw [← hsum_bH, ← Finset.sum_add_distrib]
        refine sum_le_sum fun i hi => ?_
        have hni : n (perm i) = headBlockM i.1 (δ / 2) * gH i := by simp [n, hi]
        rw [hni, Nat.cast_mul]
        have hMpos : (0 : ℝ) < (headBlockM i.1 (δ / 2) : ℝ) := by simp [headBlockM]; positivity
        have hcpos : 0 < cStar hJ c σ2 (perm i) := cStar_pos hJ hc σ2 _
        have hb_nn : 0 ≤ bH i :=
          mul_nonneg (by positivity) (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hw_pos _).le) hdenomH_pos.le)
        have hfl : (gH i : ℝ) ≤ 1 + bH i / ((headBlockM i.1 (δ / 2) : ℝ) * cStar hJ c σ2 (perm i)) := by
          dsimp only [gH]; push_cast
          linarith [Nat.floor_le (div_nonneg hb_nn (mul_pos hMpos hcpos).le)]
        have h1 := mul_le_mul_of_nonneg_left hfl (mul_pos hcpos hMpos).le
        have hlhs : cStar hJ c σ2 (perm i) * ((headBlockM i.1 (δ / 2) : ℝ) * (gH i : ℝ)) =
            (cStar hJ c σ2 (perm i) * (headBlockM i.1 (δ / 2) : ℝ)) * (gH i : ℝ) := by ring
        have hrhs : (cStar hJ c σ2 (perm i) * (headBlockM i.1 (δ / 2) : ℝ)) *
            (1 + bH i / ((headBlockM i.1 (δ / 2) : ℝ) * cStar hJ c σ2 (perm i))) =
            cStar hJ c σ2 (perm i) * (headBlockM i.1 (δ / 2) : ℝ) + bH i := by field_simp
        linarith
      have hT_cost : ∑ i ∈ tailIdx (K := K) m, cStar hJ c σ2 (perm i) * (n (perm i) : ℝ) ≤
          (∑ i ∈ tailIdx (K := K) m, cStar hJ c σ2 (perm i) * (N_min : ℝ)) + B / 3 := by
        have hsum_bT : ∑ i ∈ tailIdx (K := K) m, (bT1 (perm i) + bT2 (perm i)) = B / 3 := by
          have h1 : ∑ i ∈ tailIdx (K := K) m, bT1 (perm i) = ∑ k ∈ T, bT1 k := by
            symm; exact Finset.sum_image (fun _ _ _ _ h => perm.injective h)
          have h2 : ∑ i ∈ tailIdx (K := K) m, bT2 (perm i) = ∑ k ∈ T, bT2 k := by
            symm; exact Finset.sum_image (fun _ _ _ _ h => perm.injective h)
          rw [Finset.sum_add_distrib, h1, h2]
          have hb1 : ∑ k ∈ T, bT1 k = B / 6 := by
            dsimp only [bT1]; rw [← Finset.sum_div, ← Finset.mul_sum]
            change (B / 6) * ST1 / ST1 = B / 6; rw [mul_div_cancel_right₀ _ hST1_pos.ne']
          have hb2 : ∑ k ∈ T, bT2 k = B / 6 := by
            dsimp only [bT2]; rw [← Finset.sum_div, ← Finset.mul_sum]
            change (B / 6) * ST2 / ST2 = B / 6; rw [mul_div_cancel_right₀ _ hST2_pos.ne']
          linarith
        rw [← hsum_bT, ← Finset.sum_add_distrib]
        refine sum_le_sum fun i hi => ?_
        have hnotH : i ∉ headIdx (K := K) m := by
          simp only [headIdx, Finset.mem_filter, Finset.mem_univ, true_and]
          have := (Finset.mem_filter.mp hi).2; omega
        have hni : n (perm i) = N_min + Nat.floor ((bT1 (perm i) + bT2 (perm i)) / cStar hJ c σ2 (perm i)) := by
          simp [n, hnotH]
        rw [hni, Nat.cast_add]
        have hcpos : 0 < cStar hJ c σ2 (perm i) := cStar_pos hJ hc σ2 _
        have hfl := Nat.floor_le (div_nonneg (add_pos (hbT1_pos (perm i)) (hbT2_pos (perm i))).le hcpos.le)
        have hmul := mul_le_mul_of_nonneg_left hfl hcpos.le
        rw [mul_div_cancel₀ _ hcpos.ne'] at hmul
        linarith only [hmul]
      have hbase : (∑ i ∈ headIdx (K := K) m, cStar hJ c σ2 (perm i) * (headBlockM i.1 (δ / 2) : ℝ)) +
          (∑ i ∈ tailIdx (K := K) m, cStar hJ c σ2 (perm i) * (N_min : ℝ)) ≤ B / 2 := by
        have hH_b : ∑ i ∈ headIdx (K := K) m, cStar hJ c σ2 (perm i) * (headBlockM i.1 (δ / 2) : ℝ) ≤
            257 * ∑ i ∈ headIdx (K := K) m, cStar hJ c σ2 (perm i) * (lam (.finite q hq1) i.1 + Real.log (1 / δ)) := by
          rw [Finset.mul_sum]
          refine sum_le_sum fun i hi => ?_
          have hMle := headBlockM_le (idx := i.1) hδ0 hδ4 le_rfl (by linarith only [hδ4])
          have hll := hlog_head_le i hi
          have hcpos := (cStar_pos hJ hc σ2 (perm i)).le
          have hlam1 := one_le_lam (.finite q hq1) i.1
          have hbound : (headBlockM i.1 (δ / 2) : ℝ) ≤ 257 * (lam (.finite q hq1) i.1 + Real.log (1 / δ)) := by
            linarith only [hMle, hll, hlog_pos, hlam1]
          calc cStar hJ c σ2 (perm i) * (headBlockM i.1 (δ / 2) : ℝ)
              ≤ cStar hJ c σ2 (perm i) * (257 * (lam (.finite q hq1) i.1 + Real.log (1 / δ))) :=
                mul_le_mul_of_nonneg_left hbound hcpos
            _ = 257 * (cStar hJ c σ2 (perm i) * (lam (.finite q hq1) i.1 + Real.log (1 / δ))) := by ring
        have hT_b : ∑ i ∈ tailIdx (K := K) m, cStar hJ c σ2 (perm i) * (N_min : ℝ) ≤
            257 * ∑ i ∈ tailIdx (K := K) m, cStar hJ c σ2 (perm i) * (lam (.finite q hq1) i.1 + Real.log (1 / δ)) := by
          rw [Finset.mul_sum]
          refine sum_le_sum fun i hi => ?_
          rw [hlam_tail i hi]
          have hcpos := (cStar_pos hJ hc σ2 (perm i)).le
          calc cStar hJ c σ2 (perm i) * (N_min : ℝ)
              ≤ cStar hJ c σ2 (perm i) * (257 * (q + Real.log (1 / δ))) :=
                mul_le_mul_of_nonneg_left hNmin_le hcpos
            _ = 257 * (cStar hJ c σ2 (perm i) * (q + Real.log (1 / δ))) := by ring
        have hun : headIdx (K := K) m ∪ tailIdx (K := K) m = Finset.univ := by
          ext i; simp only [headIdx, tailIdx, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, iff_true]; omega
        have hdj : Disjoint (headIdx (K := K) m) (tailIdx (K := K) m) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
        have hsum_all : (∑ i ∈ headIdx (K := K) m, cStar hJ c σ2 (perm i) * (lam (.finite q hq1) i.1 + Real.log (1 / δ))) +
            (∑ i ∈ tailIdx (K := K) m, cStar hJ c σ2 (perm i) * (lam (.finite q hq1) i.1 + Real.log (1 / δ))) =
            ∑ i : Fin K, cStar hJ c σ2 (perm i) * (lam (.finite q hq1) i.1 + Real.log (1 / δ)) := by
          rw [← Finset.sum_union hdj, hun]
        have hS_nn : 0 ≤ ∑ i : Fin K, cStar hJ c σ2 (perm i) * (lam (.finite q hq1) i.1 + Real.log (1 / δ)) :=
          sum_nonneg fun i _ => mul_nonneg (cStar_pos hJ hc σ2 _).le
            (by linarith only [hlog_pos, one_le_lam (.finite q hq1) i.1])
        unfold LargeBudget at hB
        linarith only [hH_b, hT_b, hsum_all, hB, hS_nn]
      linarith only [hH_cost, hT_cost, hbase]
    -- Tail variance dominance
    let a : Fin K → ℝ := fun k => Real.sqrt (w k / (cStar hJ c σ2 k * (n k : ℝ)))
    have hn_tail_ge : ∀ k ∈ T, N_min ≤ n k ∧ bT1 k + bT2 k < cStar hJ c σ2 k * (n k : ℝ) := by
      intro k hk
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
      have hnotH : i ∉ headIdx (K := K) m := by
        simp only [headIdx, Finset.mem_filter, Finset.mem_univ, true_and]
        have := (Finset.mem_filter.mp hi).2; omega
      have hni : n (perm i) = N_min + Nat.floor ((bT1 (perm i) + bT2 (perm i)) / cStar hJ c σ2 (perm i)) := by
        simp [n, hnotH]
      refine ⟨by rw [hni]; exact Nat.le_add_right _ _, ?_⟩
      have hN1 : 1 ≤ N_min := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
      have hcpos : 0 < cStar hJ c σ2 (perm i) := cStar_pos hJ hc σ2 _
      have hlt : (bT1 (perm i) + bT2 (perm i)) / cStar hJ c σ2 (perm i) < (n (perm i) : ℝ) := by
        rw [hni, Nat.cast_add]
        have hN1r : (1 : ℝ) ≤ (N_min : ℝ) := Nat.one_le_cast.mpr hN1
        linarith [Nat.lt_floor_add_one ((bT1 (perm i) + bT2 (perm i)) / cStar hJ c σ2 (perm i))]
      have hmul := (div_lt_iff₀ hcpos).mp hlt
      linarith
    obtain ⟨ha_T_lp, ha_T_inf⟩ := gt2_tail_var_bounds hJ hBpos hq1 hq2 hc hσ perm m hTidx_ne hlam_tail n
      (fun k hk => (hn_tail_ge k hk).2)
    -- Build Head estimator via lemma_U4 (with δ_H = δ / 2, B_H = B / 6)
    obtain ⟨est_H, hestH_meas, hfail_H⟩ := lemma_U4 (K := K) (J := J) hJ (R := R) (δ := δ) (δ_H := δ / 2)
      (B_H := B / 6) hδ0 hδ4 le_rfl (by linarith only [hδ4]) (by linarith only [hδ0]) (by linarith only [hBpos])
      hc hσ perm m hm_ge1 hm_leK n
      (fun i hi => by simp [n, hi, gH, bH, denomH, w])
    -- Build Tail Stage 1 & Stage 2 estimators
    let n1 : Fin K → ℕ := fun k => n k / 2
    let n2 : Fin K → ℕ := fun k => n k - n1 k
    have hn_sum : ∀ k, n1 k + n2 k = n k := fun k => by dsimp only [n1, n2]; omega
    let hL := Nat.ceil (2 * q_ord)
    let L := 2 * hL + 1
    let g1 : Fin K → ℕ := fun k => n1 k / L
    let hM := Nat.ceil (16 * Real.log (4 / δ))
    let M := 2 * hM + 1
    let m2 : Fin K → ℕ := fun k => n2 k / M
    have hM_le : (M : ℝ) ≤ 67 * Real.log (1 / δ) := by
      have hceil : (hM : ℝ) < 16 * Real.log (4 / δ) + 1 := Nat.ceil_lt_add_one (by linarith only [hlog4δ_gt])
      have hMdef : (M : ℝ) = 2 * (hM : ℝ) + 1 := by simp [M]
      linarith only [hceil, hMdef, hlog4δ_gt, hlog4δ_le2]
    have hM_le_qord : (M : ℝ) ≤ 33.1 * q_ord := by
      have hceil : (hM : ℝ) < 16 * Real.log (4 / δ) + 1 := Nat.ceil_lt_add_one (by linarith only [hlog4δ_gt])
      have hMdef : (M : ℝ) = 2 * (hM : ℝ) + 1 := by simp [M]
      linarith only [hceil, hMdef, hlog4δ_gt, hlog4δ_le_qord]
    have hM_cond : ∀ k ∈ T, 0 < n k ∧ 0 < m2 k ∧ M * m2 k ≤ n2 k ∧ (n k : ℝ) / 4 ≤ ((M * m2 k : ℕ) : ℝ) := by
      intro k hk
      have hnk_ge : 128 * q_ord ≤ (n k : ℝ) := le_trans hNmin_ge (Nat.cast_le.mpr (hn_tail_ge k hk).1)
      have hnk_pos : 0 < n k := by
        have : (0 : ℝ) < (n k : ℝ) := by linarith only [hnk_ge, hqord_gt]
        exact Nat.cast_pos.mp this
      have hn2_ge : (n k : ℝ) / 2 ≤ (n2 k : ℝ) := by
        have : n k ≤ 2 * n2 k := by dsimp only [n1, n2]; omega
        have : (n k : ℝ) ≤ 2 * (n2 k : ℝ) := by exact_mod_cast this
        linarith only [this]
      have hM_pos : 0 < M := by simp [M]
      have hM_lt_n2 : (M : ℝ) ≤ (n2 k : ℝ) := by linarith only [hM_le_qord, hnk_ge, hn2_ge, hqord_gt]
      have hm2_pos : 0 < m2 k := Nat.div_pos (by exact_mod_cast hM_lt_n2) hM_pos
      have hle : M * m2 k ≤ n2 k := Nat.mul_div_le (n2 k) M
      have hN4 : (n k : ℝ) / 4 ≤ ((M * m2 k : ℕ) : ℝ) := by
        have hlt : n2 k < (m2 k + 1) * M := by
          dsimp only [m2]; rw [Nat.add_mul, one_mul]; exact Nat.lt_div_mul_add hM_pos
        have hltr : (n2 k : ℝ) < ((m2 k : ℝ) + 1) * (M : ℝ) := by exact_mod_cast hlt
        have hm2_ge1 : (1 : ℝ) ≤ (m2 k : ℝ) := Nat.one_le_cast.mpr hm2_pos
        have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
        have h2m : (n2 k : ℝ) ≤ 2 * ((M * m2 k : ℕ) : ℝ) := by
          push_cast; nlinarith only [hltr, hm2_ge1, hM_nn]
        linarith only [hn2_ge, h2m]
      exact ⟨hnk_pos, hm2_pos, hle, hN4⟩
    obtain ⟨est, hest_meas, hfail⟩ := gt2_tail_fail_prob hK hJ hR hδ0 hδ4 hq1 hq2 hBpos hc hσ perm m
      hH_card hm_rpow_le hE_head hT_ne hHT_union n
      (fun k hk => le_trans hNmin_ge (Nat.cast_le.mpr (hn_tail_ge k hk).1))
      hM_cond hM_le ha_T_lp ha_T_inf est_H hestH_meas hfail_H
    exact Q_minimax_le hJ (achievableRadius_of_packed_est hJ hc
      (mul_nonneg (by norm_num) (Psi_pos hK (.finite q hq1) hδ0 hδ4 hBpos hw_pos perm).le)
      n hcost est hest_meas hfail)

-- Section 5: Main Upper Bound Theorem (all p in [1, ∞])

lemma upper_bound_gt2 {K J : ℕ} (hK : 0 < K) (hJ : 0 < J)
    {R B δ q : ℝ} (hR : 0 < R) (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hq1 : 1 ≤ q) (hq2 : 2 < q)
    {c : Fin J → ℝ} (hc : ∀ j, 0 < c j)
    {σ2 : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ2 k j)
    (perm : Equiv.Perm (Fin K))
    (hB : LargeBudget hJ (.finite q hq1) δ B c σ2 perm) :
    Q_minimax hJ R B c σ2 (.finite q hq1) δ ≤
      5600 * Psi (.finite q hq1) δ B (wVec hJ c σ2) perm := by
  by_cases hT : tailIdx (K := K) (min K (Nat.floor (Real.exp q))) = ∅
  · exact upper_bound_gt2_no_tail hK hJ hδ0 hδ4 hq1 hq2 hc hσ perm hB hT
  · exact upper_bound_gt2_with_tail hK hJ hR hδ0 hδ4 hq1 hq2 hc hσ perm hB hT

theorem upper_bound {K J : ℕ} (hK : 0 < K) (hJ : 0 < J)
    {R B δ : ℝ} (hR : 0 < R) (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    {c : Fin J → ℝ} (hc : ∀ j, 0 < c j)
    {σ2 : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ2 k j)
    (p : LpParam) (perm : Equiv.Perm (Fin K))
    (hB : LargeBudget hJ p δ B c σ2 perm) :
    Q_minimax hJ R B c σ2 p δ ≤ 5600 * Psi p δ B (wVec hJ c σ2) perm := by
  cases p with
  | infty => exact upper_bound_infty hK hJ hδ0 hδ4 hc hσ perm hB
  | finite q hq1 =>
    by_cases hq2 : q ≤ 2
    · exact upper_bound_le2 hK hJ hR hδ0 hδ4 hq1 hq2 hc hσ perm hB
    · exact upper_bound_gt2 hK hJ hR hδ0 hδ4 hq1 (not_le.mp hq2) hc hσ perm hB

end

-- ============================================================================
-- Part 4A: Lower-Bound Families (Lemmas L1-L2), Trajectory Likelihood Ratios, and Lemma L3
-- ============================================================================

section
open Finset Real MeasureTheory ProbabilityTheory
open scoped ENNReal

lemma probReal_univ {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] :
    μ.real Set.univ = 1 := by
  simp [Measure.real]

lemma wVec_le_mul {K J : ℕ} (hJ : 0 < J) (c : Fin J → ℝ) (σ2 : Fin K → Fin J → ℝ)
    (k : Fin K) (j : Fin J) : wVec hJ c σ2 k ≤ c j * σ2 k j :=
  wVec_le hJ c σ2 k j

-- Section 1: Discrete 2-point and 3-point probability laws

def dirac2 (p0 x0 p1 x1 : ℝ) : Measure ℝ :=
  ENNReal.ofReal p0 • Measure.dirac x0 + ENNReal.ofReal p1 • Measure.dirac x1

def dirac3 (p0 x0 p1 x1 p2 x2 : ℝ) : Measure ℝ :=
  ENNReal.ofReal p0 • Measure.dirac x0 +
    (ENNReal.ofReal p1 • Measure.dirac x1 + ENNReal.ofReal p2 • Measure.dirac x2)

lemma dirac2_isProb {p0 p1 : ℝ} (x0 x1 : ℝ) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : p0 + p1 = 1) :
    IsProbabilityMeasure (dirac2 p0 x0 p1 x1) := by
  constructor
  simp [dirac2, ← ENNReal.ofReal_add hp0 hp1, hsum]

lemma dirac3_isProb {p0 p1 p2 : ℝ} (x0 x1 x2 : ℝ)
    (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hsum : p0 + p1 + p2 = 1) :
    IsProbabilityMeasure (dirac3 p0 x0 p1 x1 p2 x2) := by
  constructor
  have h12 : 0 ≤ p1 + p2 := add_nonneg hp1 hp2
  simp only [dirac3, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hp1 hp2, ← ENNReal.ofReal_add hp0 h12, show p0 + (p1 + p2) = 1 by linarith,
    ENNReal.ofReal_one]

lemma ae_dirac2 {p0 p1 : ℝ} {x0 x1 : ℝ} {P : ℝ → Prop} (h0 : P x0) (h1 : P x1) :
    ∀ᵐ x ∂(dirac2 p0 x0 p1 x1), P x := by
  rw [ae_iff]
  have hsub : {x : ℝ | ¬ P x} ⊆ ({x0, x1} : Set ℝ)ᶜ := by
    intro x hx hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl
    · exact hx h0
    · exact hx h1
  have hmeas : MeasurableSet (({x0, x1} : Set ℝ)ᶜ) :=
    ((measurableSet_singleton x0).union (measurableSet_singleton x1)).compl
  refine measure_mono_null hsub ?_
  simp [dirac2, Measure.dirac_apply' _ hmeas]

lemma ae_dirac3 {p0 p1 p2 : ℝ} {x0 x1 x2 : ℝ} {P : ℝ → Prop} (h0 : P x0) (h1 : P x1) (h2 : P x2) :
    ∀ᵐ x ∂(dirac3 p0 x0 p1 x1 p2 x2), P x := by
  rw [ae_iff]
  have hsub : {x : ℝ | ¬ P x} ⊆ ({x0, x1, x2} : Set ℝ)ᶜ := by
    intro x hx hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact hx h0
    · exact hx h1
    · exact hx h2
  have hmeas : MeasurableSet (({x0, x1, x2} : Set ℝ)ᶜ) :=
    (((Set.finite_singleton x2).insert x1).insert x0).measurableSet.compl
  refine measure_mono_null hsub ?_
  simp [dirac3, Measure.dirac_apply' _ hmeas]

lemma integrable_smul_dirac (c x : ℝ) (f : ℝ → ℝ) :
    Integrable f (ENNReal.ofReal c • Measure.dirac x) :=
  (integrable_dirac (f := f) (a := x) (by simp)).smul_measure ENNReal.ofReal_ne_top

lemma integral_smul_dirac {c : ℝ} (hc : 0 ≤ c) (x : ℝ) (f : ℝ → ℝ) :
    ∫ y, f y ∂(ENNReal.ofReal c • Measure.dirac x) = c * f x := by
  rw [integral_smul_measure, ENNReal.toReal_ofReal hc, integral_dirac, smul_eq_mul]

lemma integral_dirac2 {p0 p1 : ℝ} (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (x0 x1 : ℝ) (f : ℝ → ℝ) :
    ∫ y, f y ∂(dirac2 p0 x0 p1 x1) = p0 * f x0 + p1 * f x1 := by
  unfold dirac2
  rw [integral_add_measure (integrable_smul_dirac p0 x0 f) (integrable_smul_dirac p1 x1 f),
    integral_smul_dirac hp0, integral_smul_dirac hp1]

lemma integral_dirac3 {p0 p1 p2 : ℝ} (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2)
    (x0 x1 x2 : ℝ) (f : ℝ → ℝ) :
    ∫ y, f y ∂(dirac3 p0 x0 p1 x1 p2 x2) = p0 * f x0 + p1 * f x1 + p2 * f x2 := by
  unfold dirac3
  have h12 : Integrable f (ENNReal.ofReal p1 • Measure.dirac x1 + ENNReal.ofReal p2 • Measure.dirac x2) :=
    (integrable_smul_dirac p1 x1 f).add_measure (integrable_smul_dirac p2 x2 f)
  rw [integral_add_measure (integrable_smul_dirac p0 x0 f) h12,
    integral_add_measure (integrable_smul_dirac p1 x1 f) (integrable_smul_dirac p2 x2 f),
    integral_smul_dirac hp0, integral_smul_dirac hp1, integral_smul_dirac hp2]
  ring

lemma dirac_withDensity_apply (a : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) {S : Set ℝ} (hS : MeasurableSet S) :
    (Measure.dirac a).withDensity f S = f a * Measure.dirac a S := by
  rw [withDensity_apply _ hS, ← lintegral_indicator hS, lintegral_dirac' _ (hf.indicator hS)]
  by_cases ha : a ∈ S
  · simp [Set.indicator_of_mem ha, Measure.dirac_apply' _ hS]
  · simp [Set.indicator_of_notMem ha, Measure.dirac_apply' _ hS]

lemma dirac2_withDensity (p0 x0 p1 x1 : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (dirac2 p0 x0 p1 x1).withDensity f =
      (ENNReal.ofReal p0 * f x0) • Measure.dirac x0 +
      (ENNReal.ofReal p1 * f x1) • Measure.dirac x1 := by
  ext S hS
  rw [withDensity_apply _ hS, ← lintegral_indicator hS]
  unfold dirac2
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ (hf.indicator hS), lintegral_dirac' _ (hf.indicator hS)]
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  congr 1
  · by_cases h0 : x0 ∈ S <;> simp [Set.indicator, h0, Measure.dirac_apply' _ hS]
  · by_cases h1 : x1 ∈ S <;> simp [Set.indicator, h1, Measure.dirac_apply' _ hS]

lemma dirac3_withDensity (p0 x0 p1 x1 p2 x2 : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (dirac3 p0 x0 p1 x1 p2 x2).withDensity f =
      (ENNReal.ofReal p0 * f x0) • Measure.dirac x0 +
      ((ENNReal.ofReal p1 * f x1) • Measure.dirac x1 +
       (ENNReal.ofReal p2 * f x2) • Measure.dirac x2) := by
  ext S hS
  rw [withDensity_apply _ hS, ← lintegral_indicator hS]
  unfold dirac3
  rw [lintegral_add_measure, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ (hf.indicator hS), lintegral_dirac' _ (hf.indicator hS),
    lintegral_dirac' _ (hf.indicator hS)]
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  congr 1
  · by_cases h0 : x0 ∈ S <;> simp [Set.indicator, h0, Measure.dirac_apply' _ hS]
  · congr 1
    · by_cases h1 : x1 ∈ S <;> simp [Set.indicator, h1, Measure.dirac_apply' _ hS]
    · by_cases h2 : x2 ∈ S <;> simp [Set.indicator, h2, Measure.dirac_apply' _ hS]

-- Section 2: Lemma L1 (Symmetric Bernoulli-Shift Family)

def symD (σ2 Δ : ℝ) : ℝ := Real.sqrt (Δ ^ 2 + 4 * σ2)
def symQ (σ2 Δ : ℝ) : ℝ := (1 - Δ / symD σ2 Δ) / 2
def symM0 (R σ2 Δ : ℝ) : ℝ := (R - symD σ2 Δ) / 2
def symM1 (R σ2 Δ : ℝ) : ℝ := (R + symD σ2 Δ) / 2
def symEll (σ2 Δ : ℝ) : ℝ := Real.log ((1 - symQ σ2 Δ) / symQ σ2 Δ)
def symMu (σ2 Δ : ℝ) : ℝ := (1 - 2 * symQ σ2 Δ) * symEll σ2 Δ
def symVar (σ2 Δ : ℝ) : ℝ := 4 * symQ σ2 Δ * (1 - symQ σ2 Δ) * (symEll σ2 Δ) ^ 2
def symCfac (σ2 Δ : ℝ) : ℝ := 2 * Real.sqrt (symQ σ2 Δ * (1 - symQ σ2 Δ))
def symXi (R σ2 Δ x : ℝ) : ℝ := if x = symM1 R σ2 Δ then 1 else -1

def symBernLaw (R σ2 Δ : ℝ) (b : Bool) : Measure ℝ :=
  if b then dirac2 (symQ σ2 Δ) (symM0 R σ2 Δ) (1 - symQ σ2 Δ) (symM1 R σ2 Δ)
  else dirac2 (1 - symQ σ2 Δ) (symM0 R σ2 Δ) (symQ σ2 Δ) (symM1 R σ2 Δ)

def symRefLaw (R σ2 Δ : ℝ) : Measure ℝ :=
  dirac2 (1 / 2) (symM0 R σ2 Δ) (1 / 2) (symM1 R σ2 Δ)

lemma measurable_symXi (R σ2 Δ : ℝ) : Measurable (symXi R σ2 Δ) :=
  Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const measurable_const

lemma symD_pos {σ2 : ℝ} (Δ : ℝ) (hσ : 0 < σ2) : 0 < symD σ2 Δ :=
  Real.sqrt_pos.mpr (by nlinarith [sq_nonneg Δ])

lemma symD_sq {σ2 Δ : ℝ} (hσ : 0 < σ2) : (symD σ2 Δ) ^ 2 = Δ ^ 2 + 4 * σ2 :=
  Real.sq_sqrt (by nlinarith [sq_nonneg Δ])

lemma symD_gt_Δ {σ2 Δ : ℝ} (hσ : 0 < σ2) (hΔ : 0 ≤ Δ) : Δ < symD σ2 Δ := by
  have h1 : Δ ^ 2 < (symD σ2 Δ) ^ 2 := by rw [symD_sq hσ]; linarith
  nlinarith [symD_pos Δ hσ]

lemma symD_le_R {R σ2 Δ : ℝ} (hR : 0 < R) (hσ8 : σ2 ≤ R ^ 2 / 8)
    (hΔ0 : 0 ≤ Δ) (hΔR : Δ ≤ R / Real.sqrt 2) : symD σ2 Δ ≤ R := by
  have hΔ2 : Δ ^ 2 ≤ R ^ 2 / 2 := by
    have h1 := pow_le_pow_left₀ hΔ0 hΔR 2
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h1
    exact h1
  unfold symD
  rw [Real.sqrt_le_iff]
  exact ⟨hR.le, by linarith⟩

lemma symQ_bounds {σ2 Δ : ℝ} (hσ : 0 < σ2) (hΔ0 : 0 ≤ Δ) :
    0 < symQ σ2 Δ ∧ symQ σ2 Δ ≤ 1 / 2 ∧
    1 - 2 * symQ σ2 Δ = Δ / symD σ2 Δ ∧
    symQ σ2 Δ * (1 - symQ σ2 Δ) = σ2 / (symD σ2 Δ) ^ 2 := by
  have hd_pos := symD_pos Δ hσ
  have hd_gt := symD_gt_Δ hσ hΔ0
  have hdiv_lt : Δ / symD σ2 Δ < 1 := (div_lt_one hd_pos).mpr hd_gt
  have hdiv_nn : 0 ≤ Δ / symD σ2 Δ := div_nonneg hΔ0 hd_pos.le
  have hq_pos : 0 < symQ σ2 Δ := by unfold symQ; linarith
  have hq_le : symQ σ2 Δ ≤ 1 / 2 := by unfold symQ; linarith
  have h12q : 1 - 2 * symQ σ2 Δ = Δ / symD σ2 Δ := by unfold symQ; ring
  have hqprod : symQ σ2 Δ * (1 - symQ σ2 Δ) = σ2 / (symD σ2 Δ) ^ 2 := by
    have hsq := symD_sq (Δ := Δ) hσ
    unfold symQ
    have hd_ne : symD σ2 Δ ≠ 0 := hd_pos.ne'
    field_simp
    linarith
  exact ⟨hq_pos, hq_le, h12q, hqprod⟩

lemma symBernLaw_props {R σ2 Δ : ℝ} (hR : 0 < R) (hσ : 0 < σ2) (hσ8 : σ2 ≤ R ^ 2 / 8)
    (hΔ0 : 0 ≤ Δ) (hΔR : Δ ≤ R / Real.sqrt 2) (b : Bool) :
    IsProbabilityMeasure (symBernLaw R σ2 Δ b) ∧
    (∀ᵐ x ∂(symBernLaw R σ2 Δ b), x ∈ Set.Icc 0 R) ∧
    (∫ x, x ∂(symBernLaw R σ2 Δ b) = R / 2 + rsign b * (Δ / 2)) ∧
    (∫ x, (x - (R / 2 + rsign b * (Δ / 2))) ^ 2 ∂(symBernLaw R σ2 Δ b) = σ2) := by
  obtain ⟨hq0, hqhalf, h12q, hqprod⟩ := symQ_bounds hσ hΔ0
  have hd_pos := symD_pos Δ hσ
  have hd_le := symD_le_R hR hσ8 hΔ0 hΔR
  have hm0 : symM0 R σ2 Δ ∈ Set.Icc 0 R := ⟨by unfold symM0; linarith, by unfold symM0; linarith⟩
  have hm1 : symM1 R σ2 Δ ∈ Set.Icc 0 R := ⟨by unfold symM1; linarith, by unfold symM1; linarith⟩
  have h1q0 : 0 ≤ 1 - symQ σ2 Δ := by linarith
  have h12qd : (1 - 2 * symQ σ2 Δ) * symD σ2 Δ = Δ := by
    rw [h12q, div_mul_cancel₀ _ hd_pos.ne']
  have hvar_id : symQ σ2 Δ * (1 - symQ σ2 Δ) * (symD σ2 Δ) ^ 2 = σ2 := by
    rw [hqprod, div_mul_cancel₀ _ (pow_pos hd_pos 2).ne']
  cases b with
  | true =>
    refine ⟨dirac2_isProb _ _ hq0.le h1q0 (by ring), ae_dirac2 hm0 hm1, ?_, ?_⟩
    · simp only [symBernLaw, ↓reduceIte, rsign]
      rw [integral_dirac2 hq0.le h1q0]
      unfold symM0 symM1
      linarith
    · simp only [symBernLaw, ↓reduceIte, rsign]
      rw [integral_dirac2 hq0.le h1q0]
      unfold symM0 symM1
      have h1 : (R - symD σ2 Δ) / 2 - (R / 2 + 1 * (Δ / 2)) = -(1 - symQ σ2 Δ) * symD σ2 Δ := by
        linarith
      have h2 : (R + symD σ2 Δ) / 2 - (R / 2 + 1 * (Δ / 2)) = symQ σ2 Δ * symD σ2 Δ := by
        linarith
      rw [h1, h2]
      calc symQ σ2 Δ * (-(1 - symQ σ2 Δ) * symD σ2 Δ) ^ 2 +
            (1 - symQ σ2 Δ) * (symQ σ2 Δ * symD σ2 Δ) ^ 2
          = symQ σ2 Δ * (1 - symQ σ2 Δ) * (symD σ2 Δ) ^ 2 := by ring
        _ = σ2 := hvar_id
  | false =>
    refine ⟨dirac2_isProb _ _ h1q0 hq0.le (by ring), ae_dirac2 hm0 hm1, ?_, ?_⟩
    · simp only [symBernLaw, Bool.false_eq_true, ↓reduceIte, rsign]
      rw [integral_dirac2 h1q0 hq0.le]
      unfold symM0 symM1
      linarith
    · simp only [symBernLaw, Bool.false_eq_true, ↓reduceIte, rsign]
      rw [integral_dirac2 h1q0 hq0.le]
      unfold symM0 symM1
      have h1 : (R - symD σ2 Δ) / 2 - (R / 2 + -1 * (Δ / 2)) = -(symQ σ2 Δ * symD σ2 Δ) := by
        linarith
      have h2 : (R + symD σ2 Δ) / 2 - (R / 2 + -1 * (Δ / 2)) = (1 - symQ σ2 Δ) * symD σ2 Δ := by
        linarith
      rw [h1, h2]
      calc (1 - symQ σ2 Δ) * (-(symQ σ2 Δ * symD σ2 Δ)) ^ 2 +
            symQ σ2 Δ * ((1 - symQ σ2 Δ) * symD σ2 Δ) ^ 2
          = symQ σ2 Δ * (1 - symQ σ2 Δ) * (symD σ2 Δ) ^ 2 := by ring
        _ = σ2 := hvar_id

lemma symRefLaw_isProb (R σ2 Δ : ℝ) : IsProbabilityMeasure (symRefLaw R σ2 Δ) :=
  dirac2_isProb _ _ (by norm_num) (by norm_num) (by norm_num)

lemma symL1_moments {σ2 Δ : ℝ} (hσ : 0 < σ2) (hΔ0 : 0 ≤ Δ) :
    0 ≤ symEll σ2 Δ ∧ 0 ≤ symMu σ2 Δ ∧ symMu σ2 Δ ≤ Δ ^ 2 / (2 * σ2) ∧ symVar σ2 Δ ≤ Δ ^ 2 / σ2 := by
  obtain ⟨hq0, hqhalf, h12q, hqprod⟩ := symQ_bounds hσ hΔ0
  have h1q0 : 0 < 1 - symQ σ2 Δ := by linarith
  set x := (1 - symQ σ2 Δ) / symQ σ2 Δ
  have hx1 : 1 ≤ x := by
    dsimp only [x]; rw [one_le_div hq0]; linarith
  have hell_nn : 0 ≤ symEll σ2 Δ := Real.log_nonneg hx1
  have h12q_nn : 0 ≤ 1 - 2 * symQ σ2 Δ := by linarith
  have hmu_nn : 0 ≤ symMu σ2 Δ := mul_nonneg h12q_nn hell_nn
  have hlog_le : symEll σ2 Δ ≤ (x - x⁻¹) / 2 := log_le_half_sub_inv hx1
  have hx_sub : (x - x⁻¹) / 2 = (1 - 2 * symQ σ2 Δ) / (2 * symQ σ2 Δ * (1 - symQ σ2 Δ)) := by
    dsimp only [x]; field_simp; ring
  have hratio : (1 - 2 * symQ σ2 Δ) ^ 2 / (symQ σ2 Δ * (1 - symQ σ2 Δ)) = Δ ^ 2 / σ2 := by
    rw [h12q, hqprod, div_pow, div_div_div_cancel_right₀ (pow_pos (symD_pos Δ hσ) 2).ne']
  have hmu_le : symMu σ2 Δ ≤ Δ ^ 2 / (2 * σ2) := by
    unfold symMu
    calc (1 - 2 * symQ σ2 Δ) * symEll σ2 Δ
        ≤ (1 - 2 * symQ σ2 Δ) * ((1 - 2 * symQ σ2 Δ) / (2 * symQ σ2 Δ * (1 - symQ σ2 Δ))) := by
          rw [← hx_sub]; exact mul_le_mul_of_nonneg_left hlog_le h12q_nn
      _ = ((1 - 2 * symQ σ2 Δ) ^ 2 / (symQ σ2 Δ * (1 - symQ σ2 Δ))) / 2 := by
          have hqne : symQ σ2 Δ ≠ 0 := hq0.ne'
          have h1qne : 1 - symQ σ2 Δ ≠ 0 := h1q0.ne'
          field_simp
      _ = Δ ^ 2 / (2 * σ2) := by rw [hratio]; ring
  have hvar_le : symVar σ2 Δ ≤ Δ ^ 2 / σ2 := by
    unfold symVar
    have hsq_le : (symEll σ2 Δ) ^ 2 ≤ ((1 - 2 * symQ σ2 Δ) / (2 * symQ σ2 Δ * (1 - symQ σ2 Δ))) ^ 2 := by
      rw [← hx_sub]; exact pow_le_pow_left₀ hell_nn hlog_le 2
    calc 4 * symQ σ2 Δ * (1 - symQ σ2 Δ) * (symEll σ2 Δ) ^ 2
        ≤ 4 * symQ σ2 Δ * (1 - symQ σ2 Δ) *
            ((1 - 2 * symQ σ2 Δ) / (2 * symQ σ2 Δ * (1 - symQ σ2 Δ))) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_le (by positivity)
      _ = (1 - 2 * symQ σ2 Δ) ^ 2 / (symQ σ2 Δ * (1 - symQ σ2 Δ)) := by
          have hqne : symQ σ2 Δ ≠ 0 := hq0.ne'
          have h1qne : 1 - symQ σ2 Δ ≠ 0 := h1q0.ne'
          field_simp; ring
      _ = Δ ^ 2 / σ2 := hratio
  exact ⟨hell_nn, hmu_nn, hmu_le, hvar_le⟩

lemma symBernLaw_eq_withDensity_ref {R σ2 Δ : ℝ} (hσ : 0 < σ2) (hΔ0 : 0 ≤ Δ) (b : Bool) :
    symBernLaw R σ2 Δ b = (symRefLaw R σ2 Δ).withDensity
      (fun x => ENNReal.ofReal (symCfac σ2 Δ * Real.exp (rsign b * symEll σ2 Δ * symXi R σ2 Δ x / 2))) := by
  obtain ⟨hq0, hqhalf, _, _⟩ := symQ_bounds hσ hΔ0
  have h1q0 : 0 < 1 - symQ σ2 Δ := by linarith
  have hm_ne : symM0 R σ2 Δ ≠ symM1 R σ2 Δ := by
    unfold symM0 symM1; linarith [symD_pos Δ hσ]
  have hxi0 : symXi R σ2 Δ (symM0 R σ2 Δ) = -1 := if_neg hm_ne
  have hxi1 : symXi R σ2 Δ (symM1 R σ2 Δ) = 1 := if_pos rfl
  have hmeas : Measurable (fun x => ENNReal.ofReal
      (symCfac σ2 Δ * Real.exp (rsign b * symEll σ2 Δ * symXi R σ2 Δ x / 2))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul
      (Real.continuous_exp.measurable.comp
        (((measurable_const.mul (measurable_symXi R σ2 Δ)).div_const 2))))
  have hexp_pos_val : Real.exp (symEll σ2 Δ / 2) = Real.sqrt ((1 - symQ σ2 Δ) / symQ σ2 Δ) := by
    unfold symEll
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos h1q0 hq0)]; ring_nf
  have hexp_neg_val : Real.exp (-(symEll σ2 Δ / 2)) = Real.sqrt (symQ σ2 Δ / (1 - symQ σ2 Δ)) := by
    rw [Real.exp_neg, hexp_pos_val, ← Real.sqrt_inv, inv_div]
  have hfac_hi : (1 / 2 : ℝ) * (symCfac σ2 Δ * Real.exp (symEll σ2 Δ / 2)) = 1 - symQ σ2 Δ := by
    unfold symCfac
    rw [hexp_pos_val, show (1 / 2 : ℝ) * (2 * Real.sqrt (symQ σ2 Δ * (1 - symQ σ2 Δ)) *
        Real.sqrt ((1 - symQ σ2 Δ) / symQ σ2 Δ)) =
        Real.sqrt (symQ σ2 Δ * (1 - symQ σ2 Δ)) * Real.sqrt ((1 - symQ σ2 Δ) / symQ σ2 Δ) by ring,
      ← Real.sqrt_mul (mul_nonneg hq0.le h1q0.le),
      show symQ σ2 Δ * (1 - symQ σ2 Δ) * ((1 - symQ σ2 Δ) / symQ σ2 Δ) = (1 - symQ σ2 Δ) ^ 2 by
        field_simp,
      Real.sqrt_sq h1q0.le]
  have hfac_lo : (1 / 2 : ℝ) * (symCfac σ2 Δ * Real.exp (-(symEll σ2 Δ / 2))) = symQ σ2 Δ := by
    unfold symCfac
    rw [hexp_neg_val, show (1 / 2 : ℝ) * (2 * Real.sqrt (symQ σ2 Δ * (1 - symQ σ2 Δ)) *
        Real.sqrt (symQ σ2 Δ / (1 - symQ σ2 Δ))) =
        Real.sqrt (symQ σ2 Δ * (1 - symQ σ2 Δ)) * Real.sqrt (symQ σ2 Δ / (1 - symQ σ2 Δ)) by ring,
      ← Real.sqrt_mul (mul_nonneg hq0.le h1q0.le),
      show symQ σ2 Δ * (1 - symQ σ2 Δ) * (symQ σ2 Δ / (1 - symQ σ2 Δ)) = (symQ σ2 Δ) ^ 2 by
        field_simp,
      Real.sqrt_sq hq0.le]
  unfold symRefLaw
  rw [dirac2_withDensity _ _ _ _ hmeas, hxi0, hxi1]
  have hcfac_nn : 0 ≤ symCfac σ2 Δ := by unfold symCfac; positivity
  cases b with
  | true =>
    simp only [symBernLaw, ↓reduceIte, dirac2, rsign]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      show 1 * symEll σ2 Δ * -1 / 2 = -(symEll σ2 Δ / 2) by ring,
      show 1 * symEll σ2 Δ * 1 / 2 = symEll σ2 Δ / 2 by ring,
      hfac_lo, hfac_hi]
  | false =>
    simp only [symBernLaw, Bool.false_eq_true, ↓reduceIte, dirac2, rsign]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      show -1 * symEll σ2 Δ * -1 / 2 = symEll σ2 Δ / 2 by ring,
      show -1 * symEll σ2 Δ * 1 / 2 = -(symEll σ2 Δ / 2) by ring,
      hfac_lo, hfac_hi]

lemma symBernLaw_flip_eq_withDensity {R σ2 Δ : ℝ} (hσ : 0 < σ2) (hΔ0 : 0 ≤ Δ) (b : Bool) :
    symBernLaw R σ2 Δ (!b) = (symBernLaw R σ2 Δ b).withDensity
      (fun x => ENNReal.ofReal (Real.exp (-(rsign b * symEll σ2 Δ * symXi R σ2 Δ x)))) := by
  obtain ⟨hq0, hqhalf, _, _⟩ := symQ_bounds hσ hΔ0
  have h1q0 : 0 < 1 - symQ σ2 Δ := by linarith
  have hm_ne : symM0 R σ2 Δ ≠ symM1 R σ2 Δ := by
    unfold symM0 symM1; linarith [symD_pos Δ hσ]
  have hxi0 : symXi R σ2 Δ (symM0 R σ2 Δ) = -1 := if_neg hm_ne
  have hxi1 : symXi R σ2 Δ (symM1 R σ2 Δ) = 1 := if_pos rfl
  have hmeas : Measurable (fun x => ENNReal.ofReal
      (Real.exp (-(rsign b * symEll σ2 Δ * symXi R σ2 Δ x)))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      ((measurable_const.mul (measurable_symXi R σ2 Δ)).neg))
  have hexp_p : Real.exp (symEll σ2 Δ) = (1 - symQ σ2 Δ) / symQ σ2 Δ :=
    Real.exp_log (div_pos h1q0 hq0)
  have hexp_n : Real.exp (-symEll σ2 Δ) = symQ σ2 Δ / (1 - symQ σ2 Δ) := by
    rw [Real.exp_neg, hexp_p, inv_div]
  cases b with
  | true =>
    simp only [symBernLaw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [dirac2_withDensity _ _ _ _ hmeas, hxi0, hxi1]
    simp only [dirac2, rsign, ↓reduceIte]
    rw [← ENNReal.ofReal_mul hq0.le, ← ENNReal.ofReal_mul h1q0.le,
      show -(1 * symEll σ2 Δ * -1) = symEll σ2 Δ by ring,
      show -(1 * symEll σ2 Δ * 1) = -symEll σ2 Δ by ring,
      hexp_p, hexp_n, mul_div_cancel₀ _ hq0.ne', mul_div_cancel₀ _ h1q0.ne']
  | false =>
    simp only [symBernLaw, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    rw [dirac2_withDensity _ _ _ _ hmeas, hxi0, hxi1]
    simp only [dirac2, rsign, Bool.false_eq_true, ↓reduceIte]
    rw [← ENNReal.ofReal_mul h1q0.le, ← ENNReal.ofReal_mul hq0.le,
      show -(-1 * symEll σ2 Δ * -1) = -symEll σ2 Δ by ring,
      show -(-1 * symEll σ2 Δ * 1) = symEll σ2 Δ by ring,
      hexp_p, hexp_n, mul_div_cancel₀ _ h1q0.ne', mul_div_cancel₀ _ hq0.ne']

lemma symBernLaw_xi_stats {R σ2 Δ : ℝ} (hσ : 0 < σ2) (hΔ0 : 0 ≤ Δ) (b : Bool) :
    (∫ x, rsign b * symEll σ2 Δ * symXi R σ2 Δ x ∂(symBernLaw R σ2 Δ b) = symMu σ2 Δ) ∧
    (∫ x, (rsign b * symEll σ2 Δ * symXi R σ2 Δ x - symMu σ2 Δ) ^ 2 ∂(symBernLaw R σ2 Δ b) =
      symVar σ2 Δ) := by
  obtain ⟨hq0, hqhalf, _, _⟩ := symQ_bounds hσ hΔ0
  have h1q0 : 0 ≤ 1 - symQ σ2 Δ := by linarith
  have hm_ne : symM0 R σ2 Δ ≠ symM1 R σ2 Δ := by
    unfold symM0 symM1; linarith [symD_pos Δ hσ]
  have hxi0 : symXi R σ2 Δ (symM0 R σ2 Δ) = -1 := if_neg hm_ne
  have hxi1 : symXi R σ2 Δ (symM1 R σ2 Δ) = 1 := if_pos rfl
  cases b with
  | true =>
    simp only [symBernLaw, ↓reduceIte, rsign]
    constructor
    · rw [integral_dirac2 hq0.le h1q0, hxi0, hxi1]; unfold symMu; ring
    · rw [integral_dirac2 hq0.le h1q0, hxi0, hxi1]; unfold symMu symVar; ring
  | false =>
    simp only [symBernLaw, Bool.false_eq_true, ↓reduceIte, rsign]
    constructor
    · rw [integral_dirac2 h1q0 hq0.le, hxi0, hxi1]; unfold symMu; ring
    · rw [integral_dirac2 h1q0 hq0.le, hxi0, hxi1]; unfold symMu symVar; ring

-- Section 3: Lemma L2 (Fixed-Base Exact-Variance Shift Family)

def baseLaw3 (R σ2 : ℝ) : Measure ℝ :=
  dirac3 (1 / 4) (R / 2 - Real.sqrt 2 * Real.sqrt σ2)
         (1 / 2) (R / 2)
         (1 / 4) (R / 2 + Real.sqrt 2 * Real.sqrt σ2)

lemma baseLaw3_props {R σ2 : ℝ} (hR : 0 < R) (hσ : 0 < σ2) (hσ8 : σ2 ≤ R ^ 2 / 8) :
    IsProbabilityMeasure (baseLaw3 R σ2) ∧
    (∀ᵐ x ∂(baseLaw3 R σ2), x ∈ Set.Icc 0 R) ∧
    (∫ x, x ∂(baseLaw3 R σ2) = R / 2) ∧
    (∫ x, (x - R / 2) ^ 2 ∂(baseLaw3 R σ2) = σ2) := by
  have hstep : Real.sqrt 2 * Real.sqrt σ2 ≤ R / 2 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_le_iff]
    exact ⟨by linarith, by nlinarith⟩
  have hnn : 0 ≤ Real.sqrt 2 * Real.sqrt σ2 := by positivity
  have hx0 : R / 2 - Real.sqrt 2 * Real.sqrt σ2 ∈ Set.Icc 0 R := ⟨by linarith, by linarith⟩
  have hx1 : R / 2 ∈ Set.Icc 0 R := ⟨by linarith, by linarith⟩
  have hx2 : R / 2 + Real.sqrt 2 * Real.sqrt σ2 ∈ Set.Icc 0 R := ⟨by linarith, by linarith⟩
  refine ⟨dirac3_isProb _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    ae_dirac3 hx0 hx1 hx2, ?_, ?_⟩
  · unfold baseLaw3
    rw [integral_dirac3 (by norm_num) (by norm_num) (by norm_num)]
    ring
  · unfold baseLaw3
    rw [integral_dirac3 (by norm_num) (by norm_num) (by norm_num)]
    have hsq : (Real.sqrt 2 * Real.sqrt σ2) ^ 2 = 2 * σ2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hσ.le]
    nlinarith

lemma shiftLaw_chi2_poly {t : ℝ} (ht0 : 0 ≤ t) (ht_half : t ≤ 1 / 2) :
    (1 / 4 - (1 / 4 - t / 2 + t ^ 2 / 2)) ^ 2 / (1 / 8) +
      (1 / 2 - (1 / 2 - t ^ 2)) ^ 2 / (1 / 4) +
      (1 / 4 - (1 / 4 + t / 2 + t ^ 2 / 2)) ^ 2 / (1 / 4) ≤ 5 * t ^ 2 := by
  have hdiff : 5 * t ^ 2 - ((1 / 4 - (1 / 4 - t / 2 + t ^ 2 / 2)) ^ 2 / (1 / 8) +
      (1 / 2 - (1 / 2 - t ^ 2)) ^ 2 / (1 / 4) +
      (1 / 4 - (1 / 4 + t / 2 + t ^ 2 / 2)) ^ 2 / (1 / 4)) =
      t ^ 2 * (2 + 2 * t - 7 * t ^ 2) := by ring
  have hinner : 0 ≤ 2 + 2 * t - 7 * t ^ 2 := by nlinarith only [ht0, ht_half]
  nlinarith only [hdiff, hinner, sq_nonneg t]

lemma exists_shiftLaw_caseA {R σ2 Δ : ℝ} (hR : 0 < R) (hσ : 0 < σ2) (hσ8 : σ2 ≤ R ^ 2 / 8)
    (hΔ0 : 0 ≤ Δ) (hcase : Δ ≤ Real.sqrt (σ2 / 2)) :
    ∃ (ν : Measure ℝ) (lr : ℝ → ℝ) (C : ℝ),
      IsProbabilityMeasure ν ∧
      (∀ᵐ x ∂ν, x ∈ Set.Icc 0 R) ∧
      (∫ x, x ∂ν = R / 2 + Δ) ∧
      (∫ x, (x - (R / 2 + Δ)) ^ 2 ∂ν = σ2) ∧
      Measurable lr ∧
      (∀ x, |lr x| ≤ C) ∧
      (baseLaw3 R σ2).withDensity (fun x => ENNReal.ofReal (Real.exp (-lr x))) ≤ ν ∧
      ∫ x, lr x ∂(baseLaw3 R σ2) ≤ 3 * Δ ^ 2 / σ2 := by
  have hstep_pos : 0 < Real.sqrt 2 * Real.sqrt σ2 := mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr hσ)
  have hstep_sq : (Real.sqrt 2 * Real.sqrt σ2) ^ 2 = 2 * σ2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hσ.le]
  have hstep_le : Real.sqrt 2 * Real.sqrt σ2 ≤ R / 2 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_le_iff]
    exact ⟨by linarith, by nlinarith⟩
  set s := Real.sqrt 2 * Real.sqrt σ2
  set t := Δ / s
  have ht0 : 0 ≤ t := div_nonneg hΔ0 hstep_pos.le
  have ht_half : t ≤ 1 / 2 := by
    dsimp only [t, s]
    rw [div_le_iff₀ hstep_pos]
    have h1 : Real.sqrt (σ2 / 2) = (1 / 2) * (Real.sqrt 2 * Real.sqrt σ2) := by
      rw [Real.sqrt_div hσ.le]
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp; linarith
    linarith
  let pm : ℝ := 1 / 4 - t / 2 + t ^ 2 / 2
  let p0 : ℝ := 1 / 2 - t ^ 2
  let pp : ℝ := 1 / 4 + t / 2 + t ^ 2 / 2
  have hpm_ge : (1 / 8 : ℝ) ≤ pm := by dsimp only [pm]; nlinarith only [sq_nonneg (t - 1 / 2)]
  have hp0_ge : (1 / 4 : ℝ) ≤ p0 := by dsimp only [p0]; nlinarith only [ht0, ht_half]
  have hpp_ge : (1 / 4 : ℝ) ≤ pp := by dsimp only [pp]; nlinarith only [ht0, ht_half]
  have hsum1 : pm + p0 + pp = 1 := by dsimp only [pm, p0, pp]; ring
  let x0 : ℝ := R / 2 - s
  let x1 : ℝ := R / 2
  let x2 : ℝ := R / 2 + s
  have hx01 : x0 ≠ x1 := by dsimp only [x0, x1]; linarith only [hstep_pos]
  have hx02 : x0 ≠ x2 := by dsimp only [x0, x2]; linarith only [hstep_pos]
  have hx12 : x1 ≠ x2 := by dsimp only [x1, x2]; linarith only [hstep_pos]
  let ν := dirac3 pm x0 p0 x1 pp x2
  let lr : ℝ → ℝ := fun x =>
    if x = x0 then Real.log ((1 / 4) / pm)
    else if x = x1 then Real.log ((1 / 2) / p0)
    else if x = x2 then Real.log ((1 / 4) / pp)
    else 0
  have hlr_meas : Measurable lr :=
    Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
      (Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
        (Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
          measurable_const))
  let C : ℝ := max |Real.log ((1 / 4) / pm)| (max |Real.log ((1 / 2) / p0)| |Real.log ((1 / 4) / pp)|)
  have hlr_bd : ∀ x, |lr x| ≤ C := fun x => by
    dsimp only [lr, C]
    split_ifs
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
    · rw [abs_zero]; exact le_trans (abs_nonneg _) (le_max_left _ _)
  have hlr0 : lr x0 = Real.log ((1 / 4) / pm) := if_pos rfl
  have hlr1 : lr x1 = Real.log ((1 / 2) / p0) := by
    dsimp only [lr]; rw [if_neg hx01.symm, if_pos rfl]
  have hlr2 : lr x2 = Real.log ((1 / 4) / pp) := by
    dsimp only [lr]; rw [if_neg hx02.symm, if_neg hx12.symm, if_pos rfl]
  have hdens : (baseLaw3 R σ2).withDensity (fun x => ENNReal.ofReal (Real.exp (-lr x))) ≤ ν := by
    have hm : Measurable (fun x => ENNReal.ofReal (Real.exp (-lr x))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp hlr_meas.neg)
    unfold baseLaw3
    change (dirac3 (1 / 4) x0 (1 / 2) x1 (1 / 4) x2).withDensity _ ≤ dirac3 pm x0 p0 x1 pp x2
    rw [dirac3_withDensity _ _ _ _ _ _ hm, hlr0, hlr1, hlr2,
      Real.exp_neg, Real.exp_neg, Real.exp_neg,
      Real.exp_log (div_pos (by norm_num) (by linarith only [hpm_ge])),
      Real.exp_log (div_pos (by norm_num) (by linarith only [hp0_ge])),
      Real.exp_log (div_pos (by norm_num) (by linarith only [hpp_ge])),
      inv_div, inv_div, inv_div]
    simp only [dirac3]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num),
      show (1 / 4 : ℝ) * (pm / (1 / 4)) = pm by ring,
      show (1 / 2 : ℝ) * (p0 / (1 / 2)) = p0 by ring,
      show (1 / 4 : ℝ) * (pp / (1 / 4)) = pp by ring]
  have hts : t * s = Δ := div_mul_cancel₀ Δ hstep_pos.ne'
  have hmean_ν : ∫ x, x ∂ν = R / 2 + Δ := by
    dsimp only [ν]
    rw [integral_dirac3 (by linarith only [hpm_ge]) (by linarith only [hp0_ge]) (by linarith only [hpp_ge])]
    dsimp only [pm, p0, pp, x0, x1, x2]
    have hcomp : (1 / 4 - t / 2 + t ^ 2 / 2) * (R / 2 - s) + (1 / 2 - t ^ 2) * (R / 2) +
        (1 / 4 + t / 2 + t ^ 2 / 2) * (R / 2 + s) = R / 2 + t * s := by ring
    rw [hcomp, hts]
  have hvar_ν : ∫ x, (x - (R / 2 + Δ)) ^ 2 ∂ν = σ2 := by
    dsimp only [ν]
    rw [integral_dirac3 (by linarith only [hpm_ge]) (by linarith only [hp0_ge]) (by linarith only [hpp_ge])]
    dsimp only [pm, p0, pp, x0, x1, x2]
    have hts2 : t ^ 2 * s ^ 2 = Δ ^ 2 := by rw [← mul_pow, hts]
    have hcomp : (1 / 4 - t / 2 + t ^ 2 / 2) * (R / 2 - s - (R / 2 + Δ)) ^ 2 +
        (1 / 2 - t ^ 2) * (R / 2 - (R / 2 + Δ)) ^ 2 +
        (1 / 4 + t / 2 + t ^ 2 / 2) * (R / 2 + s - (R / 2 + Δ)) ^ 2 =
        (1 / 2 + t ^ 2) * s ^ 2 - 2 * Δ * (t * s) + Δ ^ 2 := by ring
    rw [hcomp, hts, hstep_sq]
    have h1 : t ^ 2 * (2 * σ2) = Δ ^ 2 := by rw [← hstep_sq, hts2]
    linarith only [h1]
  have hkl : ∫ x, lr x ∂(baseLaw3 R σ2) ≤ 3 * Δ ^ 2 / σ2 := by
    unfold baseLaw3
    change ∫ x, lr x ∂(dirac3 (1 / 4) x0 (1 / 2) x1 (1 / 4) x2) ≤ 3 * Δ ^ 2 / σ2
    rw [integral_dirac3 (by norm_num) (by norm_num) (by norm_num), hlr0, hlr1, hlr2]
    have hl0 : Real.log ((1 / 4) / pm) ≤ (1 / 4) / pm - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (by norm_num) (by linarith only [hpm_ge]))
    have hl1 : Real.log ((1 / 2) / p0) ≤ (1 / 2) / p0 - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (by norm_num) (by linarith only [hp0_ge]))
    have hl2 : Real.log ((1 / 4) / pp) ≤ (1 / 4) / pp - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (by norm_num) (by linarith only [hpp_ge]))
    have hchi : (1 / 4) * ((1 / 4) / pm - 1) + (1 / 2) * ((1 / 2) / p0 - 1) +
        (1 / 4) * ((1 / 4) / pp - 1) =
        (1 / 4 - pm) ^ 2 / pm + (1 / 2 - p0) ^ 2 / p0 + (1 / 4 - pp) ^ 2 / pp := by
      have hpm_ne : pm ≠ 0 := by linarith only [hpm_ge]
      have hp0_ne : p0 ≠ 0 := by linarith only [hp0_ge]
      have hpp_ne : pp ≠ 0 := by linarith only [hpp_ge]
      field_simp
      linear_combination (pm * p0 * pp) * hsum1
    have hbd0 : (1 / 4 - pm) ^ 2 / pm ≤ (1 / 4 - pm) ^ 2 / (1 / 8) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hpm_ge
    have hbd1 : (1 / 2 - p0) ^ 2 / p0 ≤ (1 / 2 - p0) ^ 2 / (1 / 4) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hp0_ge
    have hbd2 : (1 / 4 - pp) ^ 2 / pp ≤ (1 / 4 - pp) ^ 2 / (1 / 4) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hpp_ge
    have hpoly : (1 / 4 - pm) ^ 2 / (1 / 8) + (1 / 2 - p0) ^ 2 / (1 / 4) +
        (1 / 4 - pp) ^ 2 / (1 / 4) ≤ 5 * t ^ 2 := shiftLaw_chi2_poly ht0 ht_half
    have ht2_eq : 5 * t ^ 2 = (5 / 2) * (Δ ^ 2 / σ2) := by
      dsimp only [t]; rw [div_pow, hstep_sq]; ring
    have hΔ2_nn : 0 ≤ Δ ^ 2 / σ2 := div_nonneg (sq_nonneg Δ) hσ.le
    calc (1 / 4) * Real.log ((1 / 4) / pm) + (1 / 2) * Real.log ((1 / 2) / p0) +
          (1 / 4) * Real.log ((1 / 4) / pp)
        ≤ (1 / 4) * ((1 / 4) / pm - 1) + (1 / 2) * ((1 / 2) / p0 - 1) +
          (1 / 4) * ((1 / 4) / pp - 1) := by linarith only [hl0, hl1, hl2]
      _ = (1 / 4 - pm) ^ 2 / pm + (1 / 2 - p0) ^ 2 / p0 + (1 / 4 - pp) ^ 2 / pp := hchi
      _ ≤ (1 / 4 - pm) ^ 2 / (1 / 8) + (1 / 2 - p0) ^ 2 / (1 / 4) +
          (1 / 4 - pp) ^ 2 / (1 / 4) := by linarith only [hbd0, hbd1, hbd2]
      _ ≤ 5 * t ^ 2 := hpoly
      _ = (5 / 2) * (Δ ^ 2 / σ2) := ht2_eq
      _ ≤ 3 * (Δ ^ 2 / σ2) := by linarith only [hΔ2_nn]
      _ = 3 * Δ ^ 2 / σ2 := by ring
  refine ⟨ν, lr, C, dirac3_isProb _ _ _ (by linarith only [hpm_ge]) (by linarith only [hp0_ge])
    (by linarith only [hpp_ge]) hsum1,
    ae_dirac3 ⟨by dsimp only [x0]; linarith only [hstep_le], by dsimp only [x0]; linarith only [hR, hstep_pos]⟩
      ⟨by dsimp only [x1]; linarith only [hR], by dsimp only [x1]; linarith only [hR]⟩
      ⟨by dsimp only [x2]; linarith only [hR, hstep_pos], by dsimp only [x2]; linarith only [hstep_le]⟩,
    hmean_ν, hvar_ν, hlr_meas, hlr_bd, hdens, hkl⟩

lemma exists_shiftLaw_caseB {R σ2 Δ : ℝ} (hR : 0 < R) (hσ : 0 < σ2) (hσ8 : σ2 ≤ R ^ 2 / 8)
    (hΔ4 : Δ ≤ R / 4) (hΔ_gt : Real.sqrt (σ2 / 2) < Δ) :
    ∃ (ν : Measure ℝ) (lr : ℝ → ℝ) (C : ℝ),
      IsProbabilityMeasure ν ∧
      (∀ᵐ x ∂ν, x ∈ Set.Icc 0 R) ∧
      (∫ x, x ∂ν = R / 2 + Δ) ∧
      (∫ x, (x - (R / 2 + Δ)) ^ 2 ∂ν = σ2) ∧
      Measurable lr ∧
      (∀ x, |lr x| ≤ C) ∧
      (baseLaw3 R σ2).withDensity (fun x => ENNReal.ofReal (Real.exp (-lr x))) ≤ ν ∧
      ∫ x, lr x ∂(baseLaw3 R σ2) ≤ 3 * Δ ^ 2 / σ2 := by
  have hbase := baseLaw3_props hR hσ hσ8
  have hΔ_pos : 0 < Δ := lt_of_le_of_lt (Real.sqrt_nonneg _) hΔ_gt
  have hΔ2_gt : σ2 / 2 < Δ ^ 2 := by
    have h1 := pow_lt_pow_left₀ hΔ_gt (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt (by positivity)] at h1
  set η := σ2 / Δ ^ 2
  have hη_pos : 0 < η := div_pos hσ (sq_pos_of_pos hΔ_pos)
  have hη_lt2 : η < 2 := by dsimp only [η]; rw [div_lt_iff₀ (sq_pos_of_pos hΔ_pos)]; linarith
  set rad := Real.sqrt (4 * η + 1)
  have hrad_gt1 : 1 < rad := by
    dsimp only [rad]; rw [Real.lt_sqrt (by norm_num)]; linarith
  have hrad_lt3 : rad < 3 := by
    dsimp only [rad]; rw [Real.sqrt_lt' (by norm_num)]; linarith
  have hrad_sq : rad ^ 2 = 4 * η + 1 := Real.sq_sqrt (by linarith)
  set α := 2 * η / (2 * η + 1 + rad)
  have hα_pos : 0 < α := div_pos (by linarith) (by linarith)
  have h1α_eq : 1 - α = 2 / (1 + rad) := by
    dsimp only [α]
    have hd1 : 2 * η + 1 + rad ≠ 0 := by linarith
    have hd2 : 1 + rad ≠ 0 := by linarith
    field_simp
    linarith [hrad_sq]
  have h1α_gt_half : 1 / 2 < 1 - α := by
    rw [h1α_eq, lt_div_iff₀ (by linarith)]; linarith
  have h1α_lt1 : 1 - α < 1 := by
    rw [h1α_eq, div_lt_one (by linarith)]; linarith
  have hα_rel : α / (1 - α) ^ 2 = η := by
    rw [h1α_eq]
    dsimp only [α]
    have hd1 : 2 * η + 1 + rad ≠ 0 := by linarith
    have hd2 : 1 + rad ≠ 0 := by linarith
    field_simp
    nlinarith [hrad_sq]
  set z := R / 2 + Δ / (1 - α)
  have hz_Icc : z ∈ Set.Icc 0 R := by
    have hΔ1α_eq : Δ / (1 - α) = (Δ + Real.sqrt (Δ ^ 2 + 4 * σ2)) / 2 := by
      rw [h1α_eq, div_div_eq_mul_div]
      have hradΔ : Δ * rad = Real.sqrt (Δ ^ 2 + 4 * σ2) := by
        calc Δ * rad = Real.sqrt (Δ ^ 2) * Real.sqrt (4 * η + 1) := by rw [Real.sqrt_sq hΔ_pos.le]
          _ = Real.sqrt (Δ ^ 2 * (4 * η + 1)) := (Real.sqrt_mul (sq_nonneg Δ) _).symm
          _ = Real.sqrt (Δ ^ 2 + 4 * σ2) := by congr 1; dsimp only [η]; field_simp; ring
      linarith
    have hsq_le : Real.sqrt (Δ ^ 2 + 4 * σ2) ≤ 3 * R / 4 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by linarith, ?_⟩
      nlinarith [sq_nonneg (R / 4 - Δ)]
    have hΔ1α_le : Δ / (1 - α) ≤ R / 2 := by linarith
    have hΔ1α_nn : 0 ≤ Δ / (1 - α) := div_nonneg hΔ_pos.le (by linarith)
    exact ⟨by dsimp only [z]; linarith, by dsimp only [z]; linarith⟩
  let ν : Measure ℝ := ENNReal.ofReal α • baseLaw3 R σ2 + ENNReal.ofReal (1 - α) • Measure.dirac z
  have hν_prob : IsProbabilityMeasure ν := by
    constructor
    have hα_nn : 0 ≤ α := hα_pos.le
    have h1α_nn : 0 ≤ 1 - α := by linarith
    haveI := hbase.1
    simp only [ν, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hα_nn h1α_nn, add_sub_cancel, ENNReal.ofReal_one]
  have hν_supp : ∀ᵐ x ∂ν, x ∈ Set.Icc 0 R := by
    rw [ae_iff]
    have h1 : baseLaw3 R σ2 {x | x ∉ Set.Icc 0 R} = 0 := ae_iff.mp hbase.2.1
    have h2 : Measure.dirac z {x | x ∉ Set.Icc 0 R} = 0 := by
      change Measure.dirac z (Set.Icc 0 R)ᶜ = 0
      rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
      simp [Set.indicator, hz_Icc]
    simp only [ν, Measure.add_apply, Measure.smul_apply, smul_eq_mul, h1, h2, mul_zero, add_zero]
  have hint_base : ∀ f : ℝ → ℝ, Integrable f (ENNReal.ofReal α • baseLaw3 R σ2) := fun f => by
    unfold baseLaw3 dirac3
    have h1 := (integrable_smul_dirac (1 / 4) (R / 2 - Real.sqrt 2 * Real.sqrt σ2) f).add_measure
      ((integrable_smul_dirac (1 / 2) (R / 2) f).add_measure
        (integrable_smul_dirac (1 / 4) (R / 2 + Real.sqrt 2 * Real.sqrt σ2) f))
    exact h1.smul_measure ENNReal.ofReal_ne_top
  have hmean_ν : ∫ x, x ∂ν = R / 2 + Δ := by
    dsimp only [ν]
    rw [integral_add_measure (hint_base _) (integrable_smul_dirac (1 - α) z _),
      integral_smul_measure, ENNReal.toReal_ofReal hα_pos.le, smul_eq_mul, hbase.2.2.1,
      integral_smul_dirac (by linarith)]
    dsimp only [z]
    have h1α_ne : 1 - α ≠ 0 := by linarith
    field_simp; ring
  have hvar_ν : ∫ x, (x - (R / 2 + Δ)) ^ 2 ∂ν = σ2 := by
    dsimp only [ν]
    rw [integral_add_measure (hint_base _) (integrable_smul_dirac (1 - α) z _),
      integral_smul_measure, ENNReal.toReal_ofReal hα_pos.le, smul_eq_mul,
      integral_smul_dirac (by linarith)]
    have hexp_base : ∫ x, (x - (R / 2 + Δ)) ^ 2 ∂(baseLaw3 R σ2) = σ2 + Δ ^ 2 := by
      have hrew : (fun x : ℝ => (x - (R / 2 + Δ)) ^ 2) =
          fun x => (x - R / 2) ^ 2 + (-2 * Δ) * (x - R / 2) + Δ ^ 2 := by ext x; ring
      have h1 : Integrable (fun x : ℝ => (x - R / 2) ^ 2) (baseLaw3 R σ2) := by
        unfold baseLaw3 dirac3
        exact (integrable_smul_dirac _ _ _).add_measure
          ((integrable_smul_dirac _ _ _).add_measure (integrable_smul_dirac _ _ _))
      have h2 : Integrable (fun x : ℝ => (-2 * Δ) * (x - R / 2)) (baseLaw3 R σ2) := by
        unfold baseLaw3 dirac3
        exact (integrable_smul_dirac _ _ _).add_measure
          ((integrable_smul_dirac _ _ _).add_measure (integrable_smul_dirac _ _ _))
      have h12 : Integrable (fun x : ℝ => (x - R / 2) ^ 2 + (-2 * Δ) * (x - R / 2)) (baseLaw3 R σ2) :=
        h1.add h2
      have h3 : Integrable (fun _ : ℝ => Δ ^ 2) (baseLaw3 R σ2) := by
        haveI := hbase.1; exact integrable_const _
      have hid : Integrable (fun x : ℝ => x) (baseLaw3 R σ2) := by
        unfold baseLaw3 dirac3
        exact (integrable_smul_dirac _ _ _).add_measure
          ((integrable_smul_dirac _ _ _).add_measure (integrable_smul_dirac _ _ _))
      haveI := hbase.1
      rw [hrew, integral_add h12 h3, integral_add h1 h2, hbase.2.2.2,
        integral_const_mul, integral_sub hid (integrable_const _), hbase.2.2.1]
      simp
    rw [hexp_base]
    dsimp only [z]
    have h1α_ne : 1 - α ≠ 0 := by linarith
    have hα_mul : α * (Δ / (1 - α)) ^ 2 = σ2 := by
      have h1 : α / (1 - α) ^ 2 = σ2 / Δ ^ 2 := hα_rel
      rw [div_pow]
      have hΔ2_ne : Δ ^ 2 ≠ 0 := (sq_pos_of_pos hΔ_pos).ne'
      field_simp at h1 ⊢
      linarith
    calc α * (σ2 + Δ ^ 2) + (1 - α) * (R / 2 + Δ / (1 - α) - (R / 2 + Δ)) ^ 2
        = α * σ2 + α * (1 - α) * (Δ / (1 - α)) ^ 2 := by field_simp; ring
      _ = α * σ2 + (1 - α) * (α * (Δ / (1 - α)) ^ 2) := by ring
      _ = α * σ2 + (1 - α) * σ2 := by rw [hα_mul]
      _ = σ2 := by ring
  let lr : ℝ → ℝ := fun _ => Real.log (1 / α)
  have hdens : (baseLaw3 R σ2).withDensity (fun x => ENNReal.ofReal (Real.exp (-lr x))) ≤ ν := by
    have hconst : (fun x : ℝ => ENNReal.ofReal (Real.exp (-lr x))) = fun _ => ENNReal.ofReal α := by
      ext _; dsimp only [lr]
      rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hα_pos), one_div, inv_inv]
    rw [hconst, withDensity_const]
    exact Measure.le_add_right le_rfl
  have hkl : ∫ x, lr x ∂(baseLaw3 R σ2) ≤ 3 * Δ ^ 2 / σ2 := by
    haveI := hbase.1
    simp only [lr, integral_const, probReal_univ, one_smul]
    have h1α_sq : (1 / 4 : ℝ) < (1 - α) ^ 2 := by nlinarith only [h1α_gt_half]
    have hinv_le : 1 / α ≤ 4 * (Δ ^ 2 / σ2) := by
      have h1 : 1 / α = 1 / (η * (1 - α) ^ 2) := by
        have hα_ne : α ≠ 0 := hα_pos.ne'
        have h1α_ne : 1 - α ≠ 0 := by linarith only [h1α_gt_half]
        rw [← hα_rel]; field_simp
      rw [h1]
      have h2 : (1 / 4 : ℝ) * η ≤ η * (1 - α) ^ 2 := by nlinarith only [h1α_sq, hη_pos]
      calc 1 / (η * (1 - α) ^ 2) ≤ 1 / ((1 / 4) * η) :=
            one_div_le_one_div_of_le (by positivity) h2
        _ = 4 * (Δ ^ 2 / σ2) := by
            dsimp only [η]
            have hσ_ne : σ2 ≠ 0 := hσ.ne'
            have hΔ2_ne : Δ ^ 2 ≠ 0 := (sq_pos_of_pos hΔ_pos).ne'
            field_simp
    have hu_ge : (1 / 2 : ℝ) ≤ Δ ^ 2 / σ2 := by rw [le_div_iff₀ hσ]; linarith only [hΔ2_gt]
    calc Real.log (1 / α) ≤ Real.log (4 * (Δ ^ 2 / σ2)) :=
          Real.log_le_log (one_div_pos.mpr hα_pos) hinv_le
      _ ≤ 3 * (Δ ^ 2 / σ2) := log_four_mul_le_three_mul hu_ge
      _ = 3 * Δ ^ 2 / σ2 := by ring
  exact ⟨ν, lr, |Real.log (1 / α)|, hν_prob, hν_supp, hmean_ν, hvar_ν, measurable_const,
    fun _ => le_rfl, hdens, hkl⟩

lemma exists_shiftLaw {R σ2 Δ : ℝ} (hR : 0 < R) (hσ : 0 < σ2) (hσ8 : σ2 ≤ R ^ 2 / 8)
    (hΔ0 : 0 ≤ Δ) (hΔ4 : Δ ≤ R / 4) :
    ∃ (ν : Measure ℝ) (lr : ℝ → ℝ) (C : ℝ),
      IsProbabilityMeasure ν ∧
      (∀ᵐ x ∂ν, x ∈ Set.Icc 0 R) ∧
      (∫ x, x ∂ν = R / 2 + Δ) ∧
      (∫ x, (x - (R / 2 + Δ)) ^ 2 ∂ν = σ2) ∧
      Measurable lr ∧
      (∀ x, |lr x| ≤ C) ∧
      (baseLaw3 R σ2).withDensity (fun x => ENNReal.ofReal (Real.exp (-lr x))) ≤ ν ∧
      ∫ x, lr x ∂(baseLaw3 R σ2) ≤ 3 * Δ ^ 2 / σ2 := by
  by_cases hcase : Δ ≤ Real.sqrt (σ2 / 2)
  · exact exists_shiftLaw_caseA hR hσ hσ8 hΔ0 hcase
  · exact exists_shiftLaw_caseB hR hσ hσ8 hΔ4 (not_le.mp hcase)

-- Section 4: Generalized prefixLawOf and Likelihood-Ratio Dominance / Data Processing / Pinsker

def oracleKernelOf {K J : ℕ} (laws : Fin K → Fin J → Measure ℝ) : Kernel (QueryAction K J) ℝ where
  toFun := fun
    | .stop => Measure.dirac 0
    | .ask k j => laws k j
  measurable' := measurable_of_countable _

instance oracleKernelOf_isMarkov {K J : ℕ} (laws : Fin K → Fin J → Measure ℝ)
    [∀ k j, IsProbabilityMeasure (laws k j)] : IsMarkovKernel (oracleKernelOf laws) where
  isProbabilityMeasure := fun q => by
    cases q with
    | stop => simp [oracleKernelOf]; infer_instance
    | ask k j => simp [oracleKernelOf]; infer_instance

def stepKernelOf {K J : ℕ} {B : ℝ} {c : Fin J → ℝ} {hJ : 0 < J}
    (laws : Fin K → Fin J → Measure ℝ) (A : AdaptiveAlg K J B c hJ) (t : Fin (Tmax hJ B c)) :
    Kernel (A.Ω × (Fin t.1 → ℝ)) ℝ :=
  (oracleKernelOf laws).comap (A.query t) (A.query_measurable t)

instance stepKernelOf_isMarkov {K J : ℕ} {B : ℝ} {c : Fin J → ℝ} {hJ : 0 < J}
    (laws : Fin K → Fin J → Measure ℝ) [∀ k j, IsProbabilityMeasure (laws k j)]
    (A : AdaptiveAlg K J B c hJ) (t : Fin (Tmax hJ B c)) :
    IsMarkovKernel (stepKernelOf laws A t) := by
  unfold stepKernelOf; infer_instance

def prefixLawOf {K J : ℕ} {B : ℝ} {c : Fin J → ℝ} {hJ : 0 < J}
    (laws : Fin K → Fin J → Measure ℝ) (A : AdaptiveAlg K J B c hJ) :
    (t : ℕ) → t ≤ Tmax hJ B c → Measure (A.Ω × (Fin t → ℝ))
  | 0, _ => A.μΩ.map (fun ω => (ω, Fin.elim0))
  | t + 1, ht =>
      (prefixLawOf laws A t (Nat.le_of_succ_le ht) ⊗ₘ stepKernelOf laws A ⟨t, ht⟩).map (snocPair t)

instance prefixLawOf_isProb {K J : ℕ} {B : ℝ} {c : Fin J → ℝ} {hJ : 0 < J}
    (laws : Fin K → Fin J → Measure ℝ) [∀ k j, IsProbabilityMeasure (laws k j)]
    (A : AdaptiveAlg K J B c hJ) :
    ∀ (t : ℕ) (ht : t ≤ Tmax hJ B c), IsProbabilityMeasure (prefixLawOf laws A t ht)
  | 0, _ => by
      unfold prefixLawOf
      exact Measure.isProbabilityMeasure_map (measurable_id.prodMk measurable_const).aemeasurable
  | t + 1, ht => by
      unfold prefixLawOf
      haveI := prefixLawOf_isProb laws A t (Nat.le_of_succ_le ht)
      haveI := stepKernelOf_isMarkov laws A ⟨t, ht⟩
      haveI : IsProbabilityMeasure
          (prefixLawOf laws A t (Nat.le_of_succ_le ht) ⊗ₘ stepKernelOf laws A ⟨t, ht⟩) :=
        ⟨by rw [Measure.compProd_apply_univ, measure_univ]⟩
      exact Measure.isProbabilityMeasure_map (measurable_snocPair t).aemeasurable

def trajLawOf {K J : ℕ} {B : ℝ} {c : Fin J → ℝ} {hJ : 0 < J}
    (laws : Fin K → Fin J → Measure ℝ) (A : AdaptiveAlg K J B c hJ) :
    Measure (A.Ω × (Fin (Tmax hJ B c) → ℝ)) :=
  prefixLawOf laws A (Tmax hJ B c) le_rfl

instance trajLawOf_isProb {K J : ℕ} {B : ℝ} {c : Fin J → ℝ} {hJ : 0 < J}
    (laws : Fin K → Fin J → Measure ℝ) [∀ k j, IsProbabilityMeasure (laws k j)]
    (A : AdaptiveAlg K J B c hJ) : IsProbabilityMeasure (trajLawOf laws A) :=
  prefixLawOf_isProb laws A (Tmax hJ B c) le_rfl

lemma prefixLaw_eq_prefixLawOf {K J : ℕ} {B : ℝ} {c : Fin J → ℝ} {hJ : 0 < J}
    {σ2 : Fin K → Fin J → ℝ} {R : ℝ}
    (P : ModelInstance σ2 R) (A : AdaptiveAlg K J B c hJ) :
    ∀ (t : ℕ) (ht : t ≤ Tmax hJ B c), prefixLaw P A t ht = prefixLawOf P.law A t ht
  | 0, _ => rfl
  | t + 1, ht => by
      simp only [prefixLaw, prefixLawOf, prefixLaw_eq_prefixLawOf P A t (Nat.le_of_succ_le ht)]
      rfl

lemma trajLaw_eq_trajLawOf {K J : ℕ} {B : ℝ} {c : Fin J → ℝ} {hJ : 0 < J}
    {σ2 : Fin K → Fin J → ℝ} {R : ℝ}
    (P : ModelInstance σ2 R) (A : AdaptiveAlg K J B c hJ) :
    trajLaw P A = trajLawOf P.law A :=
  prefixLaw_eq_prefixLawOf P A (Tmax hJ B c) le_rfl

lemma measurable_prefixOf {T : ℕ} (t : ℕ) (ht : t ≤ T) :
    Measurable (prefixOf (T := T) t ht) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

lemma prefixOf_snoc_castSucc {t : ℕ} (s : Fin t) (hs : s.1 ≤ t + 1) (x : Fin t → ℝ) (y : ℝ) :
    prefixOf (T := t + 1) s.1 hs (Fin.snoc (α := fun _ => ℝ) x y) =
      prefixOf (T := t) s.1 s.2.le x := by
  ext r
  simp only [prefixOf]
  have h1 : (⟨r.1, lt_of_lt_of_le r.2 hs⟩ : Fin (t + 1)) =
      (⟨r.1, lt_of_lt_of_le r.2 s.2.le⟩ : Fin t).castSucc := rfl
  rw [h1, Fin.snoc_castSucc]

lemma prefixOf_snoc_last {t : ℕ} (h : t ≤ t + 1) (x : Fin t → ℝ) (y : ℝ) :
    prefixOf (T := t + 1) t h (Fin.snoc (α := fun _ => ℝ) x y) = x := by
  ext r
  simp only [prefixOf]
  have h1 : (⟨r.1, lt_of_lt_of_le r.2 h⟩ : Fin (t + 1)) = r.castSucc := rfl
  rw [h1, Fin.snoc_castSucc]

lemma lintegral_compProd_measure {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [SFinite μ] (κ : Kernel α β) [IsSFiniteKernel κ]
    {f : α × β → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂(μ ⊗ₘ κ) = ∫⁻ a, ∫⁻ b, f (a, b) ∂(κ a) ∂μ := by
  rw [Measure.compProd, Kernel.lintegral_compProd _ _ _ hf]
  simp

lemma integral_compProd_measure {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [SFinite μ] (κ : Kernel α β) [IsSFiniteKernel κ]
    {f : α × β → ℝ} (hf : Integrable f (μ ⊗ₘ κ)) :
    ∫ p, f p ∂(μ ⊗ₘ κ) = ∫ a, ∫ b, f (a, b) ∂(κ a) ∂μ := by
  have hf' : Integrable f ((Kernel.const Unit μ ⊗ₖ Kernel.prodMkLeft Unit κ) ()) := hf
  rw [Measure.compProd, ProbabilityTheory.integral_compProd hf']
  simp

lemma prob_real_compl {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {E : Set α} (hE : MeasurableSet E) : μ.real Eᶜ = 1 - μ.real E := by
  simp only [Measure.real]
  rw [measure_compl hE (measure_ne_top μ E), measure_univ,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]

-- Cumulative step function on a prefix
def cumStep {K J : ℕ} {B : ℝ} {c : Fin J → ℝ} {hJ : 0 < J}
    (A : AdaptiveAlg K J B c hJ) (f : QueryAction K J → ℝ → ℝ)
    (t : ℕ) (ht : t ≤ Tmax hJ B c) (z : A.Ω × (Fin t → ℝ)) : ℝ :=
  ∑ s : Fin t, f (A.query ⟨s.1, lt_of_lt_of_le s.2 ht⟩ (z.1, prefixOf s.1 s.2.le z.2)) (z.2 s)

lemma measurable_stepEval {K J : ℕ} {α : Type*} [MeasurableSpace α]
    {f : QueryAction K J → ℝ → α} (hf : ∀ q, Measurable (f q)) :
    Measurable (fun p : QueryAction K J × ℝ => f p.1 p.2) := by
  intro S hS
  have heq : (fun p : QueryAction K J × ℝ => f p.1 p.2) ⁻¹' S =
      ⋃ q : QueryAction K J, ({q} : Set (QueryAction K J)) ×ˢ (f q ⁻¹' S) := by
    ext ⟨q, y⟩; simp
  rw [heq]
  exact MeasurableSet.iUnion fun q => (measurableSet_singleton q).prod (hf q hS)

lemma measurable_cumStep {K J : ℕ} {B : ℝ} {c : Fin J → ℝ} {hJ : 0 < J}
    (A : AdaptiveAlg K J B c hJ) {f : QueryAction K J → ℝ → ℝ} (hf : ∀ q, Measurable (f q))
    (t : ℕ) (ht : t ≤ Tmax hJ B c) :
    Measurable (cumStep A f t ht) := by
  refine Finset.measurable_sum Finset.univ fun s _ => ?_
  have hq : Measurable (fun z : A.Ω × (Fin t → ℝ) =>
      A.query ⟨s.1, lt_of_lt_of_le s.2 ht⟩ (z.1, prefixOf s.1 s.2.le z.2)) :=
    (A.query_measurable _).comp (measurable_fst.prodMk ((measurable_prefixOf s.1 s.2.le).comp measurable_snd))
  exact (measurable_stepEval hf).comp (hq.prodMk ((measurable_pi_apply s).comp measurable_snd))

lemma cumStep_zero {K J : ℕ} {B : ℝ} {c : Fin J → ℝ} {hJ : 0 < J}
    (A : AdaptiveAlg K J B c hJ) (f : QueryAction K J → ℝ → ℝ) (z : A.Ω × (Fin 0 → ℝ)) :
    cumStep A f 0 (Nat.zero_le _) z = 0 := by
  simp [cumStep]

lemma cumStep_snoc {K J : ℕ} {B : ℝ} {c : Fin J → ℝ} {hJ : 0 < J}
    (A : AdaptiveAlg K J B c hJ) (f : QueryAction K J → ℝ → ℝ)
    (t : ℕ) (ht : t + 1 ≤ Tmax hJ B c) (u : A.Ω × (Fin t → ℝ)) (y : ℝ) :
    cumStep A f (t + 1) ht (snocPair t (u, y)) =
      cumStep A f t (Nat.le_of_succ_le ht) u + f (A.query ⟨t, ht⟩ u) y := by
  unfold cumStep snocPair
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Fin.coe_castSucc, Fin.snoc_castSucc]
    rw [prefixOf_snoc_castSucc s _ u.2 y]
  · simp only [Fin.val_last, Fin.snoc_last]
    rw [prefixOf_snoc_last _ u.2 y]

-- General inductive density comparison on prefixLawOf (both <= and =)
lemma prefixLawOf_withDensity_le {K J : ℕ} {B : ℝ} {c : Fin J → ℝ} {hJ : 0 < J}
    (laws0 laws1 : Fin K → Fin J → Measure ℝ)
    [∀ k j, IsProbabilityMeasure (laws0 k j)] [∀ k j, IsProbabilityMeasure (laws1 k j)]
    (A : AdaptiveAlg K J B c hJ)
    (stepF : QueryAction K J → ℝ → ℝ)
    (hmeas : ∀ q, Measurable (stepF q))
    (hstep_nn : ∀ q y, 0 ≤ stepF q y)
    (hstep_le : ∀ q, (oracleKernelOf laws0 q).withDensity (fun y => ENNReal.ofReal (stepF q y)) ≤
      oracleKernelOf laws1 q) :
    ∀ (t : ℕ) (ht : t ≤ Tmax hJ B c),
      (prefixLawOf laws0 A t ht).withDensity
        (fun z => ENNReal.ofReal (∏ s : Fin t, stepF (A.query ⟨s.1, lt_of_lt_of_le s.2 ht⟩
          (z.1, prefixOf s.1 s.2.le z.2)) (z.2 s))) ≤
      prefixLawOf laws1 A t ht
  | 0, _ => by
      have h1 : (fun z : A.Ω × (Fin 0 → ℝ) => ENNReal.ofReal (∏ s : Fin 0, stepF (A.query ⟨s.1, lt_of_lt_of_le s.2 (Nat.zero_le _)⟩
          (z.1, prefixOf s.1 s.2.le z.2)) (z.2 s))) = (1 : A.Ω × (Fin 0 → ℝ) → ℝ≥0∞) := by
        ext _; simp
      rw [h1, withDensity_one]
      exact le_rfl
  | t + 1, ht => by
      have ih := prefixLawOf_withDensity_le laws0 laws1 A stepF hmeas hstep_nn hstep_le t (Nat.le_of_succ_le ht)
      let prodF : (m : ℕ) → (hm : m ≤ Tmax hJ B c) → A.Ω × (Fin m → ℝ) → ℝ :=
        fun m hm z => ∏ s : Fin m, stepF (A.query ⟨s.1, lt_of_lt_of_le s.2 hm⟩
          (z.1, prefixOf s.1 s.2.le z.2)) (z.2 s)
      have hprodF_meas : ∀ m hm, Measurable (prodF m hm) := fun m hm =>
        Finset.measurable_prod Finset.univ fun s _ =>
          (measurable_stepEval hmeas).comp
            (((A.query_measurable _).comp (measurable_fst.prodMk
              ((measurable_prefixOf s.1 s.2.le).comp measurable_snd))).prodMk
              ((measurable_pi_apply s).comp measurable_snd))
      have hprodF_nn : ∀ m hm z, 0 ≤ prodF m hm z := fun m hm z =>
        Finset.prod_nonneg fun _ _ => hstep_nn _ _
      have hsnoc_prod : ∀ u y, prodF (t + 1) ht (snocPair t (u, y)) =
          prodF t (Nat.le_of_succ_le ht) u * stepF (A.query ⟨t, ht⟩ u) y := fun u y => by
        dsimp only [prodF, snocPair]
        rw [Fin.prod_univ_castSucc]
        congr 1
        · refine Finset.prod_congr rfl fun s _ => ?_
          simp only [Fin.coe_castSucc, Fin.snoc_castSucc]
          rw [prefixOf_snoc_castSucc s _ u.2 y]
        · simp only [Fin.val_last, Fin.snoc_last]
          rw [prefixOf_snoc_last _ u.2 y]
      refine Measure.le_iff.mpr fun S hS => ?_
      rw [withDensity_apply _ hS]
      change ∫⁻ z in S, ENNReal.ofReal (prodF (t + 1) ht z)
          ∂((prefixLawOf laws0 A t (Nat.le_of_succ_le ht) ⊗ₘ stepKernelOf laws0 A ⟨t, ht⟩).map (snocPair t)) ≤
        ((prefixLawOf laws1 A t (Nat.le_of_succ_le ht) ⊗ₘ stepKernelOf laws1 A ⟨t, ht⟩).map (snocPair t)) S
      have hf_meas : Measurable (fun z => ENNReal.ofReal (prodF (t + 1) ht z)) :=
        ENNReal.measurable_ofReal.comp (hprodF_meas (t + 1) ht)
      haveI := prefixLawOf_isProb laws0 A t (Nat.le_of_succ_le ht)
      haveI := stepKernelOf_isMarkov laws0 A ⟨t, ht⟩
      haveI := prefixLawOf_isProb laws1 A t (Nat.le_of_succ_le ht)
      haveI := stepKernelOf_isMarkov laws1 A ⟨t, ht⟩
      rw [setLIntegral_map hS hf_meas (measurable_snocPair t),
        ← lintegral_indicator (measurable_snocPair t hS),
        Measure.map_apply (measurable_snocPair t) hS,
        Measure.compProd_apply (measurable_snocPair t hS)]
      have hind_meas : Measurable (((snocPair t) ⁻¹' S).indicator
          (fun p => ENNReal.ofReal (prodF (t + 1) ht (snocPair t p)))) :=
        (hf_meas.comp (measurable_snocPair t)).indicator (measurable_snocPair t hS)
      rw [lintegral_compProd_measure _ _ hind_meas]
      have hinner : ∀ u, ∫⁻ y, ((snocPair t) ⁻¹' S).indicator
            (fun p => ENNReal.ofReal (prodF (t + 1) ht (snocPair t p))) (u, y)
            ∂(stepKernelOf laws0 A ⟨t, ht⟩ u) ≤
          ENNReal.ofReal (prodF t (Nat.le_of_succ_le ht) u) *
            stepKernelOf laws1 A ⟨t, ht⟩ u (Prod.mk u ⁻¹' ((snocPair t) ⁻¹' S)) := by
        intro u
        have hSu : MeasurableSet (Prod.mk u ⁻¹' ((snocPair t) ⁻¹' S)) :=
          measurable_prodMk_left (measurable_snocPair t hS)
        have hpt : ∀ y, ((snocPair t) ⁻¹' S).indicator
              (fun p => ENNReal.ofReal (prodF (t + 1) ht (snocPair t p))) (u, y) =
            ENNReal.ofReal (prodF t (Nat.le_of_succ_le ht) u) *
              (Prod.mk u ⁻¹' ((snocPair t) ⁻¹' S)).indicator
                (fun y => ENNReal.ofReal (stepF (A.query ⟨t, ht⟩ u) y)) y := fun y => by
          by_cases hy : (u, y) ∈ (snocPair t) ⁻¹' S
          · have hy' : y ∈ Prod.mk u ⁻¹' ((snocPair t) ⁻¹' S) := hy
            simp only [Set.indicator_of_mem hy, Set.indicator_of_mem hy', hsnoc_prod]
            exact ENNReal.ofReal_mul (hprodF_nn t (Nat.le_of_succ_le ht) u)
          · have hy' : y ∉ Prod.mk u ⁻¹' ((snocPair t) ⁻¹' S) := hy
            simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']
        simp_rw [hpt]
        have hm1 : Measurable (fun y => ENNReal.ofReal (stepF (A.query ⟨t, ht⟩ u) y)) :=
          ENNReal.measurable_ofReal.comp (hmeas _)
        rw [lintegral_const_mul _ (hm1.indicator hSu),
          lintegral_indicator hSu, ← withDensity_apply _ hSu]
        exact mul_le_mul_left' (Measure.le_iff.mp (hstep_le (A.query ⟨t, ht⟩ u)) _ hSu) _
      have hg_meas : Measurable (fun u => stepKernelOf laws1 A ⟨t, ht⟩ u
          (Prod.mk u ⁻¹' ((snocPair t) ⁻¹' S))) :=
        Kernel.measurable_kernel_prodMk_left (measurable_snocPair t hS)
      calc ∫⁻ u, ∫⁻ y, ((snocPair t) ⁻¹' S).indicator
              (fun p => ENNReal.ofReal (prodF (t + 1) ht (snocPair t p))) (u, y)
              ∂(stepKernelOf laws0 A ⟨t, ht⟩ u)
            ∂(prefixLawOf laws0 A t (Nat.le_of_succ_le ht))
          ≤ ∫⁻ u, ENNReal.ofReal (prodF t (Nat.le_of_succ_le ht) u) *
              stepKernelOf laws1 A ⟨t, ht⟩ u (Prod.mk u ⁻¹' ((snocPair t) ⁻¹' S))
            ∂(prefixLawOf laws0 A t (Nat.le_of_succ_le ht)) := lintegral_mono hinner
        _ = ∫⁻ u, stepKernelOf laws1 A ⟨t, ht⟩ u (Prod.mk u ⁻¹' ((snocPair t) ⁻¹' S))
            ∂((prefixLawOf laws0 A t (Nat.le_of_succ_le ht)).withDensity
              (fun u => ENNReal.ofReal (prodF t (Nat.le_of_succ_le ht) u))) :=
            (lintegral_withDensity_eq_lintegral_mul _
              (ENNReal.measurable_ofReal.comp (hprodF_meas t (Nat.le_of_succ_le ht))) hg_meas).symm
        _ ≤ ∫⁻ u, stepKernelOf laws1 A ⟨t, ht⟩ u (Prod.mk u ⁻¹' ((snocPair t) ⁻¹' S))
            ∂(prefixLawOf laws1 A t (Nat.le_of_succ_le ht)) :=
            lintegral_mono' ih le_rfl

lemma prefixLawOf_withDensity_eq {K J : ℕ} {B : ℝ} {c : Fin J → ℝ} {hJ : 0 < J}
    (laws0 laws1 : Fin K → Fin J → Measure ℝ)
    [∀ k j, IsProbabilityMeasure (laws0 k j)] [∀ k j, IsProbabilityMeasure (laws1 k j)]
    (A : AdaptiveAlg K J B c hJ)
    (stepF : QueryAction K J → ℝ → ℝ)
    (hmeas : ∀ q, Measurable (stepF q))
    (hstep_nn : ∀ q y, 0 ≤ stepF q y)
    (hstep_eq : ∀ q, (oracleKernelOf laws0 q).withDensity (fun y => ENNReal.ofReal (stepF q y)) =
      oracleKernelOf laws1 q) :
    ∀ (t : ℕ) (ht : t ≤ Tmax hJ B c),
      (prefixLawOf laws0 A t ht).withDensity
        (fun z => ENNReal.ofReal (∏ s : Fin t, stepF (A.query ⟨s.1, lt_of_lt_of_le s.2 ht⟩
          (z.1, prefixOf s.1 s.2.le z.2)) (z.2 s))) =
      prefixLawOf laws1 A t ht
  | 0, _ => by
      have h1 : (fun z : A.Ω × (Fin 0 → ℝ) => ENNReal.ofReal (∏ s : Fin 0, stepF (A.query ⟨s.1, lt_of_lt_of_le s.2 (Nat.zero_le _)⟩
          (z.1, prefixOf s.1 s.2.le z.2)) (z.2 s))) = (1 : A.Ω × (Fin 0 → ℝ) → ℝ≥0∞) := by
        ext _; simp
      rw [h1, withDensity_one]
      rfl
  | t + 1, ht => by
      have ih := prefixLawOf_withDensity_eq laws0 laws1 A stepF hmeas hstep_nn hstep_eq t (Nat.le_of_succ_le ht)
      let prodF : (m : ℕ) → (hm : m ≤ Tmax hJ B c) → A.Ω × (Fin m → ℝ) → ℝ :=
        fun m hm z => ∏ s : Fin m, stepF (A.query ⟨s.1, lt_of_lt_of_le s.2 hm⟩
          (z.1, prefixOf s.1 s.2.le z.2)) (z.2 s)
      have hprodF_meas : ∀ m hm, Measurable (prodF m hm) := fun m hm =>
        Finset.measurable_prod Finset.univ fun s _ =>
          (measurable_stepEval hmeas).comp
            (((A.query_measurable _).comp (measurable_fst.prodMk
              ((measurable_prefixOf s.1 s.2.le).comp measurable_snd))).prodMk
              ((measurable_pi_apply s).comp measurable_snd))
      have hprodF_nn : ∀ m hm z, 0 ≤ prodF m hm z := fun m hm z =>
        Finset.prod_nonneg fun _ _ => hstep_nn _ _
      have hsnoc_prod : ∀ u y, prodF (t + 1) ht (snocPair t (u, y)) =
          prodF t (Nat.le_of_succ_le ht) u * stepF (A.query ⟨t, ht⟩ u) y := fun u y => by
        dsimp only [prodF, snocPair]
        rw [Fin.prod_univ_castSucc]
        congr 1
        · refine Finset.prod_congr rfl fun s _ => ?_
          simp only [Fin.coe_castSucc, Fin.snoc_castSucc]
          rw [prefixOf_snoc_castSucc s _ u.2 y]
        · simp only [Fin.val_last, Fin.snoc_last]
          rw [prefixOf_snoc_last _ u.2 y]
      ext S hS
      rw [withDensity_apply _ hS]
      change ∫⁻ z in S, ENNReal.ofReal (prodF (t + 1) ht z)
          ∂((prefixLawOf laws0 A t (Nat.le_of_succ_le ht) ⊗ₘ stepKernelOf laws0 A ⟨t, ht⟩).map (snocPair t)) =
        ((prefixLawOf laws1 A t (Nat.le_of_succ_le ht) ⊗ₘ stepKernelOf laws1 A ⟨t, ht⟩).map (snocPair t)) S
      have hf_meas : Measurable (fun z => ENNReal.ofReal (prodF (t + 1) ht z)) :=
        ENNReal.measurable_ofReal.comp (hprodF_meas (t + 1) ht)
      haveI := prefixLawOf_isProb laws0 A t (Nat.le_of_succ_le ht)
      haveI := stepKernelOf_isMarkov laws0 A ⟨t, ht⟩
      haveI := prefixLawOf_isProb laws1 A t (Nat.le_of_succ_le ht)
      haveI := stepKernelOf_isMarkov laws1 A ⟨t, ht⟩
      rw [setLIntegral_map hS hf_meas (measurable_snocPair t),
        ← lintegral_indicator (measurable_snocPair t hS),
        Measure.map_apply (measurable_snocPair t) hS,
        Measure.compProd_apply (measurable_snocPair t hS)]
      have hind_meas : Measurable (((snocPair t) ⁻¹' S).indicator
          (fun p => ENNReal.ofReal (prodF (t + 1) ht (snocPair t p)))) :=
        (hf_meas.comp (measurable_snocPair t)).indicator (measurable_snocPair t hS)
      rw [lintegral_compProd_measure _ _ hind_meas]
      have hinner : ∀ u, ∫⁻ y, ((snocPair t) ⁻¹' S).indicator
            (fun p => ENNReal.ofReal (prodF (t + 1) ht (snocPair t p))) (u, y)
            ∂(stepKernelOf laws0 A ⟨t, ht⟩ u) =
          ENNReal.ofReal (prodF t (Nat.le_of_succ_le ht) u) *
            stepKernelOf laws1 A ⟨t, ht⟩ u (Prod.mk u ⁻¹' ((snocPair t) ⁻¹' S)) := by
        intro u
        have hSu : MeasurableSet (Prod.mk u ⁻¹' ((snocPair t) ⁻¹' S)) :=
          measurable_prodMk_left (measurable_snocPair t hS)
        have hpt : ∀ y, ((snocPair t) ⁻¹' S).indicator
              (fun p => ENNReal.ofReal (prodF (t + 1) ht (snocPair t p))) (u, y) =
            ENNReal.ofReal (prodF t (Nat.le_of_succ_le ht) u) *
              (Prod.mk u ⁻¹' ((snocPair t) ⁻¹' S)).indicator
                (fun y => ENNReal.ofReal (stepF (A.query ⟨t, ht⟩ u) y)) y := fun y => by
          by_cases hy : (u, y) ∈ (snocPair t) ⁻¹' S
          · have hy' : y ∈ Prod.mk u ⁻¹' ((snocPair t) ⁻¹' S) := hy
            simp only [Set.indicator_of_mem hy, Set.indicator_of_mem hy', hsnoc_prod]
            exact ENNReal.ofReal_mul (hprodF_nn t (Nat.le_of_succ_le ht) u)
          · have hy' : y ∉ Prod.mk u ⁻¹' ((snocPair t) ⁻¹' S) := hy
            simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']
        simp_rw [hpt]
        have hm1 : Measurable (fun y => ENNReal.ofReal (stepF (A.query ⟨t, ht⟩ u) y)) :=
          ENNReal.measurable_ofReal.comp (hmeas _)
        rw [lintegral_const_mul _ (hm1.indicator hSu),
          lintegral_indicator hSu, ← withDensity_apply _ hSu]
        change ENNReal.ofReal (prodF t (Nat.le_of_succ_le ht) u) *
            ((oracleKernelOf laws0 (A.query ⟨t, ht⟩ u)).withDensity
              (fun y => ENNReal.ofReal (stepF (A.query ⟨t, ht⟩ u) y))
              (Prod.mk u ⁻¹' ((snocPair t) ⁻¹' S))) = _
        rw [hstep_eq (A.query ⟨t, ht⟩ u)]
        rfl
      have hg_meas : Measurable (fun u => stepKernelOf laws1 A ⟨t, ht⟩ u
          (Prod.mk u ⁻¹' ((snocPair t) ⁻¹' S))) :=
        Kernel.measurable_kernel_prodMk_left (measurable_snocPair t hS)
      simp_rw [hinner]
      have hpf_meas : Measurable (fun u => ENNReal.ofReal (prodF t (Nat.le_of_succ_le ht) u)) :=
        ENNReal.measurable_ofReal.comp (hprodF_meas t (Nat.le_of_succ_le ht))
      have hEq := (lintegral_withDensity_eq_lintegral_mul
        (prefixLawOf laws0 A t (Nat.le_of_succ_le ht)) hpf_meas hg_meas).symm
      exact hEq.trans (congrArg (fun μ => ∫⁻ u, stepKernelOf laws1 A ⟨t, ht⟩ u
        (Prod.mk u ⁻¹' ((snocPair t) ⁻¹' S)) ∂μ) ih)

-- Data Processing and Pinsker from density dominance μ0.withDensity (ofReal ∘ exp(-Λ)) <= μ1
lemma set_kl_le_setIntegral {α : Type*} [MeasurableSpace α]
    {μ0 μ1 : Measure α} [IsProbabilityMeasure μ0] [IsProbabilityMeasure μ1]
    {Λ : α → ℝ} (hΛ_meas : Measurable Λ) {C : ℝ} (hΛ_bd : ∀ z, |Λ z| ≤ C)
    (hdens : μ0.withDensity (fun z => ENNReal.ofReal (Real.exp (-Λ z))) ≤ μ1)
    {A : Set α} (hA : MeasurableSet A) (hA_pos : 0 < μ0.real A) :
    0 < μ1.real A ∧ μ0.real A * Real.log (μ0.real A / μ1.real A) ≤ ∫ z in A, Λ z ∂μ0 := by
  have hint_Λ : IntegrableOn Λ A μ0 :=
    (Integrable.of_bound hΛ_meas.aestronglyMeasurable C (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact hΛ_bd z)).integrableOn
  have hint_exp : IntegrableOn (fun z => Real.exp (-Λ z)) A μ0 :=
    (Integrable.of_bound (Real.continuous_exp.measurable.comp hΛ_meas.neg).aestronglyMeasurable
      (Real.exp C) (ae_of_all _ fun z => by
        dsimp only [Function.comp_apply]
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hΛ_bd z)).1]))).integrableOn
  have hexp_le_μ1 : ∫ z in A, Real.exp (-Λ z) ∂μ0 ≤ μ1.real A := by
    have h1 : ENNReal.ofReal (∫ z in A, Real.exp (-Λ z) ∂μ0) =
        ∫⁻ z in A, ENNReal.ofReal (Real.exp (-Λ z)) ∂μ0 :=
      ofReal_integral_eq_lintegral_ofReal hint_exp (ae_of_all _ fun _ => (Real.exp_pos _).le)
    have h2 : ∫⁻ z in A, ENNReal.ofReal (Real.exp (-Λ z)) ∂μ0 ≤ μ1 A := by
      rw [← withDensity_apply _ hA]; exact Measure.le_iff.mp hdens A hA
    have h3 := ENNReal.toReal_mono (measure_ne_top μ1 A) (h1 ▸ h2)
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ => (Real.exp_pos _).le)] at h3
  set c := (∫ z in A, Λ z ∂μ0) / μ0.real A
  have hpt : ∀ z, Real.exp (-c) * (1 - (Λ z - c)) ≤ Real.exp (-Λ z) := fun z => by
    have h1 := Real.add_one_le_exp (-(Λ z - c))
    have h2 : Real.exp (-c) * Real.exp (-(Λ z - c)) = Real.exp (-Λ z) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-c)).le
    linarith
  have hint_lhs : IntegrableOn (fun z => Real.exp (-c) * (1 - (Λ z - c))) A μ0 :=
    ((integrable_const (1 : ℝ)).sub (hint_Λ.sub (integrable_const c))).const_mul (Real.exp (-c))
  have hlow : Real.exp (-c) * μ0.real A ≤ ∫ z in A, Real.exp (-Λ z) ∂μ0 := by
    have hmono := setIntegral_mono hint_lhs hint_exp hpt
    have heval : ∫ z in A, Real.exp (-c) * (1 - (Λ z - c)) ∂μ0 = Real.exp (-c) * μ0.real A := by
      have hsub1 : IntegrableOn (fun z => Λ z - c) A μ0 := hint_Λ.sub (integrable_const c)
      rw [integral_const_mul,
        integral_sub (integrable_const (1 : ℝ)) hsub1,
        integral_sub hint_Λ (integrable_const c),
        setIntegral_const, setIntegral_const]
      simp only [smul_eq_mul, mul_one]
      have hmul : c * μ0.real A = ∫ z in A, Λ z ∂μ0 := div_mul_cancel₀ _ hA_pos.ne'
      rw [show μ0.real A * c = c * μ0.real A by ring, hmul]
      ring
    linarith
  have hpos1 : 0 < μ1.real A := lt_of_lt_of_le (mul_pos (Real.exp_pos (-c)) hA_pos) (le_trans hlow hexp_le_μ1)
  have hlog : Real.log (Real.exp (-c) * μ0.real A) ≤ Real.log (μ1.real A) :=
    Real.log_le_log (mul_pos (Real.exp_pos (-c)) hA_pos) (le_trans hlow hexp_le_μ1)
  rw [Real.log_mul (Real.exp_pos (-c)).ne' hA_pos.ne', Real.log_exp] at hlog
  have hdiv : Real.log (μ0.real A / μ1.real A) ≤ c := by
    rw [Real.log_div hA_pos.ne' hpos1.ne']; linarith
  have hfinal := mul_le_mul_of_nonneg_left hdiv hA_pos.le
  rw [mul_div_cancel₀ _ hA_pos.ne'] at hfinal
  exact ⟨hpos1, hfinal⟩

lemma two_mul_one_sub_sq_le_log_inv {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    2 * (1 - u) ^ 2 ≤ Real.log (1 / u) := by
  let g : ℝ → ℝ := fun t => -Real.log t - 2 * (1 - t) ^ 2
  have hg1 : g 1 = 0 := by simp [g]
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (-(1 - 2 * t) ^ 2 / t) t := by
    intro t ⟨ht0, _⟩
    have hd1 : HasDerivAt (fun x => -Real.log x) (-t⁻¹) t := (Real.hasDerivAt_log ht0.ne').neg
    have hd2 : HasDerivAt (fun x => 2 * (1 - x) ^ 2) (2 * (2 * (1 - t) ^ (2 - 1) * (-1))) t := by
      have hsub : HasDerivAt (fun x => 1 - x) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      exact (hsub.pow 2).const_mul 2
    convert hd1.sub hd2 using 1
    field_simp; ring
  have hanti : AntitoneOn g (Set.Icc u 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc u 1) ?_ ?_ ?_
    · refine ContinuousOn.sub ?_ ?_
      · exact (Real.continuousOn_log.mono fun t ht => Set.mem_compl_singleton_iff.mpr
          (lt_of_lt_of_le hu0 ht.1).ne').neg
      · exact (continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderiv t ⟨lt_trans hu0 ht.1, ht.2⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht01 : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hu0 ht.1, ht.2⟩
      rw [(hderiv t ht01).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) ht01.1.le
  have hge := hanti (Set.left_mem_Icc.mpr hu1) (Set.right_mem_Icc.mpr hu1) hu1
  simp only [g, hg1] at hge
  rw [one_div, Real.log_inv]
  linarith

lemma data_processing_conf {α : Type*} [MeasurableSpace α]
    {μ0 μ1 : Measure α} [IsProbabilityMeasure μ0] [IsProbabilityMeasure μ1]
    {Λ : α → ℝ} (hΛ_meas : Measurable Λ) {C : ℝ} (hΛ_bd : ∀ z, |Λ z| ≤ C)
    (hdens : μ0.withDensity (fun z => ENNReal.ofReal (Real.exp (-Λ z))) ≤ μ1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    {E : Set α} (hE : MeasurableSet E)
    (hp0_ge : 1 - δ ≤ μ0.real E) (hp1_le : μ1.real E ≤ δ) :
    (1 / 3) * Real.log (1 / δ) < ∫ z, Λ z ∂μ0 := by
  have hp0_pos : 0 < μ0.real E := by linarith
  have hp0_le1 : μ0.real E ≤ 1 := by
    simp only [Measure.real]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hint_Λ : Integrable Λ μ0 :=
    Integrable.of_bound hΛ_meas.aestronglyMeasurable C (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact hΛ_bd z)
  obtain ⟨hp1_pos, hE_kl⟩ := set_kl_le_setIntegral hΛ_meas hΛ_bd hdens hE hp0_pos
  by_cases hp0_eq1 : μ0.real E = 1
  · have hcompl_zero : μ0 Eᶜ = 0 := by
      have hE1 : μ0 E = 1 := by
        have h1 : (μ0 E).toReal = 1 := hp0_eq1
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ0 E), h1, ENNReal.ofReal_one]
      rw [measure_compl hE (measure_ne_top μ0 E), measure_univ, hE1, tsub_self]
    have hint_eq : ∫ z in E, Λ z ∂μ0 = ∫ z, Λ z ∂μ0 := by
      rw [← integral_add_compl hE hint_Λ, setIntegral_measure_zero _ hcompl_zero, add_zero]
    rw [hp0_eq1, one_mul, hint_eq] at hE_kl
    have hlog_pos := log_inv_delta_pos hδ0 hδ4
    have hlog_ge : Real.log (1 / δ) ≤ Real.log (1 / μ1.real E) :=
      Real.log_le_log (one_div_pos.mpr hδ0) (one_div_le_one_div_of_le hp1_pos hp1_le)
    linarith
  · have hp0_lt1 : μ0.real E < 1 := lt_of_le_of_ne hp0_le1 hp0_eq1
    have hEc_val : μ0.real Eᶜ = 1 - μ0.real E := prob_real_compl hE
    have hEc_val1 : μ1.real Eᶜ = 1 - μ1.real E := prob_real_compl hE
    obtain ⟨_, hEc_kl⟩ := set_kl_le_setIntegral hΛ_meas hΛ_bd hdens hE.compl (by linarith)
    rw [hEc_val, hEc_val1] at hEc_kl
    have hsum_int : (∫ z in E, Λ z ∂μ0) + (∫ z in Eᶜ, Λ z ∂μ0) = ∫ z, Λ z ∂μ0 :=
      integral_add_compl hE hint_Λ
    have hkl_le : klBinary (μ0.real E) (μ1.real E) ≤ ∫ z, Λ z ∂μ0 := by
      unfold klBinary; linarith
    have hmono : klBinary (1 - δ) δ ≤ klBinary (μ0.real E) (μ1.real E) :=
      klBinary_mono hp0_ge hp0_lt1 (by linarith) hp1_pos hp1_le (by linarith) (by linarith)
    exact lt_of_lt_of_le (klBinary_one_sub_delta_gt hδ0 hδ4) (le_trans hmono hkl_le)

lemma pinsker_of_withDensity_le {α : Type*} [MeasurableSpace α]
    {μ0 μ1 : Measure α} [IsProbabilityMeasure μ0] [IsProbabilityMeasure μ1]
    {Λ : α → ℝ} (hΛ_meas : Measurable Λ) {C : ℝ} (hΛ_bd : ∀ z, |Λ z| ≤ C)
    (hdens : μ0.withDensity (fun z => ENNReal.ofReal (Real.exp (-Λ z))) ≤ μ1)
    {E : Set α} (hE : MeasurableSet E) :
    2 * (μ0.real E - μ1.real E) ^ 2 ≤ ∫ z, Λ z ∂μ0 := by
  have hp0_nn : 0 ≤ μ0.real E := measureReal_nonneg
  have hp0_le1 : μ0.real E ≤ 1 := by
    simp only [Measure.real]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hp1_le1 : μ1.real E ≤ 1 := by
    simp only [Measure.real]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hint_Λ : Integrable Λ μ0 :=
    Integrable.of_bound hΛ_meas.aestronglyMeasurable C (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact hΛ_bd z)
  by_cases h0 : μ0.real E = 0
  · have hE_zero : μ0 E = 0 := by
      have h1 : (μ0 E).toReal = 0 := h0
      exact (ENNReal.toReal_eq_zero_iff _).mp h1 |>.resolve_right (measure_ne_top μ0 E)
    have hEc_val : μ0.real Eᶜ = 1 := by rw [prob_real_compl hE, h0]; ring
    have hEc_val1 : μ1.real Eᶜ = 1 - μ1.real E := prob_real_compl hE
    obtain ⟨hpos1c, hEc_kl⟩ := set_kl_le_setIntegral hΛ_meas hΛ_bd hdens hE.compl (by linarith)
    rw [hEc_val, one_mul, hEc_val1] at hEc_kl
    have hint_eq : ∫ z in Eᶜ, Λ z ∂μ0 = ∫ z, Λ z ∂μ0 := by
      rw [← integral_add_compl hE hint_Λ, setIntegral_measure_zero _ hE_zero, zero_add]
    rw [hint_eq] at hEc_kl
    have h2 := two_mul_one_sub_sq_le_log_inv (u := 1 - μ1.real E) (by linarith) (by linarith [measureReal_nonneg (μ := μ1) (s := E)])
    rw [h0]; convert le_trans h2 hEc_kl using 2; ring
  · by_cases h1 : μ0.real E = 1
    · have hEc_zero : μ0 Eᶜ = 0 := by
        have hE1 : μ0 E = 1 := by
          rw [← ENNReal.ofReal_toReal (measure_ne_top μ0 E), show (μ0 E).toReal = 1 from h1, ENNReal.ofReal_one]
        rw [measure_compl hE (measure_ne_top μ0 E), measure_univ, hE1, tsub_self]
      obtain ⟨hp1_pos, hE_kl⟩ := set_kl_le_setIntegral hΛ_meas hΛ_bd hdens hE (by linarith)
      rw [h1, one_mul] at hE_kl
      have hint_eq : ∫ z in E, Λ z ∂μ0 = ∫ z, Λ z ∂μ0 := by
        rw [← integral_add_compl hE hint_Λ, setIntegral_measure_zero _ hEc_zero, add_zero]
      rw [hint_eq] at hE_kl
      have h2 := two_mul_one_sub_sq_le_log_inv hp1_pos hp1_le1
      rw [h1]; exact le_trans h2 hE_kl
    · have hp0_pos : 0 < μ0.real E := lt_of_le_of_ne hp0_nn (Ne.symm h0)
      have hp0_lt1 : μ0.real E < 1 := lt_of_le_of_ne hp0_le1 h1
      have hEc_val : μ0.real Eᶜ = 1 - μ0.real E := prob_real_compl hE
      have hEc_val1 : μ1.real Eᶜ = 1 - μ1.real E := prob_real_compl hE
      obtain ⟨hp1_pos, hE_kl⟩ := set_kl_le_setIntegral hΛ_meas hΛ_bd hdens hE hp0_pos
      obtain ⟨hp1c_pos, hEc_kl⟩ := set_kl_le_setIntegral hΛ_meas hΛ_bd hdens hE.compl (by linarith)
      rw [hEc_val, hEc_val1] at hEc_kl
      have hsum_int : (∫ z in E, Λ z ∂μ0) + (∫ z in Eᶜ, Λ z ∂μ0) = ∫ z, Λ z ∂μ0 :=
        integral_add_compl hE hint_Λ
      have hkl_le : klBinary (μ0.real E) (μ1.real E) ≤ ∫ z, Λ z ∂μ0 := by
        unfold klBinary; linarith
      exact le_trans (klBinary_ge_two_mul_sq hp0_pos hp0_lt1 hp1_pos (by linarith)) hkl_le

-- Section 5: Expected Step Sums, Query Counts, and Martingale Variance Identity

def queryCount {K J : ℕ} {B : ℝ} {c : Fin J → ℝ} {hJ : 0 < J}
    (A : AdaptiveAlg K J B c hJ) (k : Fin K) (j : Fin J)
    (z : A.Ω × (Fin (Tmax hJ B c) → ℝ)) : ℝ :=
  ∑ s : Fin (Tmax hJ B c),
    if A.query s (z.1, prefixOf s.1 s.2.le z.2) = .ask k j then 1 else 0

lemma measurable_queryCount {K J : ℕ} {B : ℝ} {c : Fin J → ℝ} {hJ : 0 < J}
    (A : AdaptiveAlg K J B c hJ) (k : Fin K) (j : Fin J) :
    Measurable (queryCount A k j) :=
  Finset.measurable_sum Finset.univ fun s _ => by
    have hf : Measurable (fun a : A.Ω × (Fin (Tmax hJ B c) → ℝ) =>
        A.query s (a.1, prefixOf s.1 s.2.le a.2)) :=
      (A.query_measurable s).comp
        (measurable_fst.prodMk ((measurable_prefixOf s.1 s.2.le).comp measurable_snd))
    have hms : MeasurableSet {a : A.Ω × (Fin (Tmax hJ B c) → ℝ) |
        A.query s (a.1, prefixOf s.1 s.2.le a.2) = .ask k j} := by
      simpa only [Set.preimage, Set.mem_singleton_iff] using
        hf (measurableSet_singleton (QueryAction.ask k j))
    exact Measurable.ite hms measurable_const measurable_const

lemma queryCount_nonneg {K J : ℕ} {B : ℝ} {c : Fin J → ℝ} {hJ : 0 < J}
    (A : AdaptiveAlg K J B c hJ) (k : Fin K) (j : Fin J) (z : A.Ω × (Fin (Tmax hJ B c) → ℝ)) :
    0 ≤ queryCount A k j z :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

lemma queryCount_le_Tmax {K J : ℕ} {B : ℝ} {c : Fin J → ℝ} {hJ : 0 < J}
    (A : AdaptiveAlg K J B c hJ) (k : Fin K) (j : Fin J) (z : A.Ω × (Fin (Tmax hJ B c) → ℝ)) :
    queryCount A k j z ≤ (Tmax hJ B c : ℝ) := by
  calc queryCount A k j z ≤ ∑ _s : Fin (Tmax hJ B c), (1 : ℝ) :=
        Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
    _ = (Tmax hJ B c : ℝ) := by simp

lemma sum_cost_queryCount_le_B {K J : ℕ} {B : ℝ} {c : Fin J → ℝ} {hJ : 0 < J}
    (A : AdaptiveAlg K J B c hJ) (z : A.Ω × (Fin (Tmax hJ B c) → ℝ)) :
    ∑ k : Fin K, ∑ j : Fin J, c j * queryCount A k j z ≤ B := by
  have heq : ∑ k : Fin K, ∑ j : Fin J, c j * queryCount A k j z =
      ∑ s : Fin (Tmax hJ B c), stepCost c (A.query s (z.1, prefixOf s.1 s.2.le z.2)) := by
    simp only [queryCount, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ j : Fin J, ∑ k : Fin K, ∑ s : Fin (Tmax hJ B c),
            c j * (if A.query s (z.1, prefixOf s.1 s.2.le z.2) = .ask k j then (1 : ℝ) else 0)
        = ∑ j : Fin J, ∑ s : Fin (Tmax hJ B c), ∑ k : Fin K,
            c j * (if A.query s (z.1, prefixOf s.1 s.2.le z.2) = .ask k j then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ s : Fin (Tmax hJ B c), ∑ j : Fin J, ∑ k : Fin K,
            c j * (if A.query s (z.1, prefixOf s.1 s.2.le z.2) = .ask k j then (1 : ℝ) else 0) :=
          Finset.sum_comm
      _ = ∑ s : Fin (Tmax hJ B c), stepCost c (A.query s (z.1, prefixOf s.1 s.2.le z.2)) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          cases hq : A.query s (z.1, prefixOf s.1 s.2.le z.2) with
          | stop => simp [stepCost]
          | ask k0 j0 =>
            simp only [stepCost, QueryAction.ask.injEq]
            rw [Finset.sum_eq_single j0 (fun j _ hj => by simp [hj.symm]) (fun h => absurd (Finset.mem_univ j0) h)]
            rw [Finset.sum_eq_single k0 (fun k _ hk => by simp [hk.symm]) (fun h => absurd (Finset.mem_univ k0) h)]
            simp
  rw [heq]
  exact A.budget_le z.1 z.2

lemma integral_cumStep_eq {K J : ℕ} {B : ℝ} {c : Fin J → ℝ} {hJ : 0 < J}
    (laws : Fin K → Fin J → Measure ℝ) [∀ k j, IsProbabilityMeasure (laws k j)]
    (A : AdaptiveAlg K J B c hJ)
    (f : QueryAction K J → ℝ → ℝ) (hf_meas : ∀ q, Measurable (f q))
    {C : ℝ} (hf_bd : ∀ q y, |f q y| ≤ C) :
    ∀ (t : ℕ) (ht : t ≤ Tmax hJ B c),
      ∫ z, cumStep A f t ht z ∂(prefixLawOf laws A t ht) =
      ∫ z, (∑ s : Fin t, ∫ y, f (A.query ⟨s.1, lt_of_lt_of_le s.2 ht⟩
        (z.1, prefixOf s.1 s.2.le z.2)) y
        ∂(oracleKernelOf laws (A.query ⟨s.1, lt_of_lt_of_le s.2 ht⟩
          (z.1, prefixOf s.1 s.2.le z.2)))) ∂(prefixLawOf laws A t ht)
  | 0, _ => by simp [cumStep]
  | t + 1, ht => by
      have ih := integral_cumStep_eq laws A f hf_meas hf_bd t (Nat.le_of_succ_le ht)
      let g : QueryAction K J → ℝ := fun q => ∫ y, f q y ∂(oracleKernelOf laws q)
      have hg_bd : ∀ q, |g q| ≤ C := fun q => by
        dsimp only [g]
        calc |∫ y, f q y ∂(oracleKernelOf laws q)|
            ≤ ∫ y, |f q y| ∂(oracleKernelOf laws q) := abs_integral_le_integral_abs
          _ ≤ ∫ _y, C ∂(oracleKernelOf laws q) :=
              integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const C)
                (ae_of_all _ (hf_bd q))
          _ = C := by simp
      have hC_nn : 0 ≤ C := le_trans (abs_nonneg _) (hf_bd .stop 0)
      haveI := prefixLawOf_isProb laws A t (Nat.le_of_succ_le ht)
      haveI := stepKernelOf_isMarkov laws A ⟨t, ht⟩
      haveI : IsProbabilityMeasure
          (prefixLawOf laws A t (Nat.le_of_succ_le ht) ⊗ₘ stepKernelOf laws A ⟨t, ht⟩) :=
        ⟨by rw [Measure.compProd_apply_univ, measure_univ]⟩
      set μt := prefixLawOf laws A t (Nat.le_of_succ_le ht)
      set κt := stepKernelOf laws A ⟨t, ht⟩
      -- Rewrite LHS via integral_map + integral_compProd_measure
      have hLHS_int : Integrable (fun p => cumStep A f (t + 1) ht (snocPair t p)) (μt ⊗ₘ κt) :=
        Integrable.of_bound ((measurable_cumStep A hf_meas (t + 1) ht).comp (measurable_snocPair t)).aestronglyMeasurable
          (((t + 1 : ℕ) : ℝ) * C) (ae_of_all _ fun p => by
            rw [Real.norm_eq_abs]
            calc |cumStep A f (t + 1) ht (snocPair t p)|
                ≤ ∑ s : Fin (t + 1), |f _ _| := abs_sum_le_sum_abs _ _
              _ ≤ ∑ _s : Fin (t + 1), C := Finset.sum_le_sum fun _ _ => hf_bd _ _
              _ = ((t + 1 : ℕ) : ℝ) * C := by simp)
      have hLHS : ∫ z, cumStep A f (t + 1) ht z ∂(prefixLawOf laws A (t + 1) ht) =
          (∫ u, cumStep A f t (Nat.le_of_succ_le ht) u ∂μt) +
          (∫ u, g (A.query ⟨t, ht⟩ u) ∂μt) := by
        unfold prefixLawOf
        rw [integral_map (measurable_snocPair t).aemeasurable
          (measurable_cumStep A hf_meas (t + 1) ht).aestronglyMeasurable,
          integral_compProd_measure μt κt hLHS_int]
        have hstep_eval : ∀ u, ∫ y, cumStep A f (t + 1) ht (snocPair t (u, y)) ∂(κt u) =
            cumStep A f t (Nat.le_of_succ_le ht) u + g (A.query ⟨t, ht⟩ u) := fun u => by
          simp_rw [cumStep_snoc]
          have hint_y : Integrable (fun y => f (A.query ⟨t, ht⟩ u) y) (κt u) :=
            Integrable.of_bound (hf_meas _).aestronglyMeasurable C
              (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hf_bd _ y)
          rw [integral_add (integrable_const _) hint_y, integral_const, probReal_univ, one_smul]
          rfl
        simp_rw [hstep_eval]
        have h1 : Integrable (cumStep A f t (Nat.le_of_succ_le ht)) μt :=
          Integrable.of_bound (measurable_cumStep A hf_meas t (Nat.le_of_succ_le ht)).aestronglyMeasurable
            ((t : ℝ) * C) (ae_of_all _ fun u => by
              rw [Real.norm_eq_abs]
              exact (abs_sum_le_sum_abs _ _).trans
                ((Finset.sum_le_sum fun _ _ => hf_bd _ _).trans (by simp)))
        have h2 : Integrable (fun u => g (A.query ⟨t, ht⟩ u)) μt :=
          Integrable.of_bound ((measurable_of_countable g).comp (A.query_measurable _)).aestronglyMeasurable
            C (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hg_bd _)
        exact integral_add h1 h2
      -- Rewrite RHS via integral_map + integral_compProd_measure
      let sumG : (m : ℕ) → (hm : m ≤ Tmax hJ B c) → A.Ω × (Fin m → ℝ) → ℝ :=
        fun m hm z => ∑ s : Fin m, g (A.query ⟨s.1, lt_of_lt_of_le s.2 hm⟩ (z.1, prefixOf s.1 s.2.le z.2))
      have hsumG_meas : ∀ m hm, Measurable (sumG m hm) := fun m hm =>
        Finset.measurable_sum Finset.univ fun s _ =>
          (measurable_of_countable g).comp ((A.query_measurable _).comp
            (measurable_fst.prodMk ((measurable_prefixOf s.1 s.2.le).comp measurable_snd)))
      have hsumG_snoc : ∀ u y, sumG (t + 1) ht (snocPair t (u, y)) =
          sumG t (Nat.le_of_succ_le ht) u + g (A.query ⟨t, ht⟩ u) := fun u y => by
        dsimp only [sumG, snocPair]
        rw [Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun s _ => ?_
          simp only [Fin.coe_castSucc]; rw [prefixOf_snoc_castSucc s _ u.2 y]
        · simp only [Fin.val_last]; rw [prefixOf_snoc_last _ u.2 y]
      have hRHS_int : Integrable (fun p => sumG (t + 1) ht (snocPair t p)) (μt ⊗ₘ κt) :=
        Integrable.of_bound ((hsumG_meas (t + 1) ht).comp (measurable_snocPair t)).aestronglyMeasurable
          (((t + 1 : ℕ) : ℝ) * C) (ae_of_all _ fun p => by
            rw [Real.norm_eq_abs]
            exact (abs_sum_le_sum_abs _ _).trans
              ((Finset.sum_le_sum fun _ _ => hg_bd _).trans (by simp)))
      have hRHS : ∫ z, sumG (t + 1) ht z ∂(prefixLawOf laws A (t + 1) ht) =
          (∫ u, sumG t (Nat.le_of_succ_le ht) u ∂μt) +
          (∫ u, g (A.query ⟨t, ht⟩ u) ∂μt) := by
        unfold prefixLawOf
        rw [integral_map (measurable_snocPair t).aemeasurable (hsumG_meas (t + 1) ht).aestronglyMeasurable,
          integral_compProd_measure μt κt hRHS_int]
        simp_rw [hsumG_snoc, integral_const, probReal_univ, one_smul]
        have h1 : Integrable (sumG t (Nat.le_of_succ_le ht)) μt :=
          Integrable.of_bound (hsumG_meas t (Nat.le_of_succ_le ht)).aestronglyMeasurable
            ((t : ℝ) * C) (ae_of_all _ fun u => by
              rw [Real.norm_eq_abs]
              exact (abs_sum_le_sum_abs _ _).trans
                ((Finset.sum_le_sum fun _ _ => hg_bd _).trans (by simp)))
        have h2 : Integrable (fun u => g (A.query ⟨t, ht⟩ u)) μt :=
          Integrable.of_bound ((measurable_of_countable g).comp (A.query_measurable _)).aestronglyMeasurable
            C (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hg_bd _)
        exact integral_add h1 h2
      change ∫ z, cumStep A f (t + 1) ht z ∂(prefixLawOf laws A (t + 1) ht) =
        ∫ z, sumG (t + 1) ht z ∂(prefixLawOf laws A (t + 1) ht)
      rw [hLHS, hRHS, ih]

-- Specialization: expected cumulative log-likelihood ratio <= sum_{k,j} E[N_{kj}] * kl_bound_{kj}
lemma expect_cumLR_le {K J : ℕ} {B : ℝ} {c : Fin J → ℝ} {hJ : 0 < J}
    {σ2 : Fin K → Fin J → ℝ} {R : ℝ}
    (P0 : ModelInstance σ2 R) (A : AdaptiveAlg K J B c hJ)
    (lr : Fin K → Fin J → ℝ → ℝ) (hlr_meas : ∀ k j, Measurable (lr k j))
    {C : ℝ} (hlr_bd : ∀ k j y, |lr k j y| ≤ C)
    (klb : Fin K → Fin J → ℝ)
    (hkl : ∀ k j, ∫ y, lr k j y ∂(P0.law k j) ≤ klb k j) :
    let stepF : QueryAction K J → ℝ → ℝ := fun q y =>
      match q with
      | .stop => 0
      | .ask k j => lr k j y
    ∫ z, cumStep A stepF (Tmax hJ B c) le_rfl z ∂(trajLaw P0 A) ≤
      ∑ k : Fin K, ∑ j : Fin J, (∫ z, queryCount A k j z ∂(trajLaw P0 A)) * klb k j := by
  intro stepF
  have hstep_meas : ∀ q, Measurable (stepF q) := fun q => by
    cases q with
    | stop => exact measurable_const
    | ask k j => exact hlr_meas k j
  have hstep_bd : ∀ q y, |stepF q y| ≤ max C 0 := fun q y => by
    cases q with
    | stop => simp [stepF]
    | ask k j => exact le_trans (hlr_bd k j y) (le_max_left _ _)
  rw [trajLaw_eq_trajLawOf]
  change ∫ z, cumStep A stepF (Tmax hJ B c) le_rfl z ∂(prefixLawOf P0.law A (Tmax hJ B c) le_rfl) ≤ _
  rw [integral_cumStep_eq P0.law A stepF hstep_meas hstep_bd (Tmax hJ B c) le_rfl]
  have hpt : ∀ z : A.Ω × (Fin (Tmax hJ B c) → ℝ),
      (∑ s : Fin (Tmax hJ B c), ∫ y, stepF (A.query s (z.1, prefixOf s.1 s.2.le z.2)) y
        ∂(oracleKernelOf P0.law (A.query s (z.1, prefixOf s.1 s.2.le z.2)))) ≤
      ∑ k : Fin K, ∑ j : Fin J, queryCount A k j z * klb k j := fun z => by
    have hrhs : ∑ k : Fin K, ∑ j : Fin J, queryCount A k j z * klb k j =
        ∑ s : Fin (Tmax hJ B c),
          match A.query s (z.1, prefixOf s.1 s.2.le z.2) with
          | .stop => 0
          | .ask k j => klb k j := by
      simp only [queryCount, Finset.sum_mul]
      rw [Finset.sum_comm]
      calc ∑ j : Fin J, ∑ k : Fin K, ∑ s : Fin (Tmax hJ B c),
              (if A.query s (z.1, prefixOf s.1 s.2.le z.2) = .ask k j then (1 : ℝ) else 0) * klb k j
          = ∑ j : Fin J, ∑ s : Fin (Tmax hJ B c), ∑ k : Fin K,
              (if A.query s (z.1, prefixOf s.1 s.2.le z.2) = .ask k j then (1 : ℝ) else 0) * klb k j :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ s : Fin (Tmax hJ B c), ∑ j : Fin J, ∑ k : Fin K,
              (if A.query s (z.1, prefixOf s.1 s.2.le z.2) = .ask k j then (1 : ℝ) else 0) * klb k j :=
            Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun s _ => ?_
            cases A.query s (z.1, prefixOf s.1 s.2.le z.2) with
            | stop => simp
            | ask k0 j0 =>
              simp only [QueryAction.ask.injEq]
              rw [Finset.sum_eq_single j0 (fun j _ hj => by simp [hj.symm]) (fun h => absurd (Finset.mem_univ j0) h)]
              rw [Finset.sum_eq_single k0 (fun k _ hk => by simp [hk.symm]) (fun h => absurd (Finset.mem_univ k0) h)]
              simp
    rw [hrhs]
    refine Finset.sum_le_sum fun s _ => ?_
    cases A.query s (z.1, prefixOf s.1 s.2.le z.2) with
    | stop => simp [stepF, oracleKernelOf]
    | ask k j => exact hkl k j
  have hint_l : Integrable (fun z : A.Ω × (Fin (Tmax hJ B c) → ℝ) =>
      ∑ s : Fin (Tmax hJ B c), ∫ y, stepF (A.query s (z.1, prefixOf s.1 s.2.le z.2)) y
        ∂(oracleKernelOf P0.law (A.query s (z.1, prefixOf s.1 s.2.le z.2)))) (trajLawOf P0.law A) := by
    refine integrable_finset_sum Finset.univ fun s _ => ?_
    let g : QueryAction K J → ℝ := fun q => ∫ y, stepF q y ∂(oracleKernelOf P0.law q)
    refine Integrable.of_bound ((measurable_of_countable g).comp ((A.query_measurable s).comp
      (measurable_fst.prodMk ((measurable_prefixOf s.1 s.2.le).comp measurable_snd)))).aestronglyMeasurable
      (max C 0) (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]
        calc |∫ y, stepF _ y ∂(oracleKernelOf P0.law _)|
            ≤ ∫ y, |stepF _ y| ∂(oracleKernelOf P0.law _) := abs_integral_le_integral_abs
          _ ≤ ∫ _y, max C 0 ∂(oracleKernelOf P0.law _) :=
              integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const _)
                (ae_of_all _ (hstep_bd _))
          _ = max C 0 := by simp)
  have hint_q : ∀ k j, Integrable (fun z => queryCount A k j z * klb k j) (trajLawOf P0.law A) := fun k j =>
    Integrable.of_bound ((measurable_queryCount A k j).mul_const (klb k j)).aestronglyMeasurable
      ((Tmax hJ B c : ℝ) * |klb k j|) (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (queryCount_nonneg A k j z)]
        exact mul_le_mul_of_nonneg_right (queryCount_le_Tmax A k j z) (abs_nonneg _))
  have hint_r : Integrable (fun z => ∑ k : Fin K, ∑ j : Fin J, queryCount A k j z * klb k j)
      (trajLawOf P0.law A) :=
    integrable_finset_sum Finset.univ fun k _ => integrable_finset_sum Finset.univ fun j _ => hint_q k j
  calc ∫ z, _ ∂(trajLawOf P0.law A)
      ≤ ∫ z, (∑ k : Fin K, ∑ j : Fin J, queryCount A k j z * klb k j) ∂(trajLawOf P0.law A) :=
        integral_mono hint_l hint_r hpt
    _ = ∑ k : Fin K, ∑ j : Fin J, (∫ z, queryCount A k j z ∂(trajLawOf P0.law A)) * klb k j := by
        rw [integral_finset_sum Finset.univ fun k _ => integrable_finset_sum Finset.univ fun j _ => hint_q k j]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_finset_sum Finset.univ fun j _ => hint_q k j]
        refine Finset.sum_congr rfl fun j _ => integral_mul_const _ _

-- Martingale squared identity for mean-zero bounded step functions
lemma integral_cumStep_sq_eq {K J : ℕ} {B : ℝ} {c : Fin J → ℝ} {hJ : 0 < J}
    (laws : Fin K → Fin J → Measure ℝ) [∀ k j, IsProbabilityMeasure (laws k j)]
    (A : AdaptiveAlg K J B c hJ)
    (f : QueryAction K J → ℝ → ℝ) (hf_meas : ∀ q, Measurable (f q))
    {C : ℝ} (hf_bd : ∀ q y, |f q y| ≤ C)
    (hf_zero : ∀ q, ∫ y, f q y ∂(oracleKernelOf laws q) = 0) :
    ∀ (t : ℕ) (ht : t ≤ Tmax hJ B c),
      ∫ z, (cumStep A f t ht z) ^ 2 ∂(prefixLawOf laws A t ht) =
      ∫ z, (∑ s : Fin t, ∫ y, (f (A.query ⟨s.1, lt_of_lt_of_le s.2 ht⟩
        (z.1, prefixOf s.1 s.2.le z.2)) y) ^ 2
        ∂(oracleKernelOf laws (A.query ⟨s.1, lt_of_lt_of_le s.2 ht⟩
          (z.1, prefixOf s.1 s.2.le z.2)))) ∂(prefixLawOf laws A t ht)
  | 0, _ => by simp [cumStep]
  | t + 1, ht => by
      have ih := integral_cumStep_sq_eq laws A f hf_meas hf_bd hf_zero t (Nat.le_of_succ_le ht)
      have hC_nn : 0 ≤ C := le_trans (abs_nonneg _) (hf_bd .stop 0)
      let v : QueryAction K J → ℝ := fun q => ∫ y, (f q y) ^ 2 ∂(oracleKernelOf laws q)
      have hv_bd : ∀ q, |v q| ≤ C ^ 2 := fun q => by
        dsimp only [v]
        rw [abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
        calc ∫ y, (f q y) ^ 2 ∂(oracleKernelOf laws q)
            ≤ ∫ _y, C ^ 2 ∂(oracleKernelOf laws q) :=
              integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (integrable_const _)
                (ae_of_all _ fun y => by
                  calc (f q y) ^ 2 = |f q y| ^ 2 := (sq_abs _).symm
                    _ ≤ C ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hf_bd q y) 2)
          _ = C ^ 2 := by simp
      haveI := prefixLawOf_isProb laws A t (Nat.le_of_succ_le ht)
      haveI := stepKernelOf_isMarkov laws A ⟨t, ht⟩
      haveI : IsProbabilityMeasure
          (prefixLawOf laws A t (Nat.le_of_succ_le ht) ⊗ₘ stepKernelOf laws A ⟨t, ht⟩) :=
        ⟨by rw [Measure.compProd_apply_univ, measure_univ]⟩
      set μt := prefixLawOf laws A t (Nat.le_of_succ_le ht)
      set κt := stepKernelOf laws A ⟨t, ht⟩
      have hcum_bd : ∀ m hm z, |cumStep A f m hm z| ≤ (m : ℝ) * C := fun m hm z =>
        (abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun _ _ => hf_bd _ _).trans (by simp))
      have hLHS_int : Integrable (fun p => (cumStep A f (t + 1) ht (snocPair t p)) ^ 2) (μt ⊗ₘ κt) :=
        Integrable.of_bound (((measurable_cumStep A hf_meas (t + 1) ht).comp (measurable_snocPair t)).pow_const 2).aestronglyMeasurable
          ((((t + 1 : ℕ) : ℝ) * C) ^ 2) (ae_of_all _ fun p => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            calc (cumStep A f (t + 1) ht (snocPair t p)) ^ 2 = |cumStep A f (t + 1) ht (snocPair t p)| ^ 2 := (sq_abs _).symm
              _ ≤ (((t + 1 : ℕ) : ℝ) * C) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hcum_bd (t + 1) ht _) 2)
      have hLHS : ∫ z, (cumStep A f (t + 1) ht z) ^ 2 ∂(prefixLawOf laws A (t + 1) ht) =
          (∫ u, (cumStep A f t (Nat.le_of_succ_le ht) u) ^ 2 ∂μt) +
          (∫ u, v (A.query ⟨t, ht⟩ u) ∂μt) := by
        unfold prefixLawOf
        rw [integral_map (measurable_snocPair t).aemeasurable
          ((measurable_cumStep A hf_meas (t + 1) ht).pow_const 2).aestronglyMeasurable,
          integral_compProd_measure μt κt hLHS_int]
        have hinner : ∀ u, ∫ y, (cumStep A f (t + 1) ht (snocPair t (u, y))) ^ 2 ∂(κt u) =
            (cumStep A f t (Nat.le_of_succ_le ht) u) ^ 2 + v (A.query ⟨t, ht⟩ u) := fun u => by
          have hexp : ∀ y, (cumStep A f (t + 1) ht (snocPair t (u, y))) ^ 2 =
              (cumStep A f t (Nat.le_of_succ_le ht) u) ^ 2 +
              (2 * cumStep A f t (Nat.le_of_succ_le ht) u) * f (A.query ⟨t, ht⟩ u) y +
              (f (A.query ⟨t, ht⟩ u) y) ^ 2 := fun y => by rw [cumStep_snoc]; ring
          simp_rw [hexp]
          have h1 : Integrable (fun _ : ℝ => (cumStep A f t (Nat.le_of_succ_le ht) u) ^ 2) (κt u) :=
            integrable_const _
          have h2 : Integrable (fun y => (2 * cumStep A f t (Nat.le_of_succ_le ht) u) *
              f (A.query ⟨t, ht⟩ u) y) (κt u) :=
            (Integrable.of_bound (hf_meas _).aestronglyMeasurable C
              (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hf_bd _ y)).const_mul _
          have h3 : Integrable (fun y => (f (A.query ⟨t, ht⟩ u) y) ^ 2) (κt u) :=
            Integrable.of_bound ((hf_meas _).pow_const 2).aestronglyMeasurable (C ^ 2)
              (ae_of_all _ fun y => by
                rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
                calc (f (A.query ⟨t, ht⟩ u) y) ^ 2 = |f (A.query ⟨t, ht⟩ u) y| ^ 2 := (sq_abs _).symm
                  _ ≤ C ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hf_bd _ y) 2)
          have h12 : Integrable (fun y => (cumStep A f t (Nat.le_of_succ_le ht) u) ^ 2 +
              (2 * cumStep A f t (Nat.le_of_succ_le ht) u) * f (A.query ⟨t, ht⟩ u) y) (κt u) :=
            h1.add h2
          rw [integral_add h12 h3, integral_add h1 h2, integral_const, probReal_univ, one_smul,
            integral_const_mul]
          have hzero : ∫ y, f (A.query ⟨t, ht⟩ u) y ∂(κt u) = 0 := hf_zero (A.query ⟨t, ht⟩ u)
          rw [hzero, mul_zero, add_zero]
          rfl
        simp_rw [hinner]
        have h1 : Integrable (fun u => (cumStep A f t (Nat.le_of_succ_le ht) u) ^ 2) μt :=
          Integrable.of_bound ((measurable_cumStep A hf_meas t (Nat.le_of_succ_le ht)).pow_const 2).aestronglyMeasurable
            (((t : ℝ) * C) ^ 2) (ae_of_all _ fun u => by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
              calc (cumStep A f t (Nat.le_of_succ_le ht) u) ^ 2 = |cumStep A f t (Nat.le_of_succ_le ht) u| ^ 2 := (sq_abs _).symm
                _ ≤ ((t : ℝ) * C) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hcum_bd t _ u) 2)
        have h2 : Integrable (fun u => v (A.query ⟨t, ht⟩ u)) μt :=
          Integrable.of_bound ((measurable_of_countable v).comp (A.query_measurable _)).aestronglyMeasurable
            (C ^ 2) (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hv_bd _)
        exact integral_add h1 h2
      let sumV : (m : ℕ) → (hm : m ≤ Tmax hJ B c) → A.Ω × (Fin m → ℝ) → ℝ :=
        fun m hm z => ∑ s : Fin m, v (A.query ⟨s.1, lt_of_lt_of_le s.2 hm⟩ (z.1, prefixOf s.1 s.2.le z.2))
      have hsumV_meas : ∀ m hm, Measurable (sumV m hm) := fun m hm =>
        Finset.measurable_sum Finset.univ fun s _ =>
          (measurable_of_countable v).comp ((A.query_measurable _).comp
            (measurable_fst.prodMk ((measurable_prefixOf s.1 s.2.le).comp measurable_snd)))
      have hsumV_snoc : ∀ u y, sumV (t + 1) ht (snocPair t (u, y)) =
          sumV t (Nat.le_of_succ_le ht) u + v (A.query ⟨t, ht⟩ u) := fun u y => by
        dsimp only [sumV, snocPair]
        rw [Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun s _ => ?_
          simp only [Fin.coe_castSucc]; rw [prefixOf_snoc_castSucc s _ u.2 y]
        · simp only [Fin.val_last]; rw [prefixOf_snoc_last _ u.2 y]
      have hRHS_int : Integrable (fun p => sumV (t + 1) ht (snocPair t p)) (μt ⊗ₘ κt) :=
        Integrable.of_bound ((hsumV_meas (t + 1) ht).comp (measurable_snocPair t)).aestronglyMeasurable
          (((t + 1 : ℕ) : ℝ) * C ^ 2) (ae_of_all _ fun p => by
            rw [Real.norm_eq_abs]
            exact (abs_sum_le_sum_abs _ _).trans
              ((Finset.sum_le_sum fun _ _ => hv_bd _).trans (by simp)))
      have hRHS : ∫ z, sumV (t + 1) ht z ∂(prefixLawOf laws A (t + 1) ht) =
          (∫ u, sumV t (Nat.le_of_succ_le ht) u ∂μt) +
          (∫ u, v (A.query ⟨t, ht⟩ u) ∂μt) := by
        unfold prefixLawOf
        rw [integral_map (measurable_snocPair t).aemeasurable (hsumV_meas (t + 1) ht).aestronglyMeasurable,
          integral_compProd_measure μt κt hRHS_int]
        simp_rw [hsumV_snoc, integral_const, probReal_univ, one_smul]
        have h1 : Integrable (sumV t (Nat.le_of_succ_le ht)) μt :=
          Integrable.of_bound (hsumV_meas t (Nat.le_of_succ_le ht)).aestronglyMeasurable
            ((t : ℝ) * C ^ 2) (ae_of_all _ fun u => by
              rw [Real.norm_eq_abs]
              exact (abs_sum_le_sum_abs _ _).trans
                ((Finset.sum_le_sum fun _ _ => hv_bd _).trans (by simp)))
        have h2 : Integrable (fun u => v (A.query ⟨t, ht⟩ u)) μt :=
          Integrable.of_bound ((measurable_of_countable v).comp (A.query_measurable _)).aestronglyMeasurable
            (C ^ 2) (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hv_bd _)
        exact integral_add h1 h2
      change ∫ z, (cumStep A f (t + 1) ht z) ^ 2 ∂(prefixLawOf laws A (t + 1) ht) =
        ∫ z, sumV (t + 1) ht z ∂(prefixLawOf laws A (t + 1) ht)
      rw [hLHS, hRHS, ih]

-- Section 6: Hypercube Model Family, Posterior Factorization, and Lemma L3(4)

def symModel {K J : ℕ} {R : ℝ} {σ2 : Fin K → Fin J → ℝ} {Δ : Fin K → ℝ}
    (hR : 0 < R) (hσ : ∀ k j, 0 < σ2 k j) (hσ8 : ∀ k j, σ2 k j ≤ R ^ 2 / 8)
    (hΔ0 : ∀ k, 0 ≤ Δ k) (hΔR : ∀ k, Δ k ≤ R / Real.sqrt 2)
    (θ : Fin K → Bool) : ModelInstance σ2 R where
  law := fun k j => symBernLaw R (σ2 k j) (Δ k) (θ k)
  isProb := fun k j => (symBernLaw_props hR (hσ k j) (hσ8 k j) (hΔ0 k) (hΔR k) (θ k)).1
  support_Icc := fun k j => (symBernLaw_props hR (hσ k j) (hσ8 k j) (hΔ0 k) (hΔR k) (θ k)).2.1
  mean := fun k => R / 2 + rsign (θ k) * (Δ k / 2)
  mean_eq := fun k j => (symBernLaw_props hR (hσ k j) (hσ8 k j) (hΔ0 k) (hΔR k) (θ k)).2.2.1
  var_eq := fun k j => (symBernLaw_props hR (hσ k j) (hσ8 k j) (hΔ0 k) (hΔR k) (θ k)).2.2.2

def logOddsCoord {K J : ℕ} {B : ℝ} {c : Fin J → ℝ} {hJ : 0 < J}
    (R : ℝ) (σ2 : Fin K → Fin J → ℝ) (Δ : Fin K → ℝ)
    (A : AdaptiveAlg K J B c hJ) (k : Fin K) :
    A.Ω × (Fin (Tmax hJ B c) → ℝ) → ℝ :=
  cumStep A (fun q y =>
    match q with
    | .stop => 0
    | .ask k' j => if k' = k then symEll (σ2 k j) (Δ k) * symXi R (σ2 k j) (Δ k) y else 0)
    (Tmax hJ B c) le_rfl

lemma measurable_logOddsCoord {K J : ℕ} {B : ℝ} {c : Fin J → ℝ} {hJ : 0 < J}
    (R : ℝ) (σ2 : Fin K → Fin J → ℝ) (Δ : Fin K → ℝ)
    (A : AdaptiveAlg K J B c hJ) (k : Fin K) :
    Measurable (logOddsCoord R σ2 Δ A k) := by
  refine measurable_cumStep A (fun q => ?_) (Tmax hJ B c) le_rfl
  cases q with
  | stop => exact measurable_const
  | ask k' j =>
    by_cases hk : k' = k
    · simp only [hk, ↓reduceIte]; exact measurable_const.mul (measurable_symXi R (σ2 k j) (Δ k))
    · simp only [hk, ↓reduceIte]; exact measurable_const

def postProb (l : ℝ) (b : Bool) : ℝ :=
  if b then Real.exp (l / 2) / (Real.exp (l / 2) + Real.exp (-(l / 2)))
  else Real.exp (-(l / 2)) / (Real.exp (l / 2) + Real.exp (-(l / 2)))

lemma postProb_pos (l : ℝ) (b : Bool) : 0 < postProb l b := by
  cases b <;> dsimp only [postProb] <;> positivity

lemma postProb_sum_one (l : ℝ) : postProb l true + postProb l false = 1 := by
  dsimp only [postProb]
  simp only [↓reduceIte, Bool.false_eq_true]
  have hden : Real.exp (l / 2) + Real.exp (-(l / 2)) ≠ 0 := by positivity
  field_simp

lemma postProb_ge_half_exp_neg_abs (l : ℝ) (b : Bool) :
    (1 / 2 : ℝ) * Real.exp (-|l|) ≤ postProb l b := by
  have h1 : 1 / (1 + Real.exp |l|) ≤ postProb l b := by
    have hden_pos : 0 < Real.exp (l / 2) + Real.exp (-(l / 2)) := by positivity
    have h1_pos : 0 < 1 + Real.exp |l| := by positivity
    cases b with
    | true =>
      dsimp only [postProb]; simp only [↓reduceIte]
      rw [div_le_div_iff₀ h1_pos hden_pos, one_mul]
      have hmul : Real.exp (l / 2) * (1 + Real.exp |l|) = Real.exp (l / 2) + Real.exp (l / 2 + |l|) := by
        rw [mul_add, mul_one, ← Real.exp_add]
      rw [hmul]
      have hle : -(l / 2) ≤ l / 2 + |l| := by linarith [neg_le_abs l]
      linarith [Real.exp_le_exp.mpr hle]
    | false =>
      dsimp only [postProb]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [div_le_div_iff₀ h1_pos hden_pos, one_mul]
      have hmul : Real.exp (-(l / 2)) * (1 + Real.exp |l|) =
          Real.exp (-(l / 2)) + Real.exp (-(l / 2) + |l|) := by
        rw [mul_add, mul_one, ← Real.exp_add]
      rw [hmul]
      have hle : l / 2 ≤ -(l / 2) + |l| := by linarith [le_abs_self l]
      linarith [Real.exp_le_exp.mpr hle]
  have h2 : (1 / 2 : ℝ) * Real.exp (-|l|) ≤ 1 / (1 + Real.exp |l|) := by
    rw [Real.exp_neg, show (1 / 2 : ℝ) * (Real.exp |l|)⁻¹ = 1 / (2 * Real.exp |l|) by ring]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hge1 : 1 ≤ Real.exp |l| := Real.one_le_exp (abs_nonneg l)
    linarith
  exact le_trans h2 h1

lemma postProb_le_inv_one_add_exp_neg_abs (l : ℝ) (b : Bool) :
    postProb l b ≤ 1 / (1 + Real.exp (-|l|)) := by
  have hden_pos : 0 < Real.exp (l / 2) + Real.exp (-(l / 2)) := by positivity
  have h1_pos : 0 < 1 + Real.exp (-|l|) := by positivity
  cases b with
  | true =>
    dsimp only [postProb]; simp only [↓reduceIte]
    rw [div_le_div_iff₀ hden_pos h1_pos, one_mul, mul_add, mul_one, ← Real.exp_add]
    have hle : l / 2 + -|l| ≤ -(l / 2) := by linarith [le_abs_self l]
    linarith [Real.exp_le_exp.mpr hle]
  | false =>
    dsimp only [postProb]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [div_le_div_iff₀ hden_pos h1_pos, one_mul, mul_add, mul_one, ← Real.exp_add]
    have hle : -(l / 2) + -|l| ≤ l / 2 := by linarith [neg_le_abs l]
    linarith [Real.exp_le_exp.mpr hle]

lemma sum_bool_prod_eq_prod_sum {K : ℕ} (f : Fin K → Bool → ℝ) :
    ∑ θ : Fin K → Bool, ∏ k : Fin K, f k (θ k) =
      ∏ k : Fin K, (f k true + f k false) := by
  rw [← Fintype.prod_sum]
  refine Finset.prod_congr rfl fun k _ => by simp

def avgTrajLaw {K J : ℕ} {B : ℝ} {c : Fin J → ℝ} {hJ : 0 < J}
    {R : ℝ} {σ2 : Fin K → Fin J → ℝ} {Δ : Fin K → ℝ}
    (hR : 0 < R) (hσ : ∀ k j, 0 < σ2 k j) (hσ8 : ∀ k j, σ2 k j ≤ R ^ 2 / 8)
    (hΔ0 : ∀ k, 0 ≤ Δ k) (hΔR : ∀ k, Δ k ≤ R / Real.sqrt 2)
    (A : AdaptiveAlg K J B c hJ) : Measure (A.Ω × (Fin (Tmax hJ B c) → ℝ)) :=
  ENNReal.ofReal (((2 : ℝ) ^ K)⁻¹) •
    ∑ θ : Fin K → Bool, trajLaw (symModel hR hσ hσ8 hΔ0 hΔR θ) A

lemma avgTrajLaw_isProb {K J : ℕ} {B : ℝ} {c : Fin J → ℝ} {hJ : 0 < J}
    {R : ℝ} {σ2 : Fin K → Fin J → ℝ} {Δ : Fin K → ℝ}
    (hR : 0 < R) (hσ : ∀ k j, 0 < σ2 k j) (hσ8 : ∀ k j, σ2 k j ≤ R ^ 2 / 8)
    (hΔ0 : ∀ k, 0 ≤ Δ k) (hΔR : ∀ k, Δ k ≤ R / Real.sqrt 2)
    (A : AdaptiveAlg K J B c hJ) :
    IsProbabilityMeasure (avgTrajLaw hR hσ hσ8 hΔ0 hΔR A) := by
  constructor
  unfold avgTrajLaw
  simp only [Measure.smul_apply, Measure.finset_sum_apply, measure_univ, smul_eq_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [show ((2 ^ K : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ K) by simp,
    ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]

-- Exact posterior factorization theorem (Lemma L3(2)-(3) in integral form)
lemma avg_integral_eq_post_integral {K J : ℕ} {B : ℝ} {c : Fin J → ℝ} {hJ : 0 < J}
    {R : ℝ} {σ2 : Fin K → Fin J → ℝ} {Δ : Fin K → ℝ}
    (hR : 0 < R) (hσ : ∀ k j, 0 < σ2 k j) (hσ8 : ∀ k j, σ2 k j ≤ R ^ 2 / 8)
    (hΔ0 : ∀ k, 0 ≤ Δ k) (hΔR : ∀ k, Δ k ≤ R / Real.sqrt 2)
    (A : AdaptiveAlg K J B c hJ)
    (F : (Fin K → Bool) → (A.Ω × (Fin (Tmax hJ B c) → ℝ)) → ℝ)
    (hF_meas : ∀ θ, Measurable (F θ)) {CF : ℝ} (hF_bd : ∀ θ z, |F θ z| ≤ CF) :
    ((2 : ℝ) ^ K)⁻¹ * ∑ θ : Fin K → Bool,
        ∫ z, F θ z ∂(trajLaw (symModel hR hσ hσ8 hΔ0 hΔR θ) A) =
      ∫ z, (∑ θ : Fin K → Bool,
        (∏ k : Fin K, postProb (logOddsCoord R σ2 Δ A k z) (θ k)) * F θ z)
        ∂(avgTrajLaw hR hσ hσ8 hΔ0 hΔR A) := by
  let refLaws : Fin K → Fin J → Measure ℝ := fun k j => symRefLaw R (σ2 k j) (Δ k)
  haveI : ∀ k j, IsProbabilityMeasure (refLaws k j) := fun k j => symRefLaw_isProb R (σ2 k j) (Δ k)
  set μ_ref := trajLawOf refLaws A
  let Gstep : QueryAction K J → ℝ := fun q =>
    match q with
    | .stop => 1
    | .ask k j => symCfac (σ2 k j) (Δ k)
  let G : A.Ω × (Fin (Tmax hJ B c) → ℝ) → ℝ := fun z =>
    ∏ s : Fin (Tmax hJ B c), Gstep (A.query s (z.1, prefixOf s.1 s.2.le z.2))
  let w : (Fin K → Bool) → (A.Ω × (Fin (Tmax hJ B c) → ℝ)) → ℝ := fun θ z =>
    G z * ∏ k : Fin K, Real.exp (rsign (θ k) * logOddsCoord R σ2 Δ A k z / 2)
  have hG_pos : ∀ z, 0 < G z := fun z => Finset.prod_pos fun s _ => by
    cases A.query s (z.1, prefixOf s.1 s.2.le z.2) with
    | stop => norm_num [Gstep]
    | ask k j =>
      dsimp only [Gstep, symCfac]
      obtain ⟨hq0, hqhalf, _, _⟩ := symQ_bounds (hσ k j) (hΔ0 k)
      have h1q : 0 < 1 - symQ (σ2 k j) (Δ k) := by linarith
      positivity
  have hG_meas : Measurable G := Finset.measurable_prod Finset.univ fun s _ =>
    (measurable_of_countable Gstep).comp ((A.query_measurable s).comp
      (measurable_fst.prodMk ((measurable_prefixOf s.1 s.2.le).comp measurable_snd)))
  have hw_meas : ∀ θ, Measurable (w θ) := fun θ =>
    hG_meas.mul (Finset.measurable_prod Finset.univ fun k _ =>
      Real.continuous_exp.measurable.comp
        ((measurable_const.mul (measurable_logOddsCoord R σ2 Δ A k)).div_const 2))
  have hw_pos : ∀ θ z, 0 < w θ z := fun θ z =>
    mul_pos (hG_pos z) (Finset.prod_pos fun _ _ => Real.exp_pos _)
  -- Step 1: trajLaw (symModel θ) A = μ_ref.withDensity (ofReal ∘ w θ)
  have htraj_eq : ∀ θ, trajLaw (symModel hR hσ hσ8 hΔ0 hΔR θ) A =
      μ_ref.withDensity (fun z => ENNReal.ofReal (w θ z)) := by
    intro θ
    let stepF : QueryAction K J → ℝ → ℝ := fun q y =>
      match q with
      | .stop => 1
      | .ask k j => symCfac (σ2 k j) (Δ k) *
          Real.exp (rsign (θ k) * symEll (σ2 k j) (Δ k) * symXi R (σ2 k j) (Δ k) y / 2)
    have hstep_meas : ∀ q, Measurable (stepF q) := fun q => by
      cases q with
      | stop => exact measurable_const
      | ask k j =>
        exact measurable_const.mul (Real.continuous_exp.measurable.comp
          ((measurable_const.mul (measurable_symXi R (σ2 k j) (Δ k))).div_const 2))
    have hstep_nn : ∀ q y, 0 ≤ stepF q y := fun q y => by
      cases q with
      | stop => norm_num [stepF]
      | ask k j => dsimp only [stepF, symCfac]; positivity
    have hstep_eq : ∀ q, (oracleKernelOf refLaws q).withDensity (fun y => ENNReal.ofReal (stepF q y)) =
        oracleKernelOf (symModel hR hσ hσ8 hΔ0 hΔR θ).law q := fun q => by
      cases q with
      | stop => simp [oracleKernelOf, stepF]
      | ask k j =>
        exact (symBernLaw_eq_withDensity_ref (hσ k j) (hΔ0 k) (θ k)).symm
    have hraw := prefixLawOf_withDensity_eq refLaws (symModel hR hσ hσ8 hΔ0 hΔR θ).law A
      stepF hstep_meas hstep_nn hstep_eq (Tmax hJ B c) le_rfl
    rw [trajLaw_eq_trajLawOf]
    unfold trajLawOf
    change μ_ref.withDensity _ = _ at hraw
    rw [← hraw]
    congr 1
    ext z
    congr 1
    -- Identify prod_s stepF with G z * prod_k exp(rsign (θ k) * L k z / 2)
    have hprod_split : (∏ s : Fin (Tmax hJ B c), stepF (A.query s (z.1, prefixOf s.1 s.2.le z.2)) (z.2 s)) =
        G z * ∏ s : Fin (Tmax hJ B c),
          match A.query s (z.1, prefixOf s.1 s.2.le z.2) with
          | .stop => 1
          | .ask k j => Real.exp (rsign (θ k) * symEll (σ2 k j) (Δ k) * symXi R (σ2 k j) (Δ k) (z.2 s) / 2) := by
      dsimp only [G]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun s _ => ?_
      cases A.query s (z.1, prefixOf s.1 s.2.le z.2) with
      | stop => simp [stepF, Gstep]
      | ask k j => rfl
    rw [hprod_split]
    dsimp only [w]
    congr 1
    rw [← Real.exp_sum]
    have hprod_exp : (∏ s : Fin (Tmax hJ B c),
          match A.query s (z.1, prefixOf s.1 s.2.le z.2) with
          | .stop => (1 : ℝ)
          | .ask k j => Real.exp (rsign (θ k) * symEll (σ2 k j) (Δ k) * symXi R (σ2 k j) (Δ k) (z.2 s) / 2)) =
        Real.exp (∑ s : Fin (Tmax hJ B c),
          match A.query s (z.1, prefixOf s.1 s.2.le z.2) with
          | .stop => 0
          | .ask k j => rsign (θ k) * symEll (σ2 k j) (Δ k) * symXi R (σ2 k j) (Δ k) (z.2 s) / 2) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun s _ => ?_
      cases A.query s (z.1, prefixOf s.1 s.2.le z.2) with
      | stop => simp
      | ask k j => rfl
    rw [hprod_exp]
    congr 1
    simp only [logOddsCoord, cumStep, Finset.mul_sum, Finset.sum_div]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    cases A.query s (z.1, prefixOf s.1 s.2.le z.2) with
    | stop => simp
    | ask k0 j0 =>
      rw [Finset.sum_eq_single k0 (fun k _ hk => by simp [Ne.symm hk]) (fun h => absurd (Finset.mem_univ k0) h)]
      simp only [↓reduceIte]; ring
  -- Step 2: avgTrajLaw = μ_ref.withDensity (ofReal ∘ W_tot)
  let W_tot : A.Ω × (Fin (Tmax hJ B c) → ℝ) → ℝ := fun z =>
    ((2 : ℝ) ^ K)⁻¹ * ∑ θ : Fin K → Bool, w θ z
  have hW_meas : Measurable W_tot :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun θ _ => hw_meas θ)
  have hW_nn : ∀ z, 0 ≤ W_tot z := fun z =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun θ _ => (hw_pos θ z).le)
  have havg_eq : avgTrajLaw hR hσ hσ8 hΔ0 hΔR A =
      μ_ref.withDensity (fun z => ENNReal.ofReal (W_tot z)) := by
    ext S hS
    unfold avgTrajLaw
    rw [Measure.smul_apply, Measure.finset_sum_apply, withDensity_apply _ hS]
    simp_rw [htraj_eq, withDensity_apply _ hS]
    have hwm : ∀ θ, Measurable (fun z => ENNReal.ofReal (w θ z)) := fun θ =>
      ENNReal.measurable_ofReal.comp (hw_meas θ)
    rw [smul_eq_mul,
      ← lintegral_finset_sum Finset.univ (fun θ _ => hwm θ),
      ← lintegral_const_mul _ (Finset.measurable_sum Finset.univ fun θ _ => hwm θ)]
    refine setLIntegral_congr_fun hS (fun z _ => ?_)
    dsimp only [W_tot]
    rw [ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_sum_of_nonneg (fun θ _ => (hw_pos θ z).le)]
  -- Step 3: Pointwise identity W_tot z * ∏ k, postProb (L k z) (θ k) = ((2:ℝ)^K)⁻¹ * w θ z
  have hpt_id : ∀ z θ,
      W_tot z * ∏ k : Fin K, postProb (logOddsCoord R σ2 Δ A k z) (θ k) =
        ((2 : ℝ) ^ K)⁻¹ * w θ z := fun z θ => by
    have hsum_w : ∑ θ' : Fin K → Bool, w θ' z =
        G z * ∏ k : Fin K, (Real.exp (logOddsCoord R σ2 Δ A k z / 2) +
          Real.exp (-(logOddsCoord R σ2 Δ A k z / 2))) := by
      dsimp only [w]
      rw [← Finset.mul_sum]
      congr 1
      have h1 := sum_bool_prod_eq_prod_sum (fun k b => Real.exp (rsign b * logOddsCoord R σ2 Δ A k z / 2))
      rw [h1]
      refine Finset.prod_congr rfl fun k _ => by simp [rsign]; ring_nf
    dsimp only [W_tot]
    rw [hsum_w, show ((2 : ℝ) ^ K)⁻¹ * (G z * ∏ k : Fin K,
        (Real.exp (logOddsCoord R σ2 Δ A k z / 2) + Real.exp (-(logOddsCoord R σ2 Δ A k z / 2)))) *
        ∏ k : Fin K, postProb (logOddsCoord R σ2 Δ A k z) (θ k) =
      ((2 : ℝ) ^ K)⁻¹ * (G z * ∏ k : Fin K,
        ((Real.exp (logOddsCoord R σ2 Δ A k z / 2) + Real.exp (-(logOddsCoord R σ2 Δ A k z / 2))) *
          postProb (logOddsCoord R σ2 Δ A k z) (θ k))) by rw [Finset.prod_mul_distrib]; ring]
    dsimp only [w]
    congr 2
    refine Finset.prod_congr rfl fun k _ => ?_
    have hden : Real.exp (logOddsCoord R σ2 Δ A k z / 2) +
        Real.exp (-(logOddsCoord R σ2 Δ A k z / 2)) ≠ 0 := by positivity
    cases hθk : θ k with
    | true =>
      dsimp only [postProb, rsign]; simp only [↓reduceIte, one_mul]
      exact mul_div_cancel₀ _ hden
    | false =>
      dsimp only [postProb, rsign]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [mul_div_cancel₀ _ hden]
      congr 1; ring
  -- Step 4: Bound w θ z so all integrals against μ_ref are integrable
  have hmaxL : ∃ CL : ℝ, 0 ≤ CL ∧ ∀ θ z, w θ z ≤ CL := by
    let ellMax : ℝ := ∑ k : Fin K, ∑ j : Fin J, |symEll (σ2 k j) (Δ k)|
    have hellMax_nn : 0 ≤ ellMax := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hG_le1 : ∀ z, G z ≤ 1 := fun z => by
      refine Finset.prod_le_one (fun s _ => ?_) (fun s _ => ?_)
      · cases A.query s (z.1, prefixOf s.1 s.2.le z.2) with
        | stop => norm_num [Gstep]
        | ask k j => dsimp only [Gstep, symCfac]; positivity
      · cases A.query s (z.1, prefixOf s.1 s.2.le z.2) with
        | stop => norm_num [Gstep]
        | ask k j =>
          dsimp only [Gstep, symCfac]
          obtain ⟨hq0, hqhalf, _, _⟩ := symQ_bounds (hσ k j) (hΔ0 k)
          have h4q : 4 * (symQ (σ2 k j) (Δ k) * (1 - symQ (σ2 k j) (Δ k))) ≤ 1 := by
            nlinarith [sq_nonneg (symQ (σ2 k j) (Δ k) - 1 / 2)]
          have hsq : Real.sqrt (symQ (σ2 k j) (Δ k) * (1 - symQ (σ2 k j) (Δ k))) ≤ 1 / 2 := by
            rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith⟩
          linarith
    have hL_bd : ∀ k z, |logOddsCoord R σ2 Δ A k z| ≤ (Tmax hJ B c : ℝ) * ellMax := fun k z => by
      unfold logOddsCoord cumStep
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ s : Fin (Tmax hJ B c), |(match A.query s (z.1, prefixOf s.1 s.2.le z.2) with
              | .stop => (0 : ℝ)
              | .ask k' j => if k' = k then symEll (σ2 k j) (Δ k) * symXi R (σ2 k j) (Δ k) (z.2 s) else 0)|
          ≤ ∑ _s : Fin (Tmax hJ B c), ellMax := by
            refine Finset.sum_le_sum fun s _ => ?_
            cases A.query s (z.1, prefixOf s.1 s.2.le z.2) with
            | stop => simpa using hellMax_nn
            | ask k' j =>
              by_cases hk : k' = k
              · simp only [hk, ↓reduceIte, abs_mul]
                have hxi_abs : |symXi R (σ2 k j) (Δ k) (z.2 s)| = 1 := by
                  unfold symXi; split_ifs <;> norm_num
                rw [hxi_abs, mul_one]
                have h1 : |symEll (σ2 k j) (Δ k)| ≤ ∑ j' : Fin J, |symEll (σ2 k j') (Δ k)| :=
                  Finset.single_le_sum (f := fun j' => |symEll (σ2 k j') (Δ k)|)
                    (fun j' _ => abs_nonneg _) (Finset.mem_univ j)
                have h2 : ∑ j' : Fin J, |symEll (σ2 k j') (Δ k)| ≤ ellMax :=
                  Finset.single_le_sum (f := fun k'' => ∑ j' : Fin J, |symEll (σ2 k'' j') (Δ k'')|)
                    (fun k'' _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k)
                exact le_trans h1 h2
              · simp only [hk, ↓reduceIte, abs_zero]; exact hellMax_nn
        _ = (Tmax hJ B c : ℝ) * ellMax := by simp
    refine ⟨Real.exp ((K : ℝ) * ((Tmax hJ B c : ℝ) * ellMax) / 2), (Real.exp_pos _).le, fun θ z => ?_⟩
    dsimp only [w]
    calc G z * ∏ k : Fin K, Real.exp (rsign (θ k) * logOddsCoord R σ2 Δ A k z / 2)
        ≤ 1 * ∏ k : Fin K, Real.exp ((Tmax hJ B c : ℝ) * ellMax / 2) := by
          refine mul_le_mul (hG_le1 z) (Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun k _ => ?_)
            (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) zero_le_one
          refine Real.exp_le_exp.mpr ?_
          have h1 : rsign (θ k) * logOddsCoord R σ2 Δ A k z ≤ |logOddsCoord R σ2 Δ A k z| := by
            cases θ k <;> simp [rsign, le_abs_self, neg_le_abs]
          linarith [hL_bd k z]
      _ = Real.exp ((K : ℝ) * ((Tmax hJ B c : ℝ) * ellMax) / 2) := by
          rw [one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
          congr 1; ring
  obtain ⟨CL, hCL_nn, hw_le⟩ := hmaxL
  -- Rewrite LHS and RHS as integrals over μ_ref
  have hLHS : ((2 : ℝ) ^ K)⁻¹ * ∑ θ : Fin K → Bool,
        ∫ z, F θ z ∂(trajLaw (symModel hR hσ hσ8 hΔ0 hΔR θ) A) =
      ∫ z, (((2 : ℝ) ^ K)⁻¹ * ∑ θ : Fin K → Bool, w θ z * F θ z) ∂μ_ref := by
    have hterm : ∀ θ, ∫ z, F θ z ∂(trajLaw (symModel hR hσ hσ8 hΔ0 hΔR θ) A) =
        ∫ z, w θ z * F θ z ∂μ_ref := fun θ => by
      have hwm' : Measurable (fun z => ENNReal.ofReal (w θ z)) :=
        ENNReal.measurable_ofReal.comp (hw_meas θ)
      rw [htraj_eq θ, integral_withDensity_eq_integral_toReal_smul hwm'
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hw_pos θ z).le, smul_eq_mul]
    simp_rw [hterm]
    rw [← integral_finset_sum Finset.univ (fun θ _ =>
      Integrable.of_bound ((hw_meas θ).mul (hF_meas θ)).aestronglyMeasurable (CL * max CF 0)
        (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos θ z)]
          exact mul_le_mul (hw_le θ z) (le_trans (hF_bd θ z) (le_max_left _ _)) (abs_nonneg _) hCL_nn)),
      ← integral_const_mul]
  have hRHS : ∫ z, (∑ θ : Fin K → Bool,
        (∏ k : Fin K, postProb (logOddsCoord R σ2 Δ A k z) (θ k)) * F θ z)
        ∂(avgTrajLaw hR hσ hσ8 hΔ0 hΔR A) =
      ∫ z, (W_tot z * ∑ θ : Fin K → Bool,
        (∏ k : Fin K, postProb (logOddsCoord R σ2 Δ A k z) (θ k)) * F θ z) ∂μ_ref := by
    have hWm' : Measurable (fun z => ENNReal.ofReal (W_tot z)) :=
      ENNReal.measurable_ofReal.comp hW_meas
    rw [havg_eq, integral_withDensity_eq_integral_toReal_smul hWm'
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hW_nn z), smul_eq_mul]
  rw [hLHS, hRHS]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [← mul_assoc, ← hpt_id z θ, mul_assoc]

-- Specialization of avg_integral_eq_post_integral to θ-independent functions
lemma avg_integral_indep {K J : ℕ} {B : ℝ} {c : Fin J → ℝ} {hJ : 0 < J}
    {R : ℝ} {σ2 : Fin K → Fin J → ℝ} {Δ : Fin K → ℝ}
    (hR : 0 < R) (hσ : ∀ k j, 0 < σ2 k j) (hσ8 : ∀ k j, σ2 k j ≤ R ^ 2 / 8)
    (hΔ0 : ∀ k, 0 ≤ Δ k) (hΔR : ∀ k, Δ k ≤ R / Real.sqrt 2)
    (A : AdaptiveAlg K J B c hJ)
    (g : (A.Ω × (Fin (Tmax hJ B c) → ℝ)) → ℝ)
    (hg_meas : Measurable g) {Cg : ℝ} (hg_bd : ∀ z, |g z| ≤ Cg) :
    ((2 : ℝ) ^ K)⁻¹ * ∑ θ : Fin K → Bool,
        ∫ z, g z ∂(trajLaw (symModel hR hσ hσ8 hΔ0 hΔR θ) A) =
      ∫ z, g z ∂(avgTrajLaw hR hσ hσ8 hΔ0 hΔR A) := by
  have h := avg_integral_eq_post_integral hR hσ hσ8 hΔ0 hΔR A (fun _ z => g z)
    (fun _ => hg_meas) (fun _ z => hg_bd z)
  rw [h]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [← Finset.sum_mul, sum_bool_prod_eq_prod_sum]
  simp only [postProb_sum_one, Finset.prod_const_one, one_mul]

-- Lemma L3(4): Log-odds L1 expectation bound under avgTrajLaw
lemma lemma_L3_part4 {K J : ℕ} (hJ : 0 < J) {B R : ℝ}
    {c : Fin J → ℝ} (hc : ∀ j, 0 < c j)
    {σ2 : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ2 k j) (hσ8 : ∀ k j, σ2 k j ≤ R ^ 2 / 8)
    {Δ : Fin K → ℝ} (hΔ0 : ∀ k, 0 ≤ Δ k) (hΔR : ∀ k, Δ k ≤ R / Real.sqrt 2)
    (hR : 0 < R) (A : AdaptiveAlg K J B c hJ) (k : Fin K) :
    let μ_bar := avgTrajLaw hR hσ hσ8 hΔ0 hΔR A
    let b_bar := ∑ j : Fin J, c j * ∫ z, queryCount A k j z ∂μ_bar
    ∫ z, |logOddsCoord R σ2 Δ A k z| ∂μ_bar ≤
      b_bar * (Δ k) ^ 2 / (2 * wVec hJ c σ2 k) + Real.sqrt (b_bar * (Δ k) ^ 2 / wVec hJ c σ2 k) := by
  intro μ_bar b_bar
  haveI : IsProbabilityMeasure μ_bar := avgTrajLaw_isProb hR hσ hσ8 hΔ0 hΔR A
  let ellMax : ℝ := ∑ j : Fin J, |symEll (σ2 k j) (Δ k)|
  have hellMax_nn : 0 ≤ ellMax := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hL_bd : ∀ z, |logOddsCoord R σ2 Δ A k z| ≤ (Tmax hJ B c : ℝ) * ellMax := fun z => by
    unfold logOddsCoord cumStep
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ s : Fin (Tmax hJ B c), |(match A.query s (z.1, prefixOf s.1 s.2.le z.2) with
            | .stop => (0 : ℝ)
            | .ask k' j => if k' = k then symEll (σ2 k j) (Δ k) * symXi R (σ2 k j) (Δ k) (z.2 s) else 0)|
        ≤ ∑ _s : Fin (Tmax hJ B c), ellMax := Finset.sum_le_sum fun s _ => by
          cases A.query s (z.1, prefixOf s.1 s.2.le z.2) with
          | stop => simpa using hellMax_nn
          | ask k' j =>
            by_cases hk : k' = k
            · simp only [hk, ↓reduceIte, abs_mul]
              have hxi : |symXi R (σ2 k j) (Δ k) (z.2 s)| = 1 := by unfold symXi; split_ifs <;> norm_num
              rw [hxi, mul_one]
              exact Finset.single_le_sum (f := fun j' => |symEll (σ2 k j') (Δ k)|)
                (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
            · simp only [hk, ↓reduceIte, abs_zero]; exact hellMax_nn
      _ = (Tmax hJ B c : ℝ) * ellMax := by simp
  -- Step 1: Bound ∫ |L_k| ∂(trajLaw (symModel θ) A) for each fixed θ
  have hfixed : ∀ θ : Fin K → Bool,
      ∫ z, |logOddsCoord R σ2 Δ A k z| ∂(trajLaw (symModel hR hσ hσ8 hΔ0 hΔR θ) A) ≤
        (∑ j : Fin J, (∫ z, queryCount A k j z ∂(trajLaw (symModel hR hσ hσ8 hΔ0 hΔR θ) A)) *
          symMu (σ2 k j) (Δ k)) +
        Real.sqrt (∑ j : Fin J, (∫ z, queryCount A k j z ∂(trajLaw (symModel hR hσ hσ8 hΔ0 hΔR θ) A)) *
          symVar (σ2 k j) (Δ k)) := by
    intro θ
    set Pθ := symModel hR hσ hσ8 hΔ0 hΔR θ
    set μθ := trajLaw Pθ A
    let Dstep : QueryAction K J → ℝ → ℝ := fun q y =>
      match q with
      | .stop => 0
      | .ask k' j => if k' = k then
          rsign (θ k) * symEll (σ2 k j) (Δ k) * symXi R (σ2 k j) (Δ k) y - symMu (σ2 k j) (Δ k)
        else 0
    let M : A.Ω × (Fin (Tmax hJ B c) → ℝ) → ℝ := cumStep A Dstep (Tmax hJ B c) le_rfl
    have hD_meas : ∀ q, Measurable (Dstep q) := fun q => by
      cases q with
      | stop => exact measurable_const
      | ask k' j =>
        by_cases hk : k' = k
        · simp only [Dstep, hk, ↓reduceIte]
          exact (measurable_const.mul (measurable_symXi R (σ2 k j) (Δ k))).sub measurable_const
        · simp only [Dstep, hk, ↓reduceIte]; exact measurable_const
    let Cstep : ℝ := ellMax + ∑ j : Fin J, |symMu (σ2 k j) (Δ k)|
    have hCstep_nn : 0 ≤ Cstep := add_nonneg hellMax_nn (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have hD_bd : ∀ q y, |Dstep q y| ≤ Cstep := fun q y => by
      cases q with
      | stop => simpa [Dstep] using hCstep_nn
      | ask k' j =>
        by_cases hk : k' = k
        · simp only [Dstep, hk, ↓reduceIte]
          have h1 : |rsign (θ k) * symEll (σ2 k j) (Δ k) * symXi R (σ2 k j) (Δ k) y| =
              |symEll (σ2 k j) (Δ k)| := by
            rw [abs_mul, abs_mul]
            have hr : |rsign (θ k)| = 1 := by cases θ k <;> norm_num [rsign]
            have hx : |symXi R (σ2 k j) (Δ k) y| = 1 := by unfold symXi; split_ifs <;> norm_num
            rw [hr, hx, one_mul, mul_one]
          have h2 : |symEll (σ2 k j) (Δ k)| ≤ ellMax :=
            Finset.single_le_sum (f := fun j' => |symEll (σ2 k j') (Δ k)|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
          have h3 : |symMu (σ2 k j) (Δ k)| ≤ ∑ j' : Fin J, |symMu (σ2 k j') (Δ k)| :=
            Finset.single_le_sum (f := fun j' => |symMu (σ2 k j') (Δ k)|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
          calc |rsign (θ k) * symEll (σ2 k j) (Δ k) * symXi R (σ2 k j) (Δ k) y - symMu (σ2 k j) (Δ k)|
              ≤ |rsign (θ k) * symEll (σ2 k j) (Δ k) * symXi R (σ2 k j) (Δ k) y| + |symMu (σ2 k j) (Δ k)| :=
                abs_sub _ _
            _ ≤ Cstep := by rw [h1]; linarith
        · simp only [Dstep, hk, ↓reduceIte, abs_zero]; exact hCstep_nn
    have hD_zero : ∀ q, ∫ y, Dstep q y ∂(oracleKernelOf Pθ.law q) = 0 := fun q => by
      cases q with
      | stop => simp [Dstep, oracleKernelOf]
      | ask k' j =>
        by_cases hk : k' = k
        · simp only [Dstep, hk, ↓reduceIte, oracleKernelOf, Kernel.coe_mk, Pθ, symModel]
          haveI := (symBernLaw_props hR (hσ k j) (hσ8 k j) (hΔ0 k) (hΔR k) (θ k)).1
          have h1 := (symBernLaw_xi_stats (R := R) (hσ k j) (hΔ0 k) (θ k)).1
          have hint1 : Integrable (fun y => rsign (θ k) * symEll (σ2 k j) (Δ k) * symXi R (σ2 k j) (Δ k) y)
              (symBernLaw R (σ2 k j) (Δ k) (θ k)) :=
            Integrable.of_bound (measurable_const.mul (measurable_symXi R (σ2 k j) (Δ k))).aestronglyMeasurable
              (|symEll (σ2 k j) (Δ k)|) (ae_of_all _ fun y => by
                rw [Real.norm_eq_abs, abs_mul, abs_mul]
                have hr : |rsign (θ k)| = 1 := by cases θ k <;> norm_num [rsign]
                have hx : |symXi R (σ2 k j) (Δ k) y| = 1 := by unfold symXi; split_ifs <;> norm_num
                rw [hr, hx, one_mul, mul_one])
          rw [integral_sub hint1 (integrable_const _), h1, integral_const, probReal_univ, one_smul, sub_self]
        · simp [Dstep, hk]
    -- Pointwise decomposition: rsign (θ k) * L_k z = sum_j N_{kj} * mu_{kj} + M z
    have hdecomp : ∀ z, rsign (θ k) * logOddsCoord R σ2 Δ A k z =
        (∑ j : Fin J, queryCount A k j z * symMu (σ2 k j) (Δ k)) + M z := fun z => by
      have hsumN : ∑ j : Fin J, queryCount A k j z * symMu (σ2 k j) (Δ k) =
          ∑ s : Fin (Tmax hJ B c),
            match A.query s (z.1, prefixOf s.1 s.2.le z.2) with
            | .stop => 0
            | .ask k' j => if k' = k then symMu (σ2 k j) (Δ k) else 0 := by
        simp only [queryCount, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        cases A.query s (z.1, prefixOf s.1 s.2.le z.2) with
        | stop => simp
        | ask k' j0 =>
          by_cases hk : k' = k
          · subst hk
            simp only [QueryAction.ask.injEq, true_and, ↓reduceIte]
            rw [Finset.sum_eq_single j0 (fun j _ hj => by simp [hj.symm]) (fun h => absurd (Finset.mem_univ j0) h)]
            simp
          · simp [hk]
      rw [hsumN]
      dsimp only [logOddsCoord, M, cumStep]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      cases A.query s (z.1, prefixOf s.1 s.2.le z.2) with
      | stop => simp [Dstep]
      | ask k' j =>
        by_cases hk : k' = k
        · simp only [Dstep, hk, ↓reduceIte]; ring
        · simp [Dstep, hk]
    have habs_le : ∀ z, |logOddsCoord R σ2 Δ A k z| ≤
        (∑ j : Fin J, queryCount A k j z * symMu (σ2 k j) (Δ k)) + |M z| := fun z => by
      have h1 : |logOddsCoord R σ2 Δ A k z| = |rsign (θ k) * logOddsCoord R σ2 Δ A k z| := by
        rw [abs_mul]; have hr : |rsign (θ k)| = 1 := by cases θ k <;> norm_num [rsign]
        rw [hr, one_mul]
      rw [h1, hdecomp z]
      have hnn : 0 ≤ ∑ j : Fin J, queryCount A k j z * symMu (σ2 k j) (Δ k) :=
        Finset.sum_nonneg fun j _ => mul_nonneg (queryCount_nonneg A k j z) (symL1_moments (hσ k j) (hΔ0 k)).2.1
      calc |(∑ j : Fin J, queryCount A k j z * symMu (σ2 k j) (Δ k)) + M z|
          ≤ |∑ j : Fin J, queryCount A k j z * symMu (σ2 k j) (Δ k)| + |M z| := abs_add_le _ _
        _ = (∑ j : Fin J, queryCount A k j z * symMu (σ2 k j) (Δ k)) + |M z| := by rw [abs_of_nonneg hnn]
    -- Martingale variance identity for M^2
    have hM_sq : ∫ z, (M z) ^ 2 ∂μθ =
        ∑ j : Fin J, (∫ z, queryCount A k j z ∂μθ) * symVar (σ2 k j) (Δ k) := by
      dsimp only [μθ, M]
      rw [trajLaw_eq_trajLawOf]
      change ∫ z, (cumStep A Dstep (Tmax hJ B c) le_rfl z) ^ 2 ∂(prefixLawOf Pθ.law A (Tmax hJ B c) le_rfl) = _
      rw [integral_cumStep_sq_eq Pθ.law A Dstep hD_meas hD_bd hD_zero (Tmax hJ B c) le_rfl]
      have hvar_eq : ∀ z : A.Ω × (Fin (Tmax hJ B c) → ℝ),
          (∑ s : Fin (Tmax hJ B c), ∫ y, (Dstep (A.query s (z.1, prefixOf s.1 s.2.le z.2)) y) ^ 2
            ∂(oracleKernelOf Pθ.law (A.query s (z.1, prefixOf s.1 s.2.le z.2)))) =
          ∑ j : Fin J, queryCount A k j z * symVar (σ2 k j) (Δ k) := fun z => by
        simp only [queryCount, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        cases A.query s (z.1, prefixOf s.1 s.2.le z.2) with
        | stop => simp [Dstep, oracleKernelOf]
        | ask k' j0 =>
          by_cases hk : k' = k
          · subst k'
            simp only [Dstep, ↓reduceIte, oracleKernelOf, Kernel.coe_mk, Pθ, symModel,
              QueryAction.ask.injEq, true_and]
            rw [Finset.sum_eq_single j0 (fun j _ hj => by simp [hj.symm]) (fun h => absurd (Finset.mem_univ j0) h)]
            simp only [↓reduceIte, one_mul]
            exact (symBernLaw_xi_stats (R := R) (hσ k j0) (hΔ0 k) (θ k)).2
          · simp [Dstep, hk]
      simp_rw [hvar_eq]
      change ∫ z, (∑ j : Fin J, queryCount A k j z * symVar (σ2 k j) (Δ k)) ∂(trajLawOf Pθ.law A) = _
      have hint_j : ∀ j, Integrable (fun z => queryCount A k j z * symVar (σ2 k j) (Δ k)) (trajLawOf Pθ.law A) :=
        fun j => Integrable.of_bound ((measurable_queryCount A k j).mul_const _).aestronglyMeasurable
          ((Tmax hJ B c : ℝ) * |symVar (σ2 k j) (Δ k)|) (ae_of_all _ fun z => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (queryCount_nonneg A k j z)]
            exact mul_le_mul_of_nonneg_right (queryCount_le_Tmax A k j z) (abs_nonneg _))
      rw [integral_finset_sum Finset.univ (fun j _ => hint_j j)]
      refine Finset.sum_congr rfl fun j _ => integral_mul_const _ _
    -- Jensen / Cauchy-Schwarz: ∫ |M| <= sqrt (∫ M^2)
    have hM_meas : Measurable M := measurable_cumStep A hD_meas (Tmax hJ B c) le_rfl
    have hM_bd : ∀ z, |M z| ≤ (Tmax hJ B c : ℝ) * Cstep := fun z => by
      dsimp only [M, cumStep]
      exact (abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun _ _ => hD_bd _ _).trans (by simp))
    have hM_abs_le : ∫ z, |M z| ∂μθ ≤ Real.sqrt (∫ z, (M z) ^ 2 ∂μθ) := by
      have h1 := integral_rpow_inv_le (μ := μθ) (f := fun z => (M z) ^ 2) (hM_meas.pow_const 2)
        (fun z => sq_nonneg _) (B0 := ((Tmax hJ B c : ℝ) * Cstep) ^ 2)
        (ae_of_all _ fun z => by
          calc (M z) ^ 2 = |M z| ^ 2 := (sq_abs _).symm
            _ ≤ ((Tmax hJ B c : ℝ) * Cstep) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hM_bd z) 2)
        (by norm_num : (1 : ℝ) ≤ 2)
      have hlhs : ∀ z, ((M z) ^ 2) ^ (1 / (2 : ℝ)) = |M z| := fun z => by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
      simp_rw [hlhs] at h1
      rwa [← Real.sqrt_eq_rpow] at h1
    have hint_L : Integrable (fun z => |logOddsCoord R σ2 Δ A k z|) μθ :=
      Integrable.of_bound (continuous_abs.measurable.comp (measurable_logOddsCoord R σ2 Δ A k)).aestronglyMeasurable
        ((Tmax hJ B c : ℝ) * ellMax) (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs, abs_abs]; exact hL_bd z)
    have hint_N : ∀ j, Integrable (fun z => queryCount A k j z * symMu (σ2 k j) (Δ k)) μθ := fun j =>
      Integrable.of_bound ((measurable_queryCount A k j).mul_const _).aestronglyMeasurable
        ((Tmax hJ B c : ℝ) * |symMu (σ2 k j) (Δ k)|) (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (queryCount_nonneg A k j z)]
          exact mul_le_mul_of_nonneg_right (queryCount_le_Tmax A k j z) (abs_nonneg _))
    have hint_M : Integrable (fun z => |M z|) μθ :=
      Integrable.of_bound (continuous_abs.measurable.comp hM_meas).aestronglyMeasurable
        ((Tmax hJ B c : ℝ) * Cstep) (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs, abs_abs]; exact hM_bd z)
    calc ∫ z, |logOddsCoord R σ2 Δ A k z| ∂μθ
        ≤ ∫ z, ((∑ j : Fin J, queryCount A k j z * symMu (σ2 k j) (Δ k)) + |M z|) ∂μθ :=
          integral_mono hint_L ((integrable_finset_sum Finset.univ fun j _ => hint_N j).add hint_M) habs_le
      _ = (∑ j : Fin J, (∫ z, queryCount A k j z ∂μθ) * symMu (σ2 k j) (Δ k)) + ∫ z, |M z| ∂μθ := by
          rw [integral_add (integrable_finset_sum Finset.univ fun j _ => hint_N j) hint_M,
            integral_finset_sum Finset.univ fun j _ => hint_N j]
          congr 1; refine Finset.sum_congr rfl fun j _ => integral_mul_const _ _
      _ ≤ (∑ j : Fin J, (∫ z, queryCount A k j z ∂μθ) * symMu (σ2 k j) (Δ k)) +
            Real.sqrt (∑ j : Fin J, (∫ z, queryCount A k j z ∂μθ) * symVar (σ2 k j) (Δ k)) := by
          rw [← hM_sq]; linarith
  -- Step 2: Average over θ and apply sum_mul_sqrt_le_sqrt_sum + Lemma L1(3) + c_j * σ_{kj}^2 >= w_k
  have havg_L : ∫ z, |logOddsCoord R σ2 Δ A k z| ∂μ_bar =
      ((2 : ℝ) ^ K)⁻¹ * ∑ θ : Fin K → Bool,
        ∫ z, |logOddsCoord R σ2 Δ A k z| ∂(trajLaw (symModel hR hσ hσ8 hΔ0 hΔR θ) A) :=
    (avg_integral_indep hR hσ hσ8 hΔ0 hΔR A (fun z => |logOddsCoord R σ2 Δ A k z|)
      (continuous_abs.measurable.comp (measurable_logOddsCoord R σ2 Δ A k))
      (fun z => by rw [abs_abs]; exact hL_bd z)).symm
  have havg_N : ∀ j, ∫ z, queryCount A k j z ∂μ_bar =
      ((2 : ℝ) ^ K)⁻¹ * ∑ θ : Fin K → Bool,
        ∫ z, queryCount A k j z ∂(trajLaw (symModel hR hσ hσ8 hΔ0 hΔR θ) A) := fun j =>
    (avg_integral_indep hR hσ hσ8 hΔ0 hΔR A (queryCount A k j) (measurable_queryCount A k j)
      (fun z => by rw [abs_of_nonneg (queryCount_nonneg A k j z)]; exact queryCount_le_Tmax A k j z)).symm
  have hw_le : ∀ j, wVec hJ c σ2 k ≤ c j * σ2 k j := fun j => wVec_le_mul hJ c σ2 k j
  have hw_pos : 0 < wVec hJ c σ2 k := wVec_pos hJ hc hσ k
  have hterm1_eq : ((2 : ℝ) ^ K)⁻¹ * ∑ θ : Fin K → Bool,
      (∑ j : Fin J, (∫ z, queryCount A k j z ∂(trajLaw (symModel hR hσ hσ8 hΔ0 hΔR θ) A)) *
        symMu (σ2 k j) (Δ k)) =
      ∑ j : Fin J, (∫ z, queryCount A k j z ∂μ_bar) * symMu (σ2 k j) (Δ k) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, ← mul_assoc, havg_N j]
  have hterm2_le : ((2 : ℝ) ^ K)⁻¹ * ∑ θ : Fin K → Bool,
      Real.sqrt (∑ j : Fin J, (∫ z, queryCount A k j z ∂(trajLaw (symModel hR hσ hσ8 hΔ0 hΔR θ) A)) *
        symVar (σ2 k j) (Δ k)) ≤
      Real.sqrt (∑ j : Fin J, (∫ z, queryCount A k j z ∂μ_bar) * symVar (σ2 k j) (Δ k)) := by
    rw [Finset.mul_sum]
    have hβ1 : ∑ _θ : Fin K → Bool, ((2 : ℝ) ^ K)⁻¹ = 1 := by
      simp [Finset.sum_const, Fintype.card_pi, Fintype.card_bool, mul_inv_cancel₀]
    have hu_nn : ∀ θ ∈ (Finset.univ : Finset (Fin K → Bool)),
        0 ≤ ∑ j : Fin J, (∫ z, queryCount A k j z ∂(trajLaw (symModel hR hσ hσ8 hΔ0 hΔR θ) A)) *
          symVar (σ2 k j) (Δ k) := fun θ _ =>
      Finset.sum_nonneg fun j _ => mul_nonneg (integral_nonneg (queryCount_nonneg A k j))
        (by
          unfold symVar
          obtain ⟨hq0, hqhalf, _, _⟩ := symQ_bounds (hσ k j) (hΔ0 k)
          have h1q : 0 ≤ 1 - symQ (σ2 k j) (Δ k) := by linarith
          positivity)
    have hcs := sum_mul_sqrt_le_sqrt_sum Finset.univ (β := fun _ : Fin K → Bool => ((2 : ℝ) ^ K)⁻¹)
      (fun _ _ => by positivity) hβ1 hu_nn
    refine le_trans hcs (Real.sqrt_le_sqrt (le_of_eq ?_))
    rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, ← mul_assoc, havg_N j]
  have hmu_sum : ∑ j : Fin J, (∫ z, queryCount A k j z ∂μ_bar) * symMu (σ2 k j) (Δ k) ≤
      b_bar * (Δ k) ^ 2 / (2 * wVec hJ c σ2 k) := by
    have h1 : ∀ j, (∫ z, queryCount A k j z ∂μ_bar) * symMu (σ2 k j) (Δ k) ≤
        c j * (∫ z, queryCount A k j z ∂μ_bar) * ((Δ k) ^ 2 / (2 * wVec hJ c σ2 k)) := fun j => by
      have hN_nn : 0 ≤ ∫ z, queryCount A k j z ∂μ_bar := integral_nonneg (queryCount_nonneg A k j)
      calc (∫ z, queryCount A k j z ∂μ_bar) * symMu (σ2 k j) (Δ k)
          ≤ (∫ z, queryCount A k j z ∂μ_bar) * ((Δ k) ^ 2 / (2 * σ2 k j)) :=
            mul_le_mul_of_nonneg_left (symL1_moments (hσ k j) (hΔ0 k)).2.2.1 hN_nn
        _ = c j * (∫ z, queryCount A k j z ∂μ_bar) * ((Δ k) ^ 2 / (2 * (c j * σ2 k j))) := by
            have hcj : c j ≠ 0 := (hc j).ne'; field_simp
        _ ≤ c j * (∫ z, queryCount A k j z ∂μ_bar) * ((Δ k) ^ 2 / (2 * wVec hJ c σ2 k)) := by
            refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg _)
              (by positivity) (by linarith [hw_le j])) (mul_nonneg (hc j).le hN_nn)
    calc ∑ j : Fin J, (∫ z, queryCount A k j z ∂μ_bar) * symMu (σ2 k j) (Δ k)
        ≤ ∑ j : Fin J, c j * (∫ z, queryCount A k j z ∂μ_bar) * ((Δ k) ^ 2 / (2 * wVec hJ c σ2 k)) :=
          Finset.sum_le_sum fun j _ => h1 j
      _ = b_bar * ((Δ k) ^ 2 / (2 * wVec hJ c σ2 k)) := (Finset.sum_mul _ _ _).symm
      _ = b_bar * (Δ k) ^ 2 / (2 * wVec hJ c σ2 k) := by ring
  have hvar_sum : ∑ j : Fin J, (∫ z, queryCount A k j z ∂μ_bar) * symVar (σ2 k j) (Δ k) ≤
      b_bar * (Δ k) ^ 2 / wVec hJ c σ2 k := by
    have h1 : ∀ j, (∫ z, queryCount A k j z ∂μ_bar) * symVar (σ2 k j) (Δ k) ≤
        c j * (∫ z, queryCount A k j z ∂μ_bar) * ((Δ k) ^ 2 / wVec hJ c σ2 k) := fun j => by
      have hN_nn : 0 ≤ ∫ z, queryCount A k j z ∂μ_bar := integral_nonneg (queryCount_nonneg A k j)
      calc (∫ z, queryCount A k j z ∂μ_bar) * symVar (σ2 k j) (Δ k)
          ≤ (∫ z, queryCount A k j z ∂μ_bar) * ((Δ k) ^ 2 / σ2 k j) :=
            mul_le_mul_of_nonneg_left (symL1_moments (hσ k j) (hΔ0 k)).2.2.2 hN_nn
        _ = c j * (∫ z, queryCount A k j z ∂μ_bar) * ((Δ k) ^ 2 / (c j * σ2 k j)) := by
            have hcj : c j ≠ 0 := (hc j).ne'; field_simp
        _ ≤ c j * (∫ z, queryCount A k j z ∂μ_bar) * ((Δ k) ^ 2 / wVec hJ c σ2 k) := by
            refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg _)
              hw_pos (hw_le j)) (mul_nonneg (hc j).le hN_nn)
    calc ∑ j : Fin J, (∫ z, queryCount A k j z ∂μ_bar) * symVar (σ2 k j) (Δ k)
        ≤ ∑ j : Fin J, c j * (∫ z, queryCount A k j z ∂μ_bar) * ((Δ k) ^ 2 / wVec hJ c σ2 k) :=
          Finset.sum_le_sum fun j _ => h1 j
      _ = b_bar * ((Δ k) ^ 2 / wVec hJ c σ2 k) := (Finset.sum_mul _ _ _).symm
      _ = b_bar * (Δ k) ^ 2 / wVec hJ c σ2 k := by ring
  calc ∫ z, |logOddsCoord R σ2 Δ A k z| ∂μ_bar
      = ((2 : ℝ) ^ K)⁻¹ * ∑ θ : Fin K → Bool,
          ∫ z, |logOddsCoord R σ2 Δ A k z| ∂(trajLaw (symModel hR hσ hσ8 hΔ0 hΔR θ) A) := havg_L
    _ ≤ ((2 : ℝ) ^ K)⁻¹ * ∑ θ : Fin K → Bool,
          ((∑ j : Fin J, (∫ z, queryCount A k j z ∂(trajLaw (symModel hR hσ hσ8 hΔ0 hΔR θ) A)) *
            symMu (σ2 k j) (Δ k)) +
           Real.sqrt (∑ j : Fin J, (∫ z, queryCount A k j z ∂(trajLaw (symModel hR hσ hσ8 hΔ0 hΔR θ) A)) *
            symVar (σ2 k j) (Δ k))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun θ _ => hfixed θ) (by positivity)
    _ = ((2 : ℝ) ^ K)⁻¹ * (∑ θ : Fin K → Bool, ∑ j : Fin J,
          (∫ z, queryCount A k j z ∂(trajLaw (symModel hR hσ hσ8 hΔ0 hΔR θ) A)) * symMu (σ2 k j) (Δ k)) +
        ((2 : ℝ) ^ K)⁻¹ * (∑ θ : Fin K → Bool, Real.sqrt (∑ j : Fin J,
          (∫ z, queryCount A k j z ∂(trajLaw (symModel hR hσ hσ8 hΔ0 hΔR θ) A)) * symVar (σ2 k j) (Δ k))) := by
        rw [Finset.sum_add_distrib, mul_add]
    _ ≤ (∑ j : Fin J, (∫ z, queryCount A k j z ∂μ_bar) * symMu (σ2 k j) (Δ k)) +
        Real.sqrt (∑ j : Fin J, (∫ z, queryCount A k j z ∂μ_bar) * symVar (σ2 k j) (Δ k)) := by
        rw [hterm1_eq]; linarith [hterm2_le]
    _ ≤ b_bar * (Δ k) ^ 2 / (2 * wVec hJ c σ2 k) + Real.sqrt (b_bar * (Δ k) ^ 2 / wVec hJ c σ2 k) :=
        add_le_add hmu_sum (Real.sqrt_le_sqrt hvar_sum)

-- Budget sum bound for expected spend under any probability measure on trajectories
lemma sum_expected_spend_le_B {K J : ℕ} {B : ℝ} {c : Fin J → ℝ} {hJ : 0 < J}
    (A : AdaptiveAlg K J B c hJ) (μ : Measure (A.Ω × (Fin (Tmax hJ B c) → ℝ)))
    [IsProbabilityMeasure μ] :
    ∑ k : Fin K, ∑ j : Fin J, c j * ∫ z, queryCount A k j z ∂μ ≤ B := by
  have hint : ∀ k j, Integrable (fun z => c j * queryCount A k j z) μ := fun k j =>
    Integrable.of_bound ((measurable_queryCount A k j).const_mul (c j)).aestronglyMeasurable
      (|c j| * (Tmax hJ B c : ℝ)) (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (queryCount_nonneg A k j z)]
        exact mul_le_mul_of_nonneg_left (queryCount_le_Tmax A k j z) (abs_nonneg _))
  calc ∑ k : Fin K, ∑ j : Fin J, c j * ∫ z, queryCount A k j z ∂μ
      = ∑ k : Fin K, ∑ j : Fin J, ∫ z, c j * queryCount A k j z ∂μ := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm
    _ = ∫ z, (∑ k : Fin K, ∑ j : Fin J, c j * queryCount A k j z) ∂μ := by
        rw [integral_finset_sum Finset.univ fun k _ => integrable_finset_sum Finset.univ fun j _ => hint k j]
        refine Finset.sum_congr rfl fun k _ => (integral_finset_sum Finset.univ fun j _ => hint k j).symm
    _ ≤ ∫ _z, B ∂μ :=
        integral_mono (integrable_finset_sum Finset.univ fun k _ =>
          integrable_finset_sum Finset.univ fun j _ => hint k j)
          (integrable_const B) (sum_cost_queryCount_le_B A)
    _ = B := by simp

end

-- ============================================================================
-- Part 4B: Adaptive Lower Bounds (Propositions L4-L7) and Two-Sided Main Theorem
-- ============================================================================

section
open Finset Real MeasureTheory ProbabilityTheory
open scoped ENNReal

-- Section 1: Proposition L4 (Adaptive Confidence Lower Bound for all p in [1, ∞])

lemma wVec_le_mul_Rsq_div_eight {K J : ℕ} (hJ : 0 < J) {R : ℝ}
    {c : Fin J → ℝ} (hc : ∀ j, 0 < c j)
    {σ2 : Fin K → Fin J → ℝ} (hσ8 : ∀ k j, σ2 k j ≤ R ^ 2 / 8) (k : Fin K) :
    wVec hJ c σ2 k ≤ (R ^ 2 / 8) * cStar hJ c σ2 k := by
  rw [← cStar_mul_sigma2_eq_wVec hJ c σ2 k, mul_comm]
  exact mul_le_mul_of_nonneg_right (hσ8 k _) (cStar_pos hJ hc σ2 k).le

lemma largeBudget_sum_cStar_le {K J : ℕ} (hJ : 0 < J) {δ B : ℝ}
    (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    {c : Fin J → ℝ} (hc : ∀ j, 0 < c j)
    {σ2 : Fin K → Fin J → ℝ} (p : LpParam) (perm : Equiv.Perm (Fin K))
    (hB : LargeBudget hJ p δ B c σ2 perm) :
    520 * ∑ k : Fin K, cStar hJ c σ2 k ≤ B ∧
    520 * Real.log (1 / δ) * ∑ k : Fin K, cStar hJ c σ2 k ≤ B := by
  have hlog := log_inv_delta_pos hδ0 hδ4
  have hperm_eq : ∑ i : Fin K, cStar hJ c σ2 (perm i) = ∑ k : Fin K, cStar hJ c σ2 k :=
    Fintype.sum_equiv perm _ _ fun _ => rfl
  unfold LargeBudget at hB
  constructor
  · have h1 : ∑ i : Fin K, cStar hJ c σ2 (perm i) ≤
        ∑ i : Fin K, cStar hJ c σ2 (perm i) * (lam p i.1 + Real.log (1 / δ)) :=
      Finset.sum_le_sum fun i _ => by
        have hcpos := (cStar_pos hJ hc σ2 (perm i)).le
        have hlam1 := one_le_lam p i.1
        nlinarith
    rw [← hperm_eq]; linarith
  · have h1 : Real.log (1 / δ) * ∑ i : Fin K, cStar hJ c σ2 (perm i) ≤
        ∑ i : Fin K, cStar hJ c σ2 (perm i) * (lam p i.1 + Real.log (1 / δ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hcpos := (cStar_pos hJ hc σ2 (perm i)).le
      have hlam1 := one_le_lam p i.1
      nlinarith
    rw [← hperm_eq]; linarith

lemma two_point_conf_contradiction {K J : ℕ} (hJ : 0 < J)
    {R B δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    {c : Fin J → ℝ} {σ2 : Fin K → Fin J → ℝ} (p : LpParam)
    (A : AdaptiveAlg K J B c hJ) {r : ℝ}
    (P0 P1 : ModelInstance σ2 R)
    (lr : Fin K → Fin J → ℝ → ℝ) (hlr_meas : ∀ k j, Measurable (lr k j))
    {C : ℝ} (hlr_bd : ∀ k j y, |lr k j y| ≤ C)
    (hdens : ∀ k j, (P0.law k j).withDensity (fun y => ENNReal.ofReal (Real.exp (-lr k j y))) ≤ P1.law k j)
    (klb : Fin K → Fin J → ℝ) (hkl : ∀ k j, ∫ y, lr k j y ∂(P0.law k j) ≤ klb k j)
    (hr_lt : r < lpNorm p (P1.mean - P0.mean) / 2)
    (hdiv_le : ∑ k : Fin K, ∑ j : Fin J, (∫ z, queryCount A k j z ∂(trajLaw P0 A)) * klb k j ≤
      (1 / 3) * Real.log (1 / δ)) :
    ∃ P : ModelInstance σ2 R, δ < failProb P A p r := by
  by_contra hnot
  push_neg at hnot
  have hfail0 : failProb P0 A p r ≤ δ := hnot P0
  have hfail1 : failProb P1 A p r ≤ δ := hnot P1
  let E : Set (A.Ω × (Fin (Tmax hJ B c) → ℝ)) := {z | lpNorm p (A.est z - P0.mean) ≤ r}
  have hE_meas : MeasurableSet E :=
    measurableSet_le ((continuous_lpNormOn p Finset.univ).measurable.comp
      (A.est_measurable.sub measurable_const)) measurable_const
  have hEc_eq : Eᶜ = {z | r < lpNorm p (A.est z - P0.mean)} := by
    ext z; simp [E, not_le]
  have hp0_ge : 1 - δ ≤ (trajLaw P0 A).real E := by
    have h1 : (trajLaw P0 A).real Eᶜ = failProb P0 A p r := by
      simp only [Measure.real, failProb, hEc_eq]
    have h2 : (trajLaw P0 A).real Eᶜ = 1 - (trajLaw P0 A).real E := prob_real_compl hE_meas
    linarith
  have hp1_le : (trajLaw P1 A).real E ≤ δ := by
    have hsub : E ⊆ {z | r < lpNorm p (A.est z - P1.mean)} := by
      intro z hz
      simp only [E, Set.mem_setOf_eq] at hz ⊢
      have htri : lpNorm p (P1.mean - P0.mean) ≤
          lpNorm p (A.est z - P0.mean) + lpNorm p (A.est z - P1.mean) := by
        have h1 := lpNormOn_sub_le_add p Finset.univ P1.mean (A.est z) P0.mean
        have hsym : lpNorm p (P1.mean - A.est z) = lpNorm p (A.est z - P1.mean) := by
          have hneg : P1.mean - A.est z = -(A.est z - P1.mean) := by ext k; simp
          unfold lpNorm
          rw [hneg, lpNormOn_neg]
        unfold lpNorm at hsym ⊢
        linarith
      linarith
    calc (trajLaw P1 A).real E
        ≤ (trajLaw P1 A).real {z | r < lpNorm p (A.est z - P1.mean)} :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
      _ = failProb P1 A p r := rfl
      _ ≤ δ := hfail1
  let stepLR : QueryAction K J → ℝ → ℝ := fun q y =>
    match q with
    | .stop => 0
    | .ask k j => lr k j y
  have hstep_meas : ∀ q, Measurable (stepLR q) := fun q => by
    cases q with
    | stop => exact measurable_const
    | ask k j => exact hlr_meas k j
  have hstep_bd : ∀ q y, |stepLR q y| ≤ max C 0 := fun q y => by
    cases q with
    | stop => simp [stepLR]
    | ask k j => exact le_trans (hlr_bd k j y) (le_max_left _ _)
  let Λ : A.Ω × (Fin (Tmax hJ B c) → ℝ) → ℝ := cumStep A stepLR (Tmax hJ B c) le_rfl
  have hΛ_meas : Measurable Λ := measurable_cumStep A hstep_meas (Tmax hJ B c) le_rfl
  have hΛ_bd : ∀ z, |Λ z| ≤ (Tmax hJ B c : ℝ) * max C 0 := fun z => by
    dsimp only [Λ, cumStep]
    exact (abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun _ _ => hstep_bd _ _).trans (by simp))
  have htraj_dens : (trajLaw P0 A).withDensity (fun z => ENNReal.ofReal (Real.exp (-Λ z))) ≤
      trajLaw P1 A := by
    have hraw := prefixLawOf_withDensity_le P0.law P1.law A
      (fun q y => Real.exp (-stepLR q y))
      (fun q => Real.continuous_exp.measurable.comp (hstep_meas q).neg)
      (fun _ _ => (Real.exp_pos _).le)
      (fun q => by
        cases q with
        | stop => simp [oracleKernelOf, stepLR]
        | ask k j => exact hdens k j)
      (Tmax hJ B c) le_rfl
    rw [trajLaw_eq_trajLawOf, trajLaw_eq_trajLawOf]
    convert hraw using 2
    ext z
    congr 1
    dsimp only [Λ, cumStep]
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
  have hgt := data_processing_conf hΛ_meas hΛ_bd htraj_dens hδ0 hδ4 hE_meas hp0_ge hp1_le
  have hle := expect_cumLR_le P0 A lr hlr_meas hlr_bd klb hkl
  change ∫ z, Λ z ∂(trajLaw P0 A) ≤ _ at hle
  linarith only [hgt, hle, hdiv_le]

lemma lower_bound_conf_le2 {K J : ℕ} (hK : 0 < K) (hJ : 0 < J)
    {R B δ q : ℝ} (hR : 0 < R) (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hq1 : 1 ≤ q) (hq2 : q ≤ 2)
    {c : Fin J → ℝ} (hc : ∀ j, 0 < c j)
    {σ2 : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ2 k j) (hσ8 : ∀ k j, σ2 k j ≤ R ^ 2 / 8)
    (perm : Equiv.Perm (Fin K))
    (hB : LargeBudget hJ (.finite q hq1) δ B c σ2 perm) :
    0.15 * Real.sqrt (Real.log (1 / δ) / B) * C_func (.finite q hq1) (wVec hJ c σ2) ≤
      Q_minimax hJ R B c σ2 (.finite q hq1) δ := by
  have hBpos : 0 < B := largeBudget_pos hK hJ hδ0 hδ4 hc σ2 (.finite q hq1) perm hB
  have hlog_pos : 0 < Real.log (1 / δ) := log_inv_delta_pos hδ0 hδ4
  set w := wVec hJ c σ2
  have hw_pos : ∀ k, 0 < w k := fun k => wVec_pos hJ hc hσ k
  have hB_sum := (largeBudget_sum_cStar_le hJ hδ0 hδ4 hc (.finite q hq1) perm hB).2
  refine le_Q_minimax hJ hR hBpos.le hδ0.le fun r hr A => ?_
  let Δ : Fin K → ℝ := fun k => 0.8 * Real.sqrt (Real.log (1 / δ) / B) * Real.sqrt (w k)
  have hΔ0 : ∀ k, 0 ≤ Δ k := fun k => by dsimp only [Δ]; positivity
  have hΔR : ∀ k, Δ k ≤ R / Real.sqrt 2 := fun k => by
    have hwk : w k ≤ (R ^ 2 / 8) * cStar hJ c σ2 k := wVec_le_mul_Rsq_div_eight hJ hc hσ8 k
    have hc_le : cStar hJ c σ2 k ≤ ∑ r : Fin K, cStar hJ c σ2 r :=
      Finset.single_le_sum (fun r _ => (cStar_pos hJ hc σ2 r).le) (Finset.mem_univ k)
    have hΔ2 : (Δ k) ^ 2 ≤ R ^ 2 / 2 := by
      dsimp only [Δ]
      rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hlog_pos.le hBpos.le),
        Real.sq_sqrt (hw_pos k).le]
      have h1 : Real.log (1 / δ) * w k ≤ (R ^ 2 / (8 * 520)) * B := by
        have h2 : Real.log (1 / δ) * cStar hJ c σ2 k ≤ B / 520 := by
          have h3 : 520 * Real.log (1 / δ) * cStar hJ c σ2 k ≤ B := by
            calc 520 * Real.log (1 / δ) * cStar hJ c σ2 k
                ≤ 520 * Real.log (1 / δ) * ∑ r : Fin K, cStar hJ c σ2 r :=
                  mul_le_mul_of_nonneg_left hc_le (by positivity)
              _ ≤ B := hB_sum
          linarith only [h3]
        have h4 : Real.log (1 / δ) * w k ≤ (R ^ 2 / 8) * (Real.log (1 / δ) * cStar hJ c σ2 k) := by
          have := mul_le_mul_of_nonneg_left hwk hlog_pos.le; linarith only [this]
        have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ R ^ 2 / 8)
        linarith only [h4, h5]
      have h6 : Real.log (1 / δ) / B * w k ≤ R ^ 2 / (8 * 520) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hBpos]; linarith only [h1]
      nlinarith only [h6, sq_nonneg R]
    have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hR2_nn : 0 ≤ R / Real.sqrt 2 := div_nonneg hR.le hsq2_pos.le
    have hsq_eq : (R / Real.sqrt 2) ^ 2 = R ^ 2 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
    nlinarith only [hΔ2, hsq_eq, hΔ0 k, hR2_nn]
  let P0 := symModel hR hσ hσ8 hΔ0 hΔR (fun _ => false)
  let P1 := symModel hR hσ hσ8 hΔ0 hΔR (fun _ => true)
  let lr : Fin K → Fin J → ℝ → ℝ := fun k j y =>
    rsign false * symEll (σ2 k j) (Δ k) * symXi R (σ2 k j) (Δ k) y
  let klb : Fin K → Fin J → ℝ := fun k j => (Δ k) ^ 2 / (2 * σ2 k j)
  have hlr_meas : ∀ k j, Measurable (lr k j) := fun k j =>
    measurable_const.mul (measurable_symXi R (σ2 k j) (Δ k))
  let C_lr : ℝ := ∑ k : Fin K, ∑ j : Fin J, |symEll (σ2 k j) (Δ k)|
  have hlr_bd : ∀ k j y, |lr k j y| ≤ C_lr := fun k j y => by
    dsimp only [lr]
    rw [abs_mul, abs_mul]
    have hr : |rsign false| = 1 := by norm_num [rsign]
    have hx : |symXi R (σ2 k j) (Δ k) y| = 1 := by unfold symXi; split_ifs <;> norm_num
    rw [hr, hx, one_mul, mul_one]
    exact le_trans
      (Finset.single_le_sum (f := fun j' => |symEll (σ2 k j') (Δ k)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
      (Finset.single_le_sum (f := fun k' => ∑ j' : Fin J, |symEll (σ2 k' j') (Δ k')|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k))
  have hdens : ∀ k j, (P0.law k j).withDensity (fun y => ENNReal.ofReal (Real.exp (-lr k j y))) ≤ P1.law k j :=
    fun k j => le_of_eq (symBernLaw_flip_eq_withDensity (hσ k j) (hΔ0 k) false).symm
  have hkl : ∀ k j, ∫ y, lr k j y ∂(P0.law k j) ≤ klb k j := fun k j => by
    have h1 := (symBernLaw_xi_stats (R := R) (hσ k j) (hΔ0 k) false).1
    have h2 := (symL1_moments (hσ k j) (hΔ0 k)).2.2.1
    change ∫ y, rsign false * symEll (σ2 k j) (Δ k) * symXi R (σ2 k j) (Δ k) y ∂(symBernLaw R (σ2 k j) (Δ k) false) ≤ _
    linarith only [h1, h2]
  have hnorm_diff : lpNorm (.finite q hq1) (P1.mean - P0.mean) =
      0.8 * Real.sqrt (Real.log (1 / δ) / B) * C_func (.finite q hq1) w := by
    have hdiff : P1.mean - P0.mean = Δ := by
      ext k; simp only [Pi.sub_apply, P1, P0, symModel, rsign, ↓reduceIte, Bool.false_eq_true]; ring
    rw [hdiff]
    dsimp only [lpNorm, lpNormOn, C_func]
    rw [if_pos hq2]
    have hqpos : 0 < q := by linarith only [hq1]
    have hsum_eq : ∑ k : Fin K, |Δ k| ^ q =
        (0.8 * Real.sqrt (Real.log (1 / δ) / B)) ^ q * ∑ k : Fin K, (w k) ^ (q / 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [abs_of_nonneg (hΔ0 k)]
      dsimp only [Δ]
      rw [mul_rpow (by positivity) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow (w k),
        ← rpow_mul (hw_pos k).le]
      congr 2; ring
    rw [hsum_eq, mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ => rpow_nonneg (hw_pos _).le _),
      ← rpow_mul (by positivity), mul_one_div_cancel hqpos.ne', rpow_one]
  have hr_lt : r < lpNorm (.finite q hq1) (P1.mean - P0.mean) / 2 := by
    rw [hnorm_diff]
    have hC_pos : 0 < C_func (.finite q hq1) w := C_func_pos hK _ hw_pos
    have hsq_pos : 0 < Real.sqrt (Real.log (1 / δ) / B) := Real.sqrt_pos.mpr (div_pos hlog_pos hBpos)
    nlinarith only [hr, hC_pos, hsq_pos]
  have hdiv_le : ∑ k : Fin K, ∑ j : Fin J, (∫ z, queryCount A k j z ∂(trajLaw P0 A)) * klb k j ≤
      (1 / 3) * Real.log (1 / δ) := by
    have hterm : ∀ k j, (∫ z, queryCount A k j z ∂(trajLaw P0 A)) * klb k j ≤
        (0.32 * Real.log (1 / δ) / B) * (c j * ∫ z, queryCount A k j z ∂(trajLaw P0 A)) := fun k j => by
      have hN_nn : 0 ≤ ∫ z, queryCount A k j z ∂(trajLaw P0 A) :=
        integral_nonneg (queryCount_nonneg A k j)
      have hkl_eq : klb k j = (0.32 * Real.log (1 / δ) / B) * (c j * (w k / (c j * σ2 k j))) := by
        dsimp only [klb, Δ]
        rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hlog_pos.le hBpos.le),
          Real.sq_sqrt (hw_pos k).le]
        have hcj : c j ≠ 0 := (hc j).ne'
        have hσne : σ2 k j ≠ 0 := (hσ k j).ne'
        field_simp; ring
      rw [hkl_eq]
      have hrat : w k / (c j * σ2 k j) ≤ 1 := by
        rw [div_le_one (mul_pos (hc j) (hσ k j))]
        exact wVec_le_mul hJ c σ2 k j
      have h1 : c j * (w k / (c j * σ2 k j)) ≤ c j := by
        have := mul_le_mul_of_nonneg_left hrat (hc j).le; linarith only [this]
      have h2 : (0.32 * Real.log (1 / δ) / B) * (c j * (w k / (c j * σ2 k j))) ≤
          (0.32 * Real.log (1 / δ) / B) * c j :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 := mul_le_mul_of_nonneg_left h2 hN_nn
      linarith only [h3]
    calc ∑ k : Fin K, ∑ j : Fin J, (∫ z, queryCount A k j z ∂(trajLaw P0 A)) * klb k j
        ≤ ∑ k : Fin K, ∑ j : Fin J, (0.32 * Real.log (1 / δ) / B) *
            (c j * ∫ z, queryCount A k j z ∂(trajLaw P0 A)) :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => hterm k j
      _ = (0.32 * Real.log (1 / δ) / B) *
          ∑ k : Fin K, ∑ j : Fin J, c j * ∫ z, queryCount A k j z ∂(trajLaw P0 A) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
      _ ≤ (0.32 * Real.log (1 / δ) / B) * B :=
          mul_le_mul_of_nonneg_left (sum_expected_spend_le_B A (trajLaw P0 A)) (by positivity)
      _ = 0.32 * Real.log (1 / δ) := div_mul_cancel₀ _ hBpos.ne'
      _ ≤ (1 / 3) * Real.log (1 / δ) := by linarith only [hlog_pos]
  exact two_point_conf_contradiction hJ hδ0 hδ4 (.finite q hq1) A P0 P1 lr hlr_meas hlr_bd hdens klb hkl hr_lt hdiv_le

lemma lower_bound_conf_gt2_or_infty {K J : ℕ} (hK : 0 < K) (hJ : 0 < J)
    {R B δ : ℝ} (hR : 0 < R) (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    {c : Fin J → ℝ} (hc : ∀ j, 0 < c j)
    {σ2 : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ2 k j) (hσ8 : ∀ k j, σ2 k j ≤ R ^ 2 / 8)
    (p : LpParam) (perm : Equiv.Perm (Fin K))
    (hB : LargeBudget hJ p δ B c σ2 perm)
    (hp_C : C_func p (wVec hJ c σ2) = Real.sqrt (∑ k : Fin K, wVec hJ c σ2 k)) :
    0.15 * Real.sqrt (Real.log (1 / δ) / B) * C_func p (wVec hJ c σ2) ≤
      Q_minimax hJ R B c σ2 p δ := by
  have hBpos : 0 < B := largeBudget_pos hK hJ hδ0 hδ4 hc σ2 p perm hB
  have hlog_pos : 0 < Real.log (1 / δ) := log_inv_delta_pos hδ0 hδ4
  set w := wVec hJ c σ2
  have hw_pos : ∀ k, 0 < w k := fun k => wVec_pos hJ hc hσ k
  have hB_sum := (largeBudget_sum_cStar_le hJ hδ0 hδ4 hc p perm hB).2
  refine le_Q_minimax hJ hR hBpos.le hδ0.le fun r hr A => ?_
  let P0 : ModelInstance σ2 R :=
    { law := fun k j => baseLaw3 R (σ2 k j)
      isProb := fun k j => (baseLaw3_props hR (hσ k j) (hσ8 k j)).1
      support_Icc := fun k j => (baseLaw3_props hR (hσ k j) (hσ8 k j)).2.1
      mean := fun _ => R / 2
      mean_eq := fun k j => (baseLaw3_props hR (hσ k j) (hσ8 k j)).2.2.1
      var_eq := fun k j => (baseLaw3_props hR (hσ k j) (hσ8 k j)).2.2.2 }
  let b0 : Fin K → ℝ := fun k => ∑ j : Fin J, c j * ∫ z, queryCount A k j z ∂(trajLaw P0 A)
  have hb0_sum : ∑ k : Fin K, b0 k ≤ B := sum_expected_spend_le_B A (trajLaw P0 A)
  set W := ∑ k : Fin K, w k
  have hW_pos : 0 < W := Finset.sum_pos (fun k _ => hw_pos k) ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  have hexists_k : ∃ kstar : Fin K, b0 kstar / w kstar ≤ B / W := by
    by_contra hnot
    push_neg at hnot
    have hgt : ∑ k : Fin K, w k * (B / W) < ∑ k : Fin K, b0 k := by
      refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k _ => ?_
      have h1 := (div_lt_div_iff₀ hW_pos (hw_pos k)).mp (hnot k)
      rw [← mul_div_assoc, div_lt_iff₀ hW_pos]; linarith only [h1]
    rw [← Finset.sum_mul] at hgt
    change W * (B / W) < ∑ k : Fin K, b0 k at hgt
    rw [mul_div_cancel₀ _ hW_pos.ne'] at hgt
    linarith only [hgt, hb0_sum]
  obtain ⟨kstar, hkstar⟩ := hexists_k
  set Δstar := 0.3 * Real.sqrt (Real.log (1 / δ) / B) * Real.sqrt W
  have hΔstar_nn : 0 ≤ Δstar := by dsimp only [Δstar]; positivity
  have hΔstar_le : Δstar ≤ R / 4 := by
    have hW_le : W ≤ (R ^ 2 / 8) * ∑ k : Fin K, cStar hJ c σ2 k := by
      dsimp only [W]
      calc ∑ k : Fin K, w k ≤ ∑ k : Fin K, (R ^ 2 / 8) * cStar hJ c σ2 k :=
            Finset.sum_le_sum fun k _ => wVec_le_mul_Rsq_div_eight hJ hc hσ8 k
        _ = (R ^ 2 / 8) * ∑ k : Fin K, cStar hJ c σ2 k := (Finset.mul_sum _ _ _).symm
    have hΔ2 : Δstar ^ 2 ≤ (R / 4) ^ 2 := by
      dsimp only [Δstar]
      rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hlog_pos.le hBpos.le), Real.sq_sqrt hW_pos.le]
      have h1 : Real.log (1 / δ) * W ≤ (R ^ 2 / (8 * 520)) * B := by
        have h2 := mul_le_mul_of_nonneg_left hW_le hlog_pos.le
        have h3 : Real.log (1 / δ) * ∑ k : Fin K, cStar hJ c σ2 k ≤ B / 520 := by linarith only [hB_sum]
        have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ R ^ 2 / 8)
        linarith only [h2, h4]
      have h5 : Real.log (1 / δ) / B * W ≤ R ^ 2 / (8 * 520) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hBpos]; linarith only [h1]
      nlinarith only [h5, sq_nonneg R]
    nlinarith only [hΔ2, hΔstar_nn, hR]
  have hshift : ∀ j : Fin J, ∃ (ν : Measure ℝ) (lr_j : ℝ → ℝ) (C_j : ℝ),
      IsProbabilityMeasure ν ∧ (∀ᵐ x ∂ν, x ∈ Set.Icc 0 R) ∧
      (∫ x, x ∂ν = R / 2 + Δstar) ∧ (∫ x, (x - (R / 2 + Δstar)) ^ 2 ∂ν = σ2 kstar j) ∧
      Measurable lr_j ∧ (∀ x, |lr_j x| ≤ C_j) ∧
      (baseLaw3 R (σ2 kstar j)).withDensity (fun x => ENNReal.ofReal (Real.exp (-lr_j x))) ≤ ν ∧
      ∫ x, lr_j x ∂(baseLaw3 R (σ2 kstar j)) ≤ 3 * Δstar ^ 2 / σ2 kstar j :=
    fun j => exists_shiftLaw hR (hσ kstar j) (hσ8 kstar j) hΔstar_nn hΔstar_le
  choose ν1 lr1 C1 hν1_prob hν1_supp hν1_mean hν1_var hlr1_meas hlr1_bd hν1_dens hν1_kl using hshift
  let P1 : ModelInstance σ2 R :=
    { law := fun k j => if k = kstar then ν1 j else baseLaw3 R (σ2 k j)
      isProb := fun k j => by
        by_cases hk : k = kstar
        · rw [if_pos hk]; exact hν1_prob j
        · rw [if_neg hk]; exact (baseLaw3_props hR (hσ k j) (hσ8 k j)).1
      support_Icc := fun k j => by
        by_cases hk : k = kstar
        · rw [if_pos hk]; exact hν1_supp j
        · rw [if_neg hk]; exact (baseLaw3_props hR (hσ k j) (hσ8 k j)).2.1
      mean := fun k => if k = kstar then R / 2 + Δstar else R / 2
      mean_eq := fun k j => by
        by_cases hk : k = kstar
        · rw [if_pos hk, if_pos hk]; exact hν1_mean j
        · rw [if_neg hk, if_neg hk]; exact (baseLaw3_props hR (hσ k j) (hσ8 k j)).2.2.1
      var_eq := fun k j => by
        by_cases hk : k = kstar
        · subst hk; simp only [↓reduceIte]; exact hν1_var j
        · simp only [hk, ↓reduceIte]; exact (baseLaw3_props hR (hσ k j) (hσ8 k j)).2.2.2 }
  let lr : Fin K → Fin J → ℝ → ℝ := fun k j y => if k = kstar then lr1 j y else 0
  let klb : Fin K → Fin J → ℝ := fun k j => if k = kstar then 3 * Δstar ^ 2 / σ2 kstar j else 0
  have hlr_meas : ∀ k j, Measurable (lr k j) := fun k j => by
    dsimp only [lr]; split_ifs; exact hlr1_meas j; exact measurable_const
  let Cmax : ℝ := ∑ j : Fin J, max (C1 j) 0
  have hlr_bd : ∀ k j y, |lr k j y| ≤ Cmax := fun k j y => by
    dsimp only [lr]; split_ifs
    · exact le_trans (hlr1_bd j y) (le_trans (le_max_left _ _)
        (Finset.single_le_sum (f := fun j' => max (C1 j') 0) (fun _ _ => le_max_right _ _) (Finset.mem_univ j)))
    · rw [abs_zero]; exact Finset.sum_nonneg fun _ _ => le_max_right _ _
  have hdens : ∀ k j, (P0.law k j).withDensity (fun y => ENNReal.ofReal (Real.exp (-lr k j y))) ≤ P1.law k j :=
    fun k j => by
      by_cases hk : k = kstar
      · subst hk; simp only [P0, P1, lr, ↓reduceIte]; exact hν1_dens j
      · simp [P0, P1, lr, hk]
  have hkl : ∀ k j, ∫ y, lr k j y ∂(P0.law k j) ≤ klb k j := fun k j => by
    by_cases hk : k = kstar
    · subst hk; simp only [P0, lr, klb, ↓reduceIte]; exact hν1_kl j
    · simp [P0, lr, klb, hk]
  have hnorm_diff : lpNorm p (P1.mean - P0.mean) = Δstar := by
    cases p with
    | finite q hq1 =>
      have hqpos : 0 < q := by linarith only [hq1]
      dsimp only [lpNorm, lpNormOn]
      have hsum_single : ∑ k : Fin K, |(P1.mean - P0.mean) k| ^ q = Δstar ^ q := by
        rw [Finset.sum_eq_single kstar (fun k _ hk => by simp [P1, P0, hk, Real.zero_rpow hqpos.ne'])
          (fun h => absurd (Finset.mem_univ kstar) h)]
        simp [P1, P0, abs_of_nonneg hΔstar_nn]
      rw [hsum_single, ← rpow_mul hΔstar_nn, mul_one_div_cancel hqpos.ne', rpow_one]
    | infty =>
      dsimp only [lpNorm, lpNormOn]
      have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
      rw [dif_pos hne]
      apply le_antisymm
      · refine Finset.sup'_le hne _ fun k _ => ?_
        by_cases hk : k = kstar
        · simp [P1, P0, hk, abs_of_nonneg hΔstar_nn]
        · simp [P1, P0, hk, hΔstar_nn]
      · have hle := Finset.le_sup' (f := fun k => |(P1.mean - P0.mean) k|) (Finset.mem_univ kstar)
        simpa [P1, P0, abs_of_nonneg hΔstar_nn] using hle
  have hr_lt : r < lpNorm p (P1.mean - P0.mean) / 2 := by
    rw [hnorm_diff]
    rw [hp_C] at hr
    dsimp only [Δstar, W] at hr ⊢
    linarith only [hr]
  have hdiv_le : ∑ k : Fin K, ∑ j : Fin J, (∫ z, queryCount A k j z ∂(trajLaw P0 A)) * klb k j ≤
      (1 / 3) * Real.log (1 / δ) := by
    have hsingle : ∑ k : Fin K, ∑ j : Fin J, (∫ z, queryCount A k j z ∂(trajLaw P0 A)) * klb k j =
        ∑ j : Fin J, (∫ z, queryCount A kstar j z ∂(trajLaw P0 A)) * (3 * Δstar ^ 2 / σ2 kstar j) := by
      rw [Finset.sum_eq_single kstar (fun k _ hk => by simp [klb, hk])
        (fun h => absurd (Finset.mem_univ kstar) h)]
      simp [klb]
    rw [hsingle]
    have hterm : ∀ j, (∫ z, queryCount A kstar j z ∂(trajLaw P0 A)) * (3 * Δstar ^ 2 / σ2 kstar j) ≤
        (c j * ∫ z, queryCount A kstar j z ∂(trajLaw P0 A)) * (3 * Δstar ^ 2 / w kstar) := fun j => by
      have hN_nn : 0 ≤ ∫ z, queryCount A kstar j z ∂(trajLaw P0 A) :=
        integral_nonneg (queryCount_nonneg A kstar j)
      calc (∫ z, queryCount A kstar j z ∂(trajLaw P0 A)) * (3 * Δstar ^ 2 / σ2 kstar j)
          = (c j * ∫ z, queryCount A kstar j z ∂(trajLaw P0 A)) * (3 * Δstar ^ 2 / (c j * σ2 kstar j)) := by
            have hcj : c j ≠ 0 := (hc j).ne'; field_simp
        _ ≤ (c j * ∫ z, queryCount A kstar j z ∂(trajLaw P0 A)) * (3 * Δstar ^ 2 / w kstar) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (hw_pos kstar)
              (wVec_le_mul hJ c σ2 kstar j)) (mul_nonneg (hc j).le hN_nn)
    calc ∑ j : Fin J, (∫ z, queryCount A kstar j z ∂(trajLaw P0 A)) * (3 * Δstar ^ 2 / σ2 kstar j)
        ≤ ∑ j : Fin J, (c j * ∫ z, queryCount A kstar j z ∂(trajLaw P0 A)) * (3 * Δstar ^ 2 / w kstar) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = (b0 kstar / w kstar) * (3 * Δstar ^ 2) := by rw [← Finset.sum_mul]; dsimp only [b0]; ring
      _ ≤ (B / W) * (3 * Δstar ^ 2) := mul_le_mul_of_nonneg_right hkstar (by positivity)
      _ = 0.27 * Real.log (1 / δ) := by
          dsimp only [Δstar]
          rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hlog_pos.le hBpos.le), Real.sq_sqrt hW_pos.le]
          have hB_ne : B ≠ 0 := hBpos.ne'
          have hW_ne : W ≠ 0 := hW_pos.ne'
          field_simp; ring
      _ ≤ (1 / 3) * Real.log (1 / δ) := by linarith only [hlog_pos]
  exact two_point_conf_contradiction hJ hδ0 hδ4 p A P0 P1 lr hlr_meas hlr_bd hdens klb hkl hr_lt hdiv_le

theorem lower_bound_conf {K J : ℕ} (hK : 0 < K) (hJ : 0 < J)
    {R B δ : ℝ} (hR : 0 < R) (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    {c : Fin J → ℝ} (hc : ∀ j, 0 < c j)
    {σ2 : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ2 k j) (hσ8 : ∀ k j, σ2 k j ≤ R ^ 2 / 8)
    (p : LpParam) (perm : Equiv.Perm (Fin K))
    (hB : LargeBudget hJ p δ B c σ2 perm) :
    0.15 * Real.sqrt (Real.log (1 / δ) / B) * C_func p (wVec hJ c σ2) ≤
      Q_minimax hJ R B c σ2 p δ := by
  cases p with
  | finite q hq1 =>
    by_cases hq2 : q ≤ 2
    · exact lower_bound_conf_le2 hK hJ hR hδ0 hδ4 hq1 hq2 hc hσ hσ8 perm hB
    · exact lower_bound_conf_gt2_or_infty hK hJ hR hδ0 hδ4 hc hσ hσ8 (.finite q hq1) perm hB
        (by dsimp only [C_func]; rw [if_neg hq2])
  | infty =>
    exact lower_bound_conf_gt2_or_infty hK hJ hR hδ0 hδ4 hc hσ hσ8 .infty perm hB rfl

-- Section 2: Proposition L5 (Adaptive Expectation Lower Bound for 1 <= p <= 6)

-- Coordinatewise Pinsker lower bound for hypercube prior
lemma coord_error_pinsker {K J : ℕ} (hJ : 0 < J) {B R : ℝ}
    {c : Fin J → ℝ} (hc : ∀ j, 0 < c j)
    {σ2 : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ2 k j) (hσ8 : ∀ k j, σ2 k j ≤ R ^ 2 / 8)
    {Δ : Fin K → ℝ} (hΔ0 : ∀ k, 0 ≤ Δ k) (hΔR : ∀ k, Δ k ≤ R / Real.sqrt 2)
    (hR : 0 < R) (A : AdaptiveAlg K J B c hJ) (k : Fin K) :
    let μ_bar := avgTrajLaw hR hσ hσ8 hΔ0 hΔR A
    let b_bar := ∑ j : Fin J, c j * ∫ z, queryCount A k j z ∂μ_bar
    let ek := ((2 : ℝ) ^ K)⁻¹ * ∑ θ : Fin K → Bool,
      (trajLaw (symModel hR hσ hσ8 hΔ0 hΔR θ) A).real
        {z | Δ k / 2 ≤ |A.est z k - (symModel hR hσ hσ8 hΔ0 hΔR θ).mean k|}
    (1 / 2 : ℝ) * (1 - Real.sqrt (b_bar * (Δ k) ^ 2 / (4 * wVec hJ c σ2 k))) ≤ ek := by
  intro μ_bar b_bar ek
  haveI : IsProbabilityMeasure μ_bar := avgTrajLaw_isProb hR hσ hσ8 hΔ0 hΔR A
  let flip : Equiv.Perm (Fin K → Bool) :=
    { toFun := fun θ => Function.update θ k (!θ k)
      invFun := fun θ => Function.update θ k (!θ k)
      left_inv := fun θ => by ext r; by_cases hr : r = k <;> simp [hr]
      right_inv := fun θ => by ext r; by_cases hr : r = k <;> simp [hr] }
  -- Step 1: For each θ, bound err(θ) + err(flip θ) >= 1 - sqrt((1/2) * KL_k(θ))
  have hpair : ∀ θ : Fin K → Bool,
      1 - Real.sqrt ((1 / 2) * ∑ j : Fin J,
        (∫ z, queryCount A k j z ∂(trajLaw (symModel hR hσ hσ8 hΔ0 hΔR θ) A)) *
          ((Δ k) ^ 2 / (2 * σ2 k j))) ≤
      (trajLaw (symModel hR hσ hσ8 hΔ0 hΔR θ) A).real
        {z | Δ k / 2 ≤ |A.est z k - (symModel hR hσ hσ8 hΔ0 hΔR θ).mean k|} +
      (trajLaw (symModel hR hσ hσ8 hΔ0 hΔR (flip θ)) A).real
        {z | Δ k / 2 ≤ |A.est z k - (symModel hR hσ hσ8 hΔ0 hΔR (flip θ)).mean k|} := by
    intro θ
    set P0 := symModel hR hσ hσ8 hΔ0 hΔR θ
    set P1 := symModel hR hσ hσ8 hΔ0 hΔR (flip θ)
    let E : Set (A.Ω × (Fin (Tmax hJ B c) → ℝ)) := {z | |A.est z k - P0.mean k| < Δ k / 2}
    have hE_meas : MeasurableSet E :=
      measurableSet_lt (continuous_abs.measurable.comp
        (((measurable_pi_apply k).comp A.est_measurable).sub measurable_const)) measurable_const
    have hEc : Eᶜ = {z | Δ k / 2 ≤ |A.est z k - P0.mean k|} := by ext z; simp [E, not_lt]
    have hsub1 : E ⊆ {z | Δ k / 2 ≤ |A.est z k - P1.mean k|} := by
      intro z hz
      simp only [E, Set.mem_setOf_eq] at hz ⊢
      have hsep : |P0.mean k - P1.mean k| = Δ k := by
        simp only [P0, P1, symModel, flip, Equiv.coe_fn_mk, Function.update_self]
        cases θ k with
        | true =>
          simp only [rsign, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
          rw [show R / 2 + 1 * (Δ k / 2) - (R / 2 + -1 * (Δ k / 2)) = Δ k by ring, abs_of_nonneg (hΔ0 k)]
        | false =>
          simp only [rsign, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
          rw [show R / 2 + -1 * (Δ k / 2) - (R / 2 + 1 * (Δ k / 2)) = -Δ k by ring, abs_neg, abs_of_nonneg (hΔ0 k)]
      have htri : |P0.mean k - P1.mean k| ≤ |A.est z k - P0.mean k| + |A.est z k - P1.mean k| := by
        calc |P0.mean k - P1.mean k| = |(P0.mean k - A.est z k) + (A.est z k - P1.mean k)| := by ring_nf
          _ ≤ |P0.mean k - A.est z k| + |A.est z k - P1.mean k| := abs_add_le _ _
          _ = |A.est z k - P0.mean k| + |A.est z k - P1.mean k| := by rw [abs_sub_comm]
      linarith
    have hp0_c : (trajLaw P0 A).real {z | Δ k / 2 ≤ |A.est z k - P0.mean k|} =
        1 - (trajLaw P0 A).real E := by
      rw [← hEc, prob_real_compl hE_meas]
    have hp1_ge : (trajLaw P1 A).real E ≤ (trajLaw P1 A).real {z | Δ k / 2 ≤ |A.est z k - P1.mean k|} :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub1)
    let lr : Fin K → Fin J → ℝ → ℝ := fun k' j y =>
      if k' = k then rsign (θ k) * symEll (σ2 k j) (Δ k) * symXi R (σ2 k j) (Δ k) y else 0
    let klb : Fin K → Fin J → ℝ := fun k' j =>
      if k' = k then (Δ k) ^ 2 / (2 * σ2 k j) else 0
    have hlr_meas : ∀ k' j, Measurable (lr k' j) := fun k' j => by
      dsimp only [lr]; split_ifs
      · exact measurable_const.mul (measurable_symXi R (σ2 k j) (Δ k))
      · exact measurable_const
    let C_lr : ℝ := ∑ j : Fin J, |symEll (σ2 k j) (Δ k)|
    have hlr_bd : ∀ k' j y, |lr k' j y| ≤ C_lr := fun k' j y => by
      dsimp only [lr]; split_ifs
      · rw [abs_mul, abs_mul]
        have hr : |rsign (θ k)| = 1 := by cases θ k <;> norm_num [rsign]
        have hx : |symXi R (σ2 k j) (Δ k) y| = 1 := by unfold symXi; split_ifs <;> norm_num
        rw [hr, hx, one_mul, mul_one]
        exact Finset.single_le_sum (f := fun j' => |symEll (σ2 k j') (Δ k)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      · rw [abs_zero]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hdens : ∀ k' j, (P0.law k' j).withDensity (fun y => ENNReal.ofReal (Real.exp (-lr k' j y))) ≤
        P1.law k' j := fun k' j => by
      by_cases hk : k' = k
      · subst k'
        simp only [P0, P1, symModel, flip, Equiv.coe_fn_mk, Function.update_self, lr, ↓reduceIte]
        exact le_of_eq (symBernLaw_flip_eq_withDensity (hσ k j) (hΔ0 k) (θ k)).symm
      · simp [P0, P1, symModel, flip, lr, hk]
    have hkl : ∀ k' j, ∫ y, lr k' j y ∂(P0.law k' j) ≤ klb k' j := fun k' j => by
      by_cases hk : k' = k
      · subst k'
        simp only [P0, symModel, lr, klb, ↓reduceIte]
        rw [(symBernLaw_xi_stats (R := R) (hσ k j) (hΔ0 k) (θ k)).1]
        exact (symL1_moments (hσ k j) (hΔ0 k)).2.2.1
      · simp [lr, klb, hk]
    let stepLR : QueryAction K J → ℝ → ℝ := fun q y =>
      match q with
      | .stop => 0
      | .ask k' j => lr k' j y
    let Λ : A.Ω × (Fin (Tmax hJ B c) → ℝ) → ℝ := cumStep A stepLR (Tmax hJ B c) le_rfl
    have hstep_meas : ∀ q, Measurable (stepLR q) := fun q => by
      cases q with
      | stop => exact measurable_const
      | ask k' j => exact hlr_meas k' j
    have hstep_bd : ∀ q y, |stepLR q y| ≤ max C_lr 0 := fun q y => by
      cases q with
      | stop => simp [stepLR]
      | ask k' j => exact le_trans (hlr_bd k' j y) (le_max_left _ _)
    have hΛ_meas : Measurable Λ := measurable_cumStep A hstep_meas (Tmax hJ B c) le_rfl
    have hΛ_bd : ∀ z, |Λ z| ≤ (Tmax hJ B c : ℝ) * max C_lr 0 := fun z => by
      dsimp only [Λ, cumStep]
      exact (abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun _ _ => hstep_bd _ _).trans (by simp))
    have htraj_dens : (trajLaw P0 A).withDensity (fun z => ENNReal.ofReal (Real.exp (-Λ z))) ≤
        trajLaw P1 A := by
      have hraw := prefixLawOf_withDensity_le P0.law P1.law A
        (fun q y => Real.exp (-stepLR q y))
        (fun q => Real.continuous_exp.measurable.comp (hstep_meas q).neg)
        (fun _ _ => (Real.exp_pos _).le)
        (fun q => by
          cases q with
          | stop => simp [oracleKernelOf, stepLR]
          | ask k' j => exact hdens k' j)
        (Tmax hJ B c) le_rfl
      rw [trajLaw_eq_trajLawOf, trajLaw_eq_trajLawOf]
      convert hraw using 2
      ext z; congr 1
      dsimp only [Λ, cumStep]
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
    have hpinsk := pinsker_of_withDensity_le hΛ_meas hΛ_bd htraj_dens hE_meas
    have hdiv := expect_cumLR_le P0 A lr hlr_meas hlr_bd klb hkl
    change ∫ z, Λ z ∂(trajLaw P0 A) ≤ _ at hdiv
    have hsingle : ∑ k' : Fin K, ∑ j : Fin J, (∫ z, queryCount A k' j z ∂(trajLaw P0 A)) * klb k' j =
        ∑ j : Fin J, (∫ z, queryCount A k j z ∂(trajLaw P0 A)) * ((Δ k) ^ 2 / (2 * σ2 k j)) := by
      rw [Finset.sum_eq_single k (fun k' _ hk => by simp [klb, hk])
        (fun h => absurd (Finset.mem_univ k) h)]
      simp [klb]
    rw [hsingle] at hdiv
    have hdiff_sq : ((trajLaw P0 A).real E - (trajLaw P1 A).real E) ^ 2 ≤
        (1 / 2) * ∑ j : Fin J, (∫ z, queryCount A k j z ∂(trajLaw P0 A)) * ((Δ k) ^ 2 / (2 * σ2 k j)) := by
      linarith only [hpinsk, hdiv]
    have hdiff_le : (trajLaw P0 A).real E - (trajLaw P1 A).real E ≤
        Real.sqrt ((1 / 2) * ∑ j : Fin J, (∫ z, queryCount A k j z ∂(trajLaw P0 A)) * ((Δ k) ^ 2 / (2 * σ2 k j))) :=
      le_trans (le_abs_self _) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hdiff_sq)
    linarith only [hp0_c, hp1_ge, hdiff_le]
  -- Step 2: Average over θ and apply sum_mul_sqrt_le_sqrt_sum
  have hflip_sum : ∑ θ : Fin K → Bool,
      (trajLaw (symModel hR hσ hσ8 hΔ0 hΔR (flip θ)) A).real
        {z | Δ k / 2 ≤ |A.est z k - (symModel hR hσ hσ8 hΔ0 hΔR (flip θ)).mean k|} =
      ∑ θ : Fin K → Bool,
      (trajLaw (symModel hR hσ hσ8 hΔ0 hΔR θ) A).real
        {z | Δ k / 2 ≤ |A.est z k - (symModel hR hσ hσ8 hΔ0 hΔR θ).mean k|} :=
    Fintype.sum_equiv flip _ _ fun _ => rfl
  have hsum_pair := Finset.sum_le_sum fun θ (_ : θ ∈ Finset.univ) => hpair θ
  rw [Finset.sum_add_distrib, hflip_sum, Finset.sum_sub_distrib] at hsum_pair
  have hmul_pair := mul_le_mul_of_nonneg_left hsum_pair (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ K)⁻¹)
  have hcard1 : ((2 : ℝ) ^ K)⁻¹ * ∑ _θ : Fin K → Bool, (1 : ℝ) = 1 := by
    simp [Finset.sum_const, Fintype.card_pi, Fintype.card_bool, inv_mul_cancel₀]
  have havg_N : ∀ j, ∫ z, queryCount A k j z ∂μ_bar =
      ((2 : ℝ) ^ K)⁻¹ * ∑ θ : Fin K → Bool,
        ∫ z, queryCount A k j z ∂(trajLaw (symModel hR hσ hσ8 hΔ0 hΔR θ) A) := fun j =>
    (avg_integral_indep hR hσ hσ8 hΔ0 hΔR A (queryCount A k j) (measurable_queryCount A k j)
      (fun z => by rw [abs_of_nonneg (queryCount_nonneg A k j z)]; exact queryCount_le_Tmax A k j z)).symm
  have hsqrt_avg : ((2 : ℝ) ^ K)⁻¹ * ∑ θ : Fin K → Bool,
      Real.sqrt ((1 / 2) * ∑ j : Fin J,
        (∫ z, queryCount A k j z ∂(trajLaw (symModel hR hσ hσ8 hΔ0 hΔR θ) A)) *
          ((Δ k) ^ 2 / (2 * σ2 k j))) ≤
      Real.sqrt (b_bar * (Δ k) ^ 2 / (4 * wVec hJ c σ2 k)) := by
    rw [Finset.mul_sum]
    have hβ1 : ∑ _θ : Fin K → Bool, ((2 : ℝ) ^ K)⁻¹ = 1 := by
      simp [Finset.sum_const, Fintype.card_pi, Fintype.card_bool, mul_inv_cancel₀]
    have hu_nn : ∀ θ ∈ (Finset.univ : Finset (Fin K → Bool)),
        0 ≤ (1 / 2) * ∑ j : Fin J,
          (∫ z, queryCount A k j z ∂(trajLaw (symModel hR hσ hσ8 hΔ0 hΔR θ) A)) *
            ((Δ k) ^ 2 / (2 * σ2 k j)) := fun θ _ =>
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ =>
        mul_nonneg (integral_nonneg (queryCount_nonneg A k j)) (div_nonneg (sq_nonneg _) (by linarith [hσ k j])))
    have hcs := sum_mul_sqrt_le_sqrt_sum Finset.univ (β := fun _ : Fin K → Bool => ((2 : ℝ) ^ K)⁻¹)
      (fun _ _ => by positivity) hβ1 hu_nn
    refine le_trans hcs (Real.sqrt_le_sqrt ?_)
    rw [← Finset.mul_sum, ← Finset.mul_sum, mul_left_comm, Finset.sum_comm, Finset.mul_sum]
    have hrew : ∑ j : Fin J, ((2 : ℝ) ^ K)⁻¹ * ∑ θ : Fin K → Bool,
        (∫ z, queryCount A k j z ∂(trajLaw (symModel hR hσ hσ8 hΔ0 hΔR θ) A)) *
          ((Δ k) ^ 2 / (2 * σ2 k j)) =
        ∑ j : Fin J, (∫ z, queryCount A k j z ∂μ_bar) * ((Δ k) ^ 2 / (2 * σ2 k j)) := by
      refine Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, ← mul_assoc, havg_N j]
    rw [hrew]
    have hterm : ∀ j, (∫ z, queryCount A k j z ∂μ_bar) * ((Δ k) ^ 2 / (2 * σ2 k j)) ≤
        (c j * ∫ z, queryCount A k j z ∂μ_bar) * ((Δ k) ^ 2 / (2 * wVec hJ c σ2 k)) := fun j => by
      have hN_nn : 0 ≤ ∫ z, queryCount A k j z ∂μ_bar := integral_nonneg (queryCount_nonneg A k j)
      calc (∫ z, queryCount A k j z ∂μ_bar) * ((Δ k) ^ 2 / (2 * σ2 k j))
          = (c j * ∫ z, queryCount A k j z ∂μ_bar) * ((Δ k) ^ 2 / (2 * (c j * σ2 k j))) := by
            have hcj : c j ≠ 0 := (hc j).ne'; field_simp
        _ ≤ (c j * ∫ z, queryCount A k j z ∂μ_bar) * ((Δ k) ^ 2 / (2 * wVec hJ c σ2 k)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg _)
              (by linarith [wVec_pos hJ hc hσ k]) (by linarith [wVec_le_mul hJ c σ2 k j]))
              (mul_nonneg (hc j).le hN_nn)
    calc (1 / 2) * ∑ j : Fin J, (∫ z, queryCount A k j z ∂μ_bar) * ((Δ k) ^ 2 / (2 * σ2 k j))
        ≤ (1 / 2) * ∑ j : Fin J, (c j * ∫ z, queryCount A k j z ∂μ_bar) * ((Δ k) ^ 2 / (2 * wVec hJ c σ2 k)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hterm j) (by norm_num)
      _ = b_bar * (Δ k) ^ 2 / (4 * wVec hJ c σ2 k) := by rw [← Finset.sum_mul]; dsimp only [b_bar]; ring
  rw [mul_sub, hcard1, mul_add] at hmul_pair
  dsimp only [ek]
  linarith

lemma le6_norm_from_Y {q B S SG DG E Y nm : ℝ}
    (hq1 : 1 ≤ q) (hBpos : 0 < B) (hS_pos : 0 < S) (hSG_gt : S / 2 < SG)
    (hDG_eq : DG = ((1 / (4 * Real.sqrt B)) * Real.sqrt S) ^ q * SG)
    (hE_le : E ≤ Real.sqrt 6 * S ^ ((q + 2) / (2 * q)))
    (hz : (1 / 16) * DG < Y)
    (hY_le_norm : (1 / 2) * Y ^ (1 / q) ≤ nm) :
    (1 / (256 * Real.sqrt 6)) * (E / Real.sqrt B) < nm := by
  have hqpos : 0 < q := by linarith only [hq1]
  have hSG_pos : 0 < SG := by linarith only [hS_pos, hSG_gt]
  have hDG_pos : 0 < DG := by rw [hDG_eq]; positivity
  have hDG_low : (1 / 256) * (S ^ ((q + 2) / (2 * q)) / Real.sqrt B) ≤
      (1 / 2) * ((1 / 16) * DG) ^ (1 / q) := by
    have hpow_32 : (1 / 32 : ℝ) ≤ (1 / 32 : ℝ) ^ (1 / q) := by
      have h1 : (1 / q : ℝ) ≤ 1 := by rw [div_le_one hqpos]; exact hq1
      calc (1 / 32 : ℝ) = (1 / 32 : ℝ) ^ (1 : ℝ) := (rpow_one _).symm
        _ ≤ (1 / 32 : ℝ) ^ (1 / q) := rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h1
    have hDG_gt : ((1 / (4 * Real.sqrt B)) * Real.sqrt S) ^ q * (S / 2) ≤ DG := by
      rw [hDG_eq]
      exact mul_le_mul_of_nonneg_left hSG_gt.le (by positivity)
    have h16DG : ((1 / (4 * Real.sqrt B)) * Real.sqrt S) ^ q * ((1 / 32) * S) ≤ (1 / 16) * DG := by
      calc _ = (1 / 16) * (((1 / (4 * Real.sqrt B)) * Real.sqrt S) ^ q * (S / 2)) := by ring
        _ ≤ (1 / 16) * DG := mul_le_mul_of_nonneg_left hDG_gt (by norm_num)
    have hpow_eq : (((1 / (4 * Real.sqrt B)) * Real.sqrt S) ^ q * ((1 / 32) * S)) ^ (1 / q) =
        (1 / 4) * (1 / 32 : ℝ) ^ (1 / q) * (S ^ ((q + 2) / (2 * q)) / Real.sqrt B) := by
      rw [mul_rpow (by positivity) (by positivity), mul_rpow (by norm_num) hS_pos.le,
        ← rpow_mul (by positivity), mul_one_div_cancel hqpos.ne', rpow_one, Real.sqrt_eq_rpow S]
      have hSexp : S ^ (1 / (2 : ℝ)) * S ^ (1 / q) = S ^ ((q + 2) / (2 * q)) := by
        rw [← rpow_add hS_pos]; congr 1; field_simp
      calc 1 / (4 * Real.sqrt B) * S ^ (1 / (2 : ℝ)) * ((1 / 32 : ℝ) ^ (1 / q) * S ^ (1 / q))
          = (1 / 4) * (1 / 32 : ℝ) ^ (1 / q) * ((S ^ (1 / (2 : ℝ)) * S ^ (1 / q)) / Real.sqrt B) := by ring
        _ = (1 / 4) * (1 / 32 : ℝ) ^ (1 / q) * (S ^ ((q + 2) / (2 * q)) / Real.sqrt B) := by rw [hSexp]
    calc (1 / 256) * (S ^ ((q + 2) / (2 * q)) / Real.sqrt B)
        = (1 / 2) * ((1 / 4) * (1 / 32) * (S ^ ((q + 2) / (2 * q)) / Real.sqrt B)) := by ring
      _ ≤ (1 / 2) * ((1 / 4) * (1 / 32 : ℝ) ^ (1 / q) * (S ^ ((q + 2) / (2 * q)) / Real.sqrt B)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_32 (by norm_num))
            (by positivity)) (by norm_num)
      _ = (1 / 2) * (((1 / (4 * Real.sqrt B)) * Real.sqrt S) ^ q * ((1 / 32) * S)) ^ (1 / q) := by rw [hpow_eq]
      _ ≤ (1 / 2) * ((1 / 16) * DG) ^ (1 / q) :=
          mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) h16DG (by positivity)) (by norm_num)
  have hY_gt : (1 / 2) * ((1 / 16) * DG) ^ (1 / q) < (1 / 2) * Y ^ (1 / q) :=
    mul_lt_mul_of_pos_left (rpow_lt_rpow (by positivity) hz (one_div_pos.mpr hqpos)) (by norm_num)
  have hE_final : (1 / (256 * Real.sqrt 6)) * (E / Real.sqrt B) ≤
      (1 / 256) * (S ^ ((q + 2) / (2 * q)) / Real.sqrt B) := by
    have h1 := div_le_div_of_nonneg_right hE_le (Real.sqrt_nonneg B)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / (256 * Real.sqrt 6))
    have hsq6_ne : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h3 : (1 / (256 * Real.sqrt 6)) * (Real.sqrt 6 * S ^ ((q + 2) / (2 * q)) / Real.sqrt B) =
        (1 / 256) * (S ^ ((q + 2) / (2 * q)) / Real.sqrt B) := by field_simp
    linarith only [h2, h3]
  linarith only [hE_final, hDG_low, hY_gt, hY_le_norm]

theorem lower_bound_exp_le6 {K J : ℕ} (hK : 0 < K) (hJ : 0 < J)
    {R B δ q : ℝ} (hR : 0 < R) (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hq1 : 1 ≤ q) (hq6 : q ≤ 6)
    {c : Fin J → ℝ} (hc : ∀ j, 0 < c j)
    {σ2 : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ2 k j) (hσ8 : ∀ k j, σ2 k j ≤ R ^ 2 / 8)
    (perm : Equiv.Perm (Fin K))
    (hB : LargeBudget hJ (.finite q hq1) δ B c σ2 perm) :
    (1 / (256 * Real.sqrt 6)) * (E_func (.finite q hq1) (wVec hJ c σ2) perm / Real.sqrt B) ≤
      Q_minimax hJ R B c σ2 (.finite q hq1) δ := by
  classical
  have hBpos : 0 < B := largeBudget_pos hK hJ hδ0 hδ4 hc σ2 (.finite q hq1) perm hB
  have hqpos : 0 < q := by linarith
  set w := wVec hJ c σ2
  have hw_pos : ∀ k, 0 < w k := fun k => wVec_pos hJ hc hσ k
  have hB_cStar := (largeBudget_sum_cStar_le hJ hδ0 hδ4 hc (.finite q hq1) perm hB).1
  set α := q / (q + 2)
  set S := ∑ k : Fin K, (w k) ^ α
  have hS_pos : 0 < S := Finset.sum_pos (fun k _ => rpow_pos_of_pos (hw_pos k) _) ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  let Δtilde : Fin K → ℝ := fun k => (1 / (4 * Real.sqrt B)) * (w k) ^ (1 / (q + 2)) * Real.sqrt S
  let G : Finset (Fin K) := Finset.univ.filter (fun k => Δtilde k ≤ R / Real.sqrt 2)
  let U : Finset (Fin K) := Finset.univ.filter (fun k => ¬ Δtilde k ≤ R / Real.sqrt 2)
  -- Safe-subset truncation: S_G > S / 2
  have hSU_lt : ∑ k ∈ U, (w k) ^ α < S / 2 := by
    have hterm : ∀ k ∈ U, (w k) ^ α ≤ (S / (64 * B)) * cStar hJ c σ2 k := fun k hk => by
      have hgt : R / Real.sqrt 2 < Δtilde k := not_le.mp (Finset.mem_filter.mp hk).2
      have hsq : R ^ 2 / 2 < (Δtilde k) ^ 2 := by
        have h1 := pow_lt_pow_left₀ hgt (div_nonneg hR.le (Real.sqrt_nonneg 2)) (by norm_num : 2 ≠ 0)
        rwa [div_pow, Real.sq_sqrt (by norm_num)] at h1
      have hΔ2_eq : (Δtilde k) ^ 2 = (1 / (16 * B)) * (w k) ^ (2 / (q + 2)) * S := by
        dsimp only [Δtilde]
        rw [mul_pow, mul_pow, div_pow, one_pow, mul_pow, Real.sq_sqrt hBpos.le, Real.sq_sqrt hS_pos.le,
          ← rpow_natCast ((w k) ^ (1 / (q + 2))) 2, ← rpow_mul (hw_pos k).le]
        push_cast
        rw [show (1 / (q + 2)) * (2 : ℝ) = 2 / (q + 2) by ring]
        ring
      rw [hΔ2_eq] at hsq
      have hmul := mul_lt_mul_of_pos_left hsq (rpow_pos_of_pos (hw_pos k) α)
      have hadd : (w k) ^ α * (w k) ^ (2 / (q + 2)) = w k := by
        rw [← rpow_add (hw_pos k), show α + 2 / (q + 2) = (1 : ℝ) by dsimp only [α]; field_simp, rpow_one]
      have hstep : (w k) ^ α * (R ^ 2 / 2) < (S / (16 * B)) * w k := by
        calc (w k) ^ α * (R ^ 2 / 2) < (w k) ^ α * ((1 / (16 * B)) * (w k) ^ (2 / (q + 2)) * S) := hmul
          _ = (S / (16 * B)) * ((w k) ^ α * (w k) ^ (2 / (q + 2))) := by ring
          _ = (S / (16 * B)) * w k := by rw [hadd]
      have hwk : w k ≤ (R ^ 2 / 8) * cStar hJ c σ2 k := wVec_le_mul_Rsq_div_eight hJ hc hσ8 k
      have hR2 : 0 < R ^ 2 / 2 := by positivity
      have hle1 : (w k) ^ α * (R ^ 2 / 2) ≤ (S / (16 * B)) * ((R ^ 2 / 8) * cStar hJ c σ2 k) :=
        le_trans hstep.le (mul_le_mul_of_nonneg_left hwk (by positivity))
      have hrew : (S / (16 * B)) * ((R ^ 2 / 8) * cStar hJ c σ2 k) =
          ((S / (64 * B)) * cStar hJ c σ2 k) * (R ^ 2 / 2) := by ring
      rw [hrew] at hle1
      exact le_of_mul_le_mul_right hle1 hR2
    calc ∑ k ∈ U, (w k) ^ α ≤ ∑ k ∈ U, (S / (64 * B)) * cStar hJ c σ2 k := Finset.sum_le_sum hterm
      _ = (S / (64 * B)) * ∑ k ∈ U, cStar hJ c σ2 k := (Finset.mul_sum _ _ _).symm
      _ ≤ (S / (64 * B)) * ∑ k : Fin K, cStar hJ c σ2 k :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ => (cStar_pos hJ hc σ2 _).le) (by positivity)
      _ ≤ (S / (64 * B)) * (B / 520) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = S / (64 * 520) := by field_simp
      _ < S / 2 := by linarith
  set SG := ∑ k ∈ G, (w k) ^ α
  have hSG_gt : S / 2 < SG := by
    have hpart : SG + ∑ k ∈ U, (w k) ^ α = S := by
      dsimp only [SG, S, G, U]
      exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => Δtilde k ≤ R / Real.sqrt 2) _
    linarith
  have hSG_pos : 0 < SG := by linarith
  let Δ : Fin K → ℝ := fun k => if k ∈ G then Δtilde k else 0
  have hΔ0 : ∀ k, 0 ≤ Δ k := fun k => by
    dsimp only [Δ, Δtilde]; split_ifs
    · exact mul_nonneg (mul_nonneg (by positivity) (rpow_nonneg (hw_pos k).le _)) (Real.sqrt_nonneg _)
    · exact le_rfl
  have hΔR : ∀ k, Δ k ≤ R / Real.sqrt 2 := fun k => by
    dsimp only [Δ]; split_ifs with hk
    · exact (Finset.mem_filter.mp hk).2
    · exact div_nonneg hR.le (Real.sqrt_nonneg 2)
  -- Compare E_func with S^((q+2)/(2q))
  have hE_le : E_func (.finite q hq1) w perm ≤ Real.sqrt 6 * S ^ ((q + 2) / (2 * q)) := by
    dsimp only [E_func]
    have hlam6 : ∀ i : Fin K, lam (.finite q hq1) i.1 ≤ 6 := fun i =>
      le_trans (min_le_left _ _) hq6
    have hα_nn : 0 ≤ α := div_nonneg hqpos.le (by linarith only [hqpos])
    have hsum : ∑ i : Fin K, (w (perm i) * lam (.finite q hq1) i.1) ^ α ≤ 6 ^ α * S := by
      have hS_perm : S = ∑ i : Fin K, (w (perm i)) ^ α := (Fintype.sum_equiv perm _ _ fun _ => rfl).symm
      rw [hS_perm, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_rpow (hw_pos _).le (le_trans zero_le_one (one_le_lam _ _)), mul_comm]
      exact mul_le_mul_of_nonneg_right (rpow_le_rpow (le_trans zero_le_one (one_le_lam _ _)) (hlam6 i) hα_nn)
        (rpow_nonneg (hw_pos _).le _)
    calc (∑ i : Fin K, (w (perm i) * lam (.finite q hq1) i.1) ^ α) ^ ((q + 2) / (2 * q))
        ≤ (6 ^ α * S) ^ ((q + 2) / (2 * q)) :=
          rpow_le_rpow (Finset.sum_nonneg fun _ _ => rpow_nonneg (mul_nonneg (hw_pos _).le
            (le_trans zero_le_one (one_le_lam _ _))) _) hsum (by positivity)
      _ = (6 ^ α) ^ ((q + 2) / (2 * q)) * S ^ ((q + 2) / (2 * q)) :=
          mul_rpow (by positivity) hS_pos.le
      _ = Real.sqrt 6 * S ^ ((q + 2) / (2 * q)) := by
          rw [← rpow_mul (by norm_num : (0 : ℝ) ≤ 6), Real.sqrt_eq_rpow]
          congr 2; dsimp only [α]; field_simp
  refine le_Q_minimax hJ hR hBpos.le hδ0.le fun r hr A => ?_
  set μ_bar := avgTrajLaw hR hσ hσ8 hΔ0 hΔR A
  haveI : IsProbabilityMeasure μ_bar := avgTrajLaw_isProb hR hσ hσ8 hΔ0 hΔR A
  let b_bar : Fin K → ℝ := fun k => ∑ j : Fin J, c j * ∫ z, queryCount A k j z ∂μ_bar
  have hb_sum : ∑ k : Fin K, b_bar k ≤ B := sum_expected_spend_le_B A μ_bar
  have hb_nn : ∀ k, 0 ≤ b_bar k := fun k =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hc j).le (integral_nonneg (queryCount_nonneg A k j))
  let β : Fin K → ℝ := fun k => (w k) ^ α / SG
  have hβ_nn : ∀ k ∈ G, 0 ≤ β k := fun k _ => div_nonneg (rpow_nonneg (hw_pos k).le _) hSG_pos.le
  have hβ_sum : ∑ k ∈ G, β k = 1 := by
    dsimp only [β]; rw [← Finset.sum_div]; exact div_self hSG_pos.ne'
  set DG := ∑ k ∈ G, (Δ k) ^ q
  have hΔq_eq : ∀ k ∈ G, (Δ k) ^ q = ((1 / (4 * Real.sqrt B)) * Real.sqrt S) ^ q * (w k) ^ α := fun k hk => by
    dsimp only [Δ]; rw [if_pos hk]; dsimp only [Δtilde]
    rw [show (1 / (4 * Real.sqrt B)) * (w k) ^ (1 / (q + 2)) * Real.sqrt S =
        ((1 / (4 * Real.sqrt B)) * Real.sqrt S) * (w k) ^ (1 / (q + 2)) by ring,
      mul_rpow (by positivity) (rpow_nonneg (hw_pos k).le _), ← rpow_mul (hw_pos k).le]
    congr 2; dsimp only [α]; ring
  have hDG_eq : DG = ((1 / (4 * Real.sqrt B)) * Real.sqrt S) ^ q * SG := by
    dsimp only [DG]
    rw [Finset.sum_congr rfl hΔq_eq, ← Finset.mul_sum]
  have hDG_pos : 0 < DG := by rw [hDG_eq]; positivity
  -- Average weighted coordinate error > 0.411
  let ek : Fin K → ℝ := fun k => ((2 : ℝ) ^ K)⁻¹ * ∑ θ : Fin K → Bool,
    (trajLaw (symModel hR hσ hσ8 hΔ0 hΔR θ) A).real
      {z | Δ k / 2 ≤ |A.est z k - (symModel hR hσ hσ8 hΔ0 hΔR θ).mean k|}
  have havg_err_gt : (0.411 : ℝ) < ∑ k ∈ G, β k * ek k := by
    have hstep1 : ∑ k ∈ G, β k * ((1 / 2) * (1 - Real.sqrt (b_bar k * (Δ k) ^ 2 / (4 * w k)))) ≤
        ∑ k ∈ G, β k * ek k :=
      Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
        (coord_error_pinsker hJ hc hσ hσ8 hΔ0 hΔR hR A k) (hβ_nn k hk)
    have hquad_sum : ∑ k ∈ G, β k * (b_bar k * (Δ k) ^ 2 / (4 * w k)) < 1 / 32 := by
      have hpt : ∀ k ∈ G, β k * (b_bar k * (Δ k) ^ 2 / (4 * w k)) = (S / (64 * B * SG)) * b_bar k := fun k hk => by
        dsimp only [β, Δ]; rw [if_pos hk]; dsimp only [Δtilde]
        rw [mul_pow, mul_pow, div_pow, one_pow, mul_pow, Real.sq_sqrt hBpos.le, Real.sq_sqrt hS_pos.le,
          ← rpow_natCast ((w k) ^ (1 / (q + 2))) 2, ← rpow_mul (hw_pos k).le]
        have hadd : (w k) ^ α * (w k) ^ (1 / (q + 2) * ((2 : ℕ) : ℝ)) = w k := by
          rw [← rpow_add (hw_pos k), show α + 1 / (q + 2) * ((2 : ℕ) : ℝ) = (1 : ℝ) by
            dsimp only [α]; push_cast; field_simp, rpow_one]
        have hwk_ne : w k ≠ 0 := (hw_pos k).ne'
        have hSG_ne : SG ≠ 0 := hSG_pos.ne'
        have hB_ne : B ≠ 0 := hBpos.ne'
        calc (w k) ^ α / SG * (b_bar k * (1 / (4 ^ 2 * B) * (w k) ^ (1 / (q + 2) * ((2 : ℕ) : ℝ)) * S) / (4 * w k))
            = (S / (64 * B * SG)) * b_bar k * (((w k) ^ α * (w k) ^ (1 / (q + 2) * ((2 : ℕ) : ℝ))) / w k) := by ring
          _ = (S / (64 * B * SG)) * b_bar k * (w k / w k) := by rw [hadd]
          _ = (S / (64 * B * SG)) * b_bar k := by rw [div_self hwk_ne, mul_one]
      rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
      calc (S / (64 * B * SG)) * ∑ k ∈ G, b_bar k
          ≤ (S / (64 * B * SG)) * ∑ k : Fin K, b_bar k :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun k _ _ => hb_nn k) (by positivity)
        _ ≤ (S / (64 * B * SG)) * B := mul_le_mul_of_nonneg_left hb_sum (by positivity)
        _ = S / (64 * SG) := by field_simp
        _ < 1 / 32 := by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hcs := sum_mul_sqrt_le_sqrt_sum G hβ_nn hβ_sum (u := fun k => b_bar k * (Δ k) ^ 2 / (4 * w k))
      (fun k _ => div_nonneg (mul_nonneg (hb_nn k) (sq_nonneg _)) (by linarith [hw_pos k]))
    have hsqrt_lt : Real.sqrt (1 / 32 : ℝ) < 0.178 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hrew : ∑ k ∈ G, β k * ((1 / 2) * (1 - Real.sqrt (b_bar k * (Δ k) ^ 2 / (4 * w k)))) =
        (1 / 2) * (1 - ∑ k ∈ G, β k * Real.sqrt (b_bar k * (Δ k) ^ 2 / (4 * w k))) := by
      have h1 : ∀ k ∈ G, β k * ((1 / 2) * (1 - Real.sqrt (b_bar k * (Δ k) ^ 2 / (4 * w k)))) =
          (1 / 2) * (β k - β k * Real.sqrt (b_bar k * (Δ k) ^ 2 / (4 * w k))) := fun k _ => by ring
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_sub_distrib, hβ_sum]
    rw [hrew] at hstep1
    have hsq_lt : Real.sqrt (∑ k ∈ G, β k * (b_bar k * (Δ k) ^ 2 / (4 * w k))) < 0.178 :=
      lt_trans (Real.sqrt_lt_sqrt (Finset.sum_nonneg fun k hk => mul_nonneg (hβ_nn k hk)
        (div_nonneg (mul_nonneg (hb_nn k) (sq_nonneg _)) (by linarith [hw_pos k]))) hquad_sum) hsqrt_lt
    linarith
  -- Reverse Markov on Y θ z = ∑_{k ∈ G} Δ_k^q 1_{|est_k - s_k| >= Δ_k/2} ∈ [0, DG]
  let Y : (Fin K → Bool) → (A.Ω × (Fin (Tmax hJ B c) → ℝ)) → ℝ := fun θ z =>
    ∑ k ∈ G, (Δ k) ^ q *
      (if Δ k / 2 ≤ |A.est z k - (symModel hR hσ hσ8 hΔ0 hΔR θ).mean k| then (1 : ℝ) else 0)
  have hY_meas : ∀ θ, Measurable (Y θ) := fun θ =>
    Finset.measurable_sum G fun k _ => measurable_const.mul
      (Measurable.ite (measurableSet_le measurable_const (continuous_abs.measurable.comp
        (((measurable_pi_apply k).comp A.est_measurable).sub measurable_const)))
        measurable_const measurable_const)
  have hY_le : ∀ θ z, Y θ z ≤ DG := fun θ z =>
    Finset.sum_le_sum fun k _ => by
      have hnn : 0 ≤ (Δ k) ^ q := rpow_nonneg (hΔ0 k) q
      split_ifs <;> linarith
  have hY_nn : ∀ θ z, 0 ≤ Y θ z := fun θ z =>
    Finset.sum_nonneg fun k _ => mul_nonneg (rpow_nonneg (hΔ0 k) q) (by split_ifs <;> norm_num)
  have hEY_eq : ((2 : ℝ) ^ K)⁻¹ * ∑ θ : Fin K → Bool,
      ∫ z, Y θ z ∂(trajLaw (symModel hR hσ hσ8 hΔ0 hΔR θ) A) = DG * ∑ k ∈ G, β k * ek k := by
    have hterm_int : ∀ θ, ∫ z, Y θ z ∂(trajLaw (symModel hR hσ hσ8 hΔ0 hΔR θ) A) =
        ∑ k ∈ G, (Δ k) ^ q * (trajLaw (symModel hR hσ hσ8 hΔ0 hΔR θ) A).real
          {z | Δ k / 2 ≤ |A.est z k - (symModel hR hσ hσ8 hΔ0 hΔR θ).mean k|} := fun θ => by
      dsimp only [Y]
      have hint_k : ∀ k ∈ G, Integrable (fun z : A.Ω × (Fin (Tmax hJ B c) → ℝ) =>
          (Δ k) ^ q * if Δ k / 2 ≤ |A.est z k - (symModel hR hσ hσ8 hΔ0 hΔR θ).mean k| then (1 : ℝ) else 0)
          (trajLaw (symModel hR hσ hσ8 hΔ0 hΔR θ) A) := fun k _ =>
        Integrable.of_bound (measurable_const.mul (Measurable.ite
          (measurableSet_le measurable_const (continuous_abs.measurable.comp
            (((measurable_pi_apply k).comp A.est_measurable).sub measurable_const)))
          measurable_const measurable_const)).aestronglyMeasurable ((Δ k) ^ q) (ae_of_all _ fun z => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (rpow_nonneg (hΔ0 k) q) (by split_ifs <;> norm_num))]
            split_ifs <;> linarith [rpow_nonneg (hΔ0 k) q])
      rw [integral_finset_sum G hint_k]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_const_mul]
      congr 1
      have hms : MeasurableSet {z : A.Ω × (Fin (Tmax hJ B c) → ℝ) |
          Δ k / 2 ≤ |A.est z k - (symModel hR hσ hσ8 hΔ0 hΔR θ).mean k|} :=
        measurableSet_le measurable_const (continuous_abs.measurable.comp
          (((measurable_pi_apply k).comp A.est_measurable).sub measurable_const))
      have hind : (fun z : A.Ω × (Fin (Tmax hJ B c) → ℝ) =>
          if Δ k / 2 ≤ |A.est z k - (symModel hR hσ hσ8 hΔ0 hΔR θ).mean k| then (1 : ℝ) else 0) =
          Set.indicator {z | Δ k / 2 ≤ |A.est z k - (symModel hR hσ hσ8 hΔ0 hΔR θ).mean k|} (fun _ => (1 : ℝ)) := by
        ext z; simp [Set.indicator]
      rw [hind, integral_indicator_const _ hms, smul_eq_mul, mul_one]
    simp_rw [hterm_int]
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← Finset.mul_sum]
    have hDGβ : DG * β k = (Δ k) ^ q := by
      rw [hDG_eq, hΔq_eq k hk]; dsimp only [β]
      field_simp
    dsimp only [ek]
    rw [← hDGβ]; ring
  have hrev_mark : ∀ θ, ∫ z, Y θ z ∂(trajLaw (symModel hR hσ hσ8 hΔ0 hΔR θ) A) ≤
      (1 / 16) * DG + DG * (trajLaw (symModel hR hσ hσ8 hΔ0 hΔR θ) A).real {z | (1 / 16) * DG < Y θ z} := by
    intro θ
    set μθ := trajLaw (symModel hR hσ hσ8 hΔ0 hΔR θ) A
    have hms : MeasurableSet {z | (1 / 16) * DG < Y θ z} := measurableSet_lt measurable_const (hY_meas θ)
    have hpt : ∀ z, Y θ z ≤ (1 / 16) * DG +
        DG * Set.indicator {z | (1 / 16) * DG < Y θ z} (fun _ => (1 : ℝ)) z := fun z => by
      by_cases hz : (1 / 16) * DG < Y θ z
      · have hz' : z ∈ {z | (1 / 16) * DG < Y θ z} := hz
        rw [Set.indicator_of_mem hz']; linarith only [hY_le θ z, hDG_pos]
      · have hz' : z ∉ {z | (1 / 16) * DG < Y θ z} := hz
        rw [Set.indicator_of_notMem hz', mul_zero, add_zero]; exact not_lt.mp hz
    have hint1 : Integrable (Y θ) μθ :=
      Integrable.of_bound (hY_meas θ).aestronglyMeasurable DG (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hY_nn θ z)]; exact hY_le θ z)
    have hint2 : Integrable (fun z => (1 / 16) * DG +
        DG * Set.indicator {z | (1 / 16) * DG < Y θ z} (fun _ => (1 : ℝ)) z) μθ :=
      (integrable_const _).add (((integrable_const (1 : ℝ)).indicator hms).const_mul DG)
    calc ∫ z, Y θ z ∂μθ
        ≤ ∫ z, ((1 / 16) * DG + DG * Set.indicator {z | (1 / 16) * DG < Y θ z} (fun _ => (1 : ℝ)) z) ∂μθ :=
          integral_mono hint1 hint2 hpt
      _ = (1 / 16) * DG + DG * μθ.real {z | (1 / 16) * DG < Y θ z} := by
          rw [integral_add (integrable_const _) (((integrable_const (1 : ℝ)).indicator hms).const_mul DG),
            integral_const, probReal_univ, one_smul, integral_const_mul, integral_indicator_const _ hms,
            smul_eq_mul, mul_one]
  have havg_prob_gt : δ < ((2 : ℝ) ^ K)⁻¹ * ∑ θ : Fin K → Bool,
      (trajLaw (symModel hR hσ hσ8 hΔ0 hΔR θ) A).real {z | (1 / 16) * DG < Y θ z} := by
    have h1 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun θ (_ : θ ∈ Finset.univ) => hrev_mark θ)
      (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ K)⁻¹)
    rw [hEY_eq, Finset.sum_add_distrib, mul_add] at h1
    have hconst : ((2 : ℝ) ^ K)⁻¹ * ∑ _θ : Fin K → Bool, (1 / 16) * DG = (1 / 16) * DG := by
      simp [Finset.sum_const, Fintype.card_pi, Fintype.card_bool, ← mul_assoc]
    have hsec : ((2 : ℝ) ^ K)⁻¹ * ∑ θ : Fin K → Bool,
        DG * (trajLaw (symModel hR hσ hσ8 hΔ0 hΔR θ) A).real {z | (1 / 16) * DG < Y θ z} =
        DG * (((2 : ℝ) ^ K)⁻¹ * ∑ θ : Fin K → Bool,
          (trajLaw (symModel hR hσ hσ8 hΔ0 hΔR θ) A).real {z | (1 / 16) * DG < Y θ z}) := by
      rw [← Finset.mul_sum]; ring
    rw [hconst, hsec] at h1
    have hgt1 : DG * 0.411 < DG * ∑ k ∈ G, β k * ek k := mul_lt_mul_of_pos_left havg_err_gt hDG_pos
    have hgt2 : DG * (0.411 - 1 / 16) < DG * (((2 : ℝ) ^ K)⁻¹ * ∑ θ : Fin K → Bool,
        (trajLaw (symModel hR hσ hσ8 hΔ0 hΔR θ) A).real {z | (1 / 16) * DG < Y θ z}) := by
      linarith only [h1, hgt1]
    have hgt3 : 0.411 - 1 / 16 < ((2 : ℝ) ^ K)⁻¹ * ∑ θ : Fin K → Bool,
        (trajLaw (symModel hR hσ hσ8 hΔ0 hΔR θ) A).real {z | (1 / 16) * DG < Y θ z} :=
      lt_of_mul_lt_mul_left hgt2 hDG_pos.le
    linarith only [hgt3, hδ4]
  -- Pick θ with prob > δ
  have hexists_θ : ∃ θ : Fin K → Bool,
      δ < (trajLaw (symModel hR hσ hσ8 hΔ0 hΔR θ) A).real {z | (1 / 16) * DG < Y θ z} := by
    by_contra hnot
    push_neg at hnot
    have hle : ((2 : ℝ) ^ K)⁻¹ * ∑ θ : Fin K → Bool,
        (trajLaw (symModel hR hσ hσ8 hΔ0 hΔR θ) A).real {z | (1 / 16) * DG < Y θ z} ≤ δ := by
      calc _ ≤ ((2 : ℝ) ^ K)⁻¹ * ∑ _θ : Fin K → Bool, δ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun θ _ => hnot θ) (by positivity)
        _ = δ := by simp [Finset.sum_const, Fintype.card_pi, Fintype.card_bool]
    linarith only [hle, havg_prob_gt]
  obtain ⟨θ, hθ⟩ := hexists_θ
  refine ⟨symModel hR hσ hσ8 hΔ0 hΔR θ, lt_of_lt_of_le hθ (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))⟩
  intro z hz
  simp only [Set.mem_setOf_eq] at hz ⊢
  -- Lower bound lpNorm by (1/2) * (Y θ z)^(1/q) > (1/(256*sqrt 6)) * E_func / sqrt B > r
  have hY_le_norm : (1 / 2) * (Y θ z) ^ (1 / q) ≤
      lpNorm (.finite q hq1) (A.est z - (symModel hR hσ hσ8 hΔ0 hΔR θ).mean) := by
    dsimp only [lpNorm, lpNormOn]
    have hsum_le : (1 / 2) ^ q * Y θ z ≤ ∑ k : Fin K, |(A.est z - (symModel hR hσ hσ8 hΔ0 hΔR θ).mean) k| ^ q := by
      dsimp only [Y]
      rw [Finset.mul_sum]
      calc ∑ k ∈ G, (1 / 2) ^ q * ((Δ k) ^ q *
              if Δ k / 2 ≤ |A.est z k - (symModel hR hσ hσ8 hΔ0 hΔR θ).mean k| then 1 else 0)
          ≤ ∑ k ∈ G, |(A.est z - (symModel hR hσ hσ8 hΔ0 hΔR θ).mean) k| ^ q := by
            refine Finset.sum_le_sum fun k _ => ?_
            split_ifs with hk
            · rw [mul_one, ← mul_rpow (by norm_num) (hΔ0 k), show (1 / 2 : ℝ) * Δ k = Δ k / 2 by ring]
              exact rpow_le_rpow (by linarith only [hΔ0 k]) hk hqpos.le
            · rw [mul_zero, mul_zero]; exact rpow_nonneg (abs_nonneg _) q
        _ ≤ ∑ k : Fin K, |(A.est z - (symModel hR hσ hσ8 hΔ0 hΔR θ).mean) k| ^ q :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G) fun _ _ _ => rpow_nonneg (abs_nonneg _) _
    calc (1 / 2) * (Y θ z) ^ (1 / q)
        = ((1 / 2) ^ q * Y θ z) ^ (1 / q) := by
          rw [mul_rpow (by positivity) (hY_nn θ z), ← rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
            mul_one_div_cancel hqpos.ne', rpow_one]
      _ ≤ (∑ k : Fin K, |(A.est z - (symModel hR hσ hσ8 hΔ0 hΔR θ).mean) k| ^ q) ^ (1 / q) :=
          rpow_le_rpow (mul_nonneg (by positivity) (hY_nn θ z)) hsum_le (by positivity)
  have hgt_all := le6_norm_from_Y hq1 hBpos hS_pos hSG_gt hDG_eq hE_le hz hY_le_norm
  exact lt_trans hr hgt_all

-- Section 3: Proposition L6 (Adaptive Head / l_infty Expectation Lower Bound)

lemma head_rearrangement_contradiction {m : ℕ} (hm : 1 ≤ m)
    {w x : Fin m → ℝ} (hw_pos : ∀ r, 0 < w r) (hw_anti : Antitone w)
    (_hx_nn : ∀ r, 0 ≤ x r)
    (hsum_le : ∑ r : Fin m, w r * x r ≤ 0.1632 * ∑ r : Fin m, w r * Real.log (Real.exp 1 * ((r.1 : ℝ) + 1))) :
    (1 / 2 : ℝ) < ∑ r : Fin m, Real.log (1 + Real.exp (-x r)) := by
  by_contra hnot
  push_neg at hnot
  obtain ⟨perm_x, hperm_anti⟩ := exists_antitone_perm (fun r : Fin m => -x r)
  let x_sort : Fin m → ℝ := fun r => x (perm_x r)
  have hx_mono : Monotone x_sort := fun i j hij => by
    have h := hperm_anti hij
    simp only [Function.comp_apply] at h
    linarith
  have hsum_sort : ∑ r : Fin m, Real.log (1 + Real.exp (-x_sort r)) ≤ 1 / 2 := by
    have hrew := Fintype.sum_equiv perm_x (fun r => Real.log (1 + Real.exp (-x_sort r)))
      (fun r => Real.log (1 + Real.exp (-x r))) (fun r => rfl)
    linarith
  have hx_low : ∀ r : Fin m, 0.43 * Real.log (Real.exp 1 * ((r.1 : ℝ) + 1)) < x_sort r := by
    intro r
    have hr_pos : (0 : ℝ) < (r.1 : ℝ) + 1 := by positivity
    have hcard : (Finset.Iic r).card = r.1 + 1 := Fin.card_Iic r
    have hle_Iic : ((r.1 : ℝ) + 1) * Real.log (1 + Real.exp (-x_sort r)) ≤
        ∑ j ∈ Finset.Iic r, Real.log (1 + Real.exp (-x_sort j)) := by
      calc ((r.1 : ℝ) + 1) * Real.log (1 + Real.exp (-x_sort r))
          = ∑ _j ∈ Finset.Iic r, Real.log (1 + Real.exp (-x_sort r)) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; ring
        _ ≤ ∑ j ∈ Finset.Iic r, Real.log (1 + Real.exp (-x_sort j)) :=
            Finset.sum_le_sum fun j hj => Real.log_le_log (by positivity)
              (add_le_add_left (Real.exp_le_exp.mpr (neg_le_neg (hx_mono (Finset.mem_Iic.mp hj)))) 1)
    have hIic_le : ∑ j ∈ Finset.Iic r, Real.log (1 + Real.exp (-x_sort j)) ≤ 1 / 2 :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ =>
        Real.log_nonneg (by linarith [Real.exp_pos (-x_sort j)])) hsum_sort
    have hlog_le : Real.log (1 + Real.exp (-x_sort r)) ≤ 1 / (2 * ((r.1 : ℝ) + 1)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have hexp_sub : Real.exp (-x_sort r) ≤ Real.exp (1 / (2 * ((r.1 : ℝ) + 1))) - 1 := by
      have h1 : 1 + Real.exp (-x_sort r) ≤ Real.exp (1 / (2 * ((r.1 : ℝ) + 1))) := by
        rw [← Real.exp_log (by positivity : (0 : ℝ) < 1 + Real.exp (-x_sort r))]
        exact Real.exp_le_exp.mpr hlog_le
      linarith
    -- Convexity of exp on [0, 1/2]: exp(1/(2*(r+1))) - 1 <= (exp(1/2) - 1) / (r + 1)
    have hconv : Real.exp (1 / (2 * ((r.1 : ℝ) + 1))) - 1 ≤ (Real.exp (1 / 2) - 1) / ((r.1 : ℝ) + 1) := by
      have ht0 : 0 ≤ 1 - 1 / ((r.1 : ℝ) + 1) := by
        rw [sub_nonneg, div_le_one hr_pos]; linarith [Nat.cast_nonneg (α := ℝ) r.1]
      have ht1 : 0 ≤ 1 / ((r.1 : ℝ) + 1) := by positivity
      have hconv_exp := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 / 2 : ℝ)) ht0 ht1 (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv_exp
      rw [show 1 / ((r.1 : ℝ) + 1) * (1 / 2) = 1 / (2 * ((r.1 : ℝ) + 1)) by field_simp] at hconv_exp
      have hrew : 1 - 1 / ((r.1 : ℝ) + 1) + 1 / ((r.1 : ℝ) + 1) * Real.exp (1 / 2) - 1 =
          (Real.exp (1 / 2) - 1) / ((r.1 : ℝ) + 1) := by ring
      linarith only [hconv_exp, hrew]
    have hexp_le : Real.exp (-x_sort r) ≤ (Real.exp (1 / 2) - 1) / ((r.1 : ℝ) + 1) :=
      le_trans hexp_sub hconv
    have hehalf_pos : 0 < Real.exp (1 / 2) - 1 := by linarith [exp_half_gt]
    have hlog_neg : -x_sort r ≤ Real.log ((Real.exp (1 / 2) - 1) / ((r.1 : ℝ) + 1)) := by
      rw [← Real.log_exp (-x_sort r)]
      exact Real.log_le_log (Real.exp_pos _) hexp_le
    rw [Real.log_div hehalf_pos.ne' hr_pos.ne'] at hlog_neg
    have hlog_inv : Real.log (1 / (Real.exp (1 / 2) - 1)) = -Real.log (Real.exp (1 / 2) - 1) := by
      rw [one_div, Real.log_inv]
    have hlog_r_nn : 0 ≤ Real.log ((r.1 : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) r.1])
    have hlog_er : Real.log (Real.exp 1 * ((r.1 : ℝ) + 1)) = 1 + Real.log ((r.1 : ℝ) + 1) := by
      rw [Real.log_mul (Real.exp_pos 1).ne' hr_pos.ne', Real.log_exp]
    rw [hlog_er]
    linarith [log_inv_exp_half_sub_one_gt]
  have hrearr : ∑ r : Fin m, w r * x_sort r ≤ ∑ r : Fin m, w r * x r := by
    have h1 := rearrangement_anti_mono w x_sort hw_anti hx_mono perm_x.symm
    refine le_trans h1 (le_of_eq (Finset.sum_congr rfl fun r _ => ?_))
    dsimp only [x_sort]; rw [Equiv.apply_symm_apply]
  have hgt : 0.43 * ∑ r : Fin m, w r * Real.log (Real.exp 1 * ((r.1 : ℝ) + 1)) <
      ∑ r : Fin m, w r * x_sort r := by
    rw [Finset.mul_sum]
    refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun r _ => ?_
    have h1 := mul_lt_mul_of_pos_left (hx_low r) (hw_pos r)
    linarith
  have hE_pos : 0 < ∑ r : Fin m, w r * Real.log (Real.exp 1 * ((r.1 : ℝ) + 1)) :=
    Finset.sum_pos (fun r _ => mul_pos (hw_pos r) (lt_of_lt_of_le zero_lt_one (one_le_log_exp_mul_succ r.1)))
      ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  linarith

theorem lower_bound_exp_head {K J : ℕ} (hK : 0 < K) (hJ : 0 < J)
    {R B δ : ℝ} (hR : 0 < R) (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    {c : Fin J → ℝ} (hc : ∀ j, 0 < c j)
    {σ2 : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ2 k j) (hσ8 : ∀ k j, σ2 k j ≤ R ^ 2 / 8)
    (p : LpParam) (perm : Equiv.Perm (Fin K)) (hanti : Antitone (wVec hJ c σ2 ∘ perm))
    (hB : LargeBudget hJ p δ B c σ2 perm)
    (m : ℕ) (hm_ge1 : 1 ≤ m) (hm_leK : m ≤ K)
    (hlog_head : ∀ i ∈ headIdx (K := K) m,
      Real.log (Real.exp 1 * ((i.1 : ℝ) + 1)) ≤ 2 * lam p i.1) :
    0.02 * (E_head_inf (wVec hJ c σ2) perm m / Real.sqrt B) ≤
      Q_minimax hJ R B c σ2 p δ := by
  classical
  have hBpos : 0 < B := largeBudget_pos hK hJ hδ0 hδ4 hc σ2 p perm hB
  set w := wVec hJ c σ2
  have hw_pos : ∀ k, 0 < w k := fun k => wVec_pos hJ hc hσ k
  set H := (headIdx (K := K) m).image perm
  let eH : Fin m → Fin K := fun r => perm ⟨r.1, lt_of_lt_of_le r.2 hm_leK⟩
  have heH_inj : Function.Injective eH := fun r1 r2 h => by
    have h1 := perm.injective h; exact Fin.ext (Fin.mk.inj h1)
  have hH_eq_img : H = Finset.univ.image eH := by
    ext k; simp only [H, eH, headIdx, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i.1, hi⟩, rfl⟩
    · rintro ⟨r, rfl⟩; exact ⟨⟨r.1, lt_of_lt_of_le r.2 hm_leK⟩, r.2, rfl⟩
  set E_sq := ∑ i ∈ headIdx (K := K) m, w (perm i) * Real.log (Real.exp 1 * ((i.1 : ℝ) + 1))
  have hE_sq_fin : E_sq = ∑ r : Fin m, w (eH r) * Real.log (Real.exp 1 * ((r.1 : ℝ) + 1)) := by
    dsimp only [E_sq, eH]
    refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) (fun _ _ => Finset.mem_univ _)
      (fun i1 _ i2 _ h => Fin.ext (Fin.mk.inj h))
      (fun r _ => ⟨⟨r.1, lt_of_lt_of_le r.2 hm_leK⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, rfl⟩)
      (fun _ _ => rfl)
  have hE_sq_pos : 0 < E_sq := by
    rw [hE_sq_fin]
    exact Finset.sum_pos (fun r _ => mul_pos (hw_pos _) (lt_of_lt_of_le zero_lt_one (one_le_log_exp_mul_succ r.1)))
      ⟨⟨0, hm_ge1⟩, Finset.mem_univ _⟩
  have hE_inf_eq : E_head_inf w perm m = Real.sqrt E_sq := rfl
  set Δ0 := 0.04 * (Real.sqrt E_sq / Real.sqrt B)
  have hΔ0_pos : 0 < Δ0 := by dsimp only [Δ0]; positivity
  -- Range check: Δ0 <= R / sqrt 2
  have hΔ0_le : Δ0 ≤ R / Real.sqrt 2 := by
    have hE_le_B : E_sq ≤ (R ^ 2 / (4 * 520)) * B := by
      have h1 : E_sq ≤ (R ^ 2 / 4) * ∑ i ∈ headIdx (K := K) m, cStar hJ c σ2 (perm i) * lam p i.1 := by
        dsimp only [E_sq]; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi => ?_
        have hwk := wVec_le_mul_Rsq_div_eight hJ hc hσ8 (perm i)
        have hlog := hlog_head i hi
        have hlam_pos : 0 < lam p i.1 := lt_of_lt_of_le zero_lt_one (one_le_lam p i.1)
        have hc_pos := (cStar_pos hJ hc σ2 (perm i)).le
        have h2 := mul_le_mul hwk hlog (le_trans zero_le_one (one_le_log_exp_mul_succ i.1))
          (mul_nonneg (by positivity) hc_pos)
        linarith
      have h2 : ∑ i ∈ headIdx (K := K) m, cStar hJ c σ2 (perm i) * lam p i.1 ≤ B / 520 := by
        have h3 : ∑ i ∈ headIdx (K := K) m, cStar hJ c σ2 (perm i) * lam p i.1 ≤
            ∑ i : Fin K, cStar hJ c σ2 (perm i) * (lam p i.1 + Real.log (1 / δ)) := by
          refine le_trans (Finset.sum_le_sum fun i _ => ?_)
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
              mul_nonneg (cStar_pos hJ hc σ2 _).le (by linarith [one_le_lam p i.1, log_inv_delta_pos hδ0 hδ4]))
          exact mul_le_mul_of_nonneg_left (by linarith [log_inv_delta_pos hδ0 hδ4]) (cStar_pos hJ hc σ2 _).le
        unfold LargeBudget at hB; linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ R ^ 2 / 4)
      linarith
    have hΔ2 : Δ0 ^ 2 ≤ R ^ 2 / 2 := by
      dsimp only [Δ0]
      rw [mul_pow, div_pow, Real.sq_sqrt hE_sq_pos.le, Real.sq_sqrt hBpos.le]
      have h1 : E_sq / B ≤ R ^ 2 / (4 * 520) := by rw [div_le_iff₀ hBpos]; exact hE_le_B
      nlinarith
    have hsq_eq : (R / Real.sqrt 2) ^ 2 = R ^ 2 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [hΔ0_pos, div_nonneg hR.le (Real.sqrt_nonneg 2)]
  let Δ : Fin K → ℝ := fun k => if k ∈ H then Δ0 else 0
  have hΔ_nn : ∀ k, 0 ≤ Δ k := fun k => by dsimp only [Δ]; split_ifs; exact hΔ0_pos.le; exact le_rfl
  have hΔ_le : ∀ k, Δ k ≤ R / Real.sqrt 2 := fun k => by
    dsimp only [Δ]; split_ifs; exact hΔ0_le; exact div_nonneg hR.le (Real.sqrt_nonneg 2)
  refine le_Q_minimax hJ hR hBpos.le hδ0.le fun r hr A => ?_
  set μ_bar := avgTrajLaw hR hσ hσ8 hΔ_nn hΔ_le A
  haveI : IsProbabilityMeasure μ_bar := avgTrajLaw_isProb hR hσ hσ8 hΔ_nn hΔ_le A
  let b_bar : Fin K → ℝ := fun k => ∑ j : Fin J, c j * ∫ z, queryCount A k j z ∂μ_bar
  have hb_sum : ∑ k : Fin K, b_bar k ≤ B := sum_expected_spend_le_B A μ_bar
  have hb_nn : ∀ k, 0 ≤ b_bar k := fun k =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hc j).le (integral_nonneg (queryCount_nonneg A k j))
  -- Step 1: E[∑_{k ∈ H} w_k |L_k|] <= 0.0408 * E_sq via Lemma L3(4)
  let S_L : A.Ω × (Fin (Tmax hJ B c) → ℝ) → ℝ := fun z =>
    ∑ k ∈ H, w k * |logOddsCoord R σ2 Δ A k z|
  have hSL_meas : Measurable S_L := Finset.measurable_sum H fun k _ =>
    measurable_const.mul (continuous_abs.measurable.comp (measurable_logOddsCoord R σ2 Δ A k))
  have hSL_nn : ∀ z, 0 ≤ S_L z := fun z => Finset.sum_nonneg fun k _ => mul_nonneg (hw_pos k).le (abs_nonneg _)
  have hL_int : ∀ k ∈ H, Integrable (fun z => w k * |logOddsCoord R σ2 Δ A k z|) μ_bar := fun k _ => by
    let ellMax : ℝ := ∑ j : Fin J, |symEll (σ2 k j) (Δ k)|
    refine Integrable.of_bound (measurable_const.mul
      (continuous_abs.measurable.comp (measurable_logOddsCoord R σ2 Δ A k))).aestronglyMeasurable
      (w k * ((Tmax hJ B c : ℝ) * ellMax)) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos k), abs_abs]
    refine mul_le_mul_of_nonneg_left ?_ (hw_pos k).le
    unfold logOddsCoord cumStep
    calc |∑ s : Fin (Tmax hJ B c), (match A.query s (z.1, prefixOf s.1 s.2.le z.2) with
            | .stop => (0 : ℝ)
            | .ask k' j => if k' = k then symEll (σ2 k j) (Δ k) * symXi R (σ2 k j) (Δ k) (z.2 s) else 0)|
        ≤ ∑ s : Fin (Tmax hJ B c), |(match A.query s (z.1, prefixOf s.1 s.2.le z.2) with
            | .stop => (0 : ℝ)
            | .ask k' j => if k' = k then symEll (σ2 k j) (Δ k) * symXi R (σ2 k j) (Δ k) (z.2 s) else 0)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s : Fin (Tmax hJ B c), ellMax := Finset.sum_le_sum fun s _ => by
          cases A.query s (z.1, prefixOf s.1 s.2.le z.2) with
          | stop => simp only [abs_zero]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
          | ask k' j =>
            by_cases hk : k' = k
            · simp only [hk, ↓reduceIte, abs_mul]
              have hx : |symXi R (σ2 k j) (Δ k) (z.2 s)| = 1 := by unfold symXi; split_ifs <;> norm_num
              rw [hx, mul_one]
              exact Finset.single_le_sum (f := fun j' => |symEll (σ2 k j') (Δ k)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
            · simp only [hk, ↓reduceIte, abs_zero]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
      _ = (Tmax hJ B c : ℝ) * ellMax := by simp
  have hESL_le : ∫ z, S_L z ∂μ_bar ≤ 0.0408 * E_sq := by
    dsimp only [S_L]
    rw [integral_finset_sum H hL_int]
    have hterm : ∀ k ∈ H, ∫ z, w k * |logOddsCoord R σ2 Δ A k z| ∂μ_bar ≤
        (Δ0 ^ 2 / 2) * b_bar k + Δ0 * (Real.sqrt (w k) * Real.sqrt (b_bar k)) := fun k hk => by
      rw [integral_const_mul]
      have hL3 := lemma_L3_part4 hJ hc hσ hσ8 hΔ_nn hΔ_le hR A k
      dsimp only at hL3
      have hΔk : Δ k = Δ0 := if_pos hk
      rw [hΔk] at hL3
      have h1 : w k * (b_bar k * Δ0 ^ 2 / (2 * w k)) = (Δ0 ^ 2 / 2) * b_bar k := by
        have hwk : w k ≠ 0 := (hw_pos k).ne'; field_simp
      have h2 : w k * Real.sqrt (b_bar k * Δ0 ^ 2 / w k) = Δ0 * (Real.sqrt (w k) * Real.sqrt (b_bar k)) := by
        rw [Real.sqrt_div (mul_nonneg (hb_nn k) (sq_nonneg Δ0)), Real.sqrt_mul (hb_nn k),
          Real.sqrt_sq hΔ0_pos.le]
        have hsqw_ne : Real.sqrt (w k) ≠ 0 := (Real.sqrt_pos.mpr (hw_pos k)).ne'
        field_simp
        rw [Real.sq_sqrt (hw_pos k).le]; ring
      have h3 := mul_le_mul_of_nonneg_left hL3 (hw_pos k).le
      linarith only [h1, h2, h3]
    have hsum_wH : ∑ k ∈ H, w k ≤ E_sq := by
      rw [hH_eq_img, Finset.sum_image (fun _ _ _ _ h => heH_inj h), hE_sq_fin]
      refine Finset.sum_le_sum fun r _ => ?_
      have h1 := one_le_log_exp_mul_succ r.1
      have := mul_le_mul_of_nonneg_left h1 (hw_pos (eH r)).le
      linarith
    have hsum_bH : ∑ k ∈ H, b_bar k ≤ B :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ H) fun k _ _ => hb_nn k) hb_sum
    have hcs : ∑ k ∈ H, Real.sqrt (w k) * Real.sqrt (b_bar k) ≤ Real.sqrt E_sq * Real.sqrt B := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq H (fun k => Real.sqrt (w k)) (fun k => Real.sqrt (b_bar k))
      rw [Finset.sum_congr rfl (fun k _ => Real.sq_sqrt (hw_pos k).le),
        Finset.sum_congr rfl (fun k _ => Real.sq_sqrt (hb_nn k))] at h1
      have h2 : (∑ k ∈ H, Real.sqrt (w k) * Real.sqrt (b_bar k)) ^ 2 ≤ E_sq * B :=
        le_trans h1 (mul_le_mul hsum_wH hsum_bH (Finset.sum_nonneg fun k _ => hb_nn k) hE_sq_pos.le)
      rw [← Real.sqrt_mul hE_sq_pos.le]
      exact Real.le_sqrt_of_sq_le h2
    calc ∑ k ∈ H, ∫ z, w k * |logOddsCoord R σ2 Δ A k z| ∂μ_bar
        ≤ ∑ k ∈ H, ((Δ0 ^ 2 / 2) * b_bar k + Δ0 * (Real.sqrt (w k) * Real.sqrt (b_bar k))) :=
          Finset.sum_le_sum hterm
      _ = (Δ0 ^ 2 / 2) * ∑ k ∈ H, b_bar k + Δ0 * ∑ k ∈ H, Real.sqrt (w k) * Real.sqrt (b_bar k) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (Δ0 ^ 2 / 2) * B + Δ0 * (Real.sqrt E_sq * Real.sqrt B) :=
          add_le_add (mul_le_mul_of_nonneg_left hsum_bH (by positivity))
            (mul_le_mul_of_nonneg_left hcs hΔ0_pos.le)
      _ = 0.0408 * E_sq := by
          dsimp only [Δ0]
          rw [mul_pow, div_pow, Real.sq_sqrt hE_sq_pos.le, Real.sq_sqrt hBpos.le]
          have hsqE : Real.sqrt E_sq * Real.sqrt E_sq = E_sq := Real.mul_self_sqrt hE_sq_pos.le
          have hsqB_ne : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hBpos).ne'
          field_simp; nlinarith
  -- Step 2: Markov on G_ev := {S_L <= 0.1632 * E_sq}
  let G_ev : Set (A.Ω × (Fin (Tmax hJ B c) → ℝ)) := {z | S_L z ≤ 0.1632 * E_sq}
  have hGev_meas : MeasurableSet G_ev := measurableSet_le hSL_meas measurable_const
  have hGev_prob : μ_bar.real G_evᶜ ≤ 1 / 4 := by
    have hcompl : G_evᶜ = {z | 0.1632 * E_sq < S_L z} := by ext z; simp [G_ev, not_le]
    rw [hcompl]
    have hmark := markov_real' (μ := μ_bar) (t := 0.1632 * E_sq)
      (integrable_finset_sum H hL_int) (ae_of_all _ hSL_nn)
      (mul_pos (by norm_num) hE_sq_pos)
    calc μ_bar.real {z | 0.1632 * E_sq < S_L z}
        ≤ (∫ z, S_L z ∂μ_bar) / (0.1632 * E_sq) := hmark
      _ ≤ (0.0408 * E_sq) / (0.1632 * E_sq) := div_le_div_of_nonneg_right hESL_le (by positivity)
      _ = 1 / 4 := by field_simp; ring
  -- Step 3: Posterior success probability bound via avg_integral_eq_post_integral
  let succF : (Fin K → Bool) → (A.Ω × (Fin (Tmax hJ B c) → ℝ)) → ℝ := fun θ z =>
    if lpNorm p (A.est z - (symModel hR hσ hσ8 hΔ_nn hΔ_le θ).mean) < Δ0 / 2 then 1 else 0
  have hsucc_meas : ∀ θ, Measurable (succF θ) := fun θ =>
    Measurable.ite (measurableSet_lt ((continuous_lpNormOn p Finset.univ).measurable.comp
      (A.est_measurable.sub measurable_const)) measurable_const) measurable_const measurable_const
  have hsucc_bd : ∀ θ z, |succF θ z| ≤ 1 := fun θ z => by dsimp only [succF]; split_ifs <;> norm_num
  have hpost_id := avg_integral_eq_post_integral hR hσ hσ8 hΔ_nn hΔ_le A succF hsucc_meas hsucc_bd
  -- Pointwise inner sum bound: <= 1 everywhere, and <= exp(-1/2) on G_ev
  have hinner_le1 : ∀ z, ∑ θ : Fin K → Bool,
      (∏ k : Fin K, postProb (logOddsCoord R σ2 Δ A k z) (θ k)) * succF θ z ≤ 1 := fun z => by
    calc ∑ θ : Fin K → Bool, (∏ k : Fin K, postProb (logOddsCoord R σ2 Δ A k z) (θ k)) * succF θ z
        ≤ ∑ θ : Fin K → Bool, ∏ k : Fin K, postProb (logOddsCoord R σ2 Δ A k z) (θ k) :=
          Finset.sum_le_sum fun θ _ => mul_le_of_le_one_right
            (Finset.prod_nonneg fun k _ => (postProb_pos _ _).le) (by dsimp only [succF]; split_ifs <;> norm_num)
      _ = 1 := by rw [sum_bool_prod_eq_prod_sum]; simp [postProb_sum_one]
  have hinner_Gev : ∀ z ∈ G_ev, ∑ θ : Fin K → Bool,
      (∏ k : Fin K, postProb (logOddsCoord R σ2 Δ A k z) (θ k)) * succF θ z ≤ Real.exp (-(1 / 2 : ℝ)) := by
    intro z hz
    let goodB : Fin K → Bool := fun k => decide (R / 2 ≤ A.est z k)
    have hsucc_le_prod : ∀ θ : Fin K → Bool, succF θ z ≤
        ∏ k : Fin K, (if k ∈ H then (if θ k = goodB k then (1 : ℝ) else 0) else 1) := fun θ => by
      dsimp only [succF]; split_ifs with hlt
      · have hagree : ∀ k ∈ H, θ k = goodB k := fun k hk => by
          have hk_abs : |A.est z k - (symModel hR hσ hσ8 hΔ_nn hΔ_le θ).mean k| < Δ0 / 2 :=
            lt_of_le_of_lt (abs_le_lpNormOn p (Finset.mem_univ k)
              (A.est z - (symModel hR hσ hσ8 hΔ_nn hΔ_le θ).mean)) hlt
          simp only [symModel, Δ, hk, ↓reduceIte] at hk_abs
          cases hθk : θ k with
          | true =>
            rw [hθk] at hk_abs; simp only [rsign, ↓reduceIte, one_mul] at hk_abs
            have hge : R / 2 ≤ A.est z k := by linarith only [(abs_lt.mp hk_abs).1]
            simp [goodB, hge]
          | false =>
            rw [hθk] at hk_abs; simp only [rsign, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] at hk_abs
            have hlt' : A.est z k < R / 2 := by linarith only [(abs_lt.mp hk_abs).2]
            simp [goodB, not_le.mpr hlt']
        have hprod1 : ∏ k : Fin K, (if k ∈ H then (if θ k = goodB k then (1 : ℝ) else 0) else 1) = 1 :=
          Finset.prod_eq_one fun k _ => by by_cases hk : k ∈ H <;> simp [hk, hagree]
        rw [hprod1]
      · exact Finset.prod_nonneg fun k _ => by split_ifs <;> norm_num
    have hprod_eval : ∑ θ : Fin K → Bool,
        (∏ k : Fin K, postProb (logOddsCoord R σ2 Δ A k z) (θ k)) *
          (∏ k : Fin K, (if k ∈ H then (if θ k = goodB k then (1 : ℝ) else 0) else 1)) =
        ∏ k ∈ H, postProb (logOddsCoord R σ2 Δ A k z) (goodB k) := by
      have hmerge : ∀ θ : Fin K → Bool,
          (∏ k : Fin K, postProb (logOddsCoord R σ2 Δ A k z) (θ k)) *
            (∏ k : Fin K, (if k ∈ H then (if θ k = goodB k then (1 : ℝ) else 0) else 1)) =
          ∏ k : Fin K, (postProb (logOddsCoord R σ2 Δ A k z) (θ k) *
            (if k ∈ H then (if θ k = goodB k then (1 : ℝ) else 0) else 1)) := fun _ =>
        (Finset.prod_mul_distrib).symm
      simp_rw [hmerge]
      rw [sum_bool_prod_eq_prod_sum (fun k b => postProb (logOddsCoord R σ2 Δ A k z) b *
        (if k ∈ H then (if b = goodB k then (1 : ℝ) else 0) else 1))]
      have hfactor : ∀ k : Fin K,
          (postProb (logOddsCoord R σ2 Δ A k z) true * (if k ∈ H then (if true = goodB k then 1 else 0) else 1) +
           postProb (logOddsCoord R σ2 Δ A k z) false * (if k ∈ H then (if false = goodB k then 1 else 0) else 1)) =
          if k ∈ H then postProb (logOddsCoord R σ2 Δ A k z) (goodB k) else 1 := fun k => by
        by_cases hk : k ∈ H
        · simp only [hk, ↓reduceIte]; cases goodB k <;> simp
        · simp only [hk, ↓reduceIte, mul_one]; exact postProb_sum_one _
      simp_rw [hfactor]
      rw [← Finset.prod_filter]
      congr 1; ext k; simp
    have hsum_log_gt : (1 / 2 : ℝ) < ∑ k ∈ H, Real.log (1 + Real.exp (-|logOddsCoord R σ2 Δ A k z|)) := by
      have hSL_z : ∑ r : Fin m, w (eH r) * |logOddsCoord R σ2 Δ A (eH r) z| ≤
          0.1632 * ∑ r : Fin m, w (eH r) * Real.log (Real.exp 1 * ((r.1 : ℝ) + 1)) := by
        rw [← hE_sq_fin]
        have heq : ∑ r : Fin m, w (eH r) * |logOddsCoord R σ2 Δ A (eH r) z| = S_L z := by
          dsimp only [S_L]; rw [hH_eq_img, Finset.sum_image (fun _ _ _ _ h => heH_inj h)]
        rw [heq]; exact hz
      have hcontra := head_rearrangement_contradiction hm_ge1 (fun r => hw_pos (eH r))
        (fun i j hij => hanti (Fin.mk_le_mk.mpr hij)) (fun _ => abs_nonneg _) hSL_z
      rwa [hH_eq_img, Finset.sum_image (fun _ _ _ _ h => heH_inj h)]
    calc ∑ θ : Fin K → Bool, (∏ k : Fin K, postProb (logOddsCoord R σ2 Δ A k z) (θ k)) * succF θ z
        ≤ ∑ θ : Fin K → Bool, (∏ k : Fin K, postProb (logOddsCoord R σ2 Δ A k z) (θ k)) *
            (∏ k : Fin K, (if k ∈ H then (if θ k = goodB k then (1 : ℝ) else 0) else 1)) :=
          Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (hsucc_le_prod θ)
            (Finset.prod_nonneg fun k _ => (postProb_pos _ _).le)
      _ = ∏ k ∈ H, postProb (logOddsCoord R σ2 Δ A k z) (goodB k) := hprod_eval
      _ ≤ ∏ k ∈ H, (1 / (1 + Real.exp (-|logOddsCoord R σ2 Δ A k z|))) :=
          Finset.prod_le_prod (fun k _ => (postProb_pos _ _).le) fun k _ =>
            postProb_le_inv_one_add_exp_neg_abs _ _
      _ = Real.exp (-∑ k ∈ H, Real.log (1 + Real.exp (-|logOddsCoord R σ2 Δ A k z|))) := by
          rw [← Finset.sum_neg_distrib, Real.exp_sum]
          refine Finset.prod_congr rfl fun k _ => ?_
          calc (1 : ℝ) / (1 + Real.exp (-|logOddsCoord R σ2 Δ A k z|))
              = (1 + Real.exp (-|logOddsCoord R σ2 Δ A k z|))⁻¹ := one_div _
            _ = (Real.exp (Real.log (1 + Real.exp (-|logOddsCoord R σ2 Δ A k z|))))⁻¹ := by
                rw [Real.exp_log (by positivity)]
            _ = Real.exp (-Real.log (1 + Real.exp (-|logOddsCoord R σ2 Δ A k z|))) :=
                (Real.exp_neg _).symm
      _ ≤ Real.exp (-(1 / 2 : ℝ)) := Real.exp_le_exp.mpr (neg_le_neg hsum_log_gt.le)
  -- Integrate over μ_bar
  have havg_succ_lt : ((2 : ℝ) ^ K)⁻¹ * ∑ θ : Fin K → Bool,
      (trajLaw (symModel hR hσ hσ8 hΔ_nn hΔ_le θ) A).real
        {z | lpNorm p (A.est z - (symModel hR hσ hσ8 hΔ_nn hΔ_le θ).mean) < Δ0 / 2} < 3 / 4 := by
    have hlhs_eq : ((2 : ℝ) ^ K)⁻¹ * ∑ θ : Fin K → Bool,
        (trajLaw (symModel hR hσ hσ8 hΔ_nn hΔ_le θ) A).real
          {z | lpNorm p (A.est z - (symModel hR hσ hσ8 hΔ_nn hΔ_le θ).mean) < Δ0 / 2} =
        ∫ z, (∑ θ : Fin K → Bool,
          (∏ k : Fin K, postProb (logOddsCoord R σ2 Δ A k z) (θ k)) * succF θ z) ∂μ_bar := by
      rw [← hpost_id]
      congr 1; refine Finset.sum_congr rfl fun θ _ => ?_
      have hms : MeasurableSet {z : A.Ω × (Fin (Tmax hJ B c) → ℝ) |
          lpNorm p (A.est z - (symModel hR hσ hσ8 hΔ_nn hΔ_le θ).mean) < Δ0 / 2} :=
        measurableSet_lt ((continuous_lpNormOn p Finset.univ).measurable.comp
          (A.est_measurable.sub measurable_const)) measurable_const
      have hind : succF θ = Set.indicator {z | lpNorm p (A.est z - (symModel hR hσ hσ8 hΔ_nn hΔ_le θ).mean) < Δ0 / 2}
          (fun _ => (1 : ℝ)) := by ext z; simp [succF, Set.indicator]
      rw [hind, integral_indicator_const _ hms, smul_eq_mul, mul_one]
    rw [hlhs_eq]
    have hpt : ∀ z, (∑ θ : Fin K → Bool, (∏ k : Fin K, postProb (logOddsCoord R σ2 Δ A k z) (θ k)) * succF θ z) ≤
        Set.indicator G_evᶜ (fun _ => (1 : ℝ)) z + Set.indicator G_ev (fun _ => Real.exp (-(1 / 2 : ℝ))) z := fun z => by
      by_cases hz : z ∈ G_ev
      · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hz), Set.indicator_of_mem hz, zero_add]
        exact hinner_Gev z hz
      · rw [Set.indicator_of_mem (Set.mem_compl hz), Set.indicator_of_notMem hz, add_zero]
        exact hinner_le1 z
    have hinner_meas : Measurable (fun z => ∑ θ : Fin K → Bool,
        (∏ k : Fin K, postProb (logOddsCoord R σ2 Δ A k z) (θ k)) * succF θ z) :=
      Finset.measurable_sum Finset.univ fun θ _ =>
        (Finset.measurable_prod Finset.univ fun k _ => by
          have hl := measurable_logOddsCoord R σ2 Δ A k
          cases θ k <;> dsimp only [postProb] <;>
            exact (Real.continuous_exp.measurable.comp (by fun_prop)).div
              ((Real.continuous_exp.measurable.comp (hl.div_const 2)).add
                (Real.continuous_exp.measurable.comp (hl.div_const 2).neg))).mul (hsucc_meas θ)
    have hint_l : Integrable (fun z => ∑ θ : Fin K → Bool,
        (∏ k : Fin K, postProb (logOddsCoord R σ2 Δ A k z) (θ k)) * succF θ z) μ_bar :=
      Integrable.of_bound hinner_meas.aestronglyMeasurable 1 (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun θ _ =>
          mul_nonneg (Finset.prod_nonneg fun _ _ => (postProb_pos _ _).le) (by dsimp only [succF]; split_ifs <;> norm_num))]
        exact hinner_le1 z)
    have hint_r : Integrable (fun z => Set.indicator G_evᶜ (fun _ => (1 : ℝ)) z +
        Set.indicator G_ev (fun _ => Real.exp (-(1 / 2 : ℝ))) z) μ_bar :=
      ((integrable_const (1 : ℝ)).indicator hGev_meas.compl).add
        ((integrable_const (Real.exp (-(1 / 2 : ℝ)))).indicator hGev_meas)
    have hGev_sum : μ_bar.real G_ev = 1 - μ_bar.real G_evᶜ := by
      have := prob_real_compl (μ := μ_bar) hGev_meas; linarith
    have hexp_lt := exp_neg_half_lt
    calc ∫ z, (∑ θ : Fin K → Bool, (∏ k : Fin K, postProb (logOddsCoord R σ2 Δ A k z) (θ k)) * succF θ z) ∂μ_bar
        ≤ ∫ z, (Set.indicator G_evᶜ (fun _ => (1 : ℝ)) z +
            Set.indicator G_ev (fun _ => Real.exp (-(1 / 2 : ℝ))) z) ∂μ_bar :=
          integral_mono hint_l hint_r hpt
      _ = μ_bar.real G_evᶜ + μ_bar.real G_ev * Real.exp (-(1 / 2 : ℝ)) := by
          rw [integral_add ((integrable_const (1 : ℝ)).indicator hGev_meas.compl)
            ((integrable_const (Real.exp (-(1 / 2 : ℝ)))).indicator hGev_meas),
            integral_indicator_const _ hGev_meas.compl, integral_indicator_const _ hGev_meas,
            smul_eq_mul, smul_eq_mul, mul_one]
      _ = Real.exp (-(1 / 2 : ℝ)) + μ_bar.real G_evᶜ * (1 - Real.exp (-(1 / 2 : ℝ))) := by
          rw [hGev_sum]; ring
      _ ≤ Real.exp (-(1 / 2 : ℝ)) + (1 / 4) * (1 - Real.exp (-(1 / 2 : ℝ))) := by
          have h1e : 0 ≤ 1 - Real.exp (-(1 / 2 : ℝ)) := by linarith
          linarith [mul_le_mul_of_nonneg_right hGev_prob h1e]
      _ < 3 / 4 := by linarith
  -- Hence some θ has failProb > 1/4 >= δ
  have hexists_θ : ∃ θ : Fin K → Bool,
      (1 / 4 : ℝ) < (trajLaw (symModel hR hσ hσ8 hΔ_nn hΔ_le θ) A).real
        {z | Δ0 / 2 ≤ lpNorm p (A.est z - (symModel hR hσ hσ8 hΔ_nn hΔ_le θ).mean)} := by
    by_contra hnot
    push_neg at hnot
    have hge : ∀ θ, 3 / 4 ≤ (trajLaw (symModel hR hσ hσ8 hΔ_nn hΔ_le θ) A).real
        {z | lpNorm p (A.est z - (symModel hR hσ hσ8 hΔ_nn hΔ_le θ).mean) < Δ0 / 2} := fun θ => by
      have hms : MeasurableSet {z : A.Ω × (Fin (Tmax hJ B c) → ℝ) |
          lpNorm p (A.est z - (symModel hR hσ hσ8 hΔ_nn hΔ_le θ).mean) < Δ0 / 2} :=
        measurableSet_lt ((continuous_lpNormOn p Finset.univ).measurable.comp
          (A.est_measurable.sub measurable_const)) measurable_const
      have hcompl : {z : A.Ω × (Fin (Tmax hJ B c) → ℝ) |
          lpNorm p (A.est z - (symModel hR hσ hσ8 hΔ_nn hΔ_le θ).mean) < Δ0 / 2}ᶜ =
          {z | Δ0 / 2 ≤ lpNorm p (A.est z - (symModel hR hσ hσ8 hΔ_nn hΔ_le θ).mean)} := by
        ext z; simp [not_lt]
      have h1 := prob_real_compl (μ := trajLaw (symModel hR hσ hσ8 hΔ_nn hΔ_le θ) A) hms
      rw [hcompl] at h1
      linarith [hnot θ]
    have havg_ge : 3 / 4 ≤ ((2 : ℝ) ^ K)⁻¹ * ∑ θ : Fin K → Bool,
        (trajLaw (symModel hR hσ hσ8 hΔ_nn hΔ_le θ) A).real
          {z | lpNorm p (A.est z - (symModel hR hσ hσ8 hΔ_nn hΔ_le θ).mean) < Δ0 / 2} := by
      calc (3 / 4 : ℝ) = ((2 : ℝ) ^ K)⁻¹ * ∑ _θ : Fin K → Bool, (3 / 4 : ℝ) := by
            simp [Finset.sum_const, Fintype.card_pi, Fintype.card_bool]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun θ _ => hge θ) (by positivity)
    linarith only [havg_ge, havg_succ_lt]
  obtain ⟨θ, hθ⟩ := hexists_θ
  have hr_lt : r < Δ0 / 2 := by dsimp only [Δ0]; rw [← hE_inf_eq]; linarith
  refine ⟨symModel hR hσ hσ8 hΔ_nn hΔ_le θ, lt_of_le_of_lt hδ4 (lt_of_lt_of_le hθ
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun z hz => lt_of_lt_of_le hr_lt hz)))⟩

-- Section 4: Proposition L7 (Adaptive Tail Expectation Lower Bound for 6 < p < ∞)

-- Finite product-measure Chebyshev for weighted independent Bernoulli indicators
lemma finite_product_bernoulli_chebyshev {K : ℕ} (G : Finset (Fin K))
    (p : Fin K → Bool → ℝ) (hp_nn : ∀ k b, 0 ≤ p k b) (hp_sum : ∀ k, p k true + p k false = 1)
    (Z : Fin K → Bool → ℝ) (hZ_01 : ∀ k b, Z k b = 0 ∨ Z k b = 1)
    (β : Fin K → ℝ) (hβ_nn : ∀ k ∈ G, 0 ≤ β k) {βmax : ℝ} (hβ_le : ∀ k ∈ G, β k ≤ βmax)
    (_hβmax_nn : 0 ≤ βmax) :
    let prodP : (Fin K → Bool) → ℝ := fun θ => ∏ k : Fin K, p k (θ k)
    let r : Fin K → ℝ := fun k => p k true * Z k true + p k false * Z k false
    let μ := ∑ k ∈ G, β k * r k
    let W : (Fin K → Bool) → ℝ := fun θ => ∑ k ∈ G, β k * Z k (θ k)
    ∑ θ : Fin K → Bool, prodP θ * (W θ - μ) ^ 2 ≤ βmax * μ := by
  intro prodP r μ W
  have hZ_sq : ∀ k b, (Z k b) ^ 2 = Z k b := fun k b => by rcases hZ_01 k b with h | h <;> simp [h]
  have hr_nn : ∀ k, 0 ≤ r k := fun k => by
    dsimp only [r]
    have h1 : 0 ≤ Z k true := by rcases hZ_01 k true with h | h <;> linarith
    have h2 : 0 ≤ Z k false := by rcases hZ_01 k false with h | h <;> linarith
    exact add_nonneg (mul_nonneg (hp_nn k true) h1) (mul_nonneg (hp_nn k false) h2)
  have hr_le1 : ∀ k, r k ≤ 1 := fun k => by
    dsimp only [r]
    have h1 : Z k true ≤ 1 := by rcases hZ_01 k true with h | h <;> linarith
    have h2 : Z k false ≤ 1 := by rcases hZ_01 k false with h | h <;> linarith
    calc p k true * Z k true + p k false * Z k false
        ≤ p k true * 1 + p k false * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (hp_nn k true))
            (mul_le_mul_of_nonneg_left h2 (hp_nn k false))
      _ = 1 := by rw [mul_one, mul_one, hp_sum k]
  let D : Fin K → Bool → ℝ := fun k b => Z k b - r k
  have hD_mean : ∀ k, p k true * D k true + p k false * D k false = 0 := fun k => by
    dsimp only [D, r]
    calc p k true * (Z k true - (p k true * Z k true + p k false * Z k false)) +
          p k false * (Z k false - (p k true * Z k true + p k false * Z k false))
        = (p k true * Z k true + p k false * Z k false) * (1 - (p k true + p k false)) := by ring
      _ = 0 := by rw [hp_sum k]; ring
  have hD_var : ∀ k, p k true * (D k true) ^ 2 + p k false * (D k false) ^ 2 = r k * (1 - r k) := fun k => by
    dsimp only [D]
    calc p k true * (Z k true - r k) ^ 2 + p k false * (Z k false - r k) ^ 2
        = (p k true * (Z k true) ^ 2 + p k false * (Z k false) ^ 2) -
          2 * r k * (p k true * Z k true + p k false * Z k false) +
          (r k) ^ 2 * (p k true + p k false) := by ring
      _ = r k - 2 * (r k) ^ 2 + (r k) ^ 2 * 1 := by rw [hZ_sq, hZ_sq, hp_sum k]; dsimp only [r]; ring
      _ = r k * (1 - r k) := by ring
  -- Expand (W θ - μ)^2 = ∑_{k1 ∈ G} ∑_{k2 ∈ G} β k1 * β k2 * D k1 (θ k1) * D k2 (θ k2)
  have hexp : ∀ θ, (W θ - μ) ^ 2 =
      ∑ k1 ∈ G, ∑ k2 ∈ G, (β k1 * β k2) * (D k1 (θ k1) * D k2 (θ k2)) := fun θ => by
    have hdiff : W θ - μ = ∑ k ∈ G, β k * D k (θ k) := by
      dsimp only [W, μ, D]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hdiff, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k2 _ => by ring
  -- Evaluate ∑ θ, prodP θ * D k1 (θ k1) * D k2 (θ k2)
  have hcross : ∀ k1 k2 : Fin K,
      ∑ θ : Fin K → Bool, prodP θ * (D k1 (θ k1) * D k2 (θ k2)) =
        if k1 = k2 then r k1 * (1 - r k1) else 0 := fun k1 k2 => by
    by_cases heq : k1 = k2
    · subst heq
      simp only [↓reduceIte]
      have hrew : ∀ θ : Fin K → Bool, prodP θ * (D k1 (θ k1) * D k1 (θ k1)) =
          ∏ k : Fin K, (if k = k1 then p k (θ k) * (D k (θ k)) ^ 2 else p k (θ k)) := fun θ => by
        dsimp only [prodP]
        rw [Finset.prod_eq_mul_prod_diff_singleton (Finset.mem_univ k1) (f := fun k => p k (θ k)),
          Finset.prod_eq_mul_prod_diff_singleton (Finset.mem_univ k1)
            (f := fun k => if k = k1 then p k (θ k) * (D k (θ k)) ^ 2 else p k (θ k))]
        simp only [↓reduceIte]
        have hrest : ∏ k ∈ Finset.univ \ {k1}, (if k = k1 then p k (θ k) * (D k (θ k)) ^ 2 else p k (θ k)) =
            ∏ k ∈ Finset.univ \ {k1}, p k (θ k) :=
          Finset.prod_congr rfl fun k hk => by
            have hne : k ≠ k1 := fun h => (Finset.mem_sdiff.mp hk).2 (Finset.mem_singleton.mpr h)
            simp [hne]
        rw [hrest]; ring
      simp_rw [hrew]
      rw [sum_bool_prod_eq_prod_sum (fun k b => if k = k1 then p k b * (D k b) ^ 2 else p k b),
        Finset.prod_eq_single k1 (fun k _ hk => by simp [hk, hp_sum k]) (fun h => absurd (Finset.mem_univ k1) h)]
      simp only [↓reduceIte]; exact hD_var k1
    · simp only [heq, ↓reduceIte]
      have hrew : ∀ θ : Fin K → Bool, prodP θ * (D k1 (θ k1) * D k2 (θ k2)) =
          ∏ k : Fin K, (if k = k1 then p k (θ k) * D k (θ k)
            else if k = k2 then p k (θ k) * D k (θ k) else p k (θ k)) := fun θ => by
        dsimp only [prodP]
        have hk2_mem : k2 ∈ Finset.univ \ {k1} := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [Ne.symm heq]⟩
        rw [Finset.prod_eq_mul_prod_diff_singleton (Finset.mem_univ k1) (f := fun k => p k (θ k)),
          Finset.prod_eq_mul_prod_diff_singleton hk2_mem (f := fun k => p k (θ k)),
          Finset.prod_eq_mul_prod_diff_singleton (Finset.mem_univ k1)
            (f := fun k => if k = k1 then p k (θ k) * D k (θ k)
              else if k = k2 then p k (θ k) * D k (θ k) else p k (θ k)),
          Finset.prod_eq_mul_prod_diff_singleton hk2_mem
            (f := fun k => if k = k1 then p k (θ k) * D k (θ k)
              else if k = k2 then p k (θ k) * D k (θ k) else p k (θ k))]
        simp only [↓reduceIte, Ne.symm heq]
        have hrest : ∏ k ∈ (Finset.univ \ {k1}) \ {k2},
            (if k = k1 then p k (θ k) * D k (θ k)
             else if k = k2 then p k (θ k) * D k (θ k) else p k (θ k)) =
            ∏ k ∈ (Finset.univ \ {k1}) \ {k2}, p k (θ k) :=
          Finset.prod_congr rfl fun k hk => by
            have hne2 : k ≠ k2 := fun h => (Finset.mem_sdiff.mp hk).2 (Finset.mem_singleton.mpr h)
            have hne1 : k ≠ k1 := fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hk).1).2 (Finset.mem_singleton.mpr h)
            simp [hne1, hne2]
        rw [hrest]; ring
      simp_rw [hrew]
      rw [sum_bool_prod_eq_prod_sum (fun k b => if k = k1 then p k b * D k b
        else if k = k2 then p k b * D k b else p k b)]
      refine Finset.prod_eq_zero (Finset.mem_univ k1) ?_
      simp only [↓reduceIte]; exact hD_mean k1
  have hvar_eq : ∑ θ : Fin K → Bool, prodP θ * (W θ - μ) ^ 2 =
      ∑ k ∈ G, (β k) ^ 2 * (r k * (1 - r k)) := by
    simp_rw [hexp, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k1 hk1 => ?_
    rw [Finset.sum_comm]
    have hinner : ∀ k2 ∈ G, ∑ θ : Fin K → Bool, prodP θ * ((β k1 * β k2) * (D k1 (θ k1) * D k2 (θ k2))) =
        if k1 = k2 then (β k1) ^ 2 * (r k1 * (1 - r k1)) else 0 := fun k2 _ => by
      have hpull : ∀ θ, prodP θ * ((β k1 * β k2) * (D k1 (θ k1) * D k2 (θ k2))) =
          (β k1 * β k2) * (prodP θ * (D k1 (θ k1) * D k2 (θ k2))) := fun _ => by ring
      simp_rw [hpull]
      rw [← Finset.mul_sum, hcross k1 k2]
      split_ifs with h
      · subst h; ring
      · ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq G k1, if_pos hk1]
  rw [hvar_eq]
  dsimp only [μ]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have h1r : 1 - r k ≤ 1 := by linarith only [hr_nn k]
  have hrr : r k * (1 - r k) ≤ r k := mul_le_of_le_one_right (hr_nn k) h1r
  have hβ2 : (β k) ^ 2 ≤ βmax * β k := by rw [sq]; exact mul_le_mul_of_nonneg_right (hβ_le k hk) (hβ_nn k hk)
  calc (β k) ^ 2 * (r k * (1 - r k))
      ≤ (β k) ^ 2 * r k := mul_le_mul_of_nonneg_left hrr (sq_nonneg _)
    _ ≤ (βmax * β k) * r k := mul_le_mul_of_nonneg_right hβ2 (hr_nn k)
    _ = βmax * (β k * r k) := by ring

lemma tail_cond_chebyshev_inner {K : ℕ} (GT : Finset (Fin K)) {R q : ℝ} (hq6 : 6 < q)
    (Δ β L_val est_val : Fin K → ℝ)
    (hΔ0 : ∀ k, 0 ≤ Δ k) (hβ_nn : ∀ k ∈ GT, 0 ≤ β k) (hβ_sum : ∑ k ∈ GT, β k = 1)
    (hβ_max : ∀ k ∈ GT, β k ≤ 2 * Real.exp (-q))
    (hSL_le : ∑ k ∈ GT, β k * |L_val k| ≤ q / 4) :
    let Zind : Fin K → Bool → ℝ := fun k b =>
      if Δ k / 2 ≤ |est_val k - (R / 2 + rsign b * (Δ k / 2))| then 1 else 0
    let W_fn : (Fin K → Bool) → ℝ := fun θ => ∑ k ∈ GT, β k * Zind k (θ k)
    let bigW : (Fin K → Bool) → ℝ := fun θ => if (1 / 4) * Real.exp (-(q / 4)) ≤ W_fn θ then 1 else 0
    (0.82 : ℝ) ≤ ∑ θ : Fin K → Bool, (∏ k : Fin K, postProb (L_val k) (θ k)) * bigW θ := by
  intro Zind W_fn bigW
  let p_z : Fin K → Bool → ℝ := fun k b => postProb (L_val k) b
  let prodP : (Fin K → Bool) → ℝ := fun θ => ∏ k : Fin K, p_z k (θ k)
  let r_z : Fin K → ℝ := fun k => p_z k true * Zind k true + p_z k false * Zind k false
  let μ_z : ℝ := ∑ k ∈ GT, β k * r_z k
  have hr_low : ∀ k ∈ GT, (1 / 2) * Real.exp (-|L_val k|) ≤ r_z k := fun k _ => by
    have hor : Zind k true = 1 ∨ Zind k false = 1 := by
      simp only [Zind, rsign, ↓reduceIte, Bool.false_eq_true]
      by_cases h1 : Δ k / 2 ≤ |est_val k - (R / 2 + 1 * (Δ k / 2))|
      · exact Or.inl (if_pos h1)
      · refine Or.inr (if_pos ?_)
        have hlt := not_le.mp h1
        have hdiff : |(R / 2 + 1 * (Δ k / 2)) - (R / 2 + -1 * (Δ k / 2))| = Δ k := by
          rw [show (R / 2 + 1 * (Δ k / 2)) - (R / 2 + -1 * (Δ k / 2)) = Δ k by ring,
            abs_of_nonneg (hΔ0 k)]
        have htri : Δ k ≤ |est_val k - (R / 2 + 1 * (Δ k / 2))| + |est_val k - (R / 2 + -1 * (Δ k / 2))| := by
          calc Δ k = |(R / 2 + 1 * (Δ k / 2)) - (R / 2 + -1 * (Δ k / 2))| := hdiff.symm
            _ = |((R / 2 + 1 * (Δ k / 2)) - est_val k) + (est_val k - (R / 2 + -1 * (Δ k / 2)))| := by ring_nf
            _ ≤ |(R / 2 + 1 * (Δ k / 2)) - est_val k| + |est_val k - (R / 2 + -1 * (Δ k / 2))| := abs_add_le _ _
            _ = |est_val k - (R / 2 + 1 * (Δ k / 2))| + |est_val k - (R / 2 + -1 * (Δ k / 2))| := by rw [abs_sub_comm]
        linarith only [hlt, htri]
    have hZ_nn : ∀ b, 0 ≤ Zind k b := fun b => by dsimp only [Zind]; split_ifs <;> norm_num
    dsimp only [r_z, p_z]
    rcases hor with hT | hF
    · rw [hT, mul_one]
      linarith only [postProb_ge_half_exp_neg_abs (L_val k) true,
        mul_nonneg (postProb_pos (L_val k) false).le (hZ_nn false)]
    · rw [hF, mul_one]
      linarith only [postProb_ge_half_exp_neg_abs (L_val k) false,
        mul_nonneg (postProb_pos (L_val k) true).le (hZ_nn true)]
  have hμ_low : (1 / 2) * Real.exp (-(q / 4)) ≤ μ_z := by
    have hjens := convexOn_exp.map_sum_le (t := GT) (w := β) (p := fun k => -|L_val k|)
      hβ_nn hβ_sum (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at hjens
    have hsum_neg : ∑ k ∈ GT, β k * (-|L_val k|) = -(∑ k ∈ GT, β k * |L_val k|) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hsum_neg] at hjens
    calc (1 / 2) * Real.exp (-(q / 4))
        ≤ (1 / 2) * Real.exp (-(∑ k ∈ GT, β k * |L_val k|)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hSL_le)) (by norm_num)
      _ ≤ (1 / 2) * ∑ k ∈ GT, β k * Real.exp (-|L_val k|) :=
          mul_le_mul_of_nonneg_left hjens (by norm_num)
      _ = ∑ k ∈ GT, β k * ((1 / 2) * Real.exp (-|L_val k|)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ μ_z := Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hr_low k hk) (hβ_nn k hk)
  have hμ_pos : 0 < μ_z := lt_of_lt_of_le (by positivity) hμ_low
  have hvar_le : ∑ θ : Fin K → Bool, prodP θ * (W_fn θ - μ_z) ^ 2 ≤ (2 * Real.exp (-q)) * μ_z :=
    finite_product_bernoulli_chebyshev GT p_z (fun k b => (postProb_pos _ _).le)
      (fun k => postProb_sum_one _) Zind (fun k b => by dsimp only [Zind]; split_ifs <;> simp)
      β hβ_nn hβ_max (by positivity)
  have hfail_le : ∑ θ : Fin K → Bool, prodP θ * (1 - bigW θ) ≤ 0.18 := by
    have hterm : ∀ θ : Fin K → Bool,
        prodP θ * (1 - bigW θ) ≤ prodP θ * ((W_fn θ - μ_z) ^ 2 / (μ_z / 2) ^ 2) := fun θ => by
      refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun k _ => (postProb_pos _ _).le)
      dsimp only [bigW]; split_ifs with hge
      · rw [sub_self]; exact div_nonneg (sq_nonneg _) (sq_nonneg _)
      · rw [sub_zero, one_le_div (sq_pos_of_pos (by linarith only [hμ_pos]))]
        have hlt : W_fn θ < μ_z / 2 := lt_of_lt_of_le (not_le.mp hge) (by linarith only [hμ_low])
        nlinarith only [hlt, hμ_pos]
    have hsum_cheb : ∑ θ : Fin K → Bool, prodP θ * (1 - bigW θ) ≤ 16 * Real.exp (-(3 * q / 4)) := by
      calc ∑ θ : Fin K → Bool, prodP θ * (1 - bigW θ)
          ≤ ∑ θ : Fin K → Bool, prodP θ * ((W_fn θ - μ_z) ^ 2 / (μ_z / 2) ^ 2) := Finset.sum_le_sum fun θ _ => hterm θ
        _ = (∑ θ : Fin K → Bool, prodP θ * (W_fn θ - μ_z) ^ 2) / (μ_z / 2) ^ 2 := by
            rw [Finset.sum_congr rfl fun θ _ => (mul_div_assoc (prodP θ) ((W_fn θ - μ_z) ^ 2) ((μ_z / 2) ^ 2)).symm,
              ← Finset.sum_div]
        _ ≤ ((2 * Real.exp (-q)) * μ_z) / (μ_z / 2) ^ 2 := div_le_div_of_nonneg_right hvar_le (sq_nonneg _)
        _ = 8 * Real.exp (-q) / μ_z := by field_simp; ring
        _ ≤ 8 * Real.exp (-q) / ((1 / 2) * Real.exp (-(q / 4))) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hμ_low
        _ = 16 * Real.exp (-(3 * q / 4)) := by
            rw [show 8 * Real.exp (-q) / ((1 / 2) * Real.exp (-(q / 4))) =
                16 * (Real.exp (-q) / Real.exp (-(q / 4))) by ring, ← Real.exp_sub]
            congr 2; ring
    have hexp45 : Real.exp (-(3 * q / 4)) ≤ Real.exp (-4.5 : ℝ) :=
      Real.exp_le_exp.mpr (by linarith only [hq6])
    linarith only [hsum_cheb, hexp45, exp_neg_four_half_lt]
  have hsum1 : ∑ θ : Fin K → Bool, prodP θ = 1 := by
    dsimp only [prodP]; rw [sum_bool_prod_eq_prod_sum]; simp [p_z, postProb_sum_one]
  have hsplit : (∑ θ : Fin K → Bool, prodP θ * (1 - bigW θ)) +
      (∑ θ : Fin K → Bool, prodP θ * bigW θ) = 1 := by
    rw [← Finset.sum_add_distrib]
    calc ∑ θ : Fin K → Bool, (prodP θ * (1 - bigW θ) + prodP θ * bigW θ)
        = ∑ θ : Fin K → Bool, prodP θ := Finset.sum_congr rfl fun _ _ => by ring
      _ = 1 := hsum1
  change (0.82 : ℝ) ≤ ∑ θ : Fin K → Bool, prodP θ * bigW θ
  linarith only [hfail_le, hsplit]

lemma tail_const_from_W {B q ST SGT DGT Wval : ℝ}
    (hBpos : 0 < B) (hq6 : 6 < q) (hST_pos : 0 < ST) (hSGT_gt : ST / 2 < SGT)
    (hDGT_eq : DGT = (0.04 * Real.sqrt (q / B) * Real.sqrt ST) ^ q * SGT)
    (hz : (1 / 4) * Real.exp (-(q / 4)) ≤ Wval) :
    (0.011 : ℝ) * (Real.sqrt (q / B) * ST ^ ((q + 2) / (2 * q))) ≤
      (1 / 2) * (DGT * Wval) ^ (1 / q) := by
  have hqpos : 0 < q := by linarith only [hq6]
  have hSGT_pos : 0 < SGT := by linarith only [hST_pos, hSGT_gt]
  have hDGT_pos : 0 < DGT := by rw [hDGT_eq]; positivity
  have hDGT_low : (0.04 * Real.sqrt (q / B) * Real.sqrt ST) ^ q * (ST / 2) ≤ DGT := by
    rw [hDGT_eq]; exact mul_le_mul_of_nonneg_left hSGT_gt.le (by positivity)
  have hprod_low : (0.04 * Real.sqrt (q / B) * Real.sqrt ST) ^ q * ((1 / 8) * Real.exp (-(q / 4)) * ST) ≤
      DGT * ((1 / 4) * Real.exp (-(q / 4))) := by
    calc _ = ((0.04 * Real.sqrt (q / B) * Real.sqrt ST) ^ q * (ST / 2)) * ((1 / 4) * Real.exp (-(q / 4))) := by ring
      _ ≤ DGT * ((1 / 4) * Real.exp (-(q / 4))) := mul_le_mul_of_nonneg_right hDGT_low (by positivity)
  have hpow_eval : ((0.04 * Real.sqrt (q / B) * Real.sqrt ST) ^ q * ((1 / 8) * Real.exp (-(q / 4)) * ST)) ^ (1 / q) =
      0.04 * (1 / 8 : ℝ) ^ (1 / q) * Real.exp (-(1 / 4 : ℝ)) * (Real.sqrt (q / B) * ST ^ ((q + 2) / (2 * q))) := by
    rw [mul_rpow (by positivity) (by positivity), mul_rpow (by positivity) hST_pos.le,
      mul_rpow (by norm_num) (Real.exp_pos _).le, ← rpow_mul (by positivity),
      mul_one_div_cancel hqpos.ne', rpow_one, ← Real.exp_mul,
      show -(q / 4) * (1 / q) = -(1 / 4 : ℝ) by field_simp, Real.sqrt_eq_rpow ST]
    have hSTexp : ST ^ (1 / (2 : ℝ)) * ST ^ (1 / q) = ST ^ ((q + 2) / (2 * q)) := by
      rw [← rpow_add hST_pos]; congr 1; field_simp
    calc 0.04 * Real.sqrt (q / B) * ST ^ (1 / (2 : ℝ)) *
          ((1 / 8 : ℝ) ^ (1 / q) * Real.exp (-(1 / 4 : ℝ)) * ST ^ (1 / q))
        = 0.04 * (1 / 8 : ℝ) ^ (1 / q) * Real.exp (-(1 / 4 : ℝ)) *
            (Real.sqrt (q / B) * (ST ^ (1 / (2 : ℝ)) * ST ^ (1 / q))) := by ring
      _ = _ := by rw [hSTexp]
  have h8_gt : (1 / Real.sqrt 2 : ℝ) ≤ (1 / 8 : ℝ) ^ (1 / q) := by
    have h1 : (1 / q : ℝ) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) hq6.le
    have h2 : (1 / 8 : ℝ) ^ (1 / (6 : ℝ)) = 1 / Real.sqrt 2 := by
      rw [show (1 / 8 : ℝ) = (8 : ℝ)⁻¹ from one_div 8, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 8),
        one_div (Real.sqrt 2), inv_inj]
      have h8eq : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
      rw [h8eq, ← rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_eq_rpow]
      congr 1; norm_num
    rw [← h2]
    exact rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h1
  have he14_gt : (1 / 1.2841 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
    rw [Real.exp_neg, one_div, inv_le_inv₀ (by norm_num : (0 : ℝ) < 1.2841) (Real.exp_pos _)]
    have hsq : (Real.exp (1 / 4 : ℝ)) ^ 2 = Real.exp (1 / 2 : ℝ) := by
      rw [← Real.exp_nat_mul]; norm_num
    nlinarith only [hsq, exp_half_lt, Real.exp_pos (1 / 4 : ℝ)]
  have hsq2_lt : Real.sqrt 2 < 1.4143 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hc_ge : (0.011 : ℝ) ≤ (1 / 2) * (0.04 * (1 / Real.sqrt 2) * (1 / 1.2841)) := by
    have h1 : (1 / 1.4143 : ℝ) ≤ 1 / Real.sqrt 2 :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by norm_num)) hsq2_lt.le
    linarith only [h1]
  have hc_le2 : (1 / 2) * (0.04 * (1 / Real.sqrt 2) * (1 / 1.2841)) ≤
      (1 / 2) * (0.04 * (1 / 8 : ℝ) ^ (1 / q) * Real.exp (-(1 / 4 : ℝ))) := by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine mul_le_mul (mul_le_mul_of_nonneg_left h8_gt (by norm_num)) he14_gt
      (by norm_num) (by positivity)
  have hconst_gt : (0.011 : ℝ) * (Real.sqrt (q / B) * ST ^ ((q + 2) / (2 * q))) ≤
      (1 / 2) * (DGT * ((1 / 4) * Real.exp (-(q / 4)))) ^ (1 / q) := by
    calc (0.011 : ℝ) * (Real.sqrt (q / B) * ST ^ ((q + 2) / (2 * q)))
        ≤ ((1 / 2) * (0.04 * (1 / 8 : ℝ) ^ (1 / q) * Real.exp (-(1 / 4 : ℝ)))) *
            (Real.sqrt (q / B) * ST ^ ((q + 2) / (2 * q))) :=
          mul_le_mul_of_nonneg_right (le_trans hc_ge hc_le2) (by positivity)
      _ = (1 / 2) * ((0.04 * Real.sqrt (q / B) * Real.sqrt ST) ^ q *
            ((1 / 8) * Real.exp (-(q / 4)) * ST)) ^ (1 / q) := by rw [hpow_eval]; ring
      _ ≤ (1 / 2) * (DGT * ((1 / 4) * Real.exp (-(q / 4)))) ^ (1 / q) :=
          mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) hprod_low (by positivity)) (by norm_num)
  have hmon : (1 / 2) * (DGT * ((1 / 4) * Real.exp (-(q / 4)))) ^ (1 / q) ≤
      (1 / 2) * (DGT * Wval) ^ (1 / q) :=
    mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left hz hDGT_pos.le) (by positivity)) (by norm_num)
  exact le_trans hconst_gt hmon

lemma tail_logodds_markov {K J : ℕ} (hJ : 0 < J) {R B q ST SGT : ℝ}
    (hR : 0 < R) (hBpos : 0 < B) (hq1 : 1 ≤ q) (hST_pos : 0 < ST) (hSGT_gt : ST / 2 < SGT)
    {c : Fin J → ℝ} (hc : ∀ j, 0 < c j)
    {σ2 : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ2 k j) (hσ8 : ∀ k j, σ2 k j ≤ R ^ 2 / 8)
    (GT : Finset (Fin K))
    {Δ : Fin K → ℝ} (hΔ0 : ∀ k, 0 ≤ Δ k) (hΔR : ∀ k, Δ k ≤ R / Real.sqrt 2)
    (hΔ_on : ∀ k ∈ GT, Δ k = 0.04 * Real.sqrt (q / B) * (wVec hJ c σ2 k) ^ (1 / (q + 2)) * Real.sqrt ST)
    (A : AdaptiveAlg K J B c hJ)
    (hβ_sum : ∑ k ∈ GT, (wVec hJ c σ2 k) ^ (q / (q + 2)) / SGT = 1) :
    let μ_bar := avgTrajLaw hR hσ hσ8 hΔ0 hΔR A
    let β : Fin K → ℝ := fun k => (wVec hJ c σ2 k) ^ (q / (q + 2)) / SGT
    (3 / 4 : ℝ) < μ_bar.real {z | ∑ k ∈ GT, β k * |logOddsCoord R σ2 Δ A k z| ≤ q / 4} := by
  intro μ_bar β
  haveI : IsProbabilityMeasure μ_bar := avgTrajLaw_isProb hR hσ hσ8 hΔ0 hΔR A
  set w := wVec hJ c σ2
  have hw_pos : ∀ k, 0 < w k := fun k => wVec_pos hJ hc hσ k
  have hqpos : 0 < q := by linarith only [hq1]
  have hSGT_pos : 0 < SGT := by linarith only [hST_pos, hSGT_gt]
  set α := q / (q + 2)
  have hβ_nn : ∀ k ∈ GT, 0 ≤ β k := fun k _ => div_nonneg (rpow_nonneg (hw_pos k).le _) hSGT_pos.le
  let b_bar : Fin K → ℝ := fun k => ∑ j : Fin J, c j * ∫ z, queryCount A k j z ∂μ_bar
  have hb_sum : ∑ k : Fin K, b_bar k ≤ B := sum_expected_spend_le_B A μ_bar
  have hb_nn : ∀ k, 0 ≤ b_bar k := fun k =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hc j).le (integral_nonneg (queryCount_nonneg A k j))
  let S_L : A.Ω × (Fin (Tmax hJ B c) → ℝ) → ℝ := fun z =>
    ∑ k ∈ GT, β k * |logOddsCoord R σ2 Δ A k z|
  have hSL_meas : Measurable S_L := Finset.measurable_sum GT fun k _ =>
    measurable_const.mul (continuous_abs.measurable.comp (measurable_logOddsCoord R σ2 Δ A k))
  have hSL_nn : ∀ z, 0 ≤ S_L z := fun z => Finset.sum_nonneg fun k hk => mul_nonneg (hβ_nn k hk) (abs_nonneg _)
  have hL_int : ∀ k ∈ GT, Integrable (fun z => β k * |logOddsCoord R σ2 Δ A k z|) μ_bar := fun k hk => by
    let ellMax : ℝ := ∑ j : Fin J, |symEll (σ2 k j) (Δ k)|
    refine Integrable.of_bound (measurable_const.mul
      (continuous_abs.measurable.comp (measurable_logOddsCoord R σ2 Δ A k))).aestronglyMeasurable
      (β k * ((Tmax hJ B c : ℝ) * ellMax)) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hβ_nn k hk), abs_abs]
    refine mul_le_mul_of_nonneg_left ?_ (hβ_nn k hk)
    unfold logOddsCoord cumStep
    calc |∑ s : Fin (Tmax hJ B c), (match A.query s (z.1, prefixOf s.1 s.2.le z.2) with
            | .stop => (0 : ℝ)
            | .ask k' j => if k' = k then symEll (σ2 k j) (Δ k) * symXi R (σ2 k j) (Δ k) (z.2 s) else 0)|
        ≤ ∑ s : Fin (Tmax hJ B c), |(match A.query s (z.1, prefixOf s.1 s.2.le z.2) with
            | .stop => (0 : ℝ)
            | .ask k' j => if k' = k then symEll (σ2 k j) (Δ k) * symXi R (σ2 k j) (Δ k) (z.2 s) else 0)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s : Fin (Tmax hJ B c), ellMax := Finset.sum_le_sum fun s _ => by
          cases A.query s (z.1, prefixOf s.1 s.2.le z.2) with
          | stop => simp only [abs_zero]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
          | ask k' j =>
            by_cases hkk : k' = k
            · simp only [hkk, ↓reduceIte, abs_mul]
              have hx : |symXi R (σ2 k j) (Δ k) (z.2 s)| = 1 := by unfold symXi; split_ifs <;> norm_num
              rw [hx, mul_one]
              exact Finset.single_le_sum (f := fun j' => |symEll (σ2 k j') (Δ k)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
            · simp only [hkk, ↓reduceIte, abs_zero]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
      _ = (Tmax hJ B c : ℝ) * ellMax := by simp
  have hESL_lt : ∫ z, S_L z ∂μ_bar < 0.0582 * q := by
    dsimp only [S_L]
    rw [integral_finset_sum GT hL_int]
    have hpt : ∀ k ∈ GT, β k * (b_bar k * (Δ k) ^ 2 / w k) = ((0.04 : ℝ) ^ 2 * q * ST / (B * SGT)) * b_bar k := fun k hk => by
      dsimp only [β]
      rw [hΔ_on k hk, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hqpos.le hBpos.le), Real.sq_sqrt hST_pos.le,
        ← rpow_natCast ((w k) ^ (1 / (q + 2))) 2, ← rpow_mul (hw_pos k).le]
      have hadd : (w k) ^ α * (w k) ^ (1 / (q + 2) * ((2 : ℕ) : ℝ)) = w k := by
        rw [← rpow_add (hw_pos k), show α + 1 / (q + 2) * ((2 : ℕ) : ℝ) = (1 : ℝ) by
          dsimp only [α]; push_cast; field_simp, rpow_one]
      have hwk_ne : w k ≠ 0 := (hw_pos k).ne'
      have hSGT_ne : SGT ≠ 0 := hSGT_pos.ne'
      have hB_ne : B ≠ 0 := hBpos.ne'
      calc (w k) ^ α / SGT * (b_bar k * ((0.04 : ℝ) ^ 2 * (q / B) * (w k) ^ (1 / (q + 2) * ((2 : ℕ) : ℝ)) * ST) / w k)
          = ((0.04 : ℝ) ^ 2 * q * ST / (B * SGT)) * b_bar k *
              (((w k) ^ α * (w k) ^ (1 / (q + 2) * ((2 : ℕ) : ℝ))) / w k) := by ring
        _ = ((0.04 : ℝ) ^ 2 * q * ST / (B * SGT)) * b_bar k * (w k / w k) := by rw [hadd]
        _ = ((0.04 : ℝ) ^ 2 * q * ST / (B * SGT)) * b_bar k := by rw [div_self hwk_ne, mul_one]
    have hquad_sum : ∑ k ∈ GT, β k * (b_bar k * (Δ k) ^ 2 / w k) < 2 * (0.04 : ℝ) ^ 2 * q := by
      rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
      have hbG : ∑ k ∈ GT, b_bar k ≤ B :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ GT) fun k _ _ => hb_nn k) hb_sum
      calc ((0.04 : ℝ) ^ 2 * q * ST / (B * SGT)) * ∑ k ∈ GT, b_bar k
          ≤ ((0.04 : ℝ) ^ 2 * q * ST / (B * SGT)) * B := mul_le_mul_of_nonneg_left hbG (by positivity)
        _ = ((0.04 : ℝ) ^ 2 * q) * (ST / SGT) := by field_simp
        _ < ((0.04 : ℝ) ^ 2 * q) * 2 := mul_lt_mul_of_pos_left ((div_lt_iff₀ hSGT_pos).mpr (by linarith only [hSGT_gt])) (by positivity)
        _ = 2 * (0.04 : ℝ) ^ 2 * q := by ring
    have hcs := sum_mul_sqrt_le_sqrt_sum GT hβ_nn hβ_sum (u := fun k => b_bar k * (Δ k) ^ 2 / w k)
      (fun k _ => div_nonneg (mul_nonneg (hb_nn k) (sq_nonneg _)) (hw_pos k).le)
    have hterm : ∀ k ∈ GT, ∫ z, β k * |logOddsCoord R σ2 Δ A k z| ∂μ_bar ≤
        (1 / 2) * (β k * (b_bar k * (Δ k) ^ 2 / w k)) + β k * Real.sqrt (b_bar k * (Δ k) ^ 2 / w k) := fun k hk => by
      rw [integral_const_mul]
      have hL3 := lemma_L3_part4 hJ hc hσ hσ8 hΔ0 hΔR hR A k
      dsimp only at hL3
      have h1 := mul_le_mul_of_nonneg_left hL3 (hβ_nn k hk)
      have hrew : β k * (b_bar k * (Δ k) ^ 2 / (2 * w k) + Real.sqrt (b_bar k * (Δ k) ^ 2 / w k)) =
          (1 / 2) * (β k * (b_bar k * (Δ k) ^ 2 / w k)) + β k * Real.sqrt (b_bar k * (Δ k) ^ 2 / w k) := by ring
      linarith only [h1, hrew]
    have hsq2_lt : Real.sqrt 2 < 1.415 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsqq_le : Real.sqrt q ≤ q := by
      have : q ≤ q ^ 2 := by nlinarith only [hq1]
      exact Real.sqrt_le_iff.mpr ⟨hqpos.le, this⟩
    have hsqrt_bd : Real.sqrt (2 * (0.04 : ℝ) ^ 2 * q) ≤ 1.415 * 0.04 * q := by
      rw [show 2 * (0.04 : ℝ) ^ 2 * q = 2 * ((0.04 : ℝ) ^ 2 * q) by ring, Real.sqrt_mul (by norm_num),
        Real.sqrt_mul (sq_nonneg (0.04 : ℝ)), Real.sqrt_sq (by norm_num)]
      have h1 : Real.sqrt 2 * (0.04 : ℝ) ≤ 1.415 * 0.04 := mul_le_mul_of_nonneg_right hsq2_lt.le (by norm_num)
      calc Real.sqrt 2 * (0.04 * Real.sqrt q) = (Real.sqrt 2 * 0.04) * Real.sqrt q := by ring
        _ ≤ (1.415 * 0.04) * q := mul_le_mul h1 hsqq_le (Real.sqrt_nonneg _) (by norm_num)
        _ = 1.415 * 0.04 * q := by ring
    calc ∑ k ∈ GT, ∫ z, β k * |logOddsCoord R σ2 Δ A k z| ∂μ_bar
        ≤ ∑ k ∈ GT, ((1 / 2) * (β k * (b_bar k * (Δ k) ^ 2 / w k)) + β k * Real.sqrt (b_bar k * (Δ k) ^ 2 / w k)) :=
          Finset.sum_le_sum hterm
      _ = (1 / 2) * ∑ k ∈ GT, β k * (b_bar k * (Δ k) ^ 2 / w k) +
          ∑ k ∈ GT, β k * Real.sqrt (b_bar k * (Δ k) ^ 2 / w k) := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (1 / 2) * ∑ k ∈ GT, β k * (b_bar k * (Δ k) ^ 2 / w k) +
          Real.sqrt (∑ k ∈ GT, β k * (b_bar k * (Δ k) ^ 2 / w k)) := add_le_add_left hcs _
      _ < (1 / 2) * (2 * (0.04 : ℝ) ^ 2 * q) + Real.sqrt (2 * (0.04 : ℝ) ^ 2 * q) :=
          add_lt_add (mul_lt_mul_of_pos_left hquad_sum (by norm_num))
            (Real.sqrt_lt_sqrt (Finset.sum_nonneg fun k hk => mul_nonneg (hβ_nn k hk)
              (div_nonneg (mul_nonneg (hb_nn k) (sq_nonneg _)) (hw_pos k).le)) hquad_sum)
      _ ≤ (0.04 : ℝ) ^ 2 * q + 1.415 * 0.04 * q := by linarith only [hsqrt_bd]
      _ = 0.0582 * q := by ring
  let G_ev : Set (A.Ω × (Fin (Tmax hJ B c) → ℝ)) := {z | S_L z ≤ q / 4}
  have hGev_meas : MeasurableSet G_ev := measurableSet_le hSL_meas measurable_const
  have hcompl : G_evᶜ = {z | q / 4 < S_L z} := by ext z; simp [G_ev, not_le]
  have hmark := markov_real' (μ := μ_bar) (t := q / 4) (integrable_finset_sum GT hL_int)
    (ae_of_all _ hSL_nn) (by linarith only [hqpos])
  have hlt : μ_bar.real G_evᶜ < 1 / 4 := by
    rw [hcompl]
    calc μ_bar.real {z | q / 4 < S_L z} ≤ (∫ z, S_L z ∂μ_bar) / (q / 4) := hmark
      _ < (0.0582 * q) / (q / 4) := div_lt_div_of_pos_right hESL_lt (by linarith only [hqpos])
      _ = 0.2328 := by field_simp; ring
      _ < 1 / 4 := by norm_num
  have hsum := prob_real_compl (μ := μ_bar) hGev_meas
  linarith only [hlt, hsum]

theorem lower_bound_exp_tail {K J : ℕ} (hK : 0 < K) (hJ : 0 < J)
    {R B δ q : ℝ} (hR : 0 < R) (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hq1 : 1 ≤ q) (hq6 : 6 < q)
    {c : Fin J → ℝ} (hc : ∀ j, 0 < c j)
    {σ2 : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ2 k j) (hσ8 : ∀ k j, σ2 k j ≤ R ^ 2 / 8)
    (perm : Equiv.Perm (Fin K)) (hanti : Antitone (wVec hJ c σ2 ∘ perm))
    (hB : LargeBudget hJ (.finite q hq1) δ B c σ2 perm)
    (hm_ltK : Nat.floor (Real.exp q) < K)
    (hST_big : Real.exp q * (wVec hJ c σ2 (perm ⟨Nat.floor (Real.exp q), hm_ltK⟩)) ^ (q / (q + 2)) <
      ∑ i ∈ tailIdx (K := K) (Nat.floor (Real.exp q)), (wVec hJ c σ2 (perm i)) ^ (q / (q + 2))) :
    0.011 * (E_tail q (wVec hJ c σ2) perm (Nat.floor (Real.exp q)) / Real.sqrt B) ≤
      Q_minimax hJ R B c σ2 (.finite q hq1) δ := by
  classical
  have hBpos : 0 < B := largeBudget_pos hK hJ hδ0 hδ4 hc σ2 (.finite q hq1) perm hB
  have hqpos : 0 < q := by linarith
  set w := wVec hJ c σ2
  have hw_pos : ∀ k, 0 < w k := fun k => wVec_pos hJ hc hσ k
  set m := Nat.floor (Real.exp q)
  set T := (tailIdx (K := K) m).image perm
  set α := q / (q + 2)
  set ST := ∑ k ∈ T, (w k) ^ α
  have hST_eq : ST = ∑ i ∈ tailIdx (K := K) m, (w (perm i)) ^ α :=
    Finset.sum_image (fun _ _ _ _ h => perm.injective h)
  have hST_pos : 0 < ST := by
    rw [hST_eq]
    exact lt_trans (mul_pos (Real.exp_pos q) (rpow_pos_of_pos (hw_pos _) _)) hST_big
  have hlam_tail : ∀ i ∈ tailIdx (K := K) m, lam (.finite q hq1) i.1 = q := fun i hi => by
    have hmi : m ≤ i.1 := (Finset.mem_filter.mp hi).2
    have hexp_lt : Real.exp q < (i.1 : ℝ) + 1 := by
      have h1 : Real.exp q < (m : ℝ) + 1 := Nat.lt_floor_add_one (Real.exp q)
      have h2 : (m : ℝ) ≤ (i.1 : ℝ) := Nat.cast_le.mpr hmi
      linarith
    have hq_lt : q < Real.log (Real.exp 1 * ((i.1 : ℝ) + 1)) := by
      rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
      have h1 : q < Real.log ((i.1 : ℝ) + 1) := (Real.lt_log_iff_exp_lt (by positivity)).mpr hexp_lt
      linarith
    exact min_eq_left hq_lt.le
  -- Safe-subset truncation on T
  set c0 : ℝ := 0.04
  let Δtilde : Fin K → ℝ := fun k => c0 * Real.sqrt (q / B) * (w k) ^ (1 / (q + 2)) * Real.sqrt ST
  let GT : Finset (Fin K) := T.filter (fun k => Δtilde k ≤ R / Real.sqrt 2)
  let UT : Finset (Fin K) := T.filter (fun k => ¬ Δtilde k ≤ R / Real.sqrt 2)
  have hSUT_lt : ∑ k ∈ UT, (w k) ^ α < ST / 2 := by
    have hterm : ∀ k ∈ UT, (w k) ^ α ≤ (c0 ^ 2 * q * ST / (4 * B)) * cStar hJ c σ2 k := fun k hk => by
      have hgt : R / Real.sqrt 2 < Δtilde k := not_le.mp (Finset.mem_filter.mp hk).2
      have hsq : R ^ 2 / 2 < (Δtilde k) ^ 2 := by
        have h1 := pow_lt_pow_left₀ hgt (div_nonneg hR.le (Real.sqrt_nonneg 2)) (by norm_num : 2 ≠ 0)
        rwa [div_pow, Real.sq_sqrt (by norm_num)] at h1
      have hΔ2_eq : (Δtilde k) ^ 2 = (c0 ^ 2 * q / B) * (w k) ^ (2 / (q + 2)) * ST := by
        dsimp only [Δtilde]
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hqpos.le hBpos.le), Real.sq_sqrt hST_pos.le,
          ← rpow_natCast ((w k) ^ (1 / (q + 2))) 2, ← rpow_mul (hw_pos k).le]
        push_cast
        rw [show (1 / (q + 2)) * (2 : ℝ) = 2 / (q + 2) by ring]
        ring
      rw [hΔ2_eq] at hsq
      have hmul := mul_lt_mul_of_pos_left hsq (rpow_pos_of_pos (hw_pos k) α)
      have hadd : (w k) ^ α * (w k) ^ (2 / (q + 2)) = w k := by
        rw [← rpow_add (hw_pos k), show α + 2 / (q + 2) = (1 : ℝ) by dsimp only [α]; field_simp, rpow_one]
      have hstep : (w k) ^ α * (R ^ 2 / 2) < (c0 ^ 2 * q * ST / B) * w k := by
        calc (w k) ^ α * (R ^ 2 / 2) < (w k) ^ α * ((c0 ^ 2 * q / B) * (w k) ^ (2 / (q + 2)) * ST) := hmul
          _ = (c0 ^ 2 * q * ST / B) * ((w k) ^ α * (w k) ^ (2 / (q + 2))) := by ring
          _ = (c0 ^ 2 * q * ST / B) * w k := by rw [hadd]
      have hwk := wVec_le_mul_Rsq_div_eight hJ hc hσ8 k
      have hle1 : (w k) ^ α * (R ^ 2 / 2) ≤ (c0 ^ 2 * q * ST / B) * ((R ^ 2 / 8) * cStar hJ c σ2 k) :=
        le_trans hstep.le (mul_le_mul_of_nonneg_left hwk (by positivity))
      have hrew : (c0 ^ 2 * q * ST / B) * ((R ^ 2 / 8) * cStar hJ c σ2 k) =
          ((c0 ^ 2 * q * ST / (4 * B)) * cStar hJ c σ2 k) * (R ^ 2 / 2) := by ring
      rw [hrew] at hle1
      exact le_of_mul_le_mul_right hle1 (by positivity)
    have hsum_cT : q * ∑ k ∈ T, cStar hJ c σ2 k ≤ B / 520 := by
      have h1 : q * ∑ k ∈ T, cStar hJ c σ2 k = ∑ i ∈ tailIdx (K := K) m, cStar hJ c σ2 (perm i) * lam (.finite q hq1) i.1 := by
        rw [Finset.sum_image (fun _ _ _ _ h => perm.injective h), Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => by rw [hlam_tail i hi, mul_comm]
      rw [h1]
      have h2 : ∑ i ∈ tailIdx (K := K) m, cStar hJ c σ2 (perm i) * lam (.finite q hq1) i.1 ≤
          ∑ i : Fin K, cStar hJ c σ2 (perm i) * (lam (.finite q hq1) i.1 + Real.log (1 / δ)) := by
        refine le_trans (Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (by linarith [log_inv_delta_pos hδ0 hδ4]) (cStar_pos hJ hc σ2 _).le)
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
            mul_nonneg (cStar_pos hJ hc σ2 _).le (by linarith [one_le_lam (.finite q hq1) i.1, log_inv_delta_pos hδ0 hδ4]))
      unfold LargeBudget at hB; linarith
    calc ∑ k ∈ UT, (w k) ^ α ≤ ∑ k ∈ UT, (c0 ^ 2 * q * ST / (4 * B)) * cStar hJ c σ2 k := Finset.sum_le_sum hterm
      _ = (c0 ^ 2 * ST / (4 * B)) * (q * ∑ k ∈ UT, cStar hJ c σ2 k) := by rw [← Finset.mul_sum]; ring
      _ ≤ (c0 ^ 2 * ST / (4 * B)) * (q * ∑ k ∈ T, cStar hJ c σ2 k) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ T) fun _ _ _ => (cStar_pos hJ hc σ2 _).le)
            hqpos.le) (by positivity)
      _ ≤ (c0 ^ 2 * ST / (4 * B)) * (B / 520) := mul_le_mul_of_nonneg_left hsum_cT (by positivity)
      _ = (c0 ^ 2 / (4 * 520)) * ST := by field_simp
      _ < ST / 2 := by dsimp only [c0]; linarith
  set SGT := ∑ k ∈ GT, (w k) ^ α
  have hSGT_gt : ST / 2 < SGT := by
    have hpart : SGT + ∑ k ∈ UT, (w k) ^ α = ST :=
      Finset.sum_filter_add_sum_filter_not T (fun k => Δtilde k ≤ R / Real.sqrt 2) _
    linarith
  have hSGT_pos : 0 < SGT := by linarith
  let Δ : Fin K → ℝ := fun k => if k ∈ GT then Δtilde k else 0
  have hΔ0 : ∀ k, 0 ≤ Δ k := fun k => by
    dsimp only [Δ, Δtilde]; split_ifs
    · exact mul_nonneg (mul_nonneg (by positivity) (rpow_nonneg (hw_pos k).le _)) (Real.sqrt_nonneg _)
    · exact le_rfl
  have hΔR : ∀ k, Δ k ≤ R / Real.sqrt 2 := fun k => by
    dsimp only [Δ]; split_ifs with hk
    · exact (Finset.mem_filter.mp hk).2
    · exact div_nonneg hR.le (Real.sqrt_nonneg 2)
  let β : Fin K → ℝ := fun k => (w k) ^ α / SGT
  have hβ_nn : ∀ k ∈ GT, 0 ≤ β k := fun k _ => div_nonneg (rpow_nonneg (hw_pos k).le _) hSGT_pos.le
  have hβ_sum : ∑ k ∈ GT, β k = 1 := by dsimp only [β]; rw [← Finset.sum_div]; exact div_self hSGT_pos.ne'
  have hβ_max : ∀ k ∈ GT, β k ≤ 2 * Real.exp (-q) := fun k hk => by
    have hkT : k ∈ T := (Finset.mem_filter.mp hk).1
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hkT
    have hmi : (⟨m, hm_ltK⟩ : Fin K) ≤ i := Fin.mk_le_mk.mpr (Finset.mem_filter.mp hi).2
    have hw_le : w (perm i) ≤ w (perm ⟨m, hm_ltK⟩) := hanti hmi
    have hα_nn : 0 ≤ α := div_nonneg hqpos.le (by linarith only [hqpos])
    have hwα_le : (w (perm i)) ^ α ≤ (w (perm ⟨m, hm_ltK⟩)) ^ α :=
      rpow_le_rpow (hw_pos _).le hw_le hα_nn
    have hbig : (w (perm ⟨m, hm_ltK⟩)) ^ α < ST * Real.exp (-q) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos q), mul_comm, hST_eq]
      exact hST_big
    dsimp only [β]
    calc (w (perm i)) ^ α / SGT ≤ (w (perm ⟨m, hm_ltK⟩)) ^ α / (ST / 2) :=
          div_le_div₀ (rpow_nonneg (hw_pos _).le _) hwα_le (by positivity) hSGT_gt.le
      _ ≤ (ST * Real.exp (-q)) / (ST / 2) := div_le_div_of_nonneg_right hbig.le (by positivity)
      _ = 2 * Real.exp (-q) := by field_simp
  set DGT := ∑ k ∈ GT, (Δ k) ^ q
  have hΔq_eq : ∀ k ∈ GT, (Δ k) ^ q = (c0 * Real.sqrt (q / B) * Real.sqrt ST) ^ q * (w k) ^ α := fun k hk => by
    dsimp only [Δ]; rw [if_pos hk]; dsimp only [Δtilde]
    rw [show c0 * Real.sqrt (q / B) * (w k) ^ (1 / (q + 2)) * Real.sqrt ST =
        (c0 * Real.sqrt (q / B) * Real.sqrt ST) * (w k) ^ (1 / (q + 2)) by ring,
      mul_rpow (by positivity) (rpow_nonneg (hw_pos k).le _), ← rpow_mul (hw_pos k).le]
    congr 2; dsimp only [α]; ring
  have hDGT_eq : DGT = (c0 * Real.sqrt (q / B) * Real.sqrt ST) ^ q * SGT := by
    dsimp only [DGT]; rw [Finset.sum_congr rfl hΔq_eq, ← Finset.mul_sum]
  have hDGT_pos : 0 < DGT := by rw [hDGT_eq]; positivity
  refine le_Q_minimax hJ hR hBpos.le hδ0.le fun r hr A => ?_
  set μ_bar := avgTrajLaw hR hσ hσ8 hΔ0 hΔR A
  haveI : IsProbabilityMeasure μ_bar := avgTrajLaw_isProb hR hσ hσ8 hΔ0 hΔR A
  -- Steps 1 & 2: Markov on G_ev := {S_L <= q / 4} -> P(G_ev) > 3/4
  let S_L : A.Ω × (Fin (Tmax hJ B c) → ℝ) → ℝ := fun z =>
    ∑ k ∈ GT, β k * |logOddsCoord R σ2 Δ A k z|
  have hSL_meas : Measurable S_L := Finset.measurable_sum GT fun k _ =>
    measurable_const.mul (continuous_abs.measurable.comp (measurable_logOddsCoord R σ2 Δ A k))
  let G_ev : Set (A.Ω × (Fin (Tmax hJ B c) → ℝ)) := {z | S_L z ≤ q / 4}
  have hGev_meas : MeasurableSet G_ev := measurableSet_le hSL_meas measurable_const
  have hGev_prob : (3 / 4 : ℝ) < μ_bar.real G_ev :=
    tail_logodds_markov hJ hR hBpos hq1 hST_pos hSGT_gt hc hσ hσ8 GT hΔ0 hΔR
      (fun k hk => if_pos hk) A hβ_sum
  -- Step 3: For each z ∈ G_ev, conditional Chebyshev over θ gives P(W >= (1/4) e^(-q/4) | z) >= 0.822
  let Zind : (A.Ω × (Fin (Tmax hJ B c) → ℝ)) → Fin K → Bool → ℝ := fun z k b =>
    if Δ k / 2 ≤ |A.est z k - (R / 2 + rsign b * (Δ k / 2))| then 1 else 0
  let W_fn : (Fin K → Bool) → (A.Ω × (Fin (Tmax hJ B c) → ℝ)) → ℝ := fun θ z =>
    ∑ k ∈ GT, β k * Zind z k (θ k)
  let bigW : (Fin K → Bool) → (A.Ω × (Fin (Tmax hJ B c) → ℝ)) → ℝ := fun θ z =>
    if (1 / 4) * Real.exp (-(q / 4)) ≤ W_fn θ z then 1 else 0
  have hW_meas : ∀ θ, Measurable (W_fn θ) := fun θ =>
    Finset.measurable_sum GT fun k _ => measurable_const.mul
      (Measurable.ite (measurableSet_le measurable_const (continuous_abs.measurable.comp
        (((measurable_pi_apply k).comp A.est_measurable).sub measurable_const)))
        measurable_const measurable_const)
  have hbigW_meas : ∀ θ, Measurable (bigW θ) := fun θ =>
    Measurable.ite (measurableSet_le measurable_const (hW_meas θ)) measurable_const measurable_const
  have hbigW_bd : ∀ θ z, |bigW θ z| ≤ 1 := fun θ z => by dsimp only [bigW]; split_ifs <;> norm_num
  have hpost_id := avg_integral_eq_post_integral hR hσ hσ8 hΔ0 hΔR A bigW hbigW_meas hbigW_bd
  have hinner_Gev : ∀ z ∈ G_ev, (0.82 : ℝ) ≤ ∑ θ : Fin K → Bool,
      (∏ k : Fin K, postProb (logOddsCoord R σ2 Δ A k z) (θ k)) * bigW θ z := fun z hz =>
    tail_cond_chebyshev_inner GT hq6 Δ β (fun k => logOddsCoord R σ2 Δ A k z) (A.est z)
      hΔ0 hβ_nn hβ_sum hβ_max hz
  -- Step 4: Integrate over μ_bar -> avg prob >= 0.82 * 3/4 = 0.615 > 1/4 >= δ
  have havg_big_gt : δ < ((2 : ℝ) ^ K)⁻¹ * ∑ θ : Fin K → Bool,
      (trajLaw (symModel hR hσ hσ8 hΔ0 hΔR θ) A).real {z | (1 / 4) * Real.exp (-(q / 4)) ≤ W_fn θ z} := by
    have hlhs_eq : ((2 : ℝ) ^ K)⁻¹ * ∑ θ : Fin K → Bool,
        (trajLaw (symModel hR hσ hσ8 hΔ0 hΔR θ) A).real {z | (1 / 4) * Real.exp (-(q / 4)) ≤ W_fn θ z} =
        ∫ z, (∑ θ : Fin K → Bool,
          (∏ k : Fin K, postProb (logOddsCoord R σ2 Δ A k z) (θ k)) * bigW θ z) ∂μ_bar := by
      rw [← hpost_id]
      congr 1; refine Finset.sum_congr rfl fun θ _ => ?_
      have hms : MeasurableSet {z : A.Ω × (Fin (Tmax hJ B c) → ℝ) | (1 / 4) * Real.exp (-(q / 4)) ≤ W_fn θ z} :=
        measurableSet_le measurable_const (hW_meas θ)
      have hind : bigW θ = Set.indicator {z | (1 / 4) * Real.exp (-(q / 4)) ≤ W_fn θ z} (fun _ => (1 : ℝ)) := by
        ext z; simp [bigW, Set.indicator]
      rw [hind, integral_indicator_const _ hms, smul_eq_mul, mul_one]
    rw [hlhs_eq]
    have hpt : ∀ z, Set.indicator G_ev (fun _ => (0.82 : ℝ)) z ≤
        ∑ θ : Fin K → Bool, (∏ k : Fin K, postProb (logOddsCoord R σ2 Δ A k z) (θ k)) * bigW θ z := fun z => by
      by_cases hz : z ∈ G_ev
      · rw [Set.indicator_of_mem hz]; exact hinner_Gev z hz
      · rw [Set.indicator_of_notMem hz]
        exact Finset.sum_nonneg fun θ _ => mul_nonneg (Finset.prod_nonneg fun _ _ => (postProb_pos _ _).le)
          (by dsimp only [bigW]; split_ifs <;> norm_num)
    have hinner_meas : Measurable (fun z => ∑ θ : Fin K → Bool,
        (∏ k : Fin K, postProb (logOddsCoord R σ2 Δ A k z) (θ k)) * bigW θ z) :=
      Finset.measurable_sum Finset.univ fun θ _ =>
        (Finset.measurable_prod Finset.univ fun k _ => by
          have hl := measurable_logOddsCoord R σ2 Δ A k
          have hden : Measurable (fun z => Real.exp (logOddsCoord R σ2 Δ A k z / 2) +
              Real.exp (-(logOddsCoord R σ2 Δ A k z / 2))) :=
            (Real.continuous_exp.measurable.comp (hl.div_const 2)).add
              (Real.continuous_exp.measurable.comp (hl.div_const 2).neg)
          cases θ k with
          | true =>
            exact (Real.continuous_exp.measurable.comp (hl.div_const 2)).div hden
          | false =>
            exact (Real.continuous_exp.measurable.comp (hl.div_const 2).neg).div hden).mul (hbigW_meas θ)
    have hint_r : Integrable (fun z => ∑ θ : Fin K → Bool,
        (∏ k : Fin K, postProb (logOddsCoord R σ2 Δ A k z) (θ k)) * bigW θ z) μ_bar :=
      Integrable.of_bound hinner_meas.aestronglyMeasurable 1 (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun θ _ =>
          mul_nonneg (Finset.prod_nonneg fun _ _ => (postProb_pos _ _).le) (by dsimp only [bigW]; split_ifs <;> norm_num))]
        calc ∑ θ : Fin K → Bool, (∏ k : Fin K, postProb (logOddsCoord R σ2 Δ A k z) (θ k)) * bigW θ z
            ≤ ∑ θ : Fin K → Bool, ∏ k : Fin K, postProb (logOddsCoord R σ2 Δ A k z) (θ k) :=
              Finset.sum_le_sum fun θ _ => mul_le_of_le_one_right
                (Finset.prod_nonneg fun _ _ => (postProb_pos _ _).le) (by dsimp only [bigW]; split_ifs <;> norm_num)
          _ = 1 := by rw [sum_bool_prod_eq_prod_sum]; simp only [postProb_sum_one, Finset.prod_const_one])
    have hint_l : Integrable (Set.indicator G_ev (fun _ => (0.82 : ℝ))) μ_bar :=
      (integrable_const (0.82 : ℝ)).indicator hGev_meas
    have hge : 0.82 * μ_bar.real G_ev ≤ ∫ z, (∑ θ : Fin K → Bool,
        (∏ k : Fin K, postProb (logOddsCoord R σ2 Δ A k z) (θ k)) * bigW θ z) ∂μ_bar := by
      have h1 := integral_mono hint_l hint_r hpt
      rw [integral_indicator_const _ hGev_meas, smul_eq_mul, mul_comm] at h1
      exact h1
    linarith
  have hexists_θ : ∃ θ : Fin K → Bool,
      δ < (trajLaw (symModel hR hσ hσ8 hΔ0 hΔR θ) A).real {z | (1 / 4) * Real.exp (-(q / 4)) ≤ W_fn θ z} := by
    by_contra hnot
    push_neg at hnot
    have hle : ((2 : ℝ) ^ K)⁻¹ * ∑ θ : Fin K → Bool,
        (trajLaw (symModel hR hσ hσ8 hΔ0 hΔR θ) A).real {z | (1 / 4) * Real.exp (-(q / 4)) ≤ W_fn θ z} ≤ δ := by
      calc _ ≤ ((2 : ℝ) ^ K)⁻¹ * ∑ _θ : Fin K → Bool, δ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun θ _ => hnot θ) (by positivity)
        _ = δ := by simp [Finset.sum_const, Fintype.card_pi, Fintype.card_bool]
    linarith only [hle, havg_big_gt]
  obtain ⟨θ, hθ⟩ := hexists_θ
  refine ⟨symModel hR hσ hσ8 hΔ0 hΔR θ, lt_of_lt_of_le hθ (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))⟩
  intro z hz
  simp only [Set.mem_setOf_eq] at hz ⊢
  -- On {W >= (1/4) e^(-q/4)}, lpNorm >= (1/2) * (DGT * W)^(1/q) > 0.011 * E_tail / sqrt B > r
  have hnorm_ge : (1 / 2) * (DGT * W_fn θ z) ^ (1 / q) ≤
      lpNorm (.finite q hq1) (A.est z - (symModel hR hσ hσ8 hΔ0 hΔR θ).mean) := by
    dsimp only [lpNorm, lpNormOn]
    have hDGTW : DGT * W_fn θ z = ∑ k ∈ GT, (Δ k) ^ q * Zind z k (θ k) := by
      dsimp only [W_fn]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [← mul_assoc]
      congr 1
      rw [hDGT_eq, hΔq_eq k hk]; dsimp only [β]; field_simp
    have hsum_le : (1 / 2) ^ q * (DGT * W_fn θ z) ≤
        ∑ k : Fin K, |(A.est z - (symModel hR hσ hσ8 hΔ0 hΔR θ).mean) k| ^ q := by
      rw [hDGTW, Finset.mul_sum]
      calc ∑ k ∈ GT, (1 / 2) ^ q * ((Δ k) ^ q * Zind z k (θ k))
          ≤ ∑ k ∈ GT, |(A.est z - (symModel hR hσ hσ8 hΔ0 hΔR θ).mean) k| ^ q := by
            refine Finset.sum_le_sum fun k _ => ?_
            dsimp only [Zind, symModel]; split_ifs with hk
            · rw [mul_one, ← mul_rpow (by norm_num) (hΔ0 k), show (1 / 2 : ℝ) * Δ k = Δ k / 2 by ring]
              exact rpow_le_rpow (by linarith only [hΔ0 k]) hk hqpos.le
            · rw [mul_zero, mul_zero]; exact rpow_nonneg (abs_nonneg _) q
        _ ≤ ∑ k : Fin K, |(A.est z - (symModel hR hσ hσ8 hΔ0 hΔR θ).mean) k| ^ q :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ GT) fun _ _ _ => rpow_nonneg (abs_nonneg _) _
    have hDW_nn : 0 ≤ DGT * W_fn θ z :=
      mul_nonneg hDGT_pos.le (le_trans (by positivity) hz)
    calc (1 / 2) * (DGT * W_fn θ z) ^ (1 / q)
        = ((1 / 2) ^ q * (DGT * W_fn θ z)) ^ (1 / q) := by
          rw [mul_rpow (by positivity) hDW_nn, ← rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
            mul_one_div_cancel hqpos.ne', rpow_one]
      _ ≤ (∑ k : Fin K, |(A.est z - (symModel hR hσ hσ8 hΔ0 hΔR θ).mean) k| ^ q) ^ (1 / q) :=
          rpow_le_rpow (mul_nonneg (by positivity) hDW_nn) hsum_le (by positivity)
  have hEtail_eq : E_tail q w perm m / Real.sqrt B = Real.sqrt (q / B) * ST ^ ((q + 2) / (2 * q)) := by
    dsimp only [E_tail]
    rw [← hST_eq, Real.sqrt_div hqpos.le]; ring
  have hconst_gt : (0.011 : ℝ) * (E_tail q w perm m / Real.sqrt B) ≤ (1 / 2) * (DGT * W_fn θ z) ^ (1 / q) := by
    rw [hEtail_eq]
    exact tail_const_from_W hBpos hq6 hST_pos hSGT_gt hDGT_eq hz
  exact lt_of_lt_of_le hr (le_trans hconst_gt hnorm_ge)

-- Section 5: Head/Tail Merge, Main Lower Bound Theorem, and Two-Sided Main Theorem

lemma E_head_le_e_E_head_inf {K : ℕ} {q : ℝ} (hq1 : 1 ≤ q) {w : Fin K → ℝ} (hw : ∀ k, 0 < w k)
    (perm : Equiv.Perm (Fin K)) (m : ℕ) (hm_exp : (m : ℝ) ≤ Real.exp q) (hm_leK : m ≤ K) :
    E_head q w perm m ≤ Real.exp 1 * E_head_inf w perm m := by
  have hqpos : 0 < q := by linarith
  set α := q / (q + 2)
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hα_lt1 : α < 1 := by dsimp only [α]; rw [div_lt_one (by linarith)]; linarith
  have hcard : (headIdx (K := K) m).card = m := by
    have hbij : (headIdx (K := K) m).card = (Finset.range m).card :=
      Finset.card_bij (fun i _ => i.1) (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h => Fin.ext h) (fun r hr => ⟨⟨r, lt_of_lt_of_le (Finset.mem_range.mp hr) hm_leK⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩)
    rw [hbij, Finset.card_range]
  -- Hölder on headIdx m with conjugate exponents 1/α and 1/(1 - α)
  let u : Fin K → ℝ := fun i => w (perm i) * Real.log (Real.exp 1 * ((i.1 : ℝ) + 1))
  have hu_nn : ∀ i, 0 ≤ u i := fun i => mul_nonneg (hw _).le (le_trans zero_le_one (one_le_log_exp_mul_succ i.1))
  have hsum_le : ∑ i ∈ headIdx (K := K) m,
      (w (perm i) * min q (Real.log (Real.exp 1 * ((i.1 : ℝ) + 1)))) ^ α ≤
      (∑ i ∈ headIdx (K := K) m, u i) ^ α * (m : ℝ) ^ (1 - α) := by
    have h1 : ∑ i ∈ headIdx (K := K) m,
        (w (perm i) * min q (Real.log (Real.exp 1 * ((i.1 : ℝ) + 1)))) ^ α ≤
        ∑ i ∈ headIdx (K := K) m, (u i) ^ α :=
      Finset.sum_le_sum fun i _ => rpow_le_rpow
        (mul_nonneg (hw _).le (le_trans zero_le_one (le_min hq1 (one_le_log_exp_mul_succ i.1))))
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (hw _).le) hα_pos.le
    have hconj : Real.HolderConjugate (1 / α) (1 / (1 - α)) := by
      refine Real.holderConjugate_iff.mpr ⟨?_, ?_⟩
      · rw [one_lt_div hα_pos]; exact hα_lt1
      · field_simp; ring
    have hhold := Real.inner_le_Lp_mul_Lq (headIdx (K := K) m) (fun i => (u i) ^ α) (fun _ => (1 : ℝ)) hconj
    have hlhs_h : ∑ i ∈ headIdx (K := K) m, (u i) ^ α * 1 = ∑ i ∈ headIdx (K := K) m, (u i) ^ α := by simp
    have hrhs1 : (∑ i ∈ headIdx (K := K) m, |(u i) ^ α| ^ (1 / α)) ^ (1 / (1 / α)) =
        (∑ i ∈ headIdx (K := K) m, u i) ^ α := by
      rw [one_div_one_div]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      rw [abs_of_nonneg (rpow_nonneg (hu_nn i) _), ← rpow_mul (hu_nn i), mul_one_div_cancel hα_pos.ne', rpow_one]
    have hrhs2 : (∑ _i ∈ headIdx (K := K) m, |(1 : ℝ)| ^ (1 / (1 - α))) ^ (1 / (1 / (1 - α))) =
        (m : ℝ) ^ (1 - α) := by
      rw [one_div_one_div]
      simp only [abs_one, one_rpow, Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
    rw [hlhs_h, hrhs1, hrhs2] at hhold
    exact le_trans h1 hhold
  dsimp only [E_head, E_head_inf]
  have hsum_nn : 0 ≤ ∑ i ∈ headIdx (K := K) m,
      (w (perm i) * min q (Real.log (Real.exp 1 * ((i.1 : ℝ) + 1)))) ^ α :=
    Finset.sum_nonneg fun i _ => rpow_nonneg
      (mul_nonneg (hw _).le (le_trans zero_le_one (le_min hq1 (one_le_log_exp_mul_succ i.1)))) _
  have hU_nn : 0 ≤ ∑ i ∈ headIdx (K := K) m, u i := Finset.sum_nonneg fun i _ => hu_nn i
  calc (∑ i ∈ headIdx (K := K) m, (w (perm i) * min q (Real.log (Real.exp 1 * ((i.1 : ℝ) + 1)))) ^ α) ^ ((q + 2) / (2 * q))
      ≤ ((∑ i ∈ headIdx (K := K) m, u i) ^ α * (m : ℝ) ^ (1 - α)) ^ ((q + 2) / (2 * q)) :=
        rpow_le_rpow hsum_nn hsum_le (by positivity)
    _ = ((∑ i ∈ headIdx (K := K) m, u i) ^ α) ^ ((q + 2) / (2 * q)) *
        ((m : ℝ) ^ (1 - α)) ^ ((q + 2) / (2 * q)) :=
        mul_rpow (rpow_nonneg hU_nn _) (rpow_nonneg (Nat.cast_nonneg m) _)
    _ = Real.sqrt (∑ i ∈ headIdx (K := K) m, u i) * (m : ℝ) ^ (1 / q) := by
        rw [← rpow_mul hU_nn, ← rpow_mul (Nat.cast_nonneg m), Real.sqrt_eq_rpow]
        congr 1
        · congr 1; dsimp only [α]; field_simp
        · congr 1; dsimp only [α]; field_simp; ring
    _ ≤ Real.sqrt (∑ i ∈ headIdx (K := K) m, u i) * Real.exp 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        calc (m : ℝ) ^ (1 / q) ≤ (Real.exp q) ^ (1 / q) := rpow_le_rpow (Nat.cast_nonneg m) hm_exp (by positivity)
          _ = Real.exp (q * (1 / q)) := (Real.exp_mul q (1 / q)).symm
          _ = Real.exp 1 := by rw [mul_one_div_cancel hqpos.ne']
    _ = Real.exp 1 * Real.sqrt (∑ i ∈ headIdx (K := K) m, u i) := mul_comm _ _

lemma E_func_le_E_head_add_E_tail {K : ℕ} {q : ℝ} (hq1 : 1 ≤ q) (hq2 : 2 < q)
    {w : Fin K → ℝ} (hw : ∀ k, 0 < w k) (perm : Equiv.Perm (Fin K))
    (m : ℕ) (hlam_tail : ∀ i ∈ tailIdx (K := K) m, lam (.finite q hq1) i.1 = q) :
    E_func (.finite q hq1) w perm ≤ E_head q w perm m + E_tail q w perm m := by
  have hqpos : 0 < q := by linarith
  set α := q / (q + 2)
  set A := ∑ i ∈ headIdx (K := K) m, (w (perm i) * lam (.finite q hq1) i.1) ^ α
  set B_t := ∑ i ∈ tailIdx (K := K) m, (w (perm i) * lam (.finite q hq1) i.1) ^ α
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun i _ =>
    rpow_nonneg (mul_nonneg (hw _).le (le_trans zero_le_one (one_le_lam _ _))) _
  have hB_nn : 0 ≤ B_t := Finset.sum_nonneg fun i _ =>
    rpow_nonneg (mul_nonneg (hw _).le (le_trans zero_le_one (one_le_lam _ _))) _
  have hsplit : ∑ i : Fin K, (w (perm i) * lam (.finite q hq1) i.1) ^ α = A + B_t := by
    have hun : headIdx (K := K) m ∪ tailIdx (K := K) m = Finset.univ := by
      ext i; simp only [headIdx, tailIdx, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; omega
    have hdj : Disjoint (headIdx (K := K) m) (tailIdx (K := K) m) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    rw [← hun, Finset.sum_union hdj]
  have hEtail_eq : B_t ^ ((q + 2) / (2 * q)) = E_tail q w perm m := by
    dsimp only [B_t, E_tail]
    have hcongr : ∑ i ∈ tailIdx (K := K) m, (w (perm i) * lam (.finite q hq1) i.1) ^ α =
        q ^ α * ∑ i ∈ tailIdx (K := K) m, (w (perm i)) ^ α := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => by
        rw [hlam_tail i hi, mul_rpow (hw _).le hqpos.le, mul_comm]
    rw [hcongr, mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ => rpow_nonneg (hw _).le _),
      ← rpow_mul hqpos.le, Real.sqrt_eq_rpow]
    congr 2; dsimp only [α]; field_simp
  -- For 2 < q, exponent (q+2)/(2q) < 1, so (A + B)^e <= A^e + B^e!
  have hexp_pos : 0 < (q + 2) / (2 * q) := by positivity
  have hexp_le1 : (q + 2) / (2 * q) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hsubadd : (A + B_t) ^ ((q + 2) / (2 * q)) ≤ A ^ ((q + 2) / (2 * q)) + B_t ^ ((q + 2) / (2 * q)) := by
    have h := rpow_sum_le_sum_rpow_of_le_one (Finset.univ : Finset Bool)
      (f := fun b => if b then A else B_t) (fun b _ => by cases b <;> assumption) hexp_pos hexp_le1
    simpa using h
  dsimp only [E_func, E_head]
  rw [hsplit, ← hEtail_eq]
  exact hsubadd

theorem lower_bound_exp_gt6 {K J : ℕ} (hK : 0 < K) (hJ : 0 < J)
    {R B δ q : ℝ} (hR : 0 < R) (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hq1 : 1 ≤ q) (hq6 : 6 < q)
    {c : Fin J → ℝ} (hc : ∀ j, 0 < c j)
    {σ2 : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ2 k j) (hσ8 : ∀ k j, σ2 k j ≤ R ^ 2 / 8)
    (perm : Equiv.Perm (Fin K)) (hanti : Antitone (wVec hJ c σ2 ∘ perm))
    (hB : LargeBudget hJ (.finite q hq1) δ B c σ2 perm) :
    (1 / (256 * Real.sqrt 6)) * (E_func (.finite q hq1) (wVec hJ c σ2) perm / Real.sqrt B) ≤
      Q_minimax hJ R B c σ2 (.finite q hq1) δ := by
  have hBpos : 0 < B := largeBudget_pos hK hJ hδ0 hδ4 hc σ2 (.finite q hq1) perm hB
  have hqpos : 0 < q := by linarith
  set w := wVec hJ c σ2
  have hw_pos : ∀ k, 0 < w k := fun k => wVec_pos hJ hc hσ k
  set m := min K (Nat.floor (Real.exp q))
  have hexp_ge2 : (2 : ℝ) ≤ Real.exp q := by
    have h1 : Real.exp 1 ≤ Real.exp q := Real.exp_le_exp.mpr (by linarith)
    linarith [exp_one_gt]
  have hm_ge1 : 1 ≤ m := le_min hK (Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr (by linarith)).ne')
  have hm_leK : m ≤ K := min_le_left _ _
  have hm_exp : (m : ℝ) ≤ Real.exp q :=
    le_trans (Nat.cast_le.mpr (min_le_right _ _)) (Nat.floor_le (Real.exp_pos q).le)
  have hlog_head : ∀ i ∈ headIdx (K := K) m,
      Real.log (Real.exp 1 * ((i.1 : ℝ) + 1)) ≤ 2 * lam (.finite q hq1) i.1 := fun i hi => by
    have hi_lt : i.1 < m := (Finset.mem_filter.mp hi).2
    have hi1_le : (i.1 : ℝ) + 1 ≤ Real.exp q := by
      have : ((i.1 + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hi_lt
      push_cast at this; linarith
    have hlog1 : Real.log (Real.exp 1 * ((i.1 : ℝ) + 1)) ≤ 1 + q := by
      rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
      linarith [(Real.log_le_log (by positivity) hi1_le).trans (by rw [Real.log_exp])]
    dsimp only [lam]
    rcases le_total q (Real.log (Real.exp 1 * ((i.1 : ℝ) + 1))) with hle | hge
    · rw [min_eq_left hle]; linarith
    · rw [min_eq_right hge]; linarith [one_le_log_exp_mul_succ i.1]
  have hHead_LB := lower_bound_exp_head hK hJ hR hδ0 hδ4 hc hσ hσ8 (.finite q hq1) perm hanti hB m hm_ge1 hm_leK hlog_head
  have hE_head_le := E_head_le_e_E_head_inf hq1 hw_pos perm m hm_exp hm_leK
  have he_lt := exp_one_lt
  have hsq6_gt : (2.4 : ℝ) < Real.sqrt 6 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hconst_small : (1 / (256 * Real.sqrt 6) : ℝ) ≤ 0.02 / (3 * Real.exp 1) := by
    have h1 : 3 * Real.exp 1 < 8.16 := by linarith
    have h2 : 0.02 / (3 * Real.exp 1) > 0.02 / 8.16 := div_lt_div_of_pos_left (by norm_num) (by positivity) h1
    have h3 : 1 / (256 * Real.sqrt 6) < 1 / (256 * 2.4) := div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
    linarith
  by_cases hT_empty : tailIdx (K := K) m = ∅
  · -- No tail: E_func = E_head <= e * E_head_inf
    have hhead_univ : headIdx (K := K) m = Finset.univ := by
      ext i; simp only [headIdx, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_contra hge
      have : i ∈ tailIdx (K := K) m := Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_lt.mp hge⟩
      rw [hT_empty] at this; exact Finset.notMem_empty i this
    have hE_eq : E_func (.finite q hq1) w perm = E_head q w perm m := by
      dsimp only [E_func, E_head, lam]; rw [hhead_univ]
    have h1 : E_func (.finite q hq1) w perm ≤ 3 * Real.exp 1 * E_head_inf w perm m := by
      have hE_inf_nn : 0 ≤ E_head_inf w perm m := Real.sqrt_nonneg _
      rw [hE_eq]
      nlinarith only [hE_head_le, Real.exp_pos 1, hE_inf_nn]
    have h2 : (0.02 / (3 * Real.exp 1)) * (E_func (.finite q hq1) w perm / Real.sqrt B) ≤
        0.02 * (E_head_inf w perm m / Real.sqrt B) := by
      have hdiv := div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg B)
      have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ 0.02 / (3 * Real.exp 1))
      have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      have h3 : (0.02 / (3 * Real.exp 1)) * (3 * Real.exp 1 * E_head_inf w perm m / Real.sqrt B) =
          0.02 * (E_head_inf w perm m / Real.sqrt B) := by field_simp
      linarith
    exact le_trans (mul_le_mul_of_nonneg_right hconst_small
      (div_nonneg (E_func_pos hK _ hw_pos perm).le (Real.sqrt_nonneg B))) (le_trans h2 hHead_LB)
  · -- Nonempty tail: m = floor(exp q) < K
    have hm_ltK : Nat.floor (Real.exp q) < K := by
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hT_empty
      have hmi : m ≤ i.1 := (Finset.mem_filter.mp hi).2
      have hlt : m < K := lt_of_le_of_lt hmi i.2
      have hfl : Nat.floor (Real.exp q) ≤ K := by
        by_contra hgt; have : m = K := min_eq_left (not_le.mp hgt).le; omega
      have hmeq : m = Nat.floor (Real.exp q) := min_eq_right hfl
      omega
    have hmeq : m = Nat.floor (Real.exp q) := min_eq_right hm_ltK.le
    have hlam_tail : ∀ i ∈ tailIdx (K := K) m, lam (.finite q hq1) i.1 = q := fun i hi => by
      have hmi : m ≤ i.1 := (Finset.mem_filter.mp hi).2
      have hexp_lt : Real.exp q < (i.1 : ℝ) + 1 := by
        have h1 : Real.exp q < (Nat.floor (Real.exp q) : ℝ) + 1 := Nat.lt_floor_add_one (Real.exp q)
        rw [← hmeq] at h1; have h2 : (m : ℝ) ≤ (i.1 : ℝ) := Nat.cast_le.mpr hmi; linarith
      have hq_lt : q < Real.log (Real.exp 1 * ((i.1 : ℝ) + 1)) := by
        rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
        linarith [(Real.lt_log_iff_exp_lt (by positivity)).mpr hexp_lt]
      exact min_eq_left hq_lt.le
    have hE_split := E_func_le_E_head_add_E_tail hq1 (by linarith) hw_pos perm m hlam_tail
    set ST := ∑ i ∈ tailIdx (K := K) m, (w (perm i)) ^ (q / (q + 2))
    by_cases hST_big : Real.exp q * (w (perm ⟨m, by omega⟩)) ^ (q / (q + 2)) < ST
    · -- Case 2: Large tail -> combine Prop L6 and Prop L7
      have hTail_LB := lower_bound_exp_tail hK hJ hR hδ0 hδ4 hq1 hq6 hc hσ hσ8 perm hanti hB hm_ltK
        (by simpa only [← hmeq] using hST_big)
      rw [← hmeq] at hTail_LB
      have hHead_E : (0.02 / Real.exp 1) * (E_head q w perm m / Real.sqrt B) ≤
          Q_minimax hJ R B c σ2 (.finite q hq1) δ := by
        have hdiv := div_le_div_of_nonneg_right hE_head_le (Real.sqrt_nonneg B)
        have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ 0.02 / Real.exp 1)
        have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
        have h3 : (0.02 / Real.exp 1) * (Real.exp 1 * E_head_inf w perm m / Real.sqrt B) =
            0.02 * (E_head_inf w perm m / Real.sqrt B) := by field_simp
        linarith
      have hmin_le : (0.02 / Real.exp 1) ≤ (0.011 : ℝ) := by
        rw [div_le_iff₀ (Real.exp_pos 1)]; linarith [exp_one_gt]
      have hTail_E : (0.02 / Real.exp 1) * (E_tail q w perm m / Real.sqrt B) ≤
          Q_minimax hJ R B c σ2 (.finite q hq1) δ := by
        have hEt_nn : 0 ≤ E_tail q w perm m / Real.sqrt B := by
          dsimp only [E_tail]
          exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (rpow_nonneg
            (Finset.sum_nonneg fun _ _ => rpow_nonneg (hw_pos _).le _) _)) (Real.sqrt_nonneg _)
        exact le_trans (mul_le_mul_of_nonneg_right hmin_le hEt_nn) hTail_LB
      have hcomb : (0.01 / Real.exp 1) * (E_func (.finite q hq1) w perm / Real.sqrt B) ≤
          Q_minimax hJ R B c σ2 (.finite q hq1) δ := by
        have hdiv : E_func (.finite q hq1) w perm / Real.sqrt B ≤
            E_head q w perm m / Real.sqrt B + E_tail q w perm m / Real.sqrt B := by
          rw [← add_div]; exact div_le_div_of_nonneg_right hE_split (Real.sqrt_nonneg B)
        have h1 := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ 0.01 / Real.exp 1)
        have hrew : (0.01 / Real.exp 1) * (E_head q w perm m / Real.sqrt B + E_tail q w perm m / Real.sqrt B) =
            (1 / 2) * ((0.02 / Real.exp 1) * (E_head q w perm m / Real.sqrt B)) +
            (1 / 2) * ((0.02 / Real.exp 1) * (E_tail q w perm m / Real.sqrt B)) := by ring
        linarith only [h1, hrew, hHead_E, hTail_E]
      have hc2 : (1 / (256 * Real.sqrt 6) : ℝ) ≤ 0.01 / Real.exp 1 := by
        have h1 : 0.02 / (3 * Real.exp 1) ≤ 0.01 / Real.exp 1 := by
          rw [div_le_div_iff₀ (by positivity) (Real.exp_pos 1)]; linarith [Real.exp_pos 1]
        exact le_trans hconst_small h1
      exact le_trans (mul_le_mul_of_nonneg_right hc2
        (div_nonneg (E_func_pos hK _ hw_pos perm).le (Real.sqrt_nonneg B))) hcomb
    · -- Case 1: Small tail -> E_tail <= 2 * e * E_head_inf -> E_func <= 3 * e * E_head_inf
      push_neg at hST_big
      set w_m := w (perm ⟨m, by omega⟩)
      have hwm_pos : 0 < w_m := hw_pos _
      have hEtail_le : E_tail q w perm m ≤ Real.exp 1 * Real.exp (q / 2) * Real.sqrt (q * w_m) := by
        dsimp only [E_tail]
        have hST_nn : 0 ≤ ST := Finset.sum_nonneg fun _ _ => rpow_nonneg (hw_pos _).le _
        have h1 : ST ^ ((q + 2) / (2 * q)) ≤ (Real.exp q * w_m ^ (q / (q + 2))) ^ ((q + 2) / (2 * q)) :=
          rpow_le_rpow hST_nn hST_big (by positivity)
        have h2 : (Real.exp q * w_m ^ (q / (q + 2))) ^ ((q + 2) / (2 * q)) =
            Real.exp 1 * Real.exp (q / 2) * Real.sqrt w_m := by
          rw [mul_rpow (Real.exp_pos q).le (rpow_nonneg hwm_pos.le _), ← Real.exp_mul,
            ← rpow_mul hwm_pos.le, Real.sqrt_eq_rpow, ← Real.exp_add]
          congr 1
          · congr 1; field_simp; ring
          · congr 1; field_simp
        rw [h2] at h1
        rw [Real.sqrt_mul hqpos.le]
        calc Real.sqrt q * ST ^ ((q + 2) / (2 * q))
            ≤ Real.sqrt q * (Real.exp 1 * Real.exp (q / 2) * Real.sqrt w_m) :=
              mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg q)
          _ = Real.exp 1 * Real.exp (q / 2) * (Real.sqrt q * Real.sqrt w_m) := by ring
      have hHead_ge : (1 / 4) * Real.exp q * q * w_m ≤ (E_head_inf w perm m) ^ 2 := by
        have hm_ge_half : (1 / 2) * Real.exp q ≤ (m : ℝ) := by
          have hexp_ge4 : (4 : ℝ) ≤ Real.exp q := by
            calc (4 : ℝ) ≤ (2.718 : ℝ) ^ (2 : ℕ) := by norm_num
              _ ≤ (Real.exp 1) ^ (2 : ℕ) := pow_le_pow_left₀ (by norm_num) exp_one_gt.le 2
              _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
              _ ≤ Real.exp q := Real.exp_le_exp.mpr (by linarith only [hq6])
          have hfl : Real.exp q - 1 < (m : ℝ) := by
            rw [hmeq]; linarith only [Nat.lt_floor_add_one (Real.exp q)]
          linarith only [hexp_ge4, hfl]
        have hlogm_ge : q / 2 ≤ Real.log (m : ℝ) := by
          have h1 : Real.log ((1 / 2) * Real.exp q) ≤ Real.log (m : ℝ) :=
            Real.log_le_log (by positivity) hm_ge_half
          rw [Real.log_mul (by norm_num) (Real.exp_pos q).ne', Real.log_exp, one_div, Real.log_inv] at h1
          linarith only [h1, log_two_lt, hq6]
        have hsum_log : (m : ℝ) * Real.log (m : ℝ) ≤
            ∑ i ∈ headIdx (K := K) m, Real.log (Real.exp 1 * ((i.1 : ℝ) + 1)) := by
          have hbij : ∑ i ∈ headIdx (K := K) m, Real.log (Real.exp 1 * ((i.1 : ℝ) + 1)) =
              ∑ r ∈ Finset.range m, Real.log (Real.exp 1 * ((r : ℝ) + 1)) :=
            Finset.sum_bij (fun i _ => i.1) (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
              (fun _ _ _ _ h => Fin.ext h) (fun r hr => ⟨⟨r, lt_of_lt_of_le (Finset.mem_range.mp hr) hm_leK⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩) (fun _ _ => rfl)
          rw [hbij]
          exact mul_log_le_sum_log_exp_mul_succ hm_ge1
        have hEsq_ge : w_m * ((m : ℝ) * Real.log (m : ℝ)) ≤
            ∑ i ∈ headIdx (K := K) m, w (perm i) * Real.log (Real.exp 1 * ((i.1 : ℝ) + 1)) := by
          calc w_m * ((m : ℝ) * Real.log (m : ℝ))
              ≤ w_m * ∑ i ∈ headIdx (K := K) m, Real.log (Real.exp 1 * ((i.1 : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_left hsum_log hwm_pos.le
            _ = ∑ i ∈ headIdx (K := K) m, w_m * Real.log (Real.exp 1 * ((i.1 : ℝ) + 1)) := Finset.mul_sum _ _ _
            _ ≤ ∑ i ∈ headIdx (K := K) m, w (perm i) * Real.log (Real.exp 1 * ((i.1 : ℝ) + 1)) := by
                refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_
                  (le_trans zero_le_one (one_le_log_exp_mul_succ i.1))
                have hi_le : i ≤ (⟨m, by omega⟩ : Fin K) := Fin.mk_le_mk.mpr (Finset.mem_filter.mp hi).2.le
                exact hanti hi_le
        have hprod_ge : (1 / 4) * Real.exp q * q ≤ (m : ℝ) * Real.log (m : ℝ) := by
          calc (1 / 4) * Real.exp q * q = ((1 / 2) * Real.exp q) * (q / 2) := by ring
            _ ≤ (m : ℝ) * Real.log (m : ℝ) := mul_le_mul hm_ge_half hlogm_ge (by positivity) (Nat.cast_nonneg m)
        dsimp only [E_head_inf]
        rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_nonneg (hw_pos _).le (le_trans zero_le_one (one_le_log_exp_mul_succ i.1)))]
        have h1 := mul_le_mul_of_nonneg_right hprod_ge hwm_pos.le
        have h2 : w_m * ((m : ℝ) * Real.log (m : ℝ)) = (m : ℝ) * Real.log (m : ℝ) * w_m := by ring
        linarith only [h1, h2, hEsq_ge]
      have hEtail_le_head : E_tail q w perm m ≤ 2 * Real.exp 1 * E_head_inf w perm m := by
        have hsq : Real.exp (q / 2) * Real.sqrt (q * w_m) ≤ 2 * E_head_inf w perm m := by
          have h1 : ((1 / 2) * Real.exp (q / 2) * Real.sqrt (q * w_m)) ^ 2 ≤ (E_head_inf w perm m) ^ 2 := by
            rw [mul_pow, mul_pow, ← Real.exp_nat_mul, Real.sq_sqrt (mul_nonneg hqpos.le hwm_pos.le)]
            have h2 : (2 : ℕ) * (q / 2) = q := by push_cast; ring
            rw [h2]
            have h3 : (1 / 2 : ℝ) ^ 2 * Real.exp q * (q * w_m) = (1 / 4) * Real.exp q * q * w_m := by ring
            linarith only [h3, hHead_ge]
          have hnn_l : 0 ≤ (1 / 2) * Real.exp (q / 2) * Real.sqrt (q * w_m) := by positivity
          have hnn_r : 0 ≤ E_head_inf w perm m := Real.sqrt_nonneg _
          nlinarith only [h1, hnn_l, hnn_r]
        calc E_tail q w perm m ≤ Real.exp 1 * (Real.exp (q / 2) * Real.sqrt (q * w_m)) := by
              have hrew : Real.exp 1 * Real.exp (q / 2) * Real.sqrt (q * w_m) =
                  Real.exp 1 * (Real.exp (q / 2) * Real.sqrt (q * w_m)) := by ring
              linarith only [hEtail_le, hrew]
          _ ≤ Real.exp 1 * (2 * E_head_inf w perm m) := mul_le_mul_of_nonneg_left hsq (Real.exp_pos 1).le
          _ = 2 * Real.exp 1 * E_head_inf w perm m := by ring
      have hE_le_3e : E_func (.finite q hq1) w perm ≤ 3 * Real.exp 1 * E_head_inf w perm m := by
        linarith only [hE_split, hE_head_le, hEtail_le_head]
      have h2 : (0.02 / (3 * Real.exp 1)) * (E_func (.finite q hq1) w perm / Real.sqrt B) ≤
          0.02 * (E_head_inf w perm m / Real.sqrt B) := by
        have hdiv := div_le_div_of_nonneg_right hE_le_3e (Real.sqrt_nonneg B)
        have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ 0.02 / (3 * Real.exp 1))
        have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
        have h3 : (0.02 / (3 * Real.exp 1)) * (3 * Real.exp 1 * E_head_inf w perm m / Real.sqrt B) =
            0.02 * (E_head_inf w perm m / Real.sqrt B) := by field_simp
        linarith only [hmul, h3]
      exact le_trans (mul_le_mul_of_nonneg_right hconst_small
        (div_nonneg (E_func_pos hK _ hw_pos perm).le (Real.sqrt_nonneg B))) (le_trans h2 hHead_LB)

theorem lower_bound_exp {K J : ℕ} (hK : 0 < K) (hJ : 0 < J)
    {R B δ : ℝ} (hR : 0 < R) (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    {c : Fin J → ℝ} (hc : ∀ j, 0 < c j)
    {σ2 : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ2 k j) (hσ8 : ∀ k j, σ2 k j ≤ R ^ 2 / 8)
    (p : LpParam) (perm : Equiv.Perm (Fin K)) (hanti : Antitone (wVec hJ c σ2 ∘ perm))
    (hB : LargeBudget hJ p δ B c σ2 perm) :
    (1 / (256 * Real.sqrt 6)) * (E_func p (wVec hJ c σ2) perm / Real.sqrt B) ≤
      Q_minimax hJ R B c σ2 p δ := by
  cases p with
  | finite q hq1 =>
    by_cases hq6 : q ≤ 6
    · exact lower_bound_exp_le6 hK hJ hR hδ0 hδ4 hq1 hq6 hc hσ hσ8 perm hB
    · exact lower_bound_exp_gt6 hK hJ hR hδ0 hδ4 hq1 (not_le.mp hq6) hc hσ hσ8 perm hanti hB
  | infty =>
    have hHead := lower_bound_exp_head hK hJ hR hδ0 hδ4 hc hσ hσ8 .infty perm hanti hB K hK le_rfl
      (fun i _ => by dsimp only [lam]; linarith [one_le_log_exp_mul_succ i.1])
    have hE_eq : E_head_inf (wVec hJ c σ2) perm K = E_func .infty (wVec hJ c σ2) perm := by
      dsimp only [E_head_inf, E_func]
      have huniv : headIdx (K := K) K = Finset.univ := by ext i; simp [headIdx]
      rw [huniv]
    rw [hE_eq] at hHead
    have hBpos : 0 < B := largeBudget_pos hK hJ hδ0 hδ4 hc σ2 .infty perm hB
    have hsq6_gt : (2.4 : ℝ) < Real.sqrt 6 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hc_le : (1 / (256 * Real.sqrt 6) : ℝ) ≤ 0.02 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    exact le_trans (mul_le_mul_of_nonneg_right hc_le
      (div_nonneg (E_func_pos hK .infty (fun k => wVec_pos hJ hc hσ k) perm).le (Real.sqrt_nonneg B))) hHead

theorem lower_bound {K J : ℕ} (hK : 0 < K) (hJ : 0 < J)
    {R B δ : ℝ} (hR : 0 < R) (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    {c : Fin J → ℝ} (hc : ∀ j, 0 < c j)
    {σ2 : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ2 k j) (hσ8 : ∀ k j, σ2 k j ≤ R ^ 2 / 8)
    (p : LpParam) (perm : Equiv.Perm (Fin K)) (hanti : Antitone (wVec hJ c σ2 ∘ perm))
    (hB : LargeBudget hJ p δ B c σ2 perm) :
    (1 / 1500 : ℝ) * Psi p δ B (wVec hJ c σ2) perm ≤ Q_minimax hJ R B c σ2 p δ := by
  have hBpos : 0 < B := largeBudget_pos hK hJ hδ0 hδ4 hc σ2 p perm hB
  have hlog_pos : 0 < Real.log (1 / δ) := log_inv_delta_pos hδ0 hδ4
  have hw_pos : ∀ k, 0 < wVec hJ c σ2 k := fun k => wVec_pos hJ hc hσ k
  have hExp := lower_bound_exp hK hJ hR hδ0 hδ4 hc hσ hσ8 p perm hanti hB
  have hConf := lower_bound_conf hK hJ hR hδ0 hδ4 hc hσ hσ8 p perm hB
  rw [Real.sqrt_div hlog_pos.le] at hConf
  have hsq6_lt : Real.sqrt 6 < 2.45 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h1 : (2 / 1500 : ℝ) ≤ 1 / (256 * Real.sqrt 6) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have h2 : (2 / 1500 : ℝ) ≤ 0.15 := by norm_num
  have hE_nn : 0 ≤ E_func p (wVec hJ c σ2) perm / Real.sqrt B :=
    div_nonneg (E_func_pos hK p hw_pos perm).le (Real.sqrt_nonneg B)
  have hC_nn : 0 ≤ Real.sqrt (Real.log (1 / δ)) * C_func p (wVec hJ c σ2) / Real.sqrt B :=
    div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (C_func_pos hK p hw_pos).le) (Real.sqrt_nonneg B)
  have hE_part : (2 / 1500 : ℝ) * (E_func p (wVec hJ c σ2) perm / Real.sqrt B) ≤
      Q_minimax hJ R B c σ2 p δ :=
    le_trans (mul_le_mul_of_nonneg_right h1 hE_nn) hExp
  have hC_part : (2 / 1500 : ℝ) * (Real.sqrt (Real.log (1 / δ)) * C_func p (wVec hJ c σ2) / Real.sqrt B) ≤
      Q_minimax hJ R B c σ2 p δ := by
    have hrew : 0.15 * (Real.sqrt (Real.log (1 / δ)) / Real.sqrt B) * C_func p (wVec hJ c σ2) =
        0.15 * (Real.sqrt (Real.log (1 / δ)) * C_func p (wVec hJ c σ2) / Real.sqrt B) := by ring
    rw [hrew] at hConf
    exact le_trans (mul_le_mul_of_nonneg_right h2 hC_nn) hConf
  have hPsi_split : Psi p δ B (wVec hJ c σ2) perm =
      E_func p (wVec hJ c σ2) perm / Real.sqrt B +
      Real.sqrt (Real.log (1 / δ)) * C_func p (wVec hJ c σ2) / Real.sqrt B := by unfold Psi; ring
  rw [hPsi_split]
  linarith

-- Main Two-Sided Minimax Theorem for FRL-560
theorem main_theorem {K J : ℕ} (hK : 0 < K) (hJ : 0 < J)
    {R B δ : ℝ} (hR : 0 < R) (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    {c : Fin J → ℝ} (hc : ∀ j, 0 < c j)
    {σ2 : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ2 k j) (hσ8 : ∀ k j, σ2 k j ≤ R ^ 2 / 8)
    (p : LpParam) (perm : Equiv.Perm (Fin K)) (hanti : Antitone (wVec hJ c σ2 ∘ perm))
    (hB : LargeBudget hJ p δ B c σ2 perm) :
    (1 / 1500 : ℝ) * Psi p δ B (wVec hJ c σ2) perm ≤ Q_minimax hJ R B c σ2 p δ ∧
    Q_minimax hJ R B c σ2 p δ ≤ 5600 * Psi p δ B (wVec hJ c σ2) perm :=
  ⟨lower_bound hK hJ hR hδ0 hδ4 hc hσ hσ8 p perm hanti hB,
   upper_bound hK hJ hR hδ0 hδ4 hc hσ p perm hB⟩

end

end

end FrontierRL.FRL560

namespace FrontierRL.FRL560.Certificate

open Finset Real MeasureTheory ProbabilityTheory
open scoped ENNReal

def weakVarBound : Prop :=
  ∀ (K : ℕ) (p : LpParam) (S : Finset (Fin K)) (a u : Fin K → ℝ),
    u ∈ dualBallOn p S →
    Real.sqrt (∑ k ∈ S, (u k) ^ 2 * (a k) ^ 2) ≤ lpNormOn (weakVarExp p) S a

theorem checkedWeakVarBound : weakVarBound :=
  fun _ p S _ _ hu => weakVar_le p S hu

def lugosiMendelsonBound : Prop :=
  ∀ (K : ℕ) (S : Finset (Fin K)), S.Nonempty →
    ∀ (q R δ' ε : ℝ) (hq : 1 ≤ q), 0 < R → 0 < δ' → δ' ≤ 1 / 4 → 0 < ε →
    ∀ (ν_k : Fin K → Measure ℝ) [∀ k, IsProbabilityMeasure (ν_k k)]
      (μ v : Fin K → ℝ),
      (∀ k ∈ S, ∀ᵐ x ∂(ν_k k), x ∈ Set.Icc 0 R) →
      (∀ k ∈ S, ∫ x, x ∂(ν_k k) = μ k) →
      (∀ k ∈ S, ∫ x, (x - μ k) ^ 2 ∂(ν_k k) ≤ (v k) ^ 2) →
      let h := Nat.ceil (16 * Real.log (1 / δ'))
      let M := 2 * h + 1
      let ν := Measure.pi ν_k
      let νM := Measure.pi (fun _ : Fin M => ν)
      let radExp := ((2 : ℝ) ^ M)⁻¹ * ∑ signVec : Fin M → Bool,
        ∫ Z, lpNormOn (.finite q hq) S
          (fun k => (1 / (M : ℝ)) * ∑ b : Fin M, rsign (signVec b) * (Z b k - μ k)) ∂νM
      (νM {Z | 16 * lpNormOn (weakVarExp (.finite q hq)) S v + 64 * radExp + ε <
          lpNormOn (.finite q hq) S (lmEst q hq S R ε h Z - μ)}).toReal ≤ δ'

theorem checkedLugosiMendelsonBound : lugosiMendelsonBound :=
  fun _ _ hS _ _ _ _ hq hR hδ'0 hδ'4 hε ν_k _ _ _ hsupp hmean hvar =>
    lemma_U2 hS hq hR hδ'0 hδ'4 hε ν_k hsupp hmean hvar

def headMoMBound : Prop :=
  ∀ (K J : ℕ) (hJ : 0 < J) (R δ δ_H B_H : ℝ),
    0 < δ → δ ≤ 1 / 4 → δ / 2 ≤ δ_H → δ_H ≤ 1 → 0 < δ_H → 0 < B_H →
    ∀ (c : Fin J → ℝ), (∀ j, 0 < c j) →
    ∀ (σ2 : Fin K → Fin J → ℝ), (∀ k j, 0 < σ2 k j) →
    ∀ (perm : Equiv.Perm (Fin K)) (m : ℕ), 1 ≤ m → m ≤ K →
    ∀ (n : Fin K → ℕ),
      (∀ i ∈ headIdx (K := K) m,
        let k := perm i
        let M_i := headBlockM i.1 δ_H
        let denom := ∑ r ∈ headIdx (K := K) m, (headBlockM r.1 δ_H : ℝ) * wVec hJ c σ2 (perm r)
        let b_k := B_H * ((M_i : ℝ) * wVec hJ c σ2 k / denom)
        let g_k := 1 + Nat.floor (b_k / ((M_i : ℝ) * cStar hJ c σ2 k))
        M_i * g_k ≤ n k) →
      let w := wVec hJ c σ2
      let r_H := (2 / Real.sqrt B_H) *
        (4 * E_head_inf w perm m +
          Real.sqrt (20 * Real.log (1 / δ)) * Real.sqrt (∑ i ∈ headIdx (K := K) m, w (perm i)))
      ∃ est_H : ((k : Fin K) → Fin (n k) → ℝ) → (Fin K → ℝ),
        Measurable est_H ∧
        ∀ P : ModelInstance σ2 R,
          (Measure.pi (fun k : Fin K => Measure.pi (fun _ : Fin (n k) => P.law k (jStar hJ c σ2 k)))
            {X | r_H < lpNormOn .infty ((headIdx (K := K) m).image perm) (est_H X - P.mean)}).toReal ≤
            δ_H

theorem checkedHeadMoMBound : headMoMBound :=
  fun _ _ hJ _ _ _ _ hδ0 hδ4 hδH_lo hδH_hi hδH_pos hBH _ hc _ hσ perm m hm hmK n hn_ge =>
    lemma_U4 hJ hδ0 hδ4 hδH_lo hδH_hi hδH_pos hBH hc hσ perm m hm hmK n hn_ge

def upperBound : Prop :=
  ∀ (K J : ℕ), 0 < K → ∀ (hJ : 0 < J)
    (R B δ : ℝ), 0 < R → 0 < δ → δ ≤ 1 / 4 →
    ∀ (c : Fin J → ℝ), (∀ j, 0 < c j) →
    ∀ (σ2 : Fin K → Fin J → ℝ), (∀ k j, 0 < σ2 k j) →
    ∀ (p : LpParam) (perm : Equiv.Perm (Fin K)),
      LargeBudget hJ p δ B c σ2 perm →
      Q_minimax hJ R B c σ2 p δ ≤ 5600 * Psi p δ B (wVec hJ c σ2) perm

theorem checkedUpperBound : upperBound :=
  fun _ _ hK hJ _ _ _ hR hδ0 hδ4 _ hc _ hσ p perm hB =>
    upper_bound hK hJ hR hδ0 hδ4 hc hσ p perm hB

def confidenceLowerBound : Prop :=
  ∀ (K J : ℕ), 0 < K → ∀ (hJ : 0 < J)
    (R B δ : ℝ), 0 < R → 0 < δ → δ ≤ 1 / 4 →
    ∀ (c : Fin J → ℝ), (∀ j, 0 < c j) →
    ∀ (σ2 : Fin K → Fin J → ℝ), (∀ k j, 0 < σ2 k j) → (∀ k j, σ2 k j ≤ R ^ 2 / 8) →
    ∀ (p : LpParam) (perm : Equiv.Perm (Fin K)),
      LargeBudget hJ p δ B c σ2 perm →
      0.15 * Real.sqrt (Real.log (1 / δ) / B) * C_func p (wVec hJ c σ2) ≤
        Q_minimax hJ R B c σ2 p δ

theorem checkedConfidenceLowerBound : confidenceLowerBound :=
  fun _ _ hK hJ _ _ _ hR hδ0 hδ4 _ hc _ hσ hσ8 p perm hB =>
    lower_bound_conf hK hJ hR hδ0 hδ4 hc hσ hσ8 p perm hB

def expectationLowerBound : Prop :=
  ∀ (K J : ℕ), 0 < K → ∀ (hJ : 0 < J)
    (R B δ : ℝ), 0 < R → 0 < δ → δ ≤ 1 / 4 →
    ∀ (c : Fin J → ℝ), (∀ j, 0 < c j) →
    ∀ (σ2 : Fin K → Fin J → ℝ), (∀ k j, 0 < σ2 k j) → (∀ k j, σ2 k j ≤ R ^ 2 / 8) →
    ∀ (p : LpParam) (perm : Equiv.Perm (Fin K)),
      Antitone (wVec hJ c σ2 ∘ perm) →
      LargeBudget hJ p δ B c σ2 perm →
      (1 / (256 * Real.sqrt 6)) * (E_func p (wVec hJ c σ2) perm / Real.sqrt B) ≤
        Q_minimax hJ R B c σ2 p δ

theorem checkedExpectationLowerBound : expectationLowerBound :=
  fun _ _ hK hJ _ _ _ hR hδ0 hδ4 _ hc _ hσ hσ8 p perm hanti hB =>
    lower_bound_exp hK hJ hR hδ0 hδ4 hc hσ hσ8 p perm hanti hB

def lowerBound : Prop :=
  ∀ (K J : ℕ), 0 < K → ∀ (hJ : 0 < J)
    (R B δ : ℝ), 0 < R → 0 < δ → δ ≤ 1 / 4 →
    ∀ (c : Fin J → ℝ), (∀ j, 0 < c j) →
    ∀ (σ2 : Fin K → Fin J → ℝ), (∀ k j, 0 < σ2 k j) → (∀ k j, σ2 k j ≤ R ^ 2 / 8) →
    ∀ (p : LpParam) (perm : Equiv.Perm (Fin K)),
      Antitone (wVec hJ c σ2 ∘ perm) →
      LargeBudget hJ p δ B c σ2 perm →
      (1 / 1500 : ℝ) * Psi p δ B (wVec hJ c σ2) perm ≤ Q_minimax hJ R B c σ2 p δ

theorem checkedLowerBound : lowerBound :=
  fun _ _ hK hJ _ _ _ hR hδ0 hδ4 _ hc _ hσ hσ8 p perm hanti hB =>
    lower_bound hK hJ hR hδ0 hδ4 hc hσ hσ8 p perm hanti hB

def mainTheorem : Prop :=
  ∀ (K J : ℕ), 0 < K → ∀ (hJ : 0 < J)
    (R B δ : ℝ), 0 < R → 0 < δ → δ ≤ 1 / 4 →
    ∀ (c : Fin J → ℝ), (∀ j, 0 < c j) →
    ∀ (σ2 : Fin K → Fin J → ℝ), (∀ k j, 0 < σ2 k j) → (∀ k j, σ2 k j ≤ R ^ 2 / 8) →
    ∀ (p : LpParam) (perm : Equiv.Perm (Fin K)),
      Antitone (wVec hJ c σ2 ∘ perm) →
      LargeBudget hJ p δ B c σ2 perm →
      (1 / 1500 : ℝ) * Psi p δ B (wVec hJ c σ2) perm ≤ Q_minimax hJ R B c σ2 p δ ∧
      Q_minimax hJ R B c σ2 p δ ≤ 5600 * Psi p δ B (wVec hJ c σ2) perm

theorem checkedMainTheorem : mainTheorem :=
  fun _ _ hK hJ _ _ _ hR hδ0 hδ4 _ hc _ hσ hσ8 p perm hanti hB =>
    main_theorem hK hJ hR hδ0 hδ4 hc hσ hσ8 p perm hanti hB

end FrontierRL.FRL560.Certificate

-- Public target comparisons and axiom reports.
example : FrontierRL.FRL560.Certificate.weakVarBound := FrontierRL.FRL560.Certificate.checkedWeakVarBound
#print axioms FrontierRL.FRL560.Certificate.checkedWeakVarBound
example : FrontierRL.FRL560.Certificate.lugosiMendelsonBound := FrontierRL.FRL560.Certificate.checkedLugosiMendelsonBound
#print axioms FrontierRL.FRL560.Certificate.checkedLugosiMendelsonBound
example : FrontierRL.FRL560.Certificate.headMoMBound := FrontierRL.FRL560.Certificate.checkedHeadMoMBound
#print axioms FrontierRL.FRL560.Certificate.checkedHeadMoMBound
example : FrontierRL.FRL560.Certificate.upperBound := FrontierRL.FRL560.Certificate.checkedUpperBound
#print axioms FrontierRL.FRL560.Certificate.checkedUpperBound
example : FrontierRL.FRL560.Certificate.confidenceLowerBound := FrontierRL.FRL560.Certificate.checkedConfidenceLowerBound
#print axioms FrontierRL.FRL560.Certificate.checkedConfidenceLowerBound
example : FrontierRL.FRL560.Certificate.expectationLowerBound := FrontierRL.FRL560.Certificate.checkedExpectationLowerBound
#print axioms FrontierRL.FRL560.Certificate.checkedExpectationLowerBound
example : FrontierRL.FRL560.Certificate.lowerBound := FrontierRL.FRL560.Certificate.checkedLowerBound
#print axioms FrontierRL.FRL560.Certificate.checkedLowerBound
example : FrontierRL.FRL560.Certificate.mainTheorem := FrontierRL.FRL560.Certificate.checkedMainTheorem
#print axioms FrontierRL.FRL560.Certificate.checkedMainTheorem

import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.Convex.StdSimplex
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

/-! Irreversible mentor learning. Finite probability identities, information
accounting, sequential lower experiments and their parameter comparisons. -/

open Finset
open scoped Classical

namespace MentorFrontier
noncomputable section

def Law {S : Type} [Fintype S] (p : S → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

def mean {S : Type} [Fintype S] (p f : S → ℝ) : ℝ :=
  ∑ i, p i * f i

def variation {S : Type} [Fintype S] (p q : S → ℝ) : ℝ :=
  (∑ i, |p i - q i|) / 2

def dominated_set_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (p β : S → ℝ) (A : Finset S) (σ δ : ℝ),
    0 < σ → (∀ i, σ * p i ≤ β i) → (∑ i ∈ A, β i) ≤ δ →
    (∑ i ∈ A, p i) ≤ δ / σ

theorem dominated_set : dominated_set_stmt := by
  intro S fs p β A σ δ hs hd he
  apply (le_div_iff₀ hs).2
  rw [mul_comm, mul_sum]
  exact (sum_le_sum fun i _ => hd i).trans he

def smooth_closed_sets_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (p q β : S → ℝ) (A B : Finset S) (σ : ℝ),
    Law β → Disjoint A B → (∑ i ∈ A, p i) = 1 → (∑ i ∈ B, q i) = 1 →
    (∀ i, σ * p i ≤ β i) → (∀ i, σ * q i ≤ β i) → σ ≤ 1/2

theorem smooth_closed_sets : smooth_closed_sets_stmt := by
  intro S fs p q β A B σ hb h ha hd hp hq
  have key := sum_le_sum_of_subset_of_nonneg (subset_univ (A ∪ B))
    (f := β) fun i _ _ => hb.1 i
  rw [sum_union h, hb.2] at key
  have k₁ := sum_le_sum (s := A) fun i _ => hp i
  have k₂ := sum_le_sum (s := B) fun i _ => hq i
  rw [← mul_sum, ha, mul_one] at k₁
  rw [← mul_sum, hd, mul_one] at k₂
  linarith

def variation_reward_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (p q v : S → ℝ) (H : ℝ), Law p → Law q →
    (∀ i, 0 ≤ v i ∧ v i ≤ H) → 0 ≤ H →
    mean p v - mean q v ≤ H * variation p q

theorem variation_reward : variation_reward_stmt := by
  intro S fs p q v H hp hq hv hh
  have key : ∀ i, p i * v i - q i * v i ≤
      H * |p i - q i| / 2 + H * p i / 2 - H * q i / 2 := by
    intro i
    rcases le_total (q i) (p i) with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hv i).2)]
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (hv i).1]
  have e := sum_le_sum (s := univ) fun i _ => key i
  simp only [sum_sub_distrib, sum_add_distrib, ← sum_div, ← mul_sum,
    hp.2, hq.2] at e
  unfold mean variation
  linarith

def mix_shrink_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (p q r : S → ℝ) (c : ℝ), 0 ≤ c →
    variation (fun i => c*p i + (1-c)*r i) (fun i => c*q i + (1-c)*r i) =
    c * variation p q

theorem mix_shrink : mix_shrink_stmt := by
  intro S fs p q r c hc
  unfold variation
  rw [← mul_div_assoc, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [add_sub_add_right_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hc]

def collapsed_variation_stmt : Prop :=
  ∀ {S B : Type} [Fintype S] [Fintype B] (p q : S → ℝ) (f : S → B),
    variation (fun b => ∑ i ∈ univ.filter (fun i => f i = b), p i)
      (fun b => ∑ i ∈ univ.filter (fun i => f i = b), q i) ≤ variation p q

theorem collapsed_variation : collapsed_variation_stmt := by
  intro S B fs fb p q f
  unfold variation
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ ≤ ∑ b, ∑ i ∈ univ.filter (fun i => f i = b), |p i - q i| := by
      apply sum_le_sum
      intro b _
      rw [← sum_sub_distrib]
      exact abs_sum_le_sum_abs _ _
    _ = _ := by
      simp only [sum_filter]
      rw [sum_comm]
      simp

/-- A path history can include internal learner randomness. Only the
distribution on the next state is needed in the flow equation. -/
def path_values_stmt : Prop :=
  ∀ {S H : Type} [Fintype S] [Fintype H] (T : ℕ)
    (mass : ℕ → H → ℝ) (state : ℕ → H → S) (P : ℕ → H → S → ℝ)
    (V : ℕ → S → ℝ) (r : ℕ → H → ℝ),
    (∀ t < T, mean (mass (t+1)) (fun h => V (t+1) (state (t+1) h)) =
      mean (mass t) (fun h => mean (P t h) (V (t+1)))) →
    (∀ i, V T i = 0) →
    mean (mass 0) (fun h => V 0 (state 0 h)) - (∑ t ∈ range T, mean (mass t) (r t)) =
      ∑ t ∈ range T, mean (mass t)
        (fun h => V t (state t h) - mean (P t h) (V (t+1)) - r t h)

theorem path_values : path_values_stmt := by
  intro S H fs fh T mass state P V r flow term
  let W := fun t => mean (mass t) (fun h => V t (state t h))
  have e : W T = 0 := by simp [W, mean, term]
  have k : ∀ t < T, mean (mass t)
      (fun h => V t (state t h) - mean (P t h) (V (t+1)) - r t h) =
      W t - W (t+1) - mean (mass t) (r t) := by
    intro t ht
    change _ = W t - mean (mass (t+1)) _ - _
    rw [flow t ht]
    simp only [W, mean, mul_sub, sum_sub_distrib]
  rw [sum_congr rfl fun t ht => k t (mem_range.mp ht), sum_sub_distrib,
    sum_range_sub' W T, e, sub_zero]

def witness_variation_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] (P : S → A → S → ℝ) (f : S → A)
    (d report : S → S → ℝ) (a : A) (s z : S) (D L r τ : ℝ),
    0 ≤ L → a = f z → d s z ≤ D → |report s z - d s z| ≤ τ →
    report s z ≤ r + τ →
    (∀ i j, variation (P i (f i)) (P i (f j)) ≤ L*d i j) →
    variation (P s (f s)) (P s a) ≤ L * min D (r+2*τ)

theorem witness_variation : witness_variation_stmt := by
  intro S A fs P f d report a s z D L r τ hl ha hd he hr h
  rw [ha]
  apply (h s z).trans
  exact mul_le_mul_of_nonneg_left (le_min hd (by linarith [(abs_le.mp he).1])) hl

def forced_separation_stmt : Prop :=
  ∀ (d report r τ : ℝ), |report - d| ≤ τ → r + τ < report → r < d

theorem forced_separation : forced_separation_stmt := by
  intro d report r τ herr h
  linarith [(abs_le.mp herr).2]

def finite_mistake_cost_stmt : Prop :=
  ∀ {S H : Type} [Fintype S] [Fintype H] (T : ℕ)
    (mass : ℕ → H → ℝ) (state : ℕ → H → S) (P M : ℕ → H → S → ℝ)
    (V : ℕ → S → ℝ) (r g err : ℕ → H → ℝ) (a : ℝ),
    (∀ t < T, mean (mass (t+1)) (fun h => V (t+1) (state (t+1) h)) =
      mean (mass t) (fun h => mean (P t h) (V (t+1)))) →
    (∀ i, V T i = 0) → (∀ t < T, ∀ i, 0 ≤ V (t+1) i ∧ V (t+1) i ≤ T) →
    (∀ t < T, ∀ h, 0 ≤ mass t h ∧ Law (M t h) ∧ Law (P t h) ∧
      V t (state t h) = g t h + mean (M t h) (V (t+1)) ∧
      g t h - r t h ≤ err t h ∧ variation (M t h) (P t h) ≤ a * err t h) →
    mean (mass 0) (fun h => V 0 (state 0 h)) - (∑ t ∈ range T, mean (mass t) (r t))
      ≤ (1+(T:ℝ)*a) * ∑ t ∈ range T, mean (mass t) (err t)

theorem finite_mistake_cost : finite_mistake_cost_stmt := by
  intro S H fs fh T mass state P M V r g err a flow term hv rows
  rw [path_values T mass state P V r flow term, mul_sum]
  apply sum_le_sum
  intro t ht
  have h := mem_range.mp ht
  unfold mean
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  obtain ⟨hp, hm, hk, bell, cost, tv⟩ := rows t h i
  rw [mul_left_comm (1+(T:ℝ)*a)]
  apply mul_le_mul_of_nonneg_left _ hp
  simp only [bell, mean]
  have diff := variation_reward _ _ _ _ hm hk (hv t h) (by positivity)
  have cmp := diff.trans (mul_le_mul_of_nonneg_left tv (Nat.cast_nonneg T))
  unfold mean at cmp
  linarith

def label_charge_stmt : Prop :=
  ∀ {H : Type} [Fintype H] (a u c : H → ℝ) (A M : ℝ),
    0 ≤ A → (∀ i, 0 ≤ a i ∧ u i ≤ A*c i) →
    mean a c ≤ A*M → mean a u ≤ A^2*M

theorem label_charge : label_charge_stmt := by
  intro H fh a u c A M hA hf hm
  calc
    mean a u ≤ A * mean a c := by
      unfold mean
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      rw [mul_left_comm A]
      exact mul_le_mul_of_nonneg_left (hf i).2 (hf i).1
    _ ≤ A * (A*M) := mul_le_mul_of_nonneg_left hm hA
    _ = _ := by ring

def partition_packing_stmt : Prop :=
  ∀ {E C : Type} [Fintype E] [Fintype C]
    (d : E → E → ℝ) (cell : E → C) (r : ℝ),
    (∀ i j, cell i = cell j → d i j ≤ r) →
    (∀ i j, i ≠ j → r < d i j) → Fintype.card E ≤ Fintype.card C

theorem partition_packing : partition_packing_stmt := by
  intro E C fe fc d cell r bound sep
  apply Fintype.card_le_of_injective cell
  intro i j h
  by_contra bad
  exact (not_lt_of_ge (bound i j h)) (sep i j bad)

def term (x : ℝ) := -x * Real.log x

def phi (x : ℝ) := x * (1-Real.log x)

def entropy {S : Type} [Fintype S] (p : S → ℝ) := ∑ i, term (p i)

lemma term_floor {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    -x * Real.log y ≤ term x := by
  rcases hx.eq_or_lt with h|h
  · simp [term, ← h]
  exact mul_le_mul_of_nonpos_left (Real.log_le_log h hy) (neg_nonpos.mpr hx)

lemma cross_term {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    term x ≤ -x * Real.log y + y - x := by
  rcases hx.eq_or_lt with h|h
  · simpa [term, ← h] using hy.le
  have k := Real.log_le_sub_one_of_pos (div_pos hy h)
  rw [Real.log_div hy.ne' h.ne'] at k
  have e := mul_le_mul_of_nonneg_left k h.le
  rw [mul_sub x (y/x), mul_div_cancel₀ _ h.ne'] at e
  unfold term
  linarith

def sublaw_coding_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (p c : S → ℝ), Law p →
    (∀ i, 0 < c i) → (∑ i, c i) ≤ 1 →
    entropy p ≤ ∑ i, -p i * Real.log (c i)

theorem sublaw_coding : sublaw_coding_stmt := by
  intro S fs p c hp hc h
  have k := sum_le_sum (s := univ) fun i _ => cross_term (hp.1 i) (hc i)
  rw [sum_sub_distrib, sum_add_distrib, hp.2] at k
  unfold entropy
  linarith

def entropy_size_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (p : S → ℝ) (N : ℝ), Law p →
    0 < N → Fintype.card S ≤ N → entropy p ≤ Real.log N

theorem entropy_size : entropy_size_stmt := by
  intro S fs p N hp hn h
  have k := sublaw_coding p (fun _ => 1/N) hp (fun _ => by positivity) (by
    simp only [sum_const, card_univ, nsmul_eq_mul]
    rw [← mul_div_assoc, mul_one]
    exact (div_le_one hn).mpr h)
  simp only [Real.log_div one_ne_zero hn.ne', Real.log_one, zero_sub,
    neg_mul_neg, ← sum_mul, hp.2, one_mul] at k
  exact k

def atom_bound_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (p : S → ℝ) (i : S),
    Law p → p i ≤ 1 ∧ (∀ j, j ≠ i → p j ≤ 1-p i)

theorem atom_bound : atom_bound_stmt := by
  intro S fs p i hp
  have part : ∑ j ∈ univ.erase i, p j = 1-p i := by
    linarith [add_sum_erase _ p (mem_univ i), hp.2]
  constructor
  · rw [← hp.2]
    exact single_le_sum (fun j _ => hp.1 j) (mem_univ i)
  intro j hj
  rw [← part]
  exact single_le_sum (fun k _ => hp.1 k) (mem_erase.mpr ⟨hj, mem_univ _⟩)

def modal_information_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (p : S → ℝ) (m : S), Law p →
    (∀ j, p j ≤ p m) → phi (1-p m) / 2 ≤ entropy p

theorem modal_information : modal_information_stmt := by
  intro S fs p m hp h
  have hm : 0 < p m := by
    by_contra! bad
    have k := sum_nonpos (s := univ) fun i _ => (h i).trans bad
    linarith [hp.2]
  have low := sum_le_sum (s := univ) fun i _ => term_floor (hp.1 i) (h i)
  rw [← sum_mul, sum_neg_distrib, hp.2] at low
  have k := atom_bound p m hp
  have alt := sum_le_sum (s := univ.erase m) fun i hi =>
    term_floor (hp.1 i) (k.2 i (mem_erase.mp hi).1)
  rw [← sum_mul, sum_neg_distrib,
    show ∑ i ∈ univ.erase m, p i = 1-p m by
      linarith [add_sum_erase _ p (mem_univ m), hp.2]] at alt
  have nm : 0 ≤ term (p m) :=
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hm.le)
      (Real.log_nonpos hm.le k.1)
  have part := add_sum_erase univ (fun i => term (p i)) (mem_univ m)
  unfold phi entropy
  linarith [Real.log_le_sub_one_of_pos hm]

def phi_lower_stmt : Prop :=
  ∀ (x : ℝ), 0 ≤ x → x ≤ 1 → x ≤ phi x

theorem phi_lower : phi_lower_stmt := by
  intro x hx hu
  unfold phi
  nlinarith [Real.log_nonpos hx hu]

def phi_mono_stmt : Prop :=
  ∀ (x y : ℝ), 0 ≤ x → x ≤ y → y ≤ 1 → phi x ≤ phi y

theorem phi_mono : phi_mono_stmt := by
  intro x y hx h hy
  rcases (hx.trans h).eq_or_lt with e|e
  · rw [show x = y by linarith]
  have k := cross_term hx e
  unfold term at k
  unfold phi
  nlinarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (Real.log_nonpos e.le hy)]

def phi_amplify_stmt : Prop :=
  ∀ (c x : ℝ), 1 ≤ c → 0 < x → c^2*x ≤ 1 →
    c * phi x / 2 ≤ phi (c*x)

theorem phi_amplify : phi_amplify_stmt := by
  intro c x hc hx h
  have cp : 0 < c := by linarith
  have r := Real.log_nonpos (by positivity : 0 ≤ c^2*x) h
  rw [Real.log_mul (by positivity) hx.ne', Real.log_pow] at r
  norm_num at r
  unfold phi
  rw [Real.log_mul cp.ne' hx.ne']
  have e : 0 ≤ c*x*(1-2*Real.log c-Real.log x) :=
    mul_nonneg (by positivity) (by linarith)
  linarith

/-- Code the modal exception with a separate mass for each action. -/
def exception_code_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (p : S → ℝ) (b : S) (a t : ℝ),
    Law p → Fintype.card S ≤ a → 0 < a → 0 < t → t < 1 →
    entropy p ≤ -p b * Real.log (1-t) - (1-p b) * Real.log (t/a)

theorem exception_code : exception_code_stmt := by
  intro S fs p b a t hp hc ha ht hu
  let c : S → ℝ := fun i => if i = b then 1-t else t/a
  have hpos : ∀ i, 0 < c i := by
    intro i
    unfold c
    split
    · linarith
    · positivity
  have small : (∑ i, c i) ≤ 1 := by
    rw [← add_sum_erase _ c (mem_univ b)]
    have e : (∑ i ∈ univ.erase b, c i) ≤ t := by
      have k : (∑ i ∈ univ.erase b, c i) = ∑ _i ∈ univ.erase b, t/a := by
        apply sum_congr rfl
        intro i hi
        simp [c, (mem_erase.mp hi).1]
      rw [k]
      calc
        _ ≤ ∑ _i : S, t/a := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          fun _ _ _ => by positivity
        _ ≤ t := by
          rw [sum_const, card_univ, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ ha]
          nlinarith
    simp only [c, ↓reduceIte] at e ⊢
    linarith
  apply (sublaw_coding p c hp hpos small).trans
  rw [← add_sum_erase univ _ (mem_univ b)]
  have k : (∑ i ∈ univ.erase b, -p i * Real.log (c i)) =
      ∑ i ∈ univ.erase b, -p i * Real.log (t/a) := by
    apply sum_congr rfl
    intro i hi
    simp [c, (mem_erase.mp hi).1]
  rw [k, ← sum_mul, sum_neg_distrib, show ∑ i ∈ univ.erase b, p i = 1-p b by
    linarith [hp.2, add_sum_erase univ p (mem_univ b)]]
  simp only [c, ↓reduceIte]
  exact le_of_eq (by ring)

def posterior_noise {S Z : Type} [Fintype Z] (w : Z → ℝ) (p : Z → S → ℝ) (b : Z → S) :=
  mean w (fun i => 1 - p i (b i))

def conditional_code_stmt : Prop :=
  ∀ {S Z : Type} [Fintype S] [Fintype Z] (w : Z → ℝ) (p : Z → S → ℝ)
    (b : Z → S) (a t : ℝ),
    Law w → (∀ i, Law (p i)) → Fintype.card S ≤ a → 1 ≤ a → 0 < t →
    t ≤ 1/2 → posterior_noise w p b ≤ t →
    mean w (fun i => entropy (p i)) ≤ t * (1+Real.log a-Real.log t)

theorem conditional_code : conditional_code_stmt := by
  intro S Z fs fz w p b a t hw hp hc ha ht hu hv
  have ap : 0 < a := by linarith
  have tu : 0 < 1-t := by linarith
  have hd : 0 < t/a := by positivity
  have cmp : t/a ≤ 1-t := by
    rw [div_le_iff₀ ap]
    nlinarith
  have c := Real.log_le_log hd cmp
  let v := posterior_noise w p b
  have bound : mean w (fun i => entropy (p i)) ≤
      -Real.log (1-t) + v * (Real.log (1-t) - Real.log (t/a)) := by
    calc
      _ ≤ ∑ i, (w i * (-Real.log (1-t)) +
          w i * (1-p i (b i)) * (Real.log (1-t) - Real.log (t/a))) := by
        apply sum_le_sum
        intro i _
        have z := mul_le_mul_of_nonneg_left
          (exception_code (p i) (b i) a t (hp i) hc ap ht (by linarith)) (hw.1 i)
        linarith
      _ = _ := by rw [sum_add_distrib, ← sum_mul, ← sum_mul, hw.2, one_mul]; rfl
  have e := mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr c)
  have f := cross_term tu.le (by norm_num : (0:ℝ) < 1)
  rw [Real.log_one, mul_zero] at f
  unfold term at f
  change v ≤ t at hv
  change v * _ ≤ _ at e
  rw [Real.log_div ht.ne' ap.ne'] at bound e
  linarith

def tuning_constant_stmt : Prop :=
  ∀ (a : ℝ), 2 ≤ a →
    1 + Real.log a - Real.log (1/(128*a)) ≤ (128*a)/4

theorem tuning_constant : tuning_constant_stmt := by
  intro a ha
  have ap : 0 < a := by linarith
  rw [Real.log_div one_ne_zero (by positivity), Real.log_one,
    Real.log_mul (by norm_num) ap.ne', show (128:ℝ) = 2^7 by norm_num, Real.log_pow]
  norm_num
  linarith [Real.log_le_sub_one_of_pos ap, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

def tuning_bound_stmt : Prop :=
  ∀ (a x : ℝ), 2 ≤ a → 0 < x → x ≤ 1 →
    let t := 1/(128*a)*x
    t * (1+Real.log a-Real.log t) ≤ phi x / 4

theorem tuning_bound : tuning_bound_stmt := by
  intro a x ha hx hu
  have ap : 0 < a := by linarith
  dsimp only
  rw [Real.log_mul (by positivity) hx.ne', one_div, inv_mul_eq_div,
    div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  unfold phi
  have k := tuning_constant a ha
  have logx := Real.log_nonpos hx.le hu
  rw [one_div] at k
  nlinarith [mul_le_mul_of_nonneg_left k hx.le,
    mul_nonneg_of_nonpos_of_nonpos (show x*Real.log x ≤ 0 from
      mul_nonpos_of_nonneg_of_nonpos hx.le logx) (show 1-32*a ≤ 0 by linarith)]

def ask_information_stmt : Prop :=
  ∀ {S Z : Type} [Fintype S] [Fintype Z] (w : Z → ℝ) (p : Z → S → ℝ)
    (y : S → ℝ) (b : Z → S) (m : S) (a z : ℝ),
    Law w → (∀ i, Law (p i)) → Law y → (∀ i, y i ≤ y m) →
    Fintype.card S ≤ a → 2 ≤ a → 0 < z → z ≤ 1-y m →
    posterior_noise w p b ≤ (1/(128*a)) * (1-y m) →
    phi z / 4 ≤ entropy y - mean w (fun i => entropy (p i))

theorem ask_information : ask_information_stmt := by
  intro S Z fs fz w p y b m a z hw hp hy hm hc ha hz hu hv
  have ap : 0 < a := by linarith
  have yp := hz.trans_le hu
  have yu : 1-y m ≤ 1 := by linarith [hy.1 m]
  have small : 1 / (128*a) * (1-y m) ≤ 1/2 := by
    rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith
  have k := conditional_code w p b a _ hw hp hc (by linarith) (by positivity) small hv
  linarith [modal_information y m hy hm, tuning_bound a _ ha yp yu, phi_mono _ _ hz.le hu yu]

lemma term_mul (x y : ℝ) : term (x*y) = y*term x + x*term y := by
  by_cases hx : x = 0
  · simp [hx, term]
  by_cases hy : y = 0
  · simp [hy, term]
  unfold term
  rw [Real.log_mul hx hy]
  ring

def joint_decomposition_stmt : Prop :=
  ∀ {Z S : Type} [Fintype Z] [Fintype S] (w : Z → ℝ) (p : Z → S → ℝ),
    (∀ i, Law (p i)) →
    (∑ i, ∑ j, term (w i * p i j)) =
      entropy w + mean w (fun i => entropy (p i))

theorem joint_decomposition : joint_decomposition_stmt := by
  intro Z S fz fs w p hp
  unfold entropy mean
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [term_mul, sum_add_distrib, ← sum_mul, ← mul_sum, (hp i).2, one_mul]

def posterior_swap_stmt : Prop :=
  ∀ {Z S : Type} [Fintype Z] [Fintype S] (w : Z → ℝ) (p : Z → S → ℝ)
    (y : S → ℝ) (u : S → Z → ℝ),
    (∀ i, Law (p i)) → (∀ j, Law (u j)) →
    (∀ i j, w i * p i j = y j * u j i) →
    entropy w - mean y (fun j => entropy (u j)) =
      entropy y - mean w (fun i => entropy (p i))

theorem posterior_swap : posterior_swap_stmt := by
  intro Z S fz fs w p y u hp hu h
  have k := joint_decomposition w p hp
  simp only [h] at k
  rw [sum_comm, joint_decomposition y u hu] at k
  linarith

def entropy_mixture_stmt : Prop :=
  ∀ {Z S : Type} [Fintype Z] [Fintype S] (w : Z → ℝ) (p : Z → S → ℝ) (y : S → ℝ),
    Law w → (∀ i, Law (p i)) → (∀ j, y j = mean w (fun i => p i j)) →
    mean w (fun i => entropy (p i)) ≤ entropy y

theorem entropy_mixture : entropy_mixture_stmt := by
  intro Z S fz fs w p y hw hp hy
  unfold mean entropy
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  have he := hy j
  unfold mean at he
  have nn : ∀ i, 0 ≤ w i * p i j := fun i => mul_nonneg (hw.1 i) ((hp i).1 j)
  have pos : 0 ≤ y j := he.symm ▸ sum_nonneg fun i _ => nn i
  rcases pos.eq_or_lt with h|h
  · have hz : ∀ i, w i * p i j = 0 := by
      intro i
      apply le_antisymm _ (nn i)
      exact (single_le_sum (fun k _ => nn k) (mem_univ i)).trans_eq (he.symm.trans h.symm)
    simp [← h, term, mul_neg, ← mul_assoc, hz]
  calc
    _ ≤ ∑ i, (-(w i * p i j) * Real.log (y j) + w i * y j - w i*p i j) := by
      apply sum_le_sum
      intro i _
      have k := mul_le_mul_of_nonneg_left (cross_term ((hp i).1 j) h) (hw.1 i)
      linarith
    _ = _ := by
      rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← sum_mul,
        sum_neg_distrib, hw.2, ← he]
      unfold term
      ring

def posterior_drop_stmt : Prop :=
  ∀ {Z S : Type} [Fintype Z] [Fintype S] (w : Z → ℝ) (p : Z → S → ℝ)
    (y : S → ℝ) (u : S → Z → ℝ) (b : Z → S) (m : S) (a z : ℝ),
    Law w → Law y → (∀ i, Law (p i)) → (∀ j, Law (u j)) →
    (∀ i j, w i * p i j = y j * u j i) → (∀ i, y i ≤ y m) →
    Fintype.card S ≤ a → 2 ≤ a → 0 < z →
    (if z ≤ 1-y m ∧ posterior_noise w p b ≤ 1/(128*a)*(1-y m)
      then phi z / 4 else 0) ≤ entropy w - mean y (fun j => entropy (u j))

theorem posterior_drop : posterior_drop_stmt := by
  intro Z S fz fs w p y u b m a z hw hy hp hu hj h hc ha hz
  rw [posterior_swap w p y u hp hu hj]
  split
  next htest => exact ask_information w p y b m a z hw hp hy h hc ha hz htest.1 htest.2
  next =>
    apply sub_nonneg.mpr
    apply entropy_mixture w p y hw hp
    intro j
    simp only [mean, hj, ← mul_sum, (hu j).2, mul_one]

def transcript_account_stmt : Prop :=
  ∀ (T : ℕ) (ask H : ℕ → ℝ) (z r C B : ℝ),
    1 ≤ C → 0 < r → C^2*r ≤ 1 → z = C*r →
    (∀ t < T, 0 ≤ ask t ∧ ask t*(phi z/4) ≤ H t - H (t+1)) →
    0 ≤ H T → H 0 ≤ B * phi r →
    (∑ t ∈ range T, ask t) ≤ 8*B/C

theorem transcript_account : transcript_account_stmt := by
  intro T ask H z r C B hc hr ht hz h he h0
  have k := sum_le_sum (s := range T) fun i hi => (h i (mem_range.mp hi)).2
  rw [← sum_mul, sum_range_sub' H T, hz] at k
  have hn := sum_nonneg (s := range T) fun i hi => (h i (mem_range.mp hi)).1
  have c : 0 < C := by linarith
  have p : 0 < phi r := hr.trans_le (phi_lower r hr.le (by
    nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ C^2 by nlinarith) hr.le]))
  have d := mul_le_mul_of_nonneg_left (phi_amplify C r hc hr ht) hn
  apply (le_div_iff₀ c).2
  apply le_of_mul_le_mul_right _ p
  linarith

def no_test_stmt : Prop :=
  ∀ (p v a z : ℝ), 0 < a → 0 ≤ z → 0 ≤ v →
    ¬ (z ≤ p ∧ v ≤ 1/(128*a)*p) → p ≤ z+128*a*v

theorem no_test : no_test_stmt := by
  intro p v a z ha hz hv h
  by_cases k : z ≤ p
  · have e := lt_of_not_ge (fun q => h ⟨k, q⟩)
    rw [one_div, inv_mul_eq_div, div_lt_iff₀ (by positivity)] at e
    linarith
  · linarith [show 0 ≤ 128*a*v by positivity]

def information_mistakes_stmt : Prop :=
  ∀ {H : Type} [Fintype H] (w p v : H → ℝ) (a T r C : ℝ),
    0 < a → 0 ≤ r → 0 ≤ C → (∀ i, 0 ≤ w i) → (∑ i, w i) = T →
    (∀ i, 0 ≤ v i ∧ (p i = 0 ∨ ¬ (C*r ≤ p i ∧ v i ≤ 1/(128*a)*p i))) →
    mean w v ≤ T*r → mean w p ≤ (C+128*a)*T*r

theorem information_mistakes : information_mistakes_stmt := by
  intro H fh w p v a T r C ha hr hc hw ht h hv
  have e : ∀ i, w i*p i ≤ w i*(C*r) + 128*a*(w i*v i) := by
    intro i
    rw [mul_left_comm (128*a), ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hw i)
    obtain ⟨hn, he⟩ := h i
    rcases he with he|he
    · rw [he]; positivity
    exact no_test _ _ _ _ ha (by positivity) hn he
  have k := sum_le_sum (s := univ) fun i _ => e i
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, ht] at k
  have key := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 128*a)
  unfold mean at key ⊢
  linarith

def prior_budget_stmt : Prop :=
  ∀ (I F q u A C M B : ℝ),
    0 ≤ u → 0 < C → u ≤ 2*q → 256*B ≤ C →
    I ≤ 8*(B*u)/C → F ≤ A^2*M → A^2*M ≤ q/16 → I+F ≤ q/8

theorem prior_budget : prior_budget_stmt := by
  intro I F q u A C M B hu hc hq hb hi hf hm
  have small : 8*(B*u)/C ≤ q/16 := by
    apply (div_le_iff₀ hc).2
    linarith [mul_le_mul_of_nonneg_right hb hu, mul_le_mul_of_nonneg_left hq hc.le]
  linarith

def prior_price_stmt : Prop :=
  ∀ (Q M q b : ℝ), 0 < q → 0 < b → Q ≤ q/8 → M ≤ b →
    8*Q/q + M/b ≤ 2

theorem prior_price : prior_price_stmt := by
  intro Q M q b hq hb q0 m0
  have k := (div_le_one hb).mpr m0
  have e := (div_le_one hq).mpr (show 8*Q ≤ q by linarith)
  linarith

def unpack_price_stmt : Prop :=
  ∀ (Q M q b R T a : ℝ), 0 < q → 0 < b → 0 ≤ Q → 0 ≤ M →
    0 ≤ T → 0 ≤ a → 8*Q/q + M/b ≤ 2 →
    R ≤ T → R ≤ (1+T*a)*M → Q ≤ q ∧ R ≤ min T (2*b*(1+T*a))

theorem unpack_price : unpack_price_stmt := by
  intro Q M q b R T a hq hb hQ hM ht ha hp cap hh
  have x := (div_le_iff₀ hq).mp (show 8*Q/q ≤ 2 by linarith [div_nonneg hM hb.le])
  have y := (div_le_iff₀ hb).mp (show M/b ≤ 2 by
    linarith [show 0 ≤ 8*Q/q by positivity])
  exact ⟨by linarith, le_min cap (hh.trans (by
    rw [mul_comm _ (1+T*a)]
    exact mul_le_mul_of_nonneg_left y (by positivity)))⟩

def paid_cover_stmt : Prop :=
  ∀ (N d x σ B u r : ℝ), u = d*x → 0 < x → 0 ≤ d → 0 ≤ B →
    Real.log N ≤ B*d*(1+Real.log x-Real.log σ) →
    phi r = (1+Real.log x-Real.log σ)/x →
    Real.log N ≤ B*u*phi r

theorem paid_cover : paid_cover_stmt := by
  intro N d x σ B u r hu hx _ _ h e
  rw [e, hu]
  apply h.trans_eq
  field_simp

def finite_price_intersection_stmt : Prop :=
  ∀ {E P : Type} [Fintype E] [Fintype P]
    (cost : P → E → ℝ) (b : ℝ),
    (∀ p, Law p → ∃ plan, mean p (cost plan) ≤ b) →
    ((¬ ∃ w, Law w ∧ ∀ j, mean w (fun i => cost i j) ≤ b) →
      ∃ c : E → ℝ, (∀ j, 0 ≤ c j) ∧ 0 < ∑ j, c j ∧
        ∀ i, b * ∑ j, c j < mean c (cost i)) →
    ∃ w, Law w ∧ ∀ j, mean w (fun i => cost i j) ≤ b

theorem finite_price_intersection : finite_price_intersection_stmt := by
  intro E P fe fp cost b risk separation
  by_contra h
  obtain ⟨c, hn, he, hs⟩ := separation h
  have law : Law (fun j => c j / ∑ i, c i) :=
    ⟨fun j => div_nonneg (hn j) he.le, by rw [← sum_div, div_self he.ne']⟩
  obtain ⟨plan, hk⟩ := risk _ law
  simp only [mean, div_mul_eq_mul_div, ← sum_div] at hk
  exact (not_le.mpr (hs plan)) ((div_le_iff₀ he).mp hk)

def range_saturation_stmt : Prop :=
  ∀ (T r a C R : ℝ), 0 ≤ T → 0 ≤ a → 1 ≤ C → 1 ≤ C*r →
    R ≤ T → R ≤ C * (T * min 1 (r * (1+T*a)))

theorem range_saturation : range_saturation_stmt := by
  intro T r a C R ht ha hc hr h
  apply h.trans
  rcases le_total 1 (r*(1+T*a)) with e|e
  · rw [min_eq_left e]
    nlinarith
  rw [min_eq_right e]
  have k : 1 ≤ C*r*(1+T*a) := one_le_mul_of_one_le_of_one_le hr (by
    linarith [mul_nonneg ht ha])
  linarith [mul_le_mul_of_nonneg_left k ht]

def dual_basis_stmt : Prop :=
  ∀ {E : Type} [Fintype E] (f : (E → ℝ) →L[ℝ] ℝ) (b : E → ℝ) (u : ℝ),
    (∀ x : E → ℝ, x ≤ b → f x < u) →
    ∃ c : E → ℝ, (∀ j, 0 ≤ c j) ∧ ∀ x, f x = mean c x

theorem dual_basis : dual_basis_stmt := by
  intro E fe f b u h
  let e : E → E → ℝ := fun j i => if j = i then 1 else 0
  refine ⟨fun j => f (e j), ?_, ?_⟩
  · intro j
    have k := h b le_rfl
    by_contra! neg
    let r := (u - f b)/(-f (e j))
    have hr : 0 < r := div_pos (sub_pos.mpr k) (neg_pos.mpr neg)
    have he : b - r • (e j) ≤ b := by
      intro i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e]
      split <;> linarith
    have bad := h _ he
    rw [map_sub, map_smul, smul_eq_mul] at bad
    have eq : r * (-f (e j)) = u - f b :=
      div_mul_cancel₀ _ (neg_ne_zero.mpr neg.ne)
    linarith
  intro x
  calc
    f x = f (∑ j, x j • e j) := congrArg f (pi_eq_sum_univ x)
    _ = _ := by
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, mean, mul_comm]

def finite_separation_stmt : Prop :=
  ∀ {E P : Type} [Fintype E] [Fintype P] [Nonempty P]
    (cost : P → E → ℝ) (b : E → ℝ),
    (¬ ∃ w, Law w ∧ ∀ j, mean w (fun i => cost i j) ≤ b j) →
    ∃ c : E → ℝ, (∀ j, 0 ≤ c j) ∧ 0 < ∑ j, c j ∧
      ∀ i, mean c b < mean c (cost i)

theorem finite_separation : finite_separation_stmt := by
  intro E P fe fp np cost b h
  let V : (P → ℝ) → E → ℝ := fun w j => mean w (fun i => cost i j)
  have cont : Continuous V := by
    apply continuous_pi
    intro j
    exact continuous_finset_sum _ fun i _ => (continuous_apply i).mul continuous_const
  have compact := (isCompact_stdSimplex P).image cont
  have cv : Convex ℝ (V '' stdSimplex ℝ P) := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ a d ha hd he
    refine ⟨a • p + d • q, convex_stdSimplex ℝ P hp hq ha hd he, ?_⟩
    ext j
    simp only [V, mean, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
      mul_assoc, sum_add_distrib, ← mul_sum]
  have dis : Disjoint (Set.Iic b) (V '' stdSimplex ℝ P) := by
    rw [Set.disjoint_left]
    rintro _ hc ⟨p, hp, rfl⟩
    exact h ⟨p, hp, hc⟩
  obtain ⟨f, u, v, he, huv, hk⟩ := geometric_hahn_banach_closed_compact
    (convex_Iic b) isClosed_Iic cv compact dis
  obtain ⟨c, hc, hr⟩ := dual_basis f b u he
  have cmp : ∀ i, mean c b < mean c (cost i) := by
    intro i
    have hi : cost i ∈ V '' stdSimplex ℝ P := by
      refine ⟨Pi.single i 1, single_mem_stdSimplex ℝ i, ?_⟩
      ext j
      simp [V, mean, Pi.single_apply, ite_mul]
    rw [← hr, ← hr]
    exact (he b (Set.mem_Iic.mpr le_rfl)).trans (huv.trans (hk _ hi))
  refine ⟨c, hc, ?_, cmp⟩
  by_contra! small
  have z : ∀ j, c j = 0 := fun j =>
    le_antisymm ((single_le_sum (fun i _ => hc i) (mem_univ j)).trans small) (hc j)
  obtain ⟨i⟩ := np
  simpa [mean, z] using cmp i

def finite_minimax_stmt : Prop :=
  ∀ {E P : Type} [Fintype E] [Fintype P] [Nonempty P]
    (cost : P → E → ℝ) (b : ℝ),
    (∀ p, Law p → ∃ plan, mean p (cost plan) ≤ b) →
    ∃ w, Law w ∧ ∀ j, mean w (fun i => cost i j) ≤ b

theorem finite_minimax : finite_minimax_stmt := by
  intro E P fe fp np cost b h
  apply finite_price_intersection cost b h
  intro bad
  obtain ⟨c, hn, hp, hi⟩ := finite_separation cost (fun _ => b) bad
  refine ⟨c, hn, hp, ?_⟩
  intro i
  rw [mul_comm, sum_mul]
  exact hi i

def mean_transpose_stmt : Prop :=
  ∀ {E P : Type} [Fintype E] [Fintype P] (p : E → ℝ) (w : P → ℝ)
    (R : P → E → ℝ), mean w (fun i => mean p (R i)) =
      mean p (fun j => mean w (fun i => R i j))

theorem mean_transpose : mean_transpose_stmt := by
  intro E P fe fp p w R
  simp only [mean, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

def pure_at_most_stmt : Prop :=
  ∀ {P : Type} [Fintype P] (w r : P → ℝ) (b : ℝ),
    Law w → mean w r ≤ b → ∃ i, r i ≤ b

theorem pure_at_most : pure_at_most_stmt := by
  intro P fp w r b hw h
  by_contra! bad
  have e : ∃ i, 0 < w i := by
    by_contra! neg
    have s := sum_nonpos (s := univ) fun i _ => neg i
    linarith [hw.2]
  obtain ⟨i, hi⟩ := e
  have k : ∑ i, w i * b < mean w r :=
    sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (bad i).le (hw.1 i))
      ⟨i, mem_univ i, mul_lt_mul_of_pos_left (bad i) hi⟩
  rw [← sum_mul, hw.2, one_mul] at k
  exact k.not_ge h

def regret_query_prices_stmt : Prop :=
  ∀ {E P : Type} [Fintype E] [Fintype P] (R Q : P → E → ℝ)
    (b q : ℝ) (free : P), (∀ j, Q free j ≤ q) →
    ((∃ w, Law w ∧ ∀ j, mean w (fun i => R i j) ≤ b ∧
      mean w (fun i => Q i j) ≤ q) ↔
    ∀ p v : E → ℝ, Law p → (∀ j, 0 ≤ v j) →
      ∃ i, mean p (R i) + mean v (Q i) ≤ b + q * ∑ j, v j)

theorem regret_query_prices : regret_query_prices_stmt := by
  intro E P fe fp R Q b q free hfree
  constructor
  · rintro ⟨w, hw, h⟩ p v hp hv
    apply pure_at_most w _ _ hw
    have bound : mean w (fun i => mean p (R i)) ≤ b := by
      rw [mean_transpose]
      have k := sum_le_sum (s := univ)
        fun j _ => mul_le_mul_of_nonneg_left (h j).1 (hp.1 j)
      rw [← sum_mul, hp.2, one_mul] at k
      exact k
    have price : mean w (fun i => mean v (Q i)) ≤ q * ∑ j, v j := by
      rw [mean_transpose, mul_comm, sum_mul]
      exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j).2 (hv j)
    simpa only [mean, mul_add, sum_add_distrib] using add_le_add bound price
  intro dual
  letI : Nonempty P := ⟨free⟩
  let cost : P → E ⊕ E → ℝ := fun i => Sum.elim (R i) (Q i)
  let cap : E ⊕ E → ℝ := Sum.elim (fun _ => b) (fun _ => q)
  by_contra bad
  have none : ¬ ∃ w, Law w ∧ ∀ j, mean w (fun i => cost i j) ≤ cap j := by
    rintro ⟨w, hw, h⟩
    exact bad ⟨w, hw, fun j => ⟨h (.inl j), h (.inr j)⟩⟩
  obtain ⟨c, hc, _, hs⟩ := finite_separation cost cap none
  let p : E → ℝ := fun j => c (.inl j)
  let v : E → ℝ := fun j => c (.inr j)
  let m := ∑ j, p j
  have strict : ∀ i, m*b + (∑ j, v j)*q < mean p (R i) + mean v (Q i) := by
    intro i
    have e := hs i
    simp only [mean, cost, cap, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      ← sum_mul] at e
    exact e
  have pn : ∀ j, 0 ≤ p j := fun _ => hc _
  have vn : ∀ j, 0 ≤ v j := fun _ => hc _
  have pos : 0 < m := by
    by_contra! h
    have z : ∀ j, p j = 0 := fun j =>
      le_antisymm ((single_le_sum (fun i _ => pn i) (mem_univ j)).trans h) (pn j)
    have k := strict free
    have e := sum_le_sum (s := univ) fun j _ =>
      mul_le_mul_of_nonneg_left (hfree j) (vn j)
    rw [← sum_mul] at e
    simp only [mean, m, z, zero_mul, sum_const_zero, zero_add] at k
    exact k.not_ge e
  obtain ⟨i, hi⟩ := dual (fun j => p j/m) (fun j => v j/m)
    ⟨fun j => div_nonneg (pn j) pos.le, by rw [← sum_div, show ∑ j, p j = m from rfl,
      div_self pos.ne']⟩ (fun j => div_nonneg (vn j) pos.le)
  simp only [mean, div_mul_eq_mul_div, ← sum_div] at hi
  rw [← add_div, div_le_iff₀ pos, add_mul, mul_assoc, div_mul_cancel₀ _ pos.ne'] at hi
  have k := strict i
  unfold mean at k
  linarith

/-- A wrong modal proposal leaves at most half the mass on the true label. -/
def modal_wrong_stmt : Prop :=
  ∀ {A : Type} [Fintype A] (p : A → ℝ) (b y : A),
    (∀ i, 0 ≤ p i) → b ≠ y → p y ≤ p b → 2 * p y ≤ ∑ i, p i

theorem modal_wrong : modal_wrong_stmt := by
  intro A fa p b y hn h hy
  have k := single_le_sum (f := p) (fun i _ => hn i)
    (mem_erase.mpr ⟨h, mem_univ b⟩ : b ∈ univ.erase y)
  linarith [add_sum_erase univ p (mem_univ y)]

def weight_step_stmt : Prop :=
  ∀ {E : Type} [Fintype E] (w : E → ℝ) (correct : Finset E),
    2 * (∑ i ∈ correct, w i) ≤ ∑ i, w i →
    (∑ i, (if i ∈ correct then w i else w i / 2)) ≤ (3/4) * ∑ i, w i

theorem weight_step : weight_step_stmt := by
  intro E fe w correct h
  have k := sum_add_sum_compl correct (fun i => if i ∈ correct then w i else w i/2)
  rw [← k]
  have a : (∑ i ∈ correct, (if i ∈ correct then w i else w i / 2)) = ∑ i ∈ correct, w i :=
    sum_congr rfl fun i hi => if_pos hi
  have d : (∑ i ∈ correctᶜ, (if i ∈ correct then w i else w i / 2)) =
      ∑ i ∈ correctᶜ, w i / 2 :=
    sum_congr rfl fun i hi => if_neg (mem_compl.mp hi)
  rw [a, d, ← sum_div]
  linarith [sum_add_sum_compl correct w]

def weight_history_stmt : Prop :=
  ∀ (T : ℕ) (W : ℕ → ℝ) (bad : ℕ → ℕ),
    W 0 = 1 → (∀ t < T, W (t+1) ≤ W t * (3/4)^bad t) →
    W T ≤ (3/4 : ℝ) ^ (∑ t ∈ range T, bad t)

theorem weight_history : weight_history_stmt := by
  intro T W bad h
  induction T with
  | zero => intro _; simp [h]
  | succ T ih =>
    intro hstep
    rw [sum_range_succ, pow_add]
    exact (hstep T (by omega)).trans (mul_le_mul_of_nonneg_right
      (ih (fun t ht => hstep t (by omega))) (by positivity))

def cover_losses_stmt : Prop :=
  ∀ (N W : ℝ) (M J : ℕ), 0 < N →
    1/(N*2^M) ≤ W → W ≤ (3/4)^J →
    (J:ℝ)*Real.log (4/3) ≤ Real.log N + (M:ℝ)*Real.log 2

theorem cover_losses : cover_losses_stmt := by
  intro N W M J hn h1 h2
  have k := Real.log_le_log (by positivity) (h1.trans h2)
  rw [Real.log_div one_ne_zero (by positivity), Real.log_mul hn.ne' (by positivity),
    Real.log_one, Real.log_pow, Real.log_pow, Real.log_div (by norm_num) (by norm_num)] at k
  rw [Real.log_div (by norm_num) (by norm_num)]
  linarith

def audit_charge_stmt : Prop :=
  ∀ {E : Type} [Fintype E] (J M w : E → ℝ) (p B : ℝ), 0 < p →
    (∀ i, 0 ≤ w i ∧ p*M i ≤ J i) → mean w J ≤ B → mean w M ≤ B/p

theorem audit_charge : audit_charge_stmt := by
  intro E fe J M w p B hp h hb
  rw [le_div_iff₀ hp, mul_comm]
  apply le_trans _ hb
  unfold mean
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm p]
  exact mul_le_mul_of_nonneg_left (h i).2 (h i).1

def explicit_budget_stmt : Prop :=
  ∀ (q T A B m p F I J : ℝ), 0 < T → 0 < A → 3*B ≤ q →
    m ≤ q / (3*A) → p = q / (3*T) → F ≤ A*m → I ≤ p*T → J ≤ B →
    F+I+J ≤ q

theorem explicit_budget : explicit_budget_stmt := by
  intro q T A B m p F I J ht ha hb hm hp hf hi hj
  rw [hp, div_mul_eq_mul_div] at hi
  have k := (le_div_iff₀ (by positivity : 0 < 3*A)).mp hm
  have e := (le_div_iff₀ (by positivity : 0 < 3*T)).mp hi
  have r : 3*I ≤ q := by apply le_of_mul_le_mul_right _ ht; linarith
  linarith

def prediction_bill_stmt : Prop :=
  ∀ (p R B M T a : ℝ), 0 < p → 0 ≤ T → 0 ≤ a →
    R ≤ T → R ≤ (1+T*a)*M → p*M ≤ B →
    R ≤ min T ((1+T*a)*B/p)

theorem prediction_bill : prediction_bill_stmt := by
  intro p R B M T a hp ht ha hc hr h
  refine le_min hc ((le_div_iff₀ hp).mpr ?_)
  linarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1+T*a),
    mul_le_mul_of_nonneg_right hr hp.le]

/-- First-fatal-step probabilities on a fixed shadow path. -/
def survive (a : ℝ) (n : ℕ) : ℝ := (1-a)^n

def first_death_stmt : Prop :=
  ∀ (a : ℝ) (n : ℕ),
    (∑ i ∈ range n, survive a i * a) = 1 - survive a n

theorem first_death : first_death_stmt := by
  intro a n
  have e : ∀ i, survive a i * a = survive a i - survive a (i+1) := by
    intro i
    unfold survive
    rw [pow_succ]
    ring
  simp only [e, sum_range_sub' (survive a) n]
  simp [survive]

def shadow_product_stmt : Prop :=
  ∀ (a : ℝ) (h : ℕ) (wrong : ℕ → ℕ),
    (∏ i ∈ range h, survive a (wrong i)) =
      survive a (∑ i ∈ range h, wrong i)

theorem shadow_product : shadow_product_stmt := by
  intro a h wrong
  unfold survive
  rw [prod_pow_eq_pow_sum]

def hazard_fraction_stmt : Prop :=
  ∀ (a : ℝ) (m : ℕ), 0 ≤ a → a ≤ 1 →
    (m:ℝ)*a / (1+(m:ℝ)*a) ≤ 1 - survive a m

theorem hazard_fraction : hazard_fraction_stmt := by
  intro a m ha hu
  have e : (1+(m:ℝ)*a)*(1-a)^m ≤ 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, pow_succ]
      have k : (1+((m:ℝ)+1)*a)*(1-a) ≤ 1+(m:ℝ)*a := by
        nlinarith [show 0 ≤ (m:ℝ)*a^2 by positivity, sq_nonneg a]
      exact le_trans (by
        rw [← mul_assoc, mul_right_comm _ ((1-a)^m)]
        exact mul_le_mul_of_nonneg_right k (pow_nonneg (by linarith) _)) ih
  rw [div_le_iff₀ (by positivity)]
  unfold survive
  linarith

def hazard_cap_stmt : Prop :=
  ∀ (a : ℝ) (m : ℕ), 0 ≤ a → a ≤ 1 →
    min 1 ((m:ℝ)*a) / 2 ≤ 1 - survive a m

theorem hazard_cap : hazard_cap_stmt := by
  intro a m ha hu
  apply le_trans _ (hazard_fraction a m ha hu)
  rw [le_div_iff₀ (by positivity)]
  have hn : 0 ≤ (m:ℝ)*a := by positivity
  rcases le_total 1 ((m:ℝ)*a) with h|h
  · rw [min_eq_left h]; linarith
  rw [min_eq_right h]
  nlinarith

def clipped_count_stmt : Prop :=
  ∀ (m k a : ℝ), 0 ≤ m → m ≤ k → 0 < k →
    m / k * min 1 (a*k) ≤ min 1 (m*a)

theorem clipped_count : clipped_count_stmt := by
  intro m k a hm h hk
  apply le_min
  · apply le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (div_nonneg hm hk.le))
    rw [mul_one]
    exact (div_le_one hk).mpr h
  · apply le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (div_nonneg hm hk.le))
    exact le_of_eq (by field_simp)

def hazard_retained_stmt : Prop :=
  ∀ (m : ℕ) (k a : ℝ), (m:ℝ) ≤ k → 0 < k → 0 ≤ a → a ≤ 1 →
    (m:ℝ)/(2*k) * min 1 (a*k) ≤ 1-survive a m

theorem hazard_retained : hazard_retained_stmt := by
  intro m k a hm hk ha hu
  apply le_trans _ (hazard_cap a m ha hu)
  rw [show (m:ℝ)/(2*k) = (m:ℝ)/k/2 by ring, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (clipped_count _ k a (by positivity) hm hk) (by norm_num)

def stopped_mistakes_stmt : Prop :=
  ∀ (T h stop : ℕ) (err : ℕ → ℝ), stop ≤ h → h ≤ T →
    (∀ i, err i ≤ 1) →
    (∑ i ∈ range h, err i) ≤ (∑ i ∈ range stop, err i) + ((T:ℝ)-stop)

theorem stopped_mistakes : stopped_mistakes_stmt := by
  intro T h stop err hs ht hle
  have e := sum_le_sum (s := range (h - stop)) fun i _ => hle (stop+i)
  rw [sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_sub hs] at e
  have k := sum_range_add err stop (h-stop)
  rw [Nat.add_sub_of_le hs] at k
  linarith [show (h:ℝ) ≤ T by exact_mod_cast ht]

def stopped_requests_stmt : Prop :=
  ∀ (live real death b : ℝ), 0 ≤ real → 0 ≤ death → 0 < b →
    (death = 1 ∨ live ≤ real) →
    (if b < live then (1:ℝ) else 0) ≤ death + real/b

theorem stopped_requests : stopped_requests_stmt := by
  intro live actual death b ha hd hb h
  have nn := div_nonneg ha hb.le
  split
  next e =>
    rcases h with h|h
    · linarith
    · linarith [(one_le_div hb).mpr (e.le.trans h)]
  next => linarith

/-- Symmetry of hidden bits after conditioning on a deterministic
query transcript. The unrequested indices form the type S. -/
def bit {S : Type} (h : S → Bool) (i : S) : ℝ := if h i then 1 else 0

def invariant_marginal_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (p : (S → Bool) → ℝ) (v : ℝ),
    Law p → (∀ h, p h ≠ 0 → (∑ i, bit h i) = v) →
    (∀ i j h, p (h ∘ Equiv.swap i j) = p h) →
    ∀ i, Fintype.card S * mean p (fun h => bit h i) = v

theorem invariant_marginal : invariant_marginal_stmt := by
  intro S fs p v hp hmass hsym i
  have e : ∀ j, mean p (fun h => bit h i) = mean p (fun h => bit h j) := by
    intro j
    let perm := (Equiv.swap i j).arrowCongr (Equiv.refl Bool)
    have he : ∀ h, perm h = h ∘ Equiv.swap i j := by
      intro h
      ext s
      simp [perm]
    unfold mean
    rw [← Equiv.sum_comp perm (fun h => p h * bit h i)]
    simp only [he, hsym, bit, Function.comp_apply, Equiv.swap_apply_left]
  calc
    _ = ∑ _j : S, mean p (fun h => bit h i) := by
      rw [sum_const, card_univ, nsmul_eq_mul]
    _ = ∑ j, mean p (fun h => bit h j) := sum_congr rfl fun j _ => e j
    _ = ∑ h, p h * v := by
      unfold mean
      rw [sum_comm]
      apply sum_congr rfl
      intro h _
      rw [← mul_sum]
      by_cases hz : p h = 0
      · simp [hz]
      rw [hmass h hz]
    _ = v := by rw [← sum_mul, hp.2, one_mul]

def unseen_mass_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (p : (S → Bool) → ℝ) (v : ℝ) (A : Finset S),
    Law p → (∀ h, p h ≠ 0 → (∑ i, bit h i) = v) →
    (∀ i j h, p (h ∘ Equiv.swap i j) = p h) →
    Fintype.card S * mean p (fun h => ∑ i ∈ A, bit h i) = A.card * v

theorem unseen_mass : unseen_mass_stmt := by
  intro S fs p v A hp hmass hsym
  have k := invariant_marginal p v hp hmass hsym
  have e := sum_congr (s₁ := A) rfl fun i _ => k i
  simp only [mean, ← mul_sum, sum_const, nsmul_eq_mul] at e
  simp only [mean, mul_sum]
  simp only [mul_sum] at e
  rw [sum_comm]
  exact e

def distinct_expectation_stmt : Prop :=
  ∀ (pos : ℕ → ℝ) (N v : ℝ) (b : ℕ), 0 < N → (b:ℝ) ≤ N →
    pos 0 = 0 →
    (∀ i < b, pos (i+1) = pos i + (v-pos i)/(N-i)) →
    pos b = b*v/N

theorem distinct_expectation : distinct_expectation_stmt := by
  intro pos N v b hn hb h0 h
  induction b with
  | zero => simp [h0]
  | succ b ih =>
    have hle : (b:ℝ) < N := by push_cast at hb; linarith
    rw [h b (by omega), ih hle.le (fun i hi => h i (by omega)), Nat.cast_succ]
    have ne := (sub_pos.mpr hle).ne'
    field_simp

def reverse_markov_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (w X : S → ℝ) (v s : ℝ),
    Law w → 0 ≤ s → (∀ i, X i ≤ v) → 2*s*v ≤ mean w X → 0 < v →
    s ≤ mean w (fun i => if s*v ≤ X i then 1 else 0)

theorem reverse_markov : reverse_markov_stmt := by
  intro S fs w X v s hw hs h hm hv
  have e : ∀ i, w i * X i ≤ w i*(s*v) + w i*(if s*v ≤ X i then 1 else 0)*v := by
    intro i
    have nn := hw.1 i
    split
    · linarith [mul_le_mul_of_nonneg_left (h i) nn, show 0 ≤ w i*(s*v) by positivity]
    next bad => linarith [mul_le_mul_of_nonneg_left (le_of_not_ge bad) nn]
  have a := sum_le_sum (s := univ) fun i _ => e i
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, hw.2] at a
  unfold mean at hm ⊢
  exact le_of_mul_le_mul_right (by linarith) hv

def heavy_tail_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (w X : S → ℝ) (μ : ℝ),
    Law w → 0 < μ → mean w (fun i => (X i-μ)^2) ≤ μ →
    mean w (fun i => if X i < μ/2 then 1 else 0) ≤ 4/μ

theorem heavy_tail : heavy_tail_stmt := by
  intro S fs w X m hw hm hv
  have e : ∀ i, w i * (if X i < m/2 then 1 else 0)*m^2 ≤ 4*(w i*(X i-m)^2) := by
    intro i
    have h := hw.1 i
    rw [mul_assoc, mul_left_comm (4:ℝ)]
    apply mul_le_mul_of_nonneg_left _ h
    split
    next hi => nlinarith [mul_nonneg (sub_nonneg.mpr hi.le) hm.le]
    next => nlinarith [sq_nonneg (X i-m)]
  have k := sum_le_sum (s := univ) fun i _ => e i
  rw [← sum_mul, ← mul_sum] at k
  unfold mean at hv ⊢
  apply (le_div_iff₀ hm).mpr
  apply le_of_mul_le_mul_right _ hm
  linarith

def sparse_success_stmt : Prop :=
  ∀ (N h q R T pBad : ℝ),
    0 < T → 0 < N → 63*N ≤ h → q ≤ N/512 → R ≤ T/64 →
    pBad ≤ 8*N/h + (2*R/T + 16*q/N) + 1/8 → 1/2 ≤ 1-pBad

theorem sparse_success : sparse_success_stmt := by
  intro N h q R T p ht hn hh hq hr hp
  have a : 8*N/h ≤ 8/63 := (div_le_iff₀ (by linarith : 0 < h)).mpr (by linarith)
  have b : 2*R/T ≤ 1/32 := (div_le_iff₀ ht).mpr (by linarith)
  have c : 16*q/N ≤ 1/32 := (div_le_iff₀ hn).mpr (by linarith)
  linarith

def sparse_dichotomy_stmt : Prop :=
  ∀ (N v positive heavy predicted : ℝ),
    0 < N → 0 ≤ v → v ≤ N/16 → v/2 ≤ positive →
    7*N/16 ≤ heavy →
    3*v/64 ≤ predicted-v ∨ 3*v/32 ≤ (heavy-predicted)*positive/N

theorem sparse_dichotomy : sparse_dichotomy_stmt := by
  intro N v positive heavy predicted hn hv hcap hp hh
  rcases le_total (N/4) predicted with h|h
  · left; linarith
  right
  rw [le_div_iff₀ hn]
  linarith [mul_le_mul (show 3*N/16 ≤ heavy-predicted by linarith)
    hp (by linarith) (by linarith)]

def sparse_delayed_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (w : S → ℝ) (M : S → ℕ) (z a : ℝ),
    Law w → 0 ≤ a → a ≤ 1 →
    min 1 (z*a)/2 * mean w (fun i => if z ≤ M i then 1 else 0) ≤
      mean w (fun i => 1-survive a (M i))

theorem sparse_delayed : sparse_delayed_stmt := by
  intro S fs w M z a hw ha hu
  unfold mean
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (hw.1 i)
  apply le_trans _ (hazard_cap a (M i) ha hu)
  dsimp only
  split
  next h =>
    rw [mul_one]
    exact div_le_div_of_nonneg_right (min_le_min le_rfl
      (mul_le_mul_of_nonneg_right h ha)) (by norm_num)
  next =>
    rw [mul_zero]
    positivity

def sparse_direct_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (w : S → ℝ) (M : S → ℕ) (z : ℝ),
    Law w → z * mean w (fun i => if z ≤ M i then 1 else 0) ≤
      mean w (fun i => (M i:ℝ))

theorem sparse_direct : sparse_direct_stmt := by
  intro S fs w M z hw
  unfold mean
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (hw.1 i)
  dsimp only
  split
  next h => simpa using h
  next => simp

def transition_merge_stmt : Prop :=
  ∀ (T r a c R : ℝ), 0 ≤ T → 0 ≤ c →
    c*T*r ≤ R → c*T*min 1 (r*T*a) ≤ R →
    c*T*min 1 (r*(1+T*a)) ≤ 2*R

theorem transition_merge : transition_merge_stmt := by
  intro T r a c R ht hc h1 h2
  rcases le_total 1 (r*T*a) with h|h
  · rw [min_eq_left h] at h2
    linarith [mul_nonneg hc ht, mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) (r*(1+T*a)))
      (mul_nonneg hc ht)]
  rw [min_eq_right h] at h2
  linarith [mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) (r*(1+T*a)))
    (mul_nonneg hc ht)]

def proportional_success_stmt : Prop :=
  ∀ (η N T q R bad : ℝ), 0 < η → η ≤ 1 → 0 < T → 0 < N →
    256*T ≤ η^2*N → q ≤ (1-η)*T → R ≤ η^2*T/256 →
    bad ≤ q/((1-η/2)*T) + 4*R/(η*T) + 8*T/(N*η) + 2*T/N →
    η/4 ≤ 1-bad

theorem proportional_success : proportional_success_stmt := by
  intro η N T q R bad hp hu ht hn h hq hr hb
  have a : q/((1-η/2)*T) ≤ 1-η/2 := by
    apply (div_le_iff₀ (mul_pos (by linarith : 0 < 1-η/2) ht)).mpr
    linarith [show 0 ≤ η^2*T by positivity]
  have b : 4*R/(η*T) ≤ η/64 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have c : 8*T/(N*η) ≤ η/32 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have d : 2*T/N ≤ η/128 := by
    apply (div_le_iff₀ hn).mpr
    linarith [mul_le_mul_of_nonneg_right (show η^2 ≤ η by nlinarith) hn.le]
  linarith

def proportional_first_stmt : Prop :=
  ∀ (η T h requests repeats v N first : ℝ), 0 < η → 0 < T → 0 < N →
    128 ≤ η*T → (1-η/4)*T-1 ≤ h → requests ≤ (1-η/2)*T →
    repeats ≤ η*T/16 → 0 ≤ v → v ≤ η*T/64 →
    3*η*T/64 ≤ first-v ∨ v*η*T/(32*N) ≤ (h-requests-repeats-first)*(v/2)/N

theorem proportional_first : proportional_first_stmt := by
  intro η T h requests repeats v N first hp ht hn h0 hh hq hr hv hcap
  rcases le_total (η*T/16) first with hhi|hlo
  · left; linarith
  right
  rw [div_le_div_iff₀ (by positivity) hn]
  have e : η*T/16 ≤ h-requests-repeats-first := by linarith
  linarith [mul_le_mul_of_nonneg_right e (mul_nonneg hv hn.le)]

def first_alternative_stmt : Prop :=
  ∀ (η T N R : ℝ), 0 < η → 0 < T → 0 < N → 8*T ≤ η*N →
    η*T-T^2/(2*N) ≤ (1+N)*R →
    15*η*T/(16*(1+N)) ≤ R

theorem first_alternative : first_alternative_stmt := by
  intro η T N R hp ht hn h hr
  have e : T^2/(2*N) ≤ η*T/16 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith [mul_le_mul_of_nonneg_right h ht.le]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

structure Marker where
  stage : ℕ
  slot : ℕ
  word : ℕ → ℕ

def tested (x : Marker) (θ : ℕ → ℕ) : Prop :=
  (∀ j < x.stage, θ j = x.word j) ∧ x.slot < θ x.stage

def deeper_test_stmt : Prop :=
  ∀ (x y : Marker) (θ : ℕ → ℕ), tested x θ → tested y θ →
    x.stage < y.stage ∨ (x.stage = y.stage ∧ x.slot ≤ y.slot) →
    ∀ ψ, tested y ψ → tested x ψ

lemma deeper_test : deeper_test_stmt := by
  intro x y θ hx hy h ψ hψ
  have hle : x.stage ≤ y.stage := h.elim le_of_lt (fun k => k.1.le)
  refine ⟨?_, ?_⟩
  · intro j hj
    rw [hψ.1 j (hj.trans_le hle), ← hy.1 j (hj.trans_le hle), hx.1 j hj]
  rcases h with k|⟨e,k⟩
  · rw [hψ.1 _ k, ← hy.1 _ k]
    exact hx.2
  rw [e]
  exact k.trans_lt hψ.2

def laminar_tests_stmt : Prop :=
  ∀ (x y : Marker), (∀ θ, ¬ (tested x θ ∧ tested y θ)) ∨
    (∀ θ, tested x θ → tested y θ) ∨ (∀ θ, tested y θ → tested x θ)

theorem laminar_tests : laminar_tests_stmt := by
  intro x y
  by_cases h : ∃ θ, tested x θ ∧ tested y θ
  · obtain ⟨θ, hx, hy⟩ := h
    right
    by_cases k : x.stage < y.stage ∨ x.stage = y.stage ∧ x.slot ≤ y.slot
    · exact Or.inr (deeper_test x y θ hx hy k)
    exact Or.inl (deeper_test y x θ hy hx (by omega))
  exact Or.inl (not_exists.mp h)

def vc_groups_stmt : Prop :=
  ∀ {X G : Type} [Fintype X] [Fintype G] (group : X → G) (point : X → Marker),
    (∀ w : X → Prop, ∃ θ : G → ℕ → ℕ, ∀ x, tested (point x) (θ (group x)) ↔ w x) →
    Fintype.card X ≤ Fintype.card G

theorem vc_groups : vc_groups_stmt := by
  intro X G fx fg group point shattered
  apply Fintype.card_le_of_injective group
  intro x y h
  obtain ⟨θ, ha⟩ := shattered (fun _ => True)
  have hx := (ha x).mpr trivial
  rw [h] at hx
  rcases laminar_tests (point x) (point y) with bad|k|k
  · exact (bad _ ⟨hx,(ha y).mpr trivial⟩).elim
  · obtain ⟨τ, hp⟩ := shattered (fun i => i = x)
    have sol := (hp x).mpr rfl
    rw [h] at sol
    exact ((hp y).mp (k _ sol)).symm
  obtain ⟨τ, hp⟩ := shattered (fun i => i = y)
  have sol := (hp y).mpr rfl
  rw [← h] at sol
  exact (hp x).mp (k _ sol)

def homogeneous_after_stmt : Prop :=
  ∀ (θ : ℕ → ℕ) (j i : ℕ),
    (fun word => tested ⟨j,i,word⟩ θ) = (fun _ => False) ↔ θ j ≤ i

theorem homogeneous_after : homogeneous_after_stmt := by
  intro θ j i
  constructor
  · intro e
    by_contra! bad
    have h : tested ⟨j,i,θ⟩ θ := ⟨fun _ _ => rfl, bad⟩
    exact Eq.mp (congrFun e θ) h
  intro h
  funext word
  apply propext
  exact ⟨fun k => (not_lt_of_ge h) k.2, False.elim⟩

def prefix_nonleakage_stmt : Prop :=
  ∀ (θ ψ : ℕ → ℕ) (x : Marker) (j i : ℕ),
    (∀ r < j, θ r = ψ r) → i ≤ θ j → i ≤ ψ j →
    (x.stage < j ∨ x.stage = j ∧ x.slot < i) →
    (tested x θ ↔ tested x ψ)

theorem prefix_nonleakage : prefix_nonleakage_stmt := by
  intro θ ψ x j i e hp hq h
  have he : (∀ r < x.stage, θ r = x.word r) ↔ ∀ r < x.stage, ψ r = x.word r := by
    apply forall_congr'
    intro r
    by_cases hr : r < x.stage
    · rw [e r (by omega)]
    simp [hr]
  unfold tested
  rw [he]
  rcases h with hj|⟨hj,hi⟩
  · rw [e _ hj]
  rw [hj]
  simp only [hi.trans_le hp, hi.trans_le hq]

def marker_count_stmt : Prop :=
  ∀ (m h s : ℕ), (s:ℝ)*m*(∑ j ∈ range h, ((m:ℝ)+1)^j) =
    s*(((m:ℝ)+1)^h-1)

theorem marker_count : marker_count_stmt := by
  intro m h s
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ, pow_succ]
    linarith

def smooth_markers_stmt : Prop :=
  ∀ (s u σ p : ℝ), 0 < s → 1 < u → 0 < σ → 3*u ≤ 1/σ → p ≤ 1/s →
    σ*p ≤ 1/(3*(s*(u-1))) ∧ σ ≤ 1/3

theorem smooth_markers : smooth_markers_stmt := by
  intro s u σ p hs hu hp hc h
  rw [le_div_iff₀ hp] at hc
  have k : 3*σ ≤ 1 := by nlinarith
  refine ⟨(mul_le_mul_of_nonneg_left h hp.le).trans ?_, by linarith⟩
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ hs (by
    have := sub_pos.mpr hu
    positivity)]
  linarith [mul_le_mul_of_nonneg_right hc hs.le, mul_nonneg hs.le hp.le]

/-- Positive geometric residence stopped at any deterministic cutoff. -/
def truncated_moment_stmt : Prop :=
  ∀ (p : ℝ) (m f : ℕ → ℝ), 0 < p → p ≤ 1 →
    m 0 = 0 → f 0 = 0 →
    (∀ n, m (n+1) = 1 + (1-p)*m n) →
    (∀ n, f (n+1) = (1-p)*(f n + 2*m n)) →
    ∀ n, m n ≤ 1/p ∧ f n ≤ 2*(1-p)/p^2

theorem truncated_moment : truncated_moment_stmt := by
  intro p m f hp hu hm hf hm' hf' n
  have h := sub_nonneg.mpr hu
  induction n with
  | zero =>
    rw [hm, hf]
    constructor <;> positivity
  | succ n ih =>
    rw [hm', hf']
    constructor
    · apply le_trans (add_le_add (le_refl 1) (mul_le_mul_of_nonneg_left ih.1 h))
      apply le_of_eq
      field_simp
      ring
    · have e := mul_le_mul_of_nonneg_left
        (add_le_add ih.2 (mul_le_mul_of_nonneg_left ih.1 (by norm_num : (0:ℝ) ≤ 2))) h
      apply e.trans_eq
      field_simp
      ring

def birthday_pairs_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (w : S → ℝ) (X : ℕ → S → ℝ) (V : ℕ) (c : ℝ),
    (∀ i < V, ∀ s, X i s ^ 2 = X i s) →
    (∀ i < V, ∀ j < V, i ≠ j → mean w (fun s => X i s * X j s) = c) →
    mean w (fun s => (∑ i ∈ range V, X i s) * ((∑ i ∈ range V, X i s) - 1)) =
      V*((V:ℝ)-1)*c

theorem birthday_pairs : birthday_pairs_stmt := by
  intro S fs w X V c hx hp
  have off : ∀ i ∈ range V,
      mean w (fun s => X i s * ((∑ j ∈ range V, X j s)-1)) = ((V:ℝ)-1)*c := by
    intro i hi
    have e : ∀ s, X i s * ((∑ j ∈ range V, X j s)-1) =
        ∑ j ∈ (range V).erase i, X i s * X j s := by
      intro s
      rw [← add_sum_erase (range V) (fun j => X j s) hi, ← mul_sum]
      nlinarith [hx i (mem_range.mp hi) s]
    simp only [mean, e, mul_sum]
    rw [sum_comm]
    change (∑ j ∈ (range V).erase i, mean w (fun s => X i s * X j s)) = _
    rw [sum_congr rfl (fun j hj => hp i (mem_range.mp hi) j
      (mem_range.mp (mem_erase.mp hj).2) (mem_erase.mp hj).1.symm)]
    rw [sum_const, nsmul_eq_mul, card_erase_of_mem hi, card_range, Nat.cast_sub
      (show 1 ≤ V by have := mem_range.mp hi; omega), Nat.cast_one]
  have k := sum_congr rfl off
  rw [sum_const, nsmul_eq_mul, card_range, ← mul_assoc] at k
  unfold mean at k ⊢
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  exact k

def excess_paid_stmt : Prop :=
  ∀ (Z : ℕ) (k : ℝ), 1 ≤ k →
    max 0 ((Z:ℝ)-k) ≤ (Z:ℝ)*((Z:ℝ)-1)/k

theorem excess_paid : excess_paid_stmt := by
  intro Z k hk
  rw [le_div_iff₀ (by linarith)]
  rcases le_total (Z:ℝ) k with e|e
  · rw [max_eq_left (sub_nonpos.mpr e), zero_mul]
    rcases Z with _|m
    · simp
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  rw [max_eq_right (sub_nonneg.mpr e)]
  nlinarith [mul_nonneg (sub_nonneg.mpr e) (by linarith : 0 ≤ (Z:ℝ)),
    sq_nonneg ((Z:ℝ)-k)]

def expected_truncation_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (w : S → ℝ) (Z : S → ℕ) (k b : ℝ), Law w →
    1 ≤ k → mean w (fun s => (Z s:ℝ)*(Z s-1:ℝ)) ≤ b →
    mean w (fun s => max 0 ((Z s:ℝ)-k)) ≤ b/k

theorem expected_truncation : expected_truncation_stmt := by
  intro S fs w Z k b hw hk h
  apply le_trans _ (div_le_div_of_nonneg_right h (by linarith))
  unfold mean
  rw [sum_div]
  apply sum_le_sum
  intro i _
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (excess_paid _ _ hk) (hw.1 i)

def completion_bound_stmt : Prop :=
  ∀ (T p ε places advances failure : ℝ),
    0 < places → p*T ≤ ε*places → advances ≤ p*T →
    failure*places ≤ advances → failure ≤ ε

theorem completion_bound : completion_bound_stmt := by
  intro T p ε places advances failure hh hp ha hf
  exact le_of_mul_le_mul_right (hf.trans (ha.trans hp)) hh

def retained_bound_stmt : Prop :=
  ∀ (N T ε k losses : ℝ), 0 < N → 0 < T → 0 < ε →
    2*T/(ε^3*N) ≤ k → losses ≤ N * (2*T^2/(ε^2*N^2*k)) →
    losses ≤ ε*T

theorem retained_bound : retained_bound_stmt := by
  intro N T ε k losses hn ht he hk hl
  have hp := lt_of_lt_of_le (show 0 < 2*T/(ε^3*N) by positivity) hk
  rw [div_le_iff₀ (by positivity)] at hk
  apply hl.trans
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hk (show 0 ≤ N*T by positivity)]

def requests_erased_stmt : Prop :=
  ∀ (N T ε k q u : ℝ), 0 < N → 0 < T → 0 < ε → 0 ≤ q → q ≤ u →
    4*u ≤ ε^4*N → k ≤ 1+2*T/(ε^3*N) → k*q ≤ q+ε*T

theorem requests_erased : requests_erased_stmt := by
  intro N T ε k q u hn ht he hq hu h hk
  apply (mul_le_mul_of_nonneg_right hk hq).trans
  rw [add_mul, one_mul, div_mul_eq_mul_div]
  apply add_le_add le_rfl
  rw [div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right (show 2*q ≤ ε^4*N by linarith) ht.le]

/-- Count live ones only when the entire retained part was unqueried. -/
def usable (ones requests : ℕ) : ℝ := if requests = 0 then ones else 0

def live_losses_stmt : Prop :=
  ∀ (k ones zeros requests later : ℕ), ones + zeros + later ≤ k →
    (ones:ℝ) + zeros + later - usable ones requests ≤
      later + (k:ℝ)*requests + zeros

theorem live_losses : live_losses_stmt := by
  intro k ones zeros requests later h
  unfold usable
  split
  next e => rw [e]; simp; linarith
  next e =>
    have a : (1:ℝ) ≤ requests := by exact_mod_cast (show 1 ≤ requests by omega)
    have b : (ones:ℝ) ≤ k := by exact_mod_cast (show ones ≤ k by omega)
    nlinarith [Nat.cast_nonneg (α := ℝ) k]

def conditional_cost_stmt : Prop :=
  ∀ {H B : Type} [Fintype H] [Fintype B] (w : H → ℝ)
    (infinite N U : B → H → ℝ) (L : H → ℝ) (p : ℝ),
    Law w → 0 < p →
    (∀ b, mean w (fun h => infinite b h*N b h) = p*mean w (N b)) →
    (∀ h, (∑ b, infinite b h * (N b h - U b h)) ≤ L h) →
    (∑ b, mean w (N b)) - mean w L / p ≤
      (∑ b, mean w (fun h => infinite b h*U b h)) / p

theorem conditional_cost : conditional_cost_stmt := by
  intro H B fh fb w infinite N U L p hw hp sched lost
  have bound : (∑ b, (mean w (fun h => infinite b h*N b h) -
      mean w (fun h => infinite b h*U b h))) ≤ mean w L := by
    simp only [mean, ← sum_sub_distrib, ← mul_sub]
    rw [sum_comm]
    apply sum_le_sum
    intro h _
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (lost h) (hw.1 h)
  rw [sum_sub_distrib, sum_congr rfl (fun b _ => sched b), ← mul_sum] at bound
  rw [le_div_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
  linarith

def live_total_stmt : Prop :=
  ∀ {B : Type} [Fintype B] (c n u post ask zeros : B → ℝ) (T died k q loss : ℝ),
    0 ≤ k → (∀ b, 0 ≤ c b ∧ c b ≤ 1 ∧ 0 ≤ post b ∧ 0 ≤ ask b ∧
      n b - u b ≤ post b + k*ask b + zeros b) →
    (∑ b, post b) ≤ T*died → (∑ b, ask b) ≤ q →
    (∑ b, c b*zeros b) ≤ loss →
    (∑ b, c b*(n b-u b)) ≤ T*died+k*q+loss

theorem live_total : live_total_stmt := by
  intro B fb c n u post ask zeros T died k q loss hk h hd hq hl
  have e : ∀ b, c b*(n b-u b) ≤ post b+k*ask b+c b*zeros b := by
    intro b
    obtain ⟨a,d,f,g,t⟩ := h b
    linarith [mul_le_mul_of_nonneg_left t a, mul_le_mul_of_nonneg_right d
      (show 0 ≤ post b+k*ask b by positivity)]
  have r := sum_le_sum (s := univ) fun i _ => e i
  simp only [sum_add_distrib, ← mul_sum] at r
  linarith [mul_le_mul_of_nonneg_left hq hk]

def live_account_stmt : Prop :=
  ∀ (T H k p q G D R Y : ℝ), 0 < p → H < T → 0 ≤ T →
    D * (T-H) ≤ R → G-(T*D+k*q+R)/p ≤ Y →
    G-(T*R/(T-H)+k*q+R)/p ≤ Y

theorem live_account : live_account_stmt := by
  intro T H k p q G D R Y hp hh ht hd hg
  apply le_trans _ hg
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ hp.le
  have e := mul_le_mul_of_nonneg_left ((le_div_iff₀ (sub_pos.mpr hh)).mpr hd) ht
  rw [← mul_div_assoc] at e
  linarith

def clock_survival_stmt : Prop :=
  ∀ (T H η ε q k R G Y : ℝ), 0 < T → 0 < η → η ≤ 1/2 →
    ε = η/128 → q ≤ (1-η)*T →
    (1-η/4-ε)*T ≤ H → H ≤ (1-η/4)*T →
    H-2*ε*T ≤ G → k*q ≤ q+ε*T → R ≤ η^2*T/512 →
    G-(T*R/(T-H)+k*q+R)/(1-ε) ≤ Y → η*T/2 ≤ Y

theorem clock_survival : clock_survival_stmt := by
  intro T H η ε q k R G Y ht hp hu he hq hh hh' hg hk hr hy
  have p : 0 < 1-ε := by linarith
  have et : 0 < η*T := mul_pos hp ht
  have a : T*R/(T-H) ≤ ε*T := by
    apply (div_le_iff₀ (by linarith : 0 < T-H)).mpr
    rw [he]
    linarith [mul_le_mul_of_nonneg_left hr ht.le, mul_le_mul_of_nonneg_right hh' et.le]
  have b : R ≤ ε*T := by
    rw [he]
    linarith [mul_le_mul_of_nonneg_right hu et.le]
  have c : (T*R/(T-H)+k*q+R)/(1-ε) ≤ q+5*ε*T := by
    apply (div_le_iff₀ p).mpr
    have n : 0 ≤ ε := by linarith
    have q' : q ≤ T := by linarith
    linarith [mul_le_mul_of_nonneg_left q' n,
      mul_le_mul_of_nonneg_right (show 5*ε ≤ 1 by linarith) (mul_nonneg n ht.le)]
  linarith [congrArg (fun z => z*T) he]

/-- Stop the simulation at the last retained visit or at a competing
death, whichever comes first. mark selects the visits of interest. -/
def damaged {H : Type} (F response : ℕ → H → H) (ask one : ℕ → H → Bool)
    (mark coin : ℕ → Bool) (x : H) : ℕ → Option H
  | 0 => some x
  | t+1 => (damaged F response ask one mark coin x t).bind fun y =>
    if mark t && ask t y then some (response t y)
    else if mark t && one t y && coin t then none else some (F t y)

def extraKill {H : Type} (s : ℕ → H) (one : ℕ → H → Bool)
    (mark coin : ℕ → Bool) (t : ℕ) : Prop :=
  ∃ i < t, mark i = true ∧ one i (s i) = true ∧ coin i = true

def retained_coupling_stmt : Prop :=
  ∀ {H : Type} (F response : ℕ → H → H) (s : ℕ → H)
    (ask one : ℕ → H → Bool) (mark coin : ℕ → Bool) (T : ℕ),
    (∀ t < T, s (t+1) = F t (s t)) →
    (∀ t < T, mark t = true → ask t (s t) = false) →
    ∀ t ≤ T, damaged F response ask one mark coin (s 0) t =
      if extraKill s one mark coin t then none else some (s t)

theorem retained_coupling : retained_coupling_stmt := by
  intro H F response s ask one mark coin T hs ha t ht
  induction t with
  | zero => simp [damaged, extraKill]
  | succ t ih =>
    have h : t < T := ht
    have e : extraKill s one mark coin (t+1) ↔ extraKill s one mark coin t ∨
        (mark t = true ∧ one t (s t) = true ∧ coin t = true) := by
      constructor
      · rintro ⟨i, hi, he⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with k|k
        · exact Or.inl ⟨i,k,he⟩
        exact Or.inr (k ▸ he)
      rintro (⟨i, hi, he⟩|he)
      · exact ⟨i, by omega, he⟩
      exact ⟨t, by omega, he⟩
    rw [damaged, ih (by omega), hs t h]
    by_cases bad : extraKill s one mark coin t
    · simp [e, bad]
    cases em : mark t with
    | false => simp [e, bad, em]
    | true => simp [e, bad, em, ha t h em]

def killed_loss_stmt : Prop :=
  ∀ {H : Type} (F response : ℕ → H → H) (s : ℕ → H)
    (ask one : ℕ → H → Bool) (mark coin : ℕ → Bool) (T : ℕ),
    (∀ t < T, s (t+1) = F t (s t)) →
    (∀ t < T, mark t = true → ask t (s t) = false) →
    (∑ i ∈ range T, if mark i && one i (s i) then (1:ℝ) else 0) ≤
      ∑ i ∈ range T, if mark i && (damaged F response ask one mark coin (s 0) i).elim
        true (one i) then (1:ℝ) else 0

theorem killed_loss : killed_loss_stmt := by
  intro H F response s ask one mark coin T hs ha
  apply sum_le_sum
  intro i hi
  have h := mem_range.mp hi
  rw [retained_coupling F response s ask one mark coin T hs ha i h.le]
  by_cases hdead : extraKill s one mark coin i <;>
    cases hm : mark i <;> cases ho : one i (s i) <;> simp [hdead, ho]

def hazard_total_stmt : Prop :=
  ∀ {H B : Type} [Fintype H] [Fintype B] (w : B → H → ℝ)
    (U : B → H → ℕ) (k a : ℝ), 0 < k → 0 ≤ a → a ≤ 1 →
    (∀ b i, 0 ≤ w b i ∧ (U b i:ℝ) ≤ k) →
    ((∑ b, mean (w b) (fun i => (U b i:ℝ))) / (2*k)) * min 1 (a*k) ≤
      ∑ b, mean (w b) (fun i => 1 - survive a (U b i))

theorem hazard_total : hazard_total_stmt := by
  intro H B fh fb w U k a hk ha hu h
  simp only [mean, sum_div, sum_mul]
  apply sum_le_sum
  intro b _
  apply sum_le_sum
  intro i _
  rw [mul_div_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hazard_retained _ _ _ (h b i).2 hk ha hu) (h b i).1

def clock_payments_stmt : Prop :=
  ∀ (T H ε m k a Y R P D : ℝ), H ≤ T → 0 ≤ ε → 0 < m →
    Y/(2*k)*min 1 (a*k) ≤ P → ε/m*P ≤ D → (T-H)*D ≤ R →
    (T-H)*ε/(2*m*k)*min 1 (a*k)*Y ≤ R

theorem clock_payments : clock_payments_stmt := by
  intro T H ε m k a Y R P D hh he hm hp hd hr
  have e := (mul_le_mul_of_nonneg_left hp (div_nonneg he hm.le)).trans hd
  apply le_trans _ hr
  apply le_trans _ (mul_le_mul_of_nonneg_left e (sub_nonneg.mpr hh))
  exact le_of_eq (by ring)

def clock_cap_stmt : Prop :=
  ∀ (T r u k c α a : ℝ), 0 ≤ T → 0 ≤ r → 1 ≤ u*r → 0 < k →
    0 ≤ c → c*u ≤ T*(1/k) → c*a ≤ α →
    c*min 1 (r*T*a) ≤ T*r*(1/k)*min 1 (α*k)

theorem clock_cap : clock_cap_stmt := by
  intro T r u k c α a ht hr hub hk hc h1 h2
  have nn : 0 ≤ T*r*(1/k) := by positivity
  rw [mul_min_of_nonneg _ _ nn, mul_one]
  apply le_min
  · linarith [mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) (r*T*a)) hc,
      mul_le_mul_of_nonneg_right hub hc, mul_le_mul_of_nonneg_right h1 hr]
  · rw [show T*r*(1/k)*(α*k) = T*r*α by field_simp]
    linarith [mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) (r*T*a)) hc,
      mul_le_mul_of_nonneg_left h2 (mul_nonneg hr ht)]

def clock_immediate_stmt : Prop :=
  ∀ (T r c ε m Y R : ℝ), 0 ≤ T → 0 ≤ r → 0 ≤ c → c ≤ ε →
    c*r ≤ 1/m → c*T ≤ Y → ε/m*Y ≤ R → c^3*T*r ≤ R

theorem clock_immediate : clock_immediate_stmt := by
  intro T r c ε m Y R ht hr hc hp hm hy h
  have ep := hc.trans hp
  have mp := (mul_nonneg hc hr).trans hm
  calc
    c^3*T*r = c*(c*r)*(c*T) := by ring
    _ ≤ ε*(1/m)*Y := by gcongr
    _ ≤ R := by rwa [mul_one_div]

def clock_delayed_stmt : Prop :=
  ∀ (T H r c ε m k Y R u a α : ℝ),
    0 ≤ T → 0 ≤ r → 0 ≤ a → 1 ≤ u*r → 0 < k →
    0 ≤ c → c ≤ ε → c*T ≤ T-H → c*r ≤ 1/m → c*T ≤ Y →
    c*u ≤ T*(1/k) → c*a ≤ α →
    (T-H)*ε/(2*m*k)*min 1 (α*k)*Y ≤ R →
    c^5*T*min 1 (r*T*a) ≤ 2*R

theorem clock_delayed : clock_delayed_stmt := by
  intro T H r c ε m k Y R u a α ht hr ha hu hk hc he hh hm hy h1 h2 h
  have cap := clock_cap T r u k c α a ht hr hu hk hc h1 h2
  have ep := hc.trans he
  have mp := (mul_nonneg hc hr).trans hm
  have yp := (mul_nonneg hc ht).trans hy
  have gap := (mul_nonneg hc ht).trans hh
  have ap := (mul_nonneg hc ha).trans h2
  calc
    c^5*T*min 1 (r*T*a) = c^4*T*(c*min 1 (r*T*a)) := by ring
    _ ≤ c^4*T*(T*r*(1/k)*min 1 (α*k)) := mul_le_mul_of_nonneg_left cap (by positivity)
    _ = (c*T)*c*(c*r)*(c*T)*(1/k)*min 1 (α*k) := by ring
    _ ≤ (T-H)*ε*(1/m)*Y*(1/k)*min 1 (α*k) := by gcongr
    _ = 2*((T-H)*ε/(2*m*k)*min 1 (α*k)*Y) := by ring
    _ ≤ 2*R := by linarith

def clock_rate_stmt : Prop :=
  ∀ (T H r c ε m k Y R u a α : ℝ),
    0 ≤ T → 0 ≤ r → 0 ≤ a → 1 ≤ u*r → 0 < k →
    0 ≤ c → c ≤ 1 → c ≤ ε → c*T ≤ T-H → c*r ≤ 1/m → c*T ≤ Y →
    c*u ≤ T*(1/k) → c*a ≤ α →
    ε/m*Y ≤ R → (T-H)*ε/(2*m*k)*min 1 (α*k)*Y ≤ R →
    c^5*T*min 1 (r*(1+T*a)) ≤ 4*R

theorem clock_rate : clock_rate_stmt := by
  intro T H r c ε m k Y R u a α ht hr ha hu hk hc h0 he hh hm hy h1 h2 hi hd
  have i := clock_immediate _ _ _ _ _ _ _ ht hr hc he hm hy hi
  have d := clock_delayed _ _ _ _ _ _ _ _ _ _ _ _ ht hr ha hu hk hc he hh hm hy h1 h2 hd
  have small : c^5*T*r ≤ c^3*T*r := by
    have cmp : c^5 ≤ c^3 := pow_le_pow_of_le_one hc h0 (by decide)
    gcongr
  have nr := le_trans (by positivity : 0 ≤ c^3*T*r) i
  linarith [transition_merge T r a (c^5) (2*R) ht (by positivity) (by linarith) d]

def clock_parameters_stmt : Prop :=
  ∀ (u B m C k T r : ℝ), 0 < B → 0 < m → 0 < k → 0 < u → u ≤ T →
    B ≤ u → r = B/u → 0 < C → m ≤ C*u/B + 1 → k ≤ 1+T/u →
    1/(C+1)*r ≤ 1/m ∧ (1/2)*u ≤ T*(1/k)

theorem clock_parameters : clock_parameters_stmt := by
  intro u B m C k T r hb hm hk hu ht hbu hr hc he hf
  constructor
  · rw [hr, one_div, inv_mul_eq_div]
    field_simp
    have e := (le_div_iff₀ hb).mp (show m-1 ≤ C*u/B by linarith)
    linarith
  rw [mul_one_div, le_div_iff₀ hk]
  have f := (le_div_iff₀ hu).mp (show k-1 ≤ T/u by linarith)
  linarith

def log_envelope_stmt : Prop :=
  ∀ (h : ℝ), 0 < h → Real.log h ≤ h/4+2

theorem log_envelope : log_envelope_stmt := by
  intro h hp
  have e := Real.log_le_sub_one_of_pos (by positivity : 0 < h/4)
  rw [Real.log_div hp.ne' (by norm_num)] at e
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]

def smooth_inverse_stmt : Prop :=
  ∀ (x r σ : ℝ), 0 < x → 0 < r → 0 < σ →
    phi r = min 1 ((1+Real.log x-Real.log σ)/x) →
    x*r*(1+Real.log x-Real.log (x*r)) ≤ 1+Real.log x-Real.log σ

theorem smooth_inverse : smooth_inverse_stmt := by
  intro x r σ hx hr _ h
  have k := (le_div_iff₀ hx).mp (h.le.trans (min_le_right _ _))
  rw [Real.log_mul hx.ne' hr.ne']
  unfold phi at k
  linarith

def constant_smooth_stmt : Prop :=
  ∀ (x h σ : ℝ), 1 ≤ h → h ≤ x →
    h*(1+Real.log x-Real.log h) ≤ 1+Real.log x-Real.log σ →
    h ≤ 4*(3-Real.log σ)/3

theorem constant_smooth : constant_smooth_stmt := by
  intro x h σ h1 hx h0
  have hp : 0 < h := by linarith
  have e := Real.log_le_log hp hx
  linarith [log_envelope h hp, mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr e)]

def inverse_room_stmt : Prop :=
  ∀ (x h σ w : ℝ), 32 ≤ h → h ≤ x → 0 < σ →
    w = 1+Real.log x-Real.log h → h*w ≤ 1+Real.log x-Real.log σ →
    1 ≤ w ∧ h*w/2 ≤ Real.log (1/σ)

theorem inverse_room : inverse_room_stmt := by
  intro x h σ w hh hx hs he h0
  have hp : 0 < h := by linarith
  have cp : 1 ≤ w := by linarith [Real.log_le_log hp hx]
  refine ⟨cp, ?_⟩
  rw [Real.log_div one_ne_zero hs.ne', Real.log_one]
  linarith [log_envelope h hp,
    mul_nonneg (show 0 ≤ h-2 by linarith) (sub_nonneg.mpr cp)]

def clock_resolution_stmt : Prop :=
  ∀ (K C x h H m : ℝ), 16 ≤ K → 1 ≤ C → 0 < H → 0 < h → 0 < x →
    0 < m → H ≤ 2*K*h → m+1 ≤ (C+2)*x/h →
    Real.log (m+1) ≤ 1+Real.log x-Real.log H+Real.log (2*K*(C+2))

theorem clock_resolution : clock_resolution_stmt := by
  intro K C x h H m hk hc hp hh hx hm h1 h2
  have kp : 0 < K := by linarith
  have cp : 0 < C+2 := by linarith
  have a := Real.log_le_log (by positivity) h2
  have b := Real.log_le_log hp h1
  rw [Real.log_div (by positivity) hh.ne', Real.log_mul cp.ne' hx.ne'] at a
  rw [Real.log_mul (by positivity) hh.ne'] at b
  rw [Real.log_mul (by positivity) cp.ne']
  linarith

def clock_entropy_stmt : Prop :=
  ∀ (K h H w m b : ℝ), 16 ≤ K → 32 ≤ H → 0 < h → 1 ≤ w →
    h ≤ H/K → 1+b ≤ K/4 → Real.log (m+1) ≤ w+b →
    h*Real.log (m+1) ≤ H*w/4

theorem clock_entropy : clock_entropy_stmt := by
  intro K h H w m b hk hh hp hw h1 h2 h3
  have a : w+b ≤ K*w/4 := by
    linarith [mul_nonneg (show 0 ≤ K-4 by linarith) (sub_nonneg.mpr hw)]
  have k := (le_div_iff₀ (by linarith : 0 < K)).mp h1
  linarith [mul_le_mul_of_nonneg_left (h3.trans a) hp.le,
    mul_le_mul_of_nonneg_right k (by linarith : 0 ≤ w)]

def clock_feasible_stmt : Prop :=
  ∀ (m h : ℕ) (H w σ : ℝ), 32 ≤ H → 1 ≤ w → 0 < σ →
    H*w/2 ≤ Real.log (1/σ) →
    (h:ℝ)*Real.log ((m:ℝ)+1) ≤ H*w/4 →
    3*((m:ℝ)+1)^h ≤ 1/σ

theorem clock_feasible : clock_feasible_stmt := by
  intro m h H w σ hh hw hp hi hk
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3),
    mul_le_mul_of_nonneg_left hw (show 0 ≤ H by linarith)]

def stages_floor_stmt : Prop :=
  ∀ (x K r : ℝ), 0 < x → 1 ≤ K → 2*K ≤ x*r →
    let h := (⌊x*r/K⌋₊:ℝ)
    x*r ≤ 2*K*h ∧ h ≤ x*r/K ∧ r/(2*K) ≤ h/x

theorem stages_floor : stages_floor_stmt := by
  intro x K r hx hk he
  have hp : 0 < K := by linarith
  have hs : 0 ≤ x*r := by linarith
  have e := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (x*r/K))
  dsimp only
  refine ⟨by linarith, Nat.floor_le (div_nonneg hs hp.le), ?_⟩
  rw [div_le_div_iff₀ (by positivity) hx]
  linarith

def phi_strict_stmt : Prop :=
  ∀ (x y : ℝ), 0 < x → x < y → y ≤ 1 → phi x < phi y

theorem phi_strict : phi_strict_stmt := by
  intro x y hx h hy
  have yp := hx.trans h
  have ne : y/x ≠ 1 := ne_of_gt ((one_lt_div hx).mpr h)
  have e := Real.log_lt_sub_one_of_pos (div_pos yp hx) ne
  rw [Real.log_div yp.ne' hx.ne'] at e
  have k := mul_lt_mul_of_pos_left e hx
  rw [mul_sub x (y/x), mul_div_cancel₀ _ hx.ne'] at k
  unfold phi
  linarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h.le)
    (Real.log_nonpos yp.le hy)]

def ceilingRate (x σ : ℝ) := min 1 ((1+Real.log x-Real.log σ)/x)

def inverse_exists_stmt : Prop :=
  ∀ (x σ : ℝ), 1 ≤ x → 0 < σ → σ ≤ 1 →
    ∃! r, 1/x ≤ r ∧ r ≤ 1 ∧ phi r = ceilingRate x σ

theorem inverse_exists : inverse_exists_stmt := by
  intro x σ hx hp hu
  have xp : 0 < x := by linarith
  have a : 0 < 1/x := by positivity
  have b := (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) hx)
  rw [div_one] at b
  have cont : ContinuousOn phi (Set.Icc (1/x) 1) := by
    apply continuousOn_id.mul
    apply continuousOn_const.sub
    exact Real.continuousOn_log.mono fun y hy => (a.trans_le hy.1).ne'
  have left : phi (1/x) ≤ ceilingRate x σ := by
    apply le_min
    · simpa [phi] using phi_mono _ _ a.le b le_rfl
    unfold phi
    rw [Real.log_div one_ne_zero xp.ne', Real.log_one, one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (by linarith [Real.log_nonpos hp.le hu]) xp.le
  have right : ceilingRate x σ ≤ phi 1 := by
    simp [phi, ceilingRate]
  obtain ⟨r, hr, e⟩ := intermediate_value_Icc b cont
    (show ceilingRate x σ ∈ Set.Icc _ _ from ⟨left, right⟩)
  refine ⟨r, ⟨hr.1, hr.2, e⟩, ?_⟩
  rintro y ⟨h1,h2,h3⟩
  rcases lt_trichotomy y r with h|h|h
  · linarith [phi_strict _ _ (a.trans_le h1) h hr.2]
  · exact h
  linarith [phi_strict _ _ (a.trans_le hr.1) h h2]

def rate_antitone_stmt : Prop :=
  ∀ (x y σ r t : ℝ), 1 ≤ x → x ≤ y → 0 < σ → σ ≤ 1 →
    0 < r → t ≤ 1 → phi r = ceilingRate x σ → phi t = ceilingRate y σ →
    t ≤ r

theorem rate_antitone : rate_antitone_stmt := by
  intro x y σ r t hx h hp hu hr ht h1 h2
  have xp : 0 < x := by linarith
  have yp := xp.trans_le h
  have e := Real.log_le_sub_one_of_pos (div_pos yp xp)
  rw [Real.log_div yp.ne' xp.ne'] at e
  have k := mul_le_mul_of_nonneg_left e xp.le
  rw [mul_sub x (y/x), mul_div_cancel₀ _ xp.ne'] at k
  have cmp : ceilingRate y σ ≤ ceilingRate x σ := by
    apply min_le_min le_rfl
    rw [div_le_div_iff₀ yp xp]
    linarith [mul_le_mul_of_nonneg_right h (show 0 ≤ Real.log x-Real.log σ by
      linarith [Real.log_nonneg hx, Real.log_nonpos hp.le hu])]
  by_contra! bad
  linarith [phi_strict r t hr bad ht]

def balance_unique_stmt : Prop :=
  ∀ (G : ℝ → ℝ) (T : ℝ), 1 ≤ T → G 1 = T → G T ≤ T →
    ContinuousOn G (Set.Icc 1 T) → AntitoneOn G (Set.Icc 1 T) →
    ∃! z, z ∈ Set.Icc 1 T ∧ G z = z

theorem balance_unique : balance_unique_stmt := by
  intro G T hT hs he hc ha
  have cont : ContinuousOn (fun x => x-G x) (Set.Icc 1 T) := continuousOn_id.sub hc
  obtain ⟨z,hz,eq⟩ := intermediate_value_Icc hT cont
    (show (0:ℝ) ∈ Set.Icc (1-G 1) (T-G T) from ⟨by linarith, by linarith⟩)
  change z-G z = 0 at eq
  refine ⟨z, ⟨hz, by linarith⟩, ?_⟩
  rintro x ⟨hx, hx'⟩
  rcases le_total x z with h|h
  · linarith [ha hx hz h]
  linarith [ha hz hx h]

def budget_round_stmt : Prop :=
  ∀ (G : ℝ → ℝ) (z T q c R : ℝ), z ∈ Set.Icc 1 T → G z = z →
    AntitoneOn G (Set.Icc 1 T) → 0 ≤ q → 0 ≤ c →
    (q ≤ T/2 → c*G (1+⌊q⌋₊) ≤ R) → min (1/4) c * z ≤ max q R

theorem budget_round : budget_round_stmt := by
  intro G z T q c R hz eq ha hq hc hr
  have hp := hz.1
  have hu := hz.2
  rcases le_total (z/4) q with k|k
  · apply le_trans _ (le_max_left _ _)
    linarith [mul_le_mul_of_nonneg_right (min_le_left (1/4:ℝ) c)
      (by linarith : 0 ≤ z)]
  have e : 1+(⌊q⌋₊:ℝ) ≤ z := by
    rcases le_or_gt 1 q with h|h
    · linarith [Nat.floor_le hq]
    rw [Nat.floor_eq_zero.mpr h, Nat.cast_zero]
    linarith
  have s : 1+(⌊q⌋₊:ℝ) ∈ Set.Icc 1 T :=
    ⟨le_add_of_nonneg_right (by positivity), e.trans hu⟩
  apply le_trans _ (le_max_right _ _)
  linarith [mul_le_mul_of_nonneg_left (ha s hz e) hc,
    mul_le_mul_of_nonneg_right (min_le_right (1/4:ℝ) c) (by linarith : 0 ≤ z),
    hr (by linarith), congrArg (fun x => c*x) eq]

def geometry_compare_stmt : Prop :=
  ∀ (D d τ : ℝ), 0 ≤ d → d ≤ D → 0 ≤ τ →
    max d (min D τ) ≤ min D (d+τ) ∧
    min D (d+τ) ≤ 2*max d (min D τ)

theorem geometry_compare : geometry_compare_stmt := by
  intro D d τ hd hD hτ
  constructor
  · exact max_le (le_min hD (by linarith)) (min_le_min le_rfl (by linarith))
  rcases le_total D τ with h|h
  · rw [min_eq_left h]
    linarith [min_le_left D (d+τ), le_max_right d D]
  rw [min_eq_right h]
  linarith [min_le_right D (d+τ), le_max_left d τ, le_max_right d τ]

def separation_pay_stmt : Prop :=
  ∀ (D d τ r c L : ℝ), 0 ≤ c → c ≤ 1 → 0 ≤ L → 0 ≤ r →
    c*d ≤ r → c*min D τ ≤ r →
    c/2 * min 1 (L*min D (d+τ)) ≤ min 1 (L*r)

theorem separation_pay : separation_pay_stmt := by
  intro D d τ r c L hc hc' hl hr hd ht
  have n : 0 ≤ c/2 := by linarith
  have e : c*min D (d+τ) ≤ 2*r := by
    rcases le_total D τ with h|h
    · rw [min_eq_left h] at ht
      have e := mul_le_mul_of_nonneg_left (min_le_left D (d+τ)) hc
      linarith
    rw [min_eq_right h] at ht
    linarith [mul_le_mul_of_nonneg_left (min_le_right D (d+τ)) hc]
  apply le_min
  · linarith [mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) (L*min D (d+τ))) n]
  linarith [mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) (L*min D (d+τ))) n,
    mul_le_mul_of_nonneg_left e hl]

def root_power_stmt : Prop :=
  ∀ (b n : ℝ), 0 ≤ b → 0 < n →
    let z := b^(n/(2*n+1))
    z * (z*z^(1/n)) = b

theorem root_power : root_power_stmt := by
  intro b n hb hn
  dsimp only
  by_cases h : b = 0
  · simp [h, Real.zero_rpow (by positivity : n/(2*n+1) ≠ 0)]
  have hp : 0 < b := lt_of_le_of_ne hb (Ne.symm h)
  rw [← Real.rpow_mul hb, ← Real.rpow_add hp, ← Real.rpow_add hp]
  rw [show n/(2*n+1)+(n/(2*n+1)+n/(2*n+1)*(1/n)) = 1 by field_simp; ring]
  exact Real.rpow_one _

def root_order_stmt : Prop :=
  ∀ (x y n : ℝ), 0 ≤ x → 0 < y → 0 < n → x ≤ y →
    x*(x*x^(1/n)) ≤ y*(y*y^(1/n))

theorem root_order : root_order_stmt := by
  intro x y n hx hy hn h
  gcongr

def frontierTerm (a b c n t : ℝ) :=
  max (a/t) (max (b/(t*t^(1/n))) (c/t))

def algebraic_root_stmt : Prop :=
  ∀ (a b c n : ℝ), 0 < a → 0 ≤ b → 0 ≤ c → 0 < n →
    let z := max (Real.sqrt a) (max (b^(n/(2*n+1))) (Real.sqrt c))
    frontierTerm a b c n z = z

theorem algebraic_root : algebraic_root_stmt := by
  intro a b c n ha hb hc hn
  let z := max (Real.sqrt a) (max (b^(n/(2*n+1))) (Real.sqrt c))
  have x : Real.sqrt a ≤ z := le_max_left _ _
  have y : b^(n/(2*n+1)) ≤ z := (le_max_left _ _).trans (le_max_right _ _)
  have w : Real.sqrt c ≤ z := (le_max_right _ _).trans (le_max_right _ _)
  have hp := (Real.sqrt_pos.2 ha).trans_le x
  change frontierTerm a b c n z = z
  unfold frontierTerm
  have k := root_power b n hb hn
  dsimp only at k
  have a1 := Real.sq_sqrt ha.le
  have c1 := Real.sq_sqrt hc
  have p : 0 < z*z^(1/n) := by positivity
  apply le_antisymm
  · apply max_le
    · rw [div_le_iff₀ hp]; nlinarith [Real.sqrt_nonneg a]
    apply max_le
    · rw [div_le_iff₀ p]
      exact k.ge.trans (root_order _ _ _ (by positivity) hp hn y)
    rw [div_le_iff₀ hp]; nlinarith [Real.sqrt_nonneg c]
  have e : z = Real.sqrt a ∨ z = b^(n/(2*n+1)) ∨ z = Real.sqrt c := by
    unfold z
    rcases max_choice (Real.sqrt a) (max (b^(n/(2*n+1))) (Real.sqrt c)) with h|h
    · exact Or.inl h
    rw [h]
    exact Or.inr (max_choice _ _)
  rcases e with e|e|e
  · apply le_trans _ (le_max_left _ _)
    rw [le_div_iff₀ hp, e, ← sq, a1]
  · apply le_trans _ ((le_max_left _ _).trans (le_max_right _ _))
    rw [le_div_iff₀ p, e]
    exact k.le
  apply le_trans _ ((le_max_right _ _).trans (le_max_right _ _))
  rw [le_div_iff₀ hp, e, ← sq, c1]

def sample_transfer_stmt : Prop :=
  ∀ {H : Type} [Fintype H] (w risk errors : H → ℝ) (M d σ T : ℝ),
    Law w → 0 ≤ M → 0 < σ → 0 ≤ T →
    (∀ h, σ * errors h ≤ T*risk h) → mean w risk ≤ 2*d/(M+1) →
    mean w errors ≤ 2*d*T/(σ*(M+1))

theorem sample_transfer : sample_transfer_stmt := by
  intro H fh w risk errors M d σ T hw hm hp ht h he
  have k := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (h i) (hw.1 i)
  simp only [mul_left_comm (w _) σ, mul_left_comm (w _) T,
    ← mul_sum] at k
  have e := k.trans (mul_le_mul_of_nonneg_left he ht)
  unfold mean
  rw [div_mul_eq_div_div_swap, le_div_iff₀ hp]
  exact le_trans (le_of_eq (mul_comm _ _)) (e.trans_eq (by ring))

def warm_budget_stmt : Prop :=
  ∀ (Q R correct wrong mistakes b m a T : ℝ),
    0 ≤ a → 0 ≤ T → Q ≤ correct+wrong → correct ≤ 2*m →
    wrong ≤ mistakes → mistakes ≤ b → R ≤ (1+T*a)*mistakes →
    Q ≤ 2*m+b ∧ R ≤ b*(1+T*a)

theorem warm_budget : warm_budget_stmt := by
  intro Q R correct wrong mistakes b m a T ha ht h c w s r
  refine ⟨by linarith, r.trans ?_⟩
  rw [mul_comm b]
  exact mul_le_mul_of_nonneg_left s (by positivity)

def warm_balance_stmt : Prop :=
  ∀ (T n : ℝ), 0 < T → 0 < n →
    T * (T^(n/(n+1)))^(-(1/n)) = T^(n/(n+1))

theorem warm_balance : warm_balance_stmt := by
  intro T n ht hn
  rw [← Real.rpow_mul ht.le]
  calc
    _ = T^((1:ℝ)+n/(n+1)*(-(1/n))) := by rw [Real.rpow_add ht, Real.rpow_one]
    _ = _ := by congr 1; field_simp; ring

def advice_accuracy_stmt : Prop :=
  ∀ (p a b : ℝ), 0 ≤ p → p ≤ 1/2 → 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
    p ≤ ((1-p)*a+p*b + p*(1-a)+(1-p)*(1-b))/2

theorem advice_accuracy : advice_accuracy_stmt := by
  intro p a b hp hu ha _ _ hb
  linarith [mul_nonneg (show 0 ≤ 1-2*p by linarith) ha,
    mul_nonneg (show 0 ≤ 1-2*p by linarith) (sub_nonneg.mpr hb)]

def exact_image_failure_stmt : Prop :=
  ∀ (p T g : ℝ),
    ((1-p)*g*T + (1-p)*(1-g)*T)/2 = (1-p)*T/2

theorem exact_image_failure : exact_image_failure_stmt := by
  intro p T g
  ring

def one_cell_safe_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] (P : S → A → S → ℝ) (f : S → A),
    (∀ s j, variation (P s (f s)) (P s (f j)) ≤ 0) →
    ∀ s a, (∃ j, f j = a) → P s (f s) = P s a

theorem one_cell_safe : one_cell_safe_stmt := by
  intro S A fs P f h s a witness
  obtain ⟨j, rfl⟩ := witness
  ext i
  have hi := single_le_sum (f := fun u => |P s (f s) u - P s (f j) u|)
    (fun k _ => abs_nonneg _) (mem_univ i)
  have k := h s j
  unfold variation at k
  have e : |P s (f s) i - P s (f j) i| ≤ 0 := by linarith
  exact sub_eq_zero.mp (abs_nonpos_iff.mp e)

def grace_lower_stmt : Prop :=
  ∀ (T p q r : ℝ), 2 ≤ T → 1/2 ≤ p → 1/2 ≤ q → 1/2 ≤ r →
    (T-2)/8 ≤ p*q*r*(T-2)

theorem grace_lower : grace_lower_stmt := by
  intro T p q r ht hp hq hr
  have a : 1/8 ≤ p*q*r := by
    rw [show (1:ℝ)/8 = 1/2*(1/2)*(1/2) by norm_num]
    have : 0 ≤ r := by linarith
    have : 0 ≤ q := by linarith
    gcongr
  linarith [mul_le_mul_of_nonneg_right a (sub_nonneg.mpr ht)]

def comparison_budget_stmt : Prop :=
  ∀ (T k z : ℝ), 0 < T → 3*Real.log (2*T) ≤ k*z^2 →
    T^3 * Real.exp (-2*k*z^2) ≤ T^3 / (2*T)^6

theorem comparison_budget : comparison_budget_stmt := by
  intro T k z ht hh
  have e := Real.exp_le_exp.mpr (show -2*k*z^2 ≤ -(6*Real.log (2*T)) by linarith)
  rw [Real.exp_neg, show (6:ℝ) = (6:ℕ) by norm_num,
    Real.exp_nat_mul, Real.exp_log (by positivity)] at e
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left e (by positivity)

def coupled_bill_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (w X Y d : S → ℝ) (T : ℝ),
    Law w → 0 ≤ T →
    (∀ s, 0 ≤ X s ∧ X s ≤ T ∧ 0 ≤ Y s ∧ Y s ≤ T ∧
      (d s = 1 ∨ X s = Y s ∧ d s = 0)) →
    |mean w X - mean w Y| ≤ T*mean w d

theorem coupled_bill : coupled_bill_stmt := by
  intro S fs w X Y d T hw _ h
  unfold mean
  rw [← sum_sub_distrib, mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [← mul_sub, abs_mul, abs_of_nonneg (hw.1 i), mul_left_comm T]
  apply mul_le_mul_of_nonneg_left _ (hw.1 i)
  obtain ⟨hx,hx',hy,hy',he⟩ := h i
  rcases he with e|⟨e,f⟩
  · rw [e, mul_one]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  simp [e,f]

def penalty (q b x y : ℝ) := 8*x/q + y/b

def penalty_average_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (p X Y : S → ℝ) (q b : ℝ),
    mean p (fun i => penalty q b (X i) (Y i)) = penalty q b (mean p X) (mean p Y)

theorem penalty_average : penalty_average_stmt := by
  intro S fs p X Y q b
  simp only [mean, penalty, mul_add, mul_div_assoc', sum_add_distrib, ← sum_div]
  congr 2
  rw [mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

/-- Uniform hard constraints from prior-dependent bounds. The regret
term is signed and never used to pay for queries. -/
def simultaneous_budget_stmt : Prop :=
  ∀ {E P : Type} [Fintype E] [Fintype P] [Nonempty P]
    (Q M R : P → E → ℝ) (q b T a : ℝ), 0 < q → 0 < b → 0 ≤ T → 0 ≤ a →
    (∀ i j, 0 ≤ Q i j ∧ 0 ≤ M i j ∧ R i j ≤ T ∧ R i j ≤ (1+T*a)*M i j) →
    (∀ p, Law p → ∃ i, mean p (Q i) ≤ q/8 ∧ mean p (M i) ≤ b) →
    ∃ w, Law w ∧ ∀ j, mean w (fun i => Q i j) ≤ q ∧
      mean w (fun i => R i j) ≤ min T (2*b*(1+T*a))

theorem simultaneous_budget : simultaneous_budget_stmt := by
  intro E P fe fp np Q M R q b T a hq hb ht ha bound h
  let L : P → E → ℝ := fun i j => penalty q b (Q i j) (M i j)
  have risk : ∀ p, Law p → ∃ i, mean p (L i) ≤ 2 := by
    intro p hp
    obtain ⟨i,h1,h2⟩ := h p hp
    refine ⟨i, ?_⟩
    unfold L
    rw [penalty_average]
    exact prior_price _ _ _ _ hq hb h1 h2
  obtain ⟨w,hw,price⟩ := finite_minimax L 2 risk
  refine ⟨w,hw,?_⟩
  intro j
  have e := price j
  unfold L at e
  have eq := penalty_average w (fun i => Q i j) (fun i => M i j) q b
  rw [eq] at e
  have kQ : 0 ≤ mean w (fun i => Q i j) :=
    sum_nonneg fun i _ => mul_nonneg (hw.1 i) (bound i j).1
  have kM : 0 ≤ mean w (fun i => M i j) :=
    sum_nonneg fun i _ => mul_nonneg (hw.1 i) (bound i j).2.1
  apply unpack_price _ _ _ _ _ _ _ hq hb kQ kM ht ha e
  · have k := sum_le_sum (s := univ)
      fun i _ => mul_le_mul_of_nonneg_left (bound i j).2.2.1 (hw.1 i)
    rw [← sum_mul, hw.2, one_mul] at k
    exact k
  unfold mean
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm (1+T*a)]
  exact mul_le_mul_of_nonneg_left (bound i j).2.2.2 (hw.1 i)

def accurate_gate_stmt : Prop :=
  ∀ (T : ℕ) (I H : ℕ → ℝ) (C B A u q z r F m : ℝ),
    1 ≤ C → 0 < r → C^2*r ≤ 1 → z = C*r →
    0 ≤ u → u ≤ 2*q → 256*B ≤ C →
    (∀ t < T, 0 ≤ I t ∧ I t*(phi z/4) ≤ H t - H (t+1)) →
    0 ≤ H T → H 0 ≤ B*u*phi r → F ≤ A^2*m → A^2*m ≤ q/16 →
    (∑ t ∈ range T, I t) + F ≤ q/8

theorem accurate_gate : accurate_gate_stmt := by
  intro T I H C B A u q z r F m hc hr hz e hu hq hb h ht hh hf hm
  have k := transcript_account T I H z r C (B*u) hc hr hz e h ht hh
  exact prior_budget _ _ _ _ _ _ _ _ hu (by linarith) hq hb k hf hm

def prior_rate_transfer_stmt : Prop :=
  ∀ {E P : Type} [Fintype E] [Fintype P] [Nonempty P]
    (Q M R : P → E → ℝ) (q T a r C A : ℝ), 0 < q → 0 < T → 0 ≤ a →
    0 < r → 0 < C → 0 < A →
    (∀ i j, 0 ≤ Q i j ∧ 0 ≤ M i j ∧ R i j ≤ T ∧ R i j ≤ (1+T*a)*M i j) →
    (∀ p, Law p → ∃ i, mean p (Q i) ≤ q/8 ∧ mean p (M i) ≤ (C+128*A)*T*r) →
    ∃ w, Law w ∧ ∀ j, mean w (fun i => Q i j) ≤ q ∧
      mean w (fun i => R i j) ≤ min T (2*(C+128*A)*T*r*(1+T*a))

theorem prior_rate_transfer : prior_rate_transfer_stmt := by
  intro E P fe fp np Q M R q T a r C A hq ht ha hr hc hp h e
  obtain ⟨w,hw,b⟩ := simultaneous_budget Q M R q ((C+128*A)*T*r) T a hq
    (by positivity) ht.le ha h e
  refine ⟨w,hw,?_⟩
  intro j
  simpa only [mul_assoc] using b j

/-- Terminal costs already include the likelihoods in (15). -/
inductive CostTree (A O : Type)
  | leaf : ℝ → CostTree A O
  | choose : (A → CostTree A O) → CostTree A O
  | observe : (O → CostTree A O) → CostTree A O

inductive Achievable {A O : Type} [Fintype O] : CostTree A O → ℝ → Prop
  | leaf (x : ℝ) : Achievable (.leaf x) x
  | choose (t : A → CostTree A O) (a : A) (x : ℝ) :
      Achievable (t a) x → Achievable (.choose t) x
  | observe (t : O → CostTree A O) (x : O → ℝ) :
      (∀ o, Achievable (t o) (x o)) → Achievable (.observe t) (∑ o, x o)

def backup {A O : Type} [Fintype O] [Fintype A] [Nonempty A] :
    CostTree A O → ℝ
  | .leaf x => x
  | .choose t => univ.inf' univ_nonempty (fun a => backup (t a))
  | .observe t => ∑ o, backup (t o)

def attainable_backup_stmt : Prop :=
  ∀ {A O : Type} [Fintype O] [Fintype A] [Nonempty A] (t : CostTree A O),
    Achievable t (backup t)

theorem attainable_backup : attainable_backup_stmt := by
  intro A O fo fa na t
  induction t with
  | leaf x => exact Achievable.leaf x
  | observe t ih => exact Achievable.observe t (fun o => backup (t o)) ih
  | choose t ih =>
    obtain ⟨i,_,e⟩ := exists_mem_eq_inf' univ_nonempty (fun a => backup (t a))
    rw [backup, e]
    exact Achievable.choose t i _ (ih i)

def backup_minimal_stmt : Prop :=
  ∀ {A O : Type} [Fintype O] [Fintype A] [Nonempty A] (t : CostTree A O) (x : ℝ),
    Achievable t x → backup t ≤ x

theorem backup_minimal : backup_minimal_stmt := by
  intro A O fo fa na t x h
  induction h with
  | leaf _ => exact le_rfl
  | observe t x _ ih =>
    rw [backup]
    exact sum_le_sum fun o _ => ih o
  | choose t a x _ ih =>
    rw [backup]
    exact (inf'_le (fun a => backup (t a)) (mem_univ a)).trans ih

def exact_game_stmt : Prop :=
  ∀ {E P A O : Type} [Fintype E] [Fintype P] [Fintype A] [Nonempty A] [Fintype O]
    (R Q : P → E → ℝ) (b q : ℝ) (free : P)
    (game : (E → ℝ) → (E → ℝ) → CostTree A O) (B : E → ℝ),
    (∀ j, Q free j ≤ q) →
    (∀ p v x, Achievable (game p v) x ↔
      ∃ i, mean p B + x = mean p (R i) + mean v (Q i)) →
    ((∃ w, Law w ∧ ∀ j, mean w (fun i => R i j) ≤ b ∧
      mean w (fun i => Q i j) ≤ q) ↔
    ∀ p v : E → ℝ, Law p → (∀ j, 0 ≤ v j) →
      mean p B + backup (game p v) - q * ∑ j, v j ≤ b)

theorem exact_game : exact_game_stmt := by
  intro E P A O fe fp fa na fo R Q b q free game B hfree represent
  rw [regret_query_prices R Q b q free hfree]
  constructor
  · intro h p v hp hv
    obtain ⟨i,hi⟩ := h p v hp hv
    have k : Achievable (game p v) (mean p (R i) + mean v (Q i) - mean p B) :=
      (represent _ _ _).mpr ⟨i, by ring⟩
    linarith [backup_minimal _ _ k]
  intro h p v hp hv
  obtain ⟨i,hi⟩ := (represent p v _).mp (attainable_backup (game p v))
  exact ⟨i, by linarith [h p v hp hv]⟩

def smooth_pushforward_stmt : Prop :=
  ∀ {S B : Type} [Fintype S] (f : S → B) (p β : S → ℝ) (σ : ℝ),
    (∀ i, σ*p i ≤ β i) → ∀ b,
    σ*(∑ i ∈ univ.filter (fun i => f i = b), p i)
      ≤ ∑ i ∈ univ.filter (fun i => f i = b), β i

theorem smooth_pushforward : smooth_pushforward_stmt := by
  intro S B fs f p β σ h b
  rw [mul_sum]
  exact sum_le_sum fun i _ => h i

def padding_control_stmt : Prop :=
  ∀ (d u t slack L Δ : ℝ),
    0 ≤ L → 0 ≤ t → t ≤ 1/4 → 0 ≤ slack → slack ≤ t*d →
    (1-t)*d-slack ≤ u → Δ ≤ L*d → (1-2*t)*Δ ≤ L*u

theorem padding_control : padding_control_stmt := by
  intro d u t slack L Δ hl _ hu _ h h1 h2
  have k : (1-2*t)*d ≤ u := by linarith
  linarith [mul_le_mul_of_nonneg_left k hl, mul_le_mul_of_nonneg_left h2
    (by linarith : 0 ≤ 1-2*t)]

/-- Compact payoff vectors with arbitrarily many constraints. Only a finite
set of coordinates appears in any price test. -/
def compact_prices_stmt : Prop :=
  ∀ {E : Type} (S : Set (E → ℝ)) (b : E → ℝ), IsCompact S → Convex ℝ S →
    ((∃ x ∈ S, ∀ j, x j ≤ b j) ↔
    ∀ (F : Finset E) (c : F → ℝ), (∀ j, 0 ≤ c j) →
      ∃ x ∈ S, mean c (fun j => x j) ≤ mean c (fun j => b j))

theorem compact_prices : compact_prices_stmt := by
  intro E S b hs hcv
  constructor
  · rintro ⟨x,hx,hb⟩ F c hc
    exact ⟨x,hx,sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hb _) (hc j)⟩
  intro prices
  let K : E → Set (E → ℝ) := fun i => {x | x i ≤ b i}
  have hK : ∀ i, IsClosed (K i) := fun i =>
    isClosed_le (continuous_apply i) continuous_const
  suffices key : ∀ F : Finset E, (S ∩ ⋂ i ∈ F, K i).Nonempty by
    obtain ⟨x,hx,h⟩ := hs.inter_iInter_nonempty K hK key
    exact ⟨x,hx,fun j => Set.mem_iInter.mp h j⟩
  intro F
  let V : (E → ℝ) → F → ℝ := fun x j => x j
  let limit : F → ℝ := fun j => b j
  have cont : Continuous V := continuous_pi fun i => continuous_apply _
  have cv : Convex ℝ (V '' S) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a d ha hd h
    exact ⟨_,hcv hx hy ha hd h,rfl⟩
  by_contra bad
  have dis : Disjoint (Set.Iic limit) (V '' S) := by
    rw [Set.disjoint_left]
    rintro _ h ⟨x,hx,rfl⟩
    apply bad
    refine ⟨x,hx,Set.mem_iInter.mpr ?_⟩
    intro i
    exact Set.mem_iInter.mpr (fun hi => (Set.mem_Iic.mp h) ⟨i,hi⟩)
  obtain ⟨f,u,v,hb,hu,hv⟩ := geometric_hahn_banach_closed_compact
    (convex_Iic limit) isClosed_Iic cv (hs.image cont) dis
  obtain ⟨c,hc,hr⟩ := dual_basis f limit u hb
  obtain ⟨x,hx,h⟩ := prices F c hc
  have k := (hb limit (Set.mem_Iic.mpr le_rfl)).trans
    (hu.trans (hv _ (Set.mem_image_of_mem V hx)))
  rw [hr,hr] at k
  exact k.not_ge h

def countable_tail_stmt : Prop :=
  ∀ {I : Type} (β : I → ℝ) (T σ δ : ℝ), 0 < T → 0 < σ → 0 < δ →
    HasSum β 1 → ∃ F : Finset I, (1-∑ i ∈ F, β i)/σ * T < δ

theorem countable_tail : countable_tail_stmt := by
  intro I β T σ δ ht hs hd h
  have e : 1 - δ*σ/T < (1:ℝ) := sub_lt_self _ (by positivity)
  have event := h.eventually (lt_mem_nhds e)
  obtain ⟨F,hF⟩ := event.exists
  refine ⟨F, ?_⟩
  change 1-δ*σ/T < ∑ i ∈ F, β i at hF
  rw [div_mul_eq_mul_div, div_lt_iff₀ hs]
  linarith [(lt_div_iff₀ ht).mp
    (show 1-∑ i ∈ F, β i < δ*σ/T by linarith)]

def finite_residue_stmt : Prop :=
  ∀ {E : Type} [Fintype E] (R Q r q p v : E → ℝ) (T δ : ℝ),
    Law p → (∀ i, 0 ≤ v i) →
    (∀ i, |R i-r i| ≤ 2*T*δ ∧ |Q i-q i| ≤ T*δ) →
    |(mean p R + mean v Q) - (mean p r + mean v q)| ≤
      2*T*δ + T*δ*(∑ i, v i)

theorem finite_residue : finite_residue_stmt := by
  intro E fe R Q r q p v T d hp hv h
  have k : ∀ (w x y : E → ℝ) (b : ℝ), (∀ i, 0 ≤ w i) →
      (∀ i, |x i-y i| ≤ b) → |mean w x - mean w y| ≤ b*(∑ i, w i) := by
    intro w x y b hn hb
    unfold mean
    rw [← sum_sub_distrib, mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    rw [← mul_sub, abs_mul, abs_of_nonneg (hn i), mul_comm b]
    exact mul_le_mul_of_nonneg_left (hb i) (hn i)
  have k1 := k p R r _ hp.1 (fun i => (h i).1)
  rw [hp.2,mul_one] at k1
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add k1 (k v Q q _ hv fun i => (h i).2))

end

end MentorFrontier

-- Public statement comparisons and dependency reports.
example : MentorFrontier.dominated_set_stmt := MentorFrontier.dominated_set
#print axioms MentorFrontier.dominated_set
example : MentorFrontier.smooth_closed_sets_stmt := MentorFrontier.smooth_closed_sets
#print axioms MentorFrontier.smooth_closed_sets
example : MentorFrontier.variation_reward_stmt := MentorFrontier.variation_reward
#print axioms MentorFrontier.variation_reward
example : MentorFrontier.mix_shrink_stmt := MentorFrontier.mix_shrink
#print axioms MentorFrontier.mix_shrink
example : MentorFrontier.collapsed_variation_stmt := MentorFrontier.collapsed_variation
#print axioms MentorFrontier.collapsed_variation
example : MentorFrontier.path_values_stmt := MentorFrontier.path_values
#print axioms MentorFrontier.path_values
example : MentorFrontier.witness_variation_stmt := MentorFrontier.witness_variation
#print axioms MentorFrontier.witness_variation
example : MentorFrontier.forced_separation_stmt := MentorFrontier.forced_separation
#print axioms MentorFrontier.forced_separation
example : MentorFrontier.finite_mistake_cost_stmt := MentorFrontier.finite_mistake_cost
#print axioms MentorFrontier.finite_mistake_cost
example : MentorFrontier.label_charge_stmt := MentorFrontier.label_charge
#print axioms MentorFrontier.label_charge
example : MentorFrontier.partition_packing_stmt := MentorFrontier.partition_packing
#print axioms MentorFrontier.partition_packing
example : MentorFrontier.sublaw_coding_stmt := MentorFrontier.sublaw_coding
#print axioms MentorFrontier.sublaw_coding
example : MentorFrontier.entropy_size_stmt := MentorFrontier.entropy_size
#print axioms MentorFrontier.entropy_size
example : MentorFrontier.atom_bound_stmt := MentorFrontier.atom_bound
#print axioms MentorFrontier.atom_bound
example : MentorFrontier.modal_information_stmt := MentorFrontier.modal_information
#print axioms MentorFrontier.modal_information
example : MentorFrontier.phi_lower_stmt := MentorFrontier.phi_lower
#print axioms MentorFrontier.phi_lower
example : MentorFrontier.phi_mono_stmt := MentorFrontier.phi_mono
#print axioms MentorFrontier.phi_mono
example : MentorFrontier.phi_amplify_stmt := MentorFrontier.phi_amplify
#print axioms MentorFrontier.phi_amplify
example : MentorFrontier.exception_code_stmt := MentorFrontier.exception_code
#print axioms MentorFrontier.exception_code
example : MentorFrontier.conditional_code_stmt := MentorFrontier.conditional_code
#print axioms MentorFrontier.conditional_code
example : MentorFrontier.tuning_constant_stmt := MentorFrontier.tuning_constant
#print axioms MentorFrontier.tuning_constant
example : MentorFrontier.tuning_bound_stmt := MentorFrontier.tuning_bound
#print axioms MentorFrontier.tuning_bound
example : MentorFrontier.ask_information_stmt := MentorFrontier.ask_information
#print axioms MentorFrontier.ask_information
example : MentorFrontier.joint_decomposition_stmt := MentorFrontier.joint_decomposition
#print axioms MentorFrontier.joint_decomposition
example : MentorFrontier.posterior_swap_stmt := MentorFrontier.posterior_swap
#print axioms MentorFrontier.posterior_swap
example : MentorFrontier.entropy_mixture_stmt := MentorFrontier.entropy_mixture
#print axioms MentorFrontier.entropy_mixture
example : MentorFrontier.posterior_drop_stmt := MentorFrontier.posterior_drop
#print axioms MentorFrontier.posterior_drop
example : MentorFrontier.transcript_account_stmt := MentorFrontier.transcript_account
#print axioms MentorFrontier.transcript_account
example : MentorFrontier.no_test_stmt := MentorFrontier.no_test
#print axioms MentorFrontier.no_test
example : MentorFrontier.information_mistakes_stmt := MentorFrontier.information_mistakes
#print axioms MentorFrontier.information_mistakes
example : MentorFrontier.prior_budget_stmt := MentorFrontier.prior_budget
#print axioms MentorFrontier.prior_budget
example : MentorFrontier.prior_price_stmt := MentorFrontier.prior_price
#print axioms MentorFrontier.prior_price
example : MentorFrontier.unpack_price_stmt := MentorFrontier.unpack_price
#print axioms MentorFrontier.unpack_price
example : MentorFrontier.paid_cover_stmt := MentorFrontier.paid_cover
#print axioms MentorFrontier.paid_cover
example : MentorFrontier.finite_price_intersection_stmt := MentorFrontier.finite_price_intersection
#print axioms MentorFrontier.finite_price_intersection
example : MentorFrontier.range_saturation_stmt := MentorFrontier.range_saturation
#print axioms MentorFrontier.range_saturation
example : MentorFrontier.dual_basis_stmt := MentorFrontier.dual_basis
#print axioms MentorFrontier.dual_basis
example : MentorFrontier.finite_separation_stmt := MentorFrontier.finite_separation
#print axioms MentorFrontier.finite_separation
example : MentorFrontier.finite_minimax_stmt := MentorFrontier.finite_minimax
#print axioms MentorFrontier.finite_minimax
example : MentorFrontier.mean_transpose_stmt := MentorFrontier.mean_transpose
#print axioms MentorFrontier.mean_transpose
example : MentorFrontier.pure_at_most_stmt := MentorFrontier.pure_at_most
#print axioms MentorFrontier.pure_at_most
example : MentorFrontier.regret_query_prices_stmt := MentorFrontier.regret_query_prices
#print axioms MentorFrontier.regret_query_prices
example : MentorFrontier.modal_wrong_stmt := MentorFrontier.modal_wrong
#print axioms MentorFrontier.modal_wrong
example : MentorFrontier.weight_step_stmt := MentorFrontier.weight_step
#print axioms MentorFrontier.weight_step
example : MentorFrontier.weight_history_stmt := MentorFrontier.weight_history
#print axioms MentorFrontier.weight_history
example : MentorFrontier.cover_losses_stmt := MentorFrontier.cover_losses
#print axioms MentorFrontier.cover_losses
example : MentorFrontier.audit_charge_stmt := MentorFrontier.audit_charge
#print axioms MentorFrontier.audit_charge
example : MentorFrontier.explicit_budget_stmt := MentorFrontier.explicit_budget
#print axioms MentorFrontier.explicit_budget
example : MentorFrontier.prediction_bill_stmt := MentorFrontier.prediction_bill
#print axioms MentorFrontier.prediction_bill
example : MentorFrontier.first_death_stmt := MentorFrontier.first_death
#print axioms MentorFrontier.first_death
example : MentorFrontier.shadow_product_stmt := MentorFrontier.shadow_product
#print axioms MentorFrontier.shadow_product
example : MentorFrontier.hazard_fraction_stmt := MentorFrontier.hazard_fraction
#print axioms MentorFrontier.hazard_fraction
example : MentorFrontier.hazard_cap_stmt := MentorFrontier.hazard_cap
#print axioms MentorFrontier.hazard_cap
example : MentorFrontier.clipped_count_stmt := MentorFrontier.clipped_count
#print axioms MentorFrontier.clipped_count
example : MentorFrontier.hazard_retained_stmt := MentorFrontier.hazard_retained
#print axioms MentorFrontier.hazard_retained
example : MentorFrontier.stopped_mistakes_stmt := MentorFrontier.stopped_mistakes
#print axioms MentorFrontier.stopped_mistakes
example : MentorFrontier.stopped_requests_stmt := MentorFrontier.stopped_requests
#print axioms MentorFrontier.stopped_requests
example : MentorFrontier.invariant_marginal_stmt := MentorFrontier.invariant_marginal
#print axioms MentorFrontier.invariant_marginal
example : MentorFrontier.unseen_mass_stmt := MentorFrontier.unseen_mass
#print axioms MentorFrontier.unseen_mass
example : MentorFrontier.distinct_expectation_stmt := MentorFrontier.distinct_expectation
#print axioms MentorFrontier.distinct_expectation
example : MentorFrontier.reverse_markov_stmt := MentorFrontier.reverse_markov
#print axioms MentorFrontier.reverse_markov
example : MentorFrontier.heavy_tail_stmt := MentorFrontier.heavy_tail
#print axioms MentorFrontier.heavy_tail
example : MentorFrontier.sparse_success_stmt := MentorFrontier.sparse_success
#print axioms MentorFrontier.sparse_success
example : MentorFrontier.sparse_dichotomy_stmt := MentorFrontier.sparse_dichotomy
#print axioms MentorFrontier.sparse_dichotomy
example : MentorFrontier.sparse_delayed_stmt := MentorFrontier.sparse_delayed
#print axioms MentorFrontier.sparse_delayed
example : MentorFrontier.sparse_direct_stmt := MentorFrontier.sparse_direct
#print axioms MentorFrontier.sparse_direct
example : MentorFrontier.transition_merge_stmt := MentorFrontier.transition_merge
#print axioms MentorFrontier.transition_merge
example : MentorFrontier.proportional_success_stmt := MentorFrontier.proportional_success
#print axioms MentorFrontier.proportional_success
example : MentorFrontier.proportional_first_stmt := MentorFrontier.proportional_first
#print axioms MentorFrontier.proportional_first
example : MentorFrontier.first_alternative_stmt := MentorFrontier.first_alternative
#print axioms MentorFrontier.first_alternative
example : MentorFrontier.laminar_tests_stmt := MentorFrontier.laminar_tests
#print axioms MentorFrontier.laminar_tests
example : MentorFrontier.vc_groups_stmt := MentorFrontier.vc_groups
#print axioms MentorFrontier.vc_groups
example : MentorFrontier.homogeneous_after_stmt := MentorFrontier.homogeneous_after
#print axioms MentorFrontier.homogeneous_after
example : MentorFrontier.prefix_nonleakage_stmt := MentorFrontier.prefix_nonleakage
#print axioms MentorFrontier.prefix_nonleakage
example : MentorFrontier.marker_count_stmt := MentorFrontier.marker_count
#print axioms MentorFrontier.marker_count
example : MentorFrontier.smooth_markers_stmt := MentorFrontier.smooth_markers
#print axioms MentorFrontier.smooth_markers
example : MentorFrontier.truncated_moment_stmt := MentorFrontier.truncated_moment
#print axioms MentorFrontier.truncated_moment
example : MentorFrontier.birthday_pairs_stmt := MentorFrontier.birthday_pairs
#print axioms MentorFrontier.birthday_pairs
example : MentorFrontier.excess_paid_stmt := MentorFrontier.excess_paid
#print axioms MentorFrontier.excess_paid
example : MentorFrontier.expected_truncation_stmt := MentorFrontier.expected_truncation
#print axioms MentorFrontier.expected_truncation
example : MentorFrontier.completion_bound_stmt := MentorFrontier.completion_bound
#print axioms MentorFrontier.completion_bound
example : MentorFrontier.retained_bound_stmt := MentorFrontier.retained_bound
#print axioms MentorFrontier.retained_bound
example : MentorFrontier.requests_erased_stmt := MentorFrontier.requests_erased
#print axioms MentorFrontier.requests_erased
example : MentorFrontier.live_losses_stmt := MentorFrontier.live_losses
#print axioms MentorFrontier.live_losses
example : MentorFrontier.conditional_cost_stmt := MentorFrontier.conditional_cost
#print axioms MentorFrontier.conditional_cost
example : MentorFrontier.live_total_stmt := MentorFrontier.live_total
#print axioms MentorFrontier.live_total
example : MentorFrontier.live_account_stmt := MentorFrontier.live_account
#print axioms MentorFrontier.live_account
example : MentorFrontier.clock_survival_stmt := MentorFrontier.clock_survival
#print axioms MentorFrontier.clock_survival
example : MentorFrontier.retained_coupling_stmt := MentorFrontier.retained_coupling
#print axioms MentorFrontier.retained_coupling
example : MentorFrontier.killed_loss_stmt := MentorFrontier.killed_loss
#print axioms MentorFrontier.killed_loss
example : MentorFrontier.hazard_total_stmt := MentorFrontier.hazard_total
#print axioms MentorFrontier.hazard_total
example : MentorFrontier.clock_payments_stmt := MentorFrontier.clock_payments
#print axioms MentorFrontier.clock_payments
example : MentorFrontier.clock_cap_stmt := MentorFrontier.clock_cap
#print axioms MentorFrontier.clock_cap
example : MentorFrontier.clock_immediate_stmt := MentorFrontier.clock_immediate
#print axioms MentorFrontier.clock_immediate
example : MentorFrontier.clock_delayed_stmt := MentorFrontier.clock_delayed
#print axioms MentorFrontier.clock_delayed
example : MentorFrontier.clock_rate_stmt := MentorFrontier.clock_rate
#print axioms MentorFrontier.clock_rate
example : MentorFrontier.clock_parameters_stmt := MentorFrontier.clock_parameters
#print axioms MentorFrontier.clock_parameters
example : MentorFrontier.log_envelope_stmt := MentorFrontier.log_envelope
#print axioms MentorFrontier.log_envelope
example : MentorFrontier.smooth_inverse_stmt := MentorFrontier.smooth_inverse
#print axioms MentorFrontier.smooth_inverse
example : MentorFrontier.constant_smooth_stmt := MentorFrontier.constant_smooth
#print axioms MentorFrontier.constant_smooth
example : MentorFrontier.inverse_room_stmt := MentorFrontier.inverse_room
#print axioms MentorFrontier.inverse_room
example : MentorFrontier.clock_resolution_stmt := MentorFrontier.clock_resolution
#print axioms MentorFrontier.clock_resolution
example : MentorFrontier.clock_entropy_stmt := MentorFrontier.clock_entropy
#print axioms MentorFrontier.clock_entropy
example : MentorFrontier.clock_feasible_stmt := MentorFrontier.clock_feasible
#print axioms MentorFrontier.clock_feasible
example : MentorFrontier.stages_floor_stmt := MentorFrontier.stages_floor
#print axioms MentorFrontier.stages_floor
example : MentorFrontier.phi_strict_stmt := MentorFrontier.phi_strict
#print axioms MentorFrontier.phi_strict
example : MentorFrontier.inverse_exists_stmt := MentorFrontier.inverse_exists
#print axioms MentorFrontier.inverse_exists
example : MentorFrontier.rate_antitone_stmt := MentorFrontier.rate_antitone
#print axioms MentorFrontier.rate_antitone
example : MentorFrontier.balance_unique_stmt := MentorFrontier.balance_unique
#print axioms MentorFrontier.balance_unique
example : MentorFrontier.budget_round_stmt := MentorFrontier.budget_round
#print axioms MentorFrontier.budget_round
example : MentorFrontier.geometry_compare_stmt := MentorFrontier.geometry_compare
#print axioms MentorFrontier.geometry_compare
example : MentorFrontier.separation_pay_stmt := MentorFrontier.separation_pay
#print axioms MentorFrontier.separation_pay
example : MentorFrontier.root_power_stmt := MentorFrontier.root_power
#print axioms MentorFrontier.root_power
example : MentorFrontier.root_order_stmt := MentorFrontier.root_order
#print axioms MentorFrontier.root_order
example : MentorFrontier.algebraic_root_stmt := MentorFrontier.algebraic_root
#print axioms MentorFrontier.algebraic_root
example : MentorFrontier.sample_transfer_stmt := MentorFrontier.sample_transfer
#print axioms MentorFrontier.sample_transfer
example : MentorFrontier.warm_budget_stmt := MentorFrontier.warm_budget
#print axioms MentorFrontier.warm_budget
example : MentorFrontier.warm_balance_stmt := MentorFrontier.warm_balance
#print axioms MentorFrontier.warm_balance
example : MentorFrontier.advice_accuracy_stmt := MentorFrontier.advice_accuracy
#print axioms MentorFrontier.advice_accuracy
example : MentorFrontier.exact_image_failure_stmt := MentorFrontier.exact_image_failure
#print axioms MentorFrontier.exact_image_failure
example : MentorFrontier.one_cell_safe_stmt := MentorFrontier.one_cell_safe
#print axioms MentorFrontier.one_cell_safe
example : MentorFrontier.grace_lower_stmt := MentorFrontier.grace_lower
#print axioms MentorFrontier.grace_lower
example : MentorFrontier.comparison_budget_stmt := MentorFrontier.comparison_budget
#print axioms MentorFrontier.comparison_budget
example : MentorFrontier.coupled_bill_stmt := MentorFrontier.coupled_bill
#print axioms MentorFrontier.coupled_bill
example : MentorFrontier.penalty_average_stmt := MentorFrontier.penalty_average
#print axioms MentorFrontier.penalty_average
example : MentorFrontier.simultaneous_budget_stmt := MentorFrontier.simultaneous_budget
#print axioms MentorFrontier.simultaneous_budget
example : MentorFrontier.accurate_gate_stmt := MentorFrontier.accurate_gate
#print axioms MentorFrontier.accurate_gate
example : MentorFrontier.prior_rate_transfer_stmt := MentorFrontier.prior_rate_transfer
#print axioms MentorFrontier.prior_rate_transfer
example : MentorFrontier.attainable_backup_stmt := MentorFrontier.attainable_backup
#print axioms MentorFrontier.attainable_backup
example : MentorFrontier.backup_minimal_stmt := MentorFrontier.backup_minimal
#print axioms MentorFrontier.backup_minimal
example : MentorFrontier.exact_game_stmt := MentorFrontier.exact_game
#print axioms MentorFrontier.exact_game
example : MentorFrontier.smooth_pushforward_stmt := MentorFrontier.smooth_pushforward
#print axioms MentorFrontier.smooth_pushforward
example : MentorFrontier.padding_control_stmt := MentorFrontier.padding_control
#print axioms MentorFrontier.padding_control
example : MentorFrontier.compact_prices_stmt := MentorFrontier.compact_prices
#print axioms MentorFrontier.compact_prices
example : MentorFrontier.countable_tail_stmt := MentorFrontier.countable_tail
#print axioms MentorFrontier.countable_tail
example : MentorFrontier.finite_residue_stmt := MentorFrontier.finite_residue
#print axioms MentorFrontier.finite_residue

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hidden progress in the action values

A public list specifies one short displacement at each state. A bounded
number of rows can be replaced with any legal displacements. A candidate
table may use long displacements everywhere.

This file compares the actual losses. The deterministic comparison uses
bounds on centered scores, a count of adverse letters and the performance
of a word on the list. The manuscript supplies probability estimates for
these bounds and couples the comparison to the simulator experiment.
-/

namespace HiddenProgress
noncomputable section
open Finset

abbrev Row (a : ℕ) := Fin a → ℝ
abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Word (n a : ℕ) := Fin n → Fin a
abbrev Table (n a : ℕ) := Fin n → Row a
abbrev Loss (n a : ℕ) := Fin n → Row a → ℝ
abbrev Indices (n : ℕ) := Finset (Fin n)

variable {a n b m : ℕ}

/-! ## Uniform barycenters -/

def average (s : Indices n) (z : Vec n) : ℝ :=
  (∑ i ∈ s, z i) / s.card

def center (s : Indices n) (x : Table n a) : Row a :=
  fun j => average s (fun i => x i j)

def positive_count_stmt : Prop :=
  ∀ {n} {s : Indices n}, s.Nonempty → 0 < (s.card : ℝ)

theorem positive_count : positive_count_stmt := by
  intro n s h
  exact_mod_cast (card_pos.mpr h)

def average_single_stmt : Prop :=
  ∀ {n} (i : Fin n) (z : Vec n), average {i} z = z i

theorem average_single : average_single_stmt := by
  intro n i z
  simp [average]

def average_insert_stmt : Prop :=
  ∀ {n} {s : Indices n} {i : Fin n}, i ∉ s → s.Nonempty → ∀ z : Vec n,
    average (insert i s) z = (1/((s.card:ℝ)+1))*z i +
      ((s.card:ℝ)/((s.card:ℝ)+1))*average s z

theorem average_insert : average_insert_stmt := by
  intro n s i hi hs z
  have h := positive_count hs
  unfold average
  rw [card_insert_of_notMem hi, sum_insert hi, Nat.cast_add, Nat.cast_one]
  field_simp

def center_insert_stmt : Prop :=
  ∀ {n a} {s : Indices n} {i : Fin n}, i ∉ s → s.Nonempty → ∀ x : Table n a,
    center (insert i s) x = (1/((s.card:ℝ)+1)) • x i +
      ((s.card:ℝ)/((s.card:ℝ)+1)) • center s x

theorem center_insert : center_insert_stmt := by
  intro n a s i hi hs x
  funext j
  exact average_insert hi hs (fun k => x k j)

def averaging_weights_stmt : Prop :=
  ∀ {c : ℝ}, 0 < c →
    0 ≤ 1/(c+1) ∧ 0 ≤ c/(c+1) ∧ 1/(c+1) + c/(c+1) = 1

theorem averaging_weights : averaging_weights_stmt := by
  intro c h
  refine ⟨by positivity, by positivity, ?_⟩
  rw [← add_div, add_comm (1:ℝ), div_self (by positivity)]

def mean_inequality_stmt : Prop :=
  ∀ {n a} {D : Set (Row a)} {L : Row a → ℝ}, ConvexOn ℝ D L →
    ∀ x : Table n a, (∀ i, x i ∈ D) → ∀ s : Indices n, s.Nonempty →
      center s x ∈ D ∧ L (center s x) ≤ average s (fun i => L (x i))

theorem mean_inequality : mean_inequality_stmt := by
  intro n a D L h x hx s
  induction s using Finset.induction_on with
  | empty => intro hs; exact (not_nonempty_empty hs).elim
  | @insert i s hi ih =>
    intro _
    by_cases hs : s.Nonempty
    · obtain ⟨hm,hl⟩ := ih hs
      obtain ⟨ha,hb,he⟩ := averaging_weights (positive_count hs)
      rw [center_insert hi hs, average_insert hi hs]
      refine ⟨h.1 (hx i) hm ha hb he, ?_⟩
      exact (h.2 (hx i) hm ha hb he).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hl hb))
    · rw [not_nonempty_iff_eq_empty.mp hs]
      have h1 : center {i} x = x i := by
        funext j
        exact average_single i (fun l => x l j)
      change center {i} x ∈ D ∧ L (center {i} x) ≤ average {i} (fun j => L (x j))
      rw [h1, average_single]
      exact ⟨hx i, le_rfl⟩

def average_sub_stmt : Prop :=
  ∀ {n} {s : Indices n}, s.Nonempty → ∀ (c : ℝ) (x : Vec n),
    average s (fun i => c - x i) = c - average s x

theorem average_sub : average_sub_stmt := by
  intro n s hs c x
  have h := positive_count hs
  unfold average
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sub_div]
  rw [mul_comm (s.card:ℝ), mul_div_cancel_right₀ _ h.ne']

def average_floor_stmt : Prop :=
  ∀ {n} {s : Indices n}, s.Nonempty → ∀ {x : Vec n} {t : ℝ},
    (∀ i ∈ s, t ≤ x i) → t ≤ average s x

theorem average_floor : average_floor_stmt := by
  intro n s hs x t h
  rw [average, le_div_iff₀ (positive_count hs)]
  have e := sum_le_sum h
  rw [sum_const, nsmul_eq_mul, mul_comm] at e
  exact e

/-! ## Convex gains on a ray -/

def stretch (u x : Row a) (r : ℝ) : Row a :=
  fun j => u j + r * (x j - u j)

def short_row_stmt : Prop :=
  ∀ {a} (u x : Row a), stretch u x 1 = x

theorem short_row : short_row_stmt := by
  intro a u x
  funext j
  simp [stretch]

def origin_row_stmt : Prop :=
  ∀ {a} (u x : Row a), stretch u x 0 = u

theorem origin_row : origin_row_stmt := by
  intro a u x
  funext j
  simp [stretch]

def scale_back_stmt : Prop :=
  ∀ {a} (u x : Row a) {r : ℝ}, 1 ≤ r →
    (1 - 1/r) • u + (1/r) • stretch u x r = x

theorem scale_back : scale_back_stmt := by
  intro a u x r h
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one h
  funext j
  change (1 - 1/r)*u j + (1/r)*(u j + r*(x j-u j)) = x j
  field_simp
  ring

def ray_gain_stmt : Prop :=
  ∀ {a} {D : Set (Row a)} {L : Row a → ℝ}, ConvexOn ℝ D L →
    ∀ {u x : Row a} {r : ℝ}, 1 ≤ r → u ∈ D → stretch u x r ∈ D →
      L u - L (stretch u x r) ≤ r * (L u - L x)

theorem ray_gain : ray_gain_stmt := by
  intro a D L h u x r hr hu hy
  have hp : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have ht : 1/r ≤ 1 := (div_le_iff₀ hp).2 (by simpa only [one_mul] using hr)
  have e := h.2 hu hy (sub_nonneg.mpr ht) (show 0 ≤ 1/r by positivity)
    (sub_add_cancel 1 (1/r))
  rw [scale_back u x hr, smul_eq_mul, smul_eq_mul] at e
  field_simp at e
  linarith only [e]

structure Menu (a : ℕ) where
  choices : Table a a
  scales : Finset ℝ
  unit : 1 ∈ scales
  lower : ∀ r ∈ scales, 1 ≤ r

def base (M : Menu a) : Row a := center univ M.choices

def atScale (M : Menu a) (j : Fin a) (r : ℝ) : Row a :=
  stretch (base M) (M.choices j) r

def score (M : Menu a) (L : Row a → ℝ) (j : Fin a) : ℝ :=
  L (base M) - L (M.choices j)

def valid (M : Menu a) (L : Row a → ℝ) : Prop :=
  ∃ D : Set (Row a), ConvexOn ℝ D L ∧ ∀ j, ∀ r ∈ M.scales, atScale M j r ∈ D

def one_scale_stmt : Prop :=
  ∀ {a} (M : Menu a) (j : Fin a), atScale M j 1 = M.choices j

theorem one_scale : one_scale_stmt := by
  intro a M j
  exact short_row _ _

def base_valid_stmt : Prop :=
  ∀ {a} (M : Menu a) {D : Set (Row a)} {L : Row a → ℝ}, ConvexOn ℝ D L →
    (∀ j, ∀ r ∈ M.scales, atScale M j r ∈ D) → ∀ _j : Fin a,
      base M ∈ D ∧ L (base M) ≤ average univ (fun i => L (M.choices i))

theorem base_valid : base_valid_stmt := by
  intro a M D L h hs j
  have hx : ∀ i, M.choices i ∈ D := by
    intro i
    rw [← one_scale M i]
    exact hs i _ M.unit
  exact mean_inequality h M.choices hx univ ⟨j, mem_univ _⟩

def nonpositive_mean_stmt : Prop :=
  ∀ {a} {M : Menu a} {L : Row a → ℝ}, valid M L → ∀ _j : Fin a,
    average univ (score M L) ≤ 0

theorem nonpositive_mean : nonpositive_mean_stmt := by
  intro a M L h j
  obtain ⟨D,hd,hs⟩ := h
  unfold score
  rw [average_sub (s := univ) ⟨j, mem_univ _⟩ (L (base M)) (fun i => L (M.choices i))]
  exact sub_nonpos.mpr (base_valid M hd hs j).2

def hidden_score_stmt : Prop :=
  ∀ {a} {M : Menu a} {L : Row a → ℝ}, valid M L → ∀ (j : Fin a) {r}, r ∈ M.scales →
    L (base M) - L (atScale M j r) ≤ r * score M L j

theorem hidden_score : hidden_score_stmt := by
  intro a M L h j r hr
  obtain ⟨D,hd,hs⟩ := h
  exact ray_gain hd (M.lower r hr) (base_valid M hd hs j).1 (hs j r hr)

/-! ## Centered scores and extreme letters -/

abbrev Menus (n a : ℕ) := Fin n → Menu a

def actionMean (M : Menu a) (L : Row a → ℝ) : ℝ :=
  average univ (score M L)

def fluctuation (M : Menu a) (L : Row a → ℝ) (j : Fin a) : ℝ :=
  score M L j - actionMean M L

def cheapest (M : Menu a) (L : Row a → ℝ) (j : Fin a) : Prop :=
  ∀ t, score M L t ≤ score M L j

def worst (M : Menu a) (L : Row a → ℝ) (j : Fin a) : Prop :=
  ∀ t, score M L j ≤ score M L t

def centered_score_stmt : Prop :=
  ∀ {a} {M : Menu a} {L : Row a → ℝ}, valid M L → ∀ (j : Fin a) {r}, r ∈ M.scales →
    L (base M) - L (atScale M j r) ≤ actionMean M L + r*fluctuation M L j

theorem centered_score : centered_score_stmt := by
  intro a M L h j r hr
  have hn : actionMean M L ≤ 0 := nonpositive_mean h j
  have hw := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (M.lower r hr)) hn
  unfold fluctuation
  linarith only [hidden_score h j hr, hw]

def extreme_letters_stmt : Prop :=
  ∀ {a} (M : Menu a) (L : Row a → ℝ) (_ : Fin a),
    ∃ j k, cheapest M L j ∧ worst M L k

theorem extreme_letters : extreme_letters_stmt := by
  intro a M L i
  have h : (univ : Indices a).Nonempty := ⟨i, mem_univ _⟩
  obtain ⟨j,_,hj⟩ := exists_max_image univ (score M L) h
  obtain ⟨k,_,hk⟩ := exists_min_image univ (score M L) h
  exact ⟨j,k,fun t => hj t (mem_univ _), fun t => hk t (mem_univ _)⟩

def low_nonpos_stmt : Prop :=
  ∀ {a} {M : Menu a} {L : Row a → ℝ}, valid M L → ∀ {j : Fin a},
    worst M L j → score M L j ≤ 0

theorem low_nonpos : low_nonpos_stmt := by
  intro a M L h j hj
  have he : (univ : Indices a).Nonempty := ⟨j, mem_univ _⟩
  exact (average_floor (x := score M L) he (fun i _ => hj i)).trans (nonpositive_mean h j)

def replacement_gain_stmt : Prop :=
  ∀ {a} {M : Menu a} {L : Row a → ℝ}, valid M L →
    ∀ {j : Fin a}, worst M L j → ∀ {r}, r ∈ M.scales → ∀ t : Fin a,
    score M L t - score M L j ≤ L (atScale M j r) - L (M.choices t)

theorem replacement_gain : replacement_gain_stmt := by
  intro a M L h j hj r hr t
  have e := mul_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr (M.lower r hr)) (low_nonpos h hj)
  have b := hidden_score h j hr
  unfold score at e b ⊢
  linarith only [e,b]

def planted (M : Menus n a) (θ : Word n a) (r : Vec n) : Table n a :=
  fun i => atScale (M i) (θ i) (r i)

def plain (M : Menus n a) (c : Word n a) : Table n a :=
  fun i => (M i).choices (c i)

def legal (M : Menus n a) (r : Vec n) : Prop := ∀ i, r i ∈ (M i).scales

def objective (L : Loss n a) (X : Table n a) : ℝ :=
  ∑ i, L i (X i)

def centered (M : Menus n a) (L : Loss n a) (c : Word n a) : Vec n :=
  fun i => fluctuation (M i) (L i) (c i)

def spread (M : Menus n a) (L : Loss n a) (top low : Word n a) : Vec n :=
  fun i => score (M i) (L i) (top i) - score (M i) (L i) (low i)

def centered_comparison_stmt : Prop :=
  ∀ {a} {M : Menu a} {L : Row a → ℝ}, valid M L → ∀ (j t : Fin a) {r}, r ∈ M.scales →
    L (M.choices t) - L (atScale M j r) ≤
      r*fluctuation M L j - fluctuation M L t

theorem centered_comparison : centered_comparison_stmt := by
  intro a M L h j t r hr
  have e := centered_score h j hr
  have d : L (base M) - L (M.choices t) = fluctuation M L t + actionMean M L :=
    (sub_add_cancel _ _).symm
  linarith only [e,d]

def unchanged_comparison_stmt : Prop :=
  ∀ {n a} {M : Menus n a} {L : Loss n a}, (∀ i, valid (M i) (L i)) →
    ∀ (θ c : Word n a) {r}, legal M r → ∀ I : Indices n,
    (∑ i ∈ I, L i (plain M c i)) - (∑ i ∈ I, L i (planted M θ r i)) ≤
      (∑ i ∈ I, r i * centered M L θ i) - (∑ i ∈ I, centered M L c i)

theorem unchanged_comparison : unchanged_comparison_stmt := by
  intro n a M L h θ c r hr I
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_le_sum fun i _ => centered_comparison (h i) (θ i) (c i) (hr i)

/-! ## A fixed list with a limited number of row substitutions -/

def member (M : Menus n a) (C : Finset (Word n a)) (m : ℕ) (X : Table n a) : Prop :=
  ∃ c ∈ C, ∃ J : Indices n, J.card ≤ m ∧
    (∀ i ∈ J, ∃ j r, r ∈ (M i).scales ∧ X i = atScale (M i) j r) ∧
    (∀ i ∉ J, X i = (M i).choices (c i))

def replacement (M : Menus n a) (θ c t : Word n a) (r : Vec n) (J K : Indices n) :
    Table n a :=
  fun i => if i ∈ J then
    (if i ∈ K then plain M t i else planted M θ r i) else plain M c i

def hits (J : Indices n) (θ low : Word n a) : Indices n :=
  J.filter fun i => θ i = low i

def hits_subset_stmt : Prop :=
  ∀ {n a} (J : Indices n) (θ low : Word n a), hits J θ low ⊆ J

theorem hits_subset : hits_subset_stmt := by
  intro n a J θ low i hi
  exact (mem_filter.mp hi).1

def hit_letter_stmt : Prop :=
  ∀ {n a} {J : Indices n} {θ low : Word n a} {i}, i ∈ hits J θ low → θ i = low i

theorem hit_letter : hit_letter_stmt := by
  intro n a J θ low i h
  exact (mem_filter.mp h).2

def plain_member_stmt : Prop :=
  ∀ {n a m} (M : Menus n a) {C : Finset (Word n a)} {c}, c ∈ C →
    member M C m (plain M c)

theorem plain_member : plain_member_stmt := by
  intro n a m M C c hc
  exact ⟨c,hc,∅,Nat.zero_le _,fun i hi => (notMem_empty i hi).elim, fun _ _ => rfl⟩

def replacement_member_stmt : Prop :=
  ∀ {n a m} {M : Menus n a} {C : Finset (Word n a)} {c}, c ∈ C →
    ∀ {r}, legal M r → ∀ {J : Indices n}, J.card ≤ m → ∀ (θ t : Word n a) K,
      member M C m (replacement M θ c t r J K)

theorem replacement_member : replacement_member_stmt := by
  intro n a m M C c hc r hr J hj θ t K
  refine ⟨c,hc,J,hj,?_,?_⟩
  · intro i hi
    unfold replacement
    rw [if_pos hi]
    by_cases h : i ∈ K
    · rw [if_pos h]
      exact ⟨t i,1,(M i).unit,(one_scale _ _).symm⟩
    · rw [if_neg h]
      exact ⟨θ i,r i,hr i,rfl⟩
  · intro i hi
    exact if_neg hi

def on_complement_stmt : Prop :=
  ∀ {n a} (M : Menus n a) (L : Loss n a) (θ c t : Word n a) r (J K : Indices n),
    (∑ i ∈ Jᶜ, L i (replacement M θ c t r J K i)) =
      ∑ i ∈ Jᶜ, L i (plain M c i)

theorem on_complement : on_complement_stmt := by
  intro n a M L θ c t r J K
  apply sum_congr rfl
  intro i hi
  rw [replacement, if_neg (mem_compl.mp hi)]

def saved_at_hit_stmt : Prop :=
  ∀ {n a} {M : Menus n a} {L : Loss n a}, (∀ i, valid (M i) (L i)) →
    ∀ {r}, legal M r → ∀ {low : Word n a}, (∀ i, worst (M i) (L i) (low i)) →
    ∀ (J : Indices n) (θ t : Word n a), ∀ i ∈ hits J θ low,
      spread M L t low i ≤ L i (planted M θ r i) - L i (plain M t i)

theorem saved_at_hit : saved_at_hit_stmt := by
  intro n a M L h r hr low hl J θ t i hi
  unfold planted
  rw [hit_letter hi]
  exact replacement_gain (h i) (hl i) (hr i) (t i)

def saved_total_stmt : Prop :=
  ∀ {n a} {M : Menus n a} {L : Loss n a}, (∀ i, valid (M i) (L i)) →
    ∀ {r}, legal M r → ∀ {low : Word n a}, (∀ i, worst (M i) (L i) (low i)) →
    ∀ (J : Indices n) (θ c t : Word n a),
      (∑ i ∈ hits J θ low, spread M L t low i) ≤
        (∑ i ∈ J, L i (planted M θ r i)) -
        ∑ i ∈ J, L i (replacement M θ c t r J (hits J θ low) i)

theorem saved_total : saved_total_stmt := by
  intro n a M L h r hr low hl J θ c t
  rw [← sum_sub_distrib]
  conv_lhs => unfold hits
  rw [sum_filter]
  apply sum_le_sum
  intro i hi
  rw [replacement, if_pos hi]
  by_cases he : θ i = low i
  · have hw : i ∈ hits J θ low := mem_filter.mpr ⟨hi,he⟩
    rw [if_pos he, if_pos hw]
    exact saved_at_hit h hr hl J θ t i hw
  · have hw : i ∉ hits J θ low := fun he' => he (hit_letter he')
    rw [if_neg he, if_neg hw, sub_self]

/-! ## From a score bound to dominance in the actual query -/

def bill (M : Menus n a) (L : Loss n a) (J : Indices n)
    (θ t low : Word n a) : ℝ :=
  ∑ i ∈ hits J θ low, spread M L t low i

def hiddenTail (M : Menus n a) (L : Loss n a) (J : Indices n)
    (θ : Word n a) (r : Vec n) : ℝ :=
  ∑ i ∈ Jᶜ, r i * centered M L θ i

def wordTail (M : Menus n a) (L : Loss n a) (J : Indices n) (c : Word n a) : ℝ :=
  ∑ i ∈ Jᶜ, centered M L c i

def bill_nonneg_stmt : Prop :=
  ∀ {n a} {M : Menus n a} {L : Loss n a} {low : Word n a},
    (∀ i, worst (M i) (L i) (low i)) →
    ∀ (J : Indices n) (θ t : Word n a), 0 ≤ bill M L J θ t low

theorem bill_nonneg : bill_nonneg_stmt := by
  intro n a M L low hl J θ t
  exact sum_nonneg fun i _ => sub_nonneg.mpr (hl i (t i))

def bill_floor_stmt : Prop :=
  ∀ {n a} (M : Menus n a) (L : Loss n a) (J : Indices n)
    (θ t low : Word n a) (b : ℝ), (∀ i ∈ J, b ≤ spread M L t low i) →
    ((hits J θ low).card : ℝ)*b ≤ bill M L J θ t low

theorem bill_floor : bill_floor_stmt := by
  intro n a M L J θ t low b h
  have e : (∑ _i ∈ hits J θ low, b) ≤ bill M L J θ t low :=
    sum_le_sum fun i hi => h i (hits_subset J θ low hi)
  rw [sum_const, nsmul_eq_mul] at e
  exact e

def split_cost_stmt : Prop :=
  ∀ {n a} (L : Loss n a) (X : Table n a) (J : Indices n),
    objective L X = (∑ i ∈ J, L i (X i)) + ∑ i ∈ Jᶜ, L i (X i)

theorem split_cost : split_cost_stmt := by
  intro n a L X J
  exact (sum_add_sum_compl J (fun i => L i (X i))).symm

def cost_comparison_stmt : Prop :=
  ∀ {n a} {M : Menus n a} {L : Loss n a}, (∀ i, valid (M i) (L i)) →
    ∀ {r}, legal M r → ∀ {low : Word n a}, (∀ i, worst (M i) (L i) (low i)) →
    ∀ (J : Indices n) (θ c t : Word n a),
      objective L (replacement M θ c t r J (hits J θ low)) - objective L (planted M θ r)
        ≤ hiddenTail M L J θ r - wordTail M L J c - bill M L J θ t low

theorem cost_comparison : cost_comparison_stmt := by
  intro n a M L h r hr low hl J θ c t
  have a1 := saved_total h hr hl J θ c t
  have a2 := unchanged_comparison h θ c hr Jᶜ
  rw [split_cost L _ J, split_cost L (planted _ _ _) J, on_complement]
  unfold hiddenTail wordTail bill
  linarith only [a1,a2]

def available (M : Menus n a) (L : Loss n a) (C : Finset (Word n a))
    (J : Indices n) (u : ℝ) : Prop :=
  ∃ c ∈ C, u ≤ wordTail M L J c

def paid (M : Menus n a) (L : Loss n a) (C : Finset (Word n a))
    (J : Indices n) (θ t low : Word n a) (u : ℝ) : Prop :=
  available M L C J u ∨
  (available M L C J 0 ∧ ∃ b : ℝ, (∀ i ∈ J, b ≤ spread M L t low i) ∧
    u ≤ ((hits J θ low).card : ℝ)*b)

def paid_word_stmt : Prop :=
  ∀ {n a} {M : Menus n a} {L : Loss n a} {low : Word n a},
    (∀ i, worst (M i) (L i) (low i)) →
    ∀ {C J θ t u}, paid M L C J θ t low u →
      ∃ c ∈ C, u ≤ wordTail M L J c + bill M L J θ t low

theorem paid_word : paid_word_stmt := by
  intro n a M L low hl C J θ t u h
  rcases h with ⟨c,hc,he⟩ | ⟨⟨c,hc,he⟩,b,hb,h1⟩
  · exact ⟨c,hc,he.trans (le_add_of_nonneg_right (bill_nonneg hl J θ t))⟩
  · have e := h1.trans (bill_floor M L J θ t low b hb)
    exact ⟨c,hc,e.trans (le_add_of_nonneg_left he)⟩

def convex_query_stmt : Prop :=
  ∀ {n a m} {M : Menus n a} {L : Loss n a}, (∀ i, valid (M i) (L i)) →
    ∀ {r}, legal M r → ∀ {low : Word n a}, (∀ i, worst (M i) (L i) (low i)) →
    ∀ {J : Indices n}, J.card ≤ m → ∀ {θ t : Word n a} {u : ℝ}, hiddenTail M L J θ r ≤ u →
    ∀ {C : Finset (Word n a)}, paid M L C J θ t low u →
      ∃ X, member M C m X ∧ objective L X ≤ objective L (planted M θ r)

theorem convex_query : convex_query_stmt := by
  intro n a m M L h r hr low hl J hj θ t u hu C hp
  obtain ⟨c,hc,he⟩ := paid_word hl hp
  refine ⟨_,replacement_member hc hr hj θ t (hits J θ low),?_⟩
  linarith only [cost_comparison h hr hl J θ c t,hu,he]

/-! ## A one-sided change of measure

The list has arbitrary nonnegative weights. To choose a word it is
enough to produce weights of total mass one whose average score is
large. No independence assumptions go into this selection step.
-/

def expectation (u z : Vec n) : ℝ := ∑ i, u i * z i
def law (u : Vec n) : Prop := (∀ i, 0 ≤ u i) ∧ ∑ i, u i = 1

def constant_average_stmt : Prop :=
  ∀ {n} {u : Vec n}, law u → ∀ c : ℝ, expectation u (fun _ => c) = c

theorem constant_average : constant_average_stmt := by
  intro n u h c
  unfold expectation
  rw [← sum_mul, h.2, one_mul]

def average_add_stmt : Prop :=
  ∀ {n} (u x y : Vec n),
    expectation u (fun i => x i + y i) = expectation u x + expectation u y

theorem average_add : average_add_stmt := by
  intro n u x y
  simp only [expectation, mul_add, sum_add_distrib]

def average_scale_stmt : Prop :=
  ∀ {n} (u x : Vec n) (c : ℝ),
    expectation u (fun i => c*x i) = c*expectation u x

theorem average_scale : average_scale_stmt := by
  intro n u x c
  unfold expectation
  rw [mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

def average_quotient_stmt : Prop :=
  ∀ {n} (u x : Vec n) (c : ℝ),
    expectation u (fun i => x i/c) = expectation u x/c

theorem average_quotient : average_quotient_stmt := by
  intro n u x c
  simp only [expectation, div_eq_mul_inv, sum_mul, mul_assoc]

def average_sum_stmt : Prop :=
  ∀ {n m} (u : Vec n) (x : Fin m → Vec n),
    expectation u (fun i => ∑ j, x j i) = ∑ j, expectation u (x j)

theorem average_sum : average_sum_stmt := by
  intro n m u x
  simp only [expectation, mul_sum]
  rw [sum_comm]

def average_le_stmt : Prop :=
  ∀ {n} {u : Vec n}, law u → ∀ {x y : Vec n},
    (∀ i, x i ≤ y i) → expectation u x ≤ expectation u y

theorem average_le : average_le_stmt := by
  intro n u h x y e
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (e i) (h.1 i)

def pick_large_stmt : Prop :=
  ∀ {n} {u : Vec n}, law u → ∀ (z : Vec n) {b : ℝ},
    b ≤ expectation u z → ∃ i, b ≤ z i

theorem pick_large : pick_large_stmt := by
  intro n u h z b hb
  have he : (univ : Indices n).Nonempty := by
    by_contra hn
    have e := h.2
    rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at e
    exact zero_ne_one e
  obtain ⟨i,_,hi⟩ := exists_max_image univ z he
  have e := average_le (x := z) (y := fun _ => z i) h fun j => hi j (mem_univ _)
  rw [constant_average h] at e
  exact ⟨i,hb.trans e⟩

def density_law_stmt : Prop :=
  ∀ {n} {u : Vec n}, law u → ∀ {W : Vec n}, (∀ i, 0 ≤ W i) →
    expectation u W = 1 → law (fun i => u i*W i)

theorem density_law : density_law_stmt := by
  intro n u h W hn he
  exact ⟨fun i => mul_nonneg (h.1 i) (hn i),he⟩

def density_average_stmt : Prop :=
  ∀ {n} (u W z : Vec n),
    expectation (fun i => u i*W i) z = expectation u (fun i => W i*z i)

theorem density_average : density_average_stmt := by
  intro n u W z
  simp only [expectation, mul_assoc]

def tilted_choice_stmt : Prop :=
  ∀ {n} {u : Vec n}, law u → ∀ {W : Vec n}, (∀ i, 0 ≤ W i) →
    expectation u W = 1 → ∀ (z : Vec n) {b : ℝ},
      b ≤ expectation u (fun i => W i*z i) → ∃ i, b ≤ z i

theorem tilted_choice : tilted_choice_stmt := by
  intro n u hu W hn he z b h
  rw [← density_average] at h
  exact pick_large (density_law hu hn he) z h

def quad (s z : ℝ) : ℝ := (s+z)^2/(2*s^2)

def quad_nonneg_stmt : Prop :=
  ∀ s z : ℝ, 0 ≤ quad s z

theorem quad_nonneg : quad_nonneg_stmt := by
  intro s z
  unfold quad
  exact div_nonneg (sq_nonneg _) (by positivity)

def moments (u z : Vec n) (s : ℝ) : Prop :=
  0 < s ∧ expectation u z = 0 ∧ expectation u (fun i => z i^2) = s^2 ∧
    -(s^3) ≤ expectation u (fun i => z i^3)

def quad_mass_stmt : Prop :=
  ∀ {n} {u z : Vec n}, law u → ∀ {s}, moments u z s →
    expectation u (fun i => quad s (z i)) = 1

theorem quad_mass : quad_mass_stmt := by
  intro n u z hu s h
  obtain ⟨hs,hz,hv,_⟩ := h
  have e : (fun i => (s+z i)^2) =
      (fun i => (s^2 + (2*s)*z i) + z i^2) := by
    funext i
    ring
  unfold quad
  rw [average_quotient u (fun i => (s+z i)^2), e,
    average_add u (fun i => s^2 + (2*s)*z i) (fun i => z i^2),
    average_add u (fun _ => s^2) (fun i => (2*s)*z i), constant_average hu,
    average_scale u z, hz, hv, mul_zero, add_zero, ← two_mul, div_self (by positivity)]

def quad_score_stmt : Prop :=
  ∀ {n} {u z : Vec n} {s}, moments u z s →
    expectation u (fun i => quad s (z i)*z i) =
      (2*s^3+expectation u (fun i => z i^3))/(2*s^2)

theorem quad_score : quad_score_stmt := by
  intro n u z s h
  obtain ⟨_,hz,hv,_⟩ := h
  have e : (fun i => quad s (z i)*z i) =
      (fun i => ((s^2*z i+(2*s)*z i^2)+z i^3)/(2*s^2)) := by
    funext i
    unfold quad
    rw [div_mul_eq_mul_div]
    congr 1
    ring
  rw [e, average_quotient u (fun i => (s^2*z i+(2*s)*z i^2)+z i^3),
    average_add u (fun i => s^2*z i+(2*s)*z i^2) (fun i => z i^3),
    average_add u (fun i => s^2*z i) (fun i => (2*s)*z i^2),
    average_scale u z, average_scale u (fun i => z i^2), hz, hv]
  ring

def quad_gain_stmt : Prop :=
  ∀ {n} {u z : Vec n} {s}, moments u z s →
    s/2 ≤ expectation u (fun i => quad s (z i)*z i)

theorem quad_gain : quad_gain_stmt := by
  intro n u z s h
  have hs := h.1
  rw [quad_score h, le_div_iff₀ (by positivity : 0 < 2*s^2)]
  linarith only [h.2.2.2]

def neg_third_stmt : Prop :=
  ∀ {x d : ℝ}, -d ≤ x → -(d*x^2) ≤ x^3

theorem neg_third : neg_third_stmt := by
  intro x d h
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg x)]

def bounded_moments_stmt : Prop :=
  ∀ {n} {u z : Vec n}, law u → ∀ {s : ℝ}, 0 < s →
    expectation u z = 0 → expectation u (fun i => z i^2) = s^2 →
    (∀ i, -s ≤ z i) → moments u z s

theorem bounded_moments : bounded_moments_stmt := by
  intro n u z hu s hs hz hv h
  refine ⟨hs,hz,hv,?_⟩
  have e := average_le (x := fun i => (-s)*z i^2) (y := fun i => z i^3)
    hu (fun i => by simpa only [neg_mul] using neg_third (h i))
  rw [average_scale u (fun i => z i^2), hv] at e
  linarith only [e]

def range_variance_stmt : Prop :=
  ∀ x y c : ℝ, (x-y)^2 ≤ 2*((x-c)^2+(y-c)^2)

theorem range_variance : range_variance_stmt := by
  intro x y c
  linarith only [sq_nonneg (x+y-2*c)]

def variance_pair_stmt : Prop :=
  ∀ {a} (x : Row a) (c : ℝ) (i j : Fin a),
    (x i-x j)^2 ≤ 2*∑ t, (x t-c)^2

theorem variance_pair : variance_pair_stmt := by
  intro a x c i j
  by_cases hij : i = j
  · rw [hij, sub_self, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _)
  · have h : (∑ t ∈ ({i,j} : Finset (Fin a)), (x t-c)^2) ≤ ∑ t, (x t-c)^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    rw [sum_pair hij] at h
    exact (range_variance _ _ _).trans (mul_le_mul_of_nonneg_left h (by norm_num))

def blockDensity (s : Vec m) (z : Fin m → Vec n) : Vec n :=
  fun i => ∏ j, quad (s j) (z j i)

def blockTarget (z : Fin m → Vec n) : Vec n := fun i => ∑ j, z j i

def block_mass_nonneg_stmt : Prop :=
  ∀ {m n} (s : Vec m) (z : Fin m → Vec n) i, 0 ≤ blockDensity s z i

theorem block_mass_nonneg : block_mass_nonneg_stmt := by
  intro m n s z i
  exact prod_nonneg fun _ _ => quad_nonneg _ _

/-!
For the small law on words we use only two factorization identities.
They require total degree at most twice the number of blocks plus one.
-/

def factors (u : Vec n) (s : Vec m) (z : Fin m → Vec n) : Prop :=
  expectation u (blockDensity s z) =
    (∏ j, expectation u (fun i => quad (s j) (z j i))) ∧
  ∀ j, expectation u (fun i => blockDensity s z i * z j i) =
    expectation u (fun i => quad (s j) (z j i)*z j i) *
    ∏ k ∈ univ.erase j, expectation u (fun i => quad (s k) (z k i))

def block_mass_stmt : Prop :=
  ∀ {m n} {u : Vec n} {s : Vec m} {z : Fin m → Vec n},
    law u → (∀ j, moments u (z j) (s j)) → factors u s z →
    expectation u (blockDensity s z) = 1

theorem block_mass : block_mass_stmt := by
  intro m n u s z hu hm hf
  rw [hf.1]
  exact prod_eq_one fun j _ => quad_mass hu (hm j)

def block_contribution_stmt : Prop :=
  ∀ {m n} {u : Vec n} {s : Vec m} {z : Fin m → Vec n},
    law u → (∀ j, moments u (z j) (s j)) → factors u s z →
    ∀ j, s j/2 ≤ expectation u (fun i => blockDensity s z i * z j i)

theorem block_contribution : block_contribution_stmt := by
  intro m n u s z hu hm hf j
  have e : (∏ k ∈ univ.erase j, expectation u (fun i => quad (s k) (z k i))) = 1 :=
    prod_eq_one fun k _ => quad_mass hu (hm k)
  rw [hf.2 j,e,mul_one]
  exact quad_gain (hm j)

def block_total_stmt : Prop :=
  ∀ {m n} {u : Vec n} {s : Vec m} {z : Fin m → Vec n},
    law u → (∀ j, moments u (z j) (s j)) → factors u s z →
    (∑ j, s j/2) ≤ expectation u (fun i => blockDensity s z i * blockTarget z i)

theorem block_total : block_total_stmt := by
  intro m n u s z hu hm hf
  have h := sum_le_sum (s := univ) (fun j _ => block_contribution hu hm hf j)
  rw [← average_sum u (fun j i => blockDensity s z i * z j i)] at h
  simp only [blockTarget, mul_sum]
  exact h

def block_selection_stmt : Prop :=
  ∀ {m n} {u : Vec n} {s : Vec m} {z : Fin m → Vec n},
    law u → (∀ j, moments u (z j) (s j)) → factors u s z →
    ∃ i, (∑ j, s j/2) ≤ blockTarget z i

theorem block_selection : block_selection_stmt := by
  intro m n u s z hu hm hf
  exact tilted_choice hu (block_mass_nonneg s z) (block_mass hu hm hf) (blockTarget z)
    (block_total hu hm hf)

def list_comparison_stmt : Prop :=
  ∀ {m b} {u : Vec b} {s : Vec m} {z : Fin m → Vec b},
    law u → (∀ j, moments u (z j) (s j)) → factors u s z →
    ∀ {n a} (M : Menus n a) (L : Loss n a) (C : Finset (Word n a)) (J : Indices n)
      (c : Fin b → Word n a), (∀ i, c i ∈ C) →
      (∀ i, wordTail M L J (c i) = blockTarget z i) →
      ∀ {t : ℝ}, t ≤ ∑ j, s j/2 → available M L C J t

theorem list_comparison : list_comparison_stmt := by
  intro m b u s z hu hm hf n a M L C J c hc he t ht
  obtain ⟨i,hi⟩ := block_selection hu hm hf
  exact ⟨c i,hc i,(ht.trans hi).trans_eq (he i).symm⟩

def list_average_stmt : Prop :=
  ∀ {b} {u : Vec b}, law u →
    ∀ {n a} (M : Menus n a) (L : Loss n a) (C : Finset (Word n a)) (J : Indices n)
      (c : Fin b → Word n a), (∀ i, c i ∈ C) →
      (∀ j ∈ Jᶜ, expectation u (fun i => centered M L (c i) j) = 0) →
      available M L C J 0

theorem list_average : list_average_stmt := by
  intro b u hu n a M L C J c hc he
  have h : expectation u (fun i => wordTail M L J (c i)) = 0 := by
    unfold expectation wordTail
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_eq_zero fun j hj => he j hj
  obtain ⟨i,hi⟩ := pick_large hu _ (le_of_eq h.symm)
  exact ⟨c i,hc i,hi⟩

/-! ## Failure events under a finite law on possible hidden tables -/

def strictWin (M : Menus n a) (L : Loss n a) (C : Finset (Word n a))
    (m : ℕ) (θ : Word n a) (r : Vec n) : Prop :=
  ∀ X, member M C m X → objective L (planted M θ r) < objective L X

def no_strict_win_stmt : Prop :=
  ∀ {n a m} {M : Menus n a} {L : Loss n a}, (∀ i, valid (M i) (L i)) →
    ∀ {r}, legal M r → ∀ {low : Word n a}, (∀ i, worst (M i) (L i) (low i)) →
    ∀ {J : Indices n}, J.card ≤ m → ∀ {θ t : Word n a} {u : ℝ},
    hiddenTail M L J θ r ≤ u → ∀ {C}, paid M L C J θ t low u →
      ¬ strictWin M L C m θ r

theorem no_strict_win : no_strict_win_stmt := by
  intro n a m M L h r hr low hl J hj θ t u hu C hp hs
  obtain ⟨X,hx,he⟩ := convex_query h hr hl hj hu hp
  exact (not_lt.mpr he) (hs X hx)

def bad_tail_stmt : Prop :=
  ∀ {n a m} {M : Menus n a} {L : Loss n a}, (∀ i, valid (M i) (L i)) →
    ∀ {r}, legal M r → ∀ {low : Word n a}, (∀ i, worst (M i) (L i) (low i)) →
    ∀ {J : Indices n}, J.card ≤ m → ∀ {θ : Word n a} {C u},
    available M L C J u → strictWin M L C m θ r → u < hiddenTail M L J θ r

theorem bad_tail : bad_tail_stmt := by
  intro n a m M L h r hr low hl J hj θ C u hu hs
  by_contra! he
  exact no_strict_win (t := low) (C := C) h hr hl hj he (Or.inl hu) hs

def one_of_two_stmt : Prop :=
  ∀ {n a m} {M : Menus n a} {L : Loss n a}, (∀ i, valid (M i) (L i)) →
    ∀ {r}, legal M r → ∀ {low : Word n a}, (∀ i, worst (M i) (L i) (low i)) →
    ∀ {J : Indices n}, J.card ≤ m → ∀ {C}, available M L C J 0 →
    ∀ {t : Word n a} {b : ℝ}, (∀ i ∈ J, b ≤ spread M L t low i) →
    ∀ (u : ℝ) (θ : Word n a), strictWin M L C m θ r →
      u < hiddenTail M L J θ r ∨ ((hits J θ low).card : ℝ)*b < u

theorem one_of_two : one_of_two_stmt := by
  intro n a m M L h r hr low hl J hj C hc t b hb u θ hs
  rcases lt_or_ge u (hiddenTail M L J θ r) with he|he
  · exact Or.inl he
  · right
    by_contra! hu
    exact no_strict_win (t := t) (C := C) h hr hl hj he (Or.inr ⟨hc,b,hb,hu⟩) hs

open Classical in
def flag (P : Prop) : ℝ := if P then 1 else 0

def probability (p : Vec b) (E : Fin b → Prop) : ℝ :=
  expectation p (fun i => flag (E i))

def flag_true_stmt : Prop :=
  ∀ {P : Prop}, P → flag P = 1

theorem flag_true : flag_true_stmt := by
  intro P h
  exact if_pos h

def flag_nonneg_stmt : Prop :=
  ∀ P : Prop, 0 ≤ flag P

theorem flag_nonneg : flag_nonneg_stmt := by
  intro P
  unfold flag
  split
  · exact zero_le_one
  · exact le_rfl

def flag_two_stmt : Prop :=
  ∀ {E P Q : Prop}, (E → P ∨ Q) → flag E ≤ flag P + flag Q

theorem flag_two : flag_two_stmt := by
  intro E P Q h
  by_cases he : E
  · rw [flag_true he]
    rcases h he with hp|hq
    · rw [flag_true hp]
      exact le_add_of_nonneg_right (flag_nonneg _)
    · rw [flag_true hq]
      exact le_add_of_nonneg_left (flag_nonneg _)
  · have hz : flag E = 0 := if_neg he
    rw [hz]
    exact add_nonneg (flag_nonneg _) (flag_nonneg _)

def probability_bound_stmt : Prop :=
  ∀ {b} {p : Vec b}, law p → ∀ {E P Q : Fin b → Prop},
    (∀ i, E i → P i ∨ Q i) → probability p E ≤ probability p P + probability p Q

theorem probability_bound : probability_bound_stmt := by
  intro b p hp E P Q h
  unfold probability
  rw [← average_add]
  exact average_le hp fun i => flag_two (h i)

def query_probability_stmt : Prop :=
  ∀ {n a m} {M : Menus n a} {L : Loss n a}, (∀ i, valid (M i) (L i)) →
    ∀ {r}, legal M r → ∀ {low : Word n a}, (∀ i, worst (M i) (L i) (low i)) →
    ∀ {J : Indices n}, J.card ≤ m → ∀ {C}, available M L C J 0 →
    ∀ {t : Word n a} {v : ℝ}, (∀ i ∈ J, v ≤ spread M L t low i) →
    ∀ {b} {p : Vec b}, law p → ∀ (u : ℝ) (θ : Fin b → Word n a),
      probability p (fun x => strictWin M L C m (θ x) r) ≤
      probability p (fun x => u < hiddenTail M L J (θ x) r) +
      probability p (fun x => ((hits J (θ x) low).card : ℝ)*v < u)

theorem query_probability : query_probability_stmt := by
  intro n a m M L h r hr low hl J hj C hc t v hv b p hp u θ
  exact probability_bound hp fun i => one_of_two h hr hl hj hc hv u (θ i)

/-! ## A query requiring a change on the first of two rows

The loss is the first coordinate. The single word on the list has cost
one, the hidden table has cost 7/8, and a one-row change costs 1/2.
The tail word alone misses the requested score.
-/

def demo : Menu 2 where
  choices := fun i j => if i = j then 3/4 else 1/4
  scales := {1,3/2,2}
  unit := by simp
  lower := by
    intro r h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> norm_num

def two : Menus 2 2 := fun _ => demo
def coordinate : Loss 2 2 := fun _ x => x 0
def key : Word 2 2 := fun i => i
def both (j : Fin 2) : Word 2 2 := fun _ => j
def sizes : Vec 2 := fun i => if i = 0 then 3/2 else 2
def early : Indices 2 := {0}

def legal_demo_stmt : Prop :=
  legal two sizes

theorem legal_demo : legal_demo_stmt := by
  intro i
  fin_cases i <;> norm_num [two, demo, sizes]

def convex_demo_stmt : Prop :=
  ∀ i, valid (two i) (coordinate i)

theorem convex_demo : convex_demo_stmt := by
  intro i
  refine ⟨Set.univ,⟨convex_univ,?_⟩,fun _ _ _ => Set.mem_univ _⟩
  intro x _ y _ r s _ _ _
  exact le_rfl

def center_demo_stmt : Prop :=
  base demo = fun _ => 1/2

theorem center_demo : center_demo_stmt := by
  funext i
  fin_cases i <;> norm_num [base, center, average, Fin.sum_univ_two, demo]

def scores_demo_stmt : Prop :=
  ∀ i, score (two i) (coordinate i) 0 = -(1/4) ∧ score (two i) (coordinate i) 1 = 1/4

theorem scores_demo : scores_demo_stmt := by
  intro i
  unfold two coordinate score
  rw [center_demo]
  norm_num [demo]

def mean_demo_stmt : Prop :=
  ∀ i, actionMean (two i) (coordinate i) = 0

theorem mean_demo : mean_demo_stmt := by
  intro i
  unfold actionMean average
  rw [Fin.sum_univ_two, (scores_demo i).1, (scores_demo i).2]
  norm_num

def low_demo_stmt : Prop :=
  ∀ i, worst (two i) (coordinate i) (both 0 i)

theorem low_demo : low_demo_stmt := by
  intro i j
  unfold both
  fin_cases j
  · exact le_rfl
  · change score (two i) (coordinate i) 0 ≤ score (two i) (coordinate i) 1
    rw [(scores_demo i).1, (scores_demo i).2]
    norm_num

def first_only_stmt : Prop :=
  earlyᶜ = {1} ∧ hits early key (both 0) = {0} ∧ early.card = 1

theorem first_only : first_only_stmt := by
  refine ⟨?_,?_,?_⟩
  · ext i
    fin_cases i <;> norm_num [early]
  · simp [hits, early, key, both]
  · exact card_singleton _

def tail_demo_stmt : Prop :=
  hiddenTail two coordinate early key sizes = 1/2 ∧
    wordTail two coordinate early key = 1/4

theorem tail_demo : tail_demo_stmt := by
  unfold tail_demo_stmt hiddenTail wordTail
  rw [first_only.1, sum_singleton, sum_singleton]
  unfold centered fluctuation key
  rw [mean_demo, (scores_demo 1).2]
  norm_num [sizes]

def paid_demo_stmt : Prop :=
  ¬ available two coordinate {key} early (1/2) ∧
    paid two coordinate {key} early key (both 1) (both 0) (1/2)

theorem paid_demo : paid_demo_stmt := by
  constructor
  · rintro ⟨c,hc,he⟩
    rw [mem_singleton.mp hc, tail_demo.2] at he
    norm_num at he
  · right
    refine ⟨⟨key,mem_singleton_self _,?_⟩,1/2,?_,?_⟩
    · rw [tail_demo.2]
      norm_num
    · intro i _
      unfold spread both
      rw [(scores_demo i).1,(scores_demo i).2]
      norm_num
    · rw [first_only.2.1,card_singleton]
      norm_num

def concrete_query_stmt : Prop :=
  ∃ X, member two {key} 1 X ∧
    objective coordinate X ≤ objective coordinate (planted two key sizes)

theorem concrete_query : concrete_query_stmt := by
  exact convex_query convex_demo legal_demo low_demo first_only.2.2.le
    tail_demo.1.le paid_demo.2

def sample_costs_stmt : Prop :=
  objective coordinate (plain two key) = 1 ∧
    objective coordinate (planted two key sizes) = 7/8 ∧
    objective coordinate (plain two (both 1)) = 1/2

theorem sample_costs : sample_costs_stmt := by
  unfold sample_costs_stmt objective plain planted two key coordinate atScale
  rw [center_demo]
  norm_num [stretch, both, demo, sizes, Fin.sum_univ_two]

def improved_demo_stmt : Prop :=
  member two {key} 1 (plain two (both 1)) ∧
    objective coordinate (plain two (both 1)) < objective coordinate (planted two key sizes) ∧
    objective coordinate (planted two key sizes) < objective coordinate (plain two key)

theorem improved_demo : improved_demo_stmt := by
  constructor
  · refine ⟨key,mem_singleton_self _,early,first_only.2.2.le,?_,?_⟩
    · intro i _
      exact ⟨1,1,(two i).unit,(one_scale (two i) 1).symm⟩
    · intro i hi
      have e := mem_singleton.mp (show i ∈ ({1} : Indices 2) by
        rw [← first_only.1]
        exact mem_compl.mpr hi)
      subst i
      rfl
  · rw [sample_costs.1, sample_costs.2.1, sample_costs.2.2]
    norm_num

/-! ## The scale of the optimal values in the decision process -/

def stepRatio (k : ℕ) : ℝ := 1-1/(k:ℝ)
def levelValue (k j : ℕ) : ℝ := (1+1/(2*(k:ℝ)))/(stepRatio k)^j
def clockFactor (k h : ℕ) : ℝ := (stepRatio k)^h/5

def step_bounds_stmt : Prop :=
  ∀ {k : ℕ}, 2 ≤ k → 0 < stepRatio k ∧ stepRatio k < 1

theorem step_bounds : step_bounds_stmt := by
  intro k hk
  have h : 1 < (k : ℝ) := by exact_mod_cast (show 1 < k from hk)
  have hp : 0 < (k : ℝ) := zero_lt_one.trans h
  unfold stepRatio
  constructor
  · exact sub_pos.mpr ((div_lt_iff₀ hp).mpr (by simpa only [one_mul] using h))
  · exact sub_lt_self _ (by positivity)

def ratio_update_stmt : Prop :=
  ∀ {k : ℕ}, 2 ≤ k →
    stepRatio (k+1) = stepRatio k * (1+1/(((k:ℝ)-1)*((k:ℝ)+1)))

theorem ratio_update : ratio_update_stmt := by
  intro k hk
  have h : 1 < (k : ℝ) := by exact_mod_cast (show 1 < k from hk)
  have hp := sub_pos.mpr h
  have hk' := zero_lt_one.trans h
  unfold stepRatio
  rw [Nat.cast_succ]
  field_simp
  ring

def ratio_correction_stmt : Prop :=
  ∀ {k : ℕ}, 2 ≤ k →
    1 ≤ (1+1/(((k:ℝ)-1)*((k:ℝ)+1)))^k * stepRatio (k+1)

theorem ratio_correction : ratio_correction_stmt := by
  intro k hk
  have h : 1 < (k : ℝ) := by exact_mod_cast (show 1 < k from hk)
  have hp := sub_pos.mpr h
  have hk' := zero_lt_one.trans h
  let d : ℝ := 1 / (((k:ℝ)-1)*((k:ℝ)+1))
  have hd : 0 < d := by dsimp [d]; positivity
  have hb := one_add_mul_le_pow (show (-2:ℝ) ≤ d by linarith only [hd]) k
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (step_bounds (Nat.le_succ_of_le hk)).1.le)
  unfold stepRatio
  rw [Nat.cast_succ]
  dsimp [d]
  field_simp
  linarith only [h]

def scale_monotone_stmt : Prop :=
  ∀ {k : ℕ}, 2 ≤ k → (stepRatio k)^k ≤ (stepRatio (k+1))^(k+1)

theorem scale_monotone : scale_monotone_stmt := by
  intro k hk
  have h := mul_le_mul_of_nonneg_left (ratio_correction hk)
    (pow_nonneg (step_bounds hk).1.le k)
  rw [mul_one, ← mul_assoc] at h
  rw [pow_succ]
  conv_rhs => lhs; rw [ratio_update hk, mul_pow]
  exact h

def scale_floor_stmt : Prop :=
  ∀ {k : ℕ}, 2 ≤ k → 1/4 ≤ (stepRatio k)^k

theorem scale_floor : scale_floor_stmt := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num [stepRatio]
  | succ k h ih => exact ih.trans (scale_monotone h)

def root_range_stmt : Prop :=
  ∀ {k : ℕ}, 2 ≤ k →
    1 < 1+1/(2*(k:ℝ)) ∧ 1+1/(2*(k:ℝ)) ≤ 5/4

theorem root_range : root_range_stmt := by
  intro k hk
  have hp : (2:ℝ) ≤ k := by exact_mod_cast hk
  have d : 0 < 2*(k:ℝ) := by linarith only [hp]
  have e : 1/(2*(k:ℝ)) ≤ 1/4 := (div_le_iff₀ d).mpr (by linarith only [hp])
  exact ⟨lt_add_of_pos_right _ (by positivity), by linarith only [e]⟩

def level_bounds_stmt : Prop :=
  ∀ {k j : ℕ}, 2 ≤ k → j ≤ k →
    1+1/(2*(k:ℝ)) ≤ levelValue k j ∧ levelValue k j ≤ 5

theorem level_bounds : level_bounds_stmt := by
  intro k j hk hj
  have h := step_bounds hk
  have hp := pow_pos h.1 j
  have hu := pow_le_one₀ h.1.le h.2.le (n := j)
  have hl := (scale_floor hk).trans (pow_le_pow_of_le_one h.1.le h.2.le hj)
  obtain ⟨hc,hb⟩ := root_range hk
  unfold levelValue
  constructor
  · apply (le_div_iff₀ hp).mpr
    exact mul_le_of_le_one_right (zero_le_one.trans hc.le) hu
  · exact (div_le_iff₀ hp).mpr (by linarith only [hb,hl])

def preserve_best_stmt : Prop :=
  ∀ {k : ℕ}, 2 ≤ k → ∀ j h : ℕ,
    clockFactor k (h+1) * levelValue k (j+1) = clockFactor k h * levelValue k j

theorem preserve_best : preserve_best_stmt := by
  intro k hk j h
  have hp := (step_bounds hk).1
  unfold clockFactor levelValue
  rw [pow_succ, pow_succ]
  field_simp

/-! ## A wrong choice resets the level to zero or one -/

def wrongValue (k j : ℕ) : ℝ := 1-(levelValue k j-1)/(16*(k:ℝ))
def lowResult (k : ℕ) : ℝ := stepRatio k * levelValue k 0
def highChance (k j : ℕ) : ℝ :=
  (wrongValue k j-lowResult k)/(levelValue k 0-lowResult k)

def zero_level_stmt : Prop :=
  ∀ k : ℕ, levelValue k 0 = 1+1/(2*(k:ℝ))

theorem zero_level : zero_level_stmt := by
  intro k
  simp only [levelValue, pow_zero, div_one]

def level_above_one_stmt : Prop :=
  ∀ {k j : ℕ}, 2 ≤ k → j ≤ k → 1 < levelValue k j

theorem level_above_one : level_above_one_stmt := by
  intro k j hk hj
  exact (root_range hk).1.trans_le (level_bounds hk hj).1

def low_expansion_stmt : Prop :=
  ∀ {k : ℕ}, 2 ≤ k →
    lowResult k = 1-1/(2*(k:ℝ))-1/(2*(k:ℝ)^2)

theorem low_expansion : low_expansion_stmt := by
  intro k hk
  have h : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  unfold lowResult
  rw [zero_level]
  unfold stepRatio
  field_simp
  ring

def low_bound_stmt : Prop :=
  ∀ {k : ℕ}, 2 ≤ k → 0 < lowResult k ∧ lowResult k < 1-1/(4*(k:ℝ))

theorem low_bound : low_bound_stmt := by
  intro k hk
  have h : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  constructor
  · exact mul_pos (step_bounds hk).1 (zero_lt_one.trans (level_above_one hk (Nat.zero_le _)))
  · rw [low_expansion hk]
    have hd : 1/(4*(k:ℝ)) < 1/(2*(k:ℝ)) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith only [h])
    have he : 0 < 1/(2*(k:ℝ)^2) := by positivity
    linarith only [hd,he]

def wrong_bounds_stmt : Prop :=
  ∀ {k j : ℕ}, 2 ≤ k → j ≤ k →
    1-1/(4*(k:ℝ)) ≤ wrongValue k j ∧ wrongValue k j < 1

theorem wrong_bounds : wrong_bounds_stmt := by
  intro k j hk hj
  have h : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hp : 0 < 16*(k:ℝ) := by positivity
  have hv := (level_bounds hk hj).2
  unfold wrongValue
  constructor
  · apply sub_le_sub_left
    apply (div_le_div_iff₀ hp (show 0 < 4*(k:ℝ) by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hv h.le]
  · exact sub_lt_self _ (div_pos (sub_pos.mpr (level_above_one hk hj)) hp)

def strict_interval_stmt : Prop :=
  ∀ {k j : ℕ}, 2 ≤ k → j ≤ k →
    lowResult k < wrongValue k j ∧ wrongValue k j < levelValue k 0

theorem strict_interval : strict_interval_stmt := by
  intro k j hk hj
  obtain ⟨h₁,h₂⟩ := wrong_bounds hk hj
  exact ⟨(low_bound hk).2.trans_le h₁,h₂.trans (level_above_one hk (Nat.zero_le _))⟩

def reset_probability_stmt : Prop :=
  ∀ {k j : ℕ}, 2 ≤ k → j ≤ k →
    0 < highChance k j ∧ highChance k j < 1

theorem reset_probability : reset_probability_stmt := by
  intro k j hk hj
  obtain ⟨h₁,h₂⟩ := strict_interval hk hj
  have hd := sub_pos.mpr (h₁.trans h₂)
  exact ⟨div_pos (sub_pos.mpr h₁) hd, (div_lt_one hd).mpr (sub_lt_sub_right h₂ _)⟩

def mix_result_stmt : Prop :=
  ∀ {k j : ℕ}, 2 ≤ k → j ≤ k →
    (1-highChance k j)*lowResult k + highChance k j*levelValue k 0 = wrongValue k j

theorem mix_result : mix_result_stmt := by
  intro k j hk hj
  obtain ⟨h₁,h₂⟩ := strict_interval hk hj
  have hd := sub_pos.mpr (h₁.trans h₂)
  have h : highChance k j * (levelValue k 0-lowResult k) = wrongValue k j-lowResult k :=
    div_mul_cancel₀ _ hd.ne'
  linear_combination h

def clock_next_stmt : Prop :=
  ∀ k h : ℕ, clockFactor k (h+1) = clockFactor k h * stepRatio k

theorem clock_next : clock_next_stmt := by
  intro k h
  unfold clockFactor
  rw [pow_succ]
  ring

def reset_bellman_stmt : Prop :=
  ∀ {k j : ℕ}, 2 ≤ k → j ≤ k → ∀ h : ℕ,
    (1-highChance k j)*(clockFactor k (h+1) * levelValue k 0) +
      highChance k j*(clockFactor k (h+1) * levelValue k 1) = clockFactor k h * wrongValue k j

theorem reset_bellman : reset_bellman_stmt := by
  intro k j hk hj h
  rw [preserve_best hk 0 h, clock_next]
  have hm := mix_result hk hj
  unfold lowResult at hm
  linear_combination clockFactor k h * hm

def balanced_row_stmt : Prop :=
  ∀ {k : ℕ}, 2 ≤ k → ∀ j h : ℕ,
    clockFactor k h * levelValue k j + 16*(k:ℝ)*(clockFactor k h * wrongValue k j) =
      (16*(k:ℝ)+1)*clockFactor k h

theorem balanced_row : balanced_row_stmt := by
  intro k hk j h
  have hp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  unfold wrongValue
  field_simp
  ring

/-! ## Every level lies on the same ray for a fixed best letter -/

def levelScale (k j : ℕ) : ℝ := (levelValue k j-1)/(levelValue k 0-1)

def level_scale_stmt : Prop :=
  ∀ {k j : ℕ}, 2 ≤ k → j ≤ k →
    1 ≤ levelScale k j ∧ levelScale k j ≤ 8*(k:ℝ)

theorem level_scale : level_scale_stmt := by
  intro k j hk hj
  have hp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hu := sub_pos.mpr (level_above_one hk (Nat.zero_le _))
  obtain ⟨hl,hv⟩ := level_bounds hk hj
  unfold levelScale
  constructor
  · apply (le_div_iff₀ hu).mpr
    rw [zero_level, one_mul]
    exact sub_le_sub_right hl _
  · apply (div_le_iff₀ hu).mpr
    rw [zero_level, add_sub_cancel_left]
    have eq : 8*(k:ℝ)*(1/(2*(k:ℝ))) = 4 := by field_simp; ring
    rw [eq]
    linarith only [hv]

def initial_scale_stmt : Prop :=
  ∀ {k : ℕ}, 2 ≤ k → levelScale k 0 = 1

theorem initial_scale : initial_scale_stmt := by
  intro k hk
  exact div_self (sub_pos.mpr (level_above_one hk (Nat.zero_le _))).ne'

def right_ray_stmt : Prop :=
  ∀ {k : ℕ}, 2 ≤ k → ∀ j : ℕ, ∀ x : ℝ,
    x + levelScale k j * (x * levelValue k 0-x) = x * levelValue k j

theorem right_ray : right_ray_stmt := by
  intro k hk j x
  have hu := sub_pos.mpr (level_above_one hk (Nat.zero_le _))
  have he : levelScale k j * (levelValue k 0-1) = levelValue k j-1 :=
    div_mul_cancel₀ _ hu.ne'
  linear_combination x * he

def wrong_ray_stmt : Prop :=
  ∀ {k : ℕ}, 2 ≤ k → ∀ j : ℕ, ∀ x : ℝ,
    x + levelScale k j * (x * wrongValue k 0-x) = x * wrongValue k j

theorem wrong_ray : wrong_ray_stmt := by
  intro k hk j x
  have e := right_ray hk j x
  unfold wrongValue
  linear_combination -(1/(16*(k:ℝ))) * e

def ordinary (k h j : ℕ) (letter : Fin a) : Row a :=
  fun t => if letter = t then clockFactor k h * levelValue k j
                            else clockFactor k h * wrongValue k j

def row_ray_stmt : Prop :=
  ∀ {a k : ℕ}, 2 ≤ k → ∀ h j : ℕ, ∀ letter : Fin a,
    stretch (fun _ => clockFactor k h) (ordinary k h 0 letter) (levelScale k j) =
      ordinary k h j letter

theorem row_ray : row_ray_stmt := by
  intro a k hk h j letter
  funext t
  unfold stretch ordinary
  by_cases e : letter = t
  · rw [if_pos e, if_pos e]
    exact right_ray hk j _
  · rw [if_neg e, if_neg e]
    exact wrong_ray hk j _

def clock_bounds_stmt : Prop :=
  ∀ {k : ℕ}, 2 ≤ k → ∀ h : ℕ, 0 < clockFactor k h ∧ clockFactor k h ≤ 1/5

theorem clock_bounds : clock_bounds_stmt := by
  intro k hk h
  have hr := step_bounds hk
  exact ⟨div_pos (pow_pos hr.1 h) (by norm_num),
    div_le_div_of_nonneg_right (pow_le_one₀ hr.1.le hr.2.le) (by norm_num)⟩

def strict_best_stmt : Prop :=
  ∀ {a k j : ℕ}, 2 ≤ k → j ≤ k → ∀ h : ℕ, ∀ letter t : Fin a, letter ≠ t →
    ordinary k h j letter t < clockFactor k h ∧
    clockFactor k h < ordinary k h j letter letter

theorem strict_best : strict_best_stmt := by
  intro a k j hk hj h letter t hne
  unfold ordinary
  rw [if_neg hne, if_pos rfl]
  have hm := (clock_bounds hk h).1
  exact ⟨mul_lt_of_lt_one_right hm (wrong_bounds hk hj).2,
    lt_mul_of_one_lt_right hm (level_above_one hk hj)⟩

def admissible_values_stmt : Prop :=
  ∀ {a k j : ℕ}, 2 ≤ k → j ≤ k → ∀ h : ℕ, ∀ letter t : Fin a,
    0 < ordinary k h j letter t ∧ ordinary k h j letter t ≤ 1

theorem admissible_values : admissible_values_stmt := by
  intro a k j hk hj h letter t
  have hm := clock_bounds hk h
  by_cases e : letter = t
  · unfold ordinary
    rw [if_pos e]
    have ht := mul_le_mul_of_nonneg_left (level_bounds hk hj).2 hm.1.le
    exact ⟨mul_pos hm.1 (zero_lt_one.trans (level_above_one hk hj)),
      by linarith only [hm.2,ht]⟩
  · refine ⟨?_,(strict_best hk hj h letter t e).1.le.trans (hm.2.trans (by norm_num))⟩
    unfold ordinary
    rw [if_neg e]
    exact mul_pos hm.1 ((low_bound hk).1.trans (strict_interval hk hj).1)

def initial_return_stmt : Prop :=
  ∀ {k : ℕ}, 2 ≤ k → 1/5 < clockFactor k 0 * levelValue k 0

theorem initial_return : initial_return_stmt := by
  intro k hk
  have h := level_above_one hk (Nat.zero_le _)
  unfold clockFactor
  rw [pow_zero]
  linarith only [h]

/-! ## Passing from the Bellman rows to the hypothesis comparison -/

def row_sum_stmt : Prop :=
  ∀ {a : ℕ} (t : Fin a) (x y : ℝ),
    (∑ i : Fin a, if i=t then x else y) = x+((a:ℝ)-1)*y

theorem row_sum : row_sum_stmt := by
  intro a t x y
  have he : (fun i : Fin a => if i=t then x else y) =
      (fun i : Fin a => (if i=t then x-y else 0) + y) := by
    funext i
    by_cases h : i=t <;> simp [h]
  change (∑ i : Fin a, (fun i : Fin a => if i=t then x else y) i) = _
  rw [he, sum_add_distrib, sum_ite_eq', if_pos (mem_univ t), sum_const, nsmul_eq_mul,
    card_univ, Fintype.card_fin]
  ring

def all_levels (k limit : ℕ) : Finset ℝ :=
  (range (limit+1)).image (levelScale k)

def level_legal_stmt : Prop :=
  ∀ {k limit j : ℕ}, j ≤ limit → levelScale k j ∈ all_levels k limit

theorem level_legal : level_legal_stmt := by
  intro k limit j hj
  exact mem_image.mpr ⟨j,mem_range.mpr (Nat.lt_succ_of_le hj),rfl⟩

def progressMenu {k limit : ℕ} (hk : 2 ≤ k) (hlim : limit ≤ k) (h : ℕ) :
    Menu (16*k+1) where
  choices := ordinary k h 0
  scales := all_levels k limit
  unit := by
    rw [← initial_scale hk]
    exact level_legal (Nat.zero_le _)
  lower := by
    intro r hr
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hr
    exact (level_scale hk ((Nat.le_of_lt_succ (mem_range.mp hj)).trans hlim)).1

def progress_center_stmt : Prop :=
  ∀ {k limit : ℕ} (hk : 2 ≤ k) (hlim : limit ≤ k) (h : ℕ),
    base (progressMenu hk hlim h) = fun _ => clockFactor k h

theorem progress_center : progress_center_stmt := by
  intro k limit hk hlim h
  funext t
  unfold base center average
  change (∑ i : Fin (16*k+1), if i=t then clockFactor k h * levelValue k 0
    else clockFactor k h * wrongValue k 0) / (univ : Finset (Fin (16*k+1))).card = _
  rw [row_sum,card_univ,Fintype.card_fin]
  push_cast
  rw [add_sub_cancel_right,balanced_row hk 0 h]
  exact mul_div_cancel_left₀ _ (by positivity)

def select_level_stmt : Prop :=
  ∀ {k limit : ℕ} (hk : 2 ≤ k) (hlim : limit ≤ k) (h j : ℕ) (t : Fin (16*k+1)),
    atScale (progressMenu hk hlim h) t (levelScale k j) = ordinary k h j t

theorem select_level : select_level_stmt := by
  intro k limit hk hlim h j t
  unfold atScale
  rw [progress_center]
  exact row_ray hk _ _ _

def unitCube (a : ℕ) : Set (Row a) := {x | ∀ t, 0 ≤ x t ∧ x t ≤ 1}

def cube_row_stmt : Prop :=
  ∀ {k limit : ℕ} (hk : 2 ≤ k) (hlim : limit ≤ k) (h : ℕ) (t : Fin (16*k+1)),
    ∀ r ∈ (progressMenu hk hlim h).scales,
      atScale (progressMenu hk hlim h) t r ∈ unitCube (16*k+1)

theorem cube_row : cube_row_stmt := by
  intro k limit hk hlim h t r hr
  change r ∈ all_levels k limit at hr
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hr
  rw [select_level]
  intro i
  have e := admissible_values hk ((Nat.le_of_lt_succ (mem_range.mp hj)).trans hlim) h t i
  exact ⟨e.1.le,e.2⟩

def layer {k limit : ℕ} (hk : 2 ≤ k) (hlim : limit ≤ k) (h : ℕ) :
    Menus n (16*k+1) := fun _ => progressMenu hk hlim h

def rowLevels (k : ℕ) (z : Fin n → ℕ) : Vec n := fun i => levelScale k (z i)

def actualTable (k h : ℕ) (z : Fin n → ℕ) (θ : Word n (16*k+1)) : Table n (16*k+1) :=
  fun i => ordinary k h (z i) (θ i)

def actual_planted_stmt : Prop :=
  ∀ {n k limit : ℕ} (hk : 2 ≤ k) (hlim : limit ≤ k) (h : ℕ)
    (z : Fin n → ℕ) (θ : Word n (16*k+1)),
    planted (layer hk hlim h) θ (rowLevels k z) = actualTable k h z θ

theorem actual_planted : actual_planted_stmt := by
  intro n k limit hk hlim h z θ
  funext i
  exact select_level hk hlim h (z i) (θ i)

def layer_comparison_stmt : Prop :=
  ∀ {n k limit m : ℕ} (hk : 2 ≤ k) (hlim : limit ≤ k) (h : ℕ),
    ∀ {L : Loss n (16*k+1)}, (∀ i, ConvexOn ℝ (unitCube (16*k+1)) (L i)) →
    ∀ {z : Fin n → ℕ}, (∀ i, z i ≤ limit) →
    ∀ {low : Word n (16*k+1)}, (∀ i, worst (layer hk hlim h i) (L i) (low i)) →
    ∀ {J : Indices n}, J.card ≤ m → ∀ {θ t : Word n (16*k+1)} {u : ℝ},
      hiddenTail (layer hk hlim h) L J θ (rowLevels k z) ≤ u →
    ∀ {C : Finset (Word n (16*k+1))}, paid (layer hk hlim h) L C J θ t low u →
      ∃ X, member (layer hk hlim h) C m X ∧ objective L X ≤ objective L (actualTable k h z θ)

theorem layer_comparison : layer_comparison_stmt := by
  intro n k limit m hk hlim h L hL z hz low hl J hj θ t u hu C hp
  have hv : ∀ i, valid (layer hk hlim h i) (L i) :=
    fun i => ⟨_, hL i, cube_row hk hlim h⟩
  have hr : legal (layer hk hlim h) (rowLevels k z) :=
    fun i => level_legal (hz i)
  rw [← actual_planted hk hlim]
  exact convex_query hv hr hl hj hu hp

end

end HiddenProgress

-- Public statement comparisons and dependency reports.
example : HiddenProgress.positive_count_stmt := HiddenProgress.positive_count
#print axioms HiddenProgress.positive_count
example : HiddenProgress.average_single_stmt := HiddenProgress.average_single
#print axioms HiddenProgress.average_single
example : HiddenProgress.average_insert_stmt := HiddenProgress.average_insert
#print axioms HiddenProgress.average_insert
example : HiddenProgress.center_insert_stmt := HiddenProgress.center_insert
#print axioms HiddenProgress.center_insert
example : HiddenProgress.averaging_weights_stmt := HiddenProgress.averaging_weights
#print axioms HiddenProgress.averaging_weights
example : HiddenProgress.mean_inequality_stmt := HiddenProgress.mean_inequality
#print axioms HiddenProgress.mean_inequality
example : HiddenProgress.average_sub_stmt := HiddenProgress.average_sub
#print axioms HiddenProgress.average_sub
example : HiddenProgress.average_floor_stmt := HiddenProgress.average_floor
#print axioms HiddenProgress.average_floor
example : HiddenProgress.short_row_stmt := HiddenProgress.short_row
#print axioms HiddenProgress.short_row
example : HiddenProgress.origin_row_stmt := HiddenProgress.origin_row
#print axioms HiddenProgress.origin_row
example : HiddenProgress.scale_back_stmt := HiddenProgress.scale_back
#print axioms HiddenProgress.scale_back
example : HiddenProgress.ray_gain_stmt := HiddenProgress.ray_gain
#print axioms HiddenProgress.ray_gain
example : HiddenProgress.one_scale_stmt := HiddenProgress.one_scale
#print axioms HiddenProgress.one_scale
example : HiddenProgress.base_valid_stmt := HiddenProgress.base_valid
#print axioms HiddenProgress.base_valid
example : HiddenProgress.nonpositive_mean_stmt := HiddenProgress.nonpositive_mean
#print axioms HiddenProgress.nonpositive_mean
example : HiddenProgress.hidden_score_stmt := HiddenProgress.hidden_score
#print axioms HiddenProgress.hidden_score
example : HiddenProgress.centered_score_stmt := HiddenProgress.centered_score
#print axioms HiddenProgress.centered_score
example : HiddenProgress.extreme_letters_stmt := HiddenProgress.extreme_letters
#print axioms HiddenProgress.extreme_letters
example : HiddenProgress.low_nonpos_stmt := HiddenProgress.low_nonpos
#print axioms HiddenProgress.low_nonpos
example : HiddenProgress.replacement_gain_stmt := HiddenProgress.replacement_gain
#print axioms HiddenProgress.replacement_gain
example : HiddenProgress.centered_comparison_stmt := HiddenProgress.centered_comparison
#print axioms HiddenProgress.centered_comparison
example : HiddenProgress.unchanged_comparison_stmt := HiddenProgress.unchanged_comparison
#print axioms HiddenProgress.unchanged_comparison
example : HiddenProgress.hits_subset_stmt := HiddenProgress.hits_subset
#print axioms HiddenProgress.hits_subset
example : HiddenProgress.hit_letter_stmt := HiddenProgress.hit_letter
#print axioms HiddenProgress.hit_letter
example : HiddenProgress.plain_member_stmt := HiddenProgress.plain_member
#print axioms HiddenProgress.plain_member
example : HiddenProgress.replacement_member_stmt := HiddenProgress.replacement_member
#print axioms HiddenProgress.replacement_member
example : HiddenProgress.on_complement_stmt := HiddenProgress.on_complement
#print axioms HiddenProgress.on_complement
example : HiddenProgress.saved_at_hit_stmt := HiddenProgress.saved_at_hit
#print axioms HiddenProgress.saved_at_hit
example : HiddenProgress.saved_total_stmt := HiddenProgress.saved_total
#print axioms HiddenProgress.saved_total
example : HiddenProgress.bill_nonneg_stmt := HiddenProgress.bill_nonneg
#print axioms HiddenProgress.bill_nonneg
example : HiddenProgress.bill_floor_stmt := HiddenProgress.bill_floor
#print axioms HiddenProgress.bill_floor
example : HiddenProgress.split_cost_stmt := HiddenProgress.split_cost
#print axioms HiddenProgress.split_cost
example : HiddenProgress.cost_comparison_stmt := HiddenProgress.cost_comparison
#print axioms HiddenProgress.cost_comparison
example : HiddenProgress.paid_word_stmt := HiddenProgress.paid_word
#print axioms HiddenProgress.paid_word
example : HiddenProgress.convex_query_stmt := HiddenProgress.convex_query
#print axioms HiddenProgress.convex_query
example : HiddenProgress.constant_average_stmt := HiddenProgress.constant_average
#print axioms HiddenProgress.constant_average
example : HiddenProgress.average_add_stmt := HiddenProgress.average_add
#print axioms HiddenProgress.average_add
example : HiddenProgress.average_scale_stmt := HiddenProgress.average_scale
#print axioms HiddenProgress.average_scale
example : HiddenProgress.average_quotient_stmt := HiddenProgress.average_quotient
#print axioms HiddenProgress.average_quotient
example : HiddenProgress.average_sum_stmt := HiddenProgress.average_sum
#print axioms HiddenProgress.average_sum
example : HiddenProgress.average_le_stmt := HiddenProgress.average_le
#print axioms HiddenProgress.average_le
example : HiddenProgress.pick_large_stmt := HiddenProgress.pick_large
#print axioms HiddenProgress.pick_large
example : HiddenProgress.density_law_stmt := HiddenProgress.density_law
#print axioms HiddenProgress.density_law
example : HiddenProgress.density_average_stmt := HiddenProgress.density_average
#print axioms HiddenProgress.density_average
example : HiddenProgress.tilted_choice_stmt := HiddenProgress.tilted_choice
#print axioms HiddenProgress.tilted_choice
example : HiddenProgress.quad_nonneg_stmt := HiddenProgress.quad_nonneg
#print axioms HiddenProgress.quad_nonneg
example : HiddenProgress.quad_mass_stmt := HiddenProgress.quad_mass
#print axioms HiddenProgress.quad_mass
example : HiddenProgress.quad_score_stmt := HiddenProgress.quad_score
#print axioms HiddenProgress.quad_score
example : HiddenProgress.quad_gain_stmt := HiddenProgress.quad_gain
#print axioms HiddenProgress.quad_gain
example : HiddenProgress.neg_third_stmt := HiddenProgress.neg_third
#print axioms HiddenProgress.neg_third
example : HiddenProgress.bounded_moments_stmt := HiddenProgress.bounded_moments
#print axioms HiddenProgress.bounded_moments
example : HiddenProgress.range_variance_stmt := HiddenProgress.range_variance
#print axioms HiddenProgress.range_variance
example : HiddenProgress.variance_pair_stmt := HiddenProgress.variance_pair
#print axioms HiddenProgress.variance_pair
example : HiddenProgress.block_mass_nonneg_stmt := HiddenProgress.block_mass_nonneg
#print axioms HiddenProgress.block_mass_nonneg
example : HiddenProgress.block_mass_stmt := HiddenProgress.block_mass
#print axioms HiddenProgress.block_mass
example : HiddenProgress.block_contribution_stmt := HiddenProgress.block_contribution
#print axioms HiddenProgress.block_contribution
example : HiddenProgress.block_total_stmt := HiddenProgress.block_total
#print axioms HiddenProgress.block_total
example : HiddenProgress.block_selection_stmt := HiddenProgress.block_selection
#print axioms HiddenProgress.block_selection
example : HiddenProgress.list_comparison_stmt := HiddenProgress.list_comparison
#print axioms HiddenProgress.list_comparison
example : HiddenProgress.list_average_stmt := HiddenProgress.list_average
#print axioms HiddenProgress.list_average
example : HiddenProgress.no_strict_win_stmt := HiddenProgress.no_strict_win
#print axioms HiddenProgress.no_strict_win
example : HiddenProgress.bad_tail_stmt := HiddenProgress.bad_tail
#print axioms HiddenProgress.bad_tail
example : HiddenProgress.one_of_two_stmt := HiddenProgress.one_of_two
#print axioms HiddenProgress.one_of_two
example : HiddenProgress.flag_true_stmt := HiddenProgress.flag_true
#print axioms HiddenProgress.flag_true
example : HiddenProgress.flag_nonneg_stmt := HiddenProgress.flag_nonneg
#print axioms HiddenProgress.flag_nonneg
example : HiddenProgress.flag_two_stmt := HiddenProgress.flag_two
#print axioms HiddenProgress.flag_two
example : HiddenProgress.probability_bound_stmt := HiddenProgress.probability_bound
#print axioms HiddenProgress.probability_bound
example : HiddenProgress.query_probability_stmt := HiddenProgress.query_probability
#print axioms HiddenProgress.query_probability
example : HiddenProgress.legal_demo_stmt := HiddenProgress.legal_demo
#print axioms HiddenProgress.legal_demo
example : HiddenProgress.convex_demo_stmt := HiddenProgress.convex_demo
#print axioms HiddenProgress.convex_demo
example : HiddenProgress.center_demo_stmt := HiddenProgress.center_demo
#print axioms HiddenProgress.center_demo
example : HiddenProgress.scores_demo_stmt := HiddenProgress.scores_demo
#print axioms HiddenProgress.scores_demo
example : HiddenProgress.mean_demo_stmt := HiddenProgress.mean_demo
#print axioms HiddenProgress.mean_demo
example : HiddenProgress.low_demo_stmt := HiddenProgress.low_demo
#print axioms HiddenProgress.low_demo
example : HiddenProgress.first_only_stmt := HiddenProgress.first_only
#print axioms HiddenProgress.first_only
example : HiddenProgress.tail_demo_stmt := HiddenProgress.tail_demo
#print axioms HiddenProgress.tail_demo
example : HiddenProgress.paid_demo_stmt := HiddenProgress.paid_demo
#print axioms HiddenProgress.paid_demo
example : HiddenProgress.concrete_query_stmt := HiddenProgress.concrete_query
#print axioms HiddenProgress.concrete_query
example : HiddenProgress.sample_costs_stmt := HiddenProgress.sample_costs
#print axioms HiddenProgress.sample_costs
example : HiddenProgress.improved_demo_stmt := HiddenProgress.improved_demo
#print axioms HiddenProgress.improved_demo
example : HiddenProgress.step_bounds_stmt := HiddenProgress.step_bounds
#print axioms HiddenProgress.step_bounds
example : HiddenProgress.ratio_update_stmt := HiddenProgress.ratio_update
#print axioms HiddenProgress.ratio_update
example : HiddenProgress.ratio_correction_stmt := HiddenProgress.ratio_correction
#print axioms HiddenProgress.ratio_correction
example : HiddenProgress.scale_monotone_stmt := HiddenProgress.scale_monotone
#print axioms HiddenProgress.scale_monotone
example : HiddenProgress.scale_floor_stmt := HiddenProgress.scale_floor
#print axioms HiddenProgress.scale_floor
example : HiddenProgress.root_range_stmt := HiddenProgress.root_range
#print axioms HiddenProgress.root_range
example : HiddenProgress.level_bounds_stmt := HiddenProgress.level_bounds
#print axioms HiddenProgress.level_bounds
example : HiddenProgress.preserve_best_stmt := HiddenProgress.preserve_best
#print axioms HiddenProgress.preserve_best
example : HiddenProgress.zero_level_stmt := HiddenProgress.zero_level
#print axioms HiddenProgress.zero_level
example : HiddenProgress.level_above_one_stmt := HiddenProgress.level_above_one
#print axioms HiddenProgress.level_above_one
example : HiddenProgress.low_expansion_stmt := HiddenProgress.low_expansion
#print axioms HiddenProgress.low_expansion
example : HiddenProgress.low_bound_stmt := HiddenProgress.low_bound
#print axioms HiddenProgress.low_bound
example : HiddenProgress.wrong_bounds_stmt := HiddenProgress.wrong_bounds
#print axioms HiddenProgress.wrong_bounds
example : HiddenProgress.strict_interval_stmt := HiddenProgress.strict_interval
#print axioms HiddenProgress.strict_interval
example : HiddenProgress.reset_probability_stmt := HiddenProgress.reset_probability
#print axioms HiddenProgress.reset_probability
example : HiddenProgress.mix_result_stmt := HiddenProgress.mix_result
#print axioms HiddenProgress.mix_result
example : HiddenProgress.clock_next_stmt := HiddenProgress.clock_next
#print axioms HiddenProgress.clock_next
example : HiddenProgress.reset_bellman_stmt := HiddenProgress.reset_bellman
#print axioms HiddenProgress.reset_bellman
example : HiddenProgress.balanced_row_stmt := HiddenProgress.balanced_row
#print axioms HiddenProgress.balanced_row
example : HiddenProgress.level_scale_stmt := HiddenProgress.level_scale
#print axioms HiddenProgress.level_scale
example : HiddenProgress.initial_scale_stmt := HiddenProgress.initial_scale
#print axioms HiddenProgress.initial_scale
example : HiddenProgress.right_ray_stmt := HiddenProgress.right_ray
#print axioms HiddenProgress.right_ray
example : HiddenProgress.wrong_ray_stmt := HiddenProgress.wrong_ray
#print axioms HiddenProgress.wrong_ray
example : HiddenProgress.row_ray_stmt := HiddenProgress.row_ray
#print axioms HiddenProgress.row_ray
example : HiddenProgress.clock_bounds_stmt := HiddenProgress.clock_bounds
#print axioms HiddenProgress.clock_bounds
example : HiddenProgress.strict_best_stmt := HiddenProgress.strict_best
#print axioms HiddenProgress.strict_best
example : HiddenProgress.admissible_values_stmt := HiddenProgress.admissible_values
#print axioms HiddenProgress.admissible_values
example : HiddenProgress.initial_return_stmt := HiddenProgress.initial_return
#print axioms HiddenProgress.initial_return
example : HiddenProgress.row_sum_stmt := HiddenProgress.row_sum
#print axioms HiddenProgress.row_sum
example : HiddenProgress.level_legal_stmt := HiddenProgress.level_legal
#print axioms HiddenProgress.level_legal
example : HiddenProgress.progress_center_stmt := HiddenProgress.progress_center
#print axioms HiddenProgress.progress_center
example : HiddenProgress.select_level_stmt := HiddenProgress.select_level
#print axioms HiddenProgress.select_level
example : HiddenProgress.cube_row_stmt := HiddenProgress.cube_row
#print axioms HiddenProgress.cube_row
example : HiddenProgress.actual_planted_stmt := HiddenProgress.actual_planted
#print axioms HiddenProgress.actual_planted
example : HiddenProgress.layer_comparison_stmt := HiddenProgress.layer_comparison
#print axioms HiddenProgress.layer_comparison

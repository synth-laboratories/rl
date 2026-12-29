import Mathlib.Analysis.SpecialFunctions.Pow.Real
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
# Offline queries on a pool of possible contexts

Condition on all the rows and on a random tape. Each adaptive query
orders the possible replies. The rank of the winning reply then
determines what the learner sees. Equal rows give equal ranks.
Zero is also the default for a query on an empty table.

The run on the full table has a small certificate consisting of rows
that suffice to keep the transcript unchanged. We count exactly which
single deletions can be detected and exhibit sharpness for all budgets.
The other sections study the noisy experiment and a potential argument
for predicting a fixed sign from rewards for either action.
-/

namespace PublicPool
noncomputable section
open Finset

abbrev Table (n : ℕ) := Finset (Fin n)
abbrev Plan (n : ℕ) := List ℕ → Fin n → ℕ
abbrev Vec (n : ℕ) := Fin n → ℝ

variable {n k m : ℕ}

/-! ## Replies in reverse order -/

def reply (P : Plan n) (A : Table n) (h : List ℕ) : ℕ :=
  A.sup (P h)

def transcript (P : Plan n) (A : Table n) : ℕ → List ℕ
  | 0 => []
  | q + 1 =>
    let h := transcript P A q
    reply P A h :: h

def sensitive (P : Plan n) (q : ℕ) : Table n :=
  univ.filter fun i => transcript P (univ.erase i) q ≠ transcript P univ q

def fullQuery (P : Plan n) (q : ℕ) : Fin n → ℕ :=
  P (transcript P univ q)

def exposed (P : Plan n) (q : ℕ) (i : Fin n) : Prop :=
  (univ.erase i).sup (fullQuery P q) < fullQuery P q i

def transcript_length_stmt : Prop :=
  ∀ {n} (P : Plan n) (A : Table n) q, (transcript P A q).length = q

theorem transcript_length : transcript_length_stmt := by
  intro n P A q
  induction q with
  | zero => rfl
  | succ q ih => simp only [transcript, List.length_cons, ih]

def reply_le_stmt : Prop :=
  ∀ {n} (P : Plan n) {A B : Table n}, A ⊆ B → ∀ h, reply P A h ≤ reply P B h

theorem reply_le : reply_le_stmt := by
  intro n P A B hab h
  exact Finset.sup_le fun i hi => Finset.le_sup (f := P h) (hab hi)

def reply_won_stmt : Prop :=
  ∀ {n} (P : Plan n) {A : Table n}, A.Nonempty → ∀ h,
    ∃ i ∈ A, P h i = reply P A h

theorem reply_won : reply_won_stmt := by
  intro n P A ha h
  obtain ⟨i, hi, hw⟩ := Finset.exists_max_image A (P h) ha
  exact ⟨i, hi, le_antisymm (Finset.le_sup (f := P h) hi) (Finset.sup_le hw)⟩

def survive_winner_stmt : Prop :=
  ∀ {n} (P : Plan n) {A B : Table n}, A ⊆ B → ∀ h i, i ∈ A →
    P h i = reply P B h → reply P A h = reply P B h

theorem survive_winner : survive_winner_stmt := by
  intro n P A B hab h i hi hw
  apply le_antisymm (reply_le P hab h)
  rw [← hw]
  exact Finset.le_sup (f := P h) hi

def same_step_stmt : Prop :=
  ∀ {n} (P : Plan n) (A B : Table n) q,
    transcript P A (q+1) = transcript P B (q+1) ↔
      transcript P A q = transcript P B q ∧
      reply P A (transcript P B q) = reply P B (transcript P B q)

theorem same_step : same_step_stmt := by
  intro n P A B q
  simp only [transcript, List.cons.injEq]
  constructor
  · rintro ⟨h, e⟩
    rw [e] at h
    exact ⟨e, h⟩
  · rintro ⟨e, h⟩
    rw [e]
    exact ⟨h, rfl⟩

def transcript_cover_stmt : Prop :=
  ∀ {n} (P : Plan n) (B : Table n) q,
    ∃ W : Table n, W ⊆ B ∧ W.card ≤ q ∧
      ∀ A : Table n, W ⊆ A → A ⊆ B → transcript P A q = transcript P B q

theorem transcript_cover : transcript_cover_stmt := by
  intro n P B q
  induction q with
  | zero => exact ⟨∅, empty_subset _, le_rfl, fun _ _ _ => rfl⟩
  | succ q ih =>
    obtain ⟨W, hwb, hw, he⟩ := ih
    by_cases hb : B.Nonempty
    · obtain ⟨i, hi, hiw⟩ := reply_won P hb (transcript P B q)
      refine ⟨insert i W, insert_subset hi hwb,
        (card_insert_le i W).trans (Nat.succ_le_succ hw), ?_⟩
      intro A hwa hab
      have hia : i ∈ A := hwa (mem_insert_self _ _)
      have sub : W ⊆ A := fun j hj => hwa (mem_insert_of_mem hj)
      exact (same_step P A B q).2 ⟨he A sub hab, survive_winner P hab _ i hia hiw⟩
    · refine ⟨W, hwb, hw.trans (Nat.le_succ _), ?_⟩
      intro A _ hab
      have e : A = B := Subset.antisymm hab (by
        intro i hi
        exact (hb ⟨i, hi⟩).elim)
      rw [e]

def sensitive_iff_stmt : Prop :=
  ∀ {n} (P : Plan n) q i, i ∈ sensitive P q ↔
    transcript P (univ.erase i) q ≠ transcript P univ q

theorem sensitive_iff : sensitive_iff_stmt := by
  intro n P q i
  simp only [sensitive, Finset.mem_filter, Finset.mem_univ, true_and]

def necessary_rows_stmt : Prop :=
  ∀ {n} (P : Plan n) q (W : Table n),
    (∀ A : Table n, W ⊆ A → transcript P A q = transcript P univ q) →
    sensitive P q ⊆ W

theorem necessary_rows : necessary_rows_stmt := by
  intro n P q W h i hi
  by_contra hn
  apply (sensitive_iff P q i).1 hi
  apply h
  intro j hj
  exact mem_erase.mpr ⟨fun e => hn (e ▸ hj), mem_univ j⟩

def affected_count_stmt : Prop :=
  ∀ {n} (P : Plan n) q, (sensitive P q).card ≤ q

theorem affected_count : affected_count_stmt := by
  intro n P q
  obtain ⟨W, _, hw, h⟩ := transcript_cover P univ q
  exact (card_le_card (necessary_rows P q W fun A ha => h A ha (subset_univ _))).trans hw

def chance (P : Plan n) (q : ℕ) : ℝ := (sensitive P q).card / (n : ℝ)

def uniform_deletion_stmt : Prop :=
  ∀ {n} (P : Plan n) (q : ℕ), 0 < n →
    (sensitive P q).card ≤ q ∧ chance P q ≤ (q : ℝ) / n

theorem uniform_deletion : uniform_deletion_stmt := by
  intro n P q hn
  have h := affected_count P q
  refine ⟨h, div_le_div_of_nonneg_right ?_ (by positivity)⟩
  exact_mod_cast h

/-! ## Exact detection and sharpness -/

def erase_test_stmt : Prop :=
  ∀ {n} (f : Fin n → ℕ) (i : Fin n),
    (univ.erase i).sup f ≠ univ.sup f ↔ (univ.erase i).sup f < f i

theorem erase_test : erase_test_stmt := by
  intro n f i
  constructor
  · intro h
    by_contra! hh
    apply h
    refine le_antisymm (Finset.sup_le ?_) (Finset.sup_le ?_)
    · intro j _
      exact Finset.le_sup (f := f) (mem_univ j)
    · intro j hj
      by_cases e : j = i
      · subst j
        exact hh
      · exact Finset.le_sup (f := f) (mem_erase.mpr ⟨e, hj⟩)
  · intro h
    exact ne_of_lt (lt_of_lt_of_le h (Finset.le_sup (f := f) (mem_univ i)))

def first_split_stmt : Prop :=
  ∀ {n} (P : Plan n) q i, i ∈ sensitive P (q+1) ↔
    i ∈ sensitive P q ∨ exposed P q i

theorem first_split : first_split_stmt := by
  intro n P q i
  rw [sensitive_iff, sensitive_iff, ne_eq, same_step, not_and_or]
  exact or_congr Iff.rfl (erase_test (fullQuery P q) i)

def deletion_criterion_stmt : Prop :=
  ∀ {n} (P : Plan n) q i, i ∈ sensitive P q ↔ ∃ t < q, exposed P t i

theorem deletion_criterion : deletion_criterion_stmt := by
  intro n P q i
  induction q with
  | zero => simp [sensitive_iff P 0 i, transcript]
  | succ q ih =>
    rw [first_split, ih]
    constructor
    · rintro (⟨t, ht, e⟩ | e)
      · exact ⟨t, Nat.lt_succ_of_lt ht, e⟩
      · exact ⟨q, Nat.lt_succ_self q, e⟩
    · rintro ⟨t, ht, e⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ ht) with lt|eq
      · exact .inl ⟨t, lt, e⟩
      · exact .inr (eq ▸ e)

def lost_forever_stmt : Prop :=
  ∀ {n} (P : Plan n) {k q}, k ≤ q → sensitive P k ⊆ sensitive P q

theorem lost_forever : lost_forever_stmt := by
  intro n P k q h i hi
  obtain ⟨t, ht, e⟩ := (deletion_criterion P k i).1 hi
  exact (deletion_criterion P q i).2 ⟨t, lt_of_lt_of_le ht h, e⟩

def substitution_stmt : Prop :=
  ∀ {n} (P : Plan n) q (i : Fin n),
    (∀ t < q, ∃ j : Fin n, j ≠ i ∧ fullQuery P t i ≤ fullQuery P t j) →
    i ∉ sensitive P q

theorem substitution : substitution_stmt := by
  intro n P q i h hi
  obtain ⟨t, ht, e⟩ := (deletion_criterion P q i).1 hi
  obtain ⟨j, hj, w⟩ := h t ht
  exact (not_lt.mpr (w.trans (Finset.le_sup (f := fullQuery P t)
    (mem_erase.mpr ⟨hj, mem_univ j⟩)))) e

def duplicate_row_stmt : Prop :=
  ∀ {n} (P : Plan n) (i j : Fin n), i ≠ j → (∀ h, P h i = P h j) →
    ∀ q, transcript P (univ.erase i) q = transcript P univ q

theorem duplicate_row : duplicate_row_stmt := by
  intro n P i j hij h q
  by_contra he
  have hi := (sensitive_iff P q i).2 he
  exact substitution P q i (fun t _ => ⟨j, Ne.symm hij, (h _).le⟩) hi

def inspect (n : ℕ) : Plan n :=
  fun h i => if i.val = h.length then 1 else 0

def inspect_query_stmt : Prop :=
  ∀ {n} q (i : Fin n), fullQuery (inspect n) q i = if i.val = q then 1 else 0

theorem inspect_query : inspect_query_stmt := by
  intro n q i
  unfold fullQuery inspect
  rw [transcript_length]

def inspect_target_stmt : Prop :=
  ∀ {n} (i : Fin n), exposed (inspect n) i.val i

theorem inspect_target : inspect_target_stmt := by
  intro n i
  unfold exposed
  rw [inspect_query, if_pos rfl]
  apply lt_of_le_of_lt _ Nat.zero_lt_one
  apply Finset.sup_le
  intro j hj
  have e : j.val ≠ i.val := fun x => (mem_erase.mp hj).1 (Fin.ext x)
  rw [inspect_query, if_neg e]

def sharp_below_stmt : Prop :=
  ∀ {n} {q}, q ≤ n → (sensitive (inspect n) q).card = q

theorem sharp_below : sharp_below_stmt := by
  intro n q h
  let f : Fin q → Fin n := fun i => ⟨i.val, lt_of_lt_of_le i.isLt h⟩
  have hf : Function.Injective f := fun _ _ he => Fin.ext (congrArg (@Fin.val n) he)
  have hs : univ.image f ⊆ sensitive (inspect n) q := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi
    exact (deletion_criterion _ _ _).2 ⟨(f j).val, j.isLt, inspect_target (f j)⟩
  have b := card_le_card hs
  rw [card_image_of_injective _ hf, card_fin] at b
  exact le_antisymm (affected_count _ _) b

def exact_budget_stmt : Prop :=
  ∀ n q, (sensitive (inspect n) q).card = min n q

theorem exact_budget : exact_budget_stmt := by
  intro n q
  rcases le_total q n with h|h
  · rw [min_eq_right h]
    exact sharp_below h
  · rw [min_eq_left h]
    have b := card_le_card (lost_forever (inspect n) h)
    rw [sharp_below (le_refl n)] at b
    exact le_antisymm (card_finset_fin_le _) b

def tight_example_stmt : Prop :=
  chance (inspect 5) 2 = 2/5

theorem tight_example : tight_example_stmt := by
  unfold tight_example_stmt chance
  rw [exact_budget]
  norm_num

def ceiling_stmt : Prop :=
  ∀ {n} (P : Plan n) q, chance P q ≤ chance (inspect n) q

theorem ceiling : ceiling_stmt := by
  intro n P q
  unfold chance
  rw [exact_budget]
  have h := le_min (card_finset_fin_le (sensitive P q)) (affected_count P q)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg n)

/-! ## Conditioning on a table and a tape -/

def mean (p x : Vec n) : ℝ := ∑ i, p i * x i
def Prob (p : Vec n) : Prop := (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1

def mean_add_stmt : Prop :=
  ∀ {n} (p x y : Vec n), mean p (fun i => x i + y i) = mean p x + mean p y

theorem mean_add : mean_add_stmt := by
  intro n p x y
  simp only [mean, mul_add, Finset.sum_add_distrib]

def mean_sub_stmt : Prop :=
  ∀ {n} (p x y : Vec n), mean p x - mean p y = mean p (fun i => x i - y i)

theorem mean_sub : mean_sub_stmt := by
  intro n p x y
  simp only [mean, mul_sub, Finset.sum_sub_distrib]

def mean_mono_stmt : Prop :=
  ∀ {n} {p x y : Vec n}, (∀ i, 0 ≤ p i) → (∀ i, x i ≤ y i) → mean p x ≤ mean p y

theorem mean_mono : mean_mono_stmt := by
  intro n p x y hp h
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp i)

def mean_const_stmt : Prop :=
  ∀ {n} {p : Vec n}, Prob p → ∀ r, mean p (fun _ => r) = r

theorem mean_const : mean_const_stmt := by
  intro n p hp r
  unfold mean
  rw [← Finset.sum_mul, hp.2, one_mul]

def mean_abs_stmt : Prop :=
  ∀ {n} {p : Vec n}, (∀ i, 0 ≤ p i) → ∀ x, |mean p x| ≤ mean p (fun i => |x i|)

theorem mean_abs : mean_abs_stmt := by
  intro n p hp x
  unfold mean
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul, abs_of_nonneg (hp i)]


def integral_scale_stmt : Prop :=
  ∀ {n} (p x : Vec n) (a : ℝ), mean p (fun i => a*x i) = a*mean p x

theorem integral_scale : integral_scale_stmt := by
  intro n p x a
  unfold mean
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

def mean_difference_stmt : Prop :=
  ∀ {n} (p x y : Vec n), mean p (fun i => x i-y i) = mean p x - mean p y

theorem mean_difference : mean_difference_stmt := by
  intro n p x y
  exact (mean_sub p x y).symm

def mean_positive_stmt : Prop :=
  ∀ {n} {p x : Vec n}, Prob p → (∀ i, 0 ≤ x i) → 0 ≤ mean p x

theorem mean_positive : mean_positive_stmt := by
  intro n p x h f
  exact Finset.sum_nonneg fun i _ => mul_nonneg (h.1 i) (f i)

def variance_limit_stmt : Prop :=
  ∀ {n} {p : Vec n}, Prob p → ∀ f, (mean p f)^2 ≤ mean p (fun i => (f i)^2)

theorem variance_limit : variance_limit_stmt := by
  intro n p hp f
  have h := mean_mono (x := fun i => 2 * mean p f * f i)
    (y := fun i => (f i)^2 + (mean p f)^2) hp.1
    (fun i => by nlinarith only [sq_nonneg (f i - mean p f)])
  rw [integral_scale p f, mean_add p (fun i => (f i)^2) (fun _ => (mean p f)^2),
    mean_const hp] at h
  linarith only [h]

def average_budget_stmt : Prop :=
  ∀ {n m} (P : Fin m → Plan n) (q : Fin m → ℕ) {p : Vec m}, Prob p → 0 < n →
    mean p (fun z => chance (P z) (q z)) ≤ mean p (fun z => (q z : ℝ)) / n

theorem average_budget : average_budget_stmt := by
  intro n m P q p hp hn
  have b := mean_mono (x := fun z => chance (P z) (q z))
    (y := fun z => (q z : ℝ) / n) hp.1 (fun z => (uniform_deletion (P z) (q z) hn).2)
  apply b.trans_eq
  unfold mean
  simp only [div_eq_mul_inv, Finset.sum_mul, mul_assoc]

def deletionRisk (p : Vec n) (P : Plan n) (q : ℕ) : ℝ :=
  ∑ i ∈ sensitive P q, p i

def hidden_index_stmt : Prop :=
  ∀ {n} (P : Plan n) q {p : Vec n} {b : ℝ}, 0 ≤ b → (∀ i, p i ≤ b) →
    deletionRisk p P q ≤ q*b

theorem hidden_index : hidden_index_stmt := by
  intro n P q p b hb h
  calc
    deletionRisk p P q ≤ ∑ _i ∈ sensitive P q, b := Finset.sum_le_sum fun i _ => h i
    _ = ((sensitive P q).card : ℝ)*b := by rw [sum_const, nsmul_eq_mul]
    _ ≤ q*b := mul_le_mul_of_nonneg_right (by exact_mod_cast affected_count P q) hb

def loss_shift_stmt : Prop :=
  ∀ {n} (P : Plan n) q (p : Vec n), (∀ i, 0 ≤ p i) →
    ∀ F : List ℕ → ℝ, (∀ h, 0 ≤ F h ∧ F h ≤ 1) →
    |mean p (fun i => F (transcript P (univ.erase i) q)) -
      mean p (fun _ => F (transcript P univ q))| ≤ deletionRisk p P q

theorem loss_shift : loss_shift_stmt := by
  intro n P q p hp F h
  rw [mean_sub]
  apply (mean_abs hp _).trans
  unfold mean deletionRisk sensitive
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro i _
  by_cases he : transcript P (univ.erase i) q = transcript P univ q
  · rw [if_neg (not_not.mpr he)]
    change p i * |F (transcript P (univ.erase i) q) - F (transcript P univ q)| ≤ 0
    rw [he, sub_self, abs_zero, mul_zero]
  · rw [if_pos he]
    have a := h (transcript P (univ.erase i) q)
    have b := h (transcript P univ q)
    apply mul_le_of_le_one_right (hp i)
    exact abs_le.mpr ⟨by linarith only [a.1,b.2], by linarith only [a.2,b.1]⟩

def fixed_advice_stmt : Prop :=
  ∀ {n} (P : Plan n) q {p : Vec n}, Prob p → ∀ {b : ℝ}, 0 ≤ b → (∀ i, p i ≤ b) →
    ∀ F : List ℕ → ℝ, (∀ h, 0 ≤ F h ∧ F h ≤ 1) →
    |mean p (fun i => F (transcript P (univ.erase i) q)) -
      F (transcript P univ q)| ≤ q*b

theorem fixed_advice : fixed_advice_stmt := by
  intro n P q p hp b hb h F hf
  have l := loss_shift P q p hp.1 F hf
  rw [mean_const hp] at l
  exact l.trans (hidden_index P q hb h)

def unequal_advice_stmt : Prop :=
  ∀ {n m} {p : Vec m}, Prob p → ∀ (W : Fin m → Vec n), (∀ z, Prob (W z)) →
    ∀ (P : Fin m → Plan n) (q : ℕ) (F : Fin m → List ℕ → ℝ),
    (∀ z h, 0 ≤ F z h ∧ F z h ≤ 1) → ∀ b : Vec m,
    (∀ z, 0 ≤ b z) → (∀ z i, W z i ≤ b z) →
    |mean p (fun z => mean (W z) (fun i => F z (transcript (P z) (univ.erase i) q))) -
     mean p (fun z => F z (transcript (P z) univ q))| ≤ q * mean p b

theorem unequal_advice : unequal_advice_stmt := by
  intro n m p hp W hw P q F h b hb hle
  rw [mean_sub, ← integral_scale p b]
  apply (mean_abs hp.1 _).trans
  exact mean_mono hp.1 fun z => fixed_advice (P z) q (hw z) (hb z) (hle z) (F z) (h z)

/-! ## A short prefix of noisy observations

A strategy chooses the favored bit knowing only the previous tosses.
The list is in reverse order. The density is relative to independent
fair tosses, so there is no division by a probability that could vanish.
-/

abbrev Paths := List Bool → ℝ
abbrev Bias := List Bool → Bool

def fair : ℕ → Paths → ℝ
  | 0, f => f []
  | t+1, f => fair t (fun h => (f (true :: h) + f (false :: h))/2)

def weight (d : ℝ) (b : Bias) : List Bool → ℝ
  | [] => 1
  | z :: h => weight d b h * (if z = b h then 1+d else 1-d)

def biased (d : ℝ) (b : Bias) (t : ℕ) (f : Paths) : ℝ :=
  fair t (fun h => weight d b h * f h)

def fair_const_stmt : Prop :=
  ∀ t (r : ℝ), fair t (fun _ => r) = r

theorem fair_const : fair_const_stmt := by
  intro t r
  induction t generalizing r with
  | zero => rfl
  | succ t ih =>
    rw [fair, ih]
    ring

def fair_linear_stmt : Prop :=
  ∀ t (f g : Paths) (a b : ℝ),
    fair t (fun h => a * f h + b * g h) = a * fair t f + b * fair t g

theorem fair_linear : fair_linear_stmt := by
  intro t f g a b
  induction t generalizing f g with
  | zero => rfl
  | succ t ih =>
    rw [fair, fair, fair, ← ih]
    congr 1
    funext h
    ring

def fair_scale_stmt : Prop :=
  ∀ t (a : ℝ) (f : Paths), fair t (fun h => a * f h) = a * fair t f

theorem fair_scale : fair_scale_stmt := by
  intro t a f
  simpa only [zero_mul, add_zero] using fair_linear t f f a 0

def fair_diff_stmt : Prop :=
  ∀ t (f g : Paths), fair t (fun h => f h - g h) = fair t f - fair t g

theorem fair_diff : fair_diff_stmt := by
  intro t f g
  simpa only [one_mul, neg_one_mul, sub_eq_add_neg] using fair_linear t f g 1 (-1)

def fair_mono_stmt : Prop :=
  ∀ t {f g : Paths}, (∀ h, f h ≤ g h) → fair t f ≤ fair t g

theorem fair_mono : fair_mono_stmt := by
  intro t f g h
  induction t generalizing f g with
  | zero => exact h []
  | succ t ih =>
    rw [fair, fair]
    exact ih fun l => div_le_div_of_nonneg_right (add_le_add (h _) (h _)) (by norm_num)

def weight_positive_stmt : Prop :=
  ∀ {d : ℝ}, 0 ≤ d → d ≤ 1 → ∀ b h, 0 ≤ weight d b h

theorem weight_positive : weight_positive_stmt := by
  intro d hd h1 b h
  induction h with
  | nil => exact zero_le_one
  | cons z h ih =>
    rw [weight]
    apply mul_nonneg ih
    split
    · exact add_nonneg zero_le_one hd
    · exact sub_nonneg.mpr h1

def one_toss_stmt : Prop :=
  ∀ d b h, (weight d b (true :: h) + weight d b (false :: h))/2 = weight d b h

theorem one_toss : one_toss_stmt := by
  intro d b h
  rw [weight, weight]
  cases b h <;> simp <;> ring

def toss_square_stmt : Prop :=
  ∀ d b h, (weight d b (true :: h)^2 + weight d b (false :: h)^2)/2 =
    (1+d^2) * weight d b h ^ 2

theorem toss_square : toss_square_stmt := by
  intro d b h
  rw [weight, weight]
  cases b h <;> simp <;> ring

def density_mean_stmt : Prop :=
  ∀ t d b, fair t (weight d b) = 1

theorem density_mean : density_mean_stmt := by
  intro t d b
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [fair]
    have e : (fun h => (weight d b (true::h)+weight d b (false::h))/2) = weight d b :=
      funext (one_toss d b)
    rw [e, ih]

def density_second_stmt : Prop :=
  ∀ t d b, fair t (fun h => weight d b h ^ 2) = (1+d^2)^t

theorem density_second : density_second_stmt := by
  intro t d b
  induction t with
  | zero =>
    rw [fair, weight, one_pow, pow_zero]
  | succ t ih =>
    rw [fair]
    have e : (fun h => (weight d b (true::h)^2+weight d b (false::h)^2)/2) =
        (fun h => (1+d^2)*weight d b h^2) := funext (toss_square d b)
    rw [e]
    rw [fair_scale t (1+d^2) (fun h => weight d b h ^ 2), ih, pow_succ' (1+d^2) t]

def density_variance_stmt : Prop :=
  ∀ t d b, fair t (fun h => (weight d b h - 1)^2) = (1+d^2)^t - 1

theorem density_variance : density_variance_stmt := by
  intro t d b
  let u : Paths := fun h => weight d b h ^ 2
  let v : Paths := fun h => 2 * weight d b h - 1
  have e : (fun h => (weight d b h - 1)^2) = fun h => u h - v h := by
    funext h
    dsimp [u, v]
    ring
  rw [e, fair_diff, show fair t u = (1+d^2)^t from density_second t d b]
  unfold v
  rw [fair_diff t (fun h => 2 * weight d b h) (fun _ => 1),
    fair_const, fair_scale t 2 (weight d b), density_mean]
  ring

/-! The second moment yields a numerical comparison uniform over strategies. -/

def short_power_stmt : Prop :=
  ∀ t : ℕ, ∀ {x : ℝ}, 0 ≤ x → (1+x)^t * (1 - t*x) ≤ 1

theorem short_power : short_power_stmt := by
  intro t x hx
  induction t with
  | zero => norm_num
  | succ t ih =>
    rw [Nat.cast_succ, pow_succ, mul_assoc]
    have ht : 0 ≤ (t : ℝ) := Nat.cast_nonneg t
    have step : (1+x) * (1 - ((t : ℝ)+1)*x) ≤ 1 - t*x := by
      nlinarith only [mul_nonneg (add_nonneg ht zero_le_one) (sq_nonneg x)]
    exact (mul_le_mul_of_nonneg_left step (pow_nonneg (add_nonneg zero_le_one hx) t)).trans ih

def short_variance_stmt : Prop :=
  ∀ {t : ℕ} {d : ℝ}, t*d^2 ≤ 1/64 → ∀ b,
    fair t (fun h => (weight d b h - 1)^2) ≤ 1/63

theorem short_variance : short_variance_stmt := by
  intro t d h b
  rw [density_variance]
  have hi := short_power t (sq_nonneg d)
  have h1 : (63 : ℝ)/64 ≤ 1 - t*d^2 := by linarith only [h]
  have h2 := (mul_le_mul_of_nonneg_left h1
    (pow_nonneg (add_nonneg zero_le_one (sq_nonneg d)) t)).trans hi
  linarith only [h2]

def center_loss_stmt : Prop :=
  ∀ x y : ℝ, 0 ≤ y → y ≤ 1 →
    |(x-1)*(y-1/2)| ≤ 4*(x-1)^2 + 1/64

theorem center_loss : center_loss_stmt := by
  intro x y h h1
  have hy : (y-1/2)^2 ≤ 1/4 := by nlinarith only [mul_nonneg h (sub_nonneg.mpr h1)]
  apply abs_le.mpr
  constructor
  · nlinarith only [hy, sq_nonneg (8*(x-1) + (y-1/2))]
  · nlinarith only [hy, sq_nonneg (8*(x-1) - (y-1/2))]

def fair_affine_stmt : Prop :=
  ∀ t (f : Paths) (a c : ℝ),
    fair t (fun h => a * f h + c) = a * fair t f + c

theorem fair_affine : fair_affine_stmt := by
  intro t f a c
  simpa only [one_mul, fair_const t c] using fair_linear t f (fun _ => c) a 1

def fair_signed_stmt : Prop :=
  ∀ t (f g : Paths), (∀ h, |f h| ≤ g h) → |fair t f| ≤ fair t g

theorem fair_signed : fair_signed_stmt := by
  intro t f g h
  have a := fair_mono t (f := fun l => (-1) * g l) (g := f) fun l => by
    change (-1)*g l ≤ f l
    rw [neg_one_mul]
    exact (abs_le.mp (h l)).1
  rw [fair_scale t (-1) g, neg_one_mul] at a
  exact abs_le.mpr ⟨a, fair_mono t fun l => (abs_le.mp (h l)).2⟩

def signed_shift_stmt : Prop :=
  ∀ t d b f, biased d b t f - fair t f =
    fair t (fun h => (weight d b h - 1)*(f h - 1/2))

theorem signed_shift : signed_shift_stmt := by
  intro t d b f
  let u : Paths := fun h => weight d b h * f h - f h
  let v : Paths := fun h => (1/2) * weight d b h + (-(1/2))
  have e : (fun h => (weight d b h - 1)*(f h - 1/2)) = fun h => u h - v h := by
    funext h
    dsimp [u, v]
    ring
  have hv : fair t v = 0 := by
    unfold v
    rw [fair_affine t (weight d b), density_mean]
    ring
  rw [e, fair_diff, hv, sub_zero]
  exact (fair_diff t (fun l => weight d b l * f l) f).symm

def noisy_prefix_stmt : Prop :=
  ∀ {t : ℕ} {d : ℝ}, t*d^2 ≤ 1/64 → ∀ b (f : Paths), (∀ h, 0 ≤ f h ∧ f h ≤ 1) →
    |biased d b t f - fair t f| ≤ 2/25

theorem noisy_prefix : noisy_prefix_stmt := by
  intro t d h b f hf
  rw [signed_shift]
  have p := fair_signed t (fun l => (weight d b l-1)*(f l-1/2))
    (fun l => 4*(weight d b l-1)^2+1/64)
    (fun l => center_loss _ _ (hf l).1 (hf l).2)
  rw [fair_affine t (fun l => (weight d b l-1)^2)] at p
  linarith only [p, short_variance h b]

def averaged_prefix_stmt : Prop :=
  ∀ {t : ℕ} {d : ℝ}, t*d^2 ≤ 1/64 → ∀ {n} {p : Vec n}, Prob p →
    ∀ (b : Fin n → Bias) (f : Fin n → Paths), (∀ i h, 0 ≤ f i h ∧ f i h ≤ 1) →
    mean p (fun i => fair t (f i)) ≥ 49/100 →
    41/100 ≤ mean p (fun i => biased d (b i) t (f i))

theorem averaged_prefix : averaged_prefix_stmt := by
  intro t d h n p hp b f hf hh
  have e : |mean p (fun i => biased d (b i) t (f i)) -
      mean p (fun i => fair t (f i))| ≤ 2/25 := by
    rw [mean_sub]
    apply (mean_abs hp.1 _).trans
    exact (mean_mono (y := fun _ => 2/25) hp.1
      (fun i => noisy_prefix h (b i) (f i) (hf i))).trans_eq (mean_const hp _)
  linarith only [hh, (abs_le.mp e).1]

def block_floor_stmt : Prop :=
  ∀ {d b : ℝ}, 1 ≤ b → 1/64 ≤ (b+1)*d^2 → 1/128 ≤ b*d^2

theorem block_floor : block_floor_stmt := by
  intro d b hb h
  nlinarith only [h, mul_le_mul_of_nonneg_right hb (sq_nonneg d)]

def cost_blocks_stmt : Prop :=
  ∀ {d b N T C : ℝ}, 0 < d → 0 ≤ N → 0 ≤ T → 1/128 ≤ b*d^2 →
    d * min T (N*b)/3 ≤ C → min (T*d) (N/d)/384 ≤ C

theorem cost_blocks : cost_blocks_stmt := by
  intro d b N T C hd hn ht hb h
  rcases le_total T (N*b) with h1|h1
  · rw [min_eq_left h1] at h
    linarith only [h, min_le_left (T*d) (N/d), mul_nonneg ht hd.le]
  · rw [min_eq_right h1] at h
    have w : N/d ≤ 128*d*(N*b) := by
      apply (div_le_iff₀ hd).2
      nlinarith only [mul_le_mul_of_nonneg_left hb hn]
    linarith only [h, w, min_le_right (T*d) (N/d)]

/-! ## Two actions and a common gap -/

def IsBit (x : ℝ) : Prop := x = 1 ∨ x = -1
def reward (d x a : ℝ) : ℝ := (1+d*a*x)/2
def mis (x a : ℝ) : ℝ := (1-x*a)/2
def direction (x q : ℝ) : ℝ := x*(1-2*q)

def bit_square_stmt : Prop :=
  ∀ {x}, IsBit x → x^2 = 1

theorem bit_square : bit_square_stmt := by
  intro x h
  rcases h with rfl|rfl <;> norm_num

def bit_abs_stmt : Prop :=
  ∀ {x}, IsBit x → |x| = 1

theorem bit_abs : bit_abs_stmt := by
  intro x h
  rcases h with rfl|rfl <;> norm_num

def reward_range_stmt : Prop :=
  ∀ {d x a}, (0 : ℝ) ≤ d → d ≤ 1 → IsBit x → IsBit a →
    0 ≤ reward d x a ∧ reward d x a ≤ 1

theorem reward_range : reward_range_stmt := by
  intro d x a hd h1 hx ha
  unfold reward
  rcases hx with rfl|rfl <;> rcases ha with rfl|rfl <;> constructor <;> linarith

def common_mean_stmt : Prop :=
  ∀ d x a, reward d x a + reward d x (-a) = 1

theorem common_mean : common_mean_stmt := by
  intro d x a
  unfold reward
  ring

def mistake_indicator_stmt : Prop :=
  ∀ {x a}, IsBit x → IsBit a → mis x a = if x = a then 0 else 1

theorem mistake_indicator : mistake_indicator_stmt := by
  intro x a hx ha
  rcases hx with rfl|rfl <;> rcases ha with rfl|rfl <;> norm_num [mis]

def mistake_cost_stmt : Prop :=
  ∀ d {x}, IsBit x → ∀ a, reward d x x - reward d x a = d * mis x a

theorem mistake_cost : mistake_cost_stmt := by
  intro d x hx a
  unfold reward mis
  linear_combination (d/2) * bit_square hx

def signed_update_stmt : Prop :=
  ∀ d x {a}, IsBit a → reward d x a * a + (1-reward d x a)*(-a) = d*x

theorem signed_update : signed_update_stmt := by
  intro d x a ha
  unfold reward
  linear_combination (d*x) * bit_square ha

def reward_update_stmt : Prop :=
  ∀ {n} {p : Vec n}, Prob p → ∀ (a : Vec n), (∀ i, IsBit (a i)) →
    ∀ d x, mean p (fun i => reward d x (a i)*a i +
      (1-reward d x (a i))*(-a i)) = d*x

theorem reward_update : reward_update_stmt := by
  intro n p hp a ha d x
  have e : (fun i => reward d x (a i)*a i + (1-reward d x (a i))*(-a i)) =
      fun _ => d*x := by
    funext i
    exact signed_update d x (ha i)
  rw [e, mean_const hp]

def expand_query_stmt : Prop :=
  ∀ d r {a x}, IsBit a → IsBit x →
    (reward d x a - r)^2 = (1/2-r)^2 + d^2/4 + d*(1/2-r)*a*x

theorem expand_query : expand_query_stmt := by
  intro d r a x ha hx
  unfold reward
  linear_combination (d^2*x^2/4) * bit_square ha + (d^2/4) * bit_square hx

def objective (w x : Vec n) : ℝ := ∑ i, w i * x i
def squareLoss (d : ℝ) (w y a x : Vec n) : ℝ :=
  ∑ i, w i * (reward d (x i) (a i) - y i)^2

def weighted_query_stmt : Prop :=
  ∀ {n} d (w y a x z : Vec n), (∀ i, IsBit (a i)) →
    (∀ i, IsBit (x i)) → (∀ i, IsBit (z i)) →
    squareLoss d w y a x - squareLoss d w y a z =
      objective (fun i => d*w i*(y i-1/2)*a i) z -
      objective (fun i => d*w i*(y i-1/2)*a i) x

theorem weighted_query : weighted_query_stmt := by
  intro n d w y a x z ha hx hz
  unfold squareLoss objective
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [expand_query d _ (ha i) (hx i), expand_query d _ (ha i) (hz i)]
  ring

def directAction (r : ℝ) : ℝ := if 0 ≤ r then 1 else -1

def direct_bit_stmt : Prop :=
  ∀ r, IsBit (directAction r)

theorem direct_bit : direct_bit_stmt := by
  intro r
  unfold directAction
  split
  · exact .inl rfl
  · exact .inr rfl

def direct_weight_stmt : Prop :=
  ∀ r : ℝ, |r| * directAction r = r

theorem direct_weight : direct_weight_stmt := by
  intro r
  unfold directAction
  split
  next h => rw [abs_of_nonneg h, mul_one]
  next h => rw [abs_of_neg (lt_of_not_ge h)]; ring

def implement_stmt : Prop :=
  ∀ {n} d (w x z : Vec n), (∀ i, IsBit (x i)) → (∀ i, IsBit (z i)) →
    squareLoss d (fun i => 2*|w i|) (fun _ => 1) (fun i => directAction (w i)) x -
    squareLoss d (fun i => 2*|w i|) (fun _ => 1) (fun i => directAction (w i)) z =
    d * (objective w z - objective w x)

theorem implement : implement_stmt := by
  intro n d w x z hx hz
  rw [weighted_query d _ _ _ x z (fun i => direct_bit (w i)) hx hz]
  unfold objective
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  linear_combination d * (z i - x i) * direct_weight (w i)

def same_optimum_stmt : Prop :=
  ∀ {n} {d : ℝ}, 0 < d → ∀ w x z : Vec n,
    (∀ i, IsBit (x i)) → (∀ i, IsBit (z i)) →
    (squareLoss d (fun i => 2*|w i|) (fun _ => 1) (fun i => directAction (w i)) x ≤
     squareLoss d (fun i => 2*|w i|) (fun _ => 1) (fun i => directAction (w i)) z ↔
      objective w z ≤ objective w x)

theorem same_optimum : same_optimum_stmt := by
  intro n d hd w x z hx hz
  rw [← sub_nonpos, implement d w x z hx hz]
  constructor
  · intro h
    by_contra! hlt
    exact (not_lt.mpr h) (mul_pos hd (sub_pos.mpr hlt))
  · exact fun h => mul_nonpos_of_nonneg_of_nonpos hd.le (sub_nonpos.mpr h)

/-! ## Shifting the probability of an error

A mistake probability q is tested after a unit shift in either direction.
The interval condition below follows from a comparison of densities.
-/

def Shift (p q r : ℝ) : Prop := (1-p)*q ≤ r ∧ (1-p)*r ≤ q

def shift_sum_stmt : Prop :=
  ∀ {m} (u v f : Vec m) p, (∀ i, 0 ≤ f i) → (∀ i, Shift p (u i) (v i)) →
    Shift p (mean u f) (mean v f)

theorem shift_sum : shift_sum_stmt := by
  intro m u v f p hf hs
  unfold Shift mean
  rw [Finset.mul_sum, Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro i _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hs i).1 (hf i)
  · apply Finset.sum_le_sum
    intro i _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hs i).2 (hf i)

def geometric_step_stmt : Prop :=
  ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 → ∀ (n m : ℕ), m ≤ n+1 → n ≤ m+1 →
    Shift p ((1-p)^n) ((1-p)^m)

theorem geometric_step : geometric_step_stmt := by
  intro p hp h1 n m hmn hnm
  have ha := sub_nonneg.mpr h1
  have hb := sub_le_self (1 : ℝ) hp
  unfold Shift
  rw [← pow_succ', ← pow_succ']
  exact ⟨pow_le_pow_of_le_one ha hb hmn, pow_le_pow_of_le_one ha hb hnm⟩

def geometric_masses_stmt : Prop :=
  ∀ {p c : ℝ}, 0 ≤ p → p ≤ 1 → 0 ≤ c → ∀ (n m : ℕ), m ≤ n+1 → n ≤ m+1 →
    Shift p (c*(1-p)^n) (c*(1-p)^m)

theorem geometric_masses : geometric_masses_stmt := by
  intro p c hp h1 hc n m hmn hnm
  have h := geometric_step hp h1 n m hmn hnm
  constructor
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h.1 hc
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h.2 hc

def shift_up_stmt : Prop :=
  ∀ {d p q r : ℝ}, 0 ≤ d → d ≤ 1 → 4*p ≤ d → 0 ≤ q → Shift p q r →
    2*(r-q) ≤ d*q

theorem shift_up : shift_up_stmt := by
  intro d p q r hd h1 hp hq h
  have ha : 0 < 1-p := by linarith only [hp,h1]
  apply le_of_mul_le_mul_left _ ha
  have h0 : 2*p ≤ (1-p)*d := by
    have l : 1/2 ≤ (1:ℝ)-p := by linarith only [hp,h1]
    linarith only [hp,mul_le_mul_of_nonneg_right l hd]
  linarith only [h.2, mul_le_mul_of_nonneg_right h0 hq]

def shift_down_stmt : Prop :=
  ∀ {d p q r : ℝ}, 0 ≤ d → 4*p ≤ d → 0 ≤ q → Shift p q r →
    2*(q-r) ≤ d*q

theorem shift_down : shift_down_stmt := by
  intro d p q r hd hp hq h
  have h0 : 2*p ≤ d := by linarith only [hd,hp]
  linarith only [h.1, mul_le_mul_of_nonneg_right h0 hq]

def sign_stability_stmt : Prop :=
  ∀ {d p q r x : ℝ}, 0 ≤ d → d ≤ 1 → 4*p ≤ d → 0 ≤ q → Shift p q r → IsBit x →
    |direction x r - direction x q| ≤ d*q

theorem sign_stability : sign_stability_stmt := by
  intro d p q r x hd h1 hp hq h hx
  have e : direction x r - direction x q = x*(2*(q-r)) := by unfold direction; ring
  rw [e, abs_mul, bit_abs hx, one_mul]
  exact abs_le.mpr ⟨by linarith only [shift_up hd h1 hp hq h], shift_down hd hp hq h⟩

def error_mean_stmt : Prop :=
  ∀ {n} {p : Vec n}, Prob p → ∀ {x}, IsBit x → ∀ a : Vec n,
    mean p a = direction x (mean p (fun i => mis x (a i)))

theorem error_mean : error_mean_stmt := by
  intro n p hp x hx a
  have he : (fun i => mis x (a i)) =
      fun i => (1/2 : ℝ) * ((1:ℝ) - x * a i) := by
    funext i
    unfold mis
    ring
  unfold direction
  rw [he, integral_scale p (fun i => 1-x*a i),
    mean_difference p (fun _ => 1) (fun i => x * a i), mean_const hp, integral_scale p a x]
  linear_combination -(mean p a) * bit_square hx

def leader_support_stmt : Prop :=
  ∀ {n k} (f a : Fin n → Vec k) (before after : Fin n → Fin k) (p : Vec n) y,
    (∀ i, 0 ≤ p i) → (∀ i j, f i j ≤ f i (before i)) →
    mean p (fun i => f i (after i) + y*a i (after i)) -
      mean p (fun i => f i (before i)) ≤ y * mean p (fun i => a i (after i))

theorem leader_support : leader_support_stmt := by
  intro n k f a before after p y hp h
  rw [mean_add p (fun i => f i (after i)) (fun i => y * a i (after i)),
    integral_scale p (fun i => a i (after i)) y]
  have l : mean p (fun i => f i (after i)) ≤ mean p (fun i => f i (before i)) :=
    mean_mono hp fun i => h i (after i)
  linarith only [l]

def terminal_leader_stmt : Prop :=
  ∀ {n k} (f z : Fin n → Vec k) (p : Vec n) (w : Fin n → Fin k),
    Prob p → (∀ i j, f i j + z i j ≤ f i (w i) + z i (w i)) →
    ∀ j, mean p (fun i => z i j) = 0 →
      mean p (fun i => f i j) ≤ mean p (fun i => f i (w i) + z i (w i))

theorem terminal_leader : terminal_leader_stmt := by
  intro n k f z p w hp h j hj
  have b := mean_mono (x := fun i => f i j + z i j)
    (y := fun i => f i (w i) + z i (w i)) hp.1 (fun i => h i j)
  rw [mean_add p (fun i => f i j) (fun i => z i j), hj, add_zero] at b
  exact b

/-! ## Local potential comparison

Let R be the cumulative score of the target minus the potential.
The next value can depend on the signed update Y. Its expected
increment pays for the regret at the current history.
-/

def path_gain_stmt : Prop :=
  ∀ {x y q r d R S : ℝ}, IsBit y → |direction x r - direction x q| ≤ d*q →
    y*(x-direction x r) ≤ S-R → (2*x*q)*y - d*q ≤ S-R

theorem path_gain : path_gain_stmt := by
  intro x y q r d R S hy hs h
  have hm : y * (direction x r - direction x q) ≤ d*q := by
    apply (le_abs_self _).trans
    rw [abs_mul, bit_abs hy, one_mul]
    exact hs
  have e : (2*x*q)*y = y*(x-direction x r) + y*(direction x r - direction x q) := by
    unfold direction
    ring
  linarith only [e, h, hm]

def target_moment_stmt : Prop :=
  ∀ {x : ℝ}, IsBit x → ∀ q d : ℝ, (2*x*q)*(d*x) = 2*(d*q)

theorem target_moment : target_moment_stmt := by
  intro x hx q d
  linear_combination (2*d*q) * bit_square hx

def local_gain_stmt : Prop :=
  ∀ {m} {w : Vec m}, Prob w → ∀ {x d p q R : ℝ}, IsBit x →
    0 ≤ d → d ≤ 1 → 4*p ≤ d → 0 ≤ q →
    ∀ y r S : Vec m, (∀ j, IsBit (y j)) → mean w y = d*x →
      (∀ j, Shift p q (r j)) → (∀ j, y j * (x-direction x (r j)) ≤ S j-R) →
      d*q ≤ mean w S - R

theorem local_gain : local_gain_stmt := by
  intro m w hw x d p q R hx hd h1 hp hq y r S hy hm hs h
  have u := mean_mono (x := fun j => (2*x*q)*y j-d*q) (y := fun j => S j-R) hw.1
    (fun j => path_gain (hy j) (sign_stability hd h1 hp hq (hs j) hx) (h j))
  rw [mean_difference w (fun j => (2*x*q)*y j) (fun _ => d*q),
    integral_scale w y (2*x*q), mean_const hw, hm, target_moment hx,
    mean_difference w S (fun _ => R), mean_const hw] at u
  linarith only [u]

structure Stage (n m : ℕ) where
  law : Vec n
  toss : Fin n → Vec m
  nextNode : Fin n → Fin m → Fin n
  truth : Vec n
  gap : Vec n
  wrong : Vec n
  signal : Fin n → Vec m
  afterWrong : Fin n → Vec m
  residual : Vec n

def transition (a : Stage n m) (i j : Fin n) : ℝ :=
  mean (a.toss i) (fun k => if a.nextNode i k = j then 1 else 0)

def Flows (a b : Stage n m) : Prop :=
  ∀ j, b.law j = mean a.law (fun i => transition a i j)

def Fits (p : ℝ) (a b : Stage n m) : Prop :=
  Prob a.law ∧ Flows a b ∧ ∀ i,
    Prob (a.toss i) ∧ IsBit (a.truth i) ∧
    0 ≤ a.gap i ∧ a.gap i ≤ 1 ∧ 4*p ≤ a.gap i ∧
    0 ≤ a.wrong i ∧ a.wrong i ≤ 1 ∧
    (∀ j, IsBit (a.signal i j)) ∧
    mean (a.toss i) (a.signal i) = a.gap i * a.truth i ∧
    (∀ j, Shift p (a.wrong i) (a.afterWrong i j)) ∧
    (∀ j, a.signal i j * (a.truth i-direction (a.truth i) (a.afterWrong i j)) ≤
      b.residual (a.nextNode i j) - a.residual i)

def expectCost (a : Stage n m) : ℝ :=
  mean a.law (fun i => a.gap i * a.wrong i)

def expectResidual (a : Stage n m) : ℝ := mean a.law a.residual

def deposit_stmt : Prop :=
  ∀ {n m} (w : Vec m) (f : Fin m → Fin n) (v : Vec n),
    mean (fun j => mean w (fun k => if f k = j then 1 else 0)) v =
      mean w (fun k => v (f k))

theorem deposit : deposit_stmt := by
  intro n m w f v
  unfold mean
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (f i)]
  · rw [if_pos rfl, mul_one]
  · intro j _ hj
    rw [if_neg (Ne.symm hj), mul_zero, zero_mul]
  · intro he
    exact (he (mem_univ _)).elim

def mixture_stmt : Prop :=
  ∀ {n m} (u : Vec n) (w : Fin n → Vec m) (v : Vec m),
    mean (fun j => mean u (fun i => w i j)) v = mean u (fun i => mean (w i) v)

theorem mixture : mixture_stmt := by
  intro n m u w v
  unfold mean
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_assoc _ _ _

def flow_identity_stmt : Prop :=
  ∀ {n m} {a b : Stage n m}, Flows a b → ∀ v : Vec n,
    mean b.law v = mean a.law (fun i => mean (a.toss i) (fun j => v (a.nextNode i j)))

theorem flow_identity : flow_identity_stmt := by
  intro n m a b h v
  have e : b.law = fun j => mean a.law (fun i => transition a i j) := funext h
  rw [e, mixture a.law (transition a)]
  have he : ∀ i, mean (transition a i) v = mean (a.toss i) (fun j => v (a.nextNode i j)) :=
    fun i => deposit (a.toss i) (a.nextNode i) v
  simp only [he]

def one_period_stmt : Prop :=
  ∀ {n m p} {a b : Stage n m}, Fits p a b →
    expectCost a ≤ expectResidual b - expectResidual a

theorem one_period : one_period_stmt := by
  intro n m p a b h
  unfold expectCost expectResidual
  rw [flow_identity h.2.1, mean_sub]
  apply mean_mono h.1.1
  intro i
  obtain ⟨hw,hx,hd,h1,hp,hq,_,hy,hm,hs,hb⟩ := h.2.2 i
  exact local_gain hw hx hd h1 hp hq (a.signal i) (a.afterWrong i)
    (fun j => b.residual (a.nextNode i j)) hy hm hs hb

def many_periods_stmt : Prop :=
  ∀ {n m} (a : ℕ → Stage n m) T p, (∀ t < T, Fits p (a t) (a (t+1))) →
    ∑ t ∈ range T, expectCost (a t) ≤ expectResidual (a T) - expectResidual (a 0)

theorem many_periods : many_periods_stmt := by
  intro n m a T p hf
  induction T with
  | zero => rw [range_zero, sum_empty, sub_self]
  | succ T ih =>
    rw [sum_range_succ]
    have h := ih fun t ht => hf t (Nat.lt_succ_of_lt ht)
    have b := one_period (hf T (Nat.lt_succ_self T))
    linarith only [h,b]

def regret_budget_stmt : Prop :=
  ∀ {n m} (a : ℕ → Stage n m) T p, (∀ t < T, Fits p (a t) (a (t+1))) →
    Prob (a T).law → (∀ i, (a T).residual i ≤ 0) → ∀ W : ℝ,
      -expectResidual (a 0) ≤ W → ∑ t ∈ range T, expectCost (a t) ≤ W

theorem regret_budget : regret_budget_stmt := by
  intro n m a T p hf hT ht W hW
  have u : expectResidual (a T) ≤ 0 :=
    (mean_mono (x := (a T).residual) (y := fun _ => 0) hT.1 ht).trans_eq (mean_const hT 0)
  linarith only [u,hW,many_periods a T p hf]

/-! ## A nonzero one-round instance -/

def unitLaw : Vec 1 := fun _ => 1

def unit_experiment_stmt : Prop :=
  Prob unitLaw ∧ ∀ f : Vec 1, mean unitLaw f = f 0

theorem unit_experiment : unit_experiment_stmt := by
  constructor
  · constructor
    · exact fun _ => zero_le_one
    · simp [unitLaw]
  · intro f
    simp [mean, unitLaw]

def single (u : ℝ) : Stage 1 1 where
  law := unitLaw
  toss := fun _ => unitLaw
  nextNode := fun _ _ => 0
  truth := fun _ => 1
  gap := fun _ => 1
  wrong := fun _ => 1/2
  signal := fun _ _ => 1
  afterWrong := fun _ _ => 1/2
  residual := fun _ => u

def example_flow_stmt : Prop :=
  ∀ r s, Flows (single r) (single s)

theorem example_flow : example_flow_stmt := by
  intro r s j
  fin_cases j
  norm_num [single, transition, mean, unitLaw]

def example_fits_stmt : Prop :=
  Fits (1/4) (single (-1)) (single 0)

theorem example_fits : example_fits_stmt := by
  refine ⟨unit_experiment.1, example_flow _ _, ?_⟩
  intro i
  refine ⟨unit_experiment.1, ?_⟩
  norm_num [single, IsBit, Shift, direction, mean, unitLaw]

def example_cost_stmt : Prop :=
  0 < expectCost (single (-1)) ∧
    expectCost (single (-1)) ≤ expectResidual (single 0) - expectResidual (single (-1))

theorem example_cost : example_cost_stmt := by
  refine ⟨?_, one_period example_fits⟩
  norm_num [expectCost, single, unitLaw, mean]

/-! ## Different unordered pairs at different contexts -/

def pairMean (b d x a : ℝ) : ℝ := b+(d/2)*a*x

def pair_square_stmt : Prop :=
  ∀ b d {x a}, IsBit x → IsBit a →
    pairMean b d x a ^ 2 = b^2 + d^2/4 + b*d*a*x

theorem pair_square : pair_square_stmt := by
  intro b d x a hx ha
  unfold pairMean
  linear_combination (d^2*x^2/4) * bit_square ha + (d^2/4) * bit_square hx

def pair_query_stmt : Prop :=
  ∀ {b d : ℝ}, 0 < b → 0 < d → ∀ {x z}, IsBit x → IsBit z → ∀ w : ℝ,
    |w|/(b*d) * (pairMean b d x (-directAction w)^2 - pairMean b d z (-directAction w)^2)
      = w * (z-x)

theorem pair_query : pair_query_stmt := by
  intro b d hb hd x z hx hz w
  have ha : IsBit (-directAction w) := by
    rcases direct_bit w with h|h <;> rw [h] <;> norm_num [IsBit]
  rw [pair_square _ _ hx ha, pair_square _ _ hz ha]
  field_simp
  linear_combination (4*b*d*(z-x)) * direct_weight w

def pair_gap_stmt : Prop :=
  ∀ b d {x a}, IsBit x → IsBit a →
    pairMean b d x x - pairMean b d x a = if a = x then 0 else d

theorem pair_gap : pair_gap_stmt := by
  intro b d x a hx ha
  rcases hx with rfl|rfl <;> rcases ha with rfl|rfl <;> norm_num [pairMean]

def rare (b : ℝ) : ℝ := min b (1-b)
def jumps (b r : ℝ) : ℝ := r*(1-b)+(1-r)*b

def lazy_mean_stmt : Prop :=
  ∀ b d x {a}, IsBit a →
    pairMean b d x a * (1-b) * a + (1-pairMean b d x a)*b*(-a) = (d/2)*x

theorem lazy_mean : lazy_mean_stmt := by
  intro b d x a ha
  unfold pairMean
  linear_combination (d*x/2) * bit_square ha

def lazy_jumps_stmt : Prop :=
  ∀ {b r : ℝ}, 0 ≤ b → b ≤ 1 → 0 ≤ r → r ≤ 1 →
    |r-b| ≤ rare b → jumps b r ≤ 3 * rare b

theorem lazy_jumps : lazy_jumps_stmt := by
  intro b r hb h1 hr hr1 h
  unfold rare at *
  unfold jumps
  rcases le_total b (1-b) with h0|h0
  · rw [min_eq_left h0] at h ⊢
    nlinarith only [(abs_le.mp h).2, mul_nonneg hb hr]
  · rw [min_eq_right h0] at h ⊢
    nlinarith only [(abs_le.mp h).1, mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hr1)]

def lazy_probability_stmt : Prop :=
  ∀ {b d x a : ℝ}, 0 ≤ d → d/2 ≤ rare b → IsBit x → IsBit a →
    0 ≤ pairMean b d x a ∧ pairMean b d x a ≤ 1 ∧
    jumps b (pairMean b d x a) ≤ 3*rare b

theorem lazy_probability : lazy_probability_stmt := by
  intro b d x a hd h hx ha
  have u := le_trans h (min_le_left b (1-b))
  have v := le_trans h (min_le_right b (1-b))
  have hr : |pairMean b d x a - b| ≤ d/2 := by
    unfold pairMean
    rw [add_sub_cancel_left, abs_mul, abs_mul, bit_abs hx, bit_abs ha, mul_one, mul_one,
      abs_of_nonneg (by linarith only [hd] : 0 ≤ d/2)]
  have e := abs_le.mp hr
  have l : 0 ≤ pairMean b d x a := by linarith only [u,e.1]
  have g : pairMean b d x a ≤ 1 := by linarith only [v,e.2]
  exact ⟨l,g,lazy_jumps (by linarith only [hd,u]) (by linarith only [hd,v])
    l g (hr.trans h)⟩

/-! A zero update requires no stability charge. -/

def movement_stmt : Prop :=
  ∀ {p q r x y : ℝ}, 0 ≤ p → 4*p ≤ 1 → 0 ≤ q → Shift p q r → IsBit x →
    y * (direction x r - direction x q) ≤ (4*p*q)*|y|

theorem movement : movement_stmt := by
  intro p q r x y hp h1 hq hs hx
  have h := sign_stability (by positivity : 0 ≤ 4*p) h1 le_rfl hq hs hx
  apply (le_abs_self _).trans
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg y)

def lazy_step_stmt : Prop :=
  ∀ {p q r x y R S : ℝ}, 0 ≤ p → 4*p ≤ 1 → 0 ≤ q → Shift p q r → IsBit x →
    y*(x-direction x r) ≤ S-R →
    (2*x*q)*y - (4*p*q)*|y| ≤ S-R

theorem lazy_step : lazy_step_stmt := by
  intro p q r x y R S hp h1 hq hs hx h
  have e : (2*x*q)*y = y*(x-direction x r) + y*(direction x r-direction x q) := by
    unfold direction
    ring
  linarith only [e,h,movement (y := y) hp h1 hq hs hx]

def rare_choice_stmt : Prop :=
  ∀ {v d : ℝ}, 0 < v → 0 ≤ d → d ≤ 2*v →
    0 ≤ d/(32*v) ∧ 4*(d/(32*v)) ≤ 1 ∧ 12*(d/(32*v))*v ≤ d/2

theorem rare_choice : rare_choice_stmt := by
  intro v d hv hd h
  refine ⟨by positivity, ?_, ?_⟩
  · rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 32*v)]
    linarith only [h,hv]
  · have e : 12*(d/(32*v))*v = 3*d/8 := by field_simp; ring
    rw [e]
    linarith only [hd]

def rare_gain_stmt : Prop :=
  ∀ {m} {w : Vec m}, Prob w → ∀ {x d p q R v : ℝ}, IsBit x →
    0 ≤ p → 4*p ≤ 1 → 12*p*v ≤ d/2 → 0 ≤ q →
    ∀ y r S : Vec m, mean w y = (d/2)*x → mean w (fun j => |y j|) ≤ 3*v →
      (∀ j, Shift p q (r j)) → (∀ j, y j * (x-direction x (r j)) ≤ S j-R) →
      d*q/2 ≤ mean w S - R

theorem rare_gain : rare_gain_stmt := by
  intro m w hw x d p q R v hx hp h1 h2 hq y r S hm hv hs h
  have u := mean_mono (x := fun j => (2*x*q)*y j-(4*p*q)*|y j|)
    (y := fun j => S j-R) hw.1 (fun j => lazy_step hp h1 hq (hs j) hx (h j))
  rw [mean_difference w (fun j => (2*x*q)*y j) (fun j => (4*p*q)*|y j|),
    integral_scale w y (2*x*q), integral_scale w (fun j => |y j|) (4*p*q),
    hm, target_moment hx, mean_difference w S (fun _ => R), mean_const hw] at u
  have a := mul_le_mul_of_nonneg_left hv (show 0 ≤ 4*p*q by positivity)
  have c := mul_le_mul_of_nonneg_right h2 hq
  linarith only [u,a,c]

def binary_second_stmt : Prop :=
  ∀ {b : ℝ}, 0 < b → b < 1 → ∀ r : ℝ,
    b * (r/b)^2 + (1-b)*((1-r)/(1-b))^2 = 1 + (r-b)^2 / (b*(1-b))

theorem binary_second : binary_second_stmt := by
  intro b hb h r
  have h1 : 0 < 1-b := sub_pos.mpr h
  field_simp
  ring

def rare_product_stmt : Prop :=
  ∀ {b : ℝ}, 0 ≤ b → b ≤ 1 → rare b ≤ 2*b*(1-b)

theorem rare_product : rare_product_stmt := by
  intro b hb h1
  unfold rare
  rcases le_total b (1-b) with h|h
  · rw [min_eq_left h]
    nlinarith only [mul_le_mul_of_nonneg_left h hb]
  · rw [min_eq_right h]
    nlinarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr h1)]

def noise_unit_stmt : Prop :=
  ∀ {d b r : ℝ}, 0 < b → b < 1 → |r-b| ≤ d/2 →
    b * (r/b)^2 + (1-b)*((1-r)/(1-b))^2 ≤ 1 + d^2/(2*rare b)

theorem noise_unit : noise_unit_stmt := by
  intro d b r hb h hr
  have hv : 0 < rare b := lt_min hb (sub_pos.mpr h)
  have h1 : 0 < 1-b := sub_pos.mpr h
  rw [binary_second hb h]
  refine add_le_add le_rfl ?_
  have e : (r-b)^2 ≤ (d/2)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr (abs_le.mp hr).2)
      (sub_nonneg.mpr (abs_le.mp hr).1)]
  apply (div_le_div_of_nonneg_right e (by positivity : 0 ≤ b*(1-b))).trans
  rw [div_le_div_iff₀ (by positivity : 0 < b*(1-b)) (by positivity : 0 < 2*rare b)]
  linarith only [mul_le_mul_of_nonneg_left (rare_product hb.le h.le) (sq_nonneg d)]

def active_length_stmt : Prop :=
  ∀ {v d B : ℝ}, 0 < d → 1 ≤ B → v ≤ 64 * (B+1) * d^2 → v/d/128 ≤ B*d

theorem active_length : active_length_stmt := by
  intro v d B hd hb h
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 128), div_le_iff₀ hd]
  linarith only [h, mul_le_mul_of_nonneg_right hb (sq_nonneg d)]

/-! ## A threshold for an arbitrary finite gap profile

The upper comparison pays for a set of active contexts, and pays at
most T times the greatest excluded gap elsewhere. The lower bound
can use any superlevel set, including all ties at its threshold.
-/

def level (d : Vec n) (r : ℝ) : Table n := univ.filter fun i => r ≤ d i
def above (d : Vec n) (r : ℝ) : Table n := univ.filter fun i => r < d i

def Increases (W : Table n → ℝ) : Prop := ∀ A B, A ⊆ B → W A ≤ W B

def Admissible (d : Vec n) (T : ℝ) (W : Table n → ℝ) (M : ℝ) : Prop :=
  ∀ i, min (T * d i) (W (level d (d i))) ≤ M

def excluded_charge_stmt : Prop :=
  ∀ {n} (d : Vec n) {T : ℝ}, 0 < T → ∀ M i, i ∉ above d (M/T) → T*d i ≤ M

theorem excluded_charge : excluded_charge_stmt := by
  intro n d T hT M i hi
  have h : d i ≤ M/T := le_of_not_gt fun he => hi (mem_filter.mpr ⟨mem_univ i, he⟩)
  rw [mul_comm]
  exact (le_div_iff₀ hT).1 h

def active_charge_stmt : Prop :=
  ∀ {n} (d : Vec n) {T : ℝ}, 0 < T → ∀ {W : Table n → ℝ}, W ∅ = 0 →
    ∀ {M : ℝ}, 0 ≤ M → Admissible d T W M → W (above d (M/T)) ≤ M

theorem active_charge : active_charge_stmt := by
  intro n d T hT W he M hm h
  by_cases ha : (above d (M/T)).Nonempty
  · obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image _ d ha
    have hi' : M/T < d i := (mem_filter.mp hi).2
    have eq : above d (M/T) = level d (d i) := by
      ext j
      constructor
      · intro hj
        exact mem_filter.mpr ⟨mem_univ j, hmin j hj⟩
      · intro hj
        exact mem_filter.mpr ⟨mem_univ j, hi'.trans_le (mem_filter.mp hj).2⟩
    rw [eq]
    have h1 : M < T*d i := by rw [mul_comm]; exact (div_lt_iff₀ hT).1 hi'
    exact (min_le_iff.mp (h i)).resolve_left (not_le.mpr h1)
  · rw [Finset.not_nonempty_iff_eq_empty.mp ha, he]
    exact hm

def lower_comparison_stmt : Prop :=
  ∀ {n} (d : Vec n) {T : ℝ}, 0 ≤ T → ∀ {W : Table n → ℝ}, Increases W →
    ∀ (A : Table n) (M : ℝ), W A ≤ M → (∀ i, i ∉ A → T*d i ≤ M) →
    Admissible d T W M

theorem lower_comparison : lower_comparison_stmt := by
  intro n d T ht W hw A M hA h i
  rcases le_or_gt (T*d i) M with b|b
  · exact (min_le_left _ _).trans b
  · have sub : level d (d i) ⊆ A := by
      intro j hj
      by_contra he
      have e := mul_le_mul_of_nonneg_left (mem_filter.mp hj).2 ht
      exact (not_le.mpr b) (e.trans (h j he))
    exact (min_le_right _ _).trans ((hw _ A sub).trans hA)

def cutoff_exact_stmt : Prop :=
  ∀ {n} (d : Vec n) {T : ℝ}, 0 < T → ∀ {W : Table n → ℝ}, W ∅ = 0 → Increases W →
    ∀ {M : ℝ}, 0 ≤ M → (Admissible d T W M ↔
      ∃ A : Table n, W A ≤ M ∧ ∀ i, i ∉ A → T*d i ≤ M)

theorem cutoff_exact : cutoff_exact_stmt := by
  intro n d T ht W he hw M hm
  constructor
  · intro h
    exact ⟨above d (M/T), active_charge d ht he hm h, excluded_charge d ht M⟩
  · rintro ⟨A,hA,h⟩
    exact lower_comparison d ht.le hw A M hA h

def width (w : Vec n) (A : Table n) (u : Vec n) : ℝ := ∑ i ∈ A, w i * u i
def Feasible (G : ℝ) (u : Vec n) : Prop :=
  (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧ (∑ i, u i^2) ≤ G

def width_mono_stmt : Prop :=
  ∀ {n} {G} {w u : Vec n}, (∀ i, 0 ≤ w i) → Feasible G u →
    Increases (fun A => width w A u)

theorem width_mono : width_mono_stmt := by
  intro n G w u hw hu A B hs
  exact Finset.sum_le_sum_of_subset_of_nonneg hs fun i _ _ => mul_nonneg (hw i) (hu.1 i).1

def width_limit_stmt : Prop :=
  ∀ {n} {G} (w : Vec n) (A : Table n) {u : Vec n}, Feasible G u →
    (width w A u)^2 ≤ (∑ i ∈ A, (w i)^2) * G

theorem width_limit : width_limit_stmt := by
  intro n G w A u h
  have b : (∑ i ∈ A, (u i)^2) ≤ G :=
    (Finset.sum_le_sum_of_subset_of_nonneg (s := A) (t := univ) (subset_univ _)
      (fun i _ _ => sq_nonneg (u i))).trans h.2
  exact (Finset.sum_mul_sq_le_sq_mul_sq A w u).trans
    (mul_le_mul_of_nonneg_left b (Finset.sum_nonneg fun i _ => sq_nonneg (w i)))

def cap_witness_stmt : Prop :=
  ∀ {c w z : ℝ}, 0 ≤ c → 0 ≤ w → 0 ≤ z → z ≤ 1 →
    2*c*w*(z-min 1 (c*w)) ≤ z^2-(min 1 (c*w))^2

theorem cap_witness : cap_witness_stmt := by
  intro c w z _ _ _ hz
  rcases le_total 1 (c*w) with h|h
  · rw [min_eq_left h]
    nlinarith only [sq_nonneg (z-1), mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hz)]
  · rw [min_eq_right h]
    nlinarith only [sq_nonneg (z-c*w)]

def clipped_optimum_stmt : Prop :=
  ∀ {n} {G c : ℝ}, 0 < c → ∀ (w u : Vec n), (∀ i, 0 ≤ w i) →
    (∀ i, u i = min 1 (c*w i)) → (∑ i, (u i)^2) = G →
    ∀ z : Vec n, Feasible G z → width w univ z ≤ width w univ u

theorem clipped_optimum : clipped_optimum_stmt := by
  intro n G c hc w u hw hu he z hz
  have b : (∑ i, 2*c*(w i*z i-w i*u i)) ≤ ∑ i, ((z i)^2-(u i)^2) := by
    apply Finset.sum_le_sum
    intro i _
    rw [hu i]
    linarith only [cap_witness hc.le (hw i) (hz.1 i).1 (hz.1 i).2]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, he] at b
  unfold width
  by_contra! h
  have p := mul_pos (show 0 < 2*c by positivity) (sub_pos.mpr h)
  linarith only [p,b,hz.2]

/-! ## Stop when the missing row wins

On the full run, q is the time at which the comparison rule would
finish. For each omission, count the requests through the first
changed reply, including that request. A request with index t, counted
from zero, is charged if the prefix of length t is still intact.
-/

def charged (P : Plan n) (i : Fin n) (t : ℕ) : ℝ :=
  if i ∈ sensitive P t then 0 else 1

def requests (P : Plan n) (i : Fin n) (q : ℕ) : ℝ :=
  ∑ t ∈ range q, charged P i t

def meanRequests (P : Plan n) (q : ℕ) : ℝ :=
  (∑ i, requests P i q) / n

def charged_iff_stmt : Prop :=
  ∀ {n} (P : Plan n) i t, charged P i t = 1 ↔
    transcript P (univ.erase i) t = transcript P univ t

theorem charged_iff : charged_iff_stmt := by
  intro n P i t
  unfold charged
  by_cases h : i ∈ sensitive P t
  · rw [if_pos h]
    exact iff_of_false zero_ne_one ((sensitive_iff P t i).mp h)
  · rw [if_neg h]
    exact iff_of_true rfl (Classical.byContradiction fun e => h ((sensitive_iff P t i).mpr e))

def charge_decreases_stmt : Prop :=
  ∀ {n} (P : Plan n) i {t q}, t ≤ q → charged P i q ≤ charged P i t

theorem charge_decreases : charge_decreases_stmt := by
  intro n P i t q ht
  unfold charged
  by_cases e : i ∈ sensitive P t
  · rw [if_pos e, if_pos (lost_forever P ht e)]
  · rw [if_neg e]
    split
    · exact zero_le_one
    · exact le_refl _

def full_cost_stmt : Prop :=
  ∀ {n} (P : Plan n) i q, i ∉ sensitive P q → requests P i q = q

theorem full_cost : full_cost_stmt := by
  intro n P i q h
  have hw : ∀ t ∈ range q, charged P i t = 1 := by
    intro t ht
    have hs := lost_forever P (mem_range.mp ht).le
    exact if_neg (fun he => h (hs he))
  unfold requests
  rw [Finset.sum_congr rfl hw, sum_const, card_range, nsmul_eq_mul, mul_one]

def win_cost_stmt : Prop :=
  ∀ {n} (P : Plan n) i {t q}, t < q → i ∉ sensitive P t → exposed P t i →
    requests P i q = (t : ℝ)+1

theorem win_cost : win_cost_stmt := by
  intro n P i t q ht hn he
  have hw := (first_split P t i).2 (Or.inr he)
  have e : requests P i q = requests P i (t+1) := by
    symm
    apply Finset.sum_subset (range_mono ht)
    intro k _ hk
    have h1 : t+1 ≤ k := le_of_not_gt (fun h => hk (mem_range.mpr h))
    exact if_pos (lost_forever P h1 hw)
  rw [e, requests, sum_range_succ]
  rw [show ∑ k ∈ range t, charged P i k = t from full_cost P i t hn]
  rw [charged, if_neg hn]

def charge_total_stmt : Prop :=
  ∀ {n} (P : Plan n) t, (∑ i, charged P i t) = (n : ℝ) - (sensitive P t).card

theorem charge_total : charge_total_stmt := by
  intro n P t
  have e : ∀ i, charged P i t = 1 - (if i ∈ sensitive P t then (1:ℝ) else 0) := by
    intro i
    unfold charged
    split <;> norm_num
  simp only [e, Finset.sum_sub_distrib]
  rw [← Finset.sum_filter]
  have he : univ.filter (fun i => i ∈ sensitive P t) = sensitive P t := by
    ext i
    simp
  rw [he, sum_const, sum_const, card_fin, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one]

def requests_total_stmt : Prop :=
  ∀ {n} (P : Plan n) q, (∑ i, requests P i q) =
    ∑ t ∈ range q, ((n : ℝ) - (sensitive P t).card)

theorem requests_total : requests_total_stmt := by
  intro n P q
  unfold requests
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => charge_total P t

def triangle_total_stmt : Prop :=
  ∀ r : ℕ, ∀ n : ℝ, 2 * (∑ i ∈ range r, (n - i)) = r * (2*n+1-r)

theorem triangle_total : triangle_total_stmt := by
  intro r n
  induction r with
  | zero => norm_num
  | succ r ih =>
    rw [sum_range_succ, mul_add, ih, Nat.cast_succ]
    ring

def min_requests_stmt : Prop :=
  ∀ {n} (P : Plan n) q,
    ((sensitive P q).card : ℝ) * (2*(n:ℝ)+1-(sensitive P q).card)
      ≤ 2 * ∑ i, requests P i q

theorem min_requests : min_requests_stmt := by
  intro n P q
  rw [← triangle_total, requests_total]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have h : (∑ t ∈ range (sensitive P q).card, ((n:ℝ)-t)) ≤
      ∑ t ∈ range (sensitive P q).card, ((n:ℝ)-(sensitive P t).card) := by
    apply Finset.sum_le_sum
    intro t _
    exact sub_le_sub_left (by exact_mod_cast affected_count P t) _
  apply h.trans
  apply Finset.sum_le_sum_of_subset_of_nonneg (range_mono (affected_count P q))
  intro t _ _
  exact sub_nonneg.mpr (by exact_mod_cast card_finset_fin_le (sensitive P t))

def stopped_budget_stmt : Prop :=
  ∀ {n} (P : Plan n) q, ((n:ℝ)+1) * chance P q ≤ 2 * meanRequests P q

theorem stopped_budget : stopped_budget_stmt := by
  intro n P q
  let s : ℝ := (sensitive P q).card
  have h : s ≤ (n:ℝ) := by dsimp [s]; exact_mod_cast card_finset_fin_le (sensitive P q)
  have e : 0 ≤ s := Nat.cast_nonneg _
  have l : ((n:ℝ)+1) * s ≤ s * (2*(n:ℝ)+1-s) := by
    linarith only [mul_nonneg e (sub_nonneg.mpr h)]
  unfold chance meanRequests
  rw [← mul_div_assoc, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (l.trans (min_requests P q)) (Nat.cast_nonneg n)

def query_budget_stmt : Prop :=
  ∀ {n} (P : Plan n) (q : ℕ), 0 < n →
    (sensitive P q).card ≤ q ∧ chance P q ≤ (q : ℝ)/n ∧
    ((n:ℝ)+1) * chance P q ≤ 2 * meanRequests P q

theorem query_budget : query_budget_stmt := by
  intro n P q h
  exact ⟨(uniform_deletion P q h).1, (uniform_deletion P q h).2, stopped_budget P q⟩

/-! ## Total cost over several levels

The stopping rule, comparison rows and side information can vary
between levels. On each realization the full run fixes the plan
and the deadline. Average without assuming independence across
the levels. The linking condition on expected visits expresses the
fact that each original query ends with at most one failed test.
-/

def hits (u : Vec m) (P : Fin m → Plan n) (q : Fin m → ℕ) : ℝ :=
  mean u (fun i => chance (P i) (q i))

def visits (u : Vec m) (P : Fin m → Plan n) (q : Fin m → ℕ) : ℝ :=
  mean u (fun i => meanRequests (P i) (q i))

def stopped_mixture_stmt : Prop :=
  ∀ {n m} {u : Vec m}, Prob u → ∀ P : Fin m → Plan n, ∀ q,
    ((n:ℝ)+1)*hits u P q ≤ 2*visits u P q

theorem stopped_mixture : stopped_mixture_stmt := by
  intro n m u hu P q
  unfold hits visits
  rw [← integral_scale, ← integral_scale]
  exact mean_mono hu.1 fun i => stopped_budget (P i) (q i)

def level_sums_stmt : Prop :=
  ∀ {M m k : ℕ} (u : Fin k → Vec m), (∀ i, Prob (u i)) →
    ∀ (P : Fin k → Fin m → Plan (M+1)) (q : Fin k → Fin m → ℕ),
    ((M:ℝ)+2) * (∑ i, hits (u i) (P i) (q i)) ≤
      2 * ∑ i, visits (u i) (P i) (q i)

theorem level_sums : level_sums_stmt := by
  intro M m k u h P q
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have e := stopped_mixture (h i) (P i) (q i)
  rw [Nat.cast_succ, add_assoc, show (1:ℝ)+1 = 2 by norm_num] at e
  exact e

def exposure_bill_stmt : Prop :=
  ∀ {M m k : ℕ}, 0 < M → ∀ u : Fin k → Vec m, (∀ i, Prob (u i)) →
    ∀ (P : Fin k → Fin m → Plan (M+1)) (q : Fin k → Fin m → ℕ) (Q : ℝ),
    (∑ i, visits (u i) (P i) (q i)) ≤ Q + (∑ i, hits (u i) (P i) (q i)) →
    (∑ i, hits (u i) (P i) (q i))/2 ≤ Q/M

theorem exposure_bill : exposure_bill_stmt := by
  intro M m k hm u h P q Q hq
  rw [le_div_iff₀ (by exact_mod_cast hm : 0 < (M : ℝ))]
  linarith only [level_sums u h P q, hq]

def zero_queries_stmt : Prop :=
  ∀ {n} (P : Plan n), sensitive P 0 = ∅ ∧ meanRequests P 0 = 0

theorem zero_queries : zero_queries_stmt := by
  intro n P
  constructor
  · exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (affected_count P 0))
  · simp [meanRequests, requests]

def stopped_tight_stmt : Prop :=
  ∀ n : ℕ, ((n:ℝ)+1) * chance (inspect n) n = 2 * meanRequests (inspect n) n

theorem stopped_tight : stopped_tight_stmt := by
  intro n
  have e : (∑ i, requests (inspect n) i n) = ∑ t ∈ range n, ((n:ℝ)-t) := by
    rw [requests_total]
    apply Finset.sum_congr rfl
    intro t ht
    rw [sharp_below (mem_range.mp ht).le]
  unfold chance meanRequests
  rw [sharp_below (le_refl n), e, ← mul_div_assoc, ← mul_div_assoc, triangle_total]
  ring

def contamination_stmt : Prop :=
  ∀ {m} {p : Vec m}, Prob p → ∀ {l r : Vec m} {B : ℝ} (bad : Fin m → ℝ),
    (∀ i, l i ≤ r i + B*bad i) → mean p l ≤ mean p r + B*mean p bad

theorem contamination : contamination_stmt := by
  intro m p hp l r B bad h
  have e := mean_mono (x := l) (y := fun i => r i + B*bad i) hp.1 h
  rw [mean_add p r (fun i => B*bad i), integral_scale p bad B] at e
  exact e

def chain_regret_stmt : Prop :=
  ∀ {M m k : ℕ}, 0 < M → ∀ u : Fin k → Vec m, (∀ i, Prob (u i)) →
    ∀ (P : Fin k → Fin m → Plan (M+1)) (q : Fin k → Fin m → ℕ)
      (Q T proxy genuine conditioned alpha : ℝ),
    (∑ i, visits (u i) (P i) (q i)) ≤ Q + (∑ i, hits (u i) (P i) (q i)) →
    (T - ∑ i, hits (u i) (P i) (q i))/2 ≤ proxy →
    proxy ≤ genuine + alpha/8 → genuine ≤ conditioned + alpha/8 → 0 ≤ alpha →
      T/2-Q/M-alpha ≤ conditioned

theorem chain_regret : chain_regret_stmt := by
  intro M m k hm u h P q Q T proxy genuine conditioned alpha hq hp hg hc ha
  linarith only [exposure_bill hm u h P q Q hq, hp, hg, hc, ha]

end

end PublicPool

-- Public statement comparisons and dependency reports.
example : PublicPool.transcript_length_stmt := PublicPool.transcript_length
#print axioms PublicPool.transcript_length
example : PublicPool.reply_le_stmt := PublicPool.reply_le
#print axioms PublicPool.reply_le
example : PublicPool.reply_won_stmt := PublicPool.reply_won
#print axioms PublicPool.reply_won
example : PublicPool.survive_winner_stmt := PublicPool.survive_winner
#print axioms PublicPool.survive_winner
example : PublicPool.same_step_stmt := PublicPool.same_step
#print axioms PublicPool.same_step
example : PublicPool.transcript_cover_stmt := PublicPool.transcript_cover
#print axioms PublicPool.transcript_cover
example : PublicPool.sensitive_iff_stmt := PublicPool.sensitive_iff
#print axioms PublicPool.sensitive_iff
example : PublicPool.necessary_rows_stmt := PublicPool.necessary_rows
#print axioms PublicPool.necessary_rows
example : PublicPool.affected_count_stmt := PublicPool.affected_count
#print axioms PublicPool.affected_count
example : PublicPool.uniform_deletion_stmt := PublicPool.uniform_deletion
#print axioms PublicPool.uniform_deletion
example : PublicPool.erase_test_stmt := PublicPool.erase_test
#print axioms PublicPool.erase_test
example : PublicPool.first_split_stmt := PublicPool.first_split
#print axioms PublicPool.first_split
example : PublicPool.deletion_criterion_stmt := PublicPool.deletion_criterion
#print axioms PublicPool.deletion_criterion
example : PublicPool.lost_forever_stmt := PublicPool.lost_forever
#print axioms PublicPool.lost_forever
example : PublicPool.substitution_stmt := PublicPool.substitution
#print axioms PublicPool.substitution
example : PublicPool.duplicate_row_stmt := PublicPool.duplicate_row
#print axioms PublicPool.duplicate_row
example : PublicPool.inspect_query_stmt := PublicPool.inspect_query
#print axioms PublicPool.inspect_query
example : PublicPool.inspect_target_stmt := PublicPool.inspect_target
#print axioms PublicPool.inspect_target
example : PublicPool.sharp_below_stmt := PublicPool.sharp_below
#print axioms PublicPool.sharp_below
example : PublicPool.exact_budget_stmt := PublicPool.exact_budget
#print axioms PublicPool.exact_budget
example : PublicPool.tight_example_stmt := PublicPool.tight_example
#print axioms PublicPool.tight_example
example : PublicPool.ceiling_stmt := PublicPool.ceiling
#print axioms PublicPool.ceiling
example : PublicPool.mean_add_stmt := PublicPool.mean_add
#print axioms PublicPool.mean_add
example : PublicPool.mean_sub_stmt := PublicPool.mean_sub
#print axioms PublicPool.mean_sub
example : PublicPool.mean_mono_stmt := PublicPool.mean_mono
#print axioms PublicPool.mean_mono
example : PublicPool.mean_const_stmt := PublicPool.mean_const
#print axioms PublicPool.mean_const
example : PublicPool.mean_abs_stmt := PublicPool.mean_abs
#print axioms PublicPool.mean_abs
example : PublicPool.integral_scale_stmt := PublicPool.integral_scale
#print axioms PublicPool.integral_scale
example : PublicPool.mean_difference_stmt := PublicPool.mean_difference
#print axioms PublicPool.mean_difference
example : PublicPool.mean_positive_stmt := PublicPool.mean_positive
#print axioms PublicPool.mean_positive
example : PublicPool.variance_limit_stmt := PublicPool.variance_limit
#print axioms PublicPool.variance_limit
example : PublicPool.average_budget_stmt := PublicPool.average_budget
#print axioms PublicPool.average_budget
example : PublicPool.hidden_index_stmt := PublicPool.hidden_index
#print axioms PublicPool.hidden_index
example : PublicPool.loss_shift_stmt := PublicPool.loss_shift
#print axioms PublicPool.loss_shift
example : PublicPool.fixed_advice_stmt := PublicPool.fixed_advice
#print axioms PublicPool.fixed_advice
example : PublicPool.unequal_advice_stmt := PublicPool.unequal_advice
#print axioms PublicPool.unequal_advice
example : PublicPool.fair_const_stmt := PublicPool.fair_const
#print axioms PublicPool.fair_const
example : PublicPool.fair_linear_stmt := PublicPool.fair_linear
#print axioms PublicPool.fair_linear
example : PublicPool.fair_scale_stmt := PublicPool.fair_scale
#print axioms PublicPool.fair_scale
example : PublicPool.fair_diff_stmt := PublicPool.fair_diff
#print axioms PublicPool.fair_diff
example : PublicPool.fair_mono_stmt := PublicPool.fair_mono
#print axioms PublicPool.fair_mono
example : PublicPool.weight_positive_stmt := PublicPool.weight_positive
#print axioms PublicPool.weight_positive
example : PublicPool.one_toss_stmt := PublicPool.one_toss
#print axioms PublicPool.one_toss
example : PublicPool.toss_square_stmt := PublicPool.toss_square
#print axioms PublicPool.toss_square
example : PublicPool.density_mean_stmt := PublicPool.density_mean
#print axioms PublicPool.density_mean
example : PublicPool.density_second_stmt := PublicPool.density_second
#print axioms PublicPool.density_second
example : PublicPool.density_variance_stmt := PublicPool.density_variance
#print axioms PublicPool.density_variance
example : PublicPool.short_power_stmt := PublicPool.short_power
#print axioms PublicPool.short_power
example : PublicPool.short_variance_stmt := PublicPool.short_variance
#print axioms PublicPool.short_variance
example : PublicPool.center_loss_stmt := PublicPool.center_loss
#print axioms PublicPool.center_loss
example : PublicPool.fair_affine_stmt := PublicPool.fair_affine
#print axioms PublicPool.fair_affine
example : PublicPool.fair_signed_stmt := PublicPool.fair_signed
#print axioms PublicPool.fair_signed
example : PublicPool.signed_shift_stmt := PublicPool.signed_shift
#print axioms PublicPool.signed_shift
example : PublicPool.noisy_prefix_stmt := PublicPool.noisy_prefix
#print axioms PublicPool.noisy_prefix
example : PublicPool.averaged_prefix_stmt := PublicPool.averaged_prefix
#print axioms PublicPool.averaged_prefix
example : PublicPool.block_floor_stmt := PublicPool.block_floor
#print axioms PublicPool.block_floor
example : PublicPool.cost_blocks_stmt := PublicPool.cost_blocks
#print axioms PublicPool.cost_blocks
example : PublicPool.bit_square_stmt := PublicPool.bit_square
#print axioms PublicPool.bit_square
example : PublicPool.bit_abs_stmt := PublicPool.bit_abs
#print axioms PublicPool.bit_abs
example : PublicPool.reward_range_stmt := PublicPool.reward_range
#print axioms PublicPool.reward_range
example : PublicPool.common_mean_stmt := PublicPool.common_mean
#print axioms PublicPool.common_mean
example : PublicPool.mistake_indicator_stmt := PublicPool.mistake_indicator
#print axioms PublicPool.mistake_indicator
example : PublicPool.mistake_cost_stmt := PublicPool.mistake_cost
#print axioms PublicPool.mistake_cost
example : PublicPool.signed_update_stmt := PublicPool.signed_update
#print axioms PublicPool.signed_update
example : PublicPool.reward_update_stmt := PublicPool.reward_update
#print axioms PublicPool.reward_update
example : PublicPool.expand_query_stmt := PublicPool.expand_query
#print axioms PublicPool.expand_query
example : PublicPool.weighted_query_stmt := PublicPool.weighted_query
#print axioms PublicPool.weighted_query
example : PublicPool.direct_bit_stmt := PublicPool.direct_bit
#print axioms PublicPool.direct_bit
example : PublicPool.direct_weight_stmt := PublicPool.direct_weight
#print axioms PublicPool.direct_weight
example : PublicPool.implement_stmt := PublicPool.implement
#print axioms PublicPool.implement
example : PublicPool.same_optimum_stmt := PublicPool.same_optimum
#print axioms PublicPool.same_optimum
example : PublicPool.shift_sum_stmt := PublicPool.shift_sum
#print axioms PublicPool.shift_sum
example : PublicPool.geometric_step_stmt := PublicPool.geometric_step
#print axioms PublicPool.geometric_step
example : PublicPool.geometric_masses_stmt := PublicPool.geometric_masses
#print axioms PublicPool.geometric_masses
example : PublicPool.shift_up_stmt := PublicPool.shift_up
#print axioms PublicPool.shift_up
example : PublicPool.shift_down_stmt := PublicPool.shift_down
#print axioms PublicPool.shift_down
example : PublicPool.sign_stability_stmt := PublicPool.sign_stability
#print axioms PublicPool.sign_stability
example : PublicPool.error_mean_stmt := PublicPool.error_mean
#print axioms PublicPool.error_mean
example : PublicPool.leader_support_stmt := PublicPool.leader_support
#print axioms PublicPool.leader_support
example : PublicPool.terminal_leader_stmt := PublicPool.terminal_leader
#print axioms PublicPool.terminal_leader
example : PublicPool.path_gain_stmt := PublicPool.path_gain
#print axioms PublicPool.path_gain
example : PublicPool.target_moment_stmt := PublicPool.target_moment
#print axioms PublicPool.target_moment
example : PublicPool.local_gain_stmt := PublicPool.local_gain
#print axioms PublicPool.local_gain
example : PublicPool.deposit_stmt := PublicPool.deposit
#print axioms PublicPool.deposit
example : PublicPool.mixture_stmt := PublicPool.mixture
#print axioms PublicPool.mixture
example : PublicPool.flow_identity_stmt := PublicPool.flow_identity
#print axioms PublicPool.flow_identity
example : PublicPool.one_period_stmt := PublicPool.one_period
#print axioms PublicPool.one_period
example : PublicPool.many_periods_stmt := PublicPool.many_periods
#print axioms PublicPool.many_periods
example : PublicPool.regret_budget_stmt := PublicPool.regret_budget
#print axioms PublicPool.regret_budget
example : PublicPool.unit_experiment_stmt := PublicPool.unit_experiment
#print axioms PublicPool.unit_experiment
example : PublicPool.example_flow_stmt := PublicPool.example_flow
#print axioms PublicPool.example_flow
example : PublicPool.example_fits_stmt := PublicPool.example_fits
#print axioms PublicPool.example_fits
example : PublicPool.example_cost_stmt := PublicPool.example_cost
#print axioms PublicPool.example_cost
example : PublicPool.pair_square_stmt := PublicPool.pair_square
#print axioms PublicPool.pair_square
example : PublicPool.pair_query_stmt := PublicPool.pair_query
#print axioms PublicPool.pair_query
example : PublicPool.pair_gap_stmt := PublicPool.pair_gap
#print axioms PublicPool.pair_gap
example : PublicPool.lazy_mean_stmt := PublicPool.lazy_mean
#print axioms PublicPool.lazy_mean
example : PublicPool.lazy_jumps_stmt := PublicPool.lazy_jumps
#print axioms PublicPool.lazy_jumps
example : PublicPool.lazy_probability_stmt := PublicPool.lazy_probability
#print axioms PublicPool.lazy_probability
example : PublicPool.movement_stmt := PublicPool.movement
#print axioms PublicPool.movement
example : PublicPool.lazy_step_stmt := PublicPool.lazy_step
#print axioms PublicPool.lazy_step
example : PublicPool.rare_choice_stmt := PublicPool.rare_choice
#print axioms PublicPool.rare_choice
example : PublicPool.rare_gain_stmt := PublicPool.rare_gain
#print axioms PublicPool.rare_gain
example : PublicPool.binary_second_stmt := PublicPool.binary_second
#print axioms PublicPool.binary_second
example : PublicPool.rare_product_stmt := PublicPool.rare_product
#print axioms PublicPool.rare_product
example : PublicPool.noise_unit_stmt := PublicPool.noise_unit
#print axioms PublicPool.noise_unit
example : PublicPool.active_length_stmt := PublicPool.active_length
#print axioms PublicPool.active_length
example : PublicPool.excluded_charge_stmt := PublicPool.excluded_charge
#print axioms PublicPool.excluded_charge
example : PublicPool.active_charge_stmt := PublicPool.active_charge
#print axioms PublicPool.active_charge
example : PublicPool.lower_comparison_stmt := PublicPool.lower_comparison
#print axioms PublicPool.lower_comparison
example : PublicPool.cutoff_exact_stmt := PublicPool.cutoff_exact
#print axioms PublicPool.cutoff_exact
example : PublicPool.width_mono_stmt := PublicPool.width_mono
#print axioms PublicPool.width_mono
example : PublicPool.width_limit_stmt := PublicPool.width_limit
#print axioms PublicPool.width_limit
example : PublicPool.cap_witness_stmt := PublicPool.cap_witness
#print axioms PublicPool.cap_witness
example : PublicPool.clipped_optimum_stmt := PublicPool.clipped_optimum
#print axioms PublicPool.clipped_optimum
example : PublicPool.charged_iff_stmt := PublicPool.charged_iff
#print axioms PublicPool.charged_iff
example : PublicPool.charge_decreases_stmt := PublicPool.charge_decreases
#print axioms PublicPool.charge_decreases
example : PublicPool.full_cost_stmt := PublicPool.full_cost
#print axioms PublicPool.full_cost
example : PublicPool.win_cost_stmt := PublicPool.win_cost
#print axioms PublicPool.win_cost
example : PublicPool.charge_total_stmt := PublicPool.charge_total
#print axioms PublicPool.charge_total
example : PublicPool.requests_total_stmt := PublicPool.requests_total
#print axioms PublicPool.requests_total
example : PublicPool.triangle_total_stmt := PublicPool.triangle_total
#print axioms PublicPool.triangle_total
example : PublicPool.min_requests_stmt := PublicPool.min_requests
#print axioms PublicPool.min_requests
example : PublicPool.stopped_budget_stmt := PublicPool.stopped_budget
#print axioms PublicPool.stopped_budget
example : PublicPool.query_budget_stmt := PublicPool.query_budget
#print axioms PublicPool.query_budget
example : PublicPool.stopped_mixture_stmt := PublicPool.stopped_mixture
#print axioms PublicPool.stopped_mixture
example : PublicPool.level_sums_stmt := PublicPool.level_sums
#print axioms PublicPool.level_sums
example : PublicPool.exposure_bill_stmt := PublicPool.exposure_bill
#print axioms PublicPool.exposure_bill
example : PublicPool.zero_queries_stmt := PublicPool.zero_queries
#print axioms PublicPool.zero_queries
example : PublicPool.stopped_tight_stmt := PublicPool.stopped_tight
#print axioms PublicPool.stopped_tight
example : PublicPool.contamination_stmt := PublicPool.contamination
#print axioms PublicPool.contamination
example : PublicPool.chain_regret_stmt := PublicPool.chain_regret
#print axioms PublicPool.chain_regret

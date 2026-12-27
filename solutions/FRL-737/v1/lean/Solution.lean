import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
namespace FrontierRL.Library
noncomputable section

-- Exact Bellman improvement for a finite library. The row is the transition
-- distribution of the chosen first action and hit is a maximizing continuation.
def backup {S : Type} [Fintype S] (P : S → S → ℝ) (r : S → ℝ) (γ : ℝ)
    (v : S → ℝ) (s : S) : ℝ := r s + γ * ∑ t, P s t * v t

theorem backup_gap {S : Type} [Fintype S] (P : S → S → ℝ) (r : S → ℝ)
    (γ c : ℝ) (v u : S → ℝ) (s : S)
    (hn : ∀ t, 0 ≤ P s t) (hs : ∑ t, P s t = 1)
    (hg : 0 ≤ γ) (hu : ∀ t, v t - u t ≤ c) :
    backup P r γ v s - backup P r γ u s ≤ γ * c := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun t (_ : t ∈ Finset.univ) => mul_le_mul_of_nonneg_left (hu t) (hn t))
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul] at h
  unfold backup
  linarith [mul_le_mul_of_nonneg_left h hg]

theorem improvement {S I : Type} [Fintype S] [Fintype I]
    (P : S → S → ℝ) (r : S → ℝ) (γ : ℝ) (v : I → S → ℝ)
    (g : S → ℝ) (hit : S → I) (hn : ∀ s t, 0 ≤ P s t)
    (hs : ∀ s, ∑ t, P s t = 1) (hg : 0 ≤ γ) (hd : γ < 1)
    (hfix : ∀ s, g s = backup P r γ g s)
    (hsel : ∀ s i, v i s ≤ backup P r γ (v (hit s)) s) :
    ∀ s, backup P r γ (v (hit s)) s ≤ g s := by
  intro s
  let f : S × I → ℝ := fun z => v z.2 z.1 - g z.1
  obtain ⟨⟨u, j⟩, _, hm⟩ := Finset.exists_max_image Finset.univ f
    ⟨(s, hit s), Finset.mem_univ _⟩
  have hmax : ∀ t i, v i t - g t ≤ v j u - g u :=
    fun t i => hm (t,i) (Finset.mem_univ _)
  have hc : v j u - g u ≤ 0 := by
    have h := backup_gap P r γ (v j u - g u) (v (hit u)) g u (hn u) (hs u)
      hg (fun t => hmax t (hit u))
    by_contra! hp
    linarith [hfix u, hsel u j, mul_lt_mul_of_pos_right hd hp]
  have h := backup_gap P r γ 0 (v (hit s)) g s (hn s) (hs s) hg
    (fun t => (hmax t (hit s)).trans hc)
  linarith [hfix s]

theorem transfer {S : Type} [Fintype S] (P : S → S → ℝ) (r : S → ℝ)
    (γ R δ : ℝ) (v opt g : S → ℝ) (s : S)
    (hn : ∀ t, 0 ≤ P s t) (hs : ∑ t, P s t = 1)
    (hg : 0 ≤ γ) (hnet : ∀ t, opt t - v t ≤ 2 * R * δ)
    (ho : opt s = backup P r γ opt s) (hi : backup P r γ v s ≤ g s) :
    opt s - g s ≤ 2 * γ * R * δ := by
  linarith [backup_gap P r γ _ opt v s hn hs hg hnet]

theorem projection_error (t R ε δ D gap : ℝ) (hr : 0 < R) (h : R ≤ t)
    (hp : t * gap ≤ δ * D - D ^ 2) (he : δ ^ 2 ≤ 4 * R * ε) :
    gap ≤ ε := by
  have h0 : 0 ≤ ε := by
    by_contra! hn
    nlinarith [sq_nonneg δ]
  by_contra! hg
  nlinarith [sq_nonneg (δ - 2 * D), mul_le_mul_of_nonneg_right h (h0.trans hg.le)]

-- A graph encodes the shared edge decisions. A pair (i,j) is an orientation
-- of one edge. The two endpoint probabilities of the same policy sum to one.
structure Graph (V : Type) where
  adj : V → Finset V
  D : ℝ
  loop : ∀ i, i ∉ adj i
  symm : ∀ i j, j ∈ adj i → i ∈ adj j
  scale : 2 ≤ D
  deg : ∀ i, ((adj i).card : ℝ) ≤ D

def proper {V I : Type} (G : Graph V) (c : V → I) : Prop :=
  ∀ i j, j ∈ G.adj i → c i ≠ c j

def valid {V I : Type} (G : Graph V) (p : I → V → V → ℝ) : Prop :=
  ∀ a i j, j ∈ G.adj i →
    0 ≤ p a i j ∧ p a i j ≤ 1 ∧ p a i j + p a j i = 1

def colorTable {V I : Type} [DecidableEq I] (c : V → I) (a : I) (i j : V) : ℝ :=
  if c i = a then 1 else if c j = a then 0 else 1 / 2

theorem color_valid {V I : Type} [DecidableEq I] (G : Graph V) (c : V → I)
    (hc : proper G c) : valid G (colorTable c) := by
  intro a i j he
  have h := hc i j he
  by_cases hi : c i = a
  · have hj : c j ≠ a := fun e => h (hi.trans e.symm)
    simp [colorTable, hi, hj]
  · by_cases hj : c j = a
    · simp [colorTable, hi, hj]
    · norm_num [colorTable, hi, hj]

inductive Move (V I : Type)
  | enter (v : V) (i : I)
  | fallback (v : V)

def offer {V I : Type} (G : Graph V) (p : I → V → V → ℝ) (α : ℝ)
    (w : V → ℝ) : Move V I → ℝ
  | .enter i a => w i - (∑ j ∈ G.adj i, (1 - p a i j) * (w i - w j)) / G.D
  | .fallback i => (1 - α) * w i

def payoff {V I : Type} (G : Graph V) (α : ℝ) (w : V → ℝ) : Move V I → ℝ
  | .enter i _ => w i + (∑ j ∈ G.adj i, (max (w i) (w j) - w i)) / G.D
  | .fallback i => (1 - α) * w i

def greedy {V I : Type} (G : Graph V) (p : I → V → V → ℝ)
    (α : ℝ) (w : V → ℝ) (u : Move V I) : Prop :=
  ∀ b, offer G p α w b ≤ offer G p α w u

theorem offer_payoff {V I : Type} (G : Graph V) (p : I → V → V → ℝ)
    (α : ℝ) (w : V → ℝ) (u : Move V I) (hp : valid G p) :
    offer G p α w u ≤ payoff G α w u := by
  cases u with
  | fallback i => exact le_rfl
  | enter i a =>
    simp only [offer, payoff, sub_eq_add_neg, ← neg_div, ← Finset.sum_neg_distrib]
    refine add_le_add (le_refl _) (div_le_div_of_nonneg_right
      (Finset.sum_le_sum ?_) (by linarith [G.scale]))
    intro j hj
    obtain ⟨h, k, _⟩ := hp a i j hj
    rcases le_total (w i) (w j) with he|he
    · rw [max_eq_right he]
      nlinarith
    · rw [max_eq_left he]
      nlinarith

theorem payoff_max {V I : Type} (G : Graph V) (α : ℝ) (w : V → ℝ)
    (u : Move V I) (i : V) (ha : 0 ≤ α)
    (hn : ∀ j, 0 ≤ w j) (hm : ∀ j, w j ≤ w i) :
    payoff G α w u ≤ w i := by
  cases u with
  | fallback j =>
    simp only [payoff]
    nlinarith [hn j, hm j]
  | enter j a =>
    have hg : 0 < G.D := by linarith [G.scale]
    simp only [payoff]
    rw [← le_sub_iff_add_le', div_le_iff₀ hg]
    apply le_trans (Finset.sum_le_card_nsmul (G.adj j) _ (w i - w j)
      (fun l _ => sub_le_sub (max_le (hm j) (hm l)) le_rfl))
    · rw [nsmul_eq_mul, mul_comm _ G.D]
      exact mul_le_mul_of_nonneg_right (G.deg j) (sub_nonneg.mpr (hm j))

theorem fallback_guarantee {V I : Type} (G : Graph V) (p : I → V → V → ℝ)
    (α : ℝ) (w : V → ℝ) (u : Move V I) (i : V)
    (hp : valid G p) (h : greedy G p α w u) :
    (1 - α) * w i ≤ payoff G α w u := by
  exact (h (.fallback i)).trans (offer_payoff G p α w u hp)

theorem color_exact {V I : Type} [DecidableEq I] (G : Graph V) (c : V → I)
    (α : ℝ) (w : V → ℝ) (u : Move V I) (i : V)
    (hc : proper G c) (ha : 0 ≤ α) (hn : ∀ j, 0 ≤ w j)
    (hm : ∀ j, w j ≤ w i) (h : greedy G (colorTable c) α w u) :
    payoff G α w u = w i := by
  have hh := (h (.enter i (c i))).trans
    (offer_payoff G _ α w u (color_valid G c hc))
  simp [offer, colorTable] at hh
  exact le_antisymm (payoff_max G α w u i ha hn hm) hh

def pureTask {V : Type} [DecidableEq V] (i x : V) : ℝ := if i = x then 1 else 0

theorem wrong_entry {V I : Type} [DecidableEq V] (G : Graph V) (α : ℝ)
    (i j : V) (a : I) (hne : i ≠ j) :
    payoff G α (pureTask i) (.enter j a) ≤ 1 / 2 := by
  have hd : 0 < G.D := by linarith [G.scale]
  have hm (x : V) : 0 ≤ pureTask i x := by unfold pureTask; split <;> norm_num
  have hz : pureTask i j = 0 := if_neg hne
  simp only [payoff, hz, max_eq_right (hm _), sub_zero, zero_add]
  rw [div_le_iff₀ hd]
  unfold pureTask
  rw [Finset.sum_ite_eq (G.adj j) i (fun _ => (1 : ℝ))]
  split <;> linarith [G.scale]

theorem correct_entry {V I : Type} [DecidableEq V] (G : Graph V)
    (p : I → V → V → ℝ) (α : ℝ) (i : V) (a : I)
    (h : greedy G p α (pureTask i) (.enter i a)) :
    (∑ j ∈ G.adj i, (1 - p a i j)) ≤ α * G.D := by
  have hg : 0 < G.D := by linarith [G.scale]
  have h1 : pureTask i i = 1 := if_pos rfl
  have hh := h (.fallback i)
  simp only [offer, h1, mul_one, sub_le_sub_iff_left] at hh
  have h2 (j : V) (hj : j ∈ G.adj i) :
      (1 - p a i j) * (1 - pureTask i j) = 1 - p a i j := by
    have hne : i ≠ j := by rintro rfl; exact G.loop i hj
    simp [pureTask, hne]
  rw [Finset.sum_congr rfl h2] at hh
  exact (div_le_iff₀ hg).mp hh

theorem substantial_mass {V I : Type} [DecidableEq V] (G : Graph V)
    (p : I → V → V → ℝ) (α : ℝ) (i : V) (a : I)
    (hk : α * G.D ≤ 1 / 4) (hp : valid G p)
    (h : greedy G p α (pureTask i) (.enter i a)) :
    ∀ j ∈ G.adj i, 3 / 4 ≤ p a i j := by
  intro j hj
  have hh := Finset.single_le_sum (f := fun k => 1 - p a i k)
    (fun k he => sub_nonneg.mpr (hp a i k he).2.1) hj
  linarith [correct_entry G p α i a h]

theorem extract_color {V I : Type} [DecidableEq V] (G : Graph V)
    (p : I → V → V → ℝ) (α : ℝ)
    (hk : α * G.D ≤ 1 / 4) (hp : valid G p)
    (h : ∀ i, ∃ u : Move V I, greedy G p α (pureTask i) u ∧
           1 - α < payoff G α (pureTask i) u) :
    ∃ c : V → I, proper G c := by
  have hal : α ≤ 1 / 2 := by
    by_contra! hn
    nlinarith [G.scale]
  have hsel (i : V) : ∃ a : I, ∀ j ∈ G.adj i, 3 / 4 ≤ p a i j := by
    obtain ⟨u, hg, hu⟩ := h i
    cases u with
    | fallback j =>
      simp only [payoff, pureTask] at hu
      split at hu <;> linarith
    | enter j a =>
      by_cases hij : i = j
      · subst j
        exact ⟨a, substantial_mass G p α i a hk hp hg⟩
      · linarith [wrong_entry G α i j a hij]
  choose c hcolor using hsel
  refine ⟨c, ?_⟩
  intro i j hj he
  have hz := hcolor i j hj
  rw [he] at hz
  linarith [(hp (c j) i j hj).2.2, hcolor j i (G.symm i j hj)]

theorem unavoidable_gap {V I : Type} [DecidableEq V] (G : Graph V)
    (p : I → V → V → ℝ) (α : ℝ)
    (hk : α * G.D ≤ 1 / 4) (hp : valid G p)
    (hn : ¬ ∃ c : V → I, proper G c) :
    ∃ i, ∀ u : Move V I, greedy G p α (pureTask i) u →
        payoff G α (pureTask i) u = 1 - α := by
  by_contra! hh
  apply hn
  apply extract_color G p α hk hp
  intro i
  obtain ⟨u, hgu, hne⟩ := hh i
  have hf := fallback_guarantee G p α (pureTask i) u i hp hgu
  simp only [pureTask, if_true, mul_one] at hf
  exact ⟨u, hgu, lt_of_le_of_ne hf (Ne.symm hne)⟩

theorem greedy_exists {V I : Type} [Fintype V] [Fintype I] [Nonempty V]
    (G : Graph V) (p : I → V → V → ℝ) (α : ℝ) (w : V → ℝ) :
    ∃ u : Move V I, greedy G p α w u := by
  classical
  let E := (Finset.univ : Finset (V × I)).image (fun z => Move.enter z.1 z.2)
  let B := (Finset.univ : Finset V).image (@Move.fallback V I)
  have hu (u : Move V I) : u ∈ E ∪ B := by
    cases u with
    | enter i a =>
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨(i, a), Finset.mem_univ _, rfl⟩)
    | fallback i =>
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨i, Finset.mem_univ _, rfl⟩)
  let v : V := Classical.arbitrary V
  obtain ⟨u, _, hm⟩ := Finset.exists_max_image (E ∪ B)
    (offer G p α w) ⟨.fallback v, hu _⟩
  exact ⟨u, fun b => hm b (hu b)⟩

-- Scalar implications of the inverse-square diagnostic construction.
def coeff (n : ℕ) : ℝ := (2 * n - 1) / (n : ℝ) ^ 2

theorem coeff_floor (n k : ℕ) (hn : 1 ≤ n) (hk : n ≤ k) :
    1 / (k : ℝ) ≤ coeff n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (n : ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (n : ℝ) := by linarith
  have hq : 0 < (k : ℝ) := by linarith
  unfold coeff
  rw [div_le_div_iff₀ hq (sq_pos_of_pos hp)]
  nlinarith [mul_le_mul_of_nonneg_right hk' (show (0 : ℝ) ≤ 2 * n - 1 by linarith)]

theorem threshold_conflict (p q : ℕ) (x : ℕ → ℝ)
    (h : p < q) (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1) :
    1 ≤ ∑ j ∈ Finset.Ico p q,
      (coeff (j+1-p) * x j + coeff (q-j) * (1 - x j)) := by
  have hk : 0 < ((q-p : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt h
  calc
    (1 : ℝ) = ∑ _ ∈ Finset.Ico p q, 1 / ((q-p : ℕ) : ℝ) := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      field_simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨_, _⟩ := Finset.mem_Ico.mp hj
      have lh := coeff_floor (j+1-p) (q-p) (by omega) (by omega)
      have rh := coeff_floor (q-j) (q-p) (by omega) (by omega)
      linarith [mul_le_mul_of_nonneg_right lh (hx j).1,
        mul_le_mul_of_nonneg_right rh (sub_nonneg.mpr (hx j).2)]

def side (p j : ℕ) (x : ℝ) : ℝ :=
  if p ≤ j then coeff (j+1-p) * x else coeff (p-j) * (1-x)

theorem side_nonneg (p j : ℕ) (x : ℝ) (h : 0 ≤ x ∧ x ≤ 1) :
    0 ≤ side p j x := by
  have hc (n : ℕ) (hn : 1 ≤ n) : 0 ≤ coeff n :=
    le_trans (by positivity) (coeff_floor n n hn le_rfl)
  unfold side
  split
  · exact mul_nonneg (hc _ (by omega)) h.1
  · exact mul_nonneg (hc _ (by omega)) (sub_nonneg.mpr h.2)

def diag (m p : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m-1), side p j (x j)

theorem coord_conflict (m p q : ℕ) (x : ℕ → ℝ)
    (h : p < q) (hk : q < m) (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1) :
    1 ≤ diag m p x + diag m q x := by
  unfold diag
  rw [← Finset.sum_add_distrib]
  have sub : Finset.Ico p q ⊆ Finset.range (m-1) := by
    intro j hj
    have := (Finset.mem_Ico.mp hj).2
    exact Finset.mem_range.mpr (by omega)
  have low := threshold_conflict p q x h hx
  refine le_trans low (le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg
    sub (fun j _ _ => add_nonneg (side_nonneg p j _ (hx j)) (side_nonneg q j _ (hx j)))))
  apply Finset.sum_congr rfl
  intro j hj
  obtain ⟨hp, hq⟩ := Finset.mem_Ico.mp hj
  simp only [side, if_pos hp, if_neg (Nat.not_le.mpr hq)]

abbrev Grid (r m : ℕ) := Fin r → Fin m

def cost {r m : ℕ} (p : Grid r m) (x : Fin r → ℕ → ℝ) : ℝ :=
  ∑ i, diag m (p i).val (x i)

theorem grid_conflict {r m : ℕ} (p q : Grid r m) (x : Fin r → ℕ → ℝ)
    (hne : p ≠ q) (hx : ∀ i j, 0 ≤ x i j ∧ x i j ≤ 1) :
    1 ≤ cost p x + cost q x := by
  have h : ∃ i, p i ≠ q i := by
    by_contra! he
    exact hne (funext he)
  obtain ⟨i, hi⟩ := h
  have hc : 1 ≤ diag m (p i).val (x i) + diag m (q i).val (x i) := by
    rcases lt_or_gt_of_ne (show (p i).val ≠ (q i).val from fun e => hi (Fin.ext e)) with hlt|hlt
    · exact coord_conflict m _ _ (x i) hlt (q i).isLt (hx i)
    · rw [add_comm]
      exact coord_conflict m _ _ (x i) hlt (p i).isLt (hx i)
  have hd (j : Fin r) (v : ℕ) : 0 ≤ diag m v (x j) :=
    Finset.sum_nonneg fun k _ => side_nonneg _ k _ (hx j k)
  unfold cost
  rw [← Finset.sum_add_distrib]
  exact hc.trans (Finset.single_le_sum
    (fun j _ => add_nonneg (hd j (p j).val) (hd j (q j).val)) (Finset.mem_univ i))

theorem grid_size {r m : ℕ} {I : Type} [Fintype I] (x : I → Fin r → ℕ → ℝ)
    (hx : ∀ a i j, 0 ≤ x a i j ∧ x a i j ≤ 1)
    (cover : ∀ p : Grid r m, ∃ a, cost p (x a) ≤ 1 / 4) :
    m ^ r ≤ Fintype.card I := by
  choose f hf using cover
  have hinj : Function.Injective f := by
    intro p q he
    by_contra hn
    have hh := hf p
    rw [he] at hh
    linarith [grid_conflict p q (x (f q)) hn (hx _), hf q]
  simpa [Grid, Fintype.card_fun] using Fintype.card_le_of_injective f hinj

theorem separate_entries (A B δ D τ : ℝ)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ δ) (hsep : δ ≤ D)
    (ht : τ ≤ B * δ) (he : B ≤ A * δ / 8) :
    A * (1 - D ^ 2 / 2) + 2 * B * D ≤ A - τ := by
  have h : B ≤ A * D / 8 := by nlinarith
  have hg : 0 ≤ D := hd.trans hsep
  have hs : τ ≤ B * D := ht.trans (mul_le_mul_of_nonneg_left hsep hb)
  have hi : B * D ≤ A * D ^ 2 / 8 := by
    nlinarith [mul_le_mul_of_nonneg_right h hg]
  linarith [mul_nonneg hb hg]

-- Calibrations, signed tests, and the clause barrier.
theorem calibrate (p bprob : ℝ) (hl : 0 ≤ bprob) (hp : 1 ≤ p * (1 + bprob)) :
    1 - bprob ≤ p := by
  by_contra! h
  nlinarith [mul_lt_mul_of_pos_right h (show 0 < 1 + bprob by linarith)]

theorem calibrate_pair (p bprob score : ℝ)
    (hw : score ≤ p * (2 + bprob) + (1 - p) * (1 + bprob))
    (hp : 2 ≤ score) : 1 - bprob ≤ p := by
  linarith

theorem universal_small (bprob h l : ℝ)
    (hl : 0 < bprob) (hu : bprob ≤ 1 / 16) (hh : 3 / 4 ≤ h)
    (hx : l ≤ 1) :
    (-(2 - bprob) * h + l - 8 * bprob) / (1 - bprob) < 0 := by
  apply div_neg_of_neg_of_pos _ (by linarith)
  nlinarith

theorem universal_sign (bprob h l : ℝ)
    (hu : bprob ≤ 1 / 16) :
    (1 - bprob) * ((-(2 - bprob) * h + l - 8 * bprob) / (1 - bprob)) + bprob * (-h) - (-2*h)
      = l - 8 * bprob := by
  have hn : 0 < 1 - bprob := by linarith
  field_simp
  ring

abbrev Lit (X Y : Type) := (X × Bool) ⊕ (Y × Bool)

def truth {X Y : Type} (x : X → Bool) (y : Y → Bool) : Lit X Y → Prop
  | .inl (i, b) => x i = b
  | .inr (j, b) => y j = b

def sat {X Y K : Type} (C : K → Lit X Y → Prop) (x : X → Bool) (y : Y → Bool) : Prop :=
  ∀ k, ∃ l, C k l ∧ truth x y l

def aligned {X Y : Type} (x : X → Bool) (v : Y → ℝ)
    (bprob h : ℝ) : Lit X Y → ℝ
  | .inl (i, b) => bprob * h + (1 - bprob) * (if x i = b then 1/2 else -1/2)
  | .inr (j, b) => (if b then v j else -v j) - 8 * bprob

def completeSigns {Y : Type} (v : Y → ℝ) (j : Y) : Bool := decide (0 < v j)

theorem sign_consistency {X Y : Type} (x : X → Bool) (v : Y → ℝ)
    (bprob h : ℝ) (l : Lit X Y) (hl : 0 < bprob) (hu : bprob ≤ 1/16) (hh : h ≤ 1)
    (ha : 0 ≤ aligned x v bprob h l) :
    truth x (completeSigns v) l := by
  rcases l with (⟨i,b⟩|⟨j,b⟩)
  · simp only [truth, aligned] at *
    by_contra hn
    rw [if_neg hn] at ha
    nlinarith
  · cases b
    · simp only [aligned, Bool.false_eq_true, if_false] at ha
      have hneg : ¬ 0 < v j := by linarith
      simp [truth, completeSigns, hneg]
    · simp only [aligned, if_true] at ha
      have hpos : 0 < v j := by linarith
      simp [truth, completeSigns, hpos]

theorem blocked_clause {X Y K : Type} (C : K → Lit X Y → Prop)
    (x : X → Bool) (v : Y → ℝ) (bprob h : ℝ)
    (hl : 0 < bprob) (hu : bprob ≤ 1/16) (hh : h ≤ 1)
    (hw : ∀ y, ¬ sat C x y) :
    ∃ k, ∀ l, C k l → aligned x v bprob h l < 0 := by
  by_contra! hn
  apply hw (completeSigns v)
  intro k
  obtain ⟨l, hc, he⟩ := hn k
  exact ⟨l, hc, sign_consistency x v bprob h l hl hu hh he⟩

theorem high_expectation (p bprob z : ℝ) (hp : 1 - bprob ≤ p)
    (hb : p * (-3 / 2) + (1 - p) * (-5 / 2) ≤ z) :
    -3 / 2 - bprob ≤ z := by
  linarith

def floorScore {X Y : Type} (bprob : ℝ) : Lit X Y → ℝ
  | .inl _ => -3 / 2 - bprob
  | .inr _ => (-(2 - bprob) + 16 * bprob - 8 * bprob) / (1 - bprob)

theorem clause_margin {X Y : Type} (l : Lit X Y) (bprob z V : ℝ)
    (hl : 0 < bprob) (hu : bprob ≤ 1 / 16)
    (hz : floorScore bprob l ≤ z) (hv : -4 ≤ V) :
    -2 + 2 * bprob < (1 - bprob) * z + bprob * V := by
  have hp : 0 < 1 - bprob := by linarith
  have hg := mul_le_mul_of_nonneg_left hz hp.le
  have hf := mul_le_mul_of_nonneg_left hv hl.le
  cases l with
  | inl i =>
    simp only [floorScore] at hg
    nlinarith [sq_nonneg bprob]
  | inr j =>
    simp only [floorScore] at hg
    rw [mul_div_cancel₀ _ hp.ne'] at hg
    linarith

theorem forced_progress {X Y K : Type} (C : K → Lit X Y → Prop)
    (x : X → Bool) (y : Y → Bool) (V : K → ℝ) (z : Lit X Y → ℝ)
    (bprob pc pb : ℝ) (hl : 0 < bprob) (hu : bprob ≤ 1 / 16)
    (hc : 1 - bprob ≤ pc) (hb : 1 - bprob ≤ pb)
    (hs : sat C x y) (hz : ∀ l, truth x y l → floorScore bprob l ≤ z l)
    (hv : ∀ k, -4 ≤ V k) :
    -2 * pc < -1 ∧ ∀ k, ∃ l, C k l ∧
      max (-2 * pc) (-4 * pb) < (1 - bprob) * z l + bprob * V k := by
  refine ⟨by linarith, ?_⟩
  intro k
  obtain ⟨l, he, ht⟩ := hs k
  exact ⟨l, he, lt_of_le_of_lt (max_le (by linarith) (by linarith))
    (clause_margin l bprob (z l) (V k) hl hu (hz l ht) (hv k))⟩

-- The task and the library optimize different semicontinuous pieces.
def taskGap (x : ℝ) : ℝ :=
  max 0 (x - 1 / 4) - if 0 ≤ x - 1 / 2 then x - 1 / 4 else 0

theorem no_worst_task (x : ℝ) : taskGap x < 1 / 4 := by
  unfold taskGap
  split
  · rw [max_eq_right (by linarith)]
    linarith
  · apply sub_lt_iff_lt_add.mpr
    exact max_lt (by linarith) (by linarith)

theorem tasks_approach (ε : ℝ) (he : 0 < ε) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ 1 / 4 - ε < taskGap x := by
  let b := min (1 / 8 : ℝ) (ε / 2)
  have hb : 0 < b := lt_min (by norm_num) (by linarith)
  have hl : b ≤ 1 / 8 := min_le_left _ _
  have hu : b ≤ ε / 2 := min_le_right _ _
  refine ⟨1 / 2 - b, by linarith, by linarith, ?_⟩
  unfold taskGap
  rw [if_neg (by linarith), max_eq_right (by linarith)]
  linarith

def estimate (p x : ℝ) := (p * x + (1-p) * (1-x)) / 2
def actual (x : ℝ) := max x (1-x) / 2
def localLoss (p x b : ℝ) :=
  max (actual x) b - if estimate p x ≤ b then b else actual x
def libraryLoss (p x : ℝ) :=
  (localLoss p x 0 + localLoss p x (1/4 + x/2)) / 2

theorem loss_nonneg (p x b : ℝ) : 0 ≤ localLoss p x b := by
  unfold localLoss
  split
  · exact sub_nonneg.mpr (le_max_right _ _)
  · exact sub_nonneg.mpr (le_max_left _ _)

theorem missed_entry (p : ℝ) (hp : 0 < p) :
    p / 32 ≤ libraryLoss p (1 / 4 - p / 16) := by
  have hs : estimate p (1 / 4 - p / 16) ≤ 1 / 4 + (1 / 4 - p / 16) / 2 := by
    unfold estimate
    nlinarith [sq_nonneg p]
  have ha : actual (1 / 4 - p / 16) = (1 - (1 / 4 - p / 16)) / 2 := by
    unfold actual
    rw [max_eq_right (by linarith)]
  have hz : localLoss p (1 / 4 - p / 16) (1 / 4 + (1 / 4 - p / 16) / 2)
      = p / 16 := by
    unfold localLoss
    rw [if_pos hs, max_eq_left (by linarith), ha]
    ring
  unfold libraryLoss
  rw [hz]
  linarith [loss_nonneg p (1 / 4 - p / 16) 0]

theorem no_zero_library (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ 0 < libraryLoss p x := by
  rcases hp.eq_or_lt with hz|he
  · subst p
    refine ⟨1, by norm_num, le_rfl, ?_⟩
    norm_num [libraryLoss, localLoss, actual, estimate]
  · exact ⟨1/4 - p/16, by linarith, by linarith,
      lt_of_lt_of_le (by linarith) (missed_entry p he)⟩

theorem entry_score_bounds (p x : ℝ)
    (hp : 0 < p) (hu : p < 1) (hx : 0 ≤ x) (ho : x ≤ 1) :
    0 < estimate p x ∧ estimate p x ≤ actual x := by
  unfold estimate actual
  constructor
  · rcases eq_or_lt_of_le hx with h|h
    · subst x
      linarith
    · nlinarith [mul_pos hp h, mul_nonneg (sub_nonneg.mpr hu.le) (sub_nonneg.mpr ho)]
  · linarith [mul_le_mul_of_nonneg_left (le_max_left x (1-x)) hp.le,
      mul_le_mul_of_nonneg_left (le_max_right x (1-x)) (sub_nonneg.mpr hu.le)]

theorem uniform_small_loss (p x : ℝ)
    (hp : 0 < p) (hu : p < 1) (hx : 0 ≤ x) (ho : x ≤ 1) :
    libraryLoss p x ≤ p / 4 := by
  obtain ⟨h0, hb⟩ := entry_score_bounds p x hp hu hx ho
  have h1 : localLoss p x 0 = 0 := by
    unfold localLoss
    rw [if_neg (not_le.mpr h0), max_eq_left (h0.le.trans hb), sub_self]
  unfold libraryLoss
  rw [h1]
  unfold localLoss
  split
  · rename_i he
    rcases le_total x (1-x) with h|h
    · unfold actual
      rw [max_eq_right h]
      apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
      rw [zero_add, sub_le_iff_le_add]
      unfold estimate at he
      exact max_le (by nlinarith [mul_nonneg hp.le hx]) (by linarith)
    · unfold actual
      rw [max_eq_left h, max_eq_right (by linarith)]
      linarith
  · rename_i he
    rw [max_eq_left (le_trans (le_of_not_ge he) hb)]
    linarith

theorem zero_infimum (ε : ℝ) (he : 0 < ε) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧ ∀ x : ℝ, 0 ≤ x → x ≤ 1 → libraryLoss p x < ε := by
  let p := min ε (1 / 2)
  have hp : 0 < p := lt_min he (by norm_num)
  have hu : p < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  refine ⟨p, hp, hu, ?_⟩
  intro x hx ho
  have hb : p ≤ ε := min_le_left _ _
  linarith [uniform_small_loss p x hp hu hx ho]

end

-- Target comparisons and dependency checks.
example : ∀ {S : Type} [Fintype S] (P : S → S → ℝ) (r : S → ℝ) (γ c : ℝ) (v u : S → ℝ) (s : S) (_hn : ∀ t, 0 ≤ P s t) (_hs : ∑ t, P s t = 1) (_hg : 0 ≤ γ) (_hu : ∀ t, v t - u t ≤ c), backup P r γ v s - backup P r γ u s ≤ γ * c := FrontierRL.Library.backup_gap
#print axioms FrontierRL.Library.backup_gap
example : ∀ {S I : Type} [Fintype S] [Fintype I] (P : S → S → ℝ) (r : S → ℝ) (γ : ℝ) (v : I → S → ℝ) (g : S → ℝ) (hit : S → I) (_hn : ∀ s t, 0 ≤ P s t) (_hs : ∀ s, ∑ t, P s t = 1) (_hg : 0 ≤ γ) (_hd : γ < 1) (_hfix : ∀ s, g s = backup P r γ g s) (_hsel : ∀ s i, v i s ≤ backup P r γ (v (hit s)) s), ∀ s, backup P r γ (v (hit s)) s ≤ g s := FrontierRL.Library.improvement
#print axioms FrontierRL.Library.improvement
example : ∀ {S : Type} [Fintype S] (P : S → S → ℝ) (r : S → ℝ) (γ R δ : ℝ) (v opt g : S → ℝ) (s : S) (_hn : ∀ t, 0 ≤ P s t) (_hs : ∑ t, P s t = 1) (_hg : 0 ≤ γ) (_hnet : ∀ t, opt t - v t ≤ 2 * R * δ) (_ho : opt s = backup P r γ opt s) (_hi : backup P r γ v s ≤ g s), opt s - g s ≤ 2 * γ * R * δ := FrontierRL.Library.transfer
#print axioms FrontierRL.Library.transfer
example : ∀ (t R ε δ D gap : ℝ) (_hr : 0 < R) (_h : R ≤ t) (_hp : t * gap ≤ δ * D - D ^ 2) (_he : δ ^ 2 ≤ 4 * R * ε), gap ≤ ε := FrontierRL.Library.projection_error
#print axioms FrontierRL.Library.projection_error
example : ∀ {V I : Type} [DecidableEq I] (G : Graph V) (c : V → I) (_hc : proper G c), valid G (colorTable c) := FrontierRL.Library.color_valid
#print axioms FrontierRL.Library.color_valid
example : ∀ {V I : Type} (G : Graph V) (p : I → V → V → ℝ) (α : ℝ) (w : V → ℝ) (u : Move V I) (_hp : valid G p), offer G p α w u ≤ payoff G α w u := FrontierRL.Library.offer_payoff
#print axioms FrontierRL.Library.offer_payoff
example : ∀ {V I : Type} (G : Graph V) (α : ℝ) (w : V → ℝ) (u : Move V I) (i : V) (_ha : 0 ≤ α) (_hn : ∀ j, 0 ≤ w j) (_hm : ∀ j, w j ≤ w i), payoff G α w u ≤ w i := FrontierRL.Library.payoff_max
#print axioms FrontierRL.Library.payoff_max
example : ∀ {V I : Type} (G : Graph V) (p : I → V → V → ℝ) (α : ℝ) (w : V → ℝ) (u : Move V I) (i : V) (_hp : valid G p) (_h : greedy G p α w u), (1 - α) * w i ≤ payoff G α w u := FrontierRL.Library.fallback_guarantee
#print axioms FrontierRL.Library.fallback_guarantee
example : ∀ {V I : Type} [DecidableEq I] (G : Graph V) (c : V → I) (α : ℝ) (w : V → ℝ) (u : Move V I) (i : V) (_hc : proper G c) (_ha : 0 ≤ α) (_hn : ∀ j, 0 ≤ w j) (_hm : ∀ j, w j ≤ w i) (_h : greedy G (colorTable c) α w u), payoff G α w u = w i := FrontierRL.Library.color_exact
#print axioms FrontierRL.Library.color_exact
example : ∀ {V I : Type} [DecidableEq V] (G : Graph V) (α : ℝ) (i j : V) (a : I) (_hne : i ≠ j), payoff G α (pureTask i) (.enter j a) ≤ 1 / 2 := FrontierRL.Library.wrong_entry
#print axioms FrontierRL.Library.wrong_entry
example : ∀ {V I : Type} [DecidableEq V] (G : Graph V) (p : I → V → V → ℝ) (α : ℝ) (i : V) (a : I) (_h : greedy G p α (pureTask i) (.enter i a)), (∑ j ∈ G.adj i, (1 - p a i j)) ≤ α * G.D := FrontierRL.Library.correct_entry
#print axioms FrontierRL.Library.correct_entry
example : ∀ {V I : Type} [DecidableEq V] (G : Graph V) (p : I → V → V → ℝ) (α : ℝ) (i : V) (a : I) (_hk : α * G.D ≤ 1 / 4) (_hp : valid G p) (_h : greedy G p α (pureTask i) (.enter i a)), ∀ j ∈ G.adj i, 3 / 4 ≤ p a i j := FrontierRL.Library.substantial_mass
#print axioms FrontierRL.Library.substantial_mass
example : ∀ {V I : Type} [DecidableEq V] (G : Graph V) (p : I → V → V → ℝ) (α : ℝ) (_hk : α * G.D ≤ 1 / 4) (_hp : valid G p) (_h : ∀ i, ∃ u : Move V I, greedy G p α (pureTask i) u ∧ 1 - α < payoff G α (pureTask i) u), ∃ c : V → I, proper G c := FrontierRL.Library.extract_color
#print axioms FrontierRL.Library.extract_color
example : ∀ {V I : Type} [DecidableEq V] (G : Graph V) (p : I → V → V → ℝ) (α : ℝ) (_hk : α * G.D ≤ 1 / 4) (_hp : valid G p) (_hn : ¬ ∃ c : V → I, proper G c), ∃ i, ∀ u : Move V I, greedy G p α (pureTask i) u → payoff G α (pureTask i) u = 1 - α := FrontierRL.Library.unavoidable_gap
#print axioms FrontierRL.Library.unavoidable_gap
example : ∀ {V I : Type} [Fintype V] [Fintype I] [Nonempty V] (G : Graph V) (p : I → V → V → ℝ) (α : ℝ) (w : V → ℝ), ∃ u : Move V I, greedy G p α w u := FrontierRL.Library.greedy_exists
#print axioms FrontierRL.Library.greedy_exists
example : ∀ (n k : ℕ) (_hn : 1 ≤ n) (_hk : n ≤ k), 1 / (k : ℝ) ≤ coeff n := FrontierRL.Library.coeff_floor
#print axioms FrontierRL.Library.coeff_floor
example : ∀ (p q : ℕ) (x : ℕ → ℝ) (_h : p < q) (_hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1), 1 ≤ ∑ j ∈ Finset.Ico p q, (coeff (j+1-p) * x j + coeff (q-j) * (1 - x j)) := FrontierRL.Library.threshold_conflict
#print axioms FrontierRL.Library.threshold_conflict
example : ∀ (p j : ℕ) (x : ℝ) (_h : 0 ≤ x ∧ x ≤ 1), 0 ≤ side p j x := FrontierRL.Library.side_nonneg
#print axioms FrontierRL.Library.side_nonneg
example : ∀ (m p q : ℕ) (x : ℕ → ℝ) (_h : p < q) (_hk : q < m) (_hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1), 1 ≤ diag m p x + diag m q x := FrontierRL.Library.coord_conflict
#print axioms FrontierRL.Library.coord_conflict
example : ∀ {r m : ℕ} (p q : Grid r m) (x : Fin r → ℕ → ℝ) (_hne : p ≠ q) (_hx : ∀ i j, 0 ≤ x i j ∧ x i j ≤ 1), 1 ≤ cost p x + cost q x := FrontierRL.Library.grid_conflict
#print axioms FrontierRL.Library.grid_conflict
example : ∀ {r m : ℕ} {I : Type} [Fintype I] (x : I → Fin r → ℕ → ℝ) (_hx : ∀ a i j, 0 ≤ x a i j ∧ x a i j ≤ 1) (_cover : ∀ p : Grid r m, ∃ a, cost p (x a) ≤ 1 / 4), m ^ r ≤ Fintype.card I := FrontierRL.Library.grid_size
#print axioms FrontierRL.Library.grid_size
example : ∀ (A B δ D τ : ℝ) (_ha : 0 ≤ A) (_hb : 0 ≤ B) (_hd : 0 ≤ δ) (_hsep : δ ≤ D) (_ht : τ ≤ B * δ) (_he : B ≤ A * δ / 8), A * (1 - D ^ 2 / 2) + 2 * B * D ≤ A - τ := FrontierRL.Library.separate_entries
#print axioms FrontierRL.Library.separate_entries
example : ∀ (p bprob : ℝ) (_hl : 0 ≤ bprob) (_hp : 1 ≤ p * (1 + bprob)), 1 - bprob ≤ p := FrontierRL.Library.calibrate
#print axioms FrontierRL.Library.calibrate
example : ∀ (p bprob score : ℝ) (_hw : score ≤ p * (2 + bprob) + (1 - p) * (1 + bprob)) (_hp : 2 ≤ score), 1 - bprob ≤ p := FrontierRL.Library.calibrate_pair
#print axioms FrontierRL.Library.calibrate_pair
example : ∀ (bprob h l : ℝ) (_hl : 0 < bprob) (_hu : bprob ≤ 1 / 16) (_hh : 3 / 4 ≤ h) (_hx : l ≤ 1), (-(2 - bprob) * h + l - 8 * bprob) / (1 - bprob) < 0 := FrontierRL.Library.universal_small
#print axioms FrontierRL.Library.universal_small
example : ∀ (bprob h l : ℝ) (_hu : bprob ≤ 1 / 16), (1 - bprob) * ((-(2 - bprob) * h + l - 8 * bprob) / (1 - bprob)) + bprob * (-h) - (-2*h) = l - 8 * bprob := FrontierRL.Library.universal_sign
#print axioms FrontierRL.Library.universal_sign
example : ∀ {X Y : Type} (x : X → Bool) (v : Y → ℝ) (bprob h : ℝ) (l : Lit X Y) (_hl : 0 < bprob) (_hu : bprob ≤ 1/16) (_hh : h ≤ 1) (_ha : 0 ≤ aligned x v bprob h l), truth x (completeSigns v) l := FrontierRL.Library.sign_consistency
#print axioms FrontierRL.Library.sign_consistency
example : ∀ {X Y K : Type} (C : K → Lit X Y → Prop) (x : X → Bool) (v : Y → ℝ) (bprob h : ℝ) (_hl : 0 < bprob) (_hu : bprob ≤ 1/16) (_hh : h ≤ 1) (_hw : ∀ y, ¬ sat C x y), ∃ k, ∀ l, C k l → aligned x v bprob h l < 0 := FrontierRL.Library.blocked_clause
#print axioms FrontierRL.Library.blocked_clause
example : ∀ (p bprob z : ℝ) (_hp : 1 - bprob ≤ p) (_hb : p * (-3 / 2) + (1 - p) * (-5 / 2) ≤ z), -3 / 2 - bprob ≤ z := FrontierRL.Library.high_expectation
#print axioms FrontierRL.Library.high_expectation
example : ∀ {X Y : Type} (l : Lit X Y) (bprob z V : ℝ) (_hl : 0 < bprob) (_hu : bprob ≤ 1 / 16) (_hz : floorScore bprob l ≤ z) (_hv : -4 ≤ V), -2 + 2 * bprob < (1 - bprob) * z + bprob * V := FrontierRL.Library.clause_margin
#print axioms FrontierRL.Library.clause_margin
example : ∀ {X Y K : Type} (C : K → Lit X Y → Prop) (x : X → Bool) (y : Y → Bool) (V : K → ℝ) (z : Lit X Y → ℝ) (bprob pc pb : ℝ) (_hl : 0 < bprob) (_hu : bprob ≤ 1 / 16) (_hc : 1 - bprob ≤ pc) (_hb : 1 - bprob ≤ pb) (_hs : sat C x y) (_hz : ∀ l, truth x y l → floorScore bprob l ≤ z l) (_hv : ∀ k, -4 ≤ V k), -2 * pc < -1 ∧ ∀ k, ∃ l, C k l ∧ max (-2 * pc) (-4 * pb) < (1 - bprob) * z l + bprob * V k := FrontierRL.Library.forced_progress
#print axioms FrontierRL.Library.forced_progress
example : ∀ (x : ℝ), taskGap x < 1 / 4 := FrontierRL.Library.no_worst_task
#print axioms FrontierRL.Library.no_worst_task
example : ∀ (ε : ℝ) (_he : 0 < ε), ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ 1 / 4 - ε < taskGap x := FrontierRL.Library.tasks_approach
#print axioms FrontierRL.Library.tasks_approach
example : ∀ (p x b : ℝ), 0 ≤ localLoss p x b := FrontierRL.Library.loss_nonneg
#print axioms FrontierRL.Library.loss_nonneg
example : ∀ (p : ℝ) (_hp : 0 < p), p / 32 ≤ libraryLoss p (1 / 4 - p / 16) := FrontierRL.Library.missed_entry
#print axioms FrontierRL.Library.missed_entry
example : ∀ (p : ℝ) (_hp : 0 ≤ p) (_hu : p ≤ 1), ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ 0 < libraryLoss p x := FrontierRL.Library.no_zero_library
#print axioms FrontierRL.Library.no_zero_library
example : ∀ (p x : ℝ) (_hp : 0 < p) (_hu : p < 1) (_hx : 0 ≤ x) (_ho : x ≤ 1), 0 < estimate p x ∧ estimate p x ≤ actual x := FrontierRL.Library.entry_score_bounds
#print axioms FrontierRL.Library.entry_score_bounds
example : ∀ (p x : ℝ) (_hp : 0 < p) (_hu : p < 1) (_hx : 0 ≤ x) (_ho : x ≤ 1), libraryLoss p x ≤ p / 4 := FrontierRL.Library.uniform_small_loss
#print axioms FrontierRL.Library.uniform_small_loss
example : ∀ (ε : ℝ) (_he : 0 < ε), ∃ p : ℝ, 0 < p ∧ p < 1 ∧ ∀ x : ℝ, 0 ≤ x → x ≤ 1 → libraryLoss p x < ε := FrontierRL.Library.zero_infimum
#print axioms FrontierRL.Library.zero_infimum

end FrontierRL.Library

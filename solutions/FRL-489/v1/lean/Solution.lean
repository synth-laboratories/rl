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

/-! Adaptive tasting with a known pool. Traces are sets of distinct positive
points. The sizes of the finite pool and of its support can differ. -/

open Finset
open scoped Classical

namespace AdaptiveTasting
noncomputable section

def Shatters {X : Type} (F : Finset (Finset X)) (s : Finset X) : Prop :=
  ∀ t ⊆ s, ∃ u ∈ F, ∀ z ∈ s, z ∈ u ↔ z ∈ t

def Small {X : Type} (F : Finset (Finset X)) (s : Finset X) (d : ℕ) : Prop :=
  ∀ t ⊆ s, Shatters F t → t.card ≤ d

def leftPart {X : Type} (F : Finset (Finset X)) (s : Finset X) :=
  s.powerset.filter (fun t => t ∈ F)

def rightPart {X : Type} (F : Finset (Finset X)) (s : Finset X) (x : X) :=
  s.powerset.filter (fun t => insert x t ∈ F)

def split_size_stmt : Prop :=
  ∀ {X : Type} (F : Finset (Finset X)) (s : Finset X) (x : X),
  F ⊆ (insert x s).powerset →
  F.card ≤ (leftPart F s ∪ rightPart F s x).card +
    (leftPart F s ∩ rightPart F s x).card

theorem split_size : split_size_stmt := by
  intro X F s x h
  have inc : F ⊆ leftPart F s ∪ (rightPart F s x).image (insert x) := by
    intro t ht
    have hs := mem_powerset.mp (h ht)
    by_cases hx : x ∈ t
    · apply mem_union_right
      apply mem_image.mpr
      refine ⟨t.erase x, ?_, insert_erase hx⟩
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr ?_, by simpa [insert_erase hx] using ht⟩
      intro a ha
      exact (mem_insert.mp (hs (mem_of_mem_erase ha))).resolve_left (ne_of_mem_erase ha)
    · apply mem_union_left
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr ?_, ht⟩
      intro a ha
      exact (mem_insert.mp (hs ha)).resolve_left (by rintro rfl; contradiction)
  rw [card_union_add_card_inter]
  exact (card_le_card inc).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

def union_small_stmt : Prop :=
  ∀ {X : Type} (F : Finset (Finset X)) (s : Finset X) (x : X) (d : ℕ),
  x ∉ s → Small F (insert x s) d →
  Small (leftPart F s ∪ rightPart F s x) s d

theorem union_small : union_small_stmt := by
  intro X F s x d hx h t ht hsh
  apply h t (Subset.trans ht (subset_insert _ _))
  intro a ha
  obtain ⟨u, hu, he⟩ := hsh a ha
  rcases mem_union.mp hu with hl|hr
  · exact ⟨u, (mem_filter.mp hl).2, he⟩
  refine ⟨insert x u, (mem_filter.mp hr).2, ?_⟩
  intro z hz
  have hn : z ≠ x := by rintro rfl; exact hx (ht hz)
  simpa [hn] using he z hz

def inter_shatter_stmt : Prop :=
  ∀ {X : Type} (F : Finset (Finset X)) (s : Finset X) (x : X) (t : Finset X),
  x ∉ s → t ⊆ s → Shatters (leftPart F s ∩ rightPart F s x) t →
  Shatters F (insert x t)

theorem inter_shatter : inter_shatter_stmt := by
  intro X F s x t hx ht hsh a ha
  have has : a.erase x ⊆ t := by
    intro z hz
    exact (mem_insert.mp (ha (mem_of_mem_erase hz))).resolve_left (ne_of_mem_erase hz)
  obtain ⟨u, hu, he⟩ := hsh _ has
  obtain ⟨hl, hr⟩ := mem_inter.mp hu
  have hus := mem_powerset.mp (mem_filter.mp hl).1
  have hxu : x ∉ u := fun h => hx (hus h)
  have hs : ∀ z ∈ t, z ∈ u ↔ z ∈ a := by
    intro z hz
    have hn : z ≠ x := by rintro rfl; exact hx (ht hz)
    simpa [hn] using he z hz
  by_cases hxa : x ∈ a
  · refine ⟨insert x u, (mem_filter.mp hr).2, ?_⟩
    intro z hz
    rcases mem_insert.mp hz with h|h
    · subst z; simp [hxa]
    have hn : z ≠ x := by rintro rfl; exact hx (ht h)
    simpa [hn] using hs z h
  · refine ⟨u, (mem_filter.mp hl).2, ?_⟩
    intro z hz
    rcases mem_insert.mp hz with h|h
    · subst z; simp [hxu, hxa]
    exact hs z h

def weighted_growth_stmt : Prop :=
  ∀ {X : Type} (s : Finset X) (r : ℝ), 0 < r → r ≤ 1 →
  ∀ (F : Finset (Finset X)) (d : ℕ), F ⊆ s.powerset → Small F s d →
  (F.card : ℝ)*r^d ≤ (1+r)^s.card

theorem weighted_growth : weighted_growth_stmt := by
  intro X s r hr hr1
  induction s using Finset.induction_on with
  | empty =>
    intro F d hF _
    have hcard : (F.card : ℝ) ≤ 1 := by
      have hf := card_le_card hF
      simp only [card_powerset, card_empty, pow_zero] at hf
      exact_mod_cast hf
    rw [card_empty, pow_zero]
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr.le hr1)).trans hcard
  | @insert x s hx ih =>
    intro F d hF h
    let U := leftPart F s ∪ rightPart F s x
    let I := leftPart F s ∩ rightPart F s x
    have hu : U ⊆ s.powerset := by
      intro u hu
      rcases mem_union.mp hu with hl|hr'
      · exact (mem_filter.mp hl).1
      · exact (mem_filter.mp hr').1
    have hi : I ⊆ s.powerset :=
      fun _ h' => (mem_filter.mp (mem_inter.mp h').1).1
    have hU := ih U d hu (union_small F s x d hx h)
    have hI : (I.card : ℝ)*r^d ≤ (1+r)^s.card * r := by
      have more : ∀ t ⊆ s, Shatters I t → t.card + 1 ≤ d := by
        intro t ht hh
        have he := h (insert x t) (insert_subset_insert x ht)
          (inter_shatter F s x t hx ht hh)
        rwa [card_insert_of_notMem (show x ∉ t from fun a => hx (ht a))] at he
      cases d with
      | zero =>
        have he : I = ∅ := by
          by_contra ne
          obtain ⟨z, hz⟩ := nonempty_iff_ne_empty.mpr ne
          have he := more ∅ (empty_subset _) (by
            intro t _
            exact ⟨z, hz, fun a ha => False.elim (notMem_empty a ha)⟩)
          omega
        rw [he, card_empty, Nat.cast_zero, zero_mul]
        positivity
      | succ d =>
        have hs : Small I s d := fun t ht hh => Nat.le_of_succ_le_succ (more t ht hh)
        rw [pow_succ, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (ih I d hi hs) hr.le
    have hf : (F.card : ℝ) ≤ U.card + (I.card : ℝ) := by
      exact_mod_cast split_size F s x hF
    calc
      _ ≤ (U.card + (I.card : ℝ))*r^d := mul_le_mul_of_nonneg_right hf (by positivity)
      _ = (U.card : ℝ)*r^d + I.card*r^d := add_mul _ _ _
      _ ≤ (1+r)^s.card + (1+r)^s.card*r := add_le_add hU hI
      _ = _ := by rw [card_insert_of_notMem hx, pow_succ]; ring

def family {X : Type} (H : Set (X → Bool)) (s : Finset X) : Finset (Finset X) :=
  s.powerset.filter (fun t => ∃ h ∈ H, ∀ x ∈ s, x ∈ t ↔ h x = true)

def VCAtMost {X : Type} (H : Set (X → Bool)) (d : ℕ) : Prop :=
  ∀ s : Finset X, (∀ t ⊆ s, ∃ h ∈ H, ∀ x ∈ s, x ∈ t ↔ h x = true) → s.card ≤ d

def actual_traces_stmt : Prop :=
  ∀ {X : Type} (H : Set (X → Bool)) (s : Finset X) (d : ℕ),
  H.Nonempty → VCAtMost H d →
  (family H s).Nonempty ∧ family H s ⊆ s.powerset ∧ Small (family H s) s d

theorem actual_traces : actual_traces_stmt := by
  intro X H s d hn hvc
  constructor
  · obtain ⟨h, hh⟩ := hn
    refine ⟨s.filter (fun x => h x = true), mem_filter.mpr
      ⟨mem_powerset.mpr (filter_subset _ _), h, hh, ?_⟩⟩
    intro x hx
    simp [hx]
  refine ⟨fun _ h => (mem_filter.mp h).1, ?_⟩
  intro t ht hsh
  apply hvc t
  intro a ha
  obtain ⟨u, hu, he⟩ := hsh a ha
  obtain ⟨h, hh, hag⟩ := (mem_filter.mp hu).2
  exact ⟨h, hh, fun z hz => (he z hz).symm.trans (hag z (ht hz))⟩

def log_growth_stmt : Prop :=
  ∀ {X : Type} (H : Set (X → Bool)) (s : Finset X) (d n : ℕ),
  H.Nonempty → VCAtMost H d → 0 < d → d ≤ n → s.card ≤ n →
  Real.log (family H s).card ≤ d * (1 + Real.log ((n : ℝ)/d))

theorem log_growth : log_growth_stmt := by
  intro X H s d n hn hvc hd hdn hsn
  obtain ⟨hne, hsub, hs⟩ := actual_traces H s d hn hvc
  have hc : 0 < ((family H s).card : ℝ) := by
    exact_mod_cast card_pos.mpr hne
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hn' : (0 : ℝ) < n := by exact_mod_cast hd.trans_le hdn
  let r := (d : ℝ)/n
  have hr : 0 < r := div_pos hd' hn'
  have hr1 : r ≤ 1 := (div_le_one hn').mpr (by exact_mod_cast hdn)
  have hw := weighted_growth s r hr hr1 (family H s) d hsub hs
  have hl := Real.log_le_log (by positivity) hw
  rw [Real.log_mul hc.ne' (by positivity), Real.log_pow, Real.log_pow] at hl
  have hg : Real.log (1+r) ≤ r := by linarith [Real.log_le_sub_one_of_pos (show 0 < 1+r by positivity)]
  have hm : (s.card : ℝ) * Real.log (1+r) ≤ d := calc
    _ ≤ s.card * r := mul_le_mul_of_nonneg_left hg (by positivity)
    _ ≤ (n : ℝ) * r := mul_le_mul_of_nonneg_right (by exact_mod_cast hsn) hr.le
    _ = d := by dsimp [r]; field_simp
  have hr' : Real.log ((n : ℝ)/d) = - Real.log r := by
    rw [show (n : ℝ)/d = r⁻¹ by simp [r], Real.log_inv]
  rw [hr']
  linarith

/-! One-step decisions, with the two sampling kernels factored. -/

def query (y u : ℝ) : ℝ := if y < 2 then 1 else if 1/y ≤ u then 1 else 2/y^2

def budget (y : ℝ) : ℝ := y^2/(2*Real.log y)

def chance_stmt : Prop := ∀ y u : ℝ, 0 ≤ query y u ∧ query y u ≤ 1

theorem chance : chance_stmt := by
  intro y u
  unfold query
  split_ifs with h h'
  · norm_num
  · norm_num
  · have hy : 2 ≤ y := le_of_not_gt h
    have hsq : 2 ≤ y^2 := by nlinarith
    exact ⟨by positivity, (div_le_one (by nlinarith)).mpr hsq⟩

def log_window_stmt : Prop :=
  ∀ y : ℝ, 2 ≤ y → 1/2 ≤ Real.log y ∧ Real.log y ≤ y/2

theorem log_window : log_window_stmt := by
  intro y hy
  have hy' : 0 < y := by linarith
  have h2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  constructor
  · have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<(2:ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at h
    linarith [Real.log_le_log (by norm_num) hy]
  · have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<y/2 by positivity)
    rw [Real.log_div hy'.ne' (by norm_num)] at h
    linarith

def scale_window_stmt : Prop :=
  ∀ y : ℝ, 2 ≤ y → y ≤ budget y ∧ budget y * (2/y^2) * Real.log y = 1

theorem scale_window : scale_window_stmt := by
  intro y hy
  have hy' : 0 < y := by linarith
  obtain ⟨ha,hb⟩ := log_window y hy
  have hl : 0 < Real.log y := by linarith
  unfold budget
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hb hy'.le]
  · field_simp

def negative_cost_stmt : Prop :=
  ∀ y u : ℝ, 2 ≤ y → 0 ≤ u → u < 1 →
  query y u ≤ 2/y^2 + budget y * query y u * (-Real.log (1-u))

theorem negative_cost : negative_cost_stmt := by
  intro y u hy hu hu'
  have hy' : 0 < y := by linarith
  have hb := (scale_window y hy).1
  have hb' := hy'.trans_le hb
  have hlog : u ≤ -Real.log (1-u) := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1-u by linarith)]
  have hdrop := hu.trans hlog
  rw [query, if_neg (not_lt.mpr hy)]
  split_ifs with h
  · have hm := mul_le_mul hb (h.trans hlog) (by positivity) hb'.le
    rw [mul_one_div_cancel hy'.ne'] at hm
    rw [mul_one]
    linarith [show 0 < 2/y^2 by positivity]
  · exact le_add_of_nonneg_right (by positivity)

def positive_cost_stmt : Prop :=
  ∀ y u : ℝ, 2 ≤ y → 0 < u → u ≤ 1 →
  1 - query y u ≤ 2/y^2 + budget y * query y u * (-Real.log u)

theorem positive_cost : positive_cost_stmt := by
  intro y u hy hu hu'
  have hy' : 0 < y := by linarith
  obtain ⟨hb,he⟩ := scale_window y hy
  have hb' := hy'.trans_le hb
  have hdrop := neg_nonneg.mpr (Real.log_nonpos hu.le hu')
  rw [query, if_neg (not_lt.mpr hy)]
  split_ifs with h
  · rw [sub_self]
    positivity
  · have hlog := Real.log_le_log hu (le_of_not_ge h)
    rw [one_div, Real.log_inv] at hlog
    have hm := mul_le_mul_of_nonneg_left (show Real.log y ≤ -Real.log u by linarith)
      (show 0 ≤ budget y * (2/y^2) by positivity)
    linarith [show 0 < 2/y^2 by positivity]

/-! At a legal node T is the finite set agreeing with every past label and
V agrees with the labels revealed to the learner. Only V enters query. -/

abbrev Traces (X : Type) := Finset (Finset X)

def yesBit {X : Type} (x : X) (v : Finset X) : Bool := decide (x ∈ v)

def keep {X : Type} (V : Traces X) (x : X) (b : Bool) : Traces X :=
  V.filter (fun v => yesBit x v = b)

def share {X : Type} (V : Traces X) (x : X) : ℝ :=
  ((keep V x true).card : ℝ) / V.card

def split_card_stmt : Prop :=
  ∀ {X : Type} (V : Traces X) (x : X),
  (keep V x true).card + (keep V x false).card = V.card

theorem split_card : split_card_stmt := by
  intro X V x
  simpa [keep] using filter_card_add_filter_neg_card_eq_card (s := V) (fun v => yesBit x v = true)

def share_split_stmt : Prop :=
  ∀ {X : Type} (V : Traces X) (x : X), V.Nonempty →
  0 ≤ share V x ∧ share V x ≤ 1 ∧
  1-share V x = ((keep V x false).card : ℝ)/V.card

theorem share_split : share_split_stmt := by
  intro X V x hv
  have hc : 0 < (V.card : ℝ) := by exact_mod_cast card_pos.mpr hv
  have hp : ((keep V x true).card : ℝ) + (keep V x false).card = V.card := by
    exact_mod_cast split_card V x
  unfold share
  refine ⟨by positivity, (div_le_one hc).mpr ?_, ?_⟩
  · linarith [Nat.cast_nonneg (α := ℝ) (keep V x false).card]
  · field_simp
    linarith

def consistent_split_stmt : Prop :=
  ∀ {X : Type} (V : Traces X) (x : X) (b : Bool) (y : ℝ), 2 ≤ y → V.Nonempty →
  (keep V x b).Nonempty →
  (if b then 1 - query y (share V x) else query y (share V x)) ≤
    2/y^2 + budget y * query y (share V x) *
      (Real.log V.card - Real.log (keep V x b).card)

theorem consistent_split : consistent_split_stmt := by
  intro X V x b y hy hv ht
  obtain ⟨hl,hu,hq⟩ := share_split V x hv
  have hc : 0 < (V.card : ℝ) := by exact_mod_cast card_pos.mpr hv
  have ht' : 0 < ((keep V x b).card : ℝ) := by exact_mod_cast card_pos.mpr ht
  have he : Real.log V.card - Real.log (keep V x b).card =
      -Real.log (((keep V x b).card : ℝ)/V.card) := by
    rw [Real.log_div ht'.ne' hc.ne']; ring
  rw [he]
  cases b with
  | false =>
    rw [← hq]
    have hlt : share V x < 1 := sub_pos.mp (hq.symm ▸ div_pos ht' hc)
    exact negative_cost y _ hy hl hlt
  | true => exact positive_cost y (share V x) hy (div_pos ht' hc) hu

abbrev History (X : Type) := List (X × Bool × Bool)

abbrev Labeler (X : Type) := History X → X → ℝ

def Probabilities {X : Type} (a : Labeler X) : Prop :=
  ∀ h x, 0 ≤ a h x ∧ a h x ≤ 1

def mix (p r s : ℝ) := (1-p)*r+p*s

def mix_bound_stmt : Prop :=
  ∀ p r s R S : ℝ, 0 ≤ p → p ≤ 1 → r ≤ R → s ≤ S →
  mix p r s ≤ mix p R S

theorem mix_bound : mix_bound_stmt := by
  intro p r s R S hp hp' hr hs
  exact add_le_add (mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hp'))
    (mul_le_mul_of_nonneg_left hs hp)

def chooseTruth {X : Type} (T : Traces X) (x : X) (p : ℝ) (f : Bool → ℝ) : ℝ :=
  if (keep T x false).Nonempty then
    if (keep T x true).Nonempty then mix p (f false) (f true) else f false
  else f true

def truth_bound_stmt : Prop :=
  ∀ {X : Type} (T : Traces X) (x : X) (p : ℝ) (f : Bool → ℝ) (B : ℝ),
  T.Nonempty → 0 ≤ p → p ≤ 1 →
  (∀ b, (keep T x b).Nonempty → f b ≤ B) → chooseTruth T x p f ≤ B

theorem truth_bound : truth_bound_stmt := by
  intro X T x p f B ht hp hp' h
  unfold chooseTruth
  split_ifs with hn hy
  · have hm := mix_bound p _ _ B B hp hp' (h false hn) (h true hy)
    exact hm.trans (by unfold mix; linarith)
  · exact h false hn
  · apply h true
    have hpos := card_pos.mpr ht
    have he := split_card T x
    rw [← card_pos] at hn ⊢
    omega

def keep_mono_stmt : Prop :=
  ∀ {X : Type} (T V : Traces X) (x : X) (b : Bool),
  T ⊆ V → keep T x b ⊆ keep V x b ∧ keep T x b ⊆ V

theorem keep_mono : keep_mono_stmt := by
  intro X T V x b hs
  exact ⟨filter_subset_filter _ hs, Subset.trans (filter_subset _ _) hs⟩

/-! The history records point, true label, and action, most recent first.
On predicting zero, the learner's version space is left unchanged.
The payoff sees the total number of mistakes, not just observed mistakes. -/
def play {X : Type} (a : Labeler X) (y : ℝ) (pay : ℕ → ℝ) :
    List X → History X → Traces X → Traces X → ℕ → ℝ
  | [], _, _, _, m => pay m
  | x::xs, h, T, V, m =>
    chooseTruth T x (a h x) (fun b =>
      mix (query y (share V x))
        (play a y pay xs ((x,b,false)::h) (keep T x b) V (if b then m+1 else m))
        (play a y pay xs ((x,b,true)::h) (keep T x b) (keep V x b) (if b then m else m+1)))

def play_mono_stmt : Prop :=
  ∀ {X : Type} (a : Labeler X) (y : ℝ) (f g : ℕ → ℝ),
  Probabilities a → (∀ m, f m ≤ g m) →
  ∀ (xs : List X) h (T V : Traces X) m, T.Nonempty →
  play a y f xs h T V m ≤ play a y g xs h T V m

theorem play_mono : play_mono_stmt := by
  intro X a y f g ha hfg xs
  induction xs with
  | nil => intro h T V m _; exact hfg m
  | cons x xs ih =>
    intro h T V m ht
    rw [play, play]
    have hp := chance y (share V x)
    have hm : ∀ b, (keep T x b).Nonempty →
        mix (query y (share V x))
          (play a y f xs ((x,b,false)::h) (keep T x b) V (if b then m+1 else m))
          (play a y f xs ((x,b,true)::h) (keep T x b) (keep V x b) (if b then m else m+1)) ≤
        mix (query y (share V x))
          (play a y g xs ((x,b,false)::h) (keep T x b) V (if b then m+1 else m))
          (play a y g xs ((x,b,true)::h) (keep T x b) (keep V x b) (if b then m else m+1)) :=
      fun b hb => mix_bound _ _ _ _ _ hp.1 hp.2 (ih _ _ _ _ hb) (ih _ _ _ _ hb)
    unfold chooseTruth
    split_ifs with hn hy
    · exact mix_bound _ _ _ _ _ (ha h x).1 (ha h x).2 (hm false hn) (hm true hy)
    · exact hm false hn
    · apply hm true
      have hpos := card_pos.mpr ht
      have he := split_card T x
      rw [← card_pos] at hn ⊢
      omega

/-! A deterministic recursion for the full histories. Its majorants need
only hold for feasible current labels. -/
def Majorant {X : Type} (y : ℝ) (pay : ℕ → ℝ) (B : ℕ → Traces X → ℕ → ℝ) : Prop :=
  (∀ V : Traces X, V.Nonempty → ∀ m, pay m ≤ B 0 V m) ∧
  (∀ (k : ℕ) (V : Traces X) (m : ℕ) (x : X) (b : Bool), V.Nonempty →
    (keep V x b).Nonempty →
    mix (query y (share V x)) (B k V (if b then m+1 else m))
      (B k (keep V x b) (if b then m else m+1)) ≤ B (k+1) V m)

def play_bound_stmt : Prop :=
  ∀ {X : Type} (a : Labeler X) (y : ℝ) (pay : ℕ → ℝ) (B : ℕ → Traces X → ℕ → ℝ),
  Probabilities a → Majorant y pay B →
  ∀ (xs : List X) h (T V : Traces X) m, T.Nonempty → T ⊆ V →
  play a y pay xs h T V m ≤ B xs.length V m

theorem play_bound : play_bound_stmt := by
  intro X a y pay B ha hb xs
  induction xs with
  | nil =>
    intro h T V m ht hs
    exact hb.1 V (ht.mono hs) m
  | cons x xs ih =>
    intro h T V m ht hs
    rw [play, List.length_cons]
    apply truth_bound T x _ _ _ ht (ha h x).1 (ha h x).2
    intro b hpos
    obtain ⟨hu,hv⟩ := keep_mono T V x b hs
    have hp := chance y (share V x)
    exact (mix_bound _ _ _ _ _ hp.1 hp.2
      (ih _ _ _ _ hpos hv) (ih _ _ _ _ hpos hu)).trans
      (hb.2 xs.length V m x b (ht.mono hs) (hpos.mono hu))

def mistakes (m : ℕ) := (m : ℝ)

def trivial_cost_stmt : Prop :=
  ∀ {X : Type} (a : Labeler X) (y : ℝ) (xs : List X) (F : Traces X),
  Probabilities a → F.Nonempty → play a y mistakes xs [] F F 0 ≤ xs.length

theorem trivial_cost : trivial_cost_stmt := by
  intro X a y xs F ha hf
  let B := fun (k : ℕ) (_ : Traces X) (m : ℕ) => (m : ℝ) + k
  have hb : Majorant y mistakes B := by
    constructor
    · intro V _ m; simp [B, mistakes]
    intro k V m x b _ _
    obtain ⟨hp,hq⟩ := chance y (share V x)
    cases b <;> simp [mix,B] <;> linarith
  simpa [B] using play_bound a y mistakes B ha hb xs [] F F 0 hf (Subset.refl _)

def reserve {X : Type} (y : ℝ) (k : ℕ) (V : Traces X) (m : ℕ) : ℝ :=
  (m : ℝ) + k*(2/y^2) + budget y * Real.log V.card

def reserve_valid_stmt : Prop :=
  ∀ {X : Type} (y : ℝ), 2 ≤ y → Majorant (X := X) y mistakes (reserve y)

theorem reserve_valid : reserve_valid_stmt := by
  intro X y hy
  constructor
  · intro V hv m
    have hy' : 0 < y := by linarith
    have hb := hy'.trans_le (scale_window y hy).1
    have h1 : (1 : ℝ) ≤ V.card := by exact_mod_cast card_pos.mpr hv
    have h2 := Real.log_nonneg h1
    simp only [reserve, mistakes, Nat.cast_zero, zero_mul, add_zero]
    exact le_add_of_nonneg_right (by positivity)
  · intro k V m x b hv hb
    have he := consistent_split V x b y hy hv hb
    cases b <;> simp only [mix, reserve, Nat.cast_succ, Bool.false_eq_true, if_false,
      if_true] at he ⊢ <;> linarith

def adaptive_potential_stmt : Prop :=
  ∀ {X : Type} (a : Labeler X) (y : ℝ) (xs : List X) (F : Traces X),
  Probabilities a → 2 ≤ y → F.Nonempty →
  play a y mistakes xs [] F F 0 ≤ xs.length*(2/y^2) + budget y * Real.log F.card

theorem adaptive_potential : adaptive_potential_stmt := by
  intro X a y xs F ha hy hf
  simpa [reserve] using play_bound a y mistakes (reserve y) ha (reserve_valid y hy)
    xs [] F F 0 hf (Subset.refl _)

def tuning (n d : ℝ) := Real.sqrt (Real.sqrt (n/d))

def tuning_eq_stmt : Prop :=
  ∀ n d : ℝ, 0 < n → 0 < d →
    0 < tuning n d ∧ (tuning n d)^4 = n/d ∧
    d*(tuning n d)^4 = n ∧ d*(tuning n d)^2 = Real.sqrt (d*n)

theorem tuning_eq : tuning_eq_stmt := by
  intro n d hn hd
  have hp : 0 < tuning n d := by unfold tuning; positivity
  have he : (tuning n d)^4 = n/d := by
    rw [show (tuning n d)^4 = ((tuning n d)^2)^2 by ring]
    unfold tuning
    rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  have hn' : d*(tuning n d)^4 = n := by rw [he]; field_simp
  refine ⟨hp,he,hn',?_⟩
  calc
    _ = Real.sqrt ((d*(tuning n d)^2)^2) := (Real.sqrt_sq (by positivity)).symm
    _ = _ := by congr 1; linear_combination d*hn'

def tuning_cost_stmt : Prop :=
  ∀ n d y B : ℝ, 0 < d → 2 ≤ y → d*y^4 = n →
  B ≤ d*(1+4*Real.log y) →
  n*(2/y^2) + budget y * B ≤ 5*(d*y^2)

theorem tuning_cost : tuning_cost_stmt := by
  intro n d y B hd hy hn hb
  have hy' : 0 < y := by linarith
  have hl := (log_window y hy).1
  have hl' : 0 < Real.log y := by linarith
  have he : n*(2/y^2) = 2*(d*y^2) := by rw [← hn]; field_simp
  have hf : budget y * B ≤ 3*(d*y^2) := by
    have hbb : B ≤ 6*d*Real.log y := by nlinarith
    calc
      _ ≤ budget y * (6*d*Real.log y) :=
          mul_le_mul_of_nonneg_left hbb (le_trans hy'.le (scale_window y hy).1)
      _ = _ := by unfold budget; field_simp; norm_num
  linarith

def solution_stmt : Prop :=
  ∀ {X : Type} (H : Set (X → Bool)) (d n : ℕ) (xs : List X) (a : Labeler X),
  H.Nonempty → VCAtMost H d → 0 < d → d ≤ n → xs.length ≤ n → Probabilities a →
  let F := family H xs.toFinset
  play a (tuning n d) mistakes xs [] F F 0 ≤ 5 * Real.sqrt ((d : ℝ)*n)

theorem solution : solution_stmt := by
  intro X H d n xs a hn hvc hd hdn hxs ha F
  have hf : F.Nonempty := (actual_traces H xs.toFinset d hn hvc).1
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hd.trans_le hdn
  have hx : (xs.length : ℝ) ≤ n := by exact_mod_cast hxs
  let y := tuning n d
  obtain ⟨hy, he, he', hes⟩ := tuning_eq n d hn' hd'
  rw [← hes]
  by_cases h2 : 2 ≤ y
  · have hc := log_growth H xs.toFinset d n hn hvc hd hdn
      ((List.toFinset_card_le _).trans hxs)
    rw [← he, Real.log_pow] at hc
    norm_num at hc
    apply (adaptive_potential a y xs F ha h2 hf).trans
    apply le_trans _ (tuning_cost n d y _ hd' h2 he' hc)
    exact add_le_add (mul_le_mul_of_nonneg_right hx (show 0 ≤ 2/y^2 by positivity)) le_rfl
  · apply (trivial_cost a y xs F ha hf).trans
    have hsq : y^2 ≤ 5 := by
      change 0 < y at hy
      nlinarith
    apply hx.trans
    calc
      (n : ℝ) = d*y^2*y^2 := by rw [← he']; dsimp [y]; ring
      _ ≤ d*y^2*5 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = _ := by dsimp [y]; ring

/-! Exponential control of the same game. The exploratory probability is
2t where t = 1/y². A revealed rare positive removes at least one unit of
log cardinality measured in base y. -/

def exp_short_stmt : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1/2 →
  Real.exp t * (1-t) ≤ 1 ∧ Real.exp t ≤ 1+2*t

theorem exp_short : exp_short_stmt := by
  intro t ht ht'
  have h := Real.add_one_le_exp (-t)
  rw [Real.exp_neg] at h
  have h1 : Real.exp t * (1-t) ≤ 1 := by
    apply (le_inv_mul_iff₀ (Real.exp_pos t)).mp
    linarith
  refine ⟨h1, (mul_le_mul_iff_left₀ (show 0 < 1-t by linarith)).mp ?_⟩
  nlinarith

def missed_moment_stmt : Prop :=
  ∀ t q : ℝ, 0 ≤ t → t ≤ 1/2 → 1 ≤ q →
  mix (2*t) (Real.exp t) (Real.exp (-q)) ≤ 1

theorem missed_moment : missed_moment_stmt := by
  intro t q ht ht' hq
  have he : Real.exp t ≥ 1 := Real.one_le_exp_iff.mpr ht
  have hq' : Real.exp (-q) ≤ 1/2 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp q])
  unfold mix
  nlinarith [(exp_short t ht ht').1, mul_le_mul_of_nonneg_left hq' ht]

def probe_moment_stmt : Prop :=
  ∀ t q : ℝ, 0 ≤ t → t ≤ 1/2 → 0 ≤ q →
  mix (2*t) 1 (Real.exp (t-q)) ≤ Real.exp (4*t^2)

theorem probe_moment : probe_moment_stmt := by
  intro t q ht ht' hq
  have hq' := (Real.exp_le_exp.mpr (show t-q ≤ t by linarith)).trans (exp_short t ht ht').2
  unfold mix
  nlinarith [mul_le_mul_of_nonneg_left hq' ht, Real.add_one_le_exp (4*t^2)]

def delta {X : Type} (V : Traces X) (x : X) (b : Bool) (y : ℝ) :=
  (Real.log V.card - Real.log (keep V x b).card) / Real.log y

def drop_nonneg_stmt : Prop :=
  ∀ {X : Type} (V : Traces X) (x : X) (b : Bool) (y : ℝ), 2 ≤ y →
    (keep V x b).Nonempty → 0 ≤ delta V x b y

theorem drop_nonneg : drop_nonneg_stmt := by
  intro X V x b y hy h
  have hc : 0 < ((keep V x b).card : ℝ) := by exact_mod_cast card_pos.mpr h
  have hm : ((keep V x b).card : ℝ) ≤ V.card := by
    exact_mod_cast card_le_card (show keep V x b ⊆ V from filter_subset _ _)
  exact div_nonneg (sub_nonneg.mpr <| Real.log_le_log hc hm)
    (Real.log_nonneg (by linarith))

def large_drop_stmt : Prop :=
  ∀ {X : Type} (V : Traces X) (x : X) (y : ℝ), 2 ≤ y → V.Nonempty →
    (keep V x false).Nonempty → 1/y ≤ share V x → 1/y^2 ≤ delta V x false y

theorem large_drop : large_drop_stmt := by
  intro X V x y hy hv h hs
  have hy' : 0 < y := by linarith
  have hc : 0 < (V.card : ℝ) := by exact_mod_cast card_pos.mpr hv
  have ht : 0 < ((keep V x false).card : ℝ) := by exact_mod_cast card_pos.mpr h
  have hl := (share_split V x hv).2.2
  have hr := Real.log_le_sub_one_of_pos (div_pos ht hc)
  rw [Real.log_div ht.ne' hc.ne'] at hr
  obtain ⟨h1,h2⟩ := log_window y hy
  unfold delta
  apply (le_div_iff₀ (by linarith : 0 < Real.log y)).mpr
  calc
    _ ≤ 1/y^2*y := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 1/y := by field_simp
    _ ≤ _ := by linarith

def rare_drop_stmt : Prop :=
  ∀ {X : Type} (V : Traces X) (x : X) (y : ℝ), 2 ≤ y → V.Nonempty →
    (keep V x true).Nonempty → share V x < 1/y → 1 ≤ delta V x true y

theorem rare_drop : rare_drop_stmt := by
  intro X V x y hy hv h hs
  have hc : 0 < (V.card : ℝ) := by exact_mod_cast card_pos.mpr hv
  have ht : 0 < ((keep V x true).card : ℝ) := by exact_mod_cast card_pos.mpr h
  have hl := Real.log_le_log (div_pos ht hc) hs.le
  rw [Real.log_div ht.ne' hc.ne', one_div y, Real.log_inv] at hl
  have hp := (log_window y hy).1
  exact (le_div_iff₀ (show 0 < Real.log y by linarith)).mpr (by linarith)

def moment_step_stmt : Prop :=
  ∀ {X : Type} (V : Traces X) (x : X) (b : Bool) (y : ℝ), 2 ≤ y → V.Nonempty →
    (keep V x b).Nonempty →
    let t := 1/y^2
    mix (query y (share V x)) (Real.exp (if b then t else 0))
      (Real.exp ((if b then 0 else t) - delta V x b y)) ≤ Real.exp (4*t^2)

theorem moment_step : moment_step_stmt := by
  intro X V x b y hy hv h t
  have hy' : 0 < y := by linarith
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1/2 := by
    unfold t
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have he : 1 ≤ Real.exp (4*t^2) := Real.one_le_exp_iff.mpr (by positivity)
  have hn := drop_nonneg V x b y hy h
  rw [query, if_neg (not_lt.mpr hy)]
  by_cases hu : 1/y ≤ share V x
  · rw [if_pos hu]
    simp only [mix, sub_self, zero_mul, zero_add, one_mul]
    apply le_trans _ he
    apply Real.exp_le_one_iff.mpr
    cases b with
    | false => exact sub_nonpos.mpr (large_drop V x y hy hv h hu)
    | true => exact sub_nonpos.mpr hn
  · rw [if_neg hu, show 2/y^2 = 2*t by dsimp [t]; ring]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, if_false, Real.exp_zero]
      exact probe_moment t _ ht.le ht' hn
    | true =>
      simp only [if_true, zero_sub]
      exact (missed_moment t _ ht.le ht' (rare_drop V x y hy hv h (lt_of_not_ge hu))).trans he

def scale_mix_stmt : Prop :=
  ∀ p r s w z : ℝ, mix p (Real.exp r) (Real.exp s) ≤ Real.exp w →
  mix p (Real.exp (z+r)) (Real.exp (z+s)) ≤ Real.exp (z+w)

theorem scale_mix : scale_mix_stmt := by
  intro p r s w z h
  simp only [Real.exp_add]
  have hm := mul_le_mul_of_nonneg_left h (Real.exp_pos z).le
  unfold mix at *
  linarith

def threshold (z : ℝ) (m : ℕ) : ℝ := if z ≤ (m : ℝ) then 1 else 0

def tailReserve {X : Type} (y z : ℝ) (k : ℕ) (V : Traces X) (m : ℕ) : ℝ :=
  Real.exp ((1/y^2)*(m-z) + k*(4*(1/y^2)^2) + Real.log V.card / Real.log y)

def tail_valid_stmt : Prop :=
  ∀ {X : Type} (y z : ℝ), 2 ≤ y →
  Majorant (X := X) y (threshold z) (tailReserve y z)

theorem tail_valid : tail_valid_stmt := by
  intro X y z hy
  constructor
  · intro V hv m
    unfold threshold tailReserve
    split_ifs with h
    · have hv' : (1:ℝ) ≤ V.card := by exact_mod_cast card_pos.mpr hv
      have hl := Real.log_nonneg hv'
      have hp := Real.log_nonneg (by linarith : 1 ≤ y)
      have hd := sub_nonneg.mpr h
      apply Real.one_le_exp_iff.mpr
      positivity
    · positivity
  · intro k V m x b hv hb
    have hs := scale_mix _ _ _ _
      ((1/y^2)*(m-z) + k*(4*(1/y^2)^2) + Real.log V.card / Real.log y)
      (moment_step V x b y hy hv hb)
    cases b <;> simp only [tailReserve, delta, Bool.false_eq_true, if_false, if_true,
      Nat.cast_succ] at hs ⊢ <;> convert hs using 2 <;> first | ring1 | (congr 1; ring1)

def entropy_monotone_stmt : Prop :=
  ∀ n d w : ℝ, 0 < d → d ≤ w → w ≤ n →
  d*(1+Real.log (n/d)) ≤ w*(1+Real.log (n/w))

theorem entropy_monotone : entropy_monotone_stmt := by
  intro n d w hd hdw hn
  have hw := hd.trans_le hdw
  have hn' := hw.trans_le hn
  have h1 := Real.log_nonneg ((one_le_div hw).mpr hn)
  have h2 : d * Real.log (w/d) ≤ w-d := by
    calc
      _ ≤ d * (w/d - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) hd.le
      _ = _ := by field_simp
  have he : Real.log (n/d) = Real.log (n/w) + Real.log (w/d) := by
    rw [← Real.log_mul (by positivity) (by positivity), div_mul_div_cancel₀ hw.ne']
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_right hdw h1]

def confidence_scale_stmt : Prop :=
  ∀ y w n B ell k : ℝ, 2 ≤ y → 0 < w → ell ≤ w →
  w*y^4 = n → k ≤ n → B ≤ w*(1 + 4*Real.log y) →
  (1/y^2)*(0-11*(w*y^2)) + k*(4*(1/y^2)^2) + B/Real.log y ≤ -ell

theorem confidence_scale : confidence_scale_stmt := by
  intro y w n B ell k hy hw hell hn hk hb
  have hy' : 0 < y := by linarith
  have hl := (log_window y hy).1
  have hp : 0 < Real.log y := by linarith
  have hc : B/Real.log y ≤ 6*w := by
    apply (div_le_iff₀ hp).mpr
    nlinarith
  have he : k*(4*(1/y^2)^2) ≤ 4*w := by
    calc
      _ ≤ n*(4*(1/y^2)^2) := mul_le_mul_of_nonneg_right hk (by positivity)
      _ = _ := by rw [← hn]; field_simp
  have hneg : (1/y^2)*(0-11*(w*y^2)) = -11*w := by field_simp; ring
  linarith

def impossible_event_stmt : Prop :=
  ∀ {X : Type} (a : Labeler X) (y z : ℝ) (xs : List X) (F : Traces X),
  Probabilities a → F.Nonempty → (xs.length : ℝ) < z →
  play a y (threshold z) xs [] F F 0 ≤ 0

theorem impossible_event : impossible_event_stmt := by
  intro X a y z xs F ha hf h
  let B := fun (k : ℕ) (_ : Traces X) (m : ℕ) => threshold z (m+k)
  have hh : ∀ u v : ℕ, u ≤ v → threshold z u ≤ threshold z v := by
    intro u v huv
    have hc : (u : ℝ) ≤ v := by exact_mod_cast huv
    unfold threshold
    split_ifs <;> linarith
  have hb : Majorant y (threshold z) B := by
    constructor
    · intro V _ m; simp [B]
    intro k V m x b _ _
    obtain ⟨hp,hq⟩ := chance y (share V x)
    let Z := B (k+1) V m
    apply le_trans _ (show mix (query y (share V x)) Z Z ≤ Z by unfold mix; linarith)
    apply mix_bound _ _ _ _ _ hp hq
    · apply hh; split_ifs <;> omega
    · apply hh; split_ifs <;> omega
  simpa [B, threshold, not_le.mpr h] using
    play_bound a y (threshold z) B ha hb xs [] F F 0 hf (Subset.refl _)

def confidence_stmt : Prop :=
  ∀ {X : Type} (H : Set (X → Bool)) (d n : ℕ) (xs : List X)
    (a : Labeler X) (ell : ℝ), H.Nonempty → VCAtMost H d → 0 < d → d ≤ n →
    xs.length ≤ n → Probabilities a → 0 ≤ ell →
    let F := family H xs.toFinset
    let w := (d : ℝ)+ell
    play a (tuning n w) (threshold (11*Real.sqrt (w*n))) xs [] F F 0 ≤ Real.exp (-ell)

theorem confidence : confidence_stmt := by
  intro X H d n xs a ell hn hvc hd hdn hxs ha hell F w
  have hf : F.Nonempty := (actual_traces H xs.toFinset d hn hvc).1
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hd.trans_le hdn
  have hx : (xs.length : ℝ) ≤ n := by exact_mod_cast hxs
  have hdw : (d : ℝ) ≤ w := le_add_of_nonneg_right hell
  have hw := hd'.trans_le hdw
  let y := tuning n w
  obtain ⟨hy,he,he',hes⟩ := tuning_eq n w hn' hw
  change 0 < y at hy
  change y^4 = (n:ℝ)/w at he
  change w*y^4 = (n:ℝ) at he'
  change w*y^2 = Real.sqrt (w*n) at hes
  rw [← hes]
  by_cases h2 : 2 ≤ y
  · have hnw : w ≤ (n:ℝ) := by
      have h4 := one_le_pow₀ (show 1 ≤ y by linarith) (n := 4)
      nlinarith
    have hc := (log_growth H xs.toFinset d n hn hvc hd hdn
      ((List.toFinset_card_le _).trans hxs)).trans (entropy_monotone n d w hd' hdw hnw)
    rw [← he, Real.log_pow] at hc
    norm_num at hc
    have hel : ell ≤ w := le_add_of_nonneg_left hd'.le
    apply (play_bound a y _ _ ha (tail_valid y (11*(w*y^2)) h2)
      xs [] F F 0 hf (Subset.refl _)).trans
    unfold tailReserve
    rw [Nat.cast_zero]
    exact Real.exp_le_exp.mpr (confidence_scale y w n _ ell _ h2 hw hel he' hx hc)
  · have hsq : y^2 < 11 := by nlinarith
    have hm : (xs.length : ℝ) < 11*(w*y^2) := by
      apply lt_of_le_of_lt hx
      calc
        (n : ℝ) = y^2*(w*y^2) := by rw [← he']; ring
        _ < _ := mul_lt_mul_of_pos_right hsq (by positivity)
    exact (impossible_event a y _ xs F ha hf hm).trans (Real.exp_pos _).le

/-! Lower bounds with the learner choosing the order. A deterministic
strategy may depend on every selected site and every available answer.
For a randomized strategy these lemmas may be applied after fixing its tape. -/

abbrev Observed (X : Type) := List (X × Option Bool)
abbrev Strategy (X : Type) := Observed X → X × Bool
abbrev Path (X : Type) := List (X × Bool)

def answer {X : Type} (R : Finset X) (a : X × Bool) : X × Option Bool :=
  (a.1, if a.2 then some (yesBit a.1 R) else none)

def path {X : Type} (s : Strategy X) (R : Finset X) : ℕ → Observed X → Path X
  | 0, _ => []
  | n+1, h => s h :: path s R n (answer R (s h) :: h)

def tasted {X : Type} : Path X → Finset X
  | [] => ∅
  | a::p => if a.2 then insert a.1 (tasted p) else tasted p

def cost {X : Type} (R : Finset X) : Path X → ℕ
  | [] => 0
  | a::p => (if yesBit a.1 R = a.2 then 0 else 1) + cost R p

def mass {X : Type} (R : Finset X) : Path X → ℕ
  | [] => 0
  | a::p => (if a.1 ∈ R then 1 else 0) + mass R p

def same_path_stmt : Prop :=
  ∀ {X : Type} (s : Strategy X) (R : Finset X) (n : ℕ) (h : Observed X),
    Disjoint R (tasted (path s ∅ n h)) → path s R n h = path s ∅ n h

theorem same_path : same_path_stmt := by
  intro X s R n
  induction n with
  | zero => intro h _; rfl
  | succ n ih =>
    intro h hd
    rw [path, tasted] at hd
    rw [path, path]
    have htail : Disjoint R (tasted (path s ∅ n (answer ∅ (s h)::h))) := by
      split_ifs at hd
      · exact Disjoint.mono_right (subset_insert _ _) hd
      · exact hd
    have he : answer R (s h) = answer ∅ (s h) := by
      unfold answer
      split_ifs with ht
      · rw [if_pos ht] at hd
        have hn : (s h).1 ∉ R := fun ha => disjoint_left.mp hd ha (mem_insert_self _ _)
        simp [yesBit, hn]
      · rfl
    rw [he, ih _ htail]

def null_charge_stmt : Prop := ∀ {X : Type} (p : Path X), (tasted p).card ≤ cost ∅ p

theorem null_charge : null_charge_stmt := by
  intro X p
  induction p with
  | nil => simp [tasted,cost]
  | cons a p ih =>
    rcases a with ⟨x,b⟩
    cases b <;> simp [tasted, cost, yesBit]
    · exact ih
    · have he := card_insert_le x (tasted p)
      omega

def unseen_charge_stmt : Prop :=
  ∀ {X : Type} (R : Finset X) (p : Path X), Disjoint R (tasted p) → mass R p ≤ cost R p

theorem unseen_charge : unseen_charge_stmt := by
  intro X R p
  induction p with
  | nil => intro _; exact le_rfl
  | cons a p ih =>
    intro hd
    rcases a with ⟨x,b⟩
    cases b with
    | false =>
      have hm := ih hd
      by_cases h : x ∈ R <;> simp [mass, cost, yesBit, h, hm]
    | true =>
      have hx : x ∉ R := fun h => disjoint_left.mp hd h (mem_insert_self _ _)
      have hm := ih (Disjoint.mono_right (subset_insert _ _) hd)
      simp [mass, cost, yesBit, hx]
      omega

def null_obstruction_stmt : Prop :=
  ∀ {X : Type} (s : Strategy X) (n b : ℕ) (F : Traces X), ∅ ∈ F →
  (∀ t : Finset X, t.card < b → ∃ R ∈ F, Disjoint R t ∧ b ≤ mass R (path s ∅ n [])) →
  ∃ R ∈ F, b ≤ cost R (path s R n [])

theorem null_obstruction : null_obstruction_stmt := by
  intro X s n b F hf h
  by_cases hc : b ≤ cost ∅ (path s ∅ n [])
  · exact ⟨∅,hf,hc⟩
  obtain ⟨R, hr, hd, hm⟩ := h _ (lt_of_le_of_lt (null_charge _) (lt_of_not_ge hc))
  refine ⟨R,hr,?_⟩
  rw [same_path s R n [] hd]
  exact hm.trans (unseen_charge R _ hd)

def truncated {X : Type} (s : Strategy X) (n a : ℕ) (R : Finset X) :=
  min a (cost R (path s R n []))

def singleton_cost_stmt : Prop :=
  ∀ {X : Type} (s : Strategy X) (n a : ℕ) (x : X),
    a ≤ mass {x} (path s ∅ n []) → x ∉ tasted (path s ∅ n []) →
    truncated s n a {x} = a

theorem singleton_cost : singleton_cost_stmt := by
  intro X s n a x hm hx
  have hd : Disjoint {x} (tasted (path s ∅ n [])) := disjoint_singleton_left.mpr hx
  unfold truncated
  rw [same_path s {x} n [] hd]
  exact min_eq_left (hm.trans (unseen_charge _ _ hd))

/- Twice the number of sites times the prior mean of the truncated cost.
The first term covers the zero target, the sum covers the singletons. -/
def star_mean_stmt : Prop :=
  ∀ {X : Type} (s : Strategy X) (n : ℕ) (S : Finset X),
  (∀ x ∈ S, S.card ≤ mass {x} (path s ∅ n [])) →
  S.card*S.card ≤ S.card*truncated s n S.card ∅ +
    ∑ x ∈ S, truncated s n S.card {x}

theorem star_mean : star_mean_stmt := by
  intro X s n S hm
  let T := tasted (path s ∅ n [])
  have hq : (S ∩ T).card ≤ truncated s n S.card ∅ :=
    le_min (card_le_card inter_subset_left)
      ((card_le_card inter_subset_right).trans (null_charge _))
  have hr : (S \ T).card*S.card ≤ ∑ x ∈ S, truncated s n S.card {x} := by
    calc
      _ = ∑ _ ∈ S \ T, S.card := by simp
      _ = ∑ x ∈ S \ T, truncated s n S.card {x} := by
        apply sum_congr rfl
        intro x hx
        obtain ⟨hs, ht⟩ := mem_sdiff.mp hx
        exact (singleton_cost s n S.card x (hm x hs) ht).symm
      _ ≤ _ := sum_le_sum_of_subset sdiff_subset
  calc
    _ = ((S ∩ T).card+(S \ T).card)*S.card := by rw [card_inter_add_card_sdiff]
    _ = S.card*(S ∩ T).card + (S \ T).card*S.card := by ring
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left _ hq) hr

/- A concrete nonempty game in which the announced-order rule and the
hidden-label model both have a positive expected loss. -/
def one_round_stmt : Prop :=
  ∀ {X : Type} (x : X) (p : ℝ), 0 ≤ p → p ≤ 1 →
  let V : Traces X := {∅,{x}}
  play (fun _ _ => p) 2 mistakes [x] [] V V 0 = 1-p

theorem one_round : one_round_stmt := by
  intro X x p _ _ V
  have ht : keep V x true = {{x}} := by
    ext s
    simp only [keep, V, mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h|h,hb⟩
      · simp [h, yesBit] at hb
      · exact h
    · rintro rfl
      simp [yesBit]
  have hf : keep V x false = {∅} := by
    ext s
    simp only [keep, V, mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h|h,hb⟩
      · exact h
      · simp [h, yesBit] at hb
    · rintro rfl
      simp [yesBit]
  have hc : V.card = 2 := by
    have hn : (∅ : Finset X) ∉ ({{x}} : Traces X) := by
      intro h
      have he := mem_singleton.mp h
      exact notMem_empty x (he.symm ▸ mem_singleton_self x)
    dsimp [V]
    rw [card_insert_of_notMem hn, card_singleton]
  norm_num [play,chooseTruth,share,ht,hf,hc,query,mix,mistakes]

end

end AdaptiveTasting

-- Public statement comparisons and dependency reports.
example : AdaptiveTasting.split_size_stmt := AdaptiveTasting.split_size
#print axioms AdaptiveTasting.split_size
example : AdaptiveTasting.union_small_stmt := AdaptiveTasting.union_small
#print axioms AdaptiveTasting.union_small
example : AdaptiveTasting.inter_shatter_stmt := AdaptiveTasting.inter_shatter
#print axioms AdaptiveTasting.inter_shatter
example : AdaptiveTasting.weighted_growth_stmt := AdaptiveTasting.weighted_growth
#print axioms AdaptiveTasting.weighted_growth
example : AdaptiveTasting.actual_traces_stmt := AdaptiveTasting.actual_traces
#print axioms AdaptiveTasting.actual_traces
example : AdaptiveTasting.log_growth_stmt := AdaptiveTasting.log_growth
#print axioms AdaptiveTasting.log_growth
example : AdaptiveTasting.chance_stmt := AdaptiveTasting.chance
#print axioms AdaptiveTasting.chance
example : AdaptiveTasting.log_window_stmt := AdaptiveTasting.log_window
#print axioms AdaptiveTasting.log_window
example : AdaptiveTasting.scale_window_stmt := AdaptiveTasting.scale_window
#print axioms AdaptiveTasting.scale_window
example : AdaptiveTasting.negative_cost_stmt := AdaptiveTasting.negative_cost
#print axioms AdaptiveTasting.negative_cost
example : AdaptiveTasting.positive_cost_stmt := AdaptiveTasting.positive_cost
#print axioms AdaptiveTasting.positive_cost
example : AdaptiveTasting.split_card_stmt := AdaptiveTasting.split_card
#print axioms AdaptiveTasting.split_card
example : AdaptiveTasting.share_split_stmt := AdaptiveTasting.share_split
#print axioms AdaptiveTasting.share_split
example : AdaptiveTasting.consistent_split_stmt := AdaptiveTasting.consistent_split
#print axioms AdaptiveTasting.consistent_split
example : AdaptiveTasting.mix_bound_stmt := AdaptiveTasting.mix_bound
#print axioms AdaptiveTasting.mix_bound
example : AdaptiveTasting.truth_bound_stmt := AdaptiveTasting.truth_bound
#print axioms AdaptiveTasting.truth_bound
example : AdaptiveTasting.keep_mono_stmt := AdaptiveTasting.keep_mono
#print axioms AdaptiveTasting.keep_mono
example : AdaptiveTasting.play_mono_stmt := AdaptiveTasting.play_mono
#print axioms AdaptiveTasting.play_mono
example : AdaptiveTasting.play_bound_stmt := AdaptiveTasting.play_bound
#print axioms AdaptiveTasting.play_bound
example : AdaptiveTasting.trivial_cost_stmt := AdaptiveTasting.trivial_cost
#print axioms AdaptiveTasting.trivial_cost
example : AdaptiveTasting.reserve_valid_stmt := AdaptiveTasting.reserve_valid
#print axioms AdaptiveTasting.reserve_valid
example : AdaptiveTasting.adaptive_potential_stmt := AdaptiveTasting.adaptive_potential
#print axioms AdaptiveTasting.adaptive_potential
example : AdaptiveTasting.tuning_eq_stmt := AdaptiveTasting.tuning_eq
#print axioms AdaptiveTasting.tuning_eq
example : AdaptiveTasting.tuning_cost_stmt := AdaptiveTasting.tuning_cost
#print axioms AdaptiveTasting.tuning_cost
example : AdaptiveTasting.solution_stmt := AdaptiveTasting.solution
#print axioms AdaptiveTasting.solution
example : AdaptiveTasting.exp_short_stmt := AdaptiveTasting.exp_short
#print axioms AdaptiveTasting.exp_short
example : AdaptiveTasting.missed_moment_stmt := AdaptiveTasting.missed_moment
#print axioms AdaptiveTasting.missed_moment
example : AdaptiveTasting.probe_moment_stmt := AdaptiveTasting.probe_moment
#print axioms AdaptiveTasting.probe_moment
example : AdaptiveTasting.drop_nonneg_stmt := AdaptiveTasting.drop_nonneg
#print axioms AdaptiveTasting.drop_nonneg
example : AdaptiveTasting.large_drop_stmt := AdaptiveTasting.large_drop
#print axioms AdaptiveTasting.large_drop
example : AdaptiveTasting.rare_drop_stmt := AdaptiveTasting.rare_drop
#print axioms AdaptiveTasting.rare_drop
example : AdaptiveTasting.moment_step_stmt := AdaptiveTasting.moment_step
#print axioms AdaptiveTasting.moment_step
example : AdaptiveTasting.scale_mix_stmt := AdaptiveTasting.scale_mix
#print axioms AdaptiveTasting.scale_mix
example : AdaptiveTasting.tail_valid_stmt := AdaptiveTasting.tail_valid
#print axioms AdaptiveTasting.tail_valid
example : AdaptiveTasting.entropy_monotone_stmt := AdaptiveTasting.entropy_monotone
#print axioms AdaptiveTasting.entropy_monotone
example : AdaptiveTasting.confidence_scale_stmt := AdaptiveTasting.confidence_scale
#print axioms AdaptiveTasting.confidence_scale
example : AdaptiveTasting.impossible_event_stmt := AdaptiveTasting.impossible_event
#print axioms AdaptiveTasting.impossible_event
example : AdaptiveTasting.confidence_stmt := AdaptiveTasting.confidence
#print axioms AdaptiveTasting.confidence
example : AdaptiveTasting.same_path_stmt := AdaptiveTasting.same_path
#print axioms AdaptiveTasting.same_path
example : AdaptiveTasting.null_charge_stmt := AdaptiveTasting.null_charge
#print axioms AdaptiveTasting.null_charge
example : AdaptiveTasting.unseen_charge_stmt := AdaptiveTasting.unseen_charge
#print axioms AdaptiveTasting.unseen_charge
example : AdaptiveTasting.null_obstruction_stmt := AdaptiveTasting.null_obstruction
#print axioms AdaptiveTasting.null_obstruction
example : AdaptiveTasting.singleton_cost_stmt := AdaptiveTasting.singleton_cost
#print axioms AdaptiveTasting.singleton_cost
example : AdaptiveTasting.star_mean_stmt := AdaptiveTasting.star_mean
#print axioms AdaptiveTasting.star_mean
example : AdaptiveTasting.one_round_stmt := AdaptiveTasting.one_round
#print axioms AdaptiveTasting.one_round

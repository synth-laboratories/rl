import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace FrontierRL.DelayCapacity559

open MeasureTheory Finset

noncomputable section

-- Section 1: Exact Protocol and Deterministic Learners

abbrev Feedback := List (ℕ × ℝ)
abbrev StepRecord (K : ℕ) := Fin K × Bool × Feedback
abbrev History (K : ℕ) := List (StepRecord K)
abbrev DetPolicy (K : ℕ) := History K → Fin K × Bool

def ValidLoss {K : ℕ} (ℓ : ℕ → Fin K → ℝ) : Prop :=
  ∀ t a, 0 ≤ ℓ t a ∧ ℓ t a ≤ 1

def totalDelay (d : ℕ → ℕ) (T : ℕ) : ℕ :=
  ∑ t ∈ Finset.range T, d t

-- Exact 0-indexed protocol execution:
-- Starts with an empty tracking set; at round t chooses (arm, admit) from history of length t;
-- new admissions precede same-round releases at the end of round t;
-- admitted index u is released at the end of round u + d u with (u, ℓ u (arm u)).
def runDet {K : ℕ} (step : DetPolicy K) (ℓ : ℕ → Fin K → ℝ) (d : ℕ → ℕ) : ℕ → History K
  | 0 => []
  | t + 1 =>
      let h := runDet step ℓ d t
      let act := step h
      let prevFb := (List.range t).filterMap (fun u =>
        match h[u]? with
        | some (a, true, _) => if u + d u = t then some (u, ℓ u a) else none
        | _ => none)
      let curFb := if act.2 = true ∧ d t = 0 then [(t, ℓ t act.1)] else []
      h ++ [(act.1, act.2, prevFb ++ curFb)]

def detArm {K : ℕ} (step : DetPolicy K) (ℓ : ℕ → Fin K → ℝ) (d : ℕ → ℕ) (t : ℕ) : Fin K :=
  (step (runDet step ℓ d t)).1

def detAdmit {K : ℕ} (step : DetPolicy K) (ℓ : ℕ → Fin K → ℝ) (d : ℕ → ℕ) (t : ℕ) : Bool :=
  (step (runDet step ℓ d t)).2

def detFeedback {K : ℕ} (step : DetPolicy K) (ℓ : ℕ → Fin K → ℝ) (d : ℕ → ℕ) (t : ℕ) : Feedback :=
  (List.range (t + 1)).filterMap (fun u =>
    if detAdmit step ℓ d u = true ∧ u + d u = t then
      some (u, ℓ u (detArm step ℓ d u))
    else none)

lemma runDet_length {K : ℕ} (step : DetPolicy K) (ℓ : ℕ → Fin K → ℝ) (d : ℕ → ℕ) (t : ℕ) :
    (runDet step ℓ d t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [runDet, ih]

lemma runDet_spec {K : ℕ} (step : DetPolicy K) (ℓ : ℕ → Fin K → ℝ) (d : ℕ → ℕ) (t : ℕ) :
    (∀ u < t, (runDet step ℓ d t)[u]? =
      some (detArm step ℓ d u, detAdmit step ℓ d u, detFeedback step ℓ d u)) ∧
    runDet step ℓ d (t + 1) =
      runDet step ℓ d t ++ [(detArm step ℓ d t, detAdmit step ℓ d t, detFeedback step ℓ d t)] := by
  induction t with
  | zero =>
    constructor
    · intro u hu
      omega
    · simp only [runDet, List.range_zero, List.filterMap_nil, List.nil_append,
        detArm, detAdmit, detFeedback, Nat.zero_add, List.range_one, List.filterMap_cons,
        List.filterMap_nil]
      split_ifs <;> rfl
  | succ t ih =>
    obtain ⟨ih_get, ih_succ⟩ := ih
    have hget : ∀ u < t + 1, (runDet step ℓ d (t + 1))[u]? =
        some (detArm step ℓ d u, detAdmit step ℓ d u, detFeedback step ℓ d u) := by
      intro u hu
      rw [ih_succ]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hu) with hlt | rfl
      · rw [List.getElem?_append_left (by rw [runDet_length]; exact hlt)]
        exact ih_get u hlt
      · rw [List.getElem?_append_right (by rw [runDet_length])]
        simp [runDet_length]
    refine ⟨hget, ?_⟩
    have hfb_eq :
        (List.range (t + 1)).filterMap (fun u =>
          match (runDet step ℓ d (t + 1))[u]? with
          | some (a, true, _) => if u + d u = t + 1 then some (u, ℓ u a) else none
          | _ => none) ++
        (if detAdmit step ℓ d (t + 1) = true ∧ d (t + 1) = 0 then
          [(t + 1, ℓ (t + 1) (detArm step ℓ d (t + 1)))]
         else []) = detFeedback step ℓ d (t + 1) := by
      unfold detFeedback
      conv_rhs => rw [List.range_succ, List.filterMap_append]
      congr 1
      · apply List.filterMap_congr
        intro u hu
        have hult : u < t + 1 := List.mem_range.mp hu
        rw [hget u hult]
        cases detAdmit step ℓ d u <;> simp
      · simp only [List.filterMap_cons, List.filterMap_nil, Nat.add_eq_left]
        split_ifs <;> rfl
    conv_lhs => unfold runDet
    exact congrArg (fun fb => runDet step ℓ d (t + 1) ++
      [(detArm step ℓ d (t + 1), detAdmit step ℓ d (t + 1), fb)]) hfb_eq

lemma runDet_succ_eq {K : ℕ} (step : DetPolicy K) (ℓ : ℕ → Fin K → ℝ) (d : ℕ → ℕ) (t : ℕ) :
    runDet step ℓ d (t + 1) =
      runDet step ℓ d t ++ [(detArm step ℓ d t, detAdmit step ℓ d t, detFeedback step ℓ d t)] :=
  (runDet_spec step ℓ d t).2

-- Occupied slots at the start of round t (prior to round-t admission and end-of-round releases).
def occupiedSet {K : ℕ} (step : DetPolicy K) (ℓ : ℕ → Fin K → ℝ) (d : ℕ → ℕ) (t : ℕ) : Finset ℕ :=
  (Finset.range t).filter (fun u => detAdmit step ℓ d u = true ∧ t ≤ u + d u)

def occupiedAt {K : ℕ} (step : DetPolicy K) (ℓ : ℕ → Fin K → ℝ) (d : ℕ → ℕ) (t : ℕ) : ℕ :=
  (occupiedSet step ℓ d t).card

-- A deterministic learner respecting the hard tracking cap C on every actual valid protocol run.
structure DetLearner (K C : ℕ) where
  step : DetPolicy K
  cap_respect : ∀ (ℓ : ℕ → Fin K → ℝ) (d : ℕ → ℕ), ValidLoss ℓ →
    ∀ t : ℕ, C ≤ occupiedAt step ℓ d t → detAdmit step ℓ d t = false

lemma occupiedAt_succ_le {K : ℕ} (step : DetPolicy K) (ℓ : ℕ → Fin K → ℝ) (d : ℕ → ℕ) (t : ℕ) :
    occupiedAt step ℓ d (t + 1) ≤
      occupiedAt step ℓ d t + (if detAdmit step ℓ d t = true then 1 else 0) := by
  unfold occupiedAt occupiedSet
  have hsub :
      (Finset.range (t + 1)).filter (fun u => detAdmit step ℓ d u = true ∧ t + 1 ≤ u + d u) ⊆
        (Finset.range t).filter (fun u => detAdmit step ℓ d u = true ∧ t ≤ u + d u) ∪
          (if detAdmit step ℓ d t = true then {t} else ∅) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_range] at hu
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hu.1) with hlt | rfl
    · apply Finset.mem_union_left
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨hlt, hu.2.1, Nat.le_of_succ_le hu.2.2⟩
    · apply Finset.mem_union_right
      simp [hu.2.1]
  calc
    ((Finset.range (t + 1)).filter (fun u => detAdmit step ℓ d u = true ∧ t + 1 ≤ u + d u)).card
        ≤ ((Finset.range t).filter (fun u => detAdmit step ℓ d u = true ∧ t ≤ u + d u) ∪
            (if detAdmit step ℓ d t = true then {t} else ∅)).card := Finset.card_le_card hsub
    _ ≤ ((Finset.range t).filter (fun u => detAdmit step ℓ d u = true ∧ t ≤ u + d u)).card +
          (if detAdmit step ℓ d t = true then ({t} : Finset ℕ) else ∅).card :=
        Finset.card_union_le _ _
    _ = ((Finset.range t).filter (fun u => detAdmit step ℓ d u = true ∧ t ≤ u + d u)).card +
          (if detAdmit step ℓ d t = true then 1 else 0) := by
        split_ifs <;> simp

lemma detLearner_occupied_le {K C : ℕ} (L : DetLearner K C)
    {ℓ : ℕ → Fin K → ℝ} (hℓ : ValidLoss ℓ) (d : ℕ → ℕ) (t : ℕ) :
    occupiedAt L.step ℓ d t ≤ C ∧
      occupiedAt L.step ℓ d t + (if detAdmit L.step ℓ d t = true then 1 else 0) ≤ C := by
  have step_bound : ∀ n, occupiedAt L.step ℓ d n ≤ C →
      occupiedAt L.step ℓ d n + (if detAdmit L.step ℓ d n = true then 1 else 0) ≤ C := by
    intro n hn
    by_cases hlt : occupiedAt L.step ℓ d n < C
    · split_ifs <;> omega
    · have hge : C ≤ occupiedAt L.step ℓ d n := Nat.le_of_not_lt hlt
      have hfalse := L.cap_respect ℓ d hℓ n hge
      simp [hfalse, hn]
  induction t with
  | zero =>
    have h0 : occupiedAt L.step ℓ d 0 = 0 := by simp [occupiedAt, occupiedSet]
    exact ⟨by omega, step_bound 0 (by omega)⟩
  | succ t ih =>
    have hle : occupiedAt L.step ℓ d (t + 1) ≤ C :=
      le_trans (occupiedAt_succ_le L.step ℓ d t) ih.2
    exact ⟨hle, step_bound (t + 1) hle⟩

def cumLoss {K : ℕ} (step : DetPolicy K) (ℓ : ℕ → Fin K → ℝ) (d : ℕ → ℕ) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, ℓ t (detArm step ℓ d t)

def armCumLoss {K : ℕ} (ℓ : ℕ → Fin K → ℝ) (T : ℕ) (a : Fin K) : ℝ :=
  ∑ t ∈ Finset.range T, ℓ t a

def bestArmLoss {K : ℕ} (hK : 0 < K) (ℓ : ℕ → Fin K → ℝ) (T : ℕ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩) (armCumLoss ℓ T)

def detRegret {K : ℕ} (hK : 0 < K) (step : DetPolicy K)
    (ℓ : ℕ → Fin K → ℝ) (d : ℕ → ℕ) (T : ℕ) : ℝ :=
  cumLoss step ℓ d T - bestArmLoss hK ℓ T

-- Indicator loss: arm j has loss 0, every other arm has loss 1.
def indicatorLoss {K : ℕ} (j : Fin K) : ℕ → Fin K → ℝ :=
  fun _ a => if a = j then 0 else 1

lemma indicatorLoss_valid {K : ℕ} (j : Fin K) : ValidLoss (indicatorLoss j) := by
  intro t a
  unfold indicatorLoss
  split_ifs <;> norm_num

lemma bestArmLoss_indicatorLoss {K : ℕ} (hK : 0 < K) (j : Fin K) (T : ℕ) :
    bestArmLoss hK (indicatorLoss j) T = 0 := by
  apply le_antisymm
  · have hle : bestArmLoss hK (indicatorLoss j) T ≤ armCumLoss (indicatorLoss j) T j :=
      Finset.inf'_le (armCumLoss (indicatorLoss j) T) (Finset.mem_univ j)
    have hj0 : armCumLoss (indicatorLoss j) T j = 0 := by
      simp [armCumLoss, indicatorLoss]
    linarith
  · apply Finset.le_inf'
    intro a _
    apply Finset.sum_nonneg
    intro t _
    exact (indicatorLoss_valid j t a).1

lemma detRegret_indicatorLoss {K : ℕ} (hK : 0 < K) (step : DetPolicy K)
    (j : Fin K) (d : ℕ → ℕ) (T : ℕ) :
    detRegret hK step (indicatorLoss j) d T = cumLoss step (indicatorLoss j) d T := by
  simp [detRegret, bestArmLoss_indicatorLoss]

lemma detRegret_indicatorLoss_nonneg {K : ℕ} (hK : 0 < K) (step : DetPolicy K)
    (j : Fin K) (d : ℕ → ℕ) (T : ℕ) :
    0 ≤ detRegret hK step (indicatorLoss j) d T := by
  rw [detRegret_indicatorLoss]
  apply Finset.sum_nonneg
  intro t _
  exact (indicatorLoss_valid j t _).1

-- Section 2: Silent Execution, Capacity Budget, Pigeonhole, and Zero-Feedback Coupling

def runSilent {K : ℕ} (step : DetPolicy K) : ℕ → History K
  | 0 => []
  | t + 1 =>
      let h := runSilent step t
      let act := step h
      h ++ [(act.1, act.2, [])]

def silentArm {K : ℕ} (step : DetPolicy K) (t : ℕ) : Fin K :=
  (step (runSilent step t)).1

def silentAdmit {K : ℕ} (step : DetPolicy K) (t : ℕ) : Bool :=
  (step (runSilent step t)).2

lemma silent_eq_allLongDelay {K : ℕ} (step : DetPolicy K) (ℓ : ℕ → Fin K → ℝ)
    (T : ℕ) : ∀ t ≤ T, runDet step ℓ (fun _ => T) t = runSilent step t := by
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    have ht_lt : t < T := Nat.lt_of_succ_le ht
    have hprev : runDet step ℓ (fun _ => T) t = runSilent step t := ih (Nat.le_of_lt ht_lt)
    have hfb : detFeedback step ℓ (fun _ => T) t = [] := by
      unfold detFeedback
      apply List.filterMap_eq_nil_iff.mpr
      intro u _
      have hne : u + T ≠ t := by omega
      simp [hne]
    rw [runDet_succ_eq, hfb, runSilent]
    simp [detArm, detAdmit, hprev]

lemma silent_admit_card_le_cap {K C : ℕ} (L : DetLearner K C) (T : ℕ) :
    ((Finset.range T).filter (fun t => silentAdmit L.step t = true)).card ≤ C := by
  let ℓ0 : ℕ → Fin K → ℝ := fun _ _ => 0
  have hℓ0 : ValidLoss ℓ0 := fun _ _ => ⟨le_rfl, zero_le_one⟩
  have hset :
      (Finset.range T).filter (fun t => silentAdmit L.step t = true) =
        occupiedSet L.step ℓ0 (fun _ => T) T := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_range, occupiedSet]
    constructor
    · intro ⟨hu, hadm⟩
      refine ⟨hu, ?_, by omega⟩
      have heq := silent_eq_allLongDelay L.step ℓ0 T u (Nat.le_of_lt hu)
      simpa [detAdmit, silentAdmit, heq] using hadm
    · intro ⟨hu, hadm, _⟩
      refine ⟨hu, ?_⟩
      have heq := silent_eq_allLongDelay L.step ℓ0 T u (Nat.le_of_lt hu)
      simpa [detAdmit, silentAdmit, heq] using hadm
  rw [hset]
  exact (detLearner_occupied_le L hℓ0 (fun _ => T) T).1

-- Disjoint blocks B_k = [T k, T (k+1)) and quiet blocks with zero silent admissions.
def quietBlocks {K : ℕ} (step : DetPolicy K) (T : ℕ → ℕ) (M : ℕ) : Finset (Fin M) :=
  Finset.univ.filter (fun k : Fin M => ∀ u, T k.1 ≤ u → u < T (k.1 + 1) → silentAdmit step u = false)

lemma schedule_mono {T : ℕ → ℕ} {M : ℕ} (hT : ∀ k < M, T k < T (k + 1)) :
    ∀ a b, a ≤ b → b ≤ M → T a ≤ T b := by
  intro a b hab hb
  induction b with
  | zero =>
    have ha : a = 0 := Nat.le_zero.mp hab
    subst ha
    exact le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have ha_le : a ≤ b := Nat.lt_succ_iff.mp hlt
      exact le_trans (ih ha_le (Nat.le_of_succ_le hb)) (Nat.le_of_lt (hT b (Nat.lt_of_succ_le hb)))

lemma quietBlocks_card_ge {K C : ℕ} (L : DetLearner K C) (T : ℕ → ℕ) (M : ℕ)
    (hT : ∀ k < M, T k < T (k + 1)) :
    M ≤ (quietBlocks L.step T M).card + C := by
  classical
  let noisy : Finset (Fin M) := Finset.univ \ quietBlocks L.step T M
  have hpart : (quietBlocks L.step T M).card + noisy.card = M := by
    have hsub : quietBlocks L.step T M ⊆ Finset.univ := Finset.subset_univ _
    have h := Finset.card_sdiff_add_card_eq_card hsub
    simpa [noisy, add_comm] using h
  have hex : ∀ k : Fin M, k ∈ noisy →
      ∃ u, T k.1 ≤ u ∧ u < T (k.1 + 1) ∧ silentAdmit L.step u = true := by
    intro k hk
    have hnot : k ∉ quietBlocks L.step T M := (Finset.mem_sdiff.mp hk).2
    simp only [quietBlocks, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hnot
    obtain ⟨u, h1, h2, h3⟩ := hnot
    refine ⟨u, h1, h2, ?_⟩
    cases hval : silentAdmit L.step u
    · exact (h3 hval).elim
    · rfl
  let witness : Fin M → ℕ := fun k =>
    if hk : k ∈ noisy then Classical.choose (hex k hk) else 0
  have hw_spec : ∀ k (hk : k ∈ noisy),
      T k.1 ≤ witness k ∧ witness k < T (k.1 + 1) ∧ silentAdmit L.step (witness k) = true := by
    intro k hk
    simpa [witness, hk] using Classical.choose_spec (hex k hk)
  have hnoisy_le : noisy.card ≤ ((Finset.range (T M)).filter (fun u => silentAdmit L.step u = true)).card := by
    refine Finset.card_le_card_of_injOn witness ?_ ?_
    · intro k hk
      obtain ⟨_, hlt, hadm⟩ := hw_spec k hk
      have hTM : T (k.1 + 1) ≤ T M := schedule_mono hT (k.1 + 1) M (Nat.succ_le_of_lt k.2) le_rfl
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      exact ⟨lt_of_lt_of_le hlt hTM, hadm⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      obtain ⟨h1l, h1u, _⟩ := hw_spec k₁ hk₁
      obtain ⟨h2l, h2u, _⟩ := hw_spec k₂ hk₂
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hle := schedule_mono hT (k₁.1 + 1) k₂.1 (Nat.succ_le_of_lt hlt) (Nat.le_of_lt k₂.2)
        omega
      · have hle := schedule_mono hT (k₂.1 + 1) k₁.1 (Nat.succ_le_of_lt hgt) (Nat.le_of_lt k₁.2)
        omega
  have hcap := silent_admit_card_le_cap L (T M)
  omega

-- Primary block delay (d_t = T_k for t < T_prev, 0 otherwise) and strict arrival variant (d_t = T_k - 1 - t).
def blockDelay (T_prev T_k : ℕ) : ℕ → ℕ :=
  fun t => if t < T_prev then T_k else 0

def strictBlockDelay (T_prev T_k : ℕ) : ℕ → ℕ :=
  fun t => if t < T_prev then T_k - 1 - t else 0

lemma zero_feedback_coupling {K : ℕ} (step : DetPolicy K)
    (T_prev T_k : ℕ) (ℓ : ℕ → Fin K → ℝ)
    (hquiet : ∀ u, T_prev ≤ u → u < T_k → silentAdmit step u = false) :
    ∀ t ≤ T_k, runDet step ℓ (blockDelay T_prev T_k) t = runSilent step t := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro ht
    cases t with
    | zero => rfl
    | succ t =>
      have ht_lt : t < T_k := Nat.lt_of_succ_le ht
      have hprev : runDet step ℓ (blockDelay T_prev T_k) t = runSilent step t :=
        ih t (Nat.lt_succ_self t) (Nat.le_of_lt ht_lt)
      have hfb : detFeedback step ℓ (blockDelay T_prev T_k) t = [] := by
        unfold detFeedback
        apply List.filterMap_eq_nil_iff.mpr
        intro u hu
        have hu_le : u ≤ t := Nat.lt_succ_iff.mp (List.mem_range.mp hu)
        have hu_lt : u < T_k := lt_of_le_of_lt hu_le ht_lt
        have hrun_u : runDet step ℓ (blockDelay T_prev T_k) u = runSilent step u := by
          rcases Nat.lt_or_eq_of_le hu_le with hlt | rfl
          · exact ih u (Nat.lt_succ_of_lt hlt) (Nat.le_of_lt hu_lt)
          · exact hprev
        by_cases hlt : u < T_prev
        · have hne : u + blockDelay T_prev T_k u ≠ t := by
            simp only [blockDelay, hlt, ↓reduceIte]
            omega
          simp [hne]
        · have hge : T_prev ≤ u := Nat.le_of_not_lt hlt
          have hadm : detAdmit step ℓ (blockDelay T_prev T_k) u = false := by
            simpa [detAdmit, silentAdmit, hrun_u] using hquiet u hge hu_lt
          simp [hadm]
      rw [runDet_succ_eq, hfb, runSilent]
      simp [detArm, detAdmit, hprev]

lemma zero_feedback_coupling_strict {K : ℕ} (step : DetPolicy K)
    (T_prev T_k : ℕ) (ℓ : ℕ → Fin K → ℝ)
    (hquiet : ∀ u, T_prev ≤ u → u < T_k → silentAdmit step u = false) :
    ∀ t < T_k, runDet step ℓ (strictBlockDelay T_prev T_k) t = runSilent step t := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro ht
    cases t with
    | zero => rfl
    | succ t =>
      have ht_lt : t < T_k := Nat.lt_of_succ_lt ht
      have hprev : runDet step ℓ (strictBlockDelay T_prev T_k) t = runSilent step t :=
        ih t (Nat.lt_succ_self t) ht_lt
      have hfb : detFeedback step ℓ (strictBlockDelay T_prev T_k) t = [] := by
        unfold detFeedback
        apply List.filterMap_eq_nil_iff.mpr
        intro u hu
        have hu_le : u ≤ t := Nat.lt_succ_iff.mp (List.mem_range.mp hu)
        have hu_lt : u < T_k := lt_of_le_of_lt hu_le ht_lt
        have hrun_u : runDet step ℓ (strictBlockDelay T_prev T_k) u = runSilent step u := by
          rcases Nat.lt_or_eq_of_le hu_le with hlt | rfl
          · exact ih u (Nat.lt_succ_of_lt hlt) hu_lt
          · exact hprev
        by_cases hlt : u < T_prev
        · have hne : u + strictBlockDelay T_prev T_k u ≠ t := by
            simp only [strictBlockDelay, hlt, ↓reduceIte]
            omega
          simp [hne]
        · have hge : T_prev ≤ u := Nat.le_of_not_lt hlt
          have hadm : detAdmit step ℓ (strictBlockDelay T_prev T_k) u = false := by
            simpa [detAdmit, silentAdmit, hrun_u] using hquiet u hge hu_lt
          simp [hadm]
      rw [runDet_succ_eq, hfb, runSilent]
      simp [detArm, detAdmit, hprev]

-- Helper sum identity: for any arm i : Fin K, summing 1[i ≠ j] over all j : Fin K equals K - 1.
lemma sum_indicatorLoss_arms {K : ℕ} (i : Fin K) :
    ∑ j : Fin K, (if i = j then (0 : ℝ) else 1) = (K : ℝ) - 1 := by
  have h : ∑ j : Fin K, (if i = j then (0 : ℝ) else 1) =
      ∑ j : Fin K, ((1 : ℝ) - (if j = i then (1 : ℝ) else 0)) := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
  rw [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Finset.sum_ite_eq']
  simp

lemma quiet_block_detRegret_sum {K : ℕ} (hK : 0 < K) (step : DetPolicy K)
    (T_k : ℕ) (d : ℕ → ℕ)
    (hcouple : ∀ (ℓ : ℕ → Fin K → ℝ) (t : ℕ), t < T_k → runDet step ℓ d t = runSilent step t) :
    ∑ j : Fin K, detRegret hK step (indicatorLoss j) d T_k =
      (T_k : ℝ) * ((K : ℝ) - 1) := by
  have h1 : ∑ j : Fin K, detRegret hK step (indicatorLoss j) d T_k =
      ∑ j : Fin K, ∑ t ∈ Finset.range T_k, (if silentArm step t = j then (0 : ℝ) else 1) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [detRegret_indicatorLoss, cumLoss]
    apply Finset.sum_congr rfl
    intro t ht
    have hlt : t < T_k := Finset.mem_range.mp ht
    simp only [indicatorLoss, detArm, silentArm, hcouple (indicatorLoss j) t hlt]
  rw [h1, Finset.sum_comm]
  have h2 : ∑ t ∈ Finset.range T_k, ∑ j : Fin K, (if silentArm step t = j then (0 : ℝ) else 1) =
      ∑ _t ∈ Finset.range T_k, ((K : ℝ) - 1) := by
    apply Finset.sum_congr rfl
    intro t _
    exact sum_indicatorLoss_arms (silentArm step t)
  rw [h2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

-- Theorem 1(2): Pointwise deterministic averaging lower bound for any delay family with quiet coupling.
lemma pointwise_det_lower_bound_gen {K C : ℕ} (hK : 2 ≤ K) (L : DetLearner K C)
    (T : ℕ → ℕ) (M : ℕ) (hT : ∀ k < M, T k < T (k + 1))
    (dFam : ℕ → ℕ → ℕ → ℕ)
    (hcouple : ∀ (k : Fin M), k ∈ quietBlocks L.step T M →
      ∀ (ℓ : ℕ → Fin K → ℝ) (t : ℕ), t < T (k.1 + 1) →
        runDet L.step ℓ (dFam (T k.1) (T (k.1 + 1))) t = runSilent L.step t) :
    ((M : ℝ) - (C : ℝ)) * ((K : ℝ) - 1) ≤
      ∑ k : Fin M,
        (∑ j : Fin K, detRegret (by omega) L.step (indicatorLoss j)
          (dFam (T k.1) (T (k.1 + 1))) (T (k.1 + 1))) / (T (k.1 + 1) : ℝ) := by
  have hK1 : (0 : ℝ) ≤ (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hsub :
      ∑ k ∈ quietBlocks L.step T M,
        (∑ j : Fin K, detRegret (by omega) L.step (indicatorLoss j)
          (dFam (T k.1) (T (k.1 + 1))) (T (k.1 + 1))) / (T (k.1 + 1) : ℝ) ≤
      ∑ k : Fin M,
        (∑ j : Fin K, detRegret (by omega) L.step (indicatorLoss j)
          (dFam (T k.1) (T (k.1 + 1))) (T (k.1 + 1))) / (T (k.1 + 1) : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro k _ _
    apply div_nonneg
    · exact Finset.sum_nonneg (fun j _ => detRegret_indicatorLoss_nonneg (by omega) L.step j _ _)
    · positivity
  have hquiet_val :
      ∑ k ∈ quietBlocks L.step T M,
        (∑ j : Fin K, detRegret (by omega) L.step (indicatorLoss j)
          (dFam (T k.1) (T (k.1 + 1))) (T (k.1 + 1))) / (T (k.1 + 1) : ℝ) =
      ((quietBlocks L.step T M).card : ℝ) * ((K : ℝ) - 1) := by
    have hterm : ∀ k ∈ quietBlocks L.step T M,
        (∑ j : Fin K, detRegret (by omega) L.step (indicatorLoss j)
          (dFam (T k.1) (T (k.1 + 1))) (T (k.1 + 1))) / (T (k.1 + 1) : ℝ) = (K : ℝ) - 1 := by
      intro k hk
      rw [quiet_block_detRegret_sum (by omega) L.step (T (k.1 + 1))
        (dFam (T k.1) (T (k.1 + 1))) (hcouple k hk)]
      have hpos : (0 : ℝ) < (T (k.1 + 1) : ℝ) := by
        have hlt : 0 < T (k.1 + 1) := lt_of_le_of_lt (Nat.zero_le (T k.1)) (hT k.1 k.2)
        exact_mod_cast hlt
      exact mul_div_cancel_left₀ _ (ne_of_gt hpos)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hcard : (M : ℝ) - (C : ℝ) ≤ ((quietBlocks L.step T M).card : ℝ) := by
    have hnat := quietBlocks_card_ge L T M hT
    have hreal : (M : ℝ) ≤ ((quietBlocks L.step T M).card : ℝ) + (C : ℝ) := by
      exact_mod_cast hnat
    linarith
  calc
    ((M : ℝ) - (C : ℝ)) * ((K : ℝ) - 1)
        ≤ ((quietBlocks L.step T M).card : ℝ) * ((K : ℝ) - 1) :=
      mul_le_mul_of_nonneg_right hcard hK1
    _ = ∑ k ∈ quietBlocks L.step T M,
          (∑ j : Fin K, detRegret (by omega) L.step (indicatorLoss j)
            (dFam (T k.1) (T (k.1 + 1))) (T (k.1 + 1))) / (T (k.1 + 1) : ℝ) :=
      hquiet_val.symm
    _ ≤ ∑ k : Fin M,
          (∑ j : Fin K, detRegret (by omega) L.step (indicatorLoss j)
            (dFam (T k.1) (T (k.1 + 1))) (T (k.1 + 1))) / (T (k.1 + 1) : ℝ) :=
      hsub

theorem pointwise_det_lower_bound {K C : ℕ} (hK : 2 ≤ K) (L : DetLearner K C)
    (T : ℕ → ℕ) (M : ℕ) (hT : ∀ k < M, T k < T (k + 1)) :
    ((M : ℝ) - (C : ℝ)) * ((K : ℝ) - 1) ≤
      ∑ k : Fin M,
        (∑ j : Fin K, detRegret (by omega) L.step (indicatorLoss j)
          (blockDelay (T k.1) (T (k.1 + 1))) (T (k.1 + 1))) / (T (k.1 + 1) : ℝ) := by
  apply pointwise_det_lower_bound_gen hK L T M hT blockDelay
  intro k hk ℓ t ht
  have hq : ∀ u, T k.1 ≤ u → u < T (k.1 + 1) → silentAdmit L.step u = false :=
    (Finset.mem_filter.mp hk).2
  exact zero_feedback_coupling L.step (T k.1) (T (k.1 + 1)) ℓ hq t (Nat.le_of_lt ht)

theorem pointwise_det_lower_bound_strict {K C : ℕ} (hK : 2 ≤ K) (L : DetLearner K C)
    (T : ℕ → ℕ) (M : ℕ) (hT : ∀ k < M, T k < T (k + 1)) :
    ((M : ℝ) - (C : ℝ)) * ((K : ℝ) - 1) ≤
      ∑ k : Fin M,
        (∑ j : Fin K, detRegret (by omega) L.step (indicatorLoss j)
          (strictBlockDelay (T k.1) (T (k.1 + 1))) (T (k.1 + 1))) / (T (k.1 + 1) : ℝ) := by
  apply pointwise_det_lower_bound_gen hK L T M hT strictBlockDelay
  intro k hk ℓ t ht
  have hq : ∀ u, T k.1 ≤ u → u < T (k.1 + 1) → silentAdmit L.step u = false :=
    (Finset.mem_filter.mp hk).2
  exact zero_feedback_coupling_strict L.step (T k.1) (T (k.1 + 1)) ℓ hq t ht

-- Section 3: General Probability-Space Randomized Learners (RandLearner)

structure RandLearner (K C : ℕ) (Ω : Type*) [MeasurableSpace Ω] where
  μ : Measure Ω
  isProb : IsProbabilityMeasure μ
  det : Ω → DetLearner K C
  arm_measurable : ∀ (ℓ : ℕ → Fin K → ℝ) (d : ℕ → ℕ), ValidLoss ℓ →
    ∀ t : ℕ, Measurable (fun ω => detArm (det ω).step ℓ d t)

attribute [instance] RandLearner.isProb

def randCumLoss {K C : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (L : RandLearner K C Ω) (ℓ : ℕ → Fin K → ℝ) (d : ℕ → ℕ) (T : ℕ) : ℝ :=
  ∫ ω, cumLoss (L.det ω).step ℓ d T ∂L.μ

def randRegret {K C : ℕ} {Ω : Type*} [MeasurableSpace Ω] (hK : 0 < K)
    (L : RandLearner K C Ω) (ℓ : ℕ → Fin K → ℝ) (d : ℕ → ℕ) (T : ℕ) : ℝ :=
  randCumLoss L ℓ d T - bestArmLoss hK ℓ T

lemma integrable_cumLoss {K C : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (L : RandLearner K C Ω) {ℓ : ℕ → Fin K → ℝ} (hℓ : ValidLoss ℓ) (d : ℕ → ℕ) (T : ℕ) :
    Integrable (fun ω => cumLoss (L.det ω).step ℓ d T) L.μ := by
  unfold cumLoss
  apply integrable_finset_sum
  intro t _
  have hmeas : Measurable (fun ω => ℓ t (detArm (L.det ω).step ℓ d t)) :=
    (measurable_of_countable (ℓ t)).comp (L.arm_measurable ℓ d hℓ t)
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (hℓ t _).1]
  exact (hℓ t _).2

lemma integrable_detRegret {K C : ℕ} {Ω : Type*} [MeasurableSpace Ω] (hK : 0 < K)
    (L : RandLearner K C Ω) {ℓ : ℕ → Fin K → ℝ} (hℓ : ValidLoss ℓ) (d : ℕ → ℕ) (T : ℕ) :
    Integrable (fun ω => detRegret hK (L.det ω).step ℓ d T) L.μ :=
  (integrable_cumLoss L hℓ d T).sub (integrable_const _)

lemma randRegret_eq_integral {K C : ℕ} {Ω : Type*} [MeasurableSpace Ω] (hK : 0 < K)
    (L : RandLearner K C Ω) {ℓ : ℕ → Fin K → ℝ} (hℓ : ValidLoss ℓ) (d : ℕ → ℕ) (T : ℕ) :
    randRegret hK L ℓ d T = ∫ ω, detRegret hK (L.det ω).step ℓ d T ∂L.μ := by
  unfold randRegret randCumLoss detRegret
  rw [integral_sub (integrable_cumLoss L hℓ d T) (integrable_const _)]
  simp

-- Helper: from a lower bound on a double Finset sum, extract a winning pair (k, j).
lemma exists_pair_of_double_sum_ge {K C M : ℕ} (hK : 2 ≤ K) (hM : 1 ≤ M)
    (T : ℕ → ℕ) (hT : ∀ k < M, T k < T (k + 1))
    (R : Fin M → Fin K → ℝ)
    (havg : ((M : ℝ) - (C : ℝ)) * ((K : ℝ) - 1) ≤
      ∑ k : Fin M, (∑ j : Fin K, R k j) / (T (k.1 + 1) : ℝ)) :
    ∃ (k : Fin M) (j : Fin K),
      ((1 - (C : ℝ) / (M : ℝ)) * (1 - 1 / (K : ℝ))) * (T (k.1 + 1) : ℝ) ≤ R k j := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hMne : (Finset.univ : Finset (Fin M)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  have hKne : (Finset.univ : Finset (Fin K)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  have hsumM : ∑ _k : Fin M, (((M : ℝ) - (C : ℝ)) * ((K : ℝ) - 1) / (M : ℝ)) ≤
      ∑ k : Fin M, (∑ j : Fin K, R k j) / (T (k.1 + 1) : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ (ne_of_gt hMpos)]
    exact havg
  obtain ⟨k, _, hk⟩ := Finset.exists_le_of_sum_le hMne hsumM
  have hTk_pos : (0 : ℝ) < (T (k.1 + 1) : ℝ) := by
    have : 0 < T (k.1 + 1) := lt_of_le_of_lt (Nat.zero_le (T k.1)) (hT k.1 k.2)
    exact_mod_cast this
  have hk_mul : (((M : ℝ) - (C : ℝ)) * ((K : ℝ) - 1) / (M : ℝ)) * (T (k.1 + 1) : ℝ) ≤
      ∑ j : Fin K, R k j := (le_div_iff₀ hTk_pos).mp hk
  have hsumK : ∑ _j : Fin K,
      ((((M : ℝ) - (C : ℝ)) * ((K : ℝ) - 1) / (M : ℝ)) * (T (k.1 + 1) : ℝ) / (K : ℝ)) ≤
      ∑ j : Fin K, R k j := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ (ne_of_gt hKpos)]
    exact hk_mul
  obtain ⟨j, _, hj⟩ := Finset.exists_le_of_sum_le hKne hsumK
  refine ⟨k, j, ?_⟩
  have hEq : ((1 - (C : ℝ) / (M : ℝ)) * (1 - 1 / (K : ℝ))) * (T (k.1 + 1) : ℝ) =
      (((M : ℝ) - (C : ℝ)) * ((K : ℝ) - 1) / (M : ℝ)) * (T (k.1 + 1) : ℝ) / (K : ℝ) := by
    field_simp
  linarith

lemma rand_exists_linear_regret_gen {K C M : ℕ} (hK : 2 ≤ K) (hM : 1 ≤ M)
    {Ω : Type*} [MeasurableSpace Ω] (L : RandLearner K C Ω)
    (T : ℕ → ℕ) (hT : ∀ k < M, T k < T (k + 1))
    (dFam : ℕ → ℕ → ℕ → ℕ)
    (hpt : ∀ ω, ((M : ℝ) - (C : ℝ)) * ((K : ℝ) - 1) ≤
      ∑ k : Fin M,
        (∑ j : Fin K, detRegret (by omega) (L.det ω).step (indicatorLoss j)
          (dFam (T k.1) (T (k.1 + 1))) (T (k.1 + 1))) / (T (k.1 + 1) : ℝ)) :
    ∃ (k : Fin M) (j : Fin K),
      ((1 - (C : ℝ) / (M : ℝ)) * (1 - 1 / (K : ℝ))) * (T (k.1 + 1) : ℝ) ≤
        randRegret (by omega) L (indicatorLoss j)
          (dFam (T k.1) (T (k.1 + 1))) (T (k.1 + 1)) := by
  have hint_k : ∀ k : Fin M, Integrable (fun ω =>
      (∑ j : Fin K, detRegret (by omega) (L.det ω).step (indicatorLoss j)
        (dFam (T k.1) (T (k.1 + 1))) (T (k.1 + 1))) / (T (k.1 + 1) : ℝ)) L.μ := by
    intro k
    apply Integrable.div_const
    apply integrable_finset_sum
    intro j _
    exact integrable_detRegret (by omega) L (indicatorLoss_valid j) _ _
  have hint_all : Integrable (fun ω =>
      ∑ k : Fin M,
        (∑ j : Fin K, detRegret (by omega) (L.det ω).step (indicatorLoss j)
          (dFam (T k.1) (T (k.1 + 1))) (T (k.1 + 1))) / (T (k.1 + 1) : ℝ)) L.μ :=
    integrable_finset_sum _ (fun k _ => hint_k k)
  have hmono : ((M : ℝ) - (C : ℝ)) * ((K : ℝ) - 1) ≤
      ∫ ω, (∑ k : Fin M,
        (∑ j : Fin K, detRegret (by omega) (L.det ω).step (indicatorLoss j)
          (dFam (T k.1) (T (k.1 + 1))) (T (k.1 + 1))) / (T (k.1 + 1) : ℝ)) ∂L.μ := by
    have hc : ∫ _ω : Ω, (((M : ℝ) - (C : ℝ)) * ((K : ℝ) - 1)) ∂L.μ =
        ((M : ℝ) - (C : ℝ)) * ((K : ℝ) - 1) := by simp
    rw [← hc]
    exact integral_mono (integrable_const _) hint_all hpt
  rw [integral_finset_sum _ (fun k _ => hint_k k)] at hmono
  have hrew : ∀ k : Fin M,
      ∫ ω, ((∑ j : Fin K, detRegret (by omega) (L.det ω).step (indicatorLoss j)
        (dFam (T k.1) (T (k.1 + 1))) (T (k.1 + 1))) / (T (k.1 + 1) : ℝ)) ∂L.μ =
      (∑ j : Fin K, randRegret (by omega) L (indicatorLoss j)
        (dFam (T k.1) (T (k.1 + 1))) (T (k.1 + 1))) / (T (k.1 + 1) : ℝ) := by
    intro k
    rw [integral_div, integral_finset_sum]
    · congr 1
      apply Finset.sum_congr rfl
      intro j _
      exact (randRegret_eq_integral (by omega) L (indicatorLoss_valid j) _ _).symm
    · intro j _
      exact integrable_detRegret (by omega) L (indicatorLoss_valid j) _ _
  simp_rw [hrew] at hmono
  exact exists_pair_of_double_sum_ge hK hM T hT
    (fun k j => randRegret (by omega) L (indicatorLoss j) (dFam (T k.1) (T (k.1 + 1))) (T (k.1 + 1)))
    hmono

theorem rand_exists_linear_regret {K C M : ℕ} (hK : 2 ≤ K) (hM : 1 ≤ M)
    {Ω : Type*} [MeasurableSpace Ω] (L : RandLearner K C Ω)
    (T : ℕ → ℕ) (hT : ∀ k < M, T k < T (k + 1)) :
    ∃ (k : Fin M) (j : Fin K),
      ((1 - (C : ℝ) / (M : ℝ)) * (1 - 1 / (K : ℝ))) * (T (k.1 + 1) : ℝ) ≤
        randRegret (by omega) L (indicatorLoss j)
          (blockDelay (T k.1) (T (k.1 + 1))) (T (k.1 + 1)) :=
  rand_exists_linear_regret_gen hK hM L T hT blockDelay
    (fun ω => pointwise_det_lower_bound hK (L.det ω) T M hT)

theorem rand_exists_linear_regret_strict {K C M : ℕ} (hK : 2 ≤ K) (hM : 1 ≤ M)
    {Ω : Type*} [MeasurableSpace Ω] (L : RandLearner K C Ω)
    (T : ℕ → ℕ) (hT : ∀ k < M, T k < T (k + 1)) :
    ∃ (k : Fin M) (j : Fin K),
      ((1 - (C : ℝ) / (M : ℝ)) * (1 - 1 / (K : ℝ))) * (T (k.1 + 1) : ℝ) ≤
        randRegret (by omega) L (indicatorLoss j)
          (strictBlockDelay (T k.1) (T (k.1 + 1))) (T (k.1 + 1)) :=
  rand_exists_linear_regret_gen hK hM L T hT strictBlockDelay
    (fun ω => pointwise_det_lower_bound_strict hK (L.det ω) T M hT)

-- Section 4: Behavioral Causal Randomized Learners (Markov-Kernel Policies)

def trajFeedback {K t : ℕ} (ℓ : ℕ → Fin K → ℝ) (d : ℕ → ℕ)
    (τ : Fin t → Fin K × Bool) (s : Fin t) : Feedback :=
  (List.finRange t).filterMap (fun u =>
    if u.1 ≤ s.1 ∧ (τ u).2 = true ∧ u.1 + d u.1 = s.1 then
      some (u.1, ℓ u.1 (τ u).1)
    else none)

def trajHistory {K t : ℕ} (ℓ : ℕ → Fin K → ℝ) (d : ℕ → ℕ)
    (τ : Fin t → Fin K × Bool) : History K :=
  (List.finRange t).map (fun s => ((τ s).1, (τ s).2, trajFeedback ℓ d τ s))

def silentTrajHistory {K t : ℕ} (τ : Fin t → Fin K × Bool) : History K :=
  (List.finRange t).map (fun s => ((τ s).1, (τ s).2, ([] : Feedback)))

def trajOccupied {K t : ℕ} (d : ℕ → ℕ) (τ : Fin t → Fin K × Bool) : ℕ :=
  (Finset.univ.filter (fun u : Fin t => (τ u).2 = true ∧ t ≤ u.1 + d u.1)).card

def trajRestrict {K m n : ℕ} (h : m ≤ n) (τ : Fin n → Fin K × Bool) : Fin m → Fin K × Bool :=
  fun i => τ ⟨i.1, lt_of_lt_of_le i.2 h⟩

def trajProb {K : ℕ} (stepProb : History K → Fin K × Bool → ℝ)
    (ℓ : ℕ → Fin K → ℝ) (d : ℕ → ℕ) : ∀ t : ℕ, (Fin t → Fin K × Bool) → ℝ
  | 0, _ => 1
  | t + 1, τ =>
      trajProb stepProb ℓ d t (Fin.init τ) *
        stepProb (trajHistory ℓ d (Fin.init τ)) (τ (Fin.last t))

def silentTrajProb {K : ℕ} (stepProb : History K → Fin K × Bool → ℝ) :
    ∀ t : ℕ, (Fin t → Fin K × Bool) → ℝ
  | 0, _ => 1
  | t + 1, τ =>
      silentTrajProb stepProb t (Fin.init τ) *
        stepProb (silentTrajHistory (Fin.init τ)) (τ (Fin.last t))

structure BehavLearner (K C : ℕ) where
  stepProb : History K → Fin K × Bool → ℝ
  prob_nonneg : ∀ h x, 0 ≤ stepProb h x
  prob_sum_one : ∀ h, ∑ x : Fin K × Bool, stepProb h x = 1
  cap_respect : ∀ (ℓ : ℕ → Fin K → ℝ) (d : ℕ → ℕ), ValidLoss ℓ →
    ∀ (t : ℕ) (τ : Fin t → Fin K × Bool),
      0 < trajProb stepProb ℓ d t τ →
      C ≤ trajOccupied d τ →
      ∀ a : Fin K, stepProb (trajHistory ℓ d τ) (a, true) = 0

def behavCumLoss {K : ℕ} (stepProb : History K → Fin K × Bool → ℝ)
    (ℓ : ℕ → Fin K → ℝ) (d : ℕ → ℕ) (T : ℕ) : ℝ :=
  ∑ τ : Fin T → Fin K × Bool,
    trajProb stepProb ℓ d T τ * (∑ t : Fin T, ℓ t.1 (τ t).1)

def behavRegret {K : ℕ} (hK : 0 < K) (stepProb : History K → Fin K × Bool → ℝ)
    (ℓ : ℕ → Fin K → ℝ) (d : ℕ → ℕ) (T : ℕ) : ℝ :=
  behavCumLoss stepProb ℓ d T - bestArmLoss hK ℓ T

lemma trajProb_nonneg {K C : ℕ} (π : BehavLearner K C) (ℓ : ℕ → Fin K → ℝ) (d : ℕ → ℕ) :
    ∀ (t : ℕ) (τ : Fin t → Fin K × Bool), 0 ≤ trajProb π.stepProb ℓ d t τ
  | 0, _ => zero_le_one
  | t + 1, τ => mul_nonneg (trajProb_nonneg π ℓ d t (Fin.init τ)) (π.prob_nonneg _ _)

lemma silentTrajProb_nonneg {K C : ℕ} (π : BehavLearner K C) :
    ∀ (t : ℕ) (τ : Fin t → Fin K × Bool), 0 ≤ silentTrajProb π.stepProb t τ
  | 0, _ => zero_le_one
  | t + 1, τ => mul_nonneg (silentTrajProb_nonneg π t (Fin.init τ)) (π.prob_nonneg _ _)

lemma sum_fin_succ_snoc {K t : ℕ} (F : (Fin t → Fin K × Bool) → (Fin K × Bool) → ℝ) :
    ∑ τ : Fin (t + 1) → Fin K × Bool, F (Fin.init τ) (τ (Fin.last t)) =
      ∑ τ₀ : Fin t → Fin K × Bool, ∑ x : Fin K × Bool, F τ₀ x := by
  let e : (Fin K × Bool) × (Fin t → Fin K × Bool) ≃ (Fin (t + 1) → Fin K × Bool) :=
    Fin.snocEquiv (fun _ : Fin (t + 1) => Fin K × Bool)
  rw [← Equiv.sum_comp e]
  rw [Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro τ₀ _
  apply Finset.sum_congr rfl
  intro x _
  have h1 : Fin.init (e (x, τ₀)) = τ₀ := by
    funext i
    simp [e, Fin.init]
  have h2 : e (x, τ₀) (Fin.last t) = x := by simp [e]
  rw [h1, h2]

lemma trajProb_sum_one {K C : ℕ} (π : BehavLearner K C) (ℓ : ℕ → Fin K → ℝ) (d : ℕ → ℕ) :
    ∀ t : ℕ, ∑ τ : Fin t → Fin K × Bool, trajProb π.stepProb ℓ d t τ = 1
  | 0 => by simp [trajProb]
  | t + 1 => by
      simp only [trajProb]
      rw [sum_fin_succ_snoc (fun τ₀ x => trajProb π.stepProb ℓ d t τ₀ *
        π.stepProb (trajHistory ℓ d τ₀) x)]
      have h : ∀ τ₀ : Fin t → Fin K × Bool,
          ∑ x : Fin K × Bool, trajProb π.stepProb ℓ d t τ₀ *
            π.stepProb (trajHistory ℓ d τ₀) x = trajProb π.stepProb ℓ d t τ₀ := by
        intro τ₀
        rw [← Finset.mul_sum, π.prob_sum_one, mul_one]
      simp_rw [h]
      exact trajProb_sum_one π ℓ d t

lemma silentTrajProb_sum_one {K C : ℕ} (π : BehavLearner K C) :
    ∀ t : ℕ, ∑ τ : Fin t → Fin K × Bool, silentTrajProb π.stepProb t τ = 1
  | 0 => by simp [silentTrajProb]
  | t + 1 => by
      simp only [silentTrajProb]
      rw [sum_fin_succ_snoc (fun τ₀ x => silentTrajProb π.stepProb t τ₀ *
        π.stepProb (silentTrajHistory τ₀) x)]
      have h : ∀ τ₀ : Fin t → Fin K × Bool,
          ∑ x : Fin K × Bool, silentTrajProb π.stepProb t τ₀ *
            π.stepProb (silentTrajHistory τ₀) x = silentTrajProb π.stepProb t τ₀ := by
        intro τ₀
        rw [← Finset.mul_sum, π.prob_sum_one, mul_one]
      simp_rw [h]
      exact silentTrajProb_sum_one π t

lemma silentTrajProb_marginal {K C : ℕ} (π : BehavLearner K C) (t : ℕ) :
    ∀ (m : ℕ) (f : (Fin t → Fin K × Bool) → ℝ),
      ∑ τ : Fin (t + m) → Fin K × Bool,
        silentTrajProb π.stepProb (t + m) τ * f (trajRestrict (Nat.le_add_right t m) τ) =
      ∑ τ₀ : Fin t → Fin K × Bool, silentTrajProb π.stepProb t τ₀ * f τ₀
  | 0, f => by
      apply Finset.sum_congr rfl
      intro τ _
      have hr : trajRestrict (Nat.le_add_right t 0) τ = τ := by
        funext i
        rfl
      rw [hr]
      rfl
  | m + 1, f => by
      change ∑ τ : Fin ((t + m) + 1) → Fin K × Bool,
          silentTrajProb π.stepProb ((t + m) + 1) τ *
            f (trajRestrict (Nat.le_add_right t (m + 1)) τ) = _
      have hstep : ∀ τ : Fin ((t + m) + 1) → Fin K × Bool,
          silentTrajProb π.stepProb ((t + m) + 1) τ *
            f (trajRestrict (Nat.le_add_right t (m + 1)) τ) =
          (silentTrajProb π.stepProb (t + m) (Fin.init τ) *
            f (trajRestrict (Nat.le_add_right t m) (Fin.init τ))) *
            π.stepProb (silentTrajHistory (Fin.init τ)) (τ (Fin.last (t + m))) := by
        intro τ
        have hres : trajRestrict (Nat.le_add_right t (m + 1)) τ =
            trajRestrict (Nat.le_add_right t m) (Fin.init τ) := by
          funext i
          rfl
        rw [hres, silentTrajProb]
        ring
      simp_rw [hstep]
      rw [sum_fin_succ_snoc (fun τ₀ x =>
        (silentTrajProb π.stepProb (t + m) τ₀ *
          f (trajRestrict (Nat.le_add_right t m) τ₀)) *
          π.stepProb (silentTrajHistory τ₀) x)]
      have hsum : ∀ τ₀ : Fin (t + m) → Fin K × Bool,
          ∑ x : Fin K × Bool,
            (silentTrajProb π.stepProb (t + m) τ₀ *
              f (trajRestrict (Nat.le_add_right t m) τ₀)) *
              π.stepProb (silentTrajHistory τ₀) x =
          silentTrajProb π.stepProb (t + m) τ₀ *
            f (trajRestrict (Nat.le_add_right t m) τ₀) := by
        intro τ₀
        rw [← Finset.mul_sum, π.prob_sum_one, mul_one]
      simp_rw [hsum]
      exact silentTrajProb_marginal π t m f

lemma silentTrajProb_marginal_le {K C : ℕ} (π : BehavLearner K C) {t₁ t₂ : ℕ}
    (hle : t₁ ≤ t₂) (f : (Fin t₁ → Fin K × Bool) → ℝ) :
    ∑ τ : Fin t₂ → Fin K × Bool,
      silentTrajProb π.stepProb t₂ τ * f (trajRestrict hle τ) =
    ∑ τ₀ : Fin t₁ → Fin K × Bool, silentTrajProb π.stepProb t₁ τ₀ * f τ₀ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
  exact silentTrajProb_marginal π t₁ m f

lemma trajHistory_eq_silent_of_no_release {K t : ℕ} (ℓ : ℕ → Fin K → ℝ) (d : ℕ → ℕ)
    (τ : Fin t → Fin K × Bool)
    (hno : ∀ u s : Fin t, u.1 ≤ s.1 → (τ u).2 = true → u.1 + d u.1 ≠ s.1) :
    trajHistory ℓ d τ = silentTrajHistory τ := by
  unfold trajHistory silentTrajHistory
  apply List.map_congr_left
  intro s _
  have hfb : trajFeedback ℓ d τ s = [] := by
    unfold trajFeedback
    apply List.filterMap_eq_nil_iff.mpr
    intro u _
    by_cases h1 : u.1 ≤ s.1
    · by_cases h2 : (τ u).2 = true
      · have h3 := hno u s h1 h2
        simp [h1, h2, h3]
      · simp [h2]
    · simp [h1]
  rw [hfb]

lemma trajProb_eq_silent_of_no_release {K : ℕ} (stepProb : History K → Fin K × Bool → ℝ)
    (ℓ : ℕ → Fin K → ℝ) (d : ℕ → ℕ) :
    ∀ (t : ℕ) (τ : Fin t → Fin K × Bool),
      (∀ (u s : Fin t), u.1 ≤ s.1 → s.1 + 1 < t → (τ u).2 = true → u.1 + d u.1 ≠ s.1) →
      trajProb stepProb ℓ d t τ = silentTrajProb stepProb t τ
  | 0, _, _ => rfl
  | t + 1, τ, hno => by
      simp only [trajProb, silentTrajProb]
      have hinit : trajProb stepProb ℓ d t (Fin.init τ) = silentTrajProb stepProb t (Fin.init τ) := by
        apply trajProb_eq_silent_of_no_release
        intro u s hus hs hadm
        exact hno u.castSucc s.castSucc hus (by simp) hadm
      have hhist : trajHistory ℓ d (Fin.init τ) = silentTrajHistory (Fin.init τ) := by
        apply trajHistory_eq_silent_of_no_release
        intro u s hus hadm
        exact hno u.castSucc s.castSucc hus (by simp) hadm
      rw [hinit, hhist]

lemma trajProb_allLongDelay_eq_silent {K : ℕ} (stepProb : History K → Fin K × Bool → ℝ)
    (ℓ : ℕ → Fin K → ℝ) (T : ℕ) (n : ℕ) (hn : n ≤ T) (τ : Fin n → Fin K × Bool) :
    trajProb stepProb ℓ (fun _ => T) n τ = silentTrajProb stepProb n τ := by
  apply trajProb_eq_silent_of_no_release
  intro u s _ _ _
  omega

lemma traj_admit_card_succ_le {K n : ℕ} (τ : Fin (n + 1) → Fin K × Bool) :
    (Finset.univ.filter (fun u : Fin (n + 1) => (τ u).2 = true)).card =
      (Finset.univ.filter (fun u : Fin n => (Fin.init τ u).2 = true)).card +
        (if (τ (Fin.last n)).2 = true then 1 else 0) := by
  have hcard : ∀ (P : Fin (n + 1) → Bool),
      (Finset.univ.filter (fun u : Fin (n + 1) => P u = true)).card =
        ∑ u : Fin (n + 1), (if P u = true then 1 else 0) := by
    intro P
    simp [Finset.sum_boole]
  rw [hcard (fun u => (τ u).2), Fin.sum_univ_castSucc]
  congr 1
  simp [Finset.sum_boole, Fin.init]

lemma silent_traj_admit_le_cap {K C : ℕ} (π : BehavLearner K C) (T : ℕ) :
    ∀ (n : ℕ) (_hn : n ≤ T) (τ : Fin n → Fin K × Bool),
      0 < silentTrajProb π.stepProb n τ →
      (Finset.univ.filter (fun u : Fin n => (τ u).2 = true)).card ≤ C
  | 0, _, _, _ => by simp
  | n + 1, hn, τ, hpos => by
      let ℓ0 : ℕ → Fin K → ℝ := fun _ _ => 0
      have hℓ0 : ValidLoss ℓ0 := fun _ _ => ⟨le_rfl, zero_le_one⟩
      have hprob_eq := trajProb_allLongDelay_eq_silent π.stepProb ℓ0 T (n + 1) hn τ
      have hpos_run : 0 < trajProb π.stepProb ℓ0 (fun _ => T) (n + 1) τ := by
        rwa [hprob_eq]
      simp only [trajProb] at hpos_run
      have hinit_nonneg := trajProb_nonneg π ℓ0 (fun _ => T) n (Fin.init τ)
      have hstep_nonneg := π.prob_nonneg (trajHistory ℓ0 (fun _ => T) (Fin.init τ)) (τ (Fin.last n))
      have hinit_pos : 0 < trajProb π.stepProb ℓ0 (fun _ => T) n (Fin.init τ) := by
        by_contra hle
        have h0 : trajProb π.stepProb ℓ0 (fun _ => T) n (Fin.init τ) = 0 :=
          le_antisymm (not_lt.mp hle) hinit_nonneg
        simp [h0] at hpos_run
      have hstep_pos : 0 < π.stepProb (trajHistory ℓ0 (fun _ => T) (Fin.init τ)) (τ (Fin.last n)) := by
        by_contra hle
        have h0 : π.stepProb (trajHistory ℓ0 (fun _ => T) (Fin.init τ)) (τ (Fin.last n)) = 0 :=
          le_antisymm (not_lt.mp hle) hstep_nonneg
        simp [h0] at hpos_run
      have hinit_sil_pos : 0 < silentTrajProb π.stepProb n (Fin.init τ) := by
        rwa [← trajProb_allLongDelay_eq_silent π.stepProb ℓ0 T n (Nat.le_of_succ_le hn) (Fin.init τ)]
      have ih := silent_traj_admit_le_cap π T n (Nat.le_of_succ_le hn) (Fin.init τ) hinit_sil_pos
      rw [traj_admit_card_succ_le]
      by_cases hlt : (Finset.univ.filter (fun u : Fin n => (Fin.init τ u).2 = true)).card < C
      · split_ifs <;> omega
      · have hge : C ≤ (Finset.univ.filter (fun u : Fin n => (Fin.init τ u).2 = true)).card :=
          Nat.le_of_not_lt hlt
        have hocc : trajOccupied (fun _ => T) (Fin.init τ) =
            (Finset.univ.filter (fun u : Fin n => (Fin.init τ u).2 = true)).card := by
          unfold trajOccupied
          congr 1
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h; exact h.1
          · intro h; exact ⟨h, by omega⟩
        have hcap := π.cap_respect ℓ0 (fun _ => T) hℓ0 n (Fin.init τ) hinit_pos (by omega)
        have hfalse : (τ (Fin.last n)).2 = false := by
          by_contra hne
          have htrue : (τ (Fin.last n)).2 = true := by
            cases hb : (τ (Fin.last n)).2
            · exact (hne hb).elim
            · rfl
          have hpair : τ (Fin.last n) = ((τ (Fin.last n)).1, true) := by
            ext
            · rfl
            · exact htrue
          rw [hpair, hcap (τ (Fin.last n)).1] at hstep_pos
          exact lt_irrefl 0 hstep_pos
        simp [hfalse, ih]

def quietTraj {K : ℕ} (T_prev T_k : ℕ) (τ : Fin T_k → Fin K × Bool) : Prop :=
  ∀ u : Fin T_k, T_prev ≤ u.1 → (τ u).2 = false

instance {K : ℕ} (T_prev T_k : ℕ) (τ : Fin T_k → Fin K × Bool) :
    Decidable (quietTraj T_prev T_k τ) := by
  unfold quietTraj
  infer_instance

def quietTrajBlock {K N : ℕ} (T : ℕ → ℕ) (k : ℕ) (τ : Fin N → Fin K × Bool) : Prop :=
  ∀ u : Fin N, T k ≤ u.1 → u.1 < T (k + 1) → (τ u).2 = false

instance {K N : ℕ} (T : ℕ → ℕ) (k : ℕ) (τ : Fin N → Fin K × Bool) :
    Decidable (quietTrajBlock T k τ) := by
  unfold quietTrajBlock
  infer_instance

lemma quietTrajBlocks_card_ge {K C M : ℕ} (T : ℕ → ℕ) (hT : ∀ k < M, T k < T (k + 1))
    (τ : Fin (T M) → Fin K × Bool)
    (hcap : (Finset.univ.filter (fun u : Fin (T M) => (τ u).2 = true)).card ≤ C) :
    M ≤ (Finset.univ.filter (fun k : Fin M => quietTrajBlock T k.1 τ)).card + C := by
  let qset : Finset (Fin M) := Finset.univ.filter (fun k : Fin M => quietTrajBlock T k.1 τ)
  let noisy : Finset (Fin M) := Finset.univ \ qset
  have hpart : qset.card + noisy.card = M := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ qset)
    simpa [noisy, add_comm] using h
  have hex : ∀ k : Fin M, k ∈ noisy →
      ∃ u : Fin (T M), T k.1 ≤ u.1 ∧ u.1 < T (k.1 + 1) ∧ (τ u).2 = true := by
    intro k hk
    have hnot : k ∉ qset := (Finset.mem_sdiff.mp hk).2
    simp only [qset, quietTrajBlock, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hnot
    obtain ⟨u, h1, h2, h3⟩ := hnot
    refine ⟨u, h1, h2, ?_⟩
    cases hb : (τ u).2
    · exact (h3 hb).elim
    · rfl
  let witness : Fin M → Fin (T M) := fun k =>
    if hk : k ∈ noisy then Classical.choose (hex k hk)
    else ⟨0, lt_of_le_of_lt (Nat.zero_le (T k.1))
      (lt_of_lt_of_le (hT k.1 k.2) (schedule_mono hT (k.1 + 1) M (Nat.succ_le_of_lt k.2) le_rfl))⟩
  have hw_spec : ∀ k (hk : k ∈ noisy),
      T k.1 ≤ (witness k).1 ∧ (witness k).1 < T (k.1 + 1) ∧ (τ (witness k)).2 = true := by
    intro k hk
    simpa [witness, hk] using Classical.choose_spec (hex k hk)
  have hnoisy_le : noisy.card ≤ (Finset.univ.filter (fun u : Fin (T M) => (τ u).2 = true)).card := by
    refine Finset.card_le_card_of_injOn witness ?_ ?_
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hw_spec k hk).2.2
    · intro k₁ hk₁ k₂ hk₂ heq
      obtain ⟨h1l, h1u, _⟩ := hw_spec k₁ hk₁
      obtain ⟨h2l, h2u, _⟩ := hw_spec k₂ hk₂
      have hval : (witness k₁).1 = (witness k₂).1 := congrArg Fin.val heq
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hle := schedule_mono hT (k₁.1 + 1) k₂.1 (Nat.succ_le_of_lt hlt) (Nat.le_of_lt k₂.2)
        omega
      · have hle := schedule_mono hT (k₂.1 + 1) k₁.1 (Nat.succ_le_of_lt hgt) (Nat.le_of_lt k₁.2)
        omega
  dsimp only [qset] at hpart
  omega

lemma behav_exists_linear_regret_gen {K C M : ℕ} (hK : 2 ≤ K) (hM : 1 ≤ M)
    (π : BehavLearner K C) (T : ℕ → ℕ) (hT : ∀ k < M, T k < T (k + 1))
    (dFam : ℕ → ℕ → ℕ → ℕ)
    (hcouple : ∀ (k : Fin M) (ℓ : ℕ → Fin K → ℝ) (τ : Fin (T (k.1 + 1)) → Fin K × Bool),
      quietTraj (T k.1) (T (k.1 + 1)) τ →
      trajProb π.stepProb ℓ (dFam (T k.1) (T (k.1 + 1))) (T (k.1 + 1)) τ =
        silentTrajProb π.stepProb (T (k.1 + 1)) τ) :
    ∃ (k : Fin M) (j : Fin K),
      ((1 - (C : ℝ) / (M : ℝ)) * (1 - 1 / (K : ℝ))) * (T (k.1 + 1) : ℝ) ≤
        behavRegret (by omega) π.stepProb (indicatorLoss j)
          (dFam (T k.1) (T (k.1 + 1))) (T (k.1 + 1)) := by
  classical
  have hK1 : (0 : ℝ) ≤ (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hblock : ∀ k : Fin M,
      ((K : ℝ) - 1) * (∑ τ : Fin (T M) → Fin K × Bool,
          silentTrajProb π.stepProb (T M) τ * (if quietTrajBlock T k.1 τ then (1 : ℝ) else 0)) ≤
      (∑ j : Fin K, behavRegret (by omega) π.stepProb (indicatorLoss j)
          (dFam (T k.1) (T (k.1 + 1))) (T (k.1 + 1))) / (T (k.1 + 1) : ℝ) := by
    intro k
    have hTk_pos : (0 : ℝ) < (T (k.1 + 1) : ℝ) := by
      have : 0 < T (k.1 + 1) := lt_of_le_of_lt (Nat.zero_le (T k.1)) (hT k.1 k.2)
      exact_mod_cast this
    have hle_M : T (k.1 + 1) ≤ T M :=
      schedule_mono hT (k.1 + 1) M (Nat.succ_le_of_lt k.2) le_rfl
    have hq_iff : ∀ τ : Fin (T M) → Fin K × Bool,
        quietTrajBlock T k.1 τ ↔ quietTraj (T k.1) (T (k.1 + 1)) (trajRestrict hle_M τ) := by
      intro τ
      constructor
      · intro hq u hu
        exact hq ⟨u.1, lt_of_lt_of_le u.2 hle_M⟩ hu u.2
      · intro hq u h1 h2
        exact hq ⟨u.1, h2⟩ h1
    have hmarg :
        ∑ τ : Fin (T M) → Fin K × Bool,
          silentTrajProb π.stepProb (T M) τ * (if quietTrajBlock T k.1 τ then (1 : ℝ) else 0) =
        ∑ τ : Fin (T (k.1 + 1)) → Fin K × Bool,
          silentTrajProb π.stepProb (T (k.1 + 1)) τ *
            (if quietTraj (T k.1) (T (k.1 + 1)) τ then (1 : ℝ) else 0) := by
      have heq : ∀ τ : Fin (T M) → Fin K × Bool,
          silentTrajProb π.stepProb (T M) τ * (if quietTrajBlock T k.1 τ then (1 : ℝ) else 0) =
          silentTrajProb π.stepProb (T M) τ *
            (if quietTraj (T k.1) (T (k.1 + 1)) (trajRestrict hle_M τ) then (1 : ℝ) else 0) := by
        intro τ
        simp [hq_iff τ]
      simp_rw [heq]
      exact silentTrajProb_marginal_le π hle_M
        (fun τ₀ => if quietTraj (T k.1) (T (k.1 + 1)) τ₀ then (1 : ℝ) else 0)
    rw [hmarg, le_div_iff₀ hTk_pos]
    have hrew_reg :
        ∑ j : Fin K, behavRegret (by omega) π.stepProb (indicatorLoss j)
          (dFam (T k.1) (T (k.1 + 1))) (T (k.1 + 1)) =
        ∑ τ : Fin (T (k.1 + 1)) → Fin K × Bool,
          ∑ j : Fin K,
            trajProb π.stepProb (indicatorLoss j) (dFam (T k.1) (T (k.1 + 1))) (T (k.1 + 1)) τ *
              (∑ t : Fin (T (k.1 + 1)), indicatorLoss j t.1 (τ t).1) := by
      have h0 : ∀ j : Fin K,
          behavRegret (by omega) π.stepProb (indicatorLoss j)
            (dFam (T k.1) (T (k.1 + 1))) (T (k.1 + 1)) =
          behavCumLoss π.stepProb (indicatorLoss j)
            (dFam (T k.1) (T (k.1 + 1))) (T (k.1 + 1)) := by
        intro j
        simp [behavRegret, bestArmLoss_indicatorLoss]
      simp_rw [h0, behavCumLoss]
      exact Finset.sum_comm
    rw [hrew_reg]
    have hterm :
        ∀ τ : Fin (T (k.1 + 1)) → Fin K × Bool,
          ((K : ℝ) - 1) * (silentTrajProb π.stepProb (T (k.1 + 1)) τ *
            (if quietTraj (T k.1) (T (k.1 + 1)) τ then (1 : ℝ) else 0)) * (T (k.1 + 1) : ℝ) ≤
          ∑ j : Fin K,
            trajProb π.stepProb (indicatorLoss j) (dFam (T k.1) (T (k.1 + 1))) (T (k.1 + 1)) τ *
              (∑ t : Fin (T (k.1 + 1)), indicatorLoss j t.1 (τ t).1) := by
      intro τ
      by_cases hq : quietTraj (T k.1) (T (k.1 + 1)) τ
      · simp only [hq, ↓reduceIte, mul_one]
        have hprob : ∀ j : Fin K,
            trajProb π.stepProb (indicatorLoss j) (dFam (T k.1) (T (k.1 + 1))) (T (k.1 + 1)) τ =
              silentTrajProb π.stepProb (T (k.1 + 1)) τ :=
          fun j => hcouple k (indicatorLoss j) τ hq
        simp_rw [hprob, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        have hinner :
            ∑ t : Fin (T (k.1 + 1)), ∑ j : Fin K, indicatorLoss j t.1 (τ t).1 =
              (T (k.1 + 1) : ℝ) * ((K : ℝ) - 1) := by
          have ht : ∀ t : Fin (T (k.1 + 1)),
              ∑ j : Fin K, indicatorLoss j t.1 (τ t).1 = (K : ℝ) - 1 := fun t =>
            sum_indicatorLoss_arms (τ t).1
          simp_rw [ht]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [hinner]
        linarith
      · simp only [hq, ↓reduceIte, mul_zero, zero_mul]
        apply Finset.sum_nonneg
        intro j _
        apply mul_nonneg (trajProb_nonneg π _ _ _ τ)
        exact Finset.sum_nonneg (fun t _ => (indicatorLoss_valid j t.1 (τ t).1).1)
    calc
      ((K : ℝ) - 1) *
          (∑ τ : Fin (T (k.1 + 1)) → Fin K × Bool,
            silentTrajProb π.stepProb (T (k.1 + 1)) τ *
              (if quietTraj (T k.1) (T (k.1 + 1)) τ then (1 : ℝ) else 0)) * (T (k.1 + 1) : ℝ)
          = ∑ τ : Fin (T (k.1 + 1)) → Fin K × Bool,
              ((K : ℝ) - 1) * (silentTrajProb π.stepProb (T (k.1 + 1)) τ *
                (if quietTraj (T k.1) (T (k.1 + 1)) τ then (1 : ℝ) else 0)) * (T (k.1 + 1) : ℝ) := by
        rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ ∑ τ : Fin (T (k.1 + 1)) → Fin K × Bool,
            ∑ j : Fin K,
              trajProb π.stepProb (indicatorLoss j) (dFam (T k.1) (T (k.1 + 1))) (T (k.1 + 1)) τ *
                (∑ t : Fin (T (k.1 + 1)), indicatorLoss j t.1 (τ t).1) :=
        Finset.sum_le_sum (fun τ _ => hterm τ)
  have havg : ((M : ℝ) - (C : ℝ)) * ((K : ℝ) - 1) ≤
      ∑ k : Fin M, (∑ j : Fin K, behavRegret (by omega) π.stepProb (indicatorLoss j)
        (dFam (T k.1) (T (k.1 + 1))) (T (k.1 + 1))) / (T (k.1 + 1) : ℝ) := by
    have hsum_k :
        ((K : ℝ) - 1) *
          (∑ τ : Fin (T M) → Fin K × Bool,
            silentTrajProb π.stepProb (T M) τ *
              ((Finset.univ.filter (fun k : Fin M => quietTrajBlock T k.1 τ)).card : ℝ)) ≤
        ∑ k : Fin M, (∑ j : Fin K, behavRegret (by omega) π.stepProb (indicatorLoss j)
          (dFam (T k.1) (T (k.1 + 1))) (T (k.1 + 1))) / (T (k.1 + 1) : ℝ) := by
      calc
        ((K : ℝ) - 1) *
            (∑ τ : Fin (T M) → Fin K × Bool,
              silentTrajProb π.stepProb (T M) τ *
                ((Finset.univ.filter (fun k : Fin M => quietTrajBlock T k.1 τ)).card : ℝ))
            = ∑ k : Fin M, ((K : ℝ) - 1) *
                (∑ τ : Fin (T M) → Fin K × Bool,
                  silentTrajProb π.stepProb (T M) τ *
                    (if quietTrajBlock T k.1 τ then (1 : ℝ) else 0)) := by
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro τ _
          rw [← Finset.mul_sum]
          congr 1
          simp [Finset.sum_boole]
        _ ≤ ∑ k : Fin M, (∑ j : Fin K, behavRegret (by omega) π.stepProb (indicatorLoss j)
              (dFam (T k.1) (T (k.1 + 1))) (T (k.1 + 1))) / (T (k.1 + 1) : ℝ) :=
          Finset.sum_le_sum (fun k _ => hblock k)
    have htau : ∀ τ : Fin (T M) → Fin K × Bool,
        silentTrajProb π.stepProb (T M) τ * ((M : ℝ) - (C : ℝ)) ≤
          silentTrajProb π.stepProb (T M) τ *
            ((Finset.univ.filter (fun k : Fin M => quietTrajBlock T k.1 τ)).card : ℝ) := by
      intro τ
      by_cases hp : 0 < silentTrajProb π.stepProb (T M) τ
      · apply mul_le_mul_of_nonneg_left _ (le_of_lt hp)
        have hcap := silent_traj_admit_le_cap π (T M) (T M) le_rfl τ hp
        have hnat := quietTrajBlocks_card_ge T hT τ hcap
        have hreal : (M : ℝ) ≤
            ((Finset.univ.filter (fun k : Fin M => quietTrajBlock T k.1 τ)).card : ℝ) + (C : ℝ) := by
          exact_mod_cast hnat
        linarith
      · have h0 : silentTrajProb π.stepProb (T M) τ = 0 :=
          le_antisymm (not_lt.mp hp) (silentTrajProb_nonneg π (T M) τ)
        simp [h0]
    have htotal : ((M : ℝ) - (C : ℝ)) ≤
        ∑ τ : Fin (T M) → Fin K × Bool,
          silentTrajProb π.stepProb (T M) τ *
            ((Finset.univ.filter (fun k : Fin M => quietTrajBlock T k.1 τ)).card : ℝ) := by
      calc
        ((M : ℝ) - (C : ℝ))
            = (∑ τ : Fin (T M) → Fin K × Bool, silentTrajProb π.stepProb (T M) τ) *
                ((M : ℝ) - (C : ℝ)) := by
          rw [silentTrajProb_sum_one π (T M), one_mul]
        _ = ∑ τ : Fin (T M) → Fin K × Bool,
              silentTrajProb π.stepProb (T M) τ * ((M : ℝ) - (C : ℝ)) := by
          rw [Finset.sum_mul]
        _ ≤ ∑ τ : Fin (T M) → Fin K × Bool,
              silentTrajProb π.stepProb (T M) τ *
                ((Finset.univ.filter (fun k : Fin M => quietTrajBlock T k.1 τ)).card : ℝ) :=
          Finset.sum_le_sum (fun τ _ => htau τ)
    calc
      ((M : ℝ) - (C : ℝ)) * ((K : ℝ) - 1)
          = ((K : ℝ) - 1) * ((M : ℝ) - (C : ℝ)) := mul_comm _ _
      _ ≤ ((K : ℝ) - 1) *
            (∑ τ : Fin (T M) → Fin K × Bool,
              silentTrajProb π.stepProb (T M) τ *
                ((Finset.univ.filter (fun k : Fin M => quietTrajBlock T k.1 τ)).card : ℝ)) :=
        mul_le_mul_of_nonneg_left htotal hK1
      _ ≤ ∑ k : Fin M, (∑ j : Fin K, behavRegret (by omega) π.stepProb (indicatorLoss j)
            (dFam (T k.1) (T (k.1 + 1))) (T (k.1 + 1))) / (T (k.1 + 1) : ℝ) :=
        hsum_k
  exact exists_pair_of_double_sum_ge hK hM T hT
    (fun k j => behavRegret (by omega) π.stepProb (indicatorLoss j)
      (dFam (T k.1) (T (k.1 + 1))) (T (k.1 + 1)))
    havg

theorem behav_exists_linear_regret {K C M : ℕ} (hK : 2 ≤ K) (hM : 1 ≤ M)
    (π : BehavLearner K C) (T : ℕ → ℕ) (hT : ∀ k < M, T k < T (k + 1)) :
    ∃ (k : Fin M) (j : Fin K),
      ((1 - (C : ℝ) / (M : ℝ)) * (1 - 1 / (K : ℝ))) * (T (k.1 + 1) : ℝ) ≤
        behavRegret (by omega) π.stepProb (indicatorLoss j)
          (blockDelay (T k.1) (T (k.1 + 1))) (T (k.1 + 1)) := by
  apply behav_exists_linear_regret_gen hK hM π T hT blockDelay
  intro k ℓ τ hq
  apply trajProb_eq_silent_of_no_release
  intro u s _ _ hadm
  by_cases hlt : u.1 < T k.1
  · simp only [blockDelay, hlt, ↓reduceIte]
    omega
  · have hfalse := hq u (Nat.le_of_not_lt hlt)
    rw [hfalse] at hadm
    cases hadm

theorem behav_exists_linear_regret_strict {K C M : ℕ} (hK : 2 ≤ K) (hM : 1 ≤ M)
    (π : BehavLearner K C) (T : ℕ → ℕ) (hT : ∀ k < M, T k < T (k + 1)) :
    ∃ (k : Fin M) (j : Fin K),
      ((1 - (C : ℝ) / (M : ℝ)) * (1 - 1 / (K : ℝ))) * (T (k.1 + 1) : ℝ) ≤
        behavRegret (by omega) π.stepProb (indicatorLoss j)
          (strictBlockDelay (T k.1) (T (k.1 + 1))) (T (k.1 + 1)) := by
  apply behav_exists_linear_regret_gen hK hM π T hT strictBlockDelay
  intro k ℓ τ hq
  apply trajProb_eq_silent_of_no_release
  intro u s _ hs hadm
  by_cases hlt : u.1 < T k.1
  · simp only [strictBlockDelay, hlt, ↓reduceIte]
    omega
  · have hfalse := hq u (Nat.le_of_not_lt hlt)
    rw [hfalse] at hadm
    cases hadm

-- Section 5: Geometric Horizons, Instance Validity, Target Bound, and Main Disproof

def geomSchedule (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => r ^ (k + 1)

def targetBound (T D K C : ℕ) : ℝ :=
  (((T : ℝ) * ((D : ℝ) + (T : ℝ)) * (K : ℝ)) / (C : ℝ)) ^ ((1 : ℝ) / 3) +
    Real.sqrt (((D : ℝ) + (T : ℝ)) * Real.log (K : ℝ))

lemma geomSchedule_strictMono {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    geomSchedule r k < geomSchedule r (k + 1) := by
  cases k with
  | zero =>
    simp only [geomSchedule, zero_add, pow_one]
    omega
  | succ k =>
    simp only [geomSchedule]
    exact Nat.pow_lt_pow_right (by omega : 1 < r) (Nat.lt_succ_self (k + 1))

lemma geomSchedule_ge_r {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    r ≤ geomSchedule r (k + 1) := by
  simp only [geomSchedule]
  calc
    r = r ^ 1 := (pow_one r).symm
    _ ≤ r ^ (k + 1) := Nat.pow_le_pow_right hr (Nat.succ_le_succ (Nat.zero_le k))

lemma totalDelay_blockDelay {T_prev T_k : ℕ} (h : T_prev ≤ T_k) :
    totalDelay (blockDelay T_prev T_k) T_k = T_prev * T_k := by
  unfold totalDelay blockDelay
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  have hfilt : (Finset.range T_k).filter (fun t => t < T_prev) = Finset.range T_prev := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun ht => ht.2, fun ht => ⟨lt_of_lt_of_le ht h, ht⟩⟩
  rw [hfilt, Finset.card_range]

lemma totalDelay_strictBlockDelay_le {T_prev T_k : ℕ} (h : T_prev ≤ T_k) :
    totalDelay (strictBlockDelay T_prev T_k) T_k ≤ T_prev * T_k := by
  rw [← totalDelay_blockDelay h]
  unfold totalDelay
  apply Finset.sum_le_sum
  intro t _
  unfold strictBlockDelay blockDelay
  split_ifs <;> omega

lemma capacity_condition_of_ge {K C T D : ℕ} (hK : 1 ≤ K) (hT : C ^ 2 * K ≤ T) :
    (C : ℝ) ≤ ((D : ℝ) + (T : ℝ)) / Real.sqrt ((T : ℝ) * (K : ℝ)) := by
  by_cases hC0 : C = 0
  · subst hC0
    simp only [Nat.cast_zero]
    positivity
  have hCpos : 0 < C := Nat.pos_of_ne_zero hC0
  have hTpos_nat : 0 < T := lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos hCpos) hK) hT
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hTpos_nat
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hsqrt_pos : 0 < Real.sqrt ((T : ℝ) * (K : ℝ)) := Real.sqrt_pos.mpr (mul_pos hTpos hKpos)
  rw [le_div_iff₀ hsqrt_pos]
  have hsq : ((C : ℝ) * Real.sqrt ((T : ℝ) * (K : ℝ))) ^ 2 ≤ (T : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hCKT : (C : ℝ) ^ 2 * (K : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    nlinarith
  have hCT : (C : ℝ) * Real.sqrt ((T : ℝ) * (K : ℝ)) ≤ (T : ℝ) := by
    nlinarith [sq_nonneg ((T : ℝ) - (C : ℝ) * Real.sqrt ((T : ℝ) * (K : ℝ))),
      mul_nonneg (Nat.cast_nonneg C) (Real.sqrt_nonneg ((T : ℝ) * (K : ℝ)))]
  have hD : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
  linarith

lemma geom_delay_plus_T_le {r : ℕ} (hr : 1 ≤ r) (k : ℕ) {D : ℕ}
    (hD : D ≤ geomSchedule r k * geomSchedule r (k + 1)) :
    (D : ℝ) + (geomSchedule r (k + 1) : ℝ) ≤
      2 * (geomSchedule r (k + 1) : ℝ) ^ 2 / (r : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  rw [le_div_iff₀ hr_pos]
  have hnat : (D + geomSchedule r (k + 1)) * r ≤ 2 * (geomSchedule r (k + 1)) ^ 2 := by
    cases k with
    | zero =>
      simp only [geomSchedule, zero_mul, zero_add, pow_one] at hD ⊢
      have hD0 : D = 0 := Nat.le_zero.mp hD
      subst hD0
      nlinarith
    | succ k =>
      have hTprev : geomSchedule r (k + 1) * r = geomSchedule r (k + 2) := by
        simp [geomSchedule, pow_succ]
      have hge : r ≤ geomSchedule r (k + 2) := geomSchedule_ge_r hr (k + 1)
      have h1 : D * r ≤ geomSchedule r (k + 2) ^ 2 := by
        calc
          D * r ≤ (geomSchedule r (k + 1) * geomSchedule r (k + 2)) * r :=
            Nat.mul_le_mul_right r hD
          _ = (geomSchedule r (k + 1) * r) * geomSchedule r (k + 2) := by ring
          _ = geomSchedule r (k + 2) ^ 2 := by rw [hTprev, sq]
      have h2 : geomSchedule r (k + 2) * r ≤ geomSchedule r (k + 2) ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul_left _ hge
      linarith
  exact_mod_cast hnat

lemma targetBound_le_geometric {T D K C r : ℕ}
    (hK : 2 ≤ K) (hC : 1 ≤ C) (hr : 1 ≤ r)
    (hDT : (D : ℝ) + (T : ℝ) ≤ 2 * (T : ℝ) ^ 2 / (r : ℝ)) :
    targetBound T D K C ≤
      (((2 * (K : ℝ) / (C : ℝ)) ^ ((1 : ℝ) / 3) + Real.sqrt (2 * Real.log (K : ℝ))) /
        (r : ℝ) ^ ((1 : ℝ) / 3)) * (T : ℝ) := by
  have hTnn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hCpos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (by omega : 0 < C)
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hlogK : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K))
  -- First term: cubic root.
  have hterm1 :
      (((T : ℝ) * ((D : ℝ) + (T : ℝ)) * (K : ℝ)) / (C : ℝ)) ^ ((1 : ℝ) / 3) ≤
        ((2 * (K : ℝ) / (C : ℝ)) ^ ((1 : ℝ) / 3) / (r : ℝ) ^ ((1 : ℝ) / 3)) * (T : ℝ) := by
    have hinner : ((T : ℝ) * ((D : ℝ) + (T : ℝ)) * (K : ℝ)) / (C : ℝ) ≤
        ((2 * (K : ℝ) / (C : ℝ)) / (r : ℝ)) * (T : ℝ) ^ (3 : ℕ) := by
      have hmul : (T : ℝ) * ((D : ℝ) + (T : ℝ)) * (K : ℝ) ≤
          (T : ℝ) * (2 * (T : ℝ) ^ 2 / (r : ℝ)) * (K : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (le_of_lt hKpos)
        exact mul_le_mul_of_nonneg_left hDT hTnn
      have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hCpos)
      calc
        ((T : ℝ) * ((D : ℝ) + (T : ℝ)) * (K : ℝ)) / (C : ℝ)
            ≤ ((T : ℝ) * (2 * (T : ℝ) ^ 2 / (r : ℝ)) * (K : ℝ)) / (C : ℝ) := hdiv
        _ = ((2 * (K : ℝ) / (C : ℝ)) / (r : ℝ)) * (T : ℝ) ^ (3 : ℕ) := by ring
    calc
      (((T : ℝ) * ((D : ℝ) + (T : ℝ)) * (K : ℝ)) / (C : ℝ)) ^ ((1 : ℝ) / 3)
          ≤ (((2 * (K : ℝ) / (C : ℝ)) / (r : ℝ)) * (T : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow (by positivity) hinner (by norm_num)
      _ = ((2 * (K : ℝ) / (C : ℝ)) / (r : ℝ)) ^ ((1 : ℝ) / 3) *
            ((T : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) :=
        Real.mul_rpow (by positivity) (by positivity)
      _ = ((2 * (K : ℝ) / (C : ℝ)) ^ ((1 : ℝ) / 3) / (r : ℝ) ^ ((1 : ℝ) / 3)) * (T : ℝ) := by
        rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast (T : ℝ) 3,
          ← Real.rpow_mul hTnn]
        norm_num
  -- Second term: square root.
  have hterm2 :
      Real.sqrt (((D : ℝ) + (T : ℝ)) * Real.log (K : ℝ)) ≤
        (Real.sqrt (2 * Real.log (K : ℝ)) / (r : ℝ) ^ ((1 : ℝ) / 3)) * (T : ℝ) := by
    have hinner : ((D : ℝ) + (T : ℝ)) * Real.log (K : ℝ) ≤
        ((2 * Real.log (K : ℝ)) / (r : ℝ)) * (T : ℝ) ^ 2 := by
      calc
        ((D : ℝ) + (T : ℝ)) * Real.log (K : ℝ)
            ≤ (2 * (T : ℝ) ^ 2 / (r : ℝ)) * Real.log (K : ℝ) :=
          mul_le_mul_of_nonneg_right hDT hlogK
        _ = ((2 * Real.log (K : ℝ)) / (r : ℝ)) * (T : ℝ) ^ 2 := by ring
    have hsqrt_le : Real.sqrt (((D : ℝ) + (T : ℝ)) * Real.log (K : ℝ)) ≤
        (Real.sqrt (2 * Real.log (K : ℝ)) / Real.sqrt (r : ℝ)) * (T : ℝ) := by
      calc
        Real.sqrt (((D : ℝ) + (T : ℝ)) * Real.log (K : ℝ))
            ≤ Real.sqrt (((2 * Real.log (K : ℝ)) / (r : ℝ)) * (T : ℝ) ^ 2) :=
          Real.sqrt_le_sqrt hinner
        _ = Real.sqrt ((2 * Real.log (K : ℝ)) / (r : ℝ)) * Real.sqrt ((T : ℝ) ^ 2) :=
          Real.sqrt_mul (by positivity) _
        _ = (Real.sqrt (2 * Real.log (K : ℝ)) / Real.sqrt (r : ℝ)) * (T : ℝ) := by
          rw [Real.sqrt_div (by positivity), Real.sqrt_sq hTnn]
    have hr_pow : (r : ℝ) ^ ((1 : ℝ) / 3) ≤ Real.sqrt (r : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hr_ge1 (by norm_num)
    have hdiv_le : Real.sqrt (2 * Real.log (K : ℝ)) / Real.sqrt (r : ℝ) ≤
        Real.sqrt (2 * Real.log (K : ℝ)) / (r : ℝ) ^ ((1 : ℝ) / 3) :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.rpow_pos_of_pos hr_pos _) hr_pow
    exact le_trans hsqrt_le (mul_le_mul_of_nonneg_right hdiv_le hTnn)
  unfold targetBound
  calc
    (((T : ℝ) * ((D : ℝ) + (T : ℝ)) * (K : ℝ)) / (C : ℝ)) ^ ((1 : ℝ) / 3) +
        Real.sqrt (((D : ℝ) + (T : ℝ)) * Real.log (K : ℝ))
        ≤ ((2 * (K : ℝ) / (C : ℝ)) ^ ((1 : ℝ) / 3) / (r : ℝ) ^ ((1 : ℝ) / 3)) * (T : ℝ) +
          (Real.sqrt (2 * Real.log (K : ℝ)) / (r : ℝ) ^ ((1 : ℝ) / 3)) * (T : ℝ) :=
      add_le_add hterm1 hterm2
    _ = (((2 * (K : ℝ) / (C : ℝ)) ^ ((1 : ℝ) / 3) + Real.sqrt (2 * Real.log (K : ℝ))) /
          (r : ℝ) ^ ((1 : ℝ) / 3)) * (T : ℝ) := by ring

-- Elementary log-vs-power bound: (log r)^m ≤ (6 (m + 1))^m * r^(1/6) for r ≥ 1.
lemma log_pow_le_rpow_sixth {r : ℝ} (hr : 1 ≤ r) (m : ℕ) :
    (Real.log r) ^ m ≤ (6 * ((m : ℝ) + 1)) ^ m * r ^ ((1 : ℝ) / 6) := by
  have hr_pos : 0 < r := by linarith
  have hlog_nn : 0 ≤ Real.log r := Real.log_nonneg hr
  let c : ℝ := 6 * ((m : ℝ) + 1)
  have hc_pos : 0 < c := by positivity
  have hstep : Real.log r ≤ c * r ^ (1 / c) := by
    have hexp := Real.add_one_le_exp (Real.log r / c)
    have hlt : Real.log r / c ≤ Real.exp (Real.log r / c) := by linarith
    have hrpow : Real.exp (Real.log r / c) = r ^ (1 / c) := by
      rw [Real.rpow_def_of_pos hr_pos, div_eq_mul_inv, one_div]
    rw [hrpow] at hlt
    have hmul := (div_le_iff₀ hc_pos).mp hlt
    linarith
  have hpow : (Real.log r) ^ m ≤ (c * r ^ (1 / c)) ^ m :=
    pow_le_pow_left₀ hlog_nn hstep m
  rw [mul_pow, ← Real.rpow_natCast (r ^ (1 / c)) m, ← Real.rpow_mul (le_of_lt hr_pos)] at hpow
  have hexp_le : 1 / c * (m : ℝ) ≤ (1 : ℝ) / 6 := by
    have hcm : (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
    have h1 : (m : ℝ) / (6 * ((m : ℝ) + 1)) ≤ 1 / 6 := by
      rw [div_le_div_iff₀ hc_pos (by norm_num : (0 : ℝ) < 6)]
      linarith
    simpa [c, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h1
  have hrpow_le : r ^ (1 / c * (m : ℝ)) ≤ r ^ ((1 : ℝ) / 6) :=
    Real.rpow_le_rpow_of_exponent_le hr hexp_le
  exact le_trans hpow (mul_le_mul_of_nonneg_left hrpow_le (by positivity))

-- Explicit counterexample scale r(K, C, A, p) for Corollary 1.
def baseRateConst (K C : ℕ) : ℝ :=
  (2 * (K : ℝ) / (C : ℝ)) ^ ((1 : ℝ) / 3) + Real.sqrt (2 * Real.log (K : ℝ))

def gammaConst (K C : ℕ) (A p : ℝ) : ℝ :=
  let M : ℕ := 2 * C
  let m : ℕ := Nat.ceil p
  A * ((6 * ((m : ℝ) + 1) * ((M : ℝ) + 2)) ^ m) * baseRateConst K C

def counterexampleRatio (K C : ℕ) (A p : ℝ) : ℕ :=
  let Γ := gammaConst K C A p
  max 4 (max (C ^ 2 * K + 1) (Nat.floor ((2 * (K : ℝ) * Γ / ((K : ℝ) - 1)) ^ (6 : ℕ)) + 1))

lemma polylog_targetBound_lt_linear {K C : ℕ} (hK : 2 ≤ K) (hC : 1 ≤ C)
    {A p : ℝ} (hA : 0 < A)
    (k : Fin (2 * C)) {D : ℕ}
    (hD : D ≤ geomSchedule (counterexampleRatio K C A p) k.1 *
      geomSchedule (counterexampleRatio K C A p) (k.1 + 1)) :
    let r := counterexampleRatio K C A p
    let T := geomSchedule r (k.1 + 1)
    A * (1 + Real.log ((T : ℝ) * (K : ℝ))) ^ p * targetBound T D K C <
      ((1 - (C : ℝ) / ((2 * C : ℕ) : ℝ)) * (1 - 1 / (K : ℝ))) * (T : ℝ) := by
  let M : ℕ := 2 * C
  let m : ℕ := Nat.ceil p
  let r : ℕ := counterexampleRatio K C A p
  let T : ℕ := geomSchedule r (k.1 + 1)
  have hr4 : 4 ≤ r := le_max_left 4 _
  have hrCK : C ^ 2 * K + 1 ≤ r := le_trans (le_max_left _ _) (le_max_right 4 _)
  have hrFloor : Nat.floor ((2 * (K : ℝ) * gammaConst K C A p / ((K : ℝ) - 1)) ^ (6 : ℕ)) + 1 ≤ r :=
    le_trans (le_max_right _ _) (le_max_right 4 _)
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hK_ge2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (by omega : 0 < C)
  have hK_le_r : (K : ℝ) ≤ (r : ℝ) := by
    have hCK_ge_K : K ≤ C ^ 2 * K := by
      have hC2 : 1 ≤ C ^ 2 := by nlinarith
      nlinarith
    exact_mod_cast (by omega : K ≤ r)
  have hlog_r_gt1 : 1 < Real.log (r : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hr_pos]
    have hinv : (2 / 3 : ℝ) ≤ (Real.exp (1 / 3 : ℝ))⁻¹ := by
      have h := Real.add_one_le_exp (-(1 / 3 : ℝ))
      rw [Real.exp_neg] at h
      linarith
    have hexp13 : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
      have hpos : 0 < Real.exp (1 / 3 : ℝ) := Real.exp_pos _
      have hmul := mul_le_mul_of_nonneg_right hinv (le_of_lt hpos)
      rw [inv_mul_cancel₀ (ne_of_gt hpos)] at hmul
      linarith
    have hexp1 : Real.exp 1 ≤ (3 / 2 : ℝ) ^ (3 : ℕ) := by
      have hcube : Real.exp 1 = (Real.exp (1 / 3 : ℝ)) ^ (3 : ℕ) := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [hcube]
      exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hexp13 3
    have hr4r : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr4
    linarith [show (3 / 2 : ℝ) ^ (3 : ℕ) < 4 by norm_num]
  have hT_eq : (T : ℝ) = (r : ℝ) ^ (k.1 + 1) := by
    simp [T, geomSchedule]
  have hT_pos : (0 : ℝ) < (T : ℝ) := by
    rw [hT_eq]
    positivity
  -- Step A: 1 + log(T * K) ≤ (M + 2) * log r.
  have hlog_TK_le : 1 + Real.log ((T : ℝ) * (K : ℝ)) ≤ ((M : ℝ) + 2) * Real.log (r : ℝ) := by
    rw [Real.log_mul (ne_of_gt hT_pos) (ne_of_gt hK_pos), hT_eq, Real.log_pow]
    have hk_le : ((k.1 + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt k.2)
    have hlogK_le : Real.log (K : ℝ) ≤ Real.log (r : ℝ) := Real.log_le_log hK_pos hK_le_r
    have hk_mul : ((k.1 + 1 : ℕ) : ℝ) * Real.log (r : ℝ) ≤ (M : ℝ) * Real.log (r : ℝ) :=
      mul_le_mul_of_nonneg_right hk_le (by linarith)
    linarith
  have hlog_TK_ge1 : 1 ≤ 1 + Real.log ((T : ℝ) * (K : ℝ)) := by
    have hTK1 : (1 : ℝ) ≤ (T : ℝ) * (K : ℝ) := by
      have hT1 : (1 : ℝ) ≤ (T : ℝ) := by
        rw [hT_eq]
        exact one_le_pow₀ hr_ge1
      nlinarith
    linarith [Real.log_nonneg hTK1]
  -- Step B: (1 + log(T * K)) ^ p ≤ ((M + 2) * log r) ^ m.
  have hpoly_le : (1 + Real.log ((T : ℝ) * (K : ℝ))) ^ p ≤
      (((M : ℝ) + 2) * Real.log (r : ℝ)) ^ m := by
    have hpm : p ≤ (m : ℝ) := Nat.le_ceil p
    calc
      (1 + Real.log ((T : ℝ) * (K : ℝ))) ^ p
          ≤ (1 + Real.log ((T : ℝ) * (K : ℝ))) ^ (m : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hlog_TK_ge1 hpm
      _ = (1 + Real.log ((T : ℝ) * (K : ℝ))) ^ m := Real.rpow_natCast _ m
      _ ≤ (((M : ℝ) + 2) * Real.log (r : ℝ)) ^ m :=
        pow_le_pow_left₀ (by linarith) hlog_TK_le m
  -- Step C: apply log_pow_le_rpow_sixth.
  have hpoly_rpow : (1 + Real.log ((T : ℝ) * (K : ℝ))) ^ p ≤
      (6 * ((m : ℝ) + 1) * ((M : ℝ) + 2)) ^ m * (r : ℝ) ^ ((1 : ℝ) / 6) := by
    calc
      (1 + Real.log ((T : ℝ) * (K : ℝ))) ^ p
          ≤ (((M : ℝ) + 2) * Real.log (r : ℝ)) ^ m := hpoly_le
      _ = ((M : ℝ) + 2) ^ m * (Real.log (r : ℝ)) ^ m := mul_pow _ _ _
      _ ≤ ((M : ℝ) + 2) ^ m * ((6 * ((m : ℝ) + 1)) ^ m * (r : ℝ) ^ ((1 : ℝ) / 6)) :=
        mul_le_mul_of_nonneg_left (log_pow_le_rpow_sixth hr_ge1 m) (by positivity)
      _ = (6 * ((m : ℝ) + 1) * ((M : ℝ) + 2)) ^ m * (r : ℝ) ^ ((1 : ℝ) / 6) := by
        rw [← mul_assoc, ← mul_pow, mul_comm ((M : ℝ) + 2)]
  -- Step D: combine with targetBound_le_geometric.
  have hDT := geom_delay_plus_T_le (by omega : 1 ≤ r) k.1 hD
  have hB := targetBound_le_geometric hK hC (by omega : 1 ≤ r) hDT
  have hB_nn : 0 ≤ targetBound T D K C := by
    unfold targetBound
    positivity
  have hcomb : A * (1 + Real.log ((T : ℝ) * (K : ℝ))) ^ p * targetBound T D K C ≤
      (gammaConst K C A p / (r : ℝ) ^ ((1 : ℝ) / 6)) * (T : ℝ) := by
    have hmul1 : A * (1 + Real.log ((T : ℝ) * (K : ℝ))) ^ p ≤
        A * ((6 * ((m : ℝ) + 1) * ((M : ℝ) + 2)) ^ m * (r : ℝ) ^ ((1 : ℝ) / 6)) :=
      mul_le_mul_of_nonneg_left hpoly_rpow (le_of_lt hA)
    have hr_split : (r : ℝ) ^ ((1 : ℝ) / 3) =
        (r : ℝ) ^ ((1 : ℝ) / 6) * (r : ℝ) ^ ((1 : ℝ) / 6) := by
      rw [← Real.rpow_add hr_pos]
      norm_num
    have hr6_pos : 0 < (r : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hr_pos _
    calc
      A * (1 + Real.log ((T : ℝ) * (K : ℝ))) ^ p * targetBound T D K C
          ≤ (A * ((6 * ((m : ℝ) + 1) * ((M : ℝ) + 2)) ^ m * (r : ℝ) ^ ((1 : ℝ) / 6))) *
              ((baseRateConst K C / (r : ℝ) ^ ((1 : ℝ) / 3)) * (T : ℝ)) := by
        apply mul_le_mul hmul1 hB hB_nn (by positivity)
      _ = (gammaConst K C A p / (r : ℝ) ^ ((1 : ℝ) / 6)) * (T : ℝ) := by
        unfold gammaConst
        rw [hr_split]
        field_simp [ne_of_gt hr6_pos]
        dsimp only [m, M]
        ring
  -- Step E: compare Γ / r^(1/6) < (K - 1) / (2 * K) = (1 - C / (2C)) * (1 - 1 / K).
  have hΓ_pos : 0 < gammaConst K C A p := by
    unfold gammaConst baseRateConst
    have h1 : 0 < (2 * (K : ℝ) / (C : ℝ)) ^ ((1 : ℝ) / 3) :=
      Real.rpow_pos_of_pos (by positivity) _
    have h2 : 0 ≤ Real.sqrt (2 * Real.log (K : ℝ)) := Real.sqrt_nonneg _
    have hbase : 0 < (2 * (K : ℝ) / (C : ℝ)) ^ ((1 : ℝ) / 3) + Real.sqrt (2 * Real.log (K : ℝ)) := by
      linarith
    positivity
  have hQ_pos : 0 < 2 * (K : ℝ) * gammaConst K C A p / ((K : ℝ) - 1) := by
    have : 0 < (K : ℝ) - 1 := by linarith
    positivity
  have hQ_lt_r : (2 * (K : ℝ) * gammaConst K C A p / ((K : ℝ) - 1)) ^ (6 : ℕ) < (r : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((2 * (K : ℝ) * gammaConst K C A p / ((K : ℝ) - 1)) ^ (6 : ℕ))
    have hcast :
        ((Nat.floor ((2 * (K : ℝ) * gammaConst K C A p / ((K : ℝ) - 1)) ^ (6 : ℕ)) + 1 : ℕ) : ℝ) ≤
          (r : ℝ) := by
      exact_mod_cast hrFloor
    push_cast at hcast
    linarith
  have hQ_lt_r6 : 2 * (K : ℝ) * gammaConst K C A p / ((K : ℝ) - 1) < (r : ℝ) ^ ((1 : ℝ) / 6) := by
    have hlt := Real.rpow_lt_rpow (by positivity) hQ_lt_r (by norm_num : (0 : ℝ) < 1 / 6)
    rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (le_of_lt hQ_pos)] at hlt
    norm_num at hlt
    exact hlt
  have hstrict : gammaConst K C A p / (r : ℝ) ^ ((1 : ℝ) / 6) <
      (1 - (C : ℝ) / ((2 * C : ℕ) : ℝ)) * (1 - 1 / (K : ℝ)) := by
    have hr6_pos : 0 < (r : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hr_pos _
    have hK1_pos : 0 < (K : ℝ) - 1 := by linarith
    have heq : (1 - (C : ℝ) / ((2 * C : ℕ) : ℝ)) * (1 - 1 / (K : ℝ)) =
        ((K : ℝ) - 1) / (2 * (K : ℝ)) := by
      push_cast
      field_simp [ne_of_gt hC_pos, ne_of_gt hK_pos]
      ring
    rw [heq, div_lt_div_iff₀ hr6_pos (by positivity)]
    have hmul := (div_lt_iff₀ hK1_pos).mp hQ_lt_r6
    linarith
  have hfinal : (gammaConst K C A p / (r : ℝ) ^ ((1 : ℝ) / 6)) * (T : ℝ) <
      ((1 - (C : ℝ) / ((2 * C : ℕ) : ℝ)) * (1 - 1 / (K : ℝ))) * (T : ℝ) :=
    mul_lt_mul_of_pos_right hstrict hT_pos
  exact lt_of_le_of_lt hcomb hfinal

-- Corollary 1(3) ratio bound for geometric schedules.
theorem geometric_ratio_lower_bound {K C M r : ℕ}
    (hK : 2 ≤ K) (hC : 1 ≤ C) (hM : 1 ≤ M) (hr : max 3 (C ^ 2 * K) ≤ r)
    {Ω : Type*} [MeasurableSpace Ω] (L : RandLearner K C Ω) :
    ∃ (k : Fin M) (j : Fin K),
      let T := geomSchedule r (k.1 + 1)
      let d := blockDelay (geomSchedule r k.1) T
      let D := totalDelay d T
      3 ≤ T ∧
      ValidLoss (indicatorLoss j) ∧
      (∀ t < T, d t ≤ T) ∧
      D = geomSchedule r k.1 * T ∧
      (C : ℝ) ≤ ((D : ℝ) + (T : ℝ)) / Real.sqrt ((T : ℝ) * (K : ℝ)) ∧
      targetBound T D K C ≤ (baseRateConst K C / (r : ℝ) ^ ((1 : ℝ) / 3)) * (T : ℝ) ∧
      ((1 - (C : ℝ) / (M : ℝ)) * (1 - 1 / (K : ℝ))) / baseRateConst K C * (r : ℝ) ^ ((1 : ℝ) / 3) ≤
        randRegret (by omega) L (indicatorLoss j) d T / targetBound T D K C := by
  have hr3 : 3 ≤ r := le_trans (le_max_left _ _) hr
  have hrCK : C ^ 2 * K ≤ r := le_trans (le_max_right _ _) hr
  have hTmono : ∀ k < M, geomSchedule r k < geomSchedule r (k + 1) :=
    fun k _ => geomSchedule_strictMono (by omega) k
  obtain ⟨k, j, hreg⟩ := rand_exists_linear_regret hK hM L (geomSchedule r) hTmono
  refine ⟨k, j, ?_⟩
  set T := geomSchedule r (k.1 + 1)
  set d := blockDelay (geomSchedule r k.1) T
  set D := totalDelay d T
  have hT_ge_r : r ≤ T := geomSchedule_ge_r (by omega) k.1
  have hT3 : 3 ≤ T := le_trans hr3 hT_ge_r
  have hD_eq : D = geomSchedule r k.1 * T :=
    totalDelay_blockDelay (Nat.le_of_lt (geomSchedule_strictMono (by omega) k.1))
  have hcap : (C : ℝ) ≤ ((D : ℝ) + (T : ℝ)) / Real.sqrt ((T : ℝ) * (K : ℝ)) :=
    capacity_condition_of_ge (by omega) (le_trans hrCK hT_ge_r)
  have hDT : (D : ℝ) + (T : ℝ) ≤ 2 * (T : ℝ) ^ 2 / (r : ℝ) :=
    geom_delay_plus_T_le (by omega) k.1 (le_of_eq hD_eq)
  have hB_le : targetBound T D K C ≤ (baseRateConst K C / (r : ℝ) ^ ((1 : ℝ) / 3)) * (T : ℝ) :=
    targetBound_le_geometric hK hC (by omega) hDT
  have hB_pos : 0 < targetBound T D K C := by
    unfold targetBound
    have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
    have h1 : 0 < (((T : ℝ) * ((D : ℝ) + (T : ℝ)) * (K : ℝ)) / (C : ℝ)) ^ ((1 : ℝ) / 3) :=
      Real.rpow_pos_of_pos (by positivity) _
    have h2 : 0 ≤ Real.sqrt (((D : ℝ) + (T : ℝ)) * Real.log (K : ℝ)) := Real.sqrt_nonneg _
    linarith
  have hbase_pos : 0 < baseRateConst K C := by
    unfold baseRateConst
    have h1 : 0 < (2 * (K : ℝ) / (C : ℝ)) ^ ((1 : ℝ) / 3) :=
      Real.rpow_pos_of_pos (by positivity) _
    have h2 : 0 ≤ Real.sqrt (2 * Real.log (K : ℝ)) := Real.sqrt_nonneg _
    linarith
  have hr3_pos : 0 < (r : ℝ) ^ ((1 : ℝ) / 3) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < r)) _
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hd_le : ∀ t < T, d t ≤ T := by
    intro t _
    unfold d blockDelay
    split_ifs <;> omega
  refine ⟨hT3, indicatorLoss_valid j, hd_le, hD_eq, hcap, hB_le, ?_⟩
  rw [le_div_iff₀ hB_pos]
  by_cases hMC : (M : ℝ) < (C : ℝ)
  · have hneg : ((1 - (C : ℝ) / (M : ℝ)) * (1 - 1 / (K : ℝ))) ≤ 0 := by
      have h1 : 1 - (C : ℝ) / (M : ℝ) < 0 := by
        have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
        have : 1 < (C : ℝ) / (M : ℝ) := (one_lt_div hMpos).mpr hMC
        linarith
      have h2 : 0 ≤ 1 - 1 / (K : ℝ) := by
        have : 1 / (K : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ K)) (by positivity)
        linarith
      nlinarith
    have hlhs_le : ((1 - (C : ℝ) / (M : ℝ)) * (1 - 1 / (K : ℝ))) / baseRateConst K C *
        (r : ℝ) ^ ((1 : ℝ) / 3) * targetBound T D K C ≤ 0 := by
      have hdiv_le : ((1 - (C : ℝ) / (M : ℝ)) * (1 - 1 / (K : ℝ))) / baseRateConst K C ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hneg (le_of_lt hbase_pos)
      have hmul_le : ((1 - (C : ℝ) / (M : ℝ)) * (1 - 1 / (K : ℝ))) / baseRateConst K C *
          (r : ℝ) ^ ((1 : ℝ) / 3) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hdiv_le (le_of_lt hr3_pos)
      exact mul_nonpos_of_nonpos_of_nonneg hmul_le (le_of_lt hB_pos)
    have hreg_nn : 0 ≤ randRegret (by omega) L (indicatorLoss j) d T := by
      rw [randRegret_eq_integral (by omega) L (indicatorLoss_valid j)]
      exact integral_nonneg (fun ω => detRegret_indicatorLoss_nonneg (by omega) (L.det ω).step j d T)
    linarith
  · have hnn : 0 ≤ ((1 - (C : ℝ) / (M : ℝ)) * (1 - 1 / (K : ℝ))) := by
      have hCM : (C : ℝ) ≤ (M : ℝ) := not_lt.mp hMC
      have h1 : 0 ≤ 1 - (C : ℝ) / (M : ℝ) := by
        have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
        have : (C : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hMpos).mpr hCM
        linarith
      have h2 : 0 ≤ 1 - 1 / (K : ℝ) := by
        have : 1 / (K : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ K)) (by positivity)
        linarith
      exact mul_nonneg h1 h2
    have hfac_nn : 0 ≤ ((1 - (C : ℝ) / (M : ℝ)) * (1 - 1 / (K : ℝ))) / baseRateConst K C *
        (r : ℝ) ^ ((1 : ℝ) / 3) := by
      exact mul_nonneg (div_nonneg hnn (le_of_lt hbase_pos)) (le_of_lt hr3_pos)
    calc
      ((1 - (C : ℝ) / (M : ℝ)) * (1 - 1 / (K : ℝ))) / baseRateConst K C *
          (r : ℝ) ^ ((1 : ℝ) / 3) * targetBound T D K C
          ≤ ((1 - (C : ℝ) / (M : ℝ)) * (1 - 1 / (K : ℝ))) / baseRateConst K C *
              (r : ℝ) ^ ((1 : ℝ) / 3) * ((baseRateConst K C / (r : ℝ) ^ ((1 : ℝ) / 3)) * (T : ℝ)) :=
        mul_le_mul_of_nonneg_left hB_le hfac_nn
      _ = ((1 - (C : ℝ) / (M : ℝ)) * (1 - 1 / (K : ℝ))) * (T : ℝ) := by
        field_simp [ne_of_gt hbase_pos, ne_of_gt hr3_pos]
      _ ≤ randRegret (by omega) L (indicatorLoss j) d T := hreg

-- Main Disproof Theorem for arbitrary probability-space randomized learners.
theorem frl_559_disproof_randomized
    (K C : ℕ) (hK : 2 ≤ K) (hC : 1 ≤ C)
    {Ω : Type*} [MeasurableSpace Ω] (L : RandLearner K C Ω)
    (A p : ℝ) (hA : 0 < A) (_hp : 0 ≤ p) :
    ∃ (T : ℕ) (ℓ : ℕ → Fin K → ℝ) (d : ℕ → ℕ),
      3 ≤ T ∧
      ValidLoss ℓ ∧
      (∀ t < T, d t ≤ T) ∧
      (C : ℝ) ≤ ((totalDelay d T : ℝ) + (T : ℝ)) / Real.sqrt ((T : ℝ) * (K : ℝ)) ∧
      A * (1 + Real.log ((T : ℝ) * (K : ℝ))) ^ p * targetBound T (totalDelay d T) K C <
        randRegret (by omega) L ℓ d T := by
  let r := counterexampleRatio K C A p
  have hr4 : 4 ≤ r := le_max_left 4 _
  have hrCK : C ^ 2 * K + 1 ≤ r := le_trans (le_max_left _ _) (le_max_right 4 _)
  have hTmono : ∀ k < 2 * C, geomSchedule r k < geomSchedule r (k + 1) :=
    fun k _ => geomSchedule_strictMono (by omega) k
  obtain ⟨k, j, hreg⟩ := rand_exists_linear_regret hK (by omega : 1 ≤ 2 * C) L (geomSchedule r) hTmono
  refine ⟨geomSchedule r (k.1 + 1), indicatorLoss j,
    blockDelay (geomSchedule r k.1) (geomSchedule r (k.1 + 1)), ?_⟩
  have hT_ge_r : r ≤ geomSchedule r (k.1 + 1) := geomSchedule_ge_r (by omega) k.1
  have hD_eq : totalDelay (blockDelay (geomSchedule r k.1) (geomSchedule r (k.1 + 1)))
      (geomSchedule r (k.1 + 1)) = geomSchedule r k.1 * geomSchedule r (k.1 + 1) :=
    totalDelay_blockDelay (Nat.le_of_lt (geomSchedule_strictMono (by omega) k.1))
  have hbeat := polylog_targetBound_lt_linear hK hC hA k (le_of_eq hD_eq)
  refine ⟨by omega, indicatorLoss_valid j, ?_, ?_, lt_of_lt_of_le hbeat hreg⟩
  · intro t _
    unfold blockDelay
    split_ifs <;> omega
  · exact capacity_condition_of_ge (by omega) (by omega)

-- Strict no-post-horizon-arrival variant (Remark 1) for arbitrary randomized learners.
theorem frl_559_disproof_randomized_strict
    (K C : ℕ) (hK : 2 ≤ K) (hC : 1 ≤ C)
    {Ω : Type*} [MeasurableSpace Ω] (L : RandLearner K C Ω)
    (A p : ℝ) (hA : 0 < A) (_hp : 0 ≤ p) :
    ∃ (T : ℕ) (ℓ : ℕ → Fin K → ℝ) (d : ℕ → ℕ),
      3 ≤ T ∧
      ValidLoss ℓ ∧
      (∀ t < T, t + d t < T) ∧
      (C : ℝ) ≤ ((totalDelay d T : ℝ) + (T : ℝ)) / Real.sqrt ((T : ℝ) * (K : ℝ)) ∧
      A * (1 + Real.log ((T : ℝ) * (K : ℝ))) ^ p * targetBound T (totalDelay d T) K C <
        randRegret (by omega) L ℓ d T := by
  let r := counterexampleRatio K C A p
  have hr4 : 4 ≤ r := le_max_left 4 _
  have hrCK : C ^ 2 * K + 1 ≤ r := le_trans (le_max_left _ _) (le_max_right 4 _)
  have hTmono : ∀ k < 2 * C, geomSchedule r k < geomSchedule r (k + 1) :=
    fun k _ => geomSchedule_strictMono (by omega) k
  obtain ⟨k, j, hreg⟩ :=
    rand_exists_linear_regret_strict hK (by omega : 1 ≤ 2 * C) L (geomSchedule r) hTmono
  refine ⟨geomSchedule r (k.1 + 1), indicatorLoss j,
    strictBlockDelay (geomSchedule r k.1) (geomSchedule r (k.1 + 1)), ?_⟩
  have hT_ge_r : r ≤ geomSchedule r (k.1 + 1) := geomSchedule_ge_r (by omega) k.1
  have hD_le : totalDelay (strictBlockDelay (geomSchedule r k.1) (geomSchedule r (k.1 + 1)))
      (geomSchedule r (k.1 + 1)) ≤ geomSchedule r k.1 * geomSchedule r (k.1 + 1) :=
    totalDelay_strictBlockDelay_le (Nat.le_of_lt (geomSchedule_strictMono (by omega) k.1))
  have hbeat := polylog_targetBound_lt_linear hK hC hA k hD_le
  refine ⟨by omega, indicatorLoss_valid j, ?_, ?_, lt_of_lt_of_le hbeat hreg⟩
  · intro t ht
    unfold strictBlockDelay
    split_ifs <;> omega
  · exact capacity_condition_of_ge (by omega) (by omega)

-- Main Disproof Theorem for behavioral causal Markov-kernel learners.
theorem frl_559_disproof_behavioral
    (K C : ℕ) (hK : 2 ≤ K) (hC : 1 ≤ C)
    (π : BehavLearner K C)
    (A p : ℝ) (hA : 0 < A) (_hp : 0 ≤ p) :
    ∃ (T : ℕ) (ℓ : ℕ → Fin K → ℝ) (d : ℕ → ℕ),
      3 ≤ T ∧
      ValidLoss ℓ ∧
      (∀ t < T, d t ≤ T) ∧
      (C : ℝ) ≤ ((totalDelay d T : ℝ) + (T : ℝ)) / Real.sqrt ((T : ℝ) * (K : ℝ)) ∧
      A * (1 + Real.log ((T : ℝ) * (K : ℝ))) ^ p * targetBound T (totalDelay d T) K C <
        behavRegret (by omega) π.stepProb ℓ d T := by
  let r := counterexampleRatio K C A p
  have hr4 : 4 ≤ r := le_max_left 4 _
  have hrCK : C ^ 2 * K + 1 ≤ r := le_trans (le_max_left _ _) (le_max_right 4 _)
  have hTmono : ∀ k < 2 * C, geomSchedule r k < geomSchedule r (k + 1) :=
    fun k _ => geomSchedule_strictMono (by omega) k
  obtain ⟨k, j, hreg⟩ :=
    behav_exists_linear_regret hK (by omega : 1 ≤ 2 * C) π (geomSchedule r) hTmono
  refine ⟨geomSchedule r (k.1 + 1), indicatorLoss j,
    blockDelay (geomSchedule r k.1) (geomSchedule r (k.1 + 1)), ?_⟩
  have hT_ge_r : r ≤ geomSchedule r (k.1 + 1) := geomSchedule_ge_r (by omega) k.1
  have hD_eq : totalDelay (blockDelay (geomSchedule r k.1) (geomSchedule r (k.1 + 1)))
      (geomSchedule r (k.1 + 1)) = geomSchedule r k.1 * geomSchedule r (k.1 + 1) :=
    totalDelay_blockDelay (Nat.le_of_lt (geomSchedule_strictMono (by omega) k.1))
  have hbeat := polylog_targetBound_lt_linear hK hC hA k (le_of_eq hD_eq)
  refine ⟨by omega, indicatorLoss_valid j, ?_, ?_, lt_of_lt_of_le hbeat hreg⟩
  · intro t _
    unfold blockDelay
    split_ifs <;> omega
  · exact capacity_condition_of_ge (by omega) (by omega)

-- Strict no-post-horizon-arrival variant (Remark 1) for behavioral causal learners.
theorem frl_559_disproof_behavioral_strict
    (K C : ℕ) (hK : 2 ≤ K) (hC : 1 ≤ C)
    (π : BehavLearner K C)
    (A p : ℝ) (hA : 0 < A) (_hp : 0 ≤ p) :
    ∃ (T : ℕ) (ℓ : ℕ → Fin K → ℝ) (d : ℕ → ℕ),
      3 ≤ T ∧
      ValidLoss ℓ ∧
      (∀ t < T, t + d t < T) ∧
      (C : ℝ) ≤ ((totalDelay d T : ℝ) + (T : ℝ)) / Real.sqrt ((T : ℝ) * (K : ℝ)) ∧
      A * (1 + Real.log ((T : ℝ) * (K : ℝ))) ^ p * targetBound T (totalDelay d T) K C <
        behavRegret (by omega) π.stepProb ℓ d T := by
  let r := counterexampleRatio K C A p
  have hr4 : 4 ≤ r := le_max_left 4 _
  have hrCK : C ^ 2 * K + 1 ≤ r := le_trans (le_max_left _ _) (le_max_right 4 _)
  have hTmono : ∀ k < 2 * C, geomSchedule r k < geomSchedule r (k + 1) :=
    fun k _ => geomSchedule_strictMono (by omega) k
  obtain ⟨k, j, hreg⟩ :=
    behav_exists_linear_regret_strict hK (by omega : 1 ≤ 2 * C) π (geomSchedule r) hTmono
  refine ⟨geomSchedule r (k.1 + 1), indicatorLoss j,
    strictBlockDelay (geomSchedule r k.1) (geomSchedule r (k.1 + 1)), ?_⟩
  have hT_ge_r : r ≤ geomSchedule r (k.1 + 1) := geomSchedule_ge_r (by omega) k.1
  have hD_le : totalDelay (strictBlockDelay (geomSchedule r k.1) (geomSchedule r (k.1 + 1)))
      (geomSchedule r (k.1 + 1)) ≤ geomSchedule r k.1 * geomSchedule r (k.1 + 1) :=
    totalDelay_strictBlockDelay_le (Nat.le_of_lt (geomSchedule_strictMono (by omega) k.1))
  have hbeat := polylog_targetBound_lt_linear hK hC hA k hD_le
  refine ⟨by omega, indicatorLoss_valid j, ?_, ?_, lt_of_lt_of_le hbeat hreg⟩
  · intro t ht
    unfold strictBlockDelay
    split_ifs <;> omega
  · exact capacity_condition_of_ge (by omega) (by omega)

end

end FrontierRL.DelayCapacity559

namespace FrontierRL.DelayCapacity559.Certificate

open MeasureTheory

def protocolAndValidInstances : Prop :=
  (∀ (K C : ℕ) (L : DetLearner K C) (ℓ : ℕ → Fin K → ℝ) (d : ℕ → ℕ),
    ValidLoss ℓ → ∀ t : ℕ,
      occupiedAt L.step ℓ d t ≤ C ∧
      occupiedAt L.step ℓ d t + (if detAdmit L.step ℓ d t = true then 1 else 0) ≤ C) ∧
  (∀ (K C : ℕ) (π : BehavLearner K C) (ℓ : ℕ → Fin K → ℝ) (d : ℕ → ℕ) (t : ℕ),
    (∀ τ : Fin t → Fin K × Bool, 0 ≤ trajProb π.stepProb ℓ d t τ) ∧
    ∑ τ : Fin t → Fin K × Bool, trajProb π.stepProb ℓ d t τ = 1) ∧
  (∀ (K C : ℕ) (hK : 0 < K) {Ω : Type*} [MeasurableSpace Ω] (L : RandLearner K C Ω)
      (ℓ : ℕ → Fin K → ℝ) (d : ℕ → ℕ) (T : ℕ),
    ValidLoss ℓ →
    randRegret hK L ℓ d T = ∫ ω, detRegret hK (L.det ω).step ℓ d T ∂L.μ) ∧
  (∀ (K C r k : ℕ), 2 ≤ K → 1 ≤ C → max 3 (C ^ 2 * K) ≤ r → ∀ j : Fin K,
    let T := geomSchedule r (k + 1)
    let Tprev := geomSchedule r k
    3 ≤ T ∧
    ValidLoss (indicatorLoss j) ∧
    (∀ t < T, blockDelay Tprev T t ≤ T) ∧
    (∀ t < T, t + strictBlockDelay Tprev T t < T) ∧
    totalDelay (blockDelay Tprev T) T = Tprev * T ∧
    totalDelay (strictBlockDelay Tprev T) T ≤ Tprev * T ∧
    (C : ℝ) ≤ ((totalDelay (blockDelay Tprev T) T : ℝ) + (T : ℝ)) / Real.sqrt ((T : ℝ) * (K : ℝ)) ∧
    (C : ℝ) ≤ ((totalDelay (strictBlockDelay Tprev T) T : ℝ) + (T : ℝ)) / Real.sqrt ((T : ℝ) * (K : ℝ)))

theorem checkedProtocolAndValidInstances : protocolAndValidInstances := by
  refine ⟨fun K C L ℓ d hℓ t => detLearner_occupied_le L hℓ d t,
    fun _ _ π ℓ d t => ⟨trajProb_nonneg π ℓ d t, trajProb_sum_one π ℓ d t⟩,
    fun _ _ hK _ _ L ℓ d T hℓ => randRegret_eq_integral hK L hℓ d T, ?_⟩
  intro K C r k hK hC hr j
  have hr3 : 3 ≤ r := le_trans (le_max_left _ _) hr
  have hrCK : C ^ 2 * K ≤ r := le_trans (le_max_right _ _) hr
  have hT_ge_r : r ≤ geomSchedule r (k + 1) := geomSchedule_ge_r (by omega) k
  have hTlt : geomSchedule r k < geomSchedule r (k + 1) := geomSchedule_strictMono (by omega) k
  refine ⟨le_trans hr3 hT_ge_r, indicatorLoss_valid j, ?_, ?_,
    totalDelay_blockDelay (Nat.le_of_lt hTlt),
    totalDelay_strictBlockDelay_le (Nat.le_of_lt hTlt),
    capacity_condition_of_ge (by omega) (le_trans hrCK hT_ge_r),
    capacity_condition_of_ge (by omega) (le_trans hrCK hT_ge_r)⟩
  · intro t _
    unfold blockDelay
    split_ifs <;> omega
  · intro t ht
    unfold strictBlockDelay
    split_ifs <;> omega

def zeroFeedbackCoupling : Prop :=
  (∀ (K : ℕ) (step : DetPolicy K) (ℓ : ℕ → Fin K → ℝ) (T : ℕ),
    ∀ t ≤ T, runDet step ℓ (fun _ => T) t = runSilent step t) ∧
  (∀ (K C : ℕ) (L : DetLearner K C) (T : ℕ),
    ((Finset.range T).filter (fun t => silentAdmit L.step t = true)).card ≤ C) ∧
  (∀ (K C M : ℕ) (L : DetLearner K C) (T : ℕ → ℕ),
    (∀ k < M, T k < T (k + 1)) → M ≤ (quietBlocks L.step T M).card + C) ∧
  (∀ (K : ℕ) (step : DetPolicy K) (T_prev T_k : ℕ) (ℓ : ℕ → Fin K → ℝ),
    (∀ u, T_prev ≤ u → u < T_k → silentAdmit step u = false) →
    (∀ t ≤ T_k, runDet step ℓ (blockDelay T_prev T_k) t = runSilent step t) ∧
    (∀ t < T_k, runDet step ℓ (strictBlockDelay T_prev T_k) t = runSilent step t))

theorem checkedZeroFeedbackCoupling : zeroFeedbackCoupling :=
  ⟨fun _ step ℓ T => silent_eq_allLongDelay step ℓ T,
   fun _ _ L T => silent_admit_card_le_cap L T,
   fun _ _ M L T hT => quietBlocks_card_ge L T M hT,
   fun _ step T_prev T_k ℓ hq =>
     ⟨zero_feedback_coupling step T_prev T_k ℓ hq,
      zero_feedback_coupling_strict step T_prev T_k ℓ hq⟩⟩

def pointwiseAveraging : Prop :=
  ∀ (K C M : ℕ) (hK : 2 ≤ K) (L : DetLearner K C) (T : ℕ → ℕ),
    (∀ k < M, T k < T (k + 1)) →
    ((M : ℝ) - (C : ℝ)) * ((K : ℝ) - 1) ≤
      ∑ k : Fin M,
        (∑ j : Fin K, detRegret (by omega) L.step (indicatorLoss j)
          (blockDelay (T k.1) (T (k.1 + 1))) (T (k.1 + 1))) / (T (k.1 + 1) : ℝ) ∧
    ((M : ℝ) - (C : ℝ)) * ((K : ℝ) - 1) ≤
      ∑ k : Fin M,
        (∑ j : Fin K, detRegret (by omega) L.step (indicatorLoss j)
          (strictBlockDelay (T k.1) (T (k.1 + 1))) (T (k.1 + 1))) / (T (k.1 + 1) : ℝ)

theorem checkedPointwiseAveraging : pointwiseAveraging :=
  fun _ _ M hK L T hT =>
    ⟨pointwise_det_lower_bound hK L T M hT, pointwise_det_lower_bound_strict hK L T M hT⟩

def randomizedLinearRegret : Prop :=
  (∀ (K C M : ℕ) (hK : 2 ≤ K) (hM : 1 ≤ M)
      {Ω : Type*} [MeasurableSpace Ω] (L : RandLearner K C Ω) (T : ℕ → ℕ),
    (∀ k < M, T k < T (k + 1)) →
    (∃ (k : Fin M) (j : Fin K),
      ((1 - (C : ℝ) / (M : ℝ)) * (1 - 1 / (K : ℝ))) * (T (k.1 + 1) : ℝ) ≤
        randRegret (by omega) L (indicatorLoss j)
          (blockDelay (T k.1) (T (k.1 + 1))) (T (k.1 + 1))) ∧
    (∃ (k : Fin M) (j : Fin K),
      ((1 - (C : ℝ) / (M : ℝ)) * (1 - 1 / (K : ℝ))) * (T (k.1 + 1) : ℝ) ≤
        randRegret (by omega) L (indicatorLoss j)
          (strictBlockDelay (T k.1) (T (k.1 + 1))) (T (k.1 + 1)))) ∧
  (∀ (K C M : ℕ) (hK : 2 ≤ K) (hM : 1 ≤ M) (π : BehavLearner K C) (T : ℕ → ℕ),
    (∀ k < M, T k < T (k + 1)) →
    (∃ (k : Fin M) (j : Fin K),
      ((1 - (C : ℝ) / (M : ℝ)) * (1 - 1 / (K : ℝ))) * (T (k.1 + 1) : ℝ) ≤
        behavRegret (by omega) π.stepProb (indicatorLoss j)
          (blockDelay (T k.1) (T (k.1 + 1))) (T (k.1 + 1))) ∧
    (∃ (k : Fin M) (j : Fin K),
      ((1 - (C : ℝ) / (M : ℝ)) * (1 - 1 / (K : ℝ))) * (T (k.1 + 1) : ℝ) ≤
        behavRegret (by omega) π.stepProb (indicatorLoss j)
          (strictBlockDelay (T k.1) (T (k.1 + 1))) (T (k.1 + 1))))

theorem checkedRandomizedLinearRegret : randomizedLinearRegret :=
  ⟨fun _ _ _ hK hM _ _ L T hT =>
     ⟨rand_exists_linear_regret hK hM L T hT, rand_exists_linear_regret_strict hK hM L T hT⟩,
   fun _ _ _ hK hM π T hT =>
     ⟨behav_exists_linear_regret hK hM π T hT, behav_exists_linear_regret_strict hK hM π T hT⟩⟩

def geometricTargetBound : Prop :=
  ∀ (K C M r : ℕ) (hK : 2 ≤ K) (hC : 1 ≤ C) (hM : 1 ≤ M) (hr : max 3 (C ^ 2 * K) ≤ r)
    {Ω : Type*} [MeasurableSpace Ω] (L : RandLearner K C Ω),
    ∃ (k : Fin M) (j : Fin K),
      let T := geomSchedule r (k.1 + 1)
      let d := blockDelay (geomSchedule r k.1) T
      let D := totalDelay d T
      3 ≤ T ∧
      ValidLoss (indicatorLoss j) ∧
      (∀ t < T, d t ≤ T) ∧
      D = geomSchedule r k.1 * T ∧
      (C : ℝ) ≤ ((D : ℝ) + (T : ℝ)) / Real.sqrt ((T : ℝ) * (K : ℝ)) ∧
      targetBound T D K C ≤ (baseRateConst K C / (r : ℝ) ^ ((1 : ℝ) / 3)) * (T : ℝ) ∧
      ((1 - (C : ℝ) / (M : ℝ)) * (1 - 1 / (K : ℝ))) / baseRateConst K C * (r : ℝ) ^ ((1 : ℝ) / 3) ≤
        randRegret (by omega) L (indicatorLoss j) d T / targetBound T D K C

theorem checkedGeometricTargetBound : geometricTargetBound :=
  fun _ _ _ _ hK hC hM hr _ _ L => geometric_ratio_lower_bound hK hC hM hr L

def mainDisproof : Prop :=
  (∀ (K C : ℕ) (hK : 2 ≤ K) (hC : 1 ≤ C)
      {Ω : Type*} [MeasurableSpace Ω] (L : RandLearner K C Ω)
      (A p : ℝ), 0 < A → 0 ≤ p →
      ∃ (T : ℕ) (ℓ : ℕ → Fin K → ℝ) (d : ℕ → ℕ),
        3 ≤ T ∧
        ValidLoss ℓ ∧
        (∀ t < T, d t ≤ T) ∧
        (C : ℝ) ≤ ((totalDelay d T : ℝ) + (T : ℝ)) / Real.sqrt ((T : ℝ) * (K : ℝ)) ∧
        A * (1 + Real.log ((T : ℝ) * (K : ℝ))) ^ p * targetBound T (totalDelay d T) K C <
          randRegret (by omega) L ℓ d T) ∧
  (∀ (K C : ℕ) (hK : 2 ≤ K) (hC : 1 ≤ C)
      {Ω : Type*} [MeasurableSpace Ω] (L : RandLearner K C Ω)
      (A p : ℝ), 0 < A → 0 ≤ p →
      ∃ (T : ℕ) (ℓ : ℕ → Fin K → ℝ) (d : ℕ → ℕ),
        3 ≤ T ∧
        ValidLoss ℓ ∧
        (∀ t < T, t + d t < T) ∧
        (C : ℝ) ≤ ((totalDelay d T : ℝ) + (T : ℝ)) / Real.sqrt ((T : ℝ) * (K : ℝ)) ∧
        A * (1 + Real.log ((T : ℝ) * (K : ℝ))) ^ p * targetBound T (totalDelay d T) K C <
          randRegret (by omega) L ℓ d T)

theorem checkedMainDisproof : mainDisproof :=
  ⟨fun K C hK hC _ _ L A p hA hp => frl_559_disproof_randomized K C hK hC L A p hA hp,
   fun K C hK hC _ _ L A p hA hp => frl_559_disproof_randomized_strict K C hK hC L A p hA hp⟩

def behavioralDisproof : Prop :=
  (∀ (K C : ℕ) (hK : 2 ≤ K) (hC : 1 ≤ C)
      (π : BehavLearner K C) (A p : ℝ), 0 < A → 0 ≤ p →
      ∃ (T : ℕ) (ℓ : ℕ → Fin K → ℝ) (d : ℕ → ℕ),
        3 ≤ T ∧
        ValidLoss ℓ ∧
        (∀ t < T, d t ≤ T) ∧
        (C : ℝ) ≤ ((totalDelay d T : ℝ) + (T : ℝ)) / Real.sqrt ((T : ℝ) * (K : ℝ)) ∧
        A * (1 + Real.log ((T : ℝ) * (K : ℝ))) ^ p * targetBound T (totalDelay d T) K C <
          behavRegret (by omega) π.stepProb ℓ d T) ∧
  (∀ (K C : ℕ) (hK : 2 ≤ K) (hC : 1 ≤ C)
      (π : BehavLearner K C) (A p : ℝ), 0 < A → 0 ≤ p →
      ∃ (T : ℕ) (ℓ : ℕ → Fin K → ℝ) (d : ℕ → ℕ),
        3 ≤ T ∧
        ValidLoss ℓ ∧
        (∀ t < T, t + d t < T) ∧
        (C : ℝ) ≤ ((totalDelay d T : ℝ) + (T : ℝ)) / Real.sqrt ((T : ℝ) * (K : ℝ)) ∧
        A * (1 + Real.log ((T : ℝ) * (K : ℝ))) ^ p * targetBound T (totalDelay d T) K C <
          behavRegret (by omega) π.stepProb ℓ d T)

theorem checkedBehavioralDisproof : behavioralDisproof :=
  ⟨fun K C hK hC π A p hA hp => frl_559_disproof_behavioral K C hK hC π A p hA hp,
   fun K C hK hC π A p hA hp => frl_559_disproof_behavioral_strict K C hK hC π A p hA hp⟩

end FrontierRL.DelayCapacity559.Certificate

-- Public target comparisons and axiom reports.
example : FrontierRL.DelayCapacity559.Certificate.protocolAndValidInstances := FrontierRL.DelayCapacity559.Certificate.checkedProtocolAndValidInstances
#print axioms FrontierRL.DelayCapacity559.Certificate.checkedProtocolAndValidInstances
example : FrontierRL.DelayCapacity559.Certificate.zeroFeedbackCoupling := FrontierRL.DelayCapacity559.Certificate.checkedZeroFeedbackCoupling
#print axioms FrontierRL.DelayCapacity559.Certificate.checkedZeroFeedbackCoupling
example : FrontierRL.DelayCapacity559.Certificate.pointwiseAveraging := FrontierRL.DelayCapacity559.Certificate.checkedPointwiseAveraging
#print axioms FrontierRL.DelayCapacity559.Certificate.checkedPointwiseAveraging
example : FrontierRL.DelayCapacity559.Certificate.randomizedLinearRegret := FrontierRL.DelayCapacity559.Certificate.checkedRandomizedLinearRegret
#print axioms FrontierRL.DelayCapacity559.Certificate.checkedRandomizedLinearRegret
example : FrontierRL.DelayCapacity559.Certificate.geometricTargetBound := FrontierRL.DelayCapacity559.Certificate.checkedGeometricTargetBound
#print axioms FrontierRL.DelayCapacity559.Certificate.checkedGeometricTargetBound
example : FrontierRL.DelayCapacity559.Certificate.mainDisproof := FrontierRL.DelayCapacity559.Certificate.checkedMainDisproof
#print axioms FrontierRL.DelayCapacity559.Certificate.checkedMainDisproof
example : FrontierRL.DelayCapacity559.Certificate.behavioralDisproof := FrontierRL.DelayCapacity559.Certificate.checkedBehavioralDisproof
#print axioms FrontierRL.DelayCapacity559.Certificate.checkedBehavioralDisproof

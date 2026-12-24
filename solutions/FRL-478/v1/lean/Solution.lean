import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace FrontierRL.ExpertHalving478

open Finset Filter

noncomputable section

-- Section 1: Exact Unrestricted Binary Expert Prediction Game Model

abbrev Advice (n : ℕ) := Fin n → Bool
abbrev Round (n : ℕ) := Advice n × Bool
abbrev Seq (n : ℕ) := List (Round n)

def boolToReal (b : Bool) : ℝ :=
  if b then 1 else 0

abbrev ProbPred := { p : ℝ // 0 ≤ p ∧ p ≤ 1 }
abbrev ProbRule (n : ℕ) := Seq n → Advice n → ProbPred
abbrev DetRule (n : ℕ) := Seq n → Advice n → Bool

def detToProb {n : ℕ} (A : DetRule n) : ProbRule n :=
  fun h x => ⟨boolToReal (A h x), by unfold boolToReal; split_ifs <;> norm_num⟩

def expertMistakesSeq {n : ℕ} (σ : Seq n) (i : Fin n) : ℕ :=
  σ.countP (fun r => r.1 i != r.2)

def Admissible (n k : ℕ) (σ : Seq n) : Prop :=
  ∃ i : Fin n, expertMistakesSeq σ i ≤ k

def seqLoss {n : ℕ} (A : ProbRule n) (σ : Seq n) : ℝ :=
  ∑ t : Fin σ.length, |(A (σ.take t.1) (σ[t]).1).1 - boolToReal (σ[t]).2|

def worstLoss (n k : ℕ) (A : ProbRule n) : ENNReal :=
  ⨆ σ : { σ : Seq n // Admissible n k σ }, ENNReal.ofReal (seqLoss A σ.1)

def M_enn (n k : ℕ) : ENNReal :=
  ⨅ A : ProbRule n, worstLoss n k A

def M_D_enn (n k : ℕ) : ENNReal :=
  ⨅ A : DetRule n, worstLoss n k (detToProb A)

def M (n k : ℕ) : ℝ :=
  (M_enn n k).toReal

def M_D (n k : ℕ) : ℝ :=
  (M_D_enn n k).toReal

lemma seqLoss_nonneg {n : ℕ} (A : ProbRule n) (σ : Seq n) :
    0 ≤ seqLoss A σ :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

lemma seqLoss_nil {n : ℕ} (A : ProbRule n) :
    seqLoss A [] = 0 := by
  simp [seqLoss]

lemma seqLoss_append_singleton {n : ℕ} (A : ProbRule n) (σ : Seq n) (r : Round n) :
    seqLoss A (σ ++ [r]) = seqLoss A σ + |(A σ r.1).1 - boolToReal r.2| := by
  unfold seqLoss
  let e : Fin (σ.length + 1) ≃ Fin (σ ++ [r]).length :=
    finCongr (by simp)
  rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
  congr 1
  · apply Finset.sum_congr rfl
    intro t _
    have htake : (σ ++ [r]).take t.1 = σ.take t.1 :=
      List.take_append_of_le_length (Nat.le_of_lt t.2)
    have hget : (σ ++ [r])[t.1]'(by simp; omega) = σ[t.1] :=
      List.getElem_append_left t.2
    simp only [e, finCongr_apply, Fin.coe_cast, Fin.coe_castSucc, Fin.getElem_fin, htake, hget]
  · have htake : (σ ++ [r]).take σ.length = σ := by simp
    have hget : (σ ++ [r])[σ.length]'(by simp) = r := by simp
    simp only [e, finCongr_apply, Fin.coe_cast, Fin.val_last, Fin.getElem_fin, htake, hget]

lemma det_step_loss_eq (p y : Bool) :
    |boolToReal p - boolToReal y| = if p != y then 1 else 0 := by
  cases p <;> cases y <;> norm_num [boolToReal]

lemma M_nonneg (n k : ℕ) : 0 ≤ M n k :=
  ENNReal.toReal_nonneg

lemma M_D_nonneg (n k : ℕ) : 0 ≤ M_D n k :=
  ENNReal.toReal_nonneg

lemma M_enn_le_M_D_enn (n k : ℕ) : M_enn n k ≤ M_D_enn n k := by
  apply le_iInf
  intro A
  exact iInf_le (fun B : ProbRule n => worstLoss n k B) (detToProb A)

lemma M_D_le_of_rule {n k : ℕ} (A : DetRule n) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ σ : Seq n, Admissible n k σ → seqLoss (detToProb A) σ ≤ B) :
    M_D_enn n k ≤ ENNReal.ofReal B ∧ M_D n k ≤ B := by
  have hw : worstLoss n k (detToProb A) ≤ ENNReal.ofReal B := by
    apply iSup_le
    intro ⟨σ, hσ⟩
    exact ENNReal.ofReal_le_ofReal (h σ hσ)
  have henn : M_D_enn n k ≤ ENNReal.ofReal B :=
    le_trans (iInf_le (fun D : DetRule n => worstLoss n k (detToProb D)) A) hw
  exact ⟨henn, ENNReal.toReal_le_of_le_ofReal hB henn⟩

lemma le_M_of_forall_rule {n k : ℕ} (hfin : M_enn n k ≠ ⊤) {B : ℝ}
    (h : ∀ A : ProbRule n, ∃ σ : Seq n, Admissible n k σ ∧ B ≤ seqLoss A σ) :
    B ≤ M n k := by
  have henn : ENNReal.ofReal B ≤ M_enn n k := by
    apply le_iInf
    intro A
    obtain ⟨σ, hσ, hle⟩ := h A
    exact le_trans (ENNReal.ofReal_le_ofReal hle)
      (le_iSup (fun s : { s : Seq n // Admissible n k s } =>
        ENNReal.ofReal (seqLoss A s.1)) ⟨σ, hσ⟩)
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp henn

lemma le_M_D_of_forall_rule {n k : ℕ} (hfin : M_D_enn n k ≠ ⊤) {B : ℝ}
    (h : ∀ A : DetRule n, ∃ σ : Seq n, Admissible n k σ ∧ B ≤ seqLoss (detToProb A) σ) :
    B ≤ M_D n k := by
  have henn : ENNReal.ofReal B ≤ M_D_enn n k := by
    apply le_iInf
    intro A
    obtain ⟨σ, hσ, hle⟩ := h A
    exact le_trans (ENNReal.ofReal_le_ofReal hle)
      (le_iSup (fun s : { s : Seq n // Admissible n k s } =>
        ENNReal.ofReal (seqLoss (detToProb A) s.1)) ⟨σ, hσ⟩)
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp henn

-- Section 2: Lemma 1 (Advice-Alternation Learner: Deterministic Upper Bounds)

def canonAdvice {n : ℕ} (hn : 1 ≤ n) (x : Advice n) : Advice n :=
  fun i => xor (x ⟨0, hn⟩) (x i)

def allZeroAdvice (n : ℕ) : Advice n :=
  fun _ => false

def pairedAltStep {n : ℕ} (hn : 1 ≤ n) (b : Advice n → Bool) (r : Round n) : Advice n → Bool :=
  let c := canonAdvice hn r.1
  let p := xor (r.1 ⟨0, hn⟩) (b c)
  if c ≠ allZeroAdvice n ∧ r.2 ≠ p then
    Function.update b c (!(b c))
  else
    b

def pairedAltStatePrefix {n : ℕ} (hn : 1 ≤ n) (h : Seq n) : Advice n → Bool :=
  h.foldl (pairedAltStep hn) (fun _ => false)

def pairedAltRule {n : ℕ} (hn : 1 ≤ n) : DetRule n :=
  fun h x => xor (x ⟨0, hn⟩) (pairedAltStatePrefix hn h (canonAdvice hn x))

lemma pairedAltStatePrefix_nil {n : ℕ} (hn : 1 ≤ n) :
    pairedAltStatePrefix hn [] = fun _ => false := rfl

lemma pairedAltStatePrefix_append_singleton {n : ℕ} (hn : 1 ≤ n) (σ : Seq n) (r : Round n) :
    pairedAltStatePrefix hn (σ ++ [r]) = pairedAltStep hn (pairedAltStatePrefix hn σ) r := by
  simp [pairedAltStatePrefix, List.foldl_append]

lemma pairedAltStatePrefix_allZero {n : ℕ} (hn : 1 ≤ n) (σ : Seq n) :
    pairedAltStatePrefix hn σ (allZeroAdvice n) = false := by
  induction σ using List.reverseRecOn with
  | nil => rfl
  | append_singleton σ r ih =>
    rw [pairedAltStatePrefix_append_singleton]
    unfold pairedAltStep
    split_ifs with h
    · have hne : allZeroAdvice n ≠ canonAdvice hn r.1 := Ne.symm h.1
      rw [Function.update_of_ne hne]
      exact ih
    · exact ih

-- Mistake counts grouped by canonical advice class and relative label bit xor (x 0) y.
def classMistakesRel {n : ℕ} (hn : 1 ≤ n) (c : Advice n) (a : Bool) : Seq n → ℕ :=
  fun σ =>
    (Finset.univ.filter (fun t : Fin σ.length =>
      canonAdvice hn (σ[t]).1 = c ∧
      pairedAltRule hn (σ.take t.1) (σ[t]).1 ≠ (σ[t]).2 ∧
      xor ((σ[t]).1 ⟨0, hn⟩) (σ[t]).2 = a)).card

def classMistakesTot {n : ℕ} (hn : 1 ≤ n) (c : Advice n) (σ : Seq n) : ℕ :=
  (Finset.univ.filter (fun t : Fin σ.length =>
    canonAdvice hn (σ[t]).1 = c ∧
    pairedAltRule hn (σ.take t.1) (σ[t]).1 ≠ (σ[t]).2)).card

lemma classMistakesRel_nil {n : ℕ} (hn : 1 ≤ n) (c : Advice n) (a : Bool) :
    classMistakesRel hn c a [] = 0 := by
  simp [classMistakesRel]

lemma classMistakesTot_eq_add {n : ℕ} (hn : 1 ≤ n) (c : Advice n) (σ : Seq n) :
    classMistakesTot hn c σ = classMistakesRel hn c false σ + classMistakesRel hn c true σ := by
  unfold classMistakesTot classMistakesRel
  have hdisj : Disjoint
      (Finset.univ.filter (fun t : Fin σ.length =>
        canonAdvice hn (σ[t]).1 = c ∧
        pairedAltRule hn (σ.take t.1) (σ[t]).1 ≠ (σ[t]).2 ∧
        xor ((σ[t]).1 ⟨0, hn⟩) (σ[t]).2 = false))
      (Finset.univ.filter (fun t : Fin σ.length =>
        canonAdvice hn (σ[t]).1 = c ∧
        pairedAltRule hn (σ.take t.1) (σ[t]).1 ≠ (σ[t]).2 ∧
        xor ((σ[t]).1 ⟨0, hn⟩) (σ[t]).2 = true)) := by
    rw [Finset.disjoint_filter]
    intro t _ h1 h2
    rw [h1.2.2] at h2
    exact Bool.false_ne_true h2.2.2
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  cases xor ((σ[t]).1 ⟨0, hn⟩) (σ[t]).2 <;> simp

lemma classMistakesRel_append_singleton {n : ℕ} (hn : 1 ≤ n) (c : Advice n) (a : Bool)
    (σ : Seq n) (r : Round n) :
    classMistakesRel hn c a (σ ++ [r]) =
      classMistakesRel hn c a σ +
        if canonAdvice hn r.1 = c ∧ pairedAltRule hn σ r.1 ≠ r.2 ∧
           xor (r.1 ⟨0, hn⟩) r.2 = a then 1 else 0 := by
  unfold classMistakesRel
  rw [Finset.card_filter, Finset.card_filter]
  let e : Fin (σ.length + 1) ≃ Fin (σ ++ [r]).length := finCongr (by simp)
  rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
  congr 1
  · apply Finset.sum_congr rfl
    intro t _
    have htake : (σ ++ [r]).take t.1 = σ.take t.1 :=
      List.take_append_of_le_length (Nat.le_of_lt t.2)
    have hget : (σ ++ [r])[t.1]'(by simp; omega) = σ[t.1] :=
      List.getElem_append_left t.2
    simp only [e, finCongr_apply, Fin.coe_cast, Fin.coe_castSucc, Fin.getElem_fin, htake, hget]
  · have htake : (σ ++ [r]).take σ.length = σ := by simp
    have hget : (σ ++ [r])[σ.length]'(by simp) = r := by simp
    simp only [e, finCongr_apply, Fin.coe_cast, Fin.val_last, Fin.getElem_fin, htake, hget]

lemma pairedAlt_invariant {n : ℕ} (hn : 1 ≤ n) (c : Advice n) (hc : c ≠ allZeroAdvice n)
    (σ : Seq n) :
    classMistakesRel hn c true σ =
      classMistakesRel hn c false σ + (pairedAltStatePrefix hn σ c).toNat := by
  induction σ using List.reverseRecOn with
  | nil => simp [classMistakesRel_nil, pairedAltStatePrefix_nil]
  | append_singleton σ r ih =>
    rw [classMistakesRel_append_singleton, classMistakesRel_append_singleton,
      pairedAltStatePrefix_append_singleton]
    unfold pairedAltStep
    by_cases hmatch : canonAdvice hn r.1 = c ∧ pairedAltRule hn σ r.1 ≠ r.2
    · obtain ⟨hcan, hmis⟩ := hmatch
      have hcond : canonAdvice hn r.1 ≠ allZeroAdvice n ∧
          r.2 ≠ xor (r.1 ⟨0, hn⟩) (pairedAltStatePrefix hn σ (canonAdvice hn r.1)) := by
        refine ⟨by rwa [hcan], ?_⟩
        intro heq
        exact hmis (by unfold pairedAltRule; exact heq.symm)
      rw [if_pos hcond, hcan, Function.update_self]
      have hbit : xor (r.1 ⟨0, hn⟩) r.2 = !(pairedAltStatePrefix hn σ c) := by
        have hne : r.2 ≠ xor (r.1 ⟨0, hn⟩) (pairedAltStatePrefix hn σ c) := by
          simpa [hcan] using hcond.2
        cases h1 : r.1 ⟨0, hn⟩ <;> cases h2 : r.2 <;>
          cases h3 : pairedAltStatePrefix hn σ c <;> simp_all
      cases hst : pairedAltStatePrefix hn σ c
      · rw [hst] at hbit ih
        simp only [Bool.not_false] at hbit
        simp [hmis, hbit, ih]
      · rw [hst] at hbit ih
        simp only [Bool.not_true] at hbit
        simp [hmis, hbit, ih]
    · have h1 : ¬ (canonAdvice hn r.1 = c ∧ pairedAltRule hn σ r.1 ≠ r.2 ∧
          xor (r.1 ⟨0, hn⟩) r.2 = true) := fun h => hmatch ⟨h.1, h.2.1⟩
      have h2 : ¬ (canonAdvice hn r.1 = c ∧ pairedAltRule hn σ r.1 ≠ r.2 ∧
          xor (r.1 ⟨0, hn⟩) r.2 = false) := fun h => hmatch ⟨h.1, h.2.1⟩
      rw [if_neg h1, if_neg h2, Nat.add_zero, Nat.add_zero]
      split_ifs with hupd
      · have hne : c ≠ canonAdvice hn r.1 := by
          intro heq
          apply hmatch
          refine ⟨heq.symm, ?_⟩
          intro heq2
          exact hupd.2 (by unfold pairedAltRule at heq2; exact heq2.symm)
        rw [Function.update_of_ne hne]
        exact ih
      · exact ih

lemma pairedAlt_allZero_false_zero {n : ℕ} (hn : 1 ≤ n) (σ : Seq n) :
    classMistakesRel hn (allZeroAdvice n) false σ = 0 := by
  unfold classMistakesRel
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t _ h
  obtain ⟨hcan, hmis, hxor⟩ := h
  apply hmis
  unfold pairedAltRule
  rw [hcan, pairedAltStatePrefix_allZero]
  cases h1 : (σ[t]).1 ⟨0, hn⟩ <;> cases h2 : (σ[t]).2 <;> simp_all

lemma pairedAlt_expert_class_bound {n : ℕ} (hn : 1 ≤ n) (c : Advice n) (i : Fin n) (σ : Seq n) :
    classMistakesRel hn c (!(c i)) σ ≤
      (Finset.univ.filter (fun t : Fin σ.length =>
        canonAdvice hn (σ[t]).1 = c ∧ (σ[t]).1 i ≠ (σ[t]).2)).card := by
  apply Finset.card_le_card
  intro t ht
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
  refine ⟨ht.1, ?_⟩
  have hci : xor ((σ[t]).1 ⟨0, hn⟩) ((σ[t]).1 i) = c i := by
    have := congrFun ht.1 i
    simpa [canonAdvice] using this
  have hxy := ht.2.2
  cases h0 : (σ[t]).1 ⟨0, hn⟩ <;> cases hi : (σ[t]).1 i <;>
    cases hy : (σ[t]).2 <;> cases hc : c i <;> simp_all

lemma pairedAlt_class_ineq {n : ℕ} (hn : 1 ≤ n) (c : Advice n) (i : Fin n) (σ : Seq n) :
    classMistakesTot hn c σ ≤
      2 * (Finset.univ.filter (fun t : Fin σ.length =>
        canonAdvice hn (σ[t]).1 = c ∧ (σ[t]).1 i ≠ (σ[t]).2)).card +
      (if c = allZeroAdvice n then 0 else 1) := by
  have hexp := pairedAlt_expert_class_bound hn c i σ
  by_cases hc : c = allZeroAdvice n
  · subst hc
    rw [if_pos rfl, Nat.add_zero, classMistakesTot_eq_add, pairedAlt_allZero_false_zero,
      Nat.zero_add]
    have hci : (!allZeroAdvice n i) = true := rfl
    rw [hci] at hexp
    omega
  · rw [if_neg hc, classMistakesTot_eq_add]
    have hinv := pairedAlt_invariant hn c hc σ
    have hst : (pairedAltStatePrefix hn σ c).toNat ≤ 1 := by
      cases pairedAltStatePrefix hn σ c <;> simp
    cases hci : c i
    · simp only [hci, Bool.not_false] at hexp
      omega
    · simp only [hci, Bool.not_true] at hexp
      omega

lemma card_canon_classes {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter (fun c : Advice n => c ⟨0, hn⟩ = false)).card = 2 ^ (n - 1) := by
  let S := { c : Advice n // c ⟨0, hn⟩ = false }
  let e : S ≃ (Fin (n - 1) → Bool) :=
    { toFun := fun c j => c.1 ⟨j.1 + 1, by omega⟩
      invFun := fun f =>
        ⟨fun i => if h : i.1 = 0 then false else f ⟨i.1 - 1, by omega⟩, by simp⟩
      left_inv := by
        intro ⟨c, hc⟩
        apply Subtype.ext
        funext i
        by_cases h0 : i.1 = 0
        · have hi : i = ⟨0, hn⟩ := Fin.ext h0
          subst hi
          simpa using hc.symm
        · simp only [h0, ↓reduceDIte]
          congr 1
          ext
          dsimp only
          omega
      right_inv := by
        intro f
        funext j
        simp }
  have hcard : Fintype.card S = 2 ^ (n - 1) := by
    rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  simpa [S, Fintype.card_subtype] using hcard

lemma seqLoss_pairedAltRule_le {n k : ℕ} (hn : 1 ≤ n) (σ : Seq n) (hσ : Admissible n k σ) :
    seqLoss (detToProb (pairedAltRule hn)) σ ≤
      2 * (k : ℝ) + ((2 ^ (n - 1) - 1 : ℕ) : ℝ) := by
  obtain ⟨i, hi⟩ := hσ
  let Cset : Finset (Advice n) := Finset.univ.filter (fun c : Advice n => c ⟨0, hn⟩ = false)
  have hCcard : Cset.card = 2 ^ (n - 1) := card_canon_classes hn
  have hzero_mem : allZeroAdvice n ∈ Cset := by simp [Cset, allZeroAdvice]
  have hloss_nat :
      seqLoss (detToProb (pairedAltRule hn)) σ =
        ((Finset.univ.filter (fun t : Fin σ.length =>
          pairedAltRule hn (σ.take t.1) (σ[t]).1 ≠ (σ[t]).2)).card : ℝ) := by
    unfold seqLoss
    simp only [detToProb, det_step_loss_eq]
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : pairedAltRule hn (σ.take t.1) (σ[t]).1 = (σ[t]).2
    · simp
    · simp
  have hpart_learner :
      (Finset.univ.filter (fun t : Fin σ.length =>
        pairedAltRule hn (σ.take t.1) (σ[t]).1 ≠ (σ[t]).2)).card =
      ∑ c ∈ Cset, classMistakesTot hn c σ := by
    have hmap : ∀ t ∈ Finset.univ.filter (fun t : Fin σ.length =>
        pairedAltRule hn (σ.take t.1) (σ[t]).1 ≠ (σ[t]).2),
        canonAdvice hn (σ[t]).1 ∈ Cset := by
      intro t _
      simp [Cset, canonAdvice]
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    apply Finset.sum_congr rfl
    intro c _
    unfold classMistakesTot
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hpart_expert :
      (Finset.univ.filter (fun t : Fin σ.length => (σ[t]).1 i ≠ (σ[t]).2)).card =
      ∑ c ∈ Cset, (Finset.univ.filter (fun t : Fin σ.length =>
        canonAdvice hn (σ[t]).1 = c ∧ (σ[t]).1 i ≠ (σ[t]).2)).card := by
    have hmap : ∀ t ∈ Finset.univ.filter (fun t : Fin σ.length => (σ[t]).1 i ≠ (σ[t]).2),
        canonAdvice hn (σ[t]).1 ∈ Cset := by
      intro t _
      simp [Cset, canonAdvice]
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    apply Finset.sum_congr rfl
    intro c _
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hexp_eq :
      (Finset.univ.filter (fun t : Fin σ.length => (σ[t]).1 i ≠ (σ[t]).2)).card =
      expertMistakesSeq σ i := by
    unfold expertMistakesSeq
    rw [List.countP_eq_length_filter]
    have hfin : (Finset.univ.filter (fun t : Fin σ.length => (σ[t]).1 i ≠ (σ[t]).2)).card =
        ((List.finRange σ.length).filter (fun t : Fin σ.length => (σ[t]).1 i != (σ[t]).2)).length := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange σ.length).filter _)]
      congr 1
      ext t
      simp
    rw [hfin]
    have hmap : σ = (List.finRange σ.length).map (fun t : Fin σ.length => σ[t]) := by
      apply List.ext_getElem
      · simp
      · intro j hj _
        simp
    conv_rhs => rw [hmap]
    rw [List.filter_map, List.length_map]
    rfl
  have hsum_ineq :
      ∑ c ∈ Cset, classMistakesTot hn c σ ≤
      2 * (∑ c ∈ Cset, (Finset.univ.filter (fun t : Fin σ.length =>
        canonAdvice hn (σ[t]).1 = c ∧ (σ[t]).1 i ≠ (σ[t]).2)).card) +
      (2 ^ (n - 1) - 1) := by
    calc
      ∑ c ∈ Cset, classMistakesTot hn c σ
          ≤ ∑ c ∈ Cset, (2 * (Finset.univ.filter (fun t : Fin σ.length =>
              canonAdvice hn (σ[t]).1 = c ∧ (σ[t]).1 i ≠ (σ[t]).2)).card +
              (if c = allZeroAdvice n then 0 else 1)) :=
        Finset.sum_le_sum (fun c _ => pairedAlt_class_ineq hn c i σ)
      _ = 2 * (∑ c ∈ Cset, (Finset.univ.filter (fun t : Fin σ.length =>
              canonAdvice hn (σ[t]).1 = c ∧ (σ[t]).1 i ≠ (σ[t]).2)).card) +
          ∑ c ∈ Cset, (if c = allZeroAdvice n then 0 else 1) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 2 * (∑ c ∈ Cset, (Finset.univ.filter (fun t : Fin σ.length =>
              canonAdvice hn (σ[t]).1 = c ∧ (σ[t]).1 i ≠ (σ[t]).2)).card) +
          (2 ^ (n - 1) - 1) := by
        congr 1
        have hsum_ite : ∑ c ∈ Cset, (if c = allZeroAdvice n then (0 : ℕ) else 1) =
            (Cset.erase (allZeroAdvice n)).card := by
          rw [← Finset.sum_erase_add _ _ hzero_mem, if_pos rfl, Nat.add_zero]
          have h1 : ∑ c ∈ Cset.erase (allZeroAdvice n),
              (if c = allZeroAdvice n then (0 : ℕ) else 1) =
              ∑ _c ∈ Cset.erase (allZeroAdvice n), (1 : ℕ) := by
            apply Finset.sum_congr rfl
            intro c hc
            rw [if_neg (Finset.ne_of_mem_erase hc)]
          rw [h1, Finset.sum_const, smul_eq_mul, mul_one]
        rw [hsum_ite, Finset.card_erase_of_mem hzero_mem, hCcard]
  have hnat_bound :
      (Finset.univ.filter (fun t : Fin σ.length =>
        pairedAltRule hn (σ.take t.1) (σ[t]).1 ≠ (σ[t]).2)).card ≤
      2 * k + (2 ^ (n - 1) - 1) := by
    rw [hpart_learner]
    rw [← hpart_expert, hexp_eq] at hsum_ineq
    omega
  rw [hloss_nat]
  have hcast :
      ((Finset.univ.filter (fun t : Fin σ.length =>
        pairedAltRule hn (σ.take t.1) (σ[t]).1 ≠ (σ[t]).2)).card : ℝ) ≤
      ((2 * k + (2 ^ (n - 1) - 1) : ℕ) : ℝ) := by
    exact_mod_cast hnat_bound
  push_cast at hcast
  exact hcast

theorem det_upper_bound_sharp {n k : ℕ} (hn : 1 ≤ n) :
    M_D n k ≤ 2 * (k : ℝ) + (2 : ℝ) ^ (n - 1) - 1 := by
  have hge1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
  have hcast : ((2 ^ (n - 1) - 1 : ℕ) : ℝ) = (2 : ℝ) ^ (n - 1) - 1 := by
    rw [Nat.cast_sub hge1]
    simp
  have hB : (0 : ℝ) ≤ 2 * (k : ℝ) + ((2 ^ (n - 1) - 1 : ℕ) : ℝ) := by positivity
  have hle := (M_D_le_of_rule (pairedAltRule hn) hB (seqLoss_pairedAltRule_le hn)).2
  linarith

theorem M_D_enn_ne_top {n k : ℕ} (hn : 1 ≤ n) : M_D_enn n k ≠ ⊤ := by
  have hB : (0 : ℝ) ≤ 2 * (k : ℝ) + ((2 ^ (n - 1) - 1 : ℕ) : ℝ) := by positivity
  have hle := (M_D_le_of_rule (pairedAltRule hn) hB (seqLoss_pairedAltRule_le hn)).1
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

theorem M_enn_ne_top {n k : ℕ} (hn : 1 ≤ n) : M_enn n k ≠ ⊤ :=
  ne_top_of_le_ne_top (M_D_enn_ne_top hn) (M_enn_le_M_D_enn n k)

theorem M_le_M_D {n k : ℕ} (hn : 1 ≤ n) : M n k ≤ M_D n k :=
  ENNReal.toReal_mono (M_D_enn_ne_top hn) (M_enn_le_M_D_enn n k)

theorem det_upper_bound {n k : ℕ} (hn : 1 ≤ n) :
    M_D n k ≤ 2 * (k : ℝ) + (2 : ℝ) ^ n := by
  have h1 := det_upper_bound_sharp (k := k) hn
  have hpow : (2 : ℝ) ^ (n - 1) ≤ (2 : ℝ) ^ n := by
    exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le n 1)
  linarith

theorem det_lower_bound_one {n k : ℕ} (hn : 2 ≤ n) :
    1 ≤ M_D n k := by
  apply le_M_D_of_forall_rule (M_D_enn_ne_top (by omega))
  intro A
  let x₀ : Advice n := fun i => decide (i.1 ≠ 0)
  let y₀ : Bool := !(A [] x₀)
  refine ⟨[(x₀, y₀)], ?_, ?_⟩
  · cases hy : y₀
    · refine ⟨⟨0, by omega⟩, ?_⟩
      simp [expertMistakesSeq, x₀]
    · refine ⟨⟨1, by omega⟩, ?_⟩
      simp [expertMistakesSeq, x₀]
  · have hloss : seqLoss (detToProb A) [(x₀, y₀)] = 1 := by
      have h := seqLoss_append_singleton (detToProb A) [] (x₀, y₀)
      simp only [List.nil_append, seqLoss_nil, zero_add] at h
      rw [h]
      simp only [detToProb, det_step_loss_eq, y₀]
      cases A [] x₀ <;> norm_num
    linarith

-- Section 3: Lemma 2 (Finite-Uniform Involution Randomized Lower Bound)

abbrev Omega (n N : ℕ) := Fin N → Round n

def prefixSeq {n N : ℕ} (ω : Omega n N) (m : ℕ) (hm : m ≤ N) : Seq n :=
  (List.finRange m).map (fun s : Fin m => ω ⟨s.1, lt_of_lt_of_le s.2 hm⟩)

lemma prefixSeq_length {n N : ℕ} (ω : Omega n N) (m : ℕ) (hm : m ≤ N) :
    (prefixSeq ω m hm).length = m := by
  simp [prefixSeq]

lemma prefixSeq_getElem {n N : ℕ} (ω : Omega n N) (m : ℕ) (hm : m ≤ N)
    (t : ℕ) (ht : t < (prefixSeq ω m hm).length) :
    (prefixSeq ω m hm)[t] = ω ⟨t, lt_of_lt_of_le (by simpa [prefixSeq_length] using ht) hm⟩ := by
  simp [prefixSeq]

lemma prefixSeq_take {n N : ℕ} (ω : Omega n N) (m : ℕ) (hm : m ≤ N)
    (t : ℕ) (ht : t ≤ m) :
    (prefixSeq ω m hm).take t = prefixSeq ω t (le_trans ht hm) := by
  apply List.ext_getElem
  · simp [prefixSeq_length, ht]
  · intro s hs₁ hs₂
    have hs_lt : s < t := by simpa [prefixSeq_length] using hs₂
    rw [List.getElem_take, prefixSeq_getElem, prefixSeq_getElem]

lemma seqLoss_prefixSeq {n N : ℕ} (A : ProbRule n) (ω : Omega n N) (m : ℕ) (hm : m ≤ N) :
    seqLoss A (prefixSeq ω m hm) =
      ∑ t : Fin N, if t.1 < m then
        |(A (prefixSeq ω t.1 (Nat.le_of_lt t.2)) (ω t).1).1 - boolToReal (ω t).2|
      else 0 := by
  unfold seqLoss
  let e : Fin m ≃ Fin (prefixSeq ω m hm).length := finCongr (prefixSeq_length ω m hm).symm
  rw [← Equiv.sum_comp e]
  have h1 :
      ∑ t : Fin m,
        |(A ((prefixSeq ω m hm).take (e t).1) ((prefixSeq ω m hm)[e t]).1).1 -
          boolToReal ((prefixSeq ω m hm)[e t]).2| =
      ∑ t : Fin m,
        |(A (prefixSeq ω t.1 (le_trans (Nat.le_of_lt t.2) hm))
          (ω ⟨t.1, lt_of_lt_of_le t.2 hm⟩).1).1 -
          boolToReal (ω ⟨t.1, lt_of_lt_of_le t.2 hm⟩).2| := by
    apply Finset.sum_congr rfl
    intro t _
    have htake : (prefixSeq ω m hm).take t.1 =
        prefixSeq ω t.1 (le_trans (Nat.le_of_lt t.2) hm) :=
      prefixSeq_take ω m hm t.1 (Nat.le_of_lt t.2)
    have hget : (prefixSeq ω m hm)[t.1]'(by rw [prefixSeq_length]; exact t.2) =
        ω ⟨t.1, lt_of_lt_of_le t.2 hm⟩ :=
      prefixSeq_getElem ω m hm t.1 (by rw [prefixSeq_length]; exact t.2)
    simp only [e, finCongr_apply, Fin.coe_cast, Fin.getElem_fin, htake, hget]
  rw [h1]
  rw [← Finset.sum_filter (p := fun t : Fin N => t.1 < m)]
  symm
  refine Finset.sum_bij (fun (t : Fin N) (ht : t ∈ Finset.univ.filter (fun t : Fin N => t.1 < m)) =>
      (⟨t.1, (Finset.mem_filter.mp ht).2⟩ : Fin m)) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro t₁ _ t₂ _ heq
    exact Fin.ext (by simpa using congrArg Fin.val heq)
  · intro s _
    refine ⟨⟨s.1, lt_of_lt_of_le s.2 hm⟩, ?_, by ext; rfl⟩
    simp
  · intro t _
    rfl

def colMistakes {N : ℕ} (c : Fin N → Bool) (t : ℕ) : ℕ :=
  (Finset.univ.filter (fun s : Fin N => s.1 < t ∧ c s = true)).card

def omegaMistakes {n N : ℕ} (ω : Omega n N) (i : Fin n) (t : ℕ) : ℕ :=
  colMistakes (fun s => xor ((ω s).1 i) (ω s).2) t

lemma colMistakes_zero {N : ℕ} (c : Fin N → Bool) :
    colMistakes c 0 = 0 := by
  simp [colMistakes]

lemma colMistakes_mono {N : ℕ} (c : Fin N → Bool) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    colMistakes c t₁ ≤ colMistakes c t₂ := by
  apply Finset.card_le_card
  intro s hs
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
  exact ⟨lt_of_lt_of_le hs.1 h, hs.2⟩

lemma colMistakes_succ_le {N : ℕ} (c : Fin N → Bool) (t : ℕ) :
    colMistakes c (t + 1) ≤ colMistakes c t + 1 := by
  unfold colMistakes
  by_cases ht : t < N
  · have hsub :
        Finset.univ.filter (fun s : Fin N => s.1 < t + 1 ∧ c s = true) ⊆
          Finset.univ.filter (fun s : Fin N => s.1 < t ∧ c s = true) ∪ {⟨t, ht⟩} := by
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton] at hs ⊢
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hs.1) with hlt | heq
      · exact Or.inl ⟨hlt, hs.2⟩
      · exact Or.inr (Fin.ext heq)
    calc
      (Finset.univ.filter (fun s : Fin N => s.1 < t + 1 ∧ c s = true)).card
          ≤ (Finset.univ.filter (fun s : Fin N => s.1 < t ∧ c s = true) ∪ {⟨t, ht⟩}).card :=
        Finset.card_le_card hsub
      _ ≤ (Finset.univ.filter (fun s : Fin N => s.1 < t ∧ c s = true)).card +
            ({(⟨t, ht⟩ : Fin N)} : Finset (Fin N)).card := Finset.card_union_le _ _
      _ = (Finset.univ.filter (fun s : Fin N => s.1 < t ∧ c s = true)).card + 1 := by simp
  · have heq :
        Finset.univ.filter (fun s : Fin N => s.1 < t + 1 ∧ c s = true) =
          Finset.univ.filter (fun s : Fin N => s.1 < t ∧ c s = true) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hs : s.1 < N := s.2
      constructor <;> intro h <;> exact ⟨by omega, h.2⟩
    rw [heq]
    omega

lemma expertMistakesSeq_prefixSeq {n N : ℕ} (ω : Omega n N) (m : ℕ) (hm : m ≤ N) (i : Fin n) :
    expertMistakesSeq (prefixSeq ω m hm) i = omegaMistakes ω i m := by
  unfold expertMistakesSeq prefixSeq omegaMistakes colMistakes
  rw [List.countP_map, List.countP_eq_length_filter]
  have h1 :
      ((List.finRange m).filter (fun s : Fin m =>
        (ω ⟨s.1, lt_of_lt_of_le s.2 hm⟩).1 i != (ω ⟨s.1, lt_of_lt_of_le s.2 hm⟩).2)).length =
      (Finset.univ.filter (fun s : Fin m =>
        xor ((ω ⟨s.1, lt_of_lt_of_le s.2 hm⟩).1 i)
            (ω ⟨s.1, lt_of_lt_of_le s.2 hm⟩).2 = true)).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
    congr 1
    ext s
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
      Finset.mem_filter, Finset.mem_univ]
  change ((List.finRange m).filter (fun s : Fin m =>
    (ω ⟨s.1, lt_of_lt_of_le s.2 hm⟩).1 i != (ω ⟨s.1, lt_of_lt_of_le s.2 hm⟩).2)).length = _
  rw [h1]
  refine Finset.card_bij (fun (s : Fin m) _ => (⟨s.1, lt_of_lt_of_le s.2 hm⟩ : Fin N)) ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    exact ⟨s.2, hs⟩
  · intro s₁ _ s₂ _ heq
    exact Fin.ext (by simpa using congrArg Fin.val heq)
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    refine ⟨⟨t.1, ht.1⟩, ?_, by ext; rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ht.2

def colHitTime {N : ℕ} (k : ℕ) (c : Fin N → Bool) : ℕ :=
  ((Finset.range (N + 1)).filter (fun t => t = N ∨ k ≤ colMistakes c t)).min'
    ⟨N, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self N), Or.inl rfl⟩⟩

lemma colHitTime_le_N {N : ℕ} (k : ℕ) (c : Fin N → Bool) :
    colHitTime k c ≤ N := by
  unfold colHitTime
  exact Finset.min'_le _ N
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self N), Or.inl rfl⟩)

lemma colHitTime_le_iff {N : ℕ} (k : ℕ) (c : Fin N → Bool) {t : ℕ} (ht : t ≤ N) :
    colHitTime k c ≤ t ↔ (t = N ∨ k ≤ colMistakes c t) := by
  constructor
  · intro hle
    have hmem := Finset.min'_mem
      ((Finset.range (N + 1)).filter (fun u => u = N ∨ k ≤ colMistakes c u))
      ⟨N, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self N), Or.inl rfl⟩⟩
    simp only [Finset.mem_filter, Finset.mem_range] at hmem
    rcases hmem.2 with hN | hk
    · exact Or.inl (by unfold colHitTime at hle; omega)
    · exact Or.inr (le_trans hk (colMistakes_mono c hle))
  · intro hor
    unfold colHitTime
    exact Finset.min'_le _ t
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ht), hor⟩)

lemma lt_colHitTime_iff {N : ℕ} (k : ℕ) (c : Fin N → Bool) {t : ℕ} (ht : t < N) :
    t < colHitTime k c ↔ colMistakes c t < k := by
  rw [← not_le, colHitTime_le_iff k c (Nat.le_of_lt ht)]
  have hne : t ≠ N := ne_of_lt ht
  simp [hne]

def hitTime {n N : ℕ} (k : ℕ) (ω : Omega n N) (i : Fin n) : ℕ :=
  colHitTime k (fun s => xor ((ω s).1 i) (ω s).2)

def tauN (n k N : ℕ) (ω : Omega n N) : ℕ :=
  Finset.univ.sup (fun i : Fin n => hitTime k ω i)

lemma tauN_le_N (n k N : ℕ) (ω : Omega n N) :
    tauN n k N ω ≤ N :=
  Finset.sup_le (fun _i _ => colHitTime_le_N k _)

lemma lt_tauN_iff {n k N : ℕ} (ω : Omega n N) {t : ℕ} (ht : t < N) :
    t < tauN n k N ω ↔ ∃ i : Fin n, omegaMistakes ω i t < k := by
  unfold tauN
  rw [← not_le, Finset.sup_le_iff]
  push_neg
  constructor
  · rintro ⟨i, _, hi⟩
    exact ⟨i, (lt_colHitTime_iff k _ ht).mp hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, Finset.mem_univ i, (lt_colHitTime_iff k _ ht).mpr hi⟩

def stoppedSeq (n k N : ℕ) (ω : Omega n N) : Seq n :=
  prefixSeq ω (tauN n k N ω) (tauN_le_N n k N ω)

theorem stoppedSeq_admissible {n k N : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hN : 1 ≤ N)
    (ω : Omega n N) :
    Admissible n k (stoppedSeq n k N ω) := by
  have hpos : 0 < tauN n k N ω := by
    rw [lt_tauN_iff ω (by omega)]
    exact ⟨⟨0, hn⟩, by simp [omegaMistakes, colMistakes_zero]; omega⟩
  have hleN : tauN n k N ω ≤ N := tauN_le_N n k N ω
  have ht0_lt : tauN n k N ω - 1 < N := by omega
  have ht0_lt_tau : tauN n k N ω - 1 < tauN n k N ω := by omega
  obtain ⟨i, hi⟩ := (lt_tauN_iff ω ht0_lt).mp ht0_lt_tau
  refine ⟨i, ?_⟩
  unfold stoppedSeq
  rw [expertMistakesSeq_prefixSeq]
  have heq : tauN n k N ω = (tauN n k N ω - 1) + 1 := by omega
  rw [heq]
  have hstep := colMistakes_succ_le (fun s => xor ((ω s).1 i) (ω s).2) (tauN n k N ω - 1)
  unfold omegaMistakes at hi ⊢
  omega

-- Step 2: Single-bit flip involution and exact expected loss identity

def flipLabel {n N : ℕ} (t : Fin N) : Equiv.Perm (Omega n N) where
  toFun ω := Function.update ω t ((ω t).1, !(ω t).2)
  invFun ω := Function.update ω t ((ω t).1, !(ω t).2)
  left_inv ω := by
    funext s
    by_cases h : s = t
    · subst h; simp
    · simp [Function.update_of_ne h]
  right_inv ω := by
    funext s
    by_cases h : s = t
    · subst h; simp
    · simp [Function.update_of_ne h]

lemma prefixSeq_flipLabel {n N : ℕ} (t : Fin N) (ω : Omega n N) :
    prefixSeq (flipLabel t ω) t.1 (Nat.le_of_lt t.2) =
      prefixSeq ω t.1 (Nat.le_of_lt t.2) := by
  unfold prefixSeq
  apply List.map_congr_left
  intro s _
  have hne : (⟨s.1, lt_of_lt_of_le s.2 (Nat.le_of_lt t.2)⟩ : Fin N) ≠ t := by
    intro heq
    have := congrArg Fin.val heq
    dsimp only at this
    omega
  simp [flipLabel, Function.update_of_ne hne]

lemma omegaMistakes_flipLabel {n N : ℕ} (t : Fin N) (ω : Omega n N) (i : Fin n) :
    omegaMistakes (flipLabel t ω) i t.1 = omegaMistakes ω i t.1 := by
  unfold omegaMistakes colMistakes
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> intro ⟨hs, hx⟩
  · have hne : s ≠ t := fun heq => by subst heq; exact lt_irrefl _ hs
    simpa [flipLabel, Function.update_of_ne hne] using And.intro hs hx
  · have hne : s ≠ t := fun heq => by subst heq; exact lt_irrefl _ hs
    simpa [flipLabel, Function.update_of_ne hne] using And.intro hs hx

lemma lt_tauN_flipLabel {n k N : ℕ} (t : Fin N) (ω : Omega n N) :
    t.1 < tauN n k N (flipLabel t ω) ↔ t.1 < tauN n k N ω := by
  rw [lt_tauN_iff (flipLabel t ω) t.2, lt_tauN_iff ω t.2]
  simp_rw [omegaMistakes_flipLabel]

lemma abs_prob_flip_sum (p : ProbPred) (y : Bool) :
    |p.1 - boolToReal y| + |p.1 - boolToReal (!y)| = 1 := by
  have hp0 : 0 ≤ p.1 := p.2.1
  have hp1 : p.1 ≤ 1 := p.2.2
  cases y
  · simp only [boolToReal, Bool.false_eq_true, ↓reduceIte, Bool.not_false, sub_zero]
    rw [abs_of_nonneg hp0, abs_of_nonpos (by linarith)]
    linarith
  · simp only [boolToReal, ↓reduceIte, Bool.not_true, Bool.false_eq_true, sub_zero]
    rw [abs_of_nonpos (by linarith), abs_of_nonneg hp0]
    linarith

lemma sum_indicator_lt_eq (N m : ℕ) (hm : m ≤ N) :
    ∑ t : Fin N, (if t.1 < m then (1 : ℝ) else 0) = (m : ℝ) := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  have hcard : (Finset.univ.filter (fun t : Fin N => t.1 < m)).card = m := by
    refine (Finset.card_bij (fun (t : Fin N) ht =>
      (⟨t.1, (Finset.mem_filter.mp ht).2⟩ : Fin m)) ?_ ?_ ?_).trans (by
        rw [Finset.card_univ, Fintype.card_fin])
    · intro _ _; exact Finset.mem_univ _
    · intro t₁ _ t₂ _ heq
      exact Fin.ext (by simpa using congrArg Fin.val heq)
    · intro s _
      refine ⟨⟨s.1, lt_of_lt_of_le s.2 hm⟩, ?_, by ext; rfl⟩
      simp
  exact hcard

theorem expected_loss_eq_half_expected_tauN (n k N : ℕ) (A : ProbRule n) :
    (Fintype.card (Omega n N) : ℝ)⁻¹ * ∑ ω : Omega n N, seqLoss A (stoppedSeq n k N ω) =
      (1 / 2 : ℝ) * ((Fintype.card (Omega n N) : ℝ)⁻¹ * ∑ ω : Omega n N, (tauN n k N ω : ℝ)) := by
  have hsum :
      2 * ∑ ω : Omega n N, seqLoss A (stoppedSeq n k N ω) =
        ∑ ω : Omega n N, (tauN n k N ω : ℝ) := by
    have h1 :
        ∑ ω : Omega n N, seqLoss A (stoppedSeq n k N ω) =
          ∑ t : Fin N, ∑ ω : Omega n N,
            if t.1 < tauN n k N ω then
              |(A (prefixSeq ω t.1 (Nat.le_of_lt t.2)) (ω t).1).1 - boolToReal (ω t).2|
            else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ω _
      unfold stoppedSeq
      rw [seqLoss_prefixSeq]
    have hround : ∀ t : Fin N,
        2 * (∑ ω : Omega n N,
          if t.1 < tauN n k N ω then
            |(A (prefixSeq ω t.1 (Nat.le_of_lt t.2)) (ω t).1).1 - boolToReal (ω t).2|
          else 0) =
        ∑ ω : Omega n N, if t.1 < tauN n k N ω then (1 : ℝ) else 0 := by
      intro t
      let f : Omega n N → ℝ := fun ω =>
        if t.1 < tauN n k N ω then
          |(A (prefixSeq ω t.1 (Nat.le_of_lt t.2)) (ω t).1).1 - boolToReal (ω t).2|
        else 0
      have hperm : ∑ ω : Omega n N, f (flipLabel t ω) = ∑ ω : Omega n N, f ω :=
        Equiv.sum_comp (flipLabel t) f
      have htwo : 2 * ∑ ω : Omega n N, f ω = ∑ ω : Omega n N, (f ω + f (flipLabel t ω)) := by
        rw [Finset.sum_add_distrib, hperm]
        ring
      change 2 * ∑ ω : Omega n N, f ω = _
      rw [htwo]
      apply Finset.sum_congr rfl
      intro ω _
      dsimp only [f]
      have hfst : ((flipLabel t ω) t).1 = (ω t).1 := by simp [flipLabel]
      have hsnd : ((flipLabel t ω) t).2 = !(ω t).2 := by simp [flipLabel]
      simp only [lt_tauN_flipLabel, prefixSeq_flipLabel, hfst, hsnd]
      by_cases hlt : t.1 < tauN n k N ω
      · rw [if_pos hlt, if_pos hlt, if_pos hlt]
        exact abs_prob_flip_sum (A (prefixSeq ω t.1 (Nat.le_of_lt t.2)) (ω t).1) (ω t).2
      · rw [if_neg hlt, if_neg hlt, if_neg hlt, add_zero]
    rw [h1, Finset.mul_sum]
    simp_rw [hround]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ω _
    exact sum_indicator_lt_eq N (tauN n k N ω) (tauN_le_N n k N ω)
  linarith [congrArg (fun x => (Fintype.card (Omega n N) : ℝ)⁻¹ * x) hsum]

theorem M_ge_half_expected_tauN {n k N : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hN : 1 ≤ N) :
    (1 / 2 : ℝ) * ((Fintype.card (Omega n N) : ℝ)⁻¹ * ∑ ω : Omega n N, (tauN n k N ω : ℝ)) ≤
      M n k := by
  apply le_M_of_forall_rule (M_enn_ne_top hn)
  intro A
  let c : ℝ := (1 / 2 : ℝ) * ((Fintype.card (Omega n N) : ℝ)⁻¹ *
    ∑ ω : Omega n N, (tauN n k N ω : ℝ))
  have havg : (Fintype.card (Omega n N) : ℝ)⁻¹ * ∑ ω : Omega n N, seqLoss A (stoppedSeq n k N ω) = c :=
    expected_loss_eq_half_expected_tauN n k N A
  have hcard_pos : (0 : ℝ) < (Fintype.card (Omega n N) : ℝ) := by
    have : 0 < Fintype.card (Omega n N) := by
      have : Nonempty (Omega n N) := ⟨fun _ => (fun _ => false, false)⟩
      exact Fintype.card_pos
    exact_mod_cast this
  have hsum_eq : ∑ _ω : Omega n N, c = ∑ ω : Omega n N, seqLoss A (stoppedSeq n k N ω) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← havg]
    field_simp [ne_of_gt hcard_pos]
  have hne : (Finset.univ : Finset (Omega n N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨fun _ => (fun _ => false, false)⟩
  obtain ⟨ω₀, _, hω₀⟩ := Finset.exists_le_of_sum_le hne (le_of_eq hsum_eq)
  exact ⟨stoppedSeq n k N ω₀, stoppedSeq_admissible hn hk hN ω₀, hω₀⟩

-- Step 3: Binomial tail probability q(t, k), bijection Phi, and column independence

def q (t k : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ t * ∑ j ∈ Finset.range k, (t.choose j : ℝ)

lemma q_nonneg (t k : ℕ) : 0 ≤ q t k := by
  unfold q
  positivity

lemma q_le_one (t k : ℕ) : q t k ≤ 1 := by
  unfold q
  have hsum : ∑ j ∈ Finset.range k, t.choose j ≤ 2 ^ t := by
    rw [← Nat.sum_range_choose t]
    by_cases h : k ≤ t + 1
    · exact Finset.sum_le_sum_of_subset (Finset.range_mono h)
    · have hsub : Finset.range (t + 1) ⊆ Finset.range k := Finset.range_mono (by omega)
      have heq : ∑ j ∈ Finset.range k, t.choose j = ∑ j ∈ Finset.range (t + 1), t.choose j := by
        symm
        apply Finset.sum_subset hsub
        intro j _ hj
        exact Nat.choose_eq_zero_of_lt (by simp only [Finset.mem_range] at hj; omega)
      rw [heq]
  have hreal : (∑ j ∈ Finset.range k, (t.choose j : ℝ)) ≤ (2 : ℝ) ^ t := by
    exact_mod_cast hsum
  have hpow : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ t := by positivity
  calc
    (2 : ℝ)⁻¹ ^ t * ∑ j ∈ Finset.range k, (t.choose j : ℝ)
        ≤ (2 : ℝ)⁻¹ ^ t * (2 : ℝ) ^ t := mul_le_mul_of_nonneg_left hreal hpow
    _ = ((2 : ℝ)⁻¹ * 2) ^ t := by rw [← mul_pow]
    _ = 1 := by norm_num

lemma q_two_mul_lt_half {k : ℕ} : q (2 * k) k < 1 / 2 := by
  unfold q
  have hsymm :
      ∑ j ∈ Finset.range k, (2 * k).choose j =
        ∑ j ∈ Finset.Ico (k + 1) (2 * k + 1), (2 * k).choose j := by
    refine Finset.sum_bij (fun j _ => 2 * k - j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_range] at hj
      simp only [Finset.mem_Ico]
      omega
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_range] at hj₁ hj₂
      dsimp only at heq
      omega
    · intro u hu
      simp only [Finset.mem_Ico] at hu
      refine ⟨2 * k - u, Finset.mem_range.mpr (by omega), ?_⟩
      dsimp only
      omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      exact (Nat.choose_symm (by omega : j ≤ 2 * k)).symm
  have hsplit :
      ∑ j ∈ Finset.range (2 * k + 1), (2 * k).choose j =
        (∑ j ∈ Finset.range k, (2 * k).choose j) + (2 * k).choose k +
          ∑ j ∈ Finset.Ico (k + 1) (2 * k + 1), (2 * k).choose j := by
    have h1 := (Finset.sum_range_add_sum_Ico (fun j => (2 * k).choose j) (by omega : k + 1 ≤ 2 * k + 1)).symm
    rw [h1, Finset.sum_range_succ]
  have htot := Nat.sum_range_choose (2 * k)
  have hmid : 0 < (2 * k).choose k := Nat.choose_pos (by omega)
  have hlt_nat : 2 * (∑ j ∈ Finset.range k, (2 * k).choose j) < 2 ^ (2 * k) := by
    omega
  have hlt_real : 2 * (∑ j ∈ Finset.range k, ((2 * k).choose j : ℝ)) < (2 : ℝ) ^ (2 * k) := by
    exact_mod_cast hlt_nat
  have hpow_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (2 * k) := by positivity
  have hmul : (2 : ℝ)⁻¹ ^ (2 * k) * (2 * ∑ j ∈ Finset.range k, ((2 * k).choose j : ℝ)) <
      (2 : ℝ)⁻¹ ^ (2 * k) * (2 : ℝ) ^ (2 * k) :=
    mul_lt_mul_of_pos_left hlt_real hpow_pos
  have hid : (2 : ℝ)⁻¹ ^ (2 * k) * (2 : ℝ) ^ (2 * k) = 1 := by
    rw [← mul_pow]; norm_num
  linarith

def phiEquiv (n N : ℕ) : Omega n N ≃ (Fin n → Fin N → Bool) × (Fin N → Bool) where
  toFun ω := (fun i s => xor ((ω s).1 i) (ω s).2, fun s => (ω s).2)
  invFun p := fun s => (fun i => xor (p.1 i s) (p.2 s), p.2 s)
  left_inv ω := by
    funext s
    apply Prod.ext
    · funext i
      dsimp only
      cases (ω s).1 i <;> cases (ω s).2 <;> rfl
    · rfl
  right_inv p := by
    apply Prod.ext
    · funext i s
      dsimp only
      cases p.1 i s <;> cases p.2 s <;> rfl
    · rfl

lemma card_omega (n N : ℕ) :
    (Fintype.card (Omega n N) : ℝ) = ((2 : ℝ) ^ N) ^ n * (2 : ℝ) ^ N := by
  rw [Fintype.card_congr (phiEquiv n N), Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool]
  push_cast
  rfl

def splitVec (t N : ℕ) (ht : t ≤ N) :
    (Fin N → Bool) ≃ (Fin t → Bool) × (Fin (N - t) → Bool) where
  toFun c := (fun s => c ⟨s.1, lt_of_lt_of_le s.2 ht⟩, fun u => c ⟨t + u.1, by omega⟩)
  invFun p := fun s => if h : s.1 < t then p.1 ⟨s.1, h⟩ else p.2 ⟨s.1 - t, by omega⟩
  left_inv c := by
    funext s
    by_cases h : s.1 < t
    · simp [h]
    · simp only [h, ↓reduceDIte]
      congr 1
      ext
      dsimp only
      omega
  right_inv p := by
    apply Prod.ext
    · funext s
      simp
    · funext u
      simp only [Nat.not_lt.mpr (Nat.le_add_right t _), ↓reduceDIte]
      exact congrArg p.2 (Fin.ext (by dsimp only; omega))

def boolVecEquivFinset (t : ℕ) : (Fin t → Bool) ≃ Finset (Fin t) where
  toFun v := Finset.univ.filter (fun s : Fin t => v s = true)
  invFun S := fun s => decide (s ∈ S)
  left_inv v := by
    funext s
    cases h : v s <;> simp [h]
  right_inv S := by
    ext s
    simp

lemma sum_colMistakes_lt {N t k : ℕ} (ht : t ≤ N) :
    ∑ c : Fin N → Bool, (if colMistakes c t < k then (1 : ℝ) else 0) =
      (2 : ℝ) ^ N * q t k := by
  rw [← Equiv.sum_comp (splitVec t N ht).symm, Fintype.sum_prod_type]
  have hcol : ∀ (v : Fin t → Bool) (w : Fin (N - t) → Bool),
      colMistakes ((splitVec t N ht).symm (v, w)) t = (boolVecEquivFinset t v).card := by
    intro v w
    unfold colMistakes boolVecEquivFinset
    refine Finset.card_bij (fun (s : Fin N) hs =>
      (⟨s.1, (Finset.mem_filter.mp hs).2.1⟩ : Fin t)) ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      simpa [splitVec, hs.1] using hs.2
    · intro s₁ _ s₂ _ heq
      exact Fin.ext (by simpa using congrArg Fin.val heq)
    · intro s hs
      simp only [Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ,
        true_and] at hs
      refine ⟨⟨s.1, lt_of_lt_of_le s.2 ht⟩, ?_, by ext; rfl⟩
      simp [splitVec, s.2, hs]
  simp_rw [hcol, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  rw [← Equiv.sum_comp (boolVecEquivFinset t).symm]
  have hsimp : ∀ S : Finset (Fin t),
      boolVecEquivFinset t ((boolVecEquivFinset t).symm S) = S :=
    (boolVecEquivFinset t).apply_symm_apply
  simp_rw [hsimp]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hbi :
      (Finset.univ : Finset (Finset (Fin t))).filter (fun S => S.card < k) =
        (Finset.range k).biUnion (fun j => Finset.powersetCard j (Finset.univ : Finset (Fin t))) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro h; exact ⟨S.card, h, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact hj
  have hdisj :
      Set.PairwiseDisjoint (Finset.range k : Set ℕ)
        (fun j => Finset.powersetCard j (Finset.univ : Finset (Fin t))) := by
    intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro S h1 h2
    have c1 := (Finset.mem_powersetCard.mp h1).2
    have c2 := (Finset.mem_powersetCard.mp h2).2
    exact hne (c1.symm.trans c2)
  rw [hbi, Finset.card_biUnion hdisj]
  have hcards : ∀ j ∈ Finset.range k,
      (Finset.powersetCard j (Finset.univ : Finset (Fin t))).card = t.choose j := by
    intro j _
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_congr rfl hcards, Nat.cast_sum]
  unfold q
  have hpow : ((2 ^ (N - t) : ℕ) : ℝ) = (2 : ℝ) ^ N * (2 : ℝ)⁻¹ ^ t := by
    push_cast
    have hsplit : (2 : ℝ) ^ N = (2 : ℝ) ^ (N - t) * (2 : ℝ) ^ t := by
      rw [← pow_add, Nat.sub_add_cancel ht]
    rw [hsplit, mul_assoc, ← mul_pow]
    norm_num
  rw [hpow]
  ring

lemma sum_colMistakes_ge {N t k : ℕ} (ht : t ≤ N) :
    ∑ c : Fin N → Bool, (if k ≤ colMistakes c t then (1 : ℝ) else 0) =
      (2 : ℝ) ^ N * (1 - q t k) := by
  have h1 : ∀ c : Fin N → Bool,
      (if k ≤ colMistakes c t then (1 : ℝ) else 0) =
        1 - (if colMistakes c t < k then (1 : ℝ) else 0) := by
    intro c
    by_cases h : k ≤ colMistakes c t
    · rw [if_pos h, if_neg (not_lt.mpr h)]; ring
    · rw [if_neg h, if_pos (lt_of_not_ge h)]; ring
  simp_rw [h1, Finset.sum_sub_distrib, sum_colMistakes_lt ht, Finset.sum_const,
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  push_cast
  ring

-- Step 4: Decomposition of E[tau_N] and Lemma 2

lemma sum_hitTime_zero {n k N : ℕ} (hn : 1 ≤ n) :
    ∑ ω : Omega n N, (hitTime k ω ⟨0, hn⟩ : ℝ) =
      (Fintype.card (Omega n N) : ℝ) * ∑ t ∈ Finset.range N, q t k := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hstep1 :
      ∑ ω : Omega n N, (hitTime k ω i₀ : ℝ) =
        ∑ t : Fin N, ∑ ω : Omega n N, (if t.1 < hitTime k ω i₀ then (1 : ℝ) else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ω _
    exact (sum_indicator_lt_eq N (hitTime k ω i₀) (colHitTime_le_N k _)).symm
  rw [hstep1]
  have hround : ∀ t : Fin N,
      ∑ ω : Omega n N, (if t.1 < hitTime k ω i₀ then (1 : ℝ) else 0) =
        (Fintype.card (Omega n N) : ℝ) * q t.1 k := by
    intro t
    rw [← Equiv.sum_comp (phiEquiv n N).symm, Fintype.sum_prod_type]
    have hrew : ∀ (E : Fin n → Fin N → Bool) (y : Fin N → Bool),
        (if t.1 < hitTime k ((phiEquiv n N).symm (E, y)) i₀ then (1 : ℝ) else 0) =
          ∏ i : Fin n, if i = i₀ then (if colMistakes (E i) t.1 < k then (1 : ℝ) else 0) else 1 := by
      intro E y
      have hcol_eq : (fun s => xor ((((phiEquiv n N).symm (E, y)) s).1 i₀)
          ((((phiEquiv n N).symm (E, y)) s).2)) = E i₀ := by
        funext s
        simp only [phiEquiv, Equiv.coe_fn_symm_mk]
        cases E i₀ s <;> cases y s <;> rfl
      have hlt : t.1 < hitTime k ((phiEquiv n N).symm (E, y)) i₀ ↔ colMistakes (E i₀) t.1 < k := by
        unfold hitTime
        rw [hcol_eq]
        exact lt_colHitTime_iff k (E i₀) t.2
      rw [Finset.prod_ite_eq' Finset.univ i₀]
      simp [hlt]
    rw [card_omega]
    simp_rw [hrew, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    rw [← Fintype.prod_sum (fun (i : Fin n) (c : Fin N → Bool) =>
      if i = i₀ then (if colMistakes c t.1 < k then (1 : ℝ) else 0) else 1)]
    have hfac : ∀ i : Fin n,
        ∑ c : Fin N → Bool, (if i = i₀ then (if colMistakes c t.1 < k then (1 : ℝ) else 0) else 1) =
          (2 : ℝ) ^ N * (if i = i₀ then q t.1 k else 1) := by
      intro i
      by_cases hi : i = i₀
      · subst hi
        simp only [↓reduceIte, sum_colMistakes_lt (Nat.le_of_lt t.2)]
      · simp only [hi, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one]
        push_cast
        rfl
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_ite_eq' Finset.univ i₀]
    rw [if_pos (Finset.mem_univ i₀)]
    push_cast
    ring
  simp_rw [hround, ← Finset.mul_sum]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun t => q t k) N]

lemma sum_event_prod {n k d N : ℕ} (hn : 2 ≤ n) (hN : 2 * k + 2 * d + 1 ≤ N) :
    let i₀ : Fin n := ⟨0, by omega⟩
    ∑ ω : Omega n N,
      (if hitTime k ω i₀ ≤ 2 * k ∧
          ∃ i : Fin n, i ≠ i₀ ∧ 2 * k + 2 * d + 1 ≤ hitTime k ω i
       then (1 : ℝ) else 0) =
      (Fintype.card (Omega n N) : ℝ) * (1 - q (2 * k) k) *
        (1 - (1 - q (2 * k + 2 * d) k) ^ (n - 1)) := by
  intro i₀
  rw [← Equiv.sum_comp (phiEquiv n N).symm, Fintype.sum_prod_type]
  have h2k_lt : 2 * k < N := by omega
  have h2kd_lt : 2 * k + 2 * d < N := by omega
  have hrew : ∀ (E : Fin n → Fin N → Bool) (y : Fin N → Bool),
      (if hitTime k ((phiEquiv n N).symm (E, y)) i₀ ≤ 2 * k ∧
          ∃ i : Fin n, i ≠ i₀ ∧ 2 * k + 2 * d + 1 ≤ hitTime k ((phiEquiv n N).symm (E, y)) i
       then (1 : ℝ) else 0) =
        (∏ i : Fin n, if i = i₀ then (if k ≤ colMistakes (E i) (2 * k) then (1 : ℝ) else 0) else 1) -
        (∏ i : Fin n, if i = i₀ then (if k ≤ colMistakes (E i) (2 * k) then (1 : ℝ) else 0)
                      else (if k ≤ colMistakes (E i) (2 * k + 2 * d) then (1 : ℝ) else 0)) := by
    intro E y
    have hcol_eq : ∀ i : Fin n,
        (fun s => xor ((((phiEquiv n N).symm (E, y)) s).1 i)
            ((((phiEquiv n N).symm (E, y)) s).2)) = E i := by
      intro i
      funext s
      simp only [phiEquiv, Equiv.coe_fn_symm_mk]
      cases E i s <;> cases y s <;> rfl
    have hE1 : hitTime k ((phiEquiv n N).symm (E, y)) i₀ ≤ 2 * k ↔
        k ≤ colMistakes (E i₀) (2 * k) := by
      unfold hitTime
      rw [hcol_eq i₀, colHitTime_le_iff k (E i₀) (Nat.le_of_lt h2k_lt)]
      have hne : 2 * k ≠ N := ne_of_lt h2k_lt
      simp [hne]
    have hE2 : (∃ i : Fin n, i ≠ i₀ ∧ 2 * k + 2 * d + 1 ≤ hitTime k ((phiEquiv n N).symm (E, y)) i) ↔
        ∃ i : Fin n, i ≠ i₀ ∧ colMistakes (E i) (2 * k + 2 * d) < k := by
      constructor <;> rintro ⟨i, hi, h⟩
      · refine ⟨i, hi, (lt_colHitTime_iff k (E i) h2kd_lt).mp ?_⟩
        unfold hitTime at h
        rw [hcol_eq i] at h
        omega
      · refine ⟨i, hi, ?_⟩
        unfold hitTime
        rw [hcol_eq i]
        have := (lt_colHitTime_iff k (E i) h2kd_lt).mpr h
        omega
    rw [Finset.prod_ite_eq' Finset.univ i₀]
    have hprod2 :
        (∏ i : Fin n, if i = i₀ then (if k ≤ colMistakes (E i) (2 * k) then (1 : ℝ) else 0)
                      else (if k ≤ colMistakes (E i) (2 * k + 2 * d) then (1 : ℝ) else 0)) =
        (if k ≤ colMistakes (E i₀) (2 * k) then (1 : ℝ) else 0) *
          ∏ i ∈ Finset.univ.erase i₀,
            (if k ≤ colMistakes (E i) (2 * k + 2 * d) then (1 : ℝ) else 0) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      simp only [↓reduceIte]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      rw [if_neg (Finset.ne_of_mem_erase hi)]
    rw [hprod2, if_pos (Finset.mem_univ i₀)]
    by_cases h1 : k ≤ colMistakes (E i₀) (2 * k)
    · by_cases h2 : ∃ i : Fin n, i ≠ i₀ ∧ colMistakes (E i) (2 * k + 2 * d) < k
      · rw [if_pos ⟨hE1.mpr h1, hE2.mpr h2⟩, if_pos h1]
        obtain ⟨i, hi, hlt⟩ := h2
        have hzero : ∏ j ∈ Finset.univ.erase i₀,
            (if k ≤ colMistakes (E j) (2 * k + 2 * d) then (1 : ℝ) else 0) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
          rw [if_neg (not_le.mpr hlt)]
        rw [hzero]; ring
      · rw [if_neg (fun h => h2 (hE2.mp h.2)), if_pos h1]
        have hone : ∏ j ∈ Finset.univ.erase i₀,
            (if k ≤ colMistakes (E j) (2 * k + 2 * d) then (1 : ℝ) else 0) = 1 := by
          apply Finset.prod_eq_one
          intro j hj
          have hj_ne : j ≠ i₀ := Finset.ne_of_mem_erase hj
          have hge : k ≤ colMistakes (E j) (2 * k + 2 * d) := by
            by_contra hlt
            exact h2 ⟨j, hj_ne, lt_of_not_ge hlt⟩
          rw [if_pos hge]
        rw [hone]; ring
    · rw [if_neg (fun h => h1 (hE1.mp h.1)), if_neg h1]
      ring
  rw [card_omega]
  simp_rw [hrew, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin n) (c : Fin N → Bool) =>
        if i = i₀ then (if k ≤ colMistakes c (2 * k) then (1 : ℝ) else 0) else 1),
      ← Fintype.prod_sum (fun (i : Fin n) (c : Fin N → Bool) =>
        if i = i₀ then (if k ≤ colMistakes c (2 * k) then (1 : ℝ) else 0)
        else (if k ≤ colMistakes c (2 * k + 2 * d) then (1 : ℝ) else 0))]
  have hfac1 : ∀ i : Fin n,
      ∑ c : Fin N → Bool, (if i = i₀ then (if k ≤ colMistakes c (2 * k) then (1 : ℝ) else 0) else 1) =
        (2 : ℝ) ^ N * (if i = i₀ then 1 - q (2 * k) k else 1) := by
    intro i
    by_cases hi : i = i₀
    · subst hi
      simp only [↓reduceIte, sum_colMistakes_ge (Nat.le_of_lt h2k_lt)]
    · simp only [hi, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one]
      push_cast
      rfl
  have hfac2 : ∀ i : Fin n,
      ∑ c : Fin N → Bool,
        (if i = i₀ then (if k ≤ colMistakes c (2 * k) then (1 : ℝ) else 0)
         else (if k ≤ colMistakes c (2 * k + 2 * d) then (1 : ℝ) else 0)) =
        (2 : ℝ) ^ N * (if i = i₀ then 1 - q (2 * k) k else 1 - q (2 * k + 2 * d) k) := by
    intro i
    by_cases hi : i = i₀
    · subst hi
      simp only [↓reduceIte, sum_colMistakes_ge (Nat.le_of_lt h2k_lt)]
    · simp only [hi, ↓reduceIte, sum_colMistakes_ge (Nat.le_of_lt h2kd_lt)]
  simp_rw [hfac1, hfac2, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.prod_ite_eq' Finset.univ i₀]
  rw [if_pos (Finset.mem_univ i₀)]
  have hprod_other :
      (∏ i : Fin n, if i = i₀ then (1 - q (2 * k) k) else (1 - q (2 * k + 2 * d) k)) =
        (1 - q (2 * k) k) * (1 - q (2 * k + 2 * d) k) ^ (n - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), if_pos rfl]
    congr 1
    have hcon :
        ∏ i ∈ Finset.univ.erase i₀,
          (if i = i₀ then (1 - q (2 * k) k) else (1 - q (2 * k + 2 * d) k)) =
        ∏ _i ∈ Finset.univ.erase i₀, (1 - q (2 * k + 2 * d) k) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [if_neg (Finset.ne_of_mem_erase hi)]
    rw [hcon, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
      Finset.card_univ, Fintype.card_fin]
  rw [hprod_other]
  push_cast
  ring

theorem rand_lower_bound_fin {n k d N : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (_hd : 1 ≤ d)
    (hN : 2 * k + 2 * d + 1 ≤ N) :
    (1 / 2 : ℝ) * (∑ t ∈ Finset.range N, q t k) +
      (2 * (d : ℝ) + 1) / 4 * (1 - (1 - q (2 * k + 2 * d) k) ^ (n - 1)) ≤ M n k := by
  let i₀ : Fin n := ⟨0, by omega⟩
  have hpt : ∀ ω : Omega n N,
      (hitTime k ω i₀ : ℝ) +
        (2 * (d : ℝ) + 1) *
          (if hitTime k ω i₀ ≤ 2 * k ∧
              ∃ i : Fin n, i ≠ i₀ ∧ 2 * k + 2 * d + 1 ≤ hitTime k ω i
           then (1 : ℝ) else 0) ≤
        (tauN n k N ω : ℝ) := by
    intro ω
    have hle0 : hitTime k ω i₀ ≤ tauN n k N ω :=
      Finset.le_sup (f := fun i : Fin n => hitTime k ω i) (Finset.mem_univ i₀)
    by_cases hE : hitTime k ω i₀ ≤ 2 * k ∧
        ∃ i : Fin n, i ≠ i₀ ∧ 2 * k + 2 * d + 1 ≤ hitTime k ω i
    · rw [if_pos hE, mul_one]
      obtain ⟨h1, i, _, h2⟩ := hE
      have hlei : hitTime k ω i ≤ tauN n k N ω :=
        Finset.le_sup (f := fun j : Fin n => hitTime k ω j) (Finset.mem_univ i)
      have hnat : hitTime k ω i₀ + (2 * d + 1) ≤ tauN n k N ω := by omega
      have hreal : ((hitTime k ω i₀ + (2 * d + 1) : ℕ) : ℝ) ≤ (tauN n k N ω : ℝ) := by
        exact_mod_cast hnat
      push_cast at hreal
      linarith
    · rw [if_neg hE, mul_zero, add_zero]
      exact_mod_cast hle0
  have hsum_le :
      (∑ ω : Omega n N, (hitTime k ω i₀ : ℝ)) +
        (2 * (d : ℝ) + 1) *
          (∑ ω : Omega n N,
            if hitTime k ω i₀ ≤ 2 * k ∧
               ∃ i : Fin n, i ≠ i₀ ∧ 2 * k + 2 * d + 1 ≤ hitTime k ω i
            then (1 : ℝ) else 0) ≤
        ∑ ω : Omega n N, (tauN n k N ω : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun ω _ => hpt ω)
  rw [sum_hitTime_zero (by omega : 1 ≤ n), sum_event_prod hn hN] at hsum_le
  have hcard_pos : (0 : ℝ) < (Fintype.card (Omega n N) : ℝ) := by
    rw [card_omega]
    positivity
  have hq_half : (1 / 2 : ℝ) ≤ 1 - q (2 * k) k := by
    linarith [q_two_mul_lt_half (k := k)]
  have hprob_nonneg : (0 : ℝ) ≤ 1 - (1 - q (2 * k + 2 * d) k) ^ (n - 1) := by
    have hq0 : 0 ≤ q (2 * k + 2 * d) k := q_nonneg _ _
    have hq1 : q (2 * k + 2 * d) k ≤ 1 := q_le_one _ _
    have hpow : (1 - q (2 * k + 2 * d) k) ^ (n - 1) ≤ 1 :=
      pow_le_one₀ (by linarith) (by linarith)
    linarith
  have hdiv :
      (∑ t ∈ Finset.range N, q t k) +
        (2 * (d : ℝ) + 1) * (1 - q (2 * k) k) * (1 - (1 - q (2 * k + 2 * d) k) ^ (n - 1)) ≤
        (Fintype.card (Omega n N) : ℝ)⁻¹ * ∑ ω : Omega n N, (tauN n k N ω : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (le_of_lt hcard_pos))
    have hne : (Fintype.card (Omega n N) : ℝ) ≠ 0 := ne_of_gt hcard_pos
    have hlhs :
        (Fintype.card (Omega n N) : ℝ)⁻¹ *
          ((Fintype.card (Omega n N) : ℝ) * (∑ t ∈ Finset.range N, q t k) +
            (2 * (d : ℝ) + 1) *
              ((Fintype.card (Omega n N) : ℝ) * (1 - q (2 * k) k) *
                (1 - (1 - q (2 * k + 2 * d) k) ^ (n - 1)))) =
        (∑ t ∈ Finset.range N, q t k) +
          (2 * (d : ℝ) + 1) * (1 - q (2 * k) k) * (1 - (1 - q (2 * k + 2 * d) k) ^ (n - 1)) := by
      field_simp [hne]
    linarith
  have hstep2 :
      (2 * (d : ℝ) + 1) * (1 / 2 : ℝ) * (1 - (1 - q (2 * k + 2 * d) k) ^ (n - 1)) ≤
        (2 * (d : ℝ) + 1) * (1 - q (2 * k) k) * (1 - (1 - q (2 * k + 2 * d) k) ^ (n - 1)) := by
    have hd_pos : (0 : ℝ) ≤ 2 * (d : ℝ) + 1 := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_half hd_pos) hprob_nonneg
  have hM := M_ge_half_expected_tauN (n := n) (k := k) (N := N) (by omega) hk (by omega)
  linarith

-- Section 4: Lemma 3 (Partial-Sum Limit) and Proposition 4 (Explicit Randomized Lower Bound)

def binomSeriesPart (j M : ℕ) : ℝ :=
  ∑ t ∈ Finset.range (M + 1), (t.choose j : ℝ) * (2 : ℝ)⁻¹ ^ t

lemma sum_q_eq_sum_binomSeriesPart (k N : ℕ) :
    ∑ t ∈ Finset.range (N + 1), q t k =
      ∑ j ∈ Finset.range k, binomSeriesPart j N := by
  unfold q binomSeriesPart
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro t _
  ring

lemma binomSeriesPart_zero (M : ℕ) :
    binomSeriesPart 0 M = 2 - (2 : ℝ)⁻¹ ^ M := by
  induction M with
  | zero =>
    unfold binomSeriesPart
    norm_num
  | succ M ih =>
    unfold binomSeriesPart at ih ⊢
    rw [Finset.sum_range_succ, ih]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_succ]
    ring

lemma binomSeriesPart_succ_recurrence (j M : ℕ) :
    binomSeriesPart (j + 1) (M + 1) =
      binomSeriesPart j M - ((M + 1).choose (j + 1) : ℝ) * (2 : ℝ)⁻¹ ^ (M + 1) := by
  have h1 :
      binomSeriesPart (j + 1) (M + 1) =
        (1 / 2 : ℝ) * binomSeriesPart (j + 1) M + (1 / 2 : ℝ) * binomSeriesPart j M := by
    unfold binomSeriesPart
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_succ, Nat.cast_zero, zero_mul, add_zero]
    have hterm : ∀ t ∈ Finset.range (M + 1),
        ((t + 1).choose (j + 1) : ℝ) * (2 : ℝ)⁻¹ ^ (t + 1) =
          (1 / 2 : ℝ) * ((t.choose (j + 1) : ℝ) * (2 : ℝ)⁻¹ ^ t +
            (t.choose j : ℝ) * (2 : ℝ)⁻¹ ^ t) := by
      intro t _
      rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
    ring
  have h2 :
      binomSeriesPart (j + 1) (M + 1) =
        binomSeriesPart (j + 1) M + ((M + 1).choose (j + 1) : ℝ) * (2 : ℝ)⁻¹ ^ (M + 1) := by
    unfold binomSeriesPart
    rw [Finset.sum_range_succ]
  linarith

lemma choose_mul_inv_two_pow_tendsto_zero (r : ℕ) :
    Tendsto (fun M : ℕ => (M.choose r : ℝ) * (2 : ℝ)⁻¹ ^ M) atTop (nhds 0) := by
  have hdom : Tendsto (fun M : ℕ => (M : ℝ) ^ r / (2 : ℝ) ^ M) atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt r (by norm_num : (1 : ℝ) < 2)
  refine squeeze_zero (fun M => by positivity) (fun M => ?_) hdom
  have hle_nat : M.choose r ≤ M ^ r := by
    have h1 : M.choose r ≤ M.descFactorial r := by
      rw [Nat.choose_eq_descFactorial_div_factorial]
      exact Nat.div_le_self _ _
    exact le_trans h1 (Nat.descFactorial_le_pow M r)
  have hle_real : (M.choose r : ℝ) ≤ (M : ℝ) ^ r := by
    exact_mod_cast hle_nat
  rw [div_eq_mul_inv, inv_pow]
  exact mul_le_mul_of_nonneg_right hle_real (by positivity)

lemma binomSeriesPart_tendsto_two (j : ℕ) :
    Tendsto (fun M : ℕ => binomSeriesPart j M) atTop (nhds 2) := by
  induction j with
  | zero =>
    have hpow : Tendsto (fun M : ℕ => (2 : ℝ)⁻¹ ^ M) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hsub : Tendsto (fun M : ℕ => (2 : ℝ) - (2 : ℝ)⁻¹ ^ M) atTop (nhds (2 - 0)) :=
      tendsto_const_nhds.sub hpow
    simpa [binomSeriesPart_zero] using hsub
  | succ j ih =>
    rw [← tendsto_add_atTop_iff_nat 1]
    have htail : Tendsto (fun M : ℕ => ((M + 1).choose (j + 1) : ℝ) * (2 : ℝ)⁻¹ ^ (M + 1))
        atTop (nhds 0) :=
      (tendsto_add_atTop_iff_nat 1).mpr (choose_mul_inv_two_pow_tendsto_zero (j + 1))
    have hsub : Tendsto (fun M : ℕ =>
        binomSeriesPart j M - ((M + 1).choose (j + 1) : ℝ) * (2 : ℝ)⁻¹ ^ (M + 1))
        atTop (nhds (2 - 0)) := ih.sub htail
    simpa [binomSeriesPart_succ_recurrence] using hsub

theorem sum_q_tendsto (k : ℕ) :
    Tendsto (fun N : ℕ => ∑ t ∈ Finset.range N, q t k) atTop (nhds (2 * (k : ℝ))) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hsum : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range k, binomSeriesPart j N)
      atTop (nhds (∑ _j ∈ Finset.range k, (2 : ℝ))) :=
    tendsto_finset_sum (Finset.range k) (fun j _ => binomSeriesPart_tendsto_two j)
  have hval : (∑ _j ∈ Finset.range k, (2 : ℝ)) = 2 * (k : ℝ) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [hval] at hsum
  simpa only [sum_q_eq_sum_binomSeriesPart] using hsum

theorem rand_lower_bound {n k d : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hd : 1 ≤ d) :
    (k : ℝ) + (2 * (d : ℝ) + 1) / 4 * (1 - (1 - q (2 * k + 2 * d) k) ^ (n - 1)) ≤ M n k := by
  let c : ℝ := (2 * (d : ℝ) + 1) / 4 * (1 - (1 - q (2 * k + 2 * d) k) ^ (n - 1))
  have htend :
      Tendsto (fun N : ℕ => (1 / 2 : ℝ) * (∑ t ∈ Finset.range N, q t k) + c)
        atTop (nhds ((1 / 2 : ℝ) * (2 * (k : ℝ)) + c)) :=
    (tendsto_const_nhds.mul (sum_q_tendsto k)).add tendsto_const_nhds
  have hev : ∀ᶠ N : ℕ in atTop,
      (1 / 2 : ℝ) * (∑ t ∈ Finset.range N, q t k) + c ≤ M n k := by
    rw [Filter.eventually_atTop]
    exact ⟨2 * k + 2 * d + 1, fun N hN => rand_lower_bound_fin hn hk hd hN⟩
  have hlim := le_of_tendsto htend hev
  dsimp only [c] at hlim
  linarith

-- Section 5: Lemmas 5-8 (Elementary Exponential and Binomial Tail Lower Bounds)

lemma one_sub_le_exp_neg (x : ℝ) : 1 - x ≤ Real.exp (-x) := by
  linarith [Real.add_one_le_exp (-x)]

lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1mx_pos : 0 < 1 - x := by linarith
  have hquad : 1 ≤ (1 + 2 * x) * (1 - x) := by nlinarith
  have hexp : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have hprod : 1 ≤ Real.exp (2 * x) * (1 - x) :=
    le_trans hquad (mul_le_mul_of_nonneg_right hexp (le_of_lt h1mx_pos))
  have hexp_neg_pos : 0 < Real.exp (-2 * x) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left hprod (le_of_lt hexp_neg_pos)
  have hcancel : Real.exp (-2 * x) * (Real.exp (2 * x) * (1 - x)) = 1 - x := by
    rw [← mul_assoc, ← Real.exp_add]
    have hzero : -2 * x + 2 * x = 0 := by ring
    rw [hzero, Real.exp_zero, one_mul]
  linarith

lemma central_binom_sq_lb {r : ℕ} (hr : 1 ≤ r) :
    1 / (4 * (r : ℝ)) ≤ ((2 : ℝ)⁻¹ ^ (2 * r) * ((2 * r).choose r : ℝ)) ^ 2 := by
  induction r, hr using Nat.le_induction with
  | base =>
    norm_num
  | succ r hr ih =>
    have hnat1 : (2 * r + 2).choose (r + 1) * (r + 1) = (2 * r + 1).choose r * (2 * r + 2) := by
      have h := Nat.succ_mul_choose_eq (2 * r + 1) r
      linarith
    have hnat2 : (2 * r + 1).choose r * (r + 1) = (2 * r).choose r * (2 * r + 1) := by
      have h := Nat.choose_succ_right_eq (2 * r + 1) r
      have hsymm : (2 * r + 1).choose (r + 1) = (2 * r + 1).choose r := by
        have := Nat.choose_symm (by omega : r ≤ 2 * r + 1)
        simpa [show 2 * r + 1 - r = r + 1 by omega] using this
      have h2 := Nat.succ_mul_choose_eq (2 * r) r
      rw [hsymm] at h2
      have hsub : 2 * r + 1 - r = r + 1 := by omega
      rw [hsub] at h
      have hchoose : (2 * r + 1).choose (r + 1) * (r + 1) = (2 * r).choose r * (2 * r + 1) := by
        linarith
      rwa [hsymm] at hchoose
    have hnat : (2 * r + 2).choose (r + 1) * (r + 1) = (2 * r).choose r * (2 * (2 * r + 1)) := by
      have hmul : (2 * r + 2).choose (r + 1) * (r + 1) * (r + 1) =
          (2 * r).choose r * (2 * (2 * r + 1)) * (r + 1) := by
        calc
          (2 * r + 2).choose (r + 1) * (r + 1) * (r + 1)
              = (2 * r + 1).choose r * (2 * r + 2) * (r + 1) := by rw [hnat1]
          _ = (2 * r + 1).choose r * (r + 1) * (2 * r + 2) := by ring
          _ = (2 * r).choose r * (2 * r + 1) * (2 * r + 2) := by rw [hnat2]
          _ = (2 * r).choose r * (2 * (2 * r + 1)) * (r + 1) := by ring
      exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos r) hmul
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by linarith
    have hreal : ((2 * (r + 1)).choose (r + 1) : ℝ) * ((r : ℝ) + 1) =
        ((2 * r).choose r : ℝ) * (2 * (2 * (r : ℝ) + 1)) := by
      have : ((2 * r + 2).choose (r + 1) * (r + 1) : ℕ) =
          (2 * r).choose r * (2 * (2 * r + 1)) := hnat
      have hc : (((2 * r + 2).choose (r + 1) * (r + 1) : ℕ) : ℝ) =
          (((2 * r).choose r * (2 * (2 * r + 1)) : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hc
      have h2r : 2 * (r + 1) = 2 * r + 2 := by ring
      rw [h2r]
      linarith
    have hstep :
        (2 : ℝ)⁻¹ ^ (2 * (r + 1)) * ((2 * (r + 1)).choose (r + 1) : ℝ) =
          ((2 * (r : ℝ) + 1) / (2 * ((r : ℝ) + 1))) *
            ((2 : ℝ)⁻¹ ^ (2 * r) * ((2 * r).choose r : ℝ)) := by
      have hpow : (2 : ℝ)⁻¹ ^ (2 * (r + 1)) = (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ (2 * r) := by
        rw [show 2 * (r + 1) = 2 * r + 2 by ring, pow_add]
        norm_num
        ring
      rw [hpow]
      have hch : ((2 * (r + 1)).choose (r + 1) : ℝ) =
          ((2 * r).choose r : ℝ) * (2 * (2 * (r : ℝ) + 1)) / ((r : ℝ) + 1) :=
        eq_div_of_mul_eq (ne_of_gt hr1_pos) hreal
      rw [hch]
      field_simp [ne_of_gt hr1_pos]
      ring
    rw [hstep, mul_pow]
    have hsq_nonneg : (0 : ℝ) ≤ ((2 * (r : ℝ) + 1) / (2 * ((r : ℝ) + 1))) ^ 2 := by positivity
    have h1 := mul_le_mul_of_nonneg_left ih hsq_nonneg
    have h2 : 1 / (4 * ((r + 1 : ℕ) : ℝ)) ≤
        ((2 * (r : ℝ) + 1) / (2 * ((r : ℝ) + 1))) ^ 2 * (1 / (4 * (r : ℝ))) := by
      push_cast
      have hden : 0 < 16 * (r : ℝ) * ((r : ℝ) + 1) ^ 2 := by positivity
      rw [div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact le_trans h2 h1

theorem central_binom_lower_bound {r : ℕ} (hr : 1 ≤ r) :
    1 / (2 * Real.sqrt (r : ℝ)) ≤ (2 : ℝ)⁻¹ ^ (2 * r) * ((2 * r).choose r : ℝ) := by
  have hsq := central_binom_sq_lb hr
  have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hlhs_nonneg : (0 : ℝ) ≤ 1 / (2 * Real.sqrt (r : ℝ)) := by positivity
  have hrhs_nonneg : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (2 * r) * ((2 * r).choose r : ℝ) := by positivity
  have hsq_lhs : (1 / (2 * Real.sqrt (r : ℝ))) ^ 2 = 1 / (4 * (r : ℝ)) := by
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hr_nonneg]
    ring
  rw [← Real.sqrt_sq hrhs_nonneg, ← Real.sqrt_sq hlhs_nonneg, hsq_lhs]
  exact Real.sqrt_le_sqrt hsq

theorem binom_ratio_gaussian_lb {r t : ℕ} (hr : 1 ≤ r) (ht : 4 * t ≤ r) :
    ((2 * r).choose r : ℝ) * Real.exp (-(2 * (t : ℝ) ^ 2 / (r : ℝ))) ≤
      ((2 * r).choose (r - t) : ℝ) := by
  induction t with
  | zero =>
    simp
  | succ t ih =>
    have ht_prev : 4 * t ≤ r := by omega
    have hih := ih ht_prev
    have hnat : (2 * r).choose (r - t) * (r - t) = (2 * r).choose (r - (t + 1)) * (r + t + 1) := by
      have h := Nat.choose_succ_right_eq (2 * r) (r - (t + 1))
      have h1 : r - (t + 1) + 1 = r - t := by omega
      have h2 : 2 * r - (r - (t + 1)) = r + t + 1 := by omega
      rw [h1, h2] at h
      exact h
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hden_pos : (0 : ℝ) < (r : ℝ) + (t : ℝ) + 1 := by positivity
    have hreal : ((2 * r).choose (r - (t + 1)) : ℝ) =
        ((2 * r).choose (r - t) : ℝ) * (1 - (2 * (t : ℝ) + 1) / ((r : ℝ) + (t : ℝ) + 1)) := by
      have hc : (((2 * r).choose (r - t) * (r - t) : ℕ) : ℝ) =
          (((2 * r).choose (r - (t + 1)) * (r + t + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast [Nat.cast_sub (by omega : t ≤ r)] at hc
      have heq : ((2 * r).choose (r - (t + 1)) : ℝ) * ((r : ℝ) + (t : ℝ) + 1) =
          ((2 * r).choose (r - t) : ℝ) * ((r : ℝ) - (t : ℝ)) := by linarith
      have hdiv := eq_div_of_mul_eq (ne_of_gt hden_pos) heq
      rw [hdiv]
      field_simp [ne_of_gt hden_pos]
      ring
    have hx_nonneg : (0 : ℝ) ≤ (2 * (t : ℝ) + 1) / ((r : ℝ) + (t : ℝ) + 1) := by positivity
    have hx_le_half : (2 * (t : ℝ) + 1) / ((r : ℝ) + (t : ℝ) + 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hden_pos (by norm_num)]
      have h4 : (4 * (t + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast ht
      push_cast at h4
      linarith
    have hexp1 : Real.exp (-2 * ((2 * (t : ℝ) + 1) / ((r : ℝ) + (t : ℝ) + 1))) ≤
        1 - (2 * (t : ℝ) + 1) / ((r : ℝ) + (t : ℝ) + 1) :=
      exp_neg_two_mul_le_one_sub hx_nonneg hx_le_half
    have hexp2 : Real.exp (-(2 * (2 * (t : ℝ) + 1) / (r : ℝ))) ≤
        Real.exp (-2 * ((2 * (t : ℝ) + 1) / ((r : ℝ) + (t : ℝ) + 1))) := by
      apply Real.exp_le_exp.mpr
      have hfrac : (2 * (t : ℝ) + 1) / ((r : ℝ) + (t : ℝ) + 1) ≤ (2 * (t : ℝ) + 1) / (r : ℝ) := by
        apply div_le_div_of_nonneg_left (by positivity) hr_pos
        linarith
      have hmul2 : 2 * ((2 * (t : ℝ) + 1) / (r : ℝ)) = 2 * (2 * (t : ℝ) + 1) / (r : ℝ) := by ring
      linarith
    have hfac : Real.exp (-(2 * (2 * (t : ℝ) + 1) / (r : ℝ))) ≤
        1 - (2 * (t : ℝ) + 1) / ((r : ℝ) + (t : ℝ) + 1) :=
      le_trans hexp2 hexp1
    have hmul :
        (((2 * r).choose r : ℝ) * Real.exp (-(2 * (t : ℝ) ^ 2 / (r : ℝ)))) *
          Real.exp (-(2 * (2 * (t : ℝ) + 1) / (r : ℝ))) ≤
        ((2 * r).choose (r - t) : ℝ) * (1 - (2 * (t : ℝ) + 1) / ((r : ℝ) + (t : ℝ) + 1)) :=
      mul_le_mul hih hfac (le_of_lt (Real.exp_pos _)) (by positivity)
    rw [← hreal] at hmul
    have hexp_comb :
        (((2 * r).choose r : ℝ) * Real.exp (-(2 * (t : ℝ) ^ 2 / (r : ℝ)))) *
          Real.exp (-(2 * (2 * (t : ℝ) + 1) / (r : ℝ))) =
        ((2 * r).choose r : ℝ) * Real.exp (-(2 * ((t + 1 : ℕ) : ℝ) ^ 2 / (r : ℝ))) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      push_cast
      field_simp [ne_of_gt hr_pos]
      ring
    linarith

theorem q_tail_lower_bound {A m : ℕ} (hA : 1 ≤ A) (hm : 4 * (A + 1) ≤ m) :
    (1 / 3 : ℝ) * Real.exp (-2 * ((A : ℝ) + 1) ^ 2) ≤
      q (2 * (m ^ 2 + A * m)) (m ^ 2) := by
  let k := m ^ 2
  let d := A * m
  let r := k + d
  have hm_ge8 : 8 ≤ m := by omega
  have hk_ge_m : m ≤ k := by
    dsimp only [k]
    nlinarith
  have hr_pos : 1 ≤ r := by
    dsimp only [r, k]
    nlinarith
  have hsub_sum :
      ∑ u ∈ Finset.range m, (2 : ℝ)⁻¹ ^ (2 * r) * ((2 * r).choose (r - (d + 1 + u)) : ℝ) ≤
        q (2 * r) k := by
    unfold q
    rw [Finset.mul_sum]
    have hsum_img :
        ∑ u ∈ Finset.range m, (2 : ℝ)⁻¹ ^ (2 * r) * ((2 * r).choose (r - (d + 1 + u)) : ℝ) =
        ∑ j ∈ (Finset.range m).image (fun u => k - 1 - u),
          (2 : ℝ)⁻¹ ^ (2 * r) * ((2 * r).choose j : ℝ) := by
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro u hu
        have hu_lt : u < m := Finset.mem_range.mp hu
        have heq : r - (d + 1 + u) = k - 1 - u := by dsimp only [r]; omega
        rw [heq]
      · intro u₁ hu₁ u₂ hu₂ heq
        have h1 : u₁ < m := Finset.mem_range.mp hu₁
        have h2 : u₂ < m := Finset.mem_range.mp hu₂
        dsimp only at heq
        omega
    rw [hsum_img]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
      have hu_lt : u < m := Finset.mem_range.mp hu
      exact Finset.mem_range.mpr (by omega)
    · intro j _ _
      positivity
  have hterm : ∀ u ∈ Finset.range m,
      (1 / (2 * Real.sqrt (r : ℝ))) * Real.exp (-2 * ((A : ℝ) + 1) ^ 2) ≤
        (2 : ℝ)⁻¹ ^ (2 * r) * ((2 * r).choose (r - (d + 1 + u)) : ℝ) := by
    intro u hu
    have hu_lt : u < m := Finset.mem_range.mp hu
    have ht_le : d + 1 + u ≤ (A + 1) * m := by
      dsimp only [d]
      nlinarith
    have h4t : 4 * (d + 1 + u) ≤ r := by
      dsimp only [r, k, d]
      nlinarith
    have hgauss := binom_ratio_gaussian_lb hr_pos h4t
    have hcent := central_binom_lower_bound hr_pos
    have hpow_nonneg : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (2 * r) := by positivity
    have h1 :
        (1 / (2 * Real.sqrt (r : ℝ))) * Real.exp (-(2 * ((d + 1 + u : ℕ) : ℝ) ^ 2 / (r : ℝ))) ≤
          (2 : ℝ)⁻¹ ^ (2 * r) * ((2 * r).choose (r - (d + 1 + u)) : ℝ) := by
      calc
        (1 / (2 * Real.sqrt (r : ℝ))) * Real.exp (-(2 * ((d + 1 + u : ℕ) : ℝ) ^ 2 / (r : ℝ)))
            ≤ ((2 : ℝ)⁻¹ ^ (2 * r) * ((2 * r).choose r : ℝ)) *
                Real.exp (-(2 * ((d + 1 + u : ℕ) : ℝ) ^ 2 / (r : ℝ))) :=
          mul_le_mul_of_nonneg_right hcent (le_of_lt (Real.exp_pos _))
        _ = (2 : ℝ)⁻¹ ^ (2 * r) *
              (((2 * r).choose r : ℝ) * Real.exp (-(2 * ((d + 1 + u : ℕ) : ℝ) ^ 2 / (r : ℝ)))) := by
          ring
        _ ≤ (2 : ℝ)⁻¹ ^ (2 * r) * ((2 * r).choose (r - (d + 1 + u)) : ℝ) :=
          mul_le_mul_of_nonneg_left hgauss hpow_nonneg
    have hexp_le :
        Real.exp (-2 * ((A : ℝ) + 1) ^ 2) ≤
          Real.exp (-(2 * ((d + 1 + u : ℕ) : ℝ) ^ 2 / (r : ℝ))) := by
      apply Real.exp_le_exp.mpr
      have hr_real_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
      have hnum_le : ((d + 1 + u : ℕ) : ℝ) ≤ ((A : ℝ) + 1) * (m : ℝ) := by
        have hc : ((d + 1 + u : ℕ) : ℝ) ≤ (((A + 1) * m : ℕ) : ℝ) := by exact_mod_cast ht_le
        push_cast at hc ⊢
        linarith
      have hsq_le : ((d + 1 + u : ℕ) : ℝ) ^ 2 ≤ (((A : ℝ) + 1) * (m : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hnum_le 2
      have hm2_le_r : (m : ℝ) ^ 2 ≤ (r : ℝ) := by
        have : m ^ 2 ≤ r := by dsimp only [r, k]; omega
        exact_mod_cast this
      have hdiv_le : 2 * ((d + 1 + u : ℕ) : ℝ) ^ 2 / (r : ℝ) ≤ 2 * ((A : ℝ) + 1) ^ 2 := by
        rw [div_le_iff₀ hr_real_pos]
        have hA1 : (0 : ℝ) ≤ ((A : ℝ) + 1) ^ 2 := by positivity
        nlinarith
      linarith
    have h2 :
        (1 / (2 * Real.sqrt (r : ℝ))) * Real.exp (-2 * ((A : ℝ) + 1) ^ 2) ≤
          (1 / (2 * Real.sqrt (r : ℝ))) * Real.exp (-(2 * ((d + 1 + u : ℕ) : ℝ) ^ 2 / (r : ℝ))) :=
      mul_le_mul_of_nonneg_left hexp_le (by positivity)
    exact le_trans h2 h1
  have hsum_lb :
      (m : ℝ) * ((1 / (2 * Real.sqrt (r : ℝ))) * Real.exp (-2 * ((A : ℝ) + 1) ^ 2)) ≤
        q (2 * r) k := by
    calc
      (m : ℝ) * ((1 / (2 * Real.sqrt (r : ℝ))) * Real.exp (-2 * ((A : ℝ) + 1) ^ 2))
          = ∑ _u ∈ Finset.range m,
              (1 / (2 * Real.sqrt (r : ℝ))) * Real.exp (-2 * ((A : ℝ) + 1) ^ 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ u ∈ Finset.range m, (2 : ℝ)⁻¹ ^ (2 * r) * ((2 * r).choose (r - (d + 1 + u)) : ℝ) :=
        Finset.sum_le_sum hterm
      _ ≤ q (2 * r) k := hsub_sum
  have hsqrt_le : 2 * Real.sqrt (r : ℝ) ≤ 3 * (m : ℝ) := by
    have h4r : 4 * (r : ℝ) ≤ 9 * (m : ℝ) ^ 2 := by
      have hnat_r : 4 * r ≤ 9 * m ^ 2 := by
        dsimp only [r, k, d]
        nlinarith
      exact_mod_cast hnat_r
    have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hsq : (2 * Real.sqrt (r : ℝ)) ^ 2 ≤ (3 * (m : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hr_nonneg]
      linarith
    have h3m : (0 : ℝ) ≤ 3 * (m : ℝ) := by positivity
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt (r : ℝ)),
      ← Real.sqrt_sq h3m]
    exact Real.sqrt_le_sqrt hsq
  have hfrac : (1 / 3 : ℝ) ≤ (m : ℝ) * (1 / (2 * Real.sqrt (r : ℝ))) := by
    have hden : (0 : ℝ) < 2 * Real.sqrt (r : ℝ) := by
      have hr_real_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
      positivity
    rw [mul_one_div, div_le_div_iff₀ (by norm_num) hden]
    linarith
  have hfinal := mul_le_mul_of_nonneg_right hfrac (le_of_lt (Real.exp_pos (-2 * ((A : ℝ) + 1) ^ 2)))
  dsimp only [r, k, d] at hsum_lb
  linarith

-- Section 6: Proof of the Main Disproof Theorem

lemma log_two_pos : (0 : ℝ) < Real.log 2 :=
  Real.log_pos (by norm_num)

lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    rw [Real.exp_neg] at h1
    have hpos : (0 : ℝ) < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hpos)
    rw [mul_inv_cancel₀ (ne_of_gt hpos)] at hmul
    linarith
  have hlog := Real.log_le_log (Real.exp_pos _) h2
  rwa [Real.log_exp] at hlog

lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog := Real.log_le_log (by norm_num) h1
  rwa [Real.log_exp] at hlog

lemma rand_lower_bound_square {A n m : ℕ} (hA : 1 ≤ A)
    (hn : 1 + Nat.ceil (3 * Real.log 2 * Real.exp (2 * ((A : ℝ) + 1) ^ 2)) ≤ n)
    (hm : 4 * (A + 1) ≤ m) :
    2 ≤ n ∧ (m : ℝ) ^ 2 + (A : ℝ) / 4 * (m : ℝ) < M n (m ^ 2) := by
  have hceil_pos : 1 ≤ Nat.ceil (3 * Real.log 2 * Real.exp (2 * ((A : ℝ) + 1) ^ 2)) := by
    have hpos : (0 : ℝ) < 3 * Real.log 2 * Real.exp (2 * ((A : ℝ) + 1) ^ 2) := by
      have := log_two_pos
      positivity
    exact Nat.succ_le_of_lt (Nat.ceil_pos.mpr hpos)
  have hn2 : 2 ≤ n := by omega
  refine ⟨hn2, ?_⟩
  let q₀ : ℝ := (1 / 3 : ℝ) * Real.exp (-2 * ((A : ℝ) + 1) ^ 2)
  have hq0_pos : 0 < q₀ := by dsimp only [q₀]; positivity
  have hq_ge : q₀ ≤ q (2 * (m ^ 2 + A * m)) (m ^ 2) := q_tail_lower_bound hA hm
  have hq_le1 : q (2 * (m ^ 2 + A * m)) (m ^ 2) ≤ 1 := q_le_one _ _
  have hnq0 : Real.log 2 ≤ ((n - 1 : ℕ) : ℝ) * q₀ := by
    have hceil_le : Nat.ceil (3 * Real.log 2 * Real.exp (2 * ((A : ℝ) + 1) ^ 2)) ≤ n - 1 := by omega
    have hle : 3 * Real.log 2 * Real.exp (2 * ((A : ℝ) + 1) ^ 2) ≤ ((n - 1 : ℕ) : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hceil_le)
    have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hq0_pos)
    have hcancel : (3 * Real.log 2 * Real.exp (2 * ((A : ℝ) + 1) ^ 2)) * q₀ = Real.log 2 := by
      dsimp only [q₀]
      have hexp : Real.exp (2 * ((A : ℝ) + 1) ^ 2) * Real.exp (-2 * ((A : ℝ) + 1) ^ 2) = 1 := by
        rw [← Real.exp_add]
        have : 2 * ((A : ℝ) + 1) ^ 2 + -2 * ((A : ℝ) + 1) ^ 2 = 0 := by ring
        rw [this, Real.exp_zero]
      calc
        3 * Real.log 2 * Real.exp (2 * ((A : ℝ) + 1) ^ 2) * ((1 / 3 : ℝ) * Real.exp (-2 * ((A : ℝ) + 1) ^ 2))
            = Real.log 2 * (Real.exp (2 * ((A : ℝ) + 1) ^ 2) * Real.exp (-2 * ((A : ℝ) + 1) ^ 2)) := by ring
        _ = Real.log 2 := by rw [hexp, mul_one]
    linarith
  have hpow_le : (1 - q (2 * (m ^ 2) + 2 * (A * m)) (m ^ 2)) ^ (n - 1) ≤ 1 / 2 := by
    have h2eq : 2 * (m ^ 2) + 2 * (A * m) = 2 * (m ^ 2 + A * m) := by ring
    rw [h2eq]
    have h1 : (1 - q (2 * (m ^ 2 + A * m)) (m ^ 2)) ^ (n - 1) ≤ (1 - q₀) ^ (n - 1) :=
      pow_le_pow_left₀ (by linarith) (by linarith) (n - 1)
    have h2 : (1 - q₀) ^ (n - 1) ≤ (Real.exp (-q₀)) ^ (n - 1) :=
      pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg q₀) (n - 1)
    have h3 : (Real.exp (-q₀)) ^ (n - 1) = Real.exp (-(((n - 1 : ℕ) : ℝ) * q₀)) := by
      rw [← Real.exp_nat_mul]
      ring_nf
    have h4 : Real.exp (-(((n - 1 : ℕ) : ℝ) * q₀)) ≤ Real.exp (-Real.log 2) :=
      Real.exp_le_exp.mpr (by linarith)
    have h5 : Real.exp (-Real.log 2) = 1 / 2 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num
    linarith
  have hk1 : 1 ≤ m ^ 2 := by nlinarith
  have hd1 : 1 ≤ A * m := by nlinarith
  have hprop := rand_lower_bound hn2 hk1 hd1
  have hpos_fac : (0 : ℝ) ≤ (2 * ((A * m : ℕ) : ℝ) + 1) / 4 := by positivity
  have hprob : (1 / 2 : ℝ) ≤ 1 - (1 - q (2 * (m ^ 2) + 2 * (A * m)) (m ^ 2)) ^ (n - 1) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hprob hpos_fac
  push_cast at hprop hmul
  linarith

theorem explicit_counterexample (C : ℝ) :
    let Cplus := max C 0
    let A := Nat.ceil (8 * Cplus) + 4
    let n := 1 + Nat.ceil (3 * Real.log 2 * Real.exp (2 * ((A : ℝ) + 1) ^ 2))
    let m := max (4 * (A + 1)) (2 ^ n)
    let k := m ^ 2
    2 ≤ n ∧ 1 ≤ k ∧ (1 / 2 : ℝ) * M_D n k + C * Real.sqrt (M_D n k) < M n k := by
  intro Cplus A n m k
  have hCplus_nonneg : 0 ≤ Cplus := le_max_right C 0
  have hC_le : C ≤ Cplus := le_max_left C 0
  have hA1 : 1 ≤ A := by dsimp only [A]; omega
  have hA_bound : 2 * Cplus + 1 ≤ (A : ℝ) / 4 := by
    have hceil : 8 * Cplus ≤ (Nat.ceil (8 * Cplus) : ℝ) := Nat.le_ceil _
    have hA_cast : (A : ℝ) = (Nat.ceil (8 * Cplus) : ℝ) + 4 := by
      dsimp only [A]
      push_cast
      rfl
    linarith
  have hm_ge1 : 4 * (A + 1) ≤ m := le_max_left _ _
  have hm_ge2 : 2 ^ n ≤ m := le_max_right _ _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : 0 < m := by omega
    exact_mod_cast this
  obtain ⟨hn2, hM_lb⟩ := rand_lower_bound_square hA1 (le_refl n) hm_ge1
  have hk1 : 1 ≤ k := by dsimp only [k]; nlinarith
  refine ⟨hn2, hk1, ?_⟩
  have hM_step : (m : ℝ) ^ 2 + (2 * Cplus + 1) * (m : ℝ) < M n k := by
    have hmul : (2 * Cplus + 1) * (m : ℝ) ≤ (A : ℝ) / 4 * (m : ℝ) :=
      mul_le_mul_of_nonneg_right hA_bound (le_of_lt hm_pos)
    dsimp only [k]
    linarith
  have hMD_ub : M_D n k ≤ 2 * (m : ℝ) ^ 2 + (2 : ℝ) ^ n := by
    have h := det_upper_bound (k := k) (by omega : 1 ≤ n)
    dsimp only [k] at h ⊢
    push_cast at h
    linarith
  have h2n_le_m : (2 : ℝ) ^ n ≤ (m : ℝ) := by exact_mod_cast hm_ge2
  have hm_le_m2 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
    have : m ≤ m ^ 2 := by nlinarith
    exact_mod_cast this
  have hMD_lt : M_D n k < 4 * (m : ℝ) ^ 2 := by nlinarith
  have hsqrt_lt : Real.sqrt (M_D n k) < 2 * (m : ℝ) := by
    have hsq : (2 * (m : ℝ)) ^ 2 = 4 * (m : ℝ) ^ 2 := by ring
    rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ 2 * (m : ℝ)), hsq]
    exact Real.sqrt_lt_sqrt (M_D_nonneg n k) hMD_lt
  have hhalf_MD : (1 / 2 : ℝ) * M_D n k ≤ (m : ℝ) ^ 2 + (m : ℝ) / 2 := by linarith
  have hC_term1 : C * Real.sqrt (M_D n k) ≤ Cplus * Real.sqrt (M_D n k) :=
    mul_le_mul_of_nonneg_right hC_le (Real.sqrt_nonneg _)
  have hC_term2 : Cplus * Real.sqrt (M_D n k) ≤ Cplus * (2 * (m : ℝ)) :=
    mul_le_mul_of_nonneg_left (le_of_lt hsqrt_lt) hCplus_nonneg
  linarith

theorem frl_478_disproof :
    ¬ ∃ C : ℝ, ∀ n k : ℕ, 2 ≤ n → M n k ≤ (1 / 2 : ℝ) * M_D n k + C * Real.sqrt (M_D n k) := by
  rintro ⟨C, hC⟩
  let Cplus := max C 0
  let A := Nat.ceil (8 * Cplus) + 4
  let n := 1 + Nat.ceil (3 * Real.log 2 * Real.exp (2 * ((A : ℝ) + 1) ^ 2))
  let m := max (4 * (A + 1)) (2 ^ n)
  let k := m ^ 2
  have h := explicit_counterexample C
  obtain ⟨hn2, _, hlt⟩ := h
  have hle : M n k ≤ (1 / 2 : ℝ) * M_D n k + C * Real.sqrt (M_D n k) := hC n k hn2
  linarith

-- Section 7: Quantitative Fixed-n Divergence Rate and Omega(sqrt(ln n)) Scaling

theorem fixed_n_divergence_rate {A n : ℕ} (hA : 1 ≤ A)
    (hn : 1 + Nat.ceil (3 * Real.log 2 * Real.exp (2 * ((A : ℝ) + 1) ^ 2)) ≤ n) :
    ∀ ε : ℝ, 0 < ε → ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧
      (A : ℝ) / (4 * Real.sqrt 2) - ε <
        (M n k - (1 / 2 : ℝ) * M_D n k) / Real.sqrt (M_D n k) := by
  intro ε hε K
  have hceil_pos : 1 ≤ Nat.ceil (3 * Real.log 2 * Real.exp (2 * ((A : ℝ) + 1) ^ 2)) := by
    have hpos : (0 : ℝ) < 3 * Real.log 2 * Real.exp (2 * ((A : ℝ) + 1) ^ 2) := by
      have := log_two_pos
      positivity
    exact Nat.succ_le_of_lt (Nat.ceil_pos.mpr hpos)
  have hn2 : 2 ≤ n := by omega
  let g : ℕ → ℝ := fun m =>
    ((A : ℝ) / 4 - (2 : ℝ) ^ n / (2 * (m : ℝ))) /
      Real.sqrt (2 + (2 : ℝ) ^ n / (m : ℝ) ^ 2)
  have h1 : Tendsto (fun m : ℕ => (2 : ℝ) ^ n / (2 * (m : ℝ))) atTop (nhds 0) := by
    have hinv : Tendsto (fun m : ℕ => ((m : ℝ))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hmul : Tendsto (fun m : ℕ => ((2 : ℝ) ^ n / 2) * ((m : ℝ))⁻¹) atTop (nhds (((2 : ℝ) ^ n / 2) * 0)) :=
      tendsto_const_nhds.mul hinv
    simp only [mul_zero] at hmul
    refine hmul.congr (fun m => ?_)
    ring
  have h2 : Tendsto (fun m : ℕ => (2 : ℝ) ^ n / (m : ℝ) ^ 2) atTop (nhds 0) := by
    have hinv : Tendsto (fun m : ℕ => ((m : ℝ))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hsq : Tendsto (fun m : ℕ => ((m : ℝ))⁻¹ * ((m : ℝ))⁻¹) atTop (nhds (0 * 0)) :=
      hinv.mul hinv
    have hmul : Tendsto (fun m : ℕ => (2 : ℝ) ^ n * (((m : ℝ))⁻¹ * ((m : ℝ))⁻¹))
        atTop (nhds ((2 : ℝ) ^ n * (0 * 0))) := tendsto_const_nhds.mul hsq
    simp only [mul_zero] at hmul
    refine hmul.congr (fun m => ?_)
    ring
  have hnum : Tendsto (fun m : ℕ => (A : ℝ) / 4 - (2 : ℝ) ^ n / (2 * (m : ℝ)))
      atTop (nhds ((A : ℝ) / 4 - 0)) := tendsto_const_nhds.sub h1
  have hden : Tendsto (fun m : ℕ => Real.sqrt (2 + (2 : ℝ) ^ n / (m : ℝ) ^ 2))
      atTop (nhds (Real.sqrt (2 + 0))) :=
    (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.add h2)
  have hden_ne : Real.sqrt (2 + 0) ≠ 0 := by
    rw [add_zero]
    exact ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hg : Tendsto g atTop (nhds ((A : ℝ) / (4 * Real.sqrt 2))) := by
    have hq := hnum.div hden hden_ne
    have hval : ((A : ℝ) / 4 - 0) / Real.sqrt (2 + 0) = (A : ℝ) / (4 * Real.sqrt 2) := by
      rw [sub_zero, add_zero, div_div]
    rwa [hval] at hq
  have hev_g : ∀ᶠ m : ℕ in atTop, (A : ℝ) / (4 * Real.sqrt 2) - ε < g m :=
    hg.eventually (Ioi_mem_nhds (by linarith))
  rw [Filter.eventually_atTop] at hev_g
  obtain ⟨M₀, hM₀⟩ := hev_g
  let m : ℕ := max (max M₀ (4 * (A + 1))) (max K (2 ^ (n + 1) + 1))
  have hm_M0 : M₀ ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
  have hm_4A : 4 * (A + 1) ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
  have hm_K : K ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hm_2n : 2 ^ (n + 1) + 1 ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : 0 < m := by omega
    exact_mod_cast this
  have hK_le : K ≤ m ^ 2 := by
    have : m ≤ m ^ 2 := by nlinarith
    omega
  refine ⟨m ^ 2, hK_le, ?_⟩
  have hg_gt : (A : ℝ) / (4 * Real.sqrt 2) - ε < g m := hM₀ m hm_M0
  have hM_lb := (rand_lower_bound_square hA hn hm_4A).2
  have hMD_ub : M_D n (m ^ 2) ≤ 2 * (m : ℝ) ^ 2 + (2 : ℝ) ^ n := by
    have h := det_upper_bound (k := m ^ 2) (by omega : 1 ≤ n)
    push_cast at h
    linarith
  have hMD_lb : 1 ≤ M_D n (m ^ 2) := det_lower_bound_one hn2
  have hnum_gt : (A : ℝ) / 4 * (m : ℝ) - (2 : ℝ) ^ n / 2 <
      M n (m ^ 2) - (1 / 2 : ℝ) * M_D n (m ^ 2) := by linarith
  have hnum_pos : (0 : ℝ) < (A : ℝ) / 4 * (m : ℝ) - (2 : ℝ) ^ n / 2 := by
    have hA_real : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    have hm_big : (2 : ℝ) ^ (n + 1) + 1 ≤ (m : ℝ) := by exact_mod_cast hm_2n
    rw [pow_succ] at hm_big
    nlinarith
  have hsqrt_le : Real.sqrt (M_D n (m ^ 2)) ≤ Real.sqrt (2 * (m : ℝ) ^ 2 + (2 : ℝ) ^ n) :=
    Real.sqrt_le_sqrt hMD_ub
  have hsqrt_pos : 0 < Real.sqrt (M_D n (m ^ 2)) :=
    Real.sqrt_pos.mpr (by linarith)
  have hratio_ge :
      ((A : ℝ) / 4 * (m : ℝ) - (2 : ℝ) ^ n / 2) / Real.sqrt (2 * (m : ℝ) ^ 2 + (2 : ℝ) ^ n) ≤
        (M n (m ^ 2) - (1 / 2 : ℝ) * M_D n (m ^ 2)) / Real.sqrt (M_D n (m ^ 2)) := by
    calc
      ((A : ℝ) / 4 * (m : ℝ) - (2 : ℝ) ^ n / 2) / Real.sqrt (2 * (m : ℝ) ^ 2 + (2 : ℝ) ^ n)
          ≤ ((A : ℝ) / 4 * (m : ℝ) - (2 : ℝ) ^ n / 2) / Real.sqrt (M_D n (m ^ 2)) :=
        div_le_div_of_nonneg_left (le_of_lt hnum_pos) hsqrt_pos hsqrt_le
      _ ≤ (M n (m ^ 2) - (1 / 2 : ℝ) * M_D n (m ^ 2)) / Real.sqrt (M_D n (m ^ 2)) :=
        div_le_div_of_nonneg_right (le_of_lt hnum_gt) (le_of_lt hsqrt_pos)
  have hgm_eq :
      g m = ((A : ℝ) / 4 * (m : ℝ) - (2 : ℝ) ^ n / 2) / Real.sqrt (2 * (m : ℝ) ^ 2 + (2 : ℝ) ^ n) := by
    dsimp only [g]
    have hsqrt_scale :
        Real.sqrt (2 * (m : ℝ) ^ 2 + (2 : ℝ) ^ n) =
          (m : ℝ) * Real.sqrt (2 + (2 : ℝ) ^ n / (m : ℝ) ^ 2) := by
      have hid : 2 * (m : ℝ) ^ 2 + (2 : ℝ) ^ n = (m : ℝ) ^ 2 * (2 + (2 : ℝ) ^ n / (m : ℝ) ^ 2) := by
        field_simp [ne_of_gt hm_pos]
      rw [hid, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt hm_pos)]
    rw [hsqrt_scale]
    have hnum_scale :
        (A : ℝ) / 4 * (m : ℝ) - (2 : ℝ) ^ n / 2 =
          (m : ℝ) * ((A : ℝ) / 4 - (2 : ℝ) ^ n / (2 * (m : ℝ))) := by
      field_simp [ne_of_gt hm_pos]
    rw [hnum_scale, mul_div_mul_left _ _ (ne_of_gt hm_pos)]
  linarith

theorem quantitative_sqrt_log_n :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ ∀ n : ℕ, N₀ ≤ n →
      ∃ k : ℕ, c * Real.sqrt (Real.log (n : ℝ)) ≤
        (M n k - (1 / 2 : ℝ) * M_D n k) / Real.sqrt (M_D n k) := by
  refine ⟨1 / 64, 2 ^ 130, by norm_num, ?_⟩
  intro n hn
  have hn_real : ((2 : ℝ) ^ 130) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_lb : (65 : ℝ) ≤ Real.log (n : ℝ) := by
    have h1 : Real.log ((2 : ℝ) ^ 130) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) hn_real
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith [half_le_log_two]
  let B : ℝ := Real.sqrt (Real.log (n : ℝ) / 4)
  have hB_ge4 : (4 : ℝ) ≤ B := by
    have h16 : (16 : ℝ) ≤ Real.log (n : ℝ) / 4 := by linarith
    have hsq : (4 : ℝ) = Real.sqrt 16 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq]
    exact Real.sqrt_le_sqrt h16
  let A : ℕ := Nat.floor B - 1
  have hfloor_ge4 : 4 ≤ Nat.floor B := Nat.le_floor hB_ge4
  have hA1 : 1 ≤ A := by dsimp only [A]; omega
  have hA_plus1_le : ((A : ℝ) + 1) ≤ B := by
    have hnat : A + 1 = Nat.floor B := by dsimp only [A]; omega
    have hcast : ((A : ℝ) + 1) = (Nat.floor B : ℝ) := by exact_mod_cast hnat
    rw [hcast]
    exact Nat.floor_le (by linarith)
  have h6_le_n : (6 : ℝ) ≤ (n : ℝ) := by
    have hpow : (6 : ℝ) ≤ (2 : ℝ) ^ 130 := by
      calc (6 : ℝ) ≤ (2 : ℝ) ^ 3 := by norm_num
        _ ≤ (2 : ℝ) ^ 130 := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hn1 : 1 ≤ n := le_trans Nat.one_le_two_pow hn
  have hn_cond : 1 + Nat.ceil (3 * Real.log 2 * Real.exp (2 * ((A : ℝ) + 1) ^ 2)) ≤ n := by
    have hsq : 2 * ((A : ℝ) + 1) ^ 2 ≤ Real.log (n : ℝ) / 2 := by
      have h1 : ((A : ℝ) + 1) ^ 2 ≤ B ^ 2 :=
        pow_le_pow_left₀ (by positivity) hA_plus1_le 2
      have hB2 : B ^ 2 = Real.log (n : ℝ) / 4 := Real.sq_sqrt (by linarith)
      linarith
    have hlog_cmp : Real.log (n : ℝ) / 2 ≤ Real.log (((n : ℝ) - 1) / (3 * Real.log 2)) := by
      have h3log2_pos : 0 < 3 * Real.log 2 := by linarith [log_two_pos]
      have h3log2_le : 3 * Real.log 2 ≤ 3 := by linarith [log_two_le_one]
      have hdiv_ge : (n : ℝ) / 6 ≤ ((n : ℝ) - 1) / (3 * Real.log 2) := by
        rw [div_le_div_iff₀ (by norm_num) h3log2_pos]
        nlinarith only [h6_le_n, h3log2_le]
      have hlog6 : Real.log 6 ≤ 3 := by
        have h6 : (6 : ℝ) ≤ (2 : ℝ) ^ 3 := by norm_num
        have h := Real.log_le_log (by norm_num) h6
        rw [Real.log_pow] at h
        push_cast at h
        linarith [log_two_le_one]
      have h1 : Real.log ((n : ℝ) / 6) ≤ Real.log (((n : ℝ) - 1) / (3 * Real.log 2)) :=
        Real.log_le_log (by positivity) hdiv_ge
      rw [Real.log_div (ne_of_gt hn_pos) (by norm_num)] at h1
      linarith
    have hexp_le : Real.exp (2 * ((A : ℝ) + 1) ^ 2) ≤ ((n : ℝ) - 1) / (3 * Real.log 2) := by
      have h := Real.exp_le_exp.mpr (le_trans hsq hlog_cmp)
      have hpos_arg : 0 < ((n : ℝ) - 1) / (3 * Real.log 2) :=
        div_pos (by linarith) (by linarith [log_two_pos])
      rwa [Real.exp_log hpos_arg] at h
    have hprod_le : 3 * Real.log 2 * Real.exp (2 * ((A : ℝ) + 1) ^ 2) ≤ ((n - 1 : ℕ) : ℝ) := by
      have h3log2_pos : 0 < 3 * Real.log 2 := by linarith [log_two_pos]
      have hmul := (le_div_iff₀ h3log2_pos).mp hexp_le
      rw [Nat.cast_sub hn1, Nat.cast_one]
      linarith
    have hceil_le : Nat.ceil (3 * Real.log 2 * Real.exp (2 * ((A : ℝ) + 1) ^ 2)) ≤ n - 1 :=
      Nat.ceil_le.mpr hprod_le
    omega
  have hA_gt : B / 2 < (A : ℝ) := by
    have hfl : B - 1 < (Nat.floor B : ℝ) := by linarith [Nat.lt_floor_add_one B]
    have hA_eq : (A : ℝ) = (Nat.floor B : ℝ) - 1 := by
      dsimp only [A]
      rw [Nat.cast_sub (by omega : 1 ≤ Nat.floor B), Nat.cast_one]
    linarith
  have hB_eq : B = Real.sqrt (Real.log (n : ℝ)) / 2 := by
    dsimp only [B]
    rw [Real.sqrt_div (by linarith), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    calc
      Real.sqrt 2 < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 2 := Real.sqrt_sq (by norm_num)
  have hrate_gt : (1 / 64 : ℝ) * Real.sqrt (Real.log (n : ℝ)) < (A : ℝ) / (4 * Real.sqrt 2) := by
    have hden_pos : (0 : ℝ) < 4 * Real.sqrt 2 := by positivity
    rw [lt_div_iff₀ hden_pos]
    have h1 : Real.sqrt (Real.log (n : ℝ)) / 4 < (A : ℝ) := by linarith
    have hsqrt_log_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr (by linarith)
    nlinarith only [h1, hsqrt2_lt, hsqrt_log_pos]
  let ε : ℝ := (A : ℝ) / (4 * Real.sqrt 2) - (1 / 64 : ℝ) * Real.sqrt (Real.log (n : ℝ))
  have hε : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨k, _, hk⟩ := fixed_n_divergence_rate hA1 hn_cond ε hε 0
  refine ⟨k, ?_⟩
  dsimp only [ε] at hk
  linarith

end

-- Section 8: Certificate Targets

namespace Certificate

def protocolAndDeterministicBound : Prop :=
  (∀ n k : ℕ, 0 ≤ M n k ∧ 0 ≤ M_D n k) ∧
  (∀ n k : ℕ, 1 ≤ n → M_enn n k ≠ ⊤ ∧ M_D_enn n k ≠ ⊤) ∧
  (∀ n k : ℕ, 1 ≤ n → M n k ≤ M_D n k) ∧
  (∀ n k : ℕ, 2 ≤ n → 1 ≤ M_D n k) ∧
  (∀ n k : ℕ, 1 ≤ n → M_D n k ≤ 2 * (k : ℝ) + (2 : ℝ) ^ n) ∧
  (∀ n k : ℕ, 1 ≤ n → M_D n k ≤ 2 * (k : ℝ) + (2 : ℝ) ^ (n - 1) - 1)

theorem checkedProtocolAndDeterministicBound : protocolAndDeterministicBound :=
  ⟨fun n k => ⟨M_nonneg n k, M_D_nonneg n k⟩,
   fun _ _ hn => ⟨M_enn_ne_top hn, M_D_enn_ne_top hn⟩,
   fun _ _ hn => M_le_M_D hn,
   fun _ _ hn => det_lower_bound_one hn,
   fun _ _ hn => det_upper_bound hn,
   fun _ _ hn => det_upper_bound_sharp hn⟩

def involutionAndFiniteLowerBound : Prop :=
  (∀ n k N t : ℕ, t < N → ∀ ω : Omega n N,
    t < tauN n k N ω ↔ ∃ i : Fin n, omegaMistakes ω i t < k) ∧
  (∀ n k N : ℕ, 1 ≤ n → 1 ≤ k → 1 ≤ N → ∀ ω : Omega n N, Admissible n k (stoppedSeq n k N ω)) ∧
  (∀ (n k N : ℕ) (A : ProbRule n),
    (Fintype.card (Omega n N) : ℝ)⁻¹ * ∑ ω : Omega n N, seqLoss A (stoppedSeq n k N ω) =
      (1 / 2 : ℝ) * ((Fintype.card (Omega n N) : ℝ)⁻¹ * ∑ ω : Omega n N, (tauN n k N ω : ℝ))) ∧
  (∀ n k d N : ℕ, 2 ≤ n → 1 ≤ k → 1 ≤ d → 2 * k + 2 * d + 1 ≤ N →
    (1 / 2 : ℝ) * (∑ t ∈ Finset.range N, q t k) +
      (2 * (d : ℝ) + 1) / 4 * (1 - (1 - q (2 * k + 2 * d) k) ^ (n - 1)) ≤ M n k)

theorem checkedInvolutionAndFiniteLowerBound : involutionAndFiniteLowerBound :=
  ⟨fun _ _ _ _ ht ω => lt_tauN_iff ω ht,
   fun _ _ _ hn hk hN ω => stoppedSeq_admissible hn hk hN ω,
   fun n k N A => expected_loss_eq_half_expected_tauN n k N A,
   fun _ _ _ _ hn hk hd hN => rand_lower_bound_fin hn hk hd hN⟩

def binomialTailLimitAndLowerBound : Prop :=
  (∀ j M : ℕ, binomSeriesPart (j + 1) (M + 1) =
    binomSeriesPart j M - ((M + 1).choose (j + 1) : ℝ) * (2 : ℝ)⁻¹ ^ (M + 1)) ∧
  (∀ k : ℕ, Tendsto (fun N : ℕ => ∑ t ∈ Finset.range N, q t k) atTop (nhds (2 * (k : ℝ)))) ∧
  (∀ n k d : ℕ, 2 ≤ n → 1 ≤ k → 1 ≤ d →
    (k : ℝ) + (2 * (d : ℝ) + 1) / 4 * (1 - (1 - q (2 * k + 2 * d) k) ^ (n - 1)) ≤ M n k)

theorem checkedBinomialTailLimitAndLowerBound : binomialTailLimitAndLowerBound :=
  ⟨binomSeriesPart_succ_recurrence,
   fun k => sum_q_tendsto k,
   fun _ _ _ hn hk hd => rand_lower_bound hn hk hd⟩

def elementaryBinomialBounds : Prop :=
  (∀ x : ℝ, 1 - x ≤ Real.exp (-x)) ∧
  (∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → Real.exp (-2 * x) ≤ 1 - x) ∧
  (∀ r : ℕ, 1 ≤ r → 1 / (2 * Real.sqrt (r : ℝ)) ≤ (2 : ℝ)⁻¹ ^ (2 * r) * ((2 * r).choose r : ℝ)) ∧
  (∀ r t : ℕ, 1 ≤ r → 4 * t ≤ r →
    ((2 * r).choose r : ℝ) * Real.exp (-(2 * (t : ℝ) ^ 2 / (r : ℝ))) ≤ ((2 * r).choose (r - t) : ℝ)) ∧
  (∀ A m : ℕ, 1 ≤ A → 4 * (A + 1) ≤ m →
    (1 / 3 : ℝ) * Real.exp (-2 * ((A : ℝ) + 1) ^ 2) ≤ q (2 * (m ^ 2 + A * m)) (m ^ 2))

theorem checkedElementaryBinomialBounds : elementaryBinomialBounds :=
  ⟨one_sub_le_exp_neg,
   fun _ hx0 hx1 => exp_neg_two_mul_le_one_sub hx0 hx1,
   fun _ hr => central_binom_lower_bound hr,
   fun _ _ hr ht => binom_ratio_gaussian_lb hr ht,
   fun _ _ hA hm => q_tail_lower_bound hA hm⟩

def mainDisproof : Prop :=
  (¬ ∃ C : ℝ, ∀ n k : ℕ, 2 ≤ n → M n k ≤ (1 / 2 : ℝ) * M_D n k + C * Real.sqrt (M_D n k)) ∧
  (∀ C : ℝ,
    let Cplus := max C 0
    let A := Nat.ceil (8 * Cplus) + 4
    let n := 1 + Nat.ceil (3 * Real.log 2 * Real.exp (2 * ((A : ℝ) + 1) ^ 2))
    let m := max (4 * (A + 1)) (2 ^ n)
    let k := m ^ 2
    2 ≤ n ∧ 1 ≤ k ∧ (1 / 2 : ℝ) * M_D n k + C * Real.sqrt (M_D n k) < M n k)

theorem checkedMainDisproof : mainDisproof :=
  ⟨frl_478_disproof, explicit_counterexample⟩

def quantitativeDivergence : Prop :=
  (∀ A n : ℕ, 1 ≤ A →
    1 + Nat.ceil (3 * Real.log 2 * Real.exp (2 * ((A : ℝ) + 1) ^ 2)) ≤ n →
    ∀ ε : ℝ, 0 < ε → ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧
      (A : ℝ) / (4 * Real.sqrt 2) - ε <
        (M n k - (1 / 2 : ℝ) * M_D n k) / Real.sqrt (M_D n k)) ∧
  (∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ ∀ n : ℕ, N₀ ≤ n →
    ∃ k : ℕ, c * Real.sqrt (Real.log (n : ℝ)) ≤
      (M n k - (1 / 2 : ℝ) * M_D n k) / Real.sqrt (M_D n k))

theorem checkedQuantitativeDivergence : quantitativeDivergence :=
  ⟨fun _ _ hA hn => fixed_n_divergence_rate hA hn,
   quantitative_sqrt_log_n⟩

end Certificate

end FrontierRL.ExpertHalving478

-- Public target comparisons and axiom reports.
example : FrontierRL.ExpertHalving478.Certificate.protocolAndDeterministicBound := FrontierRL.ExpertHalving478.Certificate.checkedProtocolAndDeterministicBound
#print axioms FrontierRL.ExpertHalving478.Certificate.checkedProtocolAndDeterministicBound
example : FrontierRL.ExpertHalving478.Certificate.involutionAndFiniteLowerBound := FrontierRL.ExpertHalving478.Certificate.checkedInvolutionAndFiniteLowerBound
#print axioms FrontierRL.ExpertHalving478.Certificate.checkedInvolutionAndFiniteLowerBound
example : FrontierRL.ExpertHalving478.Certificate.binomialTailLimitAndLowerBound := FrontierRL.ExpertHalving478.Certificate.checkedBinomialTailLimitAndLowerBound
#print axioms FrontierRL.ExpertHalving478.Certificate.checkedBinomialTailLimitAndLowerBound
example : FrontierRL.ExpertHalving478.Certificate.elementaryBinomialBounds := FrontierRL.ExpertHalving478.Certificate.checkedElementaryBinomialBounds
#print axioms FrontierRL.ExpertHalving478.Certificate.checkedElementaryBinomialBounds
example : FrontierRL.ExpertHalving478.Certificate.mainDisproof := FrontierRL.ExpertHalving478.Certificate.checkedMainDisproof
#print axioms FrontierRL.ExpertHalving478.Certificate.checkedMainDisproof
example : FrontierRL.ExpertHalving478.Certificate.quantitativeDivergence := FrontierRL.ExpertHalving478.Certificate.checkedQuantitativeDivergence
#print axioms FrontierRL.ExpertHalving478.Certificate.checkedQuantitativeDivergence

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! FRL-773. Information and regret bounds under the scalar regression transcript.
The paper supplies the episodic embedding and states the limits on policy memory. -/

open scoped BigOperators Matrix

namespace H15_10
open Real Finset
open Fintype (sum_prod_type sum_bool prod_sum)
private lemma ml {a b c : ℝ} (h : b ≤ c) (ha : 0 ≤ a) : a * b ≤ a * c := mul_le_mul_of_nonneg_left h ha
private lemma mr {a b c : ℝ} (h : b ≤ c) (ha : 0 ≤ a) : b * a ≤ c * a := mul_le_mul_of_nonneg_right h ha
private lemma ngt {α : Type*} [Preorder α] {a b : α} (h : a < b) : b ≠ a := ne_of_gt h
private lemma llt {α : Type*} [Preorder α] {a b : α} (h : a < b) : a ≤ b := le_of_lt h
private lemma mn {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := mul_nonneg ha hb
private lemma sqn (a : ℝ) : 0 ≤ a ^ 2 := sq_nonneg a
private lemma mp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := mul_pos ha hb
private lemma dp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := div_pos ha hb
private lemma dn {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / b := div_nonneg ha hb
private lemma sge {ι : Type*} {s : Finset ι} {f : ι → ℝ} (h : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ ∑ i ∈ s, f i := sum_nonneg h
private lemma sls {ι : Type*} {s : Finset ι} {f g : ι → ℝ} (h : ∀ i ∈ s, f i ≤ g i) : ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := sum_le_sum h
private lemma scr {ι : Type*} {s t : Finset ι} {f g : ι → ℝ} (h1 : s = t) (h2 : ∀ i ∈ t, f i = g i) : ∑ i ∈ s, f i = ∑ i ∈ t, g i := sum_congr h1 h2
private lemma sez {ι : Type*} {s : Finset ι} {f : ι → ℝ} (h : ∀ i ∈ s, f i = 0) : ∑ i ∈ s, f i = 0 := sum_eq_zero h
/-! ## Section 1: Finite-Space Information Theory, DPI Equality (Thm 4B), and Pinsker -/
section InfoTheory
noncomputable def klTerm (p q : ℝ) : ℝ := if p = 0 then 0 else p * log (p / q)
noncomputable def klDiv {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ := ∑ x : α, klTerm (p x) (q x)
noncomputable def chiSq {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ := ∑ x : α, if q x = 0 then 0 else (p x - q x) ^ 2 / q x
noncomputable def tvDist {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ := (1 / 2 : ℝ) * ∑ x : α, |p x - q x|
noncomputable def hellSq {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ := (1 / 2 : ℝ) * ∑ x : α, (sqrt (p x) - sqrt (q x)) ^ 2
noncomputable def shEnt {α : Type*} [Fintype α] (p : α → ℝ) : ℝ := ∑ x : α, if p x = 0 then 0 else p x * log (1 / p x)
noncomputable def pushf {α β : Type*} [Fintype α] [DecidableEq β] (v : α → β) (p : α → ℝ) (y : β) : ℝ :=
  ∑ x : α, if v x = y then p x else 0
noncomputable def klBer (a b : ℝ) : ℝ := klTerm a b + klTerm (1 - a) (1 - b)
def IsProb {α : Type*} [Fintype α] (p : α → ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ (∑ x : α, p x = 1)
lemma pushf_nn {α β : Type*} [Fintype α] [DecidableEq β] (v : α → β) {p : α → ℝ} (hp : ∀ x, 0 ≤ p x) (y : β) : 0 ≤ pushf v p y := by
  unfold pushf; exact sge (fun x _ => by split_ifs <;> [exact hp x; exact le_rfl])
lemma pushf_sum {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (v : α → β) (p : α → ℝ) : ∑ y : β, pushf v p y = ∑ x : α, p x := by
  unfold pushf; rw [sum_comm]
  refine scr rfl (fun x _ => ?_)
  simp
lemma pushf_prob {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (v : α → β) {p : α → ℝ} (hp : IsProb p) : IsProb (pushf v p) :=
  ⟨pushf_nn v hp.1, by rw [pushf_sum, hp.2]⟩
lemma pushf_filter {α β : Type*} [Fintype α] [DecidableEq β] (v : α → β) (p : α → ℝ) (y : β) : pushf v p y = ∑ x ∈ univ.filter (fun x => v x = y), p x := by
  unfold pushf; rw [sum_filter]
lemma log_lt_sub_one_of_pos_ne_one {x : ℝ} (hx : 0 < x) (hne : x ≠ 1) : log x < x - 1 :=
  log_lt_sub_one_of_pos hx hne
lemma log_le_sub_one_of_pos' {x : ℝ} (hx : 0 < x) : log x ≤ x - 1 :=
  log_le_sub_one_of_pos hx
lemma kl_nonneg {α : Type*} [Fintype α] {p q : α → ℝ} (hp : IsProb p) (hq : IsProb q) (hac : ∀ x, p x ≠ 0 → 0 < q x) : 0 ≤ klDiv p q := by
  have hterm : ∀ x : α, p x - q x ≤ klTerm (p x) (q x) := by
    intro x; unfold klTerm
    by_cases hpx : p x = 0
    · simp only [hpx, ↓reduceIte, zero_sub]
      linarith [hq.1 x]
    · simp only [hpx, ↓reduceIte]
      have hpos : 0 < p x := lt_of_le_of_ne (hp.1 x) (Ne.symm hpx); have hqpos : 0 < q x := hac x hpx; have hlog : log (q x / p x) ≤ q x / p x - 1 := log_le_sub_one_of_pos' (dp hqpos hpos)
      have hmul : p x * log (q x / p x) ≤ p x * (q x / p x - 1) := ml hlog (llt hpos)
      have hrev : log (q x / p x) = -log (p x / q x) := by rw [log_div (ngt hqpos) (ngt hpos), log_div (ngt hpos) (ngt hqpos)]; ring
      rw [hrev] at hmul
      have hsimp : p x * (q x / p x - 1) = q x - p x := by field_simp [ngt hpos]
      linarith
  calc (0 : ℝ) = (∑ x : α, p x) - (∑ x : α, q x) := by rw [hp.2, hq.2, sub_self]
    _ = ∑ x : α, (p x - q x) := by rw [sum_sub_distrib]
    _ ≤ ∑ x : α, klTerm (p x) (q x) := sls (fun x _ => hterm x)
lemma kl_le_chiSq {α : Type*} [Fintype α] {p q : α → ℝ} (hp : IsProb p) (hq : IsProb q) (hac : ∀ x, p x ≠ 0 → 0 < q x) : klDiv p q ≤ chiSq p q := by
  have hstep : ∀ x : α, klTerm (p x) (q x) ≤ (if q x = 0 then 0 else (p x - q x) ^ 2 / q x) + (p x - q x) := by
    intro x; unfold klTerm
    by_cases hpx : p x = 0
    · simp only [hpx, ↓reduceIte, zero_sub]
      by_cases hqx : q x = 0
      · simp [hqx]
      · simp only [hqx, ↓reduceIte]
        have hqpos : 0 < q x := lt_of_le_of_ne (hq.1 x) (Ne.symm hqx)
        have h0 : (-q x) ^ 2 / q x + (-q x) = 0 := by field_simp [ngt hqpos]; ring
        linarith
    · simp only [hpx, ↓reduceIte]
      have hpos : 0 < p x := lt_of_le_of_ne (hp.1 x) (Ne.symm hpx); have hqpos : 0 < q x := hac x hpx
      have hqne : q x ≠ 0 := ngt hqpos; simp only [hqne, ↓reduceIte]; have hlog : log (p x / q x) ≤ p x / q x - 1 := log_le_sub_one_of_pos' (dp hpos hqpos)
      have hmul : p x * log (p x / q x) ≤ p x * (p x / q x - 1) := ml hlog (llt hpos)
      have hid : p x * (p x / q x - 1) = (p x - q x) ^ 2 / q x + (p x - q x) := by field_simp [hqne]; ring
      linarith
  calc klDiv p q = ∑ x : α, klTerm (p x) (q x) := rfl
    _ ≤ ∑ x : α, ((if q x = 0 then 0 else (p x - q x) ^ 2 / q x) + (p x - q x)) := sls (fun x _ => hstep x)
    _ = chiSq p q + ((∑ x : α, p x) - (∑ x : α, q x)) := by unfold chiSq; rw [sum_add_distrib, sum_sub_distrib]
    _ = chiSq p q := by rw [hp.2, hq.2, sub_self, add_zero]
lemma shEnt_le_log {α : Type*} [Fintype α] [Nonempty α] {p : α → ℝ} (hp : IsProb p) : shEnt p ≤ log (Fintype.card α : ℝ) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos (α := α)
  let u : α → ℝ := fun _ => (Fintype.card α : ℝ)⁻¹
  have hu : IsProb u := by
    refine ⟨fun _ => inv_nonneg.mpr (llt hcard_pos), ?_⟩
    simp [u, ngt hcard_pos]
  have hkl : 0 ≤ klDiv p u := kl_nonneg hp hu (fun _ _ => inv_pos.mpr hcard_pos)
  have hid : klDiv p u = log (Fintype.card α : ℝ) - shEnt p := by
    have hterm : ∀ x : α, klTerm (p x) (u x) = p x * log (Fintype.card α : ℝ) - (if p x = 0 then 0 else p x * log (1 / p x)) := by
      intro x; unfold klTerm
      by_cases hpx : p x = 0
      · simp [hpx]
      · simp only [hpx, ↓reduceIte, u]
        have hpos : 0 < p x := lt_of_le_of_ne (hp.1 x) (Ne.symm hpx); rw [div_inv_eq_mul, log_mul (ngt hpos) (ngt hcard_pos), log_div one_ne_zero (ngt hpos), log_one]; ring
    unfold klDiv shEnt; simp_rw [hterm]; rw [sum_sub_distrib, ← sum_mul, hp.2, one_mul]
  linarith
lemma fiber_log_sum_ineq {α : Type*} (s : Finset α) {p q : α → ℝ} (hp : ∀ x ∈ s, 0 ≤ p x) (hq : ∀ x ∈ s, 0 < q x) : klTerm (∑ x ∈ s, p x) (∑ x ∈ s, q x) ≤ ∑ x ∈ s, klTerm (p x) (q x) ∧ (klTerm (∑ x ∈ s, p x) (∑ x ∈ s, q x) = ∑ x ∈ s, klTerm (p x) (q x) ↔ ∀ x ∈ s, ∀ y ∈ s, p x / q x = p y / q y) := by
  set P := ∑ x ∈ s, p x; set Q := ∑ x ∈ s, q x; have hP_nonneg : 0 ≤ P := sge hp
  by_cases hP0 : P = 0
  · have hp_zero : ∀ x ∈ s, p x = 0 := fun x hx =>
      (sum_eq_zero_iff_of_nonneg hp).mp hP0 x hx
    have hkl_zero : ∑ x ∈ s, klTerm (p x) (q x) = 0 := sez (fun x hx => by simp [klTerm, hp_zero x hx])
    have hklP : klTerm P Q = 0 := by simp [klTerm, hP0]
    refine ⟨by rw [hklP, hkl_zero], ?_⟩
    constructor
    · intro _ x hx y hy
      simp [hp_zero x hx, hp_zero y hy]
    · intro _
      rw [hklP, hkl_zero]
  · have hP_pos : 0 < P := lt_of_le_of_ne hP_nonneg (Ne.symm hP0)
    have hs_ne : s.Nonempty := by
      by_contra hempty; rw [not_nonempty_iff_eq_empty] at hempty; simp [P, hempty] at hP0
    have hQ_pos : 0 < Q := sum_pos hq hs_ne; set c := P / Q; have hc_pos : 0 < c := dp hP_pos hQ_pos
    let g : α → ℝ := fun x =>
      if p x = 0 then c * q x else p x * (c * q x / p x - 1 - log (c * q x / p x))
    have hg_nonneg : ∀ x ∈ s, 0 ≤ g x := by
      intro x hx; dsimp only [g]
      by_cases hpx : p x = 0
      · simp only [hpx, ↓reduceIte]
        exact llt (mp hc_pos (hq x hx))
      · simp only [hpx, ↓reduceIte]
        have hpx_pos : 0 < p x := lt_of_le_of_ne (hp x hx) (Ne.symm hpx); have harg : 0 < c * q x / p x := dp (mp hc_pos (hq x hx)) hpx_pos; have hlog := log_le_sub_one_of_pos' harg
        exact mn (llt hpx_pos) (by linarith)
    have hg_sum : ∑ x ∈ s, g x = (∑ x ∈ s, klTerm (p x) (q x)) - klTerm P Q := by
      have hterm : ∀ x ∈ s, g x = klTerm (p x) (q x) - p x * log c + (c * q x - p x) := by
        intro x hx; dsimp only [g]; unfold klTerm
        by_cases hpx : p x = 0
        · simp [hpx]
        · simp only [hpx, ↓reduceIte]
          have hpx_pos : 0 < p x := lt_of_le_of_ne (hp x hx) (Ne.symm hpx); have hqx_pos : 0 < q x := hq x hx
          have hlog : log (c * q x / p x) = log c - log (p x / q x) := by rw [log_div (ngt (mp hc_pos hqx_pos)) (ngt hpx_pos), log_mul (ngt hc_pos) (ngt hqx_pos), log_div (ngt hpx_pos) (ngt hqx_pos)]; ring
          rw [hlog]
          have hcancel : p x * (c * q x / p x) = c * q x := by field_simp [ngt hpx_pos]
          linarith
      calc ∑ x ∈ s, g x
          = ∑ x ∈ s, (klTerm (p x) (q x) - p x * log c + (c * q x - p x)) := scr rfl hterm
        _ = (∑ x ∈ s, klTerm (p x) (q x)) - (∑ x ∈ s, p x) * log c + (c * (∑ x ∈ s, q x) - (∑ x ∈ s, p x)) := by simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum]
        _ = (∑ x ∈ s, klTerm (p x) (q x)) - klTerm P Q := by
            have hcQ : c * Q = P := div_mul_cancel₀ P (ngt hQ_pos)
            unfold klTerm; simp only [hP0, ↓reduceIte]; change (∑ x ∈ s, klTerm (p x) (q x)) - P * log c + (c * Q - P) = (∑ x ∈ s, klTerm (p x) (q x)) - P * log c; linarith
    have hineq : klTerm P Q ≤ ∑ x ∈ s, klTerm (p x) (q x) := by
      have : 0 ≤ ∑ x ∈ s, g x := sge hg_nonneg; linarith
    refine ⟨hineq, ?_⟩
    constructor
    · intro heq
      have hg0 : ∑ x ∈ s, g x = 0 := by linarith
      have hall : ∀ x ∈ s, p x / q x = c := by
        intro x hx; have hgx0 : g x = 0 := (sum_eq_zero_iff_of_nonneg hg_nonneg).mp hg0 x hx; dsimp only [g] at hgx0
        by_cases hpx : p x = 0
        · simp only [hpx, ↓reduceIte] at hgx0
          linarith [mp hc_pos (hq x hx)]
        · simp only [hpx, ↓reduceIte] at hgx0
          have hpx_pos : 0 < p x := lt_of_le_of_ne (hp x hx) (Ne.symm hpx); have hqx_pos : 0 < q x := hq x hx
          have hzero : c * q x / p x - 1 - log (c * q x / p x) = 0 := by
            rcases mul_eq_zero.mp hgx0 with h1 | h2
            · exact absurd h1 (ngt hpx_pos)
            · exact h2
          have harg_eq : c * q x / p x = 1 := by
            by_contra hne; have hlt := log_lt_sub_one_of_pos_ne_one (dp (mp hc_pos hqx_pos) hpx_pos) hne; linarith
          have hmul : c * q x = p x := by rwa [div_eq_one_iff_eq (ngt hpx_pos)] at harg_eq
          exact (div_eq_iff (ngt hqx_pos)).mpr hmul.symm
      intro x hx y hy; rw [hall x hx, hall y hy]
    · intro hconst
      obtain ⟨x0, hx0⟩ := hs_ne; set lam := p x0 / q x0
      have hlam_all : ∀ x ∈ s, p x = lam * q x := by
        intro x hx; have := hconst x hx x0 hx0; exact (div_eq_iff (ngt (hq x hx))).mp this
      have hP_lam : P = lam * Q := by
        calc P = ∑ x ∈ s, p x := rfl
          _ = ∑ x ∈ s, lam * q x := scr rfl hlam_all
          _ = lam * Q := by rw [← mul_sum]
      have hlam_eq_c : lam = c := by dsimp only [c]; rw [hP_lam, mul_div_cancel_right₀ lam (ngt hQ_pos)]
      have hg0 : ∑ x ∈ s, g x = 0 := by
        refine sez (fun x hx => ?_)
        have hpx_eq : p x = c * q x := by rw [hlam_all x hx, hlam_eq_c]
        have hpx_ne : p x ≠ 0 := by rw [hpx_eq]; exact ngt (mp hc_pos (hq x hx))
        dsimp only [g]; simp only [hpx_ne, ↓reduceIte]
        have hrat : c * q x / p x = 1 := by rw [hpx_eq, div_self (ngt (mp hc_pos (hq x hx)))]
        rw [hrat, log_one]; ring
      linarith
def theorem4B_1_dpi_equality_stmt : Prop := ∀ {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (v : α → β) (p q : α → ℝ), (∀ x, 0 ≤ p x) → (∀ x, 0 < q x) → klDiv (pushf v p) (pushf v q) ≤ klDiv p q ∧ (klDiv (pushf v p) (pushf v q) = klDiv p q ↔ ∀ x y : α, v x = v y → p x / q x = p y / q y)
theorem theorem4B_1_dpi_equality : theorem4B_1_dpi_equality_stmt := by
  intro α β _ _ _ v p q hp hq
  have hpart : klDiv p q = ∑ r : β, ∑ x ∈ univ.filter (fun x => v x = r), klTerm (p x) (q x) := by
    unfold klDiv; rw [← sum_fiberwise_of_maps_to (g := v) (t := univ)
      (fun _ _ => mem_univ _)]
  have hpush : klDiv (pushf v p) (pushf v q) = ∑ r : β, klTerm (∑ x ∈ univ.filter (fun x => v x = r), p x)
                      (∑ x ∈ univ.filter (fun x => v x = r), q x) := by
    unfold klDiv
    refine scr rfl (fun r _ => ?_)
    rw [pushf_filter, pushf_filter]
  have hfib : ∀ r : β, klTerm (∑ x ∈ univ.filter (fun x => v x = r), p x)
             (∑ x ∈ univ.filter (fun x => v x = r), q x) ≤
      ∑ x ∈ univ.filter (fun x => v x = r), klTerm (p x) (q x) :=
    fun r => (fiber_log_sum_ineq _ (fun x _ => hp x) (fun x _ => hq x)).1
  have hineq : klDiv (pushf v p) (pushf v q) ≤ klDiv p q := by
    rw [hpush, hpart]; exact sls (fun r _ => hfib r)
  refine ⟨hineq, ?_⟩
  constructor
  · intro heq x y hv
    rw [hpush, hpart] at heq
    have hdiff0 : ∑ r : β, ((∑ x ∈ univ.filter (fun x => v x = r), klTerm (p x) (q x)) - klTerm (∑ x ∈ univ.filter (fun x => v x = r), p x)
                 (∑ x ∈ univ.filter (fun x => v x = r), q x)) = 0 := by
      rw [sum_sub_distrib, heq, sub_self]
    have hr0 := (sum_eq_zero_iff_of_nonneg (fun r _ => sub_nonneg.mpr (hfib r))).mp
      hdiff0 (v x) (mem_univ _)
    have hfeq : klTerm (∑ z ∈ univ.filter (fun z => v z = v x), p z)
                       (∑ z ∈ univ.filter (fun z => v z = v x), q z) =
                ∑ z ∈ univ.filter (fun z => v z = v x), klTerm (p z) (q z) := by
      linarith
    have hiff := (fiber_log_sum_ineq (univ.filter (fun z => v z = v x))
      (fun z _ => hp z) (fun z _ => hq z)).2
    exact hiff.mp hfeq x (mem_filter.mpr ⟨mem_univ _, rfl⟩)
      y (mem_filter.mpr ⟨mem_univ _, hv.symm⟩)
  · intro hconst
    rw [hpush, hpart]
    refine scr rfl (fun r _ => ?_)
    have hiff := (fiber_log_sum_ineq (univ.filter (fun z => v z = r))
      (fun z _ => hp z) (fun z _ => hq z)).2
    refine hiff.mpr (fun x hx y hy => ?_)
    exact hconst x y ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
lemma two_sq_le_neg_log_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) : 2 * t ^ 2 ≤ -log (1 - t) := by
  let g : ℝ → ℝ := fun x => -log (1 - x) - 2 * x ^ 2
  have hdg : ∀ x ∈ Set.Icc (0 : ℝ) t, HasDerivAt g (1 / (1 - x) - 4 * x) x := by
    intro x ⟨hx0, hxt⟩
    have h1x : 0 < 1 - x := by linarith
    have hsub : HasDerivAt (fun y => 1 - y) (-1) x := by simpa using (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)
    have hlog := (hsub.log (ngt h1x)).neg
    have hsq : HasDerivAt (fun y => 2 * y ^ 2) (4 * x) x := by convert ((hasDerivAt_id' x).pow 2).const_mul (2 : ℝ) using 1; ring
    convert hlog.sub hsq using 1; field_simp [ngt h1x]
  have hmono : MonotoneOn g (Set.Icc (0 : ℝ) t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · exact fun x hx => (hdg x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hdg x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Set.Icc (0 : ℝ) t := interior_subset hx; rw [(hdg x hx').deriv]
      have h1x : 0 < 1 - x := by linarith [hx'.2]
      have hnum : 1 / (1 - x) - 4 * x = (1 - 2 * x) ^ 2 / (1 - x) := by field_simp [ngt h1x]; ring
      rw [hnum]; exact dn (sqn _) (llt h1x)
  have hge := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0; dsimp only [g] at hge; simp only [sub_zero, log_one, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hge; linarith
lemma pinsker_binary {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 < b) (hb1 : b < 1) : 2 * (a - b) ^ 2 ≤ klBer a b := by
  have h1b : 0 < 1 - b := by linarith
  by_cases ha_eq0 : a = 0
  · subst ha_eq0
    have hkl : klBer 0 b = -log (1 - b) := by unfold klBer klTerm; simp only [↓reduceIte, sub_zero, one_ne_zero, one_mul, zero_add]; rw [log_div one_ne_zero (ngt h1b), log_one, zero_sub]
    rw [hkl]; simpa using two_sq_le_neg_log_one_sub (llt hb0) hb1
  · by_cases ha_eq1 : a = 1
    · subst ha_eq1
      have hkl : klBer 1 b = -log b := by unfold klBer klTerm; simp only [one_ne_zero, ↓reduceIte, one_mul, sub_self, add_zero]; rw [log_div one_ne_zero (ngt hb0), log_one, zero_sub]
      rw [hkl]; have h := two_sq_le_neg_log_one_sub (t := 1 - b) (llt h1b) (by linarith)
      have hsub : 1 - (1 - b) = b := by ring
      rw [hsub] at h; exact h
    · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha_eq0)
      have ha_lt1 : a < 1 := lt_of_le_of_ne ha1 ha_eq1; let f : ℝ → ℝ := fun t => klBer t b - 2 * (t - b) ^ 2
      let df : ℝ → ℝ := fun t => log (t / b) - log ((1 - t) / (1 - b)) - 4 * (t - b)
      have hderiv_f : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (df t) t := by
        intro t ⟨ht0, ht1⟩
        have h1t : 0 < 1 - t := by linarith
        have heq_nhds : f =ᶠ[nhds t]
            fun x => x * log (x / b) + (1 - x) * log ((1 - x) / (1 - b)) - 2 * (x - b) ^ 2 := by
          filter_upwards [Ioo_mem_nhds ht0 ht1] with x ⟨hx0, hx1⟩; dsimp only [f, klBer, klTerm]; have hx_ne : x ≠ 0 := ngt hx0
          have h1x_ne : 1 - x ≠ 0 := by linarith
          simp [hx_ne, h1x_ne]
        refine HasDerivAt.congr_of_eventuallyEq ?_ heq_nhds
        have hd1 : HasDerivAt (fun x => x * log (x / b)) (log (t / b) + 1) t := by
          have hdiv : HasDerivAt (fun x => x / b) (1 / b) t := (hasDerivAt_id' t).div_const b
          have hlog : HasDerivAt (fun x => log (x / b)) ((1 / b) / (t / b)) t := hdiv.log (ngt (dp ht0 hb0))
          have hmul := (hasDerivAt_id' t).mul hlog; convert hmul using 1; field_simp [ngt ht0, ngt hb0]
        have hd2 : HasDerivAt (fun x => (1 - x) * log ((1 - x) / (1 - b)))
            (-log ((1 - t) / (1 - b)) - 1) t := by
          have hsub : HasDerivAt (fun x => 1 - x) (-1) t := by simpa using (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)
          have hdiv : HasDerivAt (fun x => (1 - x) / (1 - b)) (-1 / (1 - b)) t := hsub.div_const (1 - b)
          have hlog : HasDerivAt (fun x => log ((1 - x) / (1 - b)))
              ((-1 / (1 - b)) / ((1 - t) / (1 - b))) t :=
            hdiv.log (ngt (dp h1t h1b))
          have hmul := hsub.mul hlog; convert hmul using 1; field_simp [ngt h1t, ngt h1b]; ring
        have hd3 : HasDerivAt (fun x => 2 * (x - b) ^ 2) (4 * (t - b)) t := by
          have hsub : HasDerivAt (fun x => x - b) 1 t := (hasDerivAt_id' t).sub_const b
          have hpow : HasDerivAt (fun x => (x - b) ^ 2) (2 * (t - b) ^ 1 * 1) t := hsub.pow 2
          convert hpow.const_mul 2 using 1; ring
        convert (hd1.add hd2).sub hd3 using 1; dsimp only [df]; ring
      have hderiv_df : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt df (1 / t + 1 / (1 - t) - 4) t := by
        intro t ⟨ht0, ht1⟩
        have h1t : 0 < 1 - t := by linarith
        have hd1 : HasDerivAt (fun x => log (x / b)) (1 / t) t := by
          have h := ((hasDerivAt_id' t).div_const b).log (ngt (dp ht0 hb0)); convert h using 1; field_simp [ngt ht0, ngt hb0]
        have hd2 : HasDerivAt (fun x => log ((1 - x) / (1 - b))) (-1 / (1 - t)) t := by
          have hsub : HasDerivAt (fun x => 1 - x) (-1) t := by simpa using (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)
          have h := (hsub.div_const (1 - b)).log (ngt (dp h1t h1b)); convert h using 1; field_simp [ngt h1t, ngt h1b]
        have hd3 : HasDerivAt (fun x => 4 * (x - b)) 4 t := by
          have hsub : HasDerivAt (fun x => x - b) 1 t := (hasDerivAt_id' t).sub_const b
          convert hsub.const_mul 4 using 1; ring
        convert (hd1.sub hd2).sub hd3 using 1; ring
      have hdf_mono : MonotoneOn df (Set.Ioo (0 : ℝ) 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
        · exact fun t ht => (hderiv_df t ht).continuousAt.continuousWithinAt
        · exact fun t ht => (hderiv_df t (interior_subset ht)).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := interior_subset ht; rw [(hderiv_df t ht').deriv]; have ht0 : 0 < t := ht'.1
          have h1t : 0 < 1 - t := by linarith [ht'.2]
          have hpos : 0 ≤ (1 - 2 * t) ^ 2 / (t * (1 - t)) := dn (sqn _) (mn (llt ht0) (llt h1t))
          have hid : 1 / t + 1 / (1 - t) - 4 = (1 - 2 * t) ^ 2 / (t * (1 - t)) := by field_simp [ngt ht0, ngt h1t]; ring
          linarith
      have hdf_b : df b = 0 := by dsimp only [df]; rw [div_self (ngt hb0), div_self (ngt h1b), log_one]; ring
      have hfb : f b = 0 := by dsimp only [f, klBer, klTerm]; simp [ngt hb0, ngt h1b]
      suffices h : 0 ≤ f a by dsimp only [f] at h; linarith
      rcases le_total a b with hab | hba
      · have hanti : AntitoneOn f (Set.Icc a b) := by
          apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
          · exact fun t ht => (hderiv_f t ⟨lt_of_lt_of_le ha_pos ht.1, lt_of_le_of_lt ht.2 hb1⟩).continuousAt.continuousWithinAt
          · exact fun t ht => (hderiv_f t ⟨lt_of_lt_of_le ha_pos (interior_subset ht).1, lt_of_le_of_lt (interior_subset ht).2 hb1⟩).differentiableAt.differentiableWithinAt
          · intro t ht
            have ht' : t ∈ Set.Icc a b := interior_subset ht; have htoo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le ha_pos ht'.1, lt_of_le_of_lt ht'.2 hb1⟩
            rw [(hderiv_f t htoo).deriv]; have := hdf_mono htoo ⟨hb0, hb1⟩ ht'.2; linarith
        have := hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab; linarith
      · have hmono : MonotoneOn f (Set.Icc b a) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc b a)
          · exact fun t ht => (hderiv_f t ⟨lt_of_lt_of_le hb0 ht.1, lt_of_le_of_lt ht.2 ha_lt1⟩).continuousAt.continuousWithinAt
          · exact fun t ht => (hderiv_f t ⟨lt_of_lt_of_le hb0 (interior_subset ht).1, lt_of_le_of_lt (interior_subset ht).2 ha_lt1⟩).differentiableAt.differentiableWithinAt
          · intro t ht
            have ht' : t ∈ Set.Icc b a := interior_subset ht; have htoo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hb0 ht'.1, lt_of_le_of_lt ht'.2 ha_lt1⟩
            rw [(hderiv_f t htoo).deriv]; have := hdf_mono ⟨hb0, hb1⟩ htoo ht'.1; linarith
        have := hmono ⟨le_rfl, hba⟩ ⟨hba, le_rfl⟩ hba; linarith
lemma tvDist_eq_sum_pos {α : Type*} [Fintype α] {p q : α → ℝ} (hp : IsProb p) (hq : IsProb q) : tvDist p q = ∑ x : α, if q x ≤ p x then p x - q x else 0 := by
  have hsum_pos : ∑ x : α, |p x - q x| = (∑ x : α, if q x ≤ p x then p x - q x else 0) + (∑ x : α, if ¬ (q x ≤ p x) then q x - p x else 0) := by
    rw [← sum_add_distrib]
    refine scr rfl (fun x _ => ?_)
    by_cases h : q x ≤ p x
    · simp [h, abs_of_nonneg (sub_nonneg.mpr h)]
    · simp [h, abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]
  have hzero : (∑ x : α, if q x ≤ p x then p x - q x else 0) - (∑ x : α, if ¬ (q x ≤ p x) then q x - p x else 0) = 0 := by
    rw [← sum_sub_distrib]
    have : ∀ x : α, (if q x ≤ p x then p x - q x else 0) - (if ¬ (q x ≤ p x) then q x - p x else 0) = p x - q x := by intro x; by_cases h : q x ≤ p x <;> simp [h]
    simp_rw [this]; rw [sum_sub_distrib, hp.2, hq.2, sub_self]
  unfold tvDist; linarith
lemma pinsker_general {α : Type*} [Fintype α] {p q : α → ℝ} (hp : IsProb p) (hq : IsProb q) (hqpos : ∀ x, 0 < q x) : 2 * (tvDist p q) ^ 2 ≤ klDiv p q := by
  let v : α → Bool := fun x => decide (q x ≤ p x)
  set a := pushf v p true; set b := pushf v q true; have ha0 : 0 ≤ a := pushf_nn v hp.1 true
  have ha1 : a ≤ 1 := by
    have h := (pushf_prob v hp).2; rw [sum_bool] at h; linarith [pushf_nn v hp.1 false]
  have hb0 : 0 ≤ b := pushf_nn v hq.1 true
  have hb1 : b ≤ 1 := by
    have h := (pushf_prob v hq).2; rw [sum_bool] at h; linarith [pushf_nn v hq.1 false]
  have htv : tvDist p q = a - b := by
    rw [tvDist_eq_sum_pos hp hq]; dsimp only [a, b, pushf, v]; rw [← sum_sub_distrib]; exact scr rfl (fun x _ => by by_cases h : q x ≤ p x <;> simp [h])
  by_cases htv0 : tvDist p q = 0
  · rw [htv0]; linarith [kl_nonneg hp hq (fun x _ => hqpos x)]
  · have hb_pos : 0 < b := by
      by_contra hbn; have hb_eq : b = 0 := le_antisymm (not_lt.mp hbn) hb0
      have hterm0 : ∀ x : α, (if v x = true then q x else 0) = 0 := fun x =>
        (sum_eq_zero_iff_of_nonneg (fun z _ => by split_ifs <;> [exact llt (hqpos z); exact le_rfl])).mp
          hb_eq x (mem_univ _)
      have ha_eq : a = 0 := sez (fun x _ => by
        have hx := hterm0 x
        by_cases hvx : v x = true
        · simp [hvx] at hx; linarith [hqpos x]
        · simp [hvx])
      exact htv0 (by linarith)
    have hb_lt1 : b < 1 := by
      by_contra hbn; have hb_eq : b = 1 := le_antisymm hb1 (not_lt.mp hbn); have hpf := (pushf_prob v hq).2; rw [sum_bool] at hpf
      have hbf0 : pushf v q false = 0 := by linarith
      have hterm0 : ∀ x : α, (if v x = false then q x else 0) = 0 := fun x =>
        (sum_eq_zero_iff_of_nonneg (fun z _ => by split_ifs <;> [exact llt (hqpos z); exact le_rfl])).mp
          hbf0 x (mem_univ _)
      have haf0 : pushf v p false = 0 := sez (fun x _ => by
        have hx := hterm0 x
        by_cases hvx : v x = false
        · simp [hvx] at hx; linarith [hqpos x]
        · simp [hvx])
      have hapf := (pushf_prob v hp).2; rw [sum_bool] at hapf; exact htv0 (by linarith)
    have hbin : 2 * (a - b) ^ 2 ≤ klBer a b := pinsker_binary ha0 ha1 hb_pos hb_lt1
    have hkl_push : klBer a b = klDiv (pushf v p) (pushf v q) := by
      unfold klBer klDiv; rw [sum_bool]; have hapf := (pushf_prob v hp).2; rw [sum_bool] at hapf
      have hqpf := (pushf_prob v hq).2; rw [sum_bool] at hqpf; rw [show pushf v p false = 1 - a by linarith, show pushf v q false = 1 - b by linarith]
    have hdpi := (theorem4B_1_dpi_equality v p q hp.1 hqpos).1; rw [htv]; linarith
lemma tv_expectation_bound {α : Type*} [Fintype α] {p q f : α → ℝ} {B : ℝ} (hp : IsProb p) (hq : IsProb q) (hf0 : ∀ x, 0 ≤ f x) (hfB : ∀ x, f x ≤ B) : ∑ x : α, (p x - q x) * f x ≤ B * tvDist p q := by
  have hstep : ∀ x : α, (p x - q x) * f x ≤ B * (if q x ≤ p x then p x - q x else 0) := by
    intro x; by_cases h : q x ≤ p x
    · simp only [h, ↓reduceIte]
      linarith [ml (hfB x) (sub_nonneg.mpr h)]
    · simp only [h, ↓reduceIte, mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hf0 x)
  calc ∑ x : α, (p x - q x) * f x
      ≤ ∑ x : α, B * (if q x ≤ p x then p x - q x else 0) := sls (fun x _ => hstep x)
    _ = B * tvDist p q := by rw [← mul_sum, tvDist_eq_sum_pos hp hq]
def theorem4B_2_binary_support_stmt : Prop := ∀ {α : Type*} [Fintype α] [DecidableEq α] (s_pos s_neg : α), s_pos ≠ s_neg → ∀ (p q : α → ℝ) (v : α → ℝ), IsProb p → IsProb q → (∀ x, x ≠ s_pos → x ≠ s_neg → p x = 0 ∧ q x = 0) → (∑ x : α, (p x - q x) * v x = (v s_pos - v s_neg) * (p s_pos - q s_pos)) ∧ (|∑ x : α, (p x - q x) * v x| = |v s_pos - v s_neg| * tvDist p q) ∧ (v s_pos ≠ v s_neg → klTerm (p s_pos) (q s_pos) + klTerm (p s_neg) (q s_neg) = klDiv p q)
theorem theorem4B_2_binary_support : theorem4B_2_binary_support_stmt := by
  intro α _ _ s_pos s_neg hne p q v hp hq hsupp
  have hsum_pair : ∀ f : α → ℝ, (∀ x, x ≠ s_pos → x ≠ s_neg → f x = 0) → ∑ x : α, f x = f s_pos + f s_neg := by
    intro f hf; have hsub : ({s_pos, s_neg} : Finset α) ⊆ univ := subset_univ _; rw [← sum_subset hsub]
    · rw [sum_pair hne]
    · intro x _ hx
      simp only [mem_insert, mem_singleton, not_or] at hx; exact hf x hx.1 hx.2
  have hp_sum : p s_pos + p s_neg = 1 := by rw [← hsum_pair p (fun x h1 h2 => (hsupp x h1 h2).1), hp.2]
  have hq_sum : q s_pos + q s_neg = 1 := by rw [← hsum_pair q (fun x h1 h2 => (hsupp x h1 h2).2), hq.2]
  have hinner : ∑ x : α, (p x - q x) * v x = (v s_pos - v s_neg) * (p s_pos - q s_pos) := by
    rw [hsum_pair (fun x => (p x - q x) * v x) (fun x h1 h2 => by simp [(hsupp x h1 h2).1, (hsupp x h1 h2).2])]
    have hp_neg : p s_neg = 1 - p s_pos := by linarith
    have hq_neg : q s_neg = 1 - q s_pos := by linarith
    rw [hp_neg, hq_neg]; ring
  have htv : tvDist p q = |p s_pos - q s_pos| := by
    unfold tvDist; rw [hsum_pair (fun x => |p x - q x|) (fun x h1 h2 => by simp [(hsupp x h1 h2).1, (hsupp x h1 h2).2])]
    have hneg : p s_neg - q s_neg = -(p s_pos - q s_pos) := by linarith
    rw [hneg, abs_neg]; ring
  refine ⟨hinner, ?_, ?_⟩
  · rw [hinner, htv, abs_mul]
  · intro _
    unfold klDiv; rw [hsum_pair (fun x => klTerm (p x) (q x)) (fun x h1 h2 => by simp [klTerm, (hsupp x h1 h2).1])]
end InfoTheory
/-! ## Section 2: Lemma 1 — Exact Binary KL Bounds -/
section Lemma1
def lemma1_1_bernoulli_kl_sandwich_stmt : Prop := ∀ μ : ℝ, |μ| < 1 → μ ^ 2 / 2 ≤ klBer ((1 + μ) / 2) (1 / 2) ∧ klBer ((1 + μ) / 2) (1 / 2) ≤ μ ^ 2
theorem lemma1_1_bernoulli_kl_sandwich : lemma1_1_bernoulli_kl_sandwich_stmt := by
  intro μ hμ; have hμ1 : -1 < μ ∧ μ < 1 := abs_lt.mp hμ
  constructor
  · have hpin := pinsker_binary (a := (1 + μ) / 2) (b := 1 / 2)
      (by linarith) (by linarith) (by norm_num) (by norm_num)
    have hsq : 2 * ((1 + μ) / 2 - 1 / 2) ^ 2 = μ ^ 2 / 2 := by ring
    linarith
  · let p : Bool → ℝ := fun b => if b then (1 + μ) / 2 else (1 - μ) / 2
    let q : Bool → ℝ := fun _ => 1 / 2
    have hp : IsProb p := ⟨fun b => by cases b <;> dsimp [p] <;> linarith, by rw [sum_bool]; dsimp [p]; ring⟩
    have hq : IsProb q := ⟨fun _ => by norm_num, by rw [sum_bool]; dsimp [q]; norm_num⟩
    have hle := kl_le_chiSq hp hq (fun _ _ => by norm_num)
    have hkl : klDiv p q = klBer ((1 + μ) / 2) (1 / 2) := by
      unfold klDiv klBer; rw [sum_bool]
      have h1m : 1 - (1 + μ) / 2 = (1 - μ) / 2 := by ring
      have h1h : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      dsimp only [p, q]; simp only [↓reduceIte, Bool.false_eq_true, h1m, h1h]
    have hchi : chiSq p q = μ ^ 2 := by unfold chiSq; rw [sum_bool]; dsimp only [p, q]; norm_num; ring
    linarith
def lemma1_2_reverse_bernoulli_kl_stmt : Prop := (∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 2 → klBer (1 / 2) ((1 + ε) / 2) = -(1 / 2 : ℝ) * log (1 - ε ^ 2) ∧ klBer (1 / 2) ((1 + ε) / 2) ≤ (2 / 3 : ℝ) * ε ^ 2) ∧ (∀ Δ : ℝ, 0 ≤ Δ → Δ ≤ 1 / 4 → klBer (1 / 2) (1 / 2 + Δ) = -(1 / 2 : ℝ) * log (1 - 4 * Δ ^ 2) ∧ klBer (1 / 2) (1 / 2 + Δ) ≤ (8 / 3 : ℝ) * Δ ^ 2)
theorem lemma1_2_reverse_bernoulli_kl : lemma1_2_reverse_bernoulli_kl_stmt := by
  have hpart1 : ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 2 → klBer (1 / 2) ((1 + ε) / 2) = -(1 / 2 : ℝ) * log (1 - ε ^ 2) ∧ klBer (1 / 2) ((1 + ε) / 2) ≤ (2 / 3 : ℝ) * ε ^ 2 := by
    intro ε hε0 hε1
    have h1p : 0 < 1 + ε := by linarith
    have h1m : 0 < 1 - ε := by linarith
    have hkl_eq : klBer (1 / 2) ((1 + ε) / 2) = -(1 / 2 : ℝ) * log (1 - ε ^ 2) := by
      unfold klBer klTerm
      have hne : (1 / 2 : ℝ) ≠ 0 := by norm_num
      have h1half : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      have h1m_eq : 1 - (1 + ε) / 2 = (1 - ε) / 2 := by ring
      rw [h1half, h1m_eq]; simp only [hne, ↓reduceIte]
      have hd1 : (1 / 2 : ℝ) / ((1 + ε) / 2) = (1 + ε)⁻¹ := by field_simp
      have hd2 : (1 / 2 : ℝ) / ((1 - ε) / 2) = (1 - ε)⁻¹ := by field_simp
      rw [hd1, hd2, log_inv, log_inv]
      have hprod : (1 + ε) * (1 - ε) = 1 - ε ^ 2 := by ring
      rw [← hprod, log_mul (ngt h1p) (ngt h1m)]; ring
    refine ⟨hkl_eq, ?_⟩
    rw [hkl_eq]; let ψ : ℝ → ℝ := fun t => (2 / 3 : ℝ) * t ^ 2 + (1 / 2 : ℝ) * log (1 - t ^ 2)
    have hderiv_ψ : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt ψ (t * (4 / 3 - 1 / (1 - t ^ 2))) t := by
      intro t ⟨ht0, ht1⟩
      have hpos : 0 < 1 - t ^ 2 := by nlinarith only [ht0, ht1]
      have hd1 : HasDerivAt (fun x => (2 / 3 : ℝ) * x ^ 2) ((4 / 3 : ℝ) * t) t := by convert ((hasDerivAt_id' t).pow 2).const_mul (2 / 3 : ℝ) using 1; ring
      have hd2 : HasDerivAt (fun x => (1 / 2 : ℝ) * log (1 - x ^ 2))
          (-(t / (1 - t ^ 2))) t := by
        have hsub : HasDerivAt (fun x => 1 - x ^ 2) (-(2 * t)) t := by convert (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).pow 2) using 1; ring
        have hlog := hsub.log (ngt hpos); convert hlog.const_mul (1 / 2 : ℝ) using 1; field_simp [ngt hpos]
      convert hd1.add hd2 using 1; field_simp [ngt hpos]; ring
    have hmono : MonotoneOn ψ (Set.Icc (0 : ℝ) (1 / 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      · exact fun t ht => (hderiv_ψ t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hderiv_ψ t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' : t ∈ Set.Icc (0 : ℝ) (1 / 2) := interior_subset ht; rw [(hderiv_ψ t ht').deriv]
        have hden : 3 / 4 ≤ 1 - t ^ 2 := by nlinarith only [ht'.1, ht'.2]
        have hpos : 0 < 1 - t ^ 2 := by linarith
        have hinv : 1 / (1 - t ^ 2) ≤ 4 / 3 := by
          rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 3)]; linarith
        exact mn ht'.1 (by linarith)
    have hge := hmono ⟨le_rfl, by norm_num⟩ ⟨hε0, hε1⟩ hε0; dsimp only [ψ] at hge; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero, log_one, add_zero] at hge; linarith
  refine ⟨hpart1, ?_⟩
  intro Δ hΔ0 hΔ1; have h := hpart1 (2 * Δ) (by linarith) (by linarith)
  have heq : (1 + 2 * Δ) / 2 = 1 / 2 + Δ := by ring
  have hsq : (2 * Δ) ^ 2 = 4 * Δ ^ 2 := by ring
  rw [heq, hsq] at h; exact ⟨h.1, by linarith [h.2]⟩
def lemma1_3_bsc_kl_lower_stmt : Prop := ∀ p : ℝ, 0 < p → p < 1 / 2 → klBer (1 - p) p = (1 - 2 * p) * log ((1 - p) / p) ∧ 2 * (1 - 2 * p) ^ 2 ≤ klBer (1 - p) p
theorem lemma1_3_bsc_kl_lower : lemma1_3_bsc_kl_lower_stmt := by
  intro p hp0 hp1
  have h1p : 0 < 1 - p := by linarith
  have hkl_eq : klBer (1 - p) p = (1 - 2 * p) * log ((1 - p) / p) := by
    unfold klBer klTerm
    have hsub : 1 - (1 - p) = p := by ring
    rw [hsub]; simp only [ngt h1p, ngt hp0, ↓reduceIte]
    have hinv : log (p / (1 - p)) = -log ((1 - p) / p) := by rw [log_div (ngt hp0) (ngt h1p), log_div (ngt h1p) (ngt hp0)]; ring
    rw [hinv]; ring
  refine ⟨hkl_eq, ?_⟩
  rw [hkl_eq]; set u := 1 - 2 * p
  have hu0 : 0 < u := by linarith
  have hu1 : u < 1 := by linarith
  have hrat : (1 - p) / p = (1 + u) / (1 - u) := by dsimp only [u]; field_simp [ngt hp0]; ring
  rw [hrat]; let φ : ℝ → ℝ := fun t => log (1 + t) - log (1 - t) - 2 * t
  have hderiv_φ : ∀ t ∈ Set.Icc (0 : ℝ) u, HasDerivAt φ (2 * t ^ 2 / (1 - t ^ 2)) t := by
    intro t ⟨ht0, htu⟩
    have htp : 0 < 1 + t := by linarith
    have htm : 0 < 1 - t := by linarith
    have hd1 : HasDerivAt (fun x => log (1 + x)) (1 / (1 + t)) t := by
      have h : HasDerivAt (fun x => 1 + x) 1 t := by simpa using (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)
      exact h.log (ngt htp)
    have hd2 : HasDerivAt (fun x => log (1 - x)) (-1 / (1 - t)) t := by
      have h : HasDerivAt (fun x => 1 - x) (-1) t := by simpa using (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)
      exact h.log (ngt htm)
    have hd3 : HasDerivAt (fun x => 2 * x) 2 t := by simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
    convert (hd1.sub hd2).sub hd3 using 1
    have hprod : 1 - t ^ 2 = (1 + t) * (1 - t) := by ring
    rw [hprod]; field_simp [ngt htp, ngt htm]; ring
  have hmono : MonotoneOn φ (Set.Icc (0 : ℝ) u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
    · exact fun t ht => (hderiv_φ t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv_φ t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Set.Icc (0 : ℝ) u := interior_subset ht; rw [(hderiv_φ t ht').deriv]; exact dn (by positivity) (by nlinarith only [ht'.1, ht'.2, hu1])
  have hge := hmono ⟨le_rfl, llt hu0⟩ ⟨llt hu0, le_rfl⟩ (llt hu0); dsimp only [φ] at hge; simp only [add_zero, log_one, sub_zero, sub_self, mul_zero] at hge
  have hlog_div : log ((1 + u) / (1 - u)) = log (1 + u) - log (1 - u) := log_div (by linarith) (by linarith); rw [hlog_div]
  have hmul : u * (2 * u) ≤ u * (log (1 + u) - log (1 - u)) := ml (by linarith) (llt hu0); linarith
lemma two_thirds_le_log_two : (2 / 3 : ℝ) ≤ log 2 := by
  have h := lemma1_3_bsc_kl_lower (1 / 3) (by norm_num) (by norm_num)
  have h1 : (1 - (1 / 3 : ℝ)) / (1 / 3) = 2 := by norm_num
  have h2 : (1 : ℝ) - 2 * (1 / 3) = 1 / 3 := by norm_num
  rw [h.1, h1, h2] at h; linarith [h.2]
end Lemma1
/-! ## Section 3: Lemmas 2 & 3 — Walsh–Fourier Level-1 Inequality & m-Valued Probe Bottleneck -/
section WalshFourier
abbrev Cube (d : ℕ) := Fin d → Bool
def rad (b : Bool) : ℝ := if b then 1 else -1
lemma rad_sq (b : Bool) : rad b ^ 2 = 1 := by cases b <;> simp [rad]
lemma rad_abs (b : Bool) : |rad b| = 1 := by cases b <;> simp [rad]
lemma rad_sum_bool : ∑ b : Bool, rad b = 0 := by simp [rad]
noncomputable def uWt (d : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ d
lemma uWt_pos (d : ℕ) : 0 < uWt d := by unfold uWt; positivity
lemma card_cube (d : ℕ) : Fintype.card (Cube d) = 2 ^ d := by simp [Cube]
lemma uWt_pow (d : ℕ) : uWt d * (2 : ℝ) ^ d = 1 := by unfold uWt; rw [← mul_pow]; norm_num
noncomputable def p0Cube (d : ℕ) : Cube d → ℝ := fun _ => uWt d
lemma p0_prob (d : ℕ) : IsProb (p0Cube d) := by
  refine ⟨fun _ => llt (uWt_pos d), ?_⟩
  simp [p0Cube, uWt_pow, mul_comm]
noncomputable def pTilt (d : ℕ) (ε : ℝ) (j : Fin d) (x : Cube d) : ℝ := uWt d * (1 + ε * rad (x j))
noncomputable def walsh1 {d : ℕ} (f : Cube d → ℝ) (j : Fin d) : ℝ := uWt d * ∑ x : Cube d, f x * rad (x j)
lemma sum_rad_eq_zero {d : ℕ} (j : Fin d) : ∑ x : Cube d, rad (x j) = 0 := by
  let e : Cube d ≃ Bool × (∀ i : {i : Fin d // i ≠ j}, Bool) := Equiv.piSplitAt j (fun _ => Bool)
  rw [← Equiv.sum_comp e.symm]; rw [sum_prod_type]; have h : ∀ b : Bool, ∀ r : (∀ i : {i : Fin d // i ≠ j}, Bool), rad (e.symm (b, r) j) = rad b := fun b r => by simp [e]
  simp_rw [h, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, rad_sum_bool, mul_zero]
lemma sum_rad_mul_eq_zero {d : ℕ} {i j : Fin d} (hij : i ≠ j) : ∑ x : Cube d, rad (x i) * rad (x j) = 0 := by
  let e : Cube d ≃ Bool × (∀ k : {k : Fin d // k ≠ j}, Bool) := Equiv.piSplitAt j (fun _ => Bool)
  rw [← Equiv.sum_comp e.symm]; rw [Fintype.sum_prod_type_right]
  refine sez (fun r _ => ?_)
  have h : ∀ b : Bool, rad (e.symm (b, r) i) * rad (e.symm (b, r) j) = rad (r ⟨i, hij⟩) * rad b := fun b => by simp [e, hij]
  simp_rw [h, ← mul_sum, rad_sum_bool, mul_zero]
lemma sum_rad_triple_eq_zero {d : ℕ} {l i j : Fin d} (hij : i ≠ j) : ∑ x : Cube d, rad (x l) * (rad (x i) * rad (x j)) = 0 := by
  by_cases hli : l = i
  · subst hli
    have hsimp : ∀ x : Cube d, rad (x l) * (rad (x l) * rad (x j)) = rad (x j) := fun x => by rw [← mul_assoc, ← sq, rad_sq, one_mul]
    simp_rw [hsimp]; exact sum_rad_eq_zero j
  · by_cases hlj : l = j
    · subst hlj
      have hsimp : ∀ x : Cube d, rad (x l) * (rad (x i) * rad (x l)) = rad (x i) := fun x => by rw [mul_comm (rad (x i)) (rad (x l)), ← mul_assoc, ← sq, rad_sq, one_mul]
      simp_rw [hsimp]; exact sum_rad_eq_zero i
    · let e : Cube d ≃ Bool × (∀ k : {k : Fin d // k ≠ j}, Bool) := Equiv.piSplitAt j (fun _ => Bool)
      rw [← Equiv.sum_comp e.symm]; rw [Fintype.sum_prod_type_right]
      refine sez (fun r _ => ?_)
      have h : ∀ b : Bool, rad (e.symm (b, r) l) * (rad (e.symm (b, r) i) * rad (e.symm (b, r) j)) = (rad (r ⟨l, hlj⟩) * rad (r ⟨i, hij⟩)) * rad b := fun b => by simp [e, hlj, hij, mul_assoc]
      simp_rw [h, ← mul_sum, rad_sum_bool, mul_zero]
lemma cube_parseval {d : ℕ} (u : Fin d → ℝ) : uWt d * ∑ x : Cube d, (∑ j : Fin d, u j * rad (x j)) ^ 2 = ∑ j : Fin d, u j ^ 2 := by
  have hexp : ∀ x : Cube d, (∑ j : Fin d, u j * rad (x j)) ^ 2 = ∑ i : Fin d, ∑ j : Fin d, (u i * u j) * (rad (x i) * rad (x j)) := by
    intro x; rw [sq, sum_mul]
    refine scr rfl (fun i _ => ?_)
    rw [mul_sum]
    refine scr rfl (fun j _ => by ring)
  simp_rw [hexp]; rw [sum_comm]
  have hswap : ∑ i : Fin d, ∑ x : Cube d, ∑ j : Fin d, (u i * u j) * (rad (x i) * rad (x j)) = ∑ i : Fin d, ∑ j : Fin d, (u i * u j) * ∑ x : Cube d, rad (x i) * rad (x j) := by
    refine scr rfl (fun i _ => ?_)
    rw [sum_comm]
    refine scr rfl (fun j _ => by rw [← mul_sum])
  rw [hswap, mul_sum]
  refine scr rfl (fun i _ => ?_)
  rw [sum_eq_single i]
  · have hsq : ∀ x : Cube d, rad (x i) * rad (x i) = 1 := fun x => by
      simpa [sq] using rad_sq (x i)
    simp_rw [hsq, sum_const, card_univ, card_cube, nsmul_eq_mul, mul_one]; push_cast
    calc uWt d * (u i * u i * (2 : ℝ) ^ d)
        = (uWt d * (2 : ℝ) ^ d) * u i ^ 2 := by ring
      _ = u i ^ 2 := by rw [uWt_pow, one_mul]
  · intro j _ hji
    rw [sum_rad_mul_eq_zero (Ne.symm hji), mul_zero]
  · intro hi; exact absurd (mem_univ i) hi
lemma pTilt_prob {d : ℕ} {ε : ℝ} (hε : |ε| ≤ 1) (j : Fin d) : IsProb (pTilt d ε j) := by
  have hεb := abs_le.mp hε
  refine ⟨fun x => ?_, ?_⟩
  · unfold pTilt
    have h1 : 0 ≤ 1 + ε * rad (x j) := by cases x j <;> simp [rad] <;> linarith
    exact mn (llt (uWt_pos d)) h1
  · unfold pTilt
    rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_rad_eq_zero j, mul_zero, add_zero, sum_const, card_univ, card_cube, nsmul_eq_mul, mul_one]; push_cast; exact uWt_pow d
noncomputable def cExp (t : ℝ) : ℝ := (exp t + exp (-t)) / 2
lemma coshExp_pos (t : ℝ) : 0 < cExp t := by unfold cExp; linarith [exp_pos t, exp_pos (-t)]
lemma coshExp_le_exp_half_sq (t : ℝ) : cExp t ≤ exp (t ^ 2 / 2) := by
  suffices hnonneg : ∀ x : ℝ, 0 ≤ x → cExp x ≤ exp (x ^ 2 / 2) by
    rcases le_total 0 t with ht | ht
    · exact hnonneg t ht
    · have h := hnonneg (-t) (by linarith)
      unfold cExp at h ⊢
      have heven : exp (-t) + exp (- -t) = exp t + exp (-t) := by rw [neg_neg, add_comm]
      rw [heven, neg_sq] at h; exact h
  intro x hx
  have hdc : ∀ s : ℝ, HasDerivAt cExp ((exp s - exp (-s)) / 2) s := by
    intro s; have h1 := hasDerivAt_exp s
    have h2 : HasDerivAt (fun u => exp (-u)) (-exp (-s)) s := by simpa using ((hasDerivAt_id' s).neg).exp
    convert (h1.add h2).div_const 2 using 1
  have hds : ∀ s : ℝ, HasDerivAt (fun u => (exp u - exp (-u)) / 2) (cExp s) s := by
    intro s; have h1 := hasDerivAt_exp s
    have h2 : HasDerivAt (fun u => exp (-u)) (-exp (-s)) s := by simpa using ((hasDerivAt_id' s).neg).exp
    convert (h1.sub h2).div_const 2 using 1; unfold cExp; ring
  have hsinh : ∀ u : ℝ, 0 ≤ u → (exp u - exp (-u)) / 2 ≤ u * cExp u := by
    intro u hu; let k : ℝ → ℝ := fun s => s * cExp s - (exp s - exp (-s)) / 2
    have hdk : ∀ s : ℝ, HasDerivAt k (s * ((exp s - exp (-s)) / 2)) s := by
      intro s; have h1 := (hasDerivAt_id' s).mul (hdc s); have h2 := hds s; convert h1.sub h2 using 1; ring
    have hmono : MonotoneOn k (Set.Ici (0 : ℝ)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact fun s _ => (hdk s).continuousAt.continuousWithinAt
      · exact fun s _ => (hdk s).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [(hdk s).deriv]; have hs0 : 0 ≤ s := interior_subset hs; have hexp_le : exp (-s) ≤ exp s := exp_le_exp.mpr (by linarith); exact mn hs0 (by linarith)
    have hge := hmono Set.left_mem_Ici hu hu; dsimp only [k] at hge; simp only [zero_mul, neg_zero, exp_zero, sub_self, zero_div] at hge; linarith
  let h : ℝ → ℝ := fun s => exp (-(s ^ 2 / 2)) * cExp s
  have hdh : ∀ s : ℝ, HasDerivAt h
      (exp (-(s ^ 2 / 2)) * ((exp s - exp (-s)) / 2 - s * cExp s)) s := by
    intro s
    have hexp_in : HasDerivAt (fun u => -(u ^ 2 / 2)) (-s) s := by convert (((hasDerivAt_id' s).pow 2).div_const 2).neg using 1; ring
    convert hexp_in.exp.mul (hdc s) using 1; ring
  have hanti : AntitoneOn h (Set.Ici (0 : ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun s _ => (hdh s).continuousAt.continuousWithinAt
    · exact fun s _ => (hdh s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hdh s).deriv]; have hs0 : 0 ≤ s := interior_subset hs; exact mul_nonpos_of_nonneg_of_nonpos (llt (exp_pos _)) (by linarith [hsinh s hs0])
  have hle := hanti Set.left_mem_Ici hx hx; dsimp only [h, cExp] at hle; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero, exp_zero, one_mul] at hle
  have hmul : exp (x ^ 2 / 2) * (exp (-(x ^ 2 / 2)) * cExp x) ≤ exp (x ^ 2 / 2) * 1 := ml (by unfold cExp; linarith) (llt (exp_pos _))
  have hcancel : exp (x ^ 2 / 2) * (exp (-(x ^ 2 / 2)) * cExp x) = cExp x := by
    rw [← mul_assoc, ← exp_add]; simp
  linarith
lemma cube_mgf {d : ℕ} (w : Fin d → ℝ) : uWt d * ∑ x : Cube d, exp (∑ j : Fin d, w j * rad (x j)) = ∏ j : Fin d, cExp (w j) ∧ uWt d * ∑ x : Cube d, exp (∑ j : Fin d, w j * rad (x j)) ≤ exp ((1 / 2 : ℝ) * ∑ j : Fin d, w j ^ 2) := by
  have heq : uWt d * ∑ x : Cube d, exp (∑ j : Fin d, w j * rad (x j)) = ∏ j : Fin d, cExp (w j) := by
    have hprod_exp : ∀ x : Cube d, exp (∑ j : Fin d, w j * rad (x j)) = ∏ j : Fin d, exp (w j * rad (x j)) := fun x => exp_sum univ (fun j => w j * rad (x j))
    simp_rw [hprod_exp]; rw [← prod_sum (fun j b => exp (w j * rad b))]
    have hfac : ∀ j : Fin d, ∑ b : Bool, exp (w j * rad b) = 2 * cExp (w j) := by intro j; rw [sum_bool]; unfold cExp; simp [rad]; ring
    simp_rw [hfac, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    calc uWt d * ((2 : ℝ) ^ d * ∏ j : Fin d, cExp (w j))
        = (uWt d * (2 : ℝ) ^ d) * ∏ j : Fin d, cExp (w j) := by ring
      _ = ∏ j : Fin d, cExp (w j) := by rw [uWt_pow, one_mul]
  refine ⟨heq, ?_⟩
  rw [heq]
  calc ∏ j : Fin d, cExp (w j)
      ≤ ∏ j : Fin d, exp (w j ^ 2 / 2) := prod_le_prod (fun j _ => llt (coshExp_pos _)) (fun j _ => coshExp_le_exp_half_sq _)
    _ = exp (∑ j : Fin d, w j ^ 2 / 2) := (exp_sum _ _).symm
    _ = exp ((1 / 2 : ℝ) * ∑ j : Fin d, w j ^ 2) := by congr 1; rw [mul_sum]; refine scr rfl (fun j _ => by ring)
def lemma2_level1_walsh_fourier_stmt : Prop := ∀ {d : ℕ} (A : Finset (Cube d)), A.Nonempty → let p : ℝ := (A.card : ℝ) * uWt d; ∑ j : Fin d, walsh1 (fun x => if x ∈ A then 1 else 0) j ^ 2 ≤ 2 * p ^ 2 * log (1 / p)
theorem lemma2_level1_walsh_fourier : lemma2_level1_walsh_fourier_stmt := by
  intro d A hAne; dsimp only; set p : ℝ := (A.card : ℝ) * uWt d; set w : Fin d → ℝ := fun j => walsh1 (fun x => if x ∈ A then 1 else 0) j
  set S : ℝ := ∑ j : Fin d, w j ^ 2; have hcard_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hAne); have hp_pos : 0 < p := mp hcard_pos (uWt_pos d)
  have hp_le1 : p ≤ 1 := by
    have hle : (A.card : ℝ) ≤ (2 : ℝ) ^ d := by
      have := card_le_univ A; rw [Fintype.card_eq_nat_card, Nat.card_eq_fintype_card, card_cube] at this; exact_mod_cast this
    calc p = (A.card : ℝ) * uWt d := rfl
      _ ≤ (2 : ℝ) ^ d * uWt d := mr hle (llt (uWt_pos d))
      _ = 1 := by rw [mul_comm, uWt_pow]
  have hlog_nonneg : 0 ≤ log (1 / p) := log_nonneg ((one_le_div hp_pos).mpr hp_le1)
  by_cases hS0 : S = 0
  · rw [hS0]; positivity
  · have hS_pos : 0 < S := lt_of_le_of_ne (sge (fun j _ => sqn _)) (Ne.symm hS0)
    have hp_lt1 : p < 1 := by
      by_contra hge; have hp1 : p = 1 := le_antisymm hp_le1 (not_lt.mp hge)
      have hcard_eq : A.card = Fintype.card (Cube d) := by
        have hmul : (A.card : ℝ) = (2 : ℝ) ^ d := by
          have h1 : (A.card : ℝ) * uWt d = 1 := hp1; have h2 := uWt_pow d; nlinarith only [h1, h2]
        rw [card_cube]; exact_mod_cast hmul
      have hA_univ : A = univ := eq_univ_of_card A hcard_eq
      have hS_zero : S = 0 := by
        refine sez (fun j _ => ?_)
        have hwj : w j = 0 := by dsimp only [w, walsh1]; simp [hA_univ, sum_rad_eq_zero j]
        rw [hwj, zero_pow two_ne_zero]
      exact hS0 hS_zero
    have hlog_pos : 0 < log (1 / p) := log_pos ((one_lt_div hp_pos).mpr hp_lt1)
    have hdv : ∀ lam : ℝ, 0 < lam → lam * (S / p) ≤ (lam ^ 2 / 2) * S + log (1 / p) := by
      intro lam hlam; set Z : Cube d → ℝ := fun x => ∑ j : Fin d, (lam * w j) * rad (x j)
      set C : ℝ := uWt d * ∑ x : Cube d, exp (Z x); have hC_pos : 0 < C := mp (uWt_pos d) (sum_pos (fun x _ => exp_pos _) univ_nonempty)
      have hC_ub : C ≤ exp ((1 / 2 : ℝ) * ∑ j : Fin d, (lam * w j) ^ 2) := (cube_mgf (fun j => lam * w j)).2
      have hlogC : log C ≤ (lam ^ 2 / 2) * S := by
        calc log C ≤ log (exp ((1 / 2 : ℝ) * ∑ j : Fin d, (lam * w j) ^ 2)) := log_le_log hC_pos hC_ub
          _ = (1 / 2 : ℝ) * ∑ j : Fin d, (lam * w j) ^ 2 := log_exp _
          _ = (lam ^ 2 / 2) * S := by
              dsimp only [S]; rw [mul_sum, mul_sum]
              refine scr rfl (fun j _ => by ring)
      have hpt : ∀ x ∈ A, Z x - log C - log (1 / p) + 1 ≤ (p / C) * exp (Z x) := by
        intro x _; have hM_pos : 0 < C / p := dp hC_pos hp_pos; have hexp := add_one_le_exp (Z x - log (C / p))
        have hlogM : log (C / p) = log C + log (1 / p) := by rw [log_div (ngt hC_pos) (ngt hp_pos), log_div one_ne_zero (ngt hp_pos), log_one]; ring
        have hrhs : exp (Z x - log (C / p)) = (p / C) * exp (Z x) := by rw [exp_sub, exp_log hM_pos]; field_simp [ngt hC_pos, ngt hp_pos]
        linarith
      have hsum_ineq := sls hpt
      have hrhs_le : ∑ x ∈ A, (p / C) * exp (Z x) ≤ (A.card : ℝ) := by
        rw [← mul_sum]; have hsub : ∑ x ∈ A, exp (Z x) ≤ ∑ x : Cube d, exp (Z x) := sum_le_univ_sum_of_nonneg (fun x => llt (exp_pos _))
        have hsum_all : ∑ x : Cube d, exp (Z x) = C / uWt d := by dsimp only [C]; field_simp [ngt (uWt_pos d)]
        calc (p / C) * ∑ x ∈ A, exp (Z x)
            ≤ (p / C) * (C / uWt d) := by rw [← hsum_all]; exact ml hsub (dn (llt hp_pos) (llt hC_pos))
          _ = (A.card : ℝ) := by dsimp only [p]; field_simp [ngt hC_pos, ngt (uWt_pos d)]
      have hZ_sum : ∑ x ∈ A, Z x = lam * ((2 : ℝ) ^ d * S) := by
        dsimp only [Z]; rw [sum_comm]
        have hinner : ∀ j : Fin d, ∑ x ∈ A, lam * w j * rad (x j) = lam * ((2 : ℝ) ^ d * w j ^ 2) := by
          intro j; rw [← mul_sum]
          have hw_eq : ∑ x ∈ A, rad (x j) = (2 : ℝ) ^ d * w j := by
            dsimp only [w, walsh1]
            have hsum_ite : ∑ x : Cube d, (if x ∈ A then (1 : ℝ) else 0) * rad (x j) = ∑ x ∈ A, rad (x j) := by
              simp_rw [ite_mul, one_mul, zero_mul]; rw [← sum_filter]; simp
            rw [hsum_ite]
            calc ∑ x ∈ A, rad (x j)
                = (uWt d * (2 : ℝ) ^ d) * ∑ x ∈ A, rad (x j) := by rw [uWt_pow, one_mul]
              _ = (2 : ℝ) ^ d * (uWt d * ∑ x ∈ A, rad (x j)) := by ring
          rw [hw_eq]; ring
        simp_rw [hinner, ← mul_sum]; rfl
      have hlhs_eq : ∑ x ∈ A, (Z x - log C - log (1 / p) + 1) = lam * ((2 : ℝ) ^ d * S) - (A.card : ℝ) * (log C + log (1 / p)) + (A.card : ℝ) := by simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, hZ_sum]; ring
      have hcomb : lam * ((2 : ℝ) ^ d * S) ≤ (A.card : ℝ) * (log C + log (1 / p)) := by linarith
      have hdiv : lam * (S / p) ≤ log C + log (1 / p) := by
        have hstep : (A.card : ℝ) * (lam * (S / p)) = lam * ((2 : ℝ) ^ d * S) := by dsimp only [p]; field_simp [ngt hcard_pos, ngt (uWt_pos d)]; exact (uWt_pow d).symm
        rw [← hstep] at hcomb; exact le_of_mul_le_mul_left hcomb hcard_pos
      linarith
    set lam := sqrt (2 * log (1 / p) / S); have hlam_pos : 0 < lam := sqrt_pos.mpr (dp (by linarith) hS_pos)
    have hlam_sq : lam ^ 2 = 2 * log (1 / p) / S := sq_sqrt (llt (dp (by linarith) hS_pos)); have hopt := hdv lam hlam_pos
    have hrhs_opt : (lam ^ 2 / 2) * S + log (1 / p) = 2 * log (1 / p) := by rw [hlam_sq]; field_simp [ngt hS_pos]; ring
    have hbound1 : lam * (S / p) ≤ 2 * log (1 / p) := by linarith
    have hbound2 : lam * S ≤ 2 * p * log (1 / p) := by
      have := mr hbound1 (llt hp_pos)
      have hsimp : lam * (S / p) * p = lam * S := by field_simp [ngt hp_pos]
      linarith
    have hsq : (lam * S) ^ 2 ≤ (2 * p * log (1 / p)) ^ 2 := by
      have hnn : 0 ≤ lam * S := mn (llt hlam_pos) (llt hS_pos); exact pow_le_pow_left₀ hnn hbound2 2
    have hlhs_sq : (lam * S) ^ 2 = 2 * log (1 / p) * S := by rw [mul_pow, hlam_sq]; field_simp [ngt hS_pos]
    rw [hlhs_sq] at hsq
    have hfact : 2 * log (1 / p) * S ≤ 2 * log (1 / p) * (2 * p ^ 2 * log (1 / p)) := by
      have hr : (2 * p * log (1 / p)) ^ 2 = 2 * log (1 / p) * (2 * p ^ 2 * log (1 / p)) := by ring
      linarith
    exact le_of_mul_le_mul_left hfact (by linarith)
def lemma3_probe_kl_bottleneck_stmt : Prop := ∀ {d m : ℕ} [NeZero m] (v : Cube d → Fin m) {ε : ℝ}, 0 < ε → ε < 1 → let p := pushf v (p0Cube d); let q := fun j : Fin d => pushf v (pTilt d ε j); (∀ j r, (1 - ε) * p r ≤ q j r ∧ q j r ≤ (1 + ε) * p r) ∧ (∑ j : Fin d, klDiv (q j) p ≤ 2 * ε ^ 2 * shEnt p ∧ 2 * ε ^ 2 * shEnt p ≤ 2 * ε ^ 2 * log (m : ℝ)) ∧ (∑ j : Fin d, klDiv p (q j) ≤ (2 * ε ^ 2 / (1 - ε)) * shEnt p ∧ (2 * ε ^ 2 / (1 - ε)) * shEnt p ≤ (2 * ε ^ 2 / (1 - ε)) * log (m : ℝ) ∧ (ε ≤ 1 / 2 → ∑ j : Fin d, klDiv p (q j) ≤ 4 * ε ^ 2 * log (m : ℝ))) ∧ (∑ j : Fin d, klDiv (pTilt d ε j) (p0Cube d) = (d : ℝ) * klBer ((1 + ε) / 2) (1 / 2) ∧ (d : ℝ) * ε ^ 2 / 2 ≤ ∑ j : Fin d, klDiv (pTilt d ε j) (p0Cube d))
theorem lemma3_probe_kl_bottleneck : lemma3_probe_kl_bottleneck_stmt := by
  intro d m _ v ε hε0 hε1; dsimp only; set p := pushf v (p0Cube d); set q := fun j : Fin d => pushf v (pTilt d ε j)
  have hε_abs : |ε| ≤ 1 := abs_le.mpr ⟨by linarith, llt hε1⟩; have hp_dist : IsProb p := pushf_prob v (p0_prob d); have hq_dist : ∀ j, IsProb (q j) := fun j => pushf_prob v (pTilt_prob hε_abs j)
  let ind : Fin m → Cube d → ℝ := fun r x => if x ∈ univ.filter (fun z => v z = r) then 1 else 0
  have hfiber_id : ∀ j r, q j r = p r + ε * walsh1 (ind r) j := by
    intro j r; dsimp only [q, p, pushf, pTilt, p0Cube, walsh1, ind]
    have hsplit : ∀ x : Cube d, (if v x = r then uWt d * (1 + ε * rad (x j)) else 0) = (if v x = r then uWt d else 0) + ε * (uWt d * ((if x ∈ univ.filter (fun z => v z = r) then (1 : ℝ) else 0) * rad (x j))) := by
      intro x
      by_cases h : v x = r
      · simp [h]; ring
      · simp [h]
    simp_rw [hsplit, sum_add_distrib, ← mul_sum]
  have hsupp : ∀ j r, (1 - ε) * p r ≤ q j r ∧ q j r ≤ (1 + ε) * p r := by
    intro j r; dsimp only [q, p, pushf, pTilt, p0Cube]
    constructor
    · rw [mul_sum]
      refine sls (fun x _ => ?_)
      by_cases h : v x = r
      · simp only [h, ↓reduceIte]
        have hrad : 1 - ε ≤ 1 + ε * rad (x j) := by
          cases x j
          · simp [rad]
          · simp [rad]; linarith [hε0]
        have := ml hrad (llt (uWt_pos d)); linarith
      · simp [h]
    · rw [mul_sum]
      refine sls (fun x _ => ?_)
      by_cases h : v x = r
      · simp only [h, ↓reduceIte]
        have hrad : 1 + ε * rad (x j) ≤ 1 + ε := by
          cases x j
          · simp [rad]; linarith [hε0]
          · simp [rad]
        have := ml hrad (llt (uWt_pos d)); linarith
      · simp [h]
  have hfourier_core : ∀ r : Fin m, (if p r = 0 then 0 else
        (∑ j : Fin d, walsh1 (ind r) j ^ 2) / p r) ≤
      2 * (if p r = 0 then 0 else p r * log (1 / p r)) := by
    intro r
    by_cases hpr : p r = 0
    · simp [hpr]
    · simp only [hpr, ↓reduceIte]
      have hpr_pos : 0 < p r := lt_of_le_of_ne (hp_dist.1 r) (Ne.symm hpr); set A := univ.filter (fun z : Cube d => v z = r)
      have hpr_eq : p r = (A.card : ℝ) * uWt d := by dsimp only [p]; rw [pushf_filter]; simp [A, p0Cube]
      have hAne : A.Nonempty := by
        by_contra hempty; rw [not_nonempty_iff_eq_empty] at hempty; simp [hempty] at hpr_eq; exact hpr hpr_eq
      have hl2 := lemma2_level1_walsh_fourier A hAne; dsimp only at hl2; rw [← hpr_eq] at hl2; rw [div_le_iff₀ hpr_pos]; linarith
  have hH_le_log : shEnt p ≤ log (m : ℝ) := by
    haveI : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩⟩; have := shEnt_le_log hp_dist; simpa [Fintype.card_fin] using this
  have hfwd : ∑ j : Fin d, klDiv (q j) p ≤ 2 * ε ^ 2 * shEnt p := by
    have hstep1 : ∀ j : Fin d, klDiv (q j) p ≤ chiSq (q j) p := fun j =>
      kl_le_chiSq (hq_dist j) hp_dist (fun r hqr => by
        by_contra hpr_le; have hpr0 : p r = 0 := le_antisymm (not_lt.mp hpr_le) (hp_dist.1 r); have hsup := (hsupp j r).2
        rw [hpr0, mul_zero] at hsup; have hq0 : q j r = 0 := le_antisymm hsup ((hq_dist j).1 r); exact hqr hq0)
    calc ∑ j : Fin d, klDiv (q j) p
        ≤ ∑ j : Fin d, chiSq (q j) p := sls (fun j _ => hstep1 j)
      _ = ∑ r : Fin m, ∑ j : Fin d, if p r = 0 then 0 else (q j r - p r) ^ 2 / p r := by unfold chiSq; rw [sum_comm]
      _ = ε ^ 2 * ∑ r : Fin m, (if p r = 0 then 0 else
            (∑ j : Fin d, walsh1 (ind r) j ^ 2) / p r) := by
          rw [mul_sum]
          refine scr rfl (fun r _ => ?_)
          by_cases hpr : p r = 0
          · simp [hpr]
          · simp only [hpr, ↓reduceIte]
            have hterm : ∀ j : Fin d, (q j r - p r) ^ 2 / p r = ε ^ 2 * (walsh1 (ind r) j ^ 2 * (p r)⁻¹) := by intro j; rw [hfiber_id j r, div_eq_mul_inv]; ring
            simp_rw [hterm, ← mul_sum, ← sum_mul, ← div_eq_mul_inv]
      _ ≤ ε ^ 2 * ∑ r : Fin m, (2 * (if p r = 0 then 0 else p r * log (1 / p r))) := ml (sls (fun r _ => hfourier_core r)) (sqn ε)
      _ = 2 * ε ^ 2 * shEnt p := by unfold shEnt; rw [← mul_sum]; ring
  have hrev : ∑ j : Fin d, klDiv p (q j) ≤ (2 * ε ^ 2 / (1 - ε)) * shEnt p := by
    have hstep1 : ∀ j : Fin d, klDiv p (q j) ≤ chiSq p (q j) := fun j =>
      kl_le_chiSq hp_dist (hq_dist j) (fun r hpr => by
        have hpr_pos : 0 < p r := lt_of_le_of_ne (hp_dist.1 r) (Ne.symm hpr); linarith [(hsupp j r).1, mp (sub_pos.mpr hε1) hpr_pos])
    have hchi_le : ∀ j : Fin d, ∀ r : Fin m, (if q j r = 0 then 0 else (p r - q j r) ^ 2 / q j r) ≤ (if p r = 0 then 0 else (ε ^ 2 / (1 - ε)) * (walsh1 (ind r) j ^ 2 / p r)) := by
      intro j r
      by_cases hpr : p r = 0
      · have hsup := (hsupp j r).2
        rw [hpr, mul_zero] at hsup; have hq0 : q j r = 0 := le_antisymm hsup ((hq_dist j).1 r); simp [hpr, hq0]
      · have hpr_pos : 0 < p r := lt_of_le_of_ne (hp_dist.1 r) (Ne.symm hpr)
        have hq_lb : (1 - ε) * p r ≤ q j r := (hsupp j r).1; have hq_pos : 0 < q j r := lt_of_lt_of_le (mp (sub_pos.mpr hε1) hpr_pos) hq_lb; simp only [ngt hq_pos, hpr, ↓reduceIte]
        have hnum : (p r - q j r) ^ 2 = ε ^ 2 * walsh1 (ind r) j ^ 2 := by rw [hfiber_id j r]; ring
        rw [hnum]
        calc ε ^ 2 * walsh1 (ind r) j ^ 2 / q j r
            ≤ ε ^ 2 * walsh1 (ind r) j ^ 2 /
                ((1 - ε) * p r) :=
              div_le_div_of_nonneg_left (by positivity) (mp (sub_pos.mpr hε1) hpr_pos) hq_lb
          _ = (ε ^ 2 / (1 - ε)) * (walsh1 (ind r) j ^ 2 / p r) := by field_simp [ngt (sub_pos.mpr hε1), ngt hpr_pos]
    calc ∑ j : Fin d, klDiv p (q j)
        ≤ ∑ j : Fin d, chiSq p (q j) := sls (fun j _ => hstep1 j)
      _ ≤ ∑ j : Fin d, ∑ r : Fin m, (if p r = 0 then 0 else (ε ^ 2 / (1 - ε)) * (walsh1 (ind r) j ^ 2 / p r)) := sls (fun j _ => sls (fun r _ => hchi_le j r))
      _ = (ε ^ 2 / (1 - ε)) * ∑ r : Fin m, (if p r = 0 then 0 else
            (∑ j : Fin d, walsh1 (ind r) j ^ 2) / p r) := by
          rw [sum_comm, mul_sum]
          refine scr rfl (fun r _ => ?_)
          by_cases hpr : p r = 0
          · simp [hpr]
          · simp only [hpr, ↓reduceIte, ← mul_sum, div_eq_mul_inv, ← sum_mul]
      _ ≤ (ε ^ 2 / (1 - ε)) * ∑ r : Fin m, (2 * (if p r = 0 then 0 else p r * log (1 / p r))) := ml (sls (fun r _ => hfourier_core r))
            (dn (sqn ε) (llt (sub_pos.mpr hε1)))
      _ = (2 * ε ^ 2 / (1 - ε)) * shEnt p := by unfold shEnt; rw [← mul_sum]; ring
  have hfull_eq : ∀ j : Fin d, klDiv (pTilt d ε j) (p0Cube d) = klBer ((1 + ε) / 2) (1 / 2) := by
    intro j; unfold klDiv pTilt p0Cube klTerm; let e : Cube d ≃ Bool × (∀ i : {i : Fin d // i ≠ j}, Bool) := Equiv.piSplitAt j (fun _ => Bool)
    rw [← Equiv.sum_comp e.symm, sum_prod_type]
    have hsimp : ∀ b : Bool, ∀ r : (∀ i : {i : Fin d // i ≠ j}, Bool), (if uWt d * (1 + ε * rad (e.symm (b, r) j)) = 0 then 0
         else uWt d * (1 + ε * rad (e.symm (b, r) j)) * log (uWt d * (1 + ε * rad (e.symm (b, r) j)) / uWt d)) =
        uWt d * ((1 + ε * rad b) * log (1 + ε * rad b)) := by
      intro b r
      have he : e.symm (b, r) j = b := by simp [e]
      rw [he]
      have hpos : 0 < 1 + ε * rad b := by cases b <;> simp [rad] <;> linarith
      have hne : uWt d * (1 + ε * rad b) ≠ 0 := ngt (mp (uWt_pos d) hpos); simp only [hne, ↓reduceIte]; rw [mul_div_cancel_left₀ _ (ngt (uWt_pos d))]; ring
    simp_rw [hsimp, sum_const, card_univ]
    have hcard_rest : Fintype.card (∀ i : {i : Fin d // i ≠ j}, Bool) = 2 ^ (d - 1) := by
      have hd1 : Fintype.card {i : Fin d // i ≠ j} = d - 1 := by rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
      simp [hd1]
    have hd_pos : 1 ≤ d := Nat.succ_le_of_lt (Fin.pos j); rw [hcard_rest, sum_bool]; simp only [nsmul_eq_mul, rad, ↓reduceIte, Bool.false_eq_true]
    have hpow : (2 : ℝ) ^ (d - 1) * uWt d = 1 / 2 := by
      unfold uWt; have hd_eq : d = (d - 1) + 1 := (Nat.sub_add_cancel hd_pos).symm; conv_rhs => rw [one_div]
      rw [hd_eq, pow_succ]
      have hmul : (2 : ℝ) ^ (d - 1) * (2 : ℝ)⁻¹ ^ (d - 1) = 1 := by rw [← mul_pow]; norm_num
      calc (2 : ℝ) ^ (d - 1) * ((2 : ℝ)⁻¹ ^ (d - 1) * (2 : ℝ)⁻¹)
          = ((2 : ℝ) ^ (d - 1) * (2 : ℝ)⁻¹ ^ (d - 1)) * (2 : ℝ)⁻¹ := by ring
        _ = (2 : ℝ)⁻¹ := by rw [hmul, one_mul]
    have hklb : klBer ((1 + ε) / 2) (1 / 2) = ((1 + ε) / 2) * log (1 + ε) + ((1 - ε) / 2) * log (1 - ε) := by
      unfold klBer klTerm
      have h1m : 1 - (1 + ε) / 2 = (1 - ε) / 2 := by ring
      have h1h : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [h1m, h1h]
      have hp_ne : (1 + ε) / 2 ≠ 0 := by linarith
      have hm_ne : (1 - ε) / 2 ≠ 0 := by linarith
      simp only [hp_ne, hm_ne, ↓reduceIte]
      have hd1 : (1 + ε) / 2 / (1 / 2) = 1 + ε := by ring
      have hd2 : (1 - ε) / 2 / (1 / 2) = 1 - ε := by ring
      rw [hd1, hd2]
    rw [hklb]
    calc ((2 ^ (d - 1) : ℕ) : ℝ) * (uWt d * ((1 + ε * 1) * log (1 + ε * 1))) + ((2 ^ (d - 1) : ℕ) : ℝ) * (uWt d * ((1 + ε * -1) * log (1 + ε * -1)))
        = ((2 : ℝ) ^ (d - 1) * uWt d) * ((1 + ε) * log (1 + ε) + (1 - ε) * log (1 - ε)) := by push_cast; rw [mul_one, show 1 + ε * -1 = 1 - ε by ring]; ring
      _ = ((1 + ε) / 2) * log (1 + ε) + ((1 - ε) / 2) * log (1 - ε) := by rw [hpow]; ring
  have hfull_sum : ∑ j : Fin d, klDiv (pTilt d ε j) (p0Cube d) = (d : ℝ) * klBer ((1 + ε) / 2) (1 / 2) := by simp [hfull_eq]
  have hfull_lb : (d : ℝ) * ε ^ 2 / 2 ≤ ∑ j : Fin d, klDiv (pTilt d ε j) (p0Cube d) := by
    rw [hfull_sum]; have hl1 := (lemma1_1_bernoulli_kl_sandwich ε (abs_lt.mpr ⟨by linarith, hε1⟩)).1; have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d; linarith only [ml hl1 hd_nn]
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hlogm_nn : 0 ≤ log (m : ℝ) := log_nonneg hm_ge1
  refine ⟨hsupp, ⟨hfwd, ml hH_le_log (by positivity)⟩, ⟨hrev, ml hH_le_log (dn (by positivity) (llt (sub_pos.mpr hε1))), ?_⟩, ⟨hfull_sum, hfull_lb⟩⟩
  intro hε_half
  have hfrac : 2 * ε ^ 2 / (1 - ε) ≤ 4 * ε ^ 2 := by rw [div_le_iff₀ (sub_pos.mpr hε1)]; nlinarith only [sqn ε, hε_half]
  calc ∑ j : Fin d, klDiv p (q j)
      ≤ (2 * ε ^ 2 / (1 - ε)) * log (m : ℝ) := le_trans hrev (ml hH_le_log (dn (by positivity) (llt (sub_pos.mpr hε1))))
    _ ≤ (4 * ε ^ 2) * log (m : ℝ) := mr hfrac hlogm_nn
end WalshFourier
/-! ## Section 4: Unified Adaptive Probe-Learner Protocol, KL Chain Rule & Pinsker (AC) -/
section AdaptiveProtocol
lemma sq_sum_le_card_mul_sum_sq' {α : Type*} [Fintype α] (f : α → ℝ) : (∑ a : α, f a) ^ 2 ≤ (Fintype.card α : ℝ) * ∑ a : α, f a ^ 2 := by
  have hnn : 0 ≤ ∑ a : α, ∑ b : α, (f a - f b) ^ 2 := sge (fun _ _ => sge (fun _ _ => sqn _))
  have hexp : ∑ a : α, ∑ b : α, (f a - f b) ^ 2 = 2 * ((Fintype.card α : ℝ) * ∑ a : α, f a ^ 2 - (∑ a : α, f a) ^ 2) := by
    have h1 : ∀ a b : α, (f a - f b) ^ 2 = f a ^ 2 + f b ^ 2 - 2 * (f a * f b) := fun _ _ => by ring
    simp_rw [h1, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, ← sum_mul, ← sq]; ring
  linarith
lemma min_div_of_pos {a b c : ℝ} (hc : 0 < c) : min a b / c = min (a / c) (b / c) := by rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, min_mul_of_nonneg _ _ (inv_nonneg.mpr (llt hc))]
lemma pinsker_general_ac {α : Type*} [Fintype α] [DecidableEq α] {p q : α → ℝ} (hp : IsProb p) (hq : IsProb q) (hac : ∀ x, p x ≠ 0 → 0 < q x) : 2 * (tvDist p q) ^ 2 ≤ klDiv p q := by
  let S := {x : α // 0 < q x}; let p' : S → ℝ := fun z => p z.1
  let q' : S → ℝ := fun z => q z.1
  have hzero_p : ∀ x : α, ¬ (0 < q x) → p x = 0 := fun x hx => by by_contra hpx; exact hx (hac x hpx)
  have hzero_q : ∀ x : α, ¬ (0 < q x) → q x = 0 := fun x hx => le_antisymm (not_lt.mp hx) (hq.1 x)
  have hsub : ∀ f : α → ℝ, (∀ x, ¬ (0 < q x) → f x = 0) → ∑ z : S, f z.1 = ∑ x : α, f x := by
    intro f hf; have h1 : ∑ z : S, f z.1 = ∑ x ∈ univ.filter (fun x => 0 < q x), f x := (sum_subtype (univ.filter (fun x => 0 < q x)) (fun _ => by simp) f).symm
    rw [h1, sum_filter]
    refine scr rfl (fun x _ => ?_)
    by_cases h : 0 < q x
    · simp [h]
    · simp [h, hf x h]
  have hp' : IsProb p' := ⟨fun z => hp.1 z.1, by
    change ∑ z : S, p z.1 = 1; rw [hsub p hzero_p, hp.2]⟩
  have hq' : IsProb q' := ⟨fun z => hq.1 z.1, by
    change ∑ z : S, q z.1 = 1; rw [hsub q hzero_q, hq.2]⟩
  have htv : tvDist p' q' = tvDist p q := by
    unfold tvDist; congr 1; exact hsub (fun x => |p x - q x|) (fun x hx => by simp [hzero_p x hx, hzero_q x hx])
  have hkl : klDiv p' q' = klDiv p q := by
    unfold klDiv; exact hsub (fun x => klTerm (p x) (q x)) (fun x hx => by simp [klTerm, hzero_p x hx])
  rw [← htv, ← hkl]; exact pinsker_general hp' hq' (fun z => z.2)
def bernP (p : ℝ) (o : Bool) : ℝ := if o then p else 1 - p
lemma bernProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (o : Bool) : 0 ≤ bernP p o := by
  cases o <;> dsimp [bernP] <;> linarith
lemma bernProb_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (o : Bool) : 0 < bernP p o := by
  cases o <;> dsimp [bernP] <;> linarith
lemma bern_prob {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : IsProb (bernP p) := ⟨bernProb_nonneg hp0 hp1, by rw [sum_bool]; simp [bernP]⟩
lemma klDiv_bernProb (a b : ℝ) : klDiv (bernP a) (bernP b) = klBer a b := by unfold klDiv klBer; rw [sum_bool]; simp [bernP]
lemma klDiv_self {α : Type*} [Fintype α] (p : α → ℝ) : klDiv p p = 0 := by
  unfold klDiv klTerm
  refine sez (fun x _ => ?_)
  by_cases hpx : p x = 0 <;> simp [hpx]
lemma klDiv_prod_kernel {α β : Type*} [Fintype α] [Fintype β] {P Q : α → ℝ} {K1 K2 : α → β → ℝ} (hP : IsProb P) (hQ : IsProb Q) (hPQ : ∀ x, P x ≠ 0 → 0 < Q x) (hK1 : ∀ x, IsProb (K1 x)) (hK12 : ∀ x y, K1 x y ≠ 0 → 0 < K2 x y) : klDiv (fun p : α × β => P p.1 * K1 p.1 p.2) (fun p : α × β => Q p.1 * K2 p.1 p.2) = klDiv P Q + ∑ x : α, P x * klDiv (K1 x) (K2 x) := by
  unfold klDiv; rw [sum_prod_type, ← sum_add_distrib]
  refine scr rfl (fun x _ => ?_)
  have _ := hQ.1 x
  by_cases hPx : P x = 0
  · simp [klTerm, hPx]
  · have hPx_pos : 0 < P x := lt_of_le_of_ne (hP.1 x) (Ne.symm hPx)
    have hQx_pos : 0 < Q x := hPQ x hPx
    have hterm : ∀ y : β, klTerm (P x * K1 x y) (Q x * K2 x y) = K1 x y * klTerm (P x) (Q x) + P x * klTerm (K1 x y) (K2 x y) := by
      intro y; unfold klTerm
      by_cases hK : K1 x y = 0
      · simp [hK]
      · have hK_pos : 0 < K1 x y := lt_of_le_of_ne ((hK1 x).1 y) (Ne.symm hK)
        have hK2_pos : 0 < K2 x y := hK12 x y hK; have hmul_ne : P x * K1 x y ≠ 0 := ngt (mp hPx_pos hK_pos); simp only [hmul_ne, hPx, hK, ↓reduceIte]
        have hdiv : (P x * K1 x y) / (Q x * K2 x y) = (P x / Q x) * (K1 x y / K2 x y) := by field_simp [ngt hQx_pos, ngt hK2_pos]
        rw [hdiv, log_mul (ngt (dp hPx_pos hQx_pos))
            (ngt (dp hK_pos hK2_pos))]
        ring
    simp_rw [hterm, sum_add_distrib, ← sum_mul, ← mul_sum, (hK1 x).2, one_mul]
def Hist (Y A : Type) : ℕ → Type
  | 0 => Unit
  | t + 1 => Hist Y A t × (Y × A × Bool)
instance instFintypeHist {Y A : Type} [Fintype Y] [Fintype A] : ∀ t : ℕ, Fintype (Hist Y A t)
  | 0 => inferInstanceAs (Fintype Unit)
  | t + 1 => @instFintypeProd (Hist Y A t) (Y × A × Bool) (instFintypeHist t) inferInstance
instance instDecidableEqHist {Y A : Type} [DecidableEq Y] [DecidableEq A] : ∀ t : ℕ, DecidableEq (Hist Y A t)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | t + 1 => @instDecidableEqProd (Hist Y A t) (Y × A × Bool) (instDecidableEqHist t) inferInstance
structure ProbeLearner (d : ℕ) (Y A : Type) [Fintype Y] [Fintype A] where
  probe : ∀ t : ℕ, Hist Y A t → Cube d → Y
  actProb : ∀ t : ℕ, Hist Y A t → Y → A → ℝ
  actProb_nonneg : ∀ t h y a, 0 ≤ actProb t h y a
  actProb_sum : ∀ t h y, ∑ a : A, actProb t h y a = 1
noncomputable def stepK {d : ℕ} {Y A : Type} [Fintype Y] [DecidableEq Y] [Fintype A] (L : ProbeLearner d Y A) (P1 : Cube d → ℝ) (P2 : A → ℝ) (t : ℕ) (h : Hist Y A t) (z : Y × A × Bool) : ℝ :=
  pushf (L.probe t h) P1 z.1 * (L.actProb t h z.1 z.2.1 * bernP (P2 z.2.1) z.2.2)
noncomputable def trajP {d : ℕ} {Y A : Type} [Fintype Y] [DecidableEq Y] [Fintype A] (L : ProbeLearner d Y A) (P1 : Cube d → ℝ) (P2 : A → ℝ) : ∀ t : ℕ, Hist Y A t → ℝ
  | 0, _ => 1
  | t + 1, (h, z) => trajP L P1 P2 t h * stepK L P1 P2 t h z
lemma step_prob {d : ℕ} {Y A : Type} [Fintype Y] [DecidableEq Y] [Fintype A] (L : ProbeLearner d Y A) {P1 : Cube d → ℝ} {P2 : A → ℝ} (hP1 : IsProb P1) (hP2 : ∀ a, 0 ≤ P2 a ∧ P2 a ≤ 1) (t : ℕ) (h : Hist Y A t) : IsProb (stepK L P1 P2 t h) := by
  refine ⟨fun ⟨y, a, o⟩ => mn (pushf_nn _ hP1.1 y)
    (mn (L.actProb_nonneg t h y a) (bernProb_nonneg (hP2 a).1 (hP2 a).2 o)), ?_⟩
  unfold stepK; rw [sum_prod_type]
  have h1 : ∀ y : Y, ∑ p : A × Bool, pushf (L.probe t h) P1 y * (L.actProb t h y p.1 * bernP (P2 p.1) p.2) = pushf (L.probe t h) P1 y := by
    intro y; rw [← mul_sum, sum_prod_type]
    have h2 : ∀ a : A, ∑ o : Bool, L.actProb t h y a * bernP (P2 a) o = L.actProb t h y a := fun a => by rw [← mul_sum, (bern_prob (hP2 a).1 (hP2 a).2).2, mul_one]
    simp_rw [h2, L.actProb_sum t h y, mul_one]
  simp_rw [h1]; exact (pushf_prob (L.probe t h) hP1).2
lemma traj_prob {d : ℕ} {Y A : Type} [Fintype Y] [DecidableEq Y] [Fintype A] (L : ProbeLearner d Y A) {P1 : Cube d → ℝ} {P2 : A → ℝ} (hP1 : IsProb P1) (hP2 : ∀ a, 0 ≤ P2 a ∧ P2 a ≤ 1) : ∀ t : ℕ, IsProb (trajP L P1 P2 t)
  | 0 => ⟨fun _ => zero_le_one, by change ∑ _ : Unit, (1 : ℝ) = 1; simp⟩
  | t + 1 => by
    have ih := traj_prob L hP1 hP2 t
    refine ⟨fun ⟨h, z⟩ => mn (ih.1 h) ((step_prob L hP1 hP2 t h).1 z), ?_⟩
    change ∑ p : Hist Y A t × (Y × A × Bool), trajP L P1 P2 t p.1 * stepK L P1 P2 t p.1 p.2 = 1; rw [sum_prod_type]
    have h1 : ∀ h : Hist Y A t, ∑ z : Y × A × Bool, trajP L P1 P2 t h * stepK L P1 P2 t h z = trajP L P1 P2 t h := fun h => by rw [← mul_sum, (step_prob L hP1 hP2 t h).2, mul_one]
    simp_rw [h1, ih.2]
lemma pushf_ac {α β : Type*} [Fintype α] [DecidableEq β] (v : α → β) {P Q : α → ℝ} (hQ : ∀ x, 0 ≤ Q x) (hac : ∀ x, P x ≠ 0 → 0 < Q x) : ∀ y : β, pushf v P y ≠ 0 → 0 < pushf v Q y := by
  intro y hne
  have hex : ∃ x : α, v x = y ∧ P x ≠ 0 := by
    by_contra hall; push_neg at hall; apply hne; exact sez (fun x _ => by by_cases h : v x = y <;> simp [h, hall])
  obtain ⟨x0, hx0, hPx0⟩ := hex
  have hle : (if v x0 = y then Q x0 else 0) ≤ pushf v Q y := single_le_sum (f := fun x => if v x = y then Q x else 0)
      (fun x _ => by dsimp only; split_ifs <;> [exact hQ x; exact le_rfl]) (mem_univ x0)
  simp only [hx0, ↓reduceIte] at hle; linarith [hac x0 hPx0]
lemma stepKernel_ac {d : ℕ} {Y A : Type} [Fintype Y] [DecidableEq Y] [Fintype A] (L : ProbeLearner d Y A) {P1 Q1 : Cube d → ℝ} {P2 Q2 : A → ℝ} (hQ1 : IsProb Q1) (hac1 : ∀ x, P1 x ≠ 0 → 0 < Q1 x) (hQ2 : ∀ a, 0 < Q2 a ∧ Q2 a < 1) (t : ℕ) (h : Hist Y A t) : ∀ z, stepK L P1 P2 t h z ≠ 0 → 0 < stepK L Q1 Q2 t h z := by
  intro ⟨y, a, o⟩ hne; unfold stepK at hne ⊢; have h1 : pushf (L.probe t h) P1 y ≠ 0 := fun h0 => hne (by simp [h0])
  have h2 : L.actProb t h y a ≠ 0 := fun h0 => hne (by simp [h0])
  exact mp (pushf_ac _ hQ1.1 hac1 y h1)
    (mp (lt_of_le_of_ne (L.actProb_nonneg t h y a) (Ne.symm h2))
      (bernProb_pos (hQ2 a).1 (hQ2 a).2 o))
lemma trajProb_ac {d : ℕ} {Y A : Type} [Fintype Y] [DecidableEq Y] [Fintype A] (L : ProbeLearner d Y A) {P1 Q1 : Cube d → ℝ} {P2 Q2 : A → ℝ} (hQ1 : IsProb Q1) (hac1 : ∀ x, P1 x ≠ 0 → 0 < Q1 x) (hQ2 : ∀ a, 0 < Q2 a ∧ Q2 a < 1) : ∀ t (h : Hist Y A t), trajP L P1 P2 t h ≠ 0 → 0 < trajP L Q1 Q2 t h
  | 0, _, _ => by simp [trajP]
  | t + 1, (h, z), hne => by
    change trajP L P1 P2 t h * stepK L P1 P2 t h z ≠ 0 at hne; have h1 : trajP L P1 P2 t h ≠ 0 := fun h0 => hne (by simp [h0])
    have h2 : stepK L P1 P2 t h z ≠ 0 := fun h0 => hne (by simp [h0])
    exact mp (trajProb_ac L hQ1 hac1 hQ2 t h h1)
      (stepKernel_ac L hQ1 hac1 hQ2 t h z h2)
def pullC {Y A : Type} [DecidableEq A] (a_star : A) : ∀ t : ℕ, Hist Y A t → ℝ
  | 0, _ => 0
  | t + 1, (h, (_, a, _)) => pullC a_star t h + if a = a_star then 1 else 0
lemma pullCount_nonneg {Y A : Type} [DecidableEq A] (a_star : A) : ∀ t (h : Hist Y A t), 0 ≤ pullC a_star t h
  | 0, _ => le_rfl
  | t + 1, (h, (_, a, _)) => add_nonneg (pullCount_nonneg a_star t h) (by split_ifs <;> norm_num)
lemma pullCount_le {Y A : Type} [DecidableEq A] (a_star : A) : ∀ t (h : Hist Y A t), pullC a_star t h ≤ (t : ℝ)
  | 0, _ => by simp [pullC]
  | t + 1, (h, (_, a, _)) => by
    have ih := pullCount_le a_star t h
    have hind : (if a = a_star then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    change pullC a_star t h + (if a = a_star then 1 else 0) ≤ ((t + 1 : ℕ) : ℝ); push_cast; linarith
lemma pullCount_sum_actions {Y A : Type} [Fintype A] [DecidableEq A] : ∀ t (h : Hist Y A t), ∑ a : A, pullC a t h = (t : ℝ)
  | 0, _ => by simp [pullC]
  | t + 1, (h, (_, a0, _)) => by
    change ∑ a : A, (pullC a t h + if a0 = a then 1 else 0) = ((t + 1 : ℕ) : ℝ); rw [sum_add_distrib, pullCount_sum_actions t h]
    have h1 : ∑ a : A, (if a0 = a then (1 : ℝ) else 0) = 1 := by simp
    rw [h1]; push_cast; ring
noncomputable def expP {d : ℕ} {Y A : Type} [Fintype Y] [DecidableEq Y] [Fintype A] [DecidableEq A] (L : ProbeLearner d Y A) (P1 : Cube d → ℝ) (P2 : A → ℝ) (K : ℕ) (a_star : A) : ℝ :=
  ∑ h : Hist Y A K, trajP L P1 P2 K h * pullC a_star K h
lemma expPulls_sum {d : ℕ} {Y A : Type} [Fintype Y] [DecidableEq Y] [Fintype A] [DecidableEq A] (L : ProbeLearner d Y A) {P1 : Cube d → ℝ} {P2 : A → ℝ} (hP1 : IsProb P1) (hP2 : ∀ a, 0 ≤ P2 a ∧ P2 a ≤ 1) (K : ℕ) : ∑ a : A, expP L P1 P2 K a = (K : ℝ) := by
  unfold expP; rw [sum_comm]; have h1 : ∀ h : Hist Y A K, ∑ a : A, trajP L P1 P2 K h * pullC a K h = trajP L P1 P2 K h * (K : ℝ) := fun h => by rw [← mul_sum, pullCount_sum_actions K h]
  simp_rw [h1, ← sum_mul, (traj_prob L hP1 hP2 K).2, one_mul]
lemma expPulls_succ {d : ℕ} {Y A : Type} [Fintype Y] [DecidableEq Y] [Fintype A] [DecidableEq A] (L : ProbeLearner d Y A) {P1 : Cube d → ℝ} {P2 : A → ℝ} (hP1 : IsProb P1) (hP2 : ∀ a, 0 ≤ P2 a ∧ P2 a ≤ 1) (t : ℕ) (a_star : A) : expP L P1 P2 (t + 1) a_star = expP L P1 P2 t a_star + ∑ h : Hist Y A t, trajP L P1 P2 t h * ∑ y : Y, pushf (L.probe t h) P1 y * L.actProb t h y a_star := by
  unfold expP; change ∑ p : Hist Y A t × (Y × A × Bool), (trajP L P1 P2 t p.1 * stepK L P1 P2 t p.1 p.2) * (pullC a_star t p.1 + if p.2.2.1 = a_star then 1 else 0) = _; rw [sum_prod_type]
  have hinner : ∀ h : Hist Y A t, ∑ z : Y × A × Bool, (trajP L P1 P2 t h * stepK L P1 P2 t h z) * (pullC a_star t h + if z.2.1 = a_star then 1 else 0) = trajP L P1 P2 t h * pullC a_star t h + trajP L P1 P2 t h * ∑ y : Y, pushf (L.probe t h) P1 y * L.actProb t h y a_star := by
    intro h
    have hsplit : ∀ z : Y × A × Bool, (trajP L P1 P2 t h * stepK L P1 P2 t h z) * (pullC a_star t h + if z.2.1 = a_star then 1 else 0) = (trajP L P1 P2 t h * pullC a_star t h) * stepK L P1 P2 t h z + trajP L P1 P2 t h * (stepK L P1 P2 t h z * if z.2.1 = a_star then 1 else 0) := fun z => by ring
    simp_rw [hsplit, sum_add_distrib, ← mul_sum, (step_prob L hP1 hP2 t h).2, mul_one]; congr 2; rw [sum_prod_type]
    refine scr rfl (fun y _ => ?_)
    rw [sum_prod_type]; unfold stepK
    have hsum_a : ∀ a : A, ∑ o : Bool, pushf (L.probe t h) P1 y * (L.actProb t h y a * bernP (P2 a) o) * (if a = a_star then 1 else 0) = if a = a_star then pushf (L.probe t h) P1 y * L.actProb t h y a else 0 := by
      intro a; by_cases ha : a = a_star
      · subst ha; simp only [↓reduceIte, mul_one]
        have hfac : ∀ o : Bool, pushf (L.probe t h) P1 y * (L.actProb t h y a * bernP (P2 a) o) = (pushf (L.probe t h) P1 y * L.actProb t h y a) * bernP (P2 a) o := fun o => by ring
        simp_rw [hfac, ← mul_sum, (bern_prob (hP2 a).1 (hP2 a).2).2, mul_one]
      · simp [ha]
    simp_rw [hsum_a]; simp
  simp_rw [hinner, sum_add_distrib]
lemma stepKernel_kl {d : ℕ} {Y A : Type} [Fintype Y] [DecidableEq Y] [Fintype A] (L : ProbeLearner d Y A) {P1 Q1 : Cube d → ℝ} {P2 Q2 : A → ℝ} (hP1 : IsProb P1) (hQ1 : IsProb Q1) (hac1 : ∀ x, P1 x ≠ 0 → 0 < Q1 x) (hP2 : ∀ a, 0 ≤ P2 a ∧ P2 a ≤ 1) (hQ2 : ∀ a, 0 < Q2 a ∧ Q2 a < 1) (t : ℕ) (h : Hist Y A t) : klDiv (stepK L P1 P2 t h) (stepK L Q1 Q2 t h) = klDiv (pushf (L.probe t h) P1) (pushf (L.probe t h) Q1) + ∑ y : Y, pushf (L.probe t h) P1 y * ∑ a : A, L.actProb t h y a * klBer (P2 a) (Q2 a) := by
  let K1_ao : Y → A × Bool → ℝ := fun y p => L.actProb t h y p.1 * bernP (P2 p.1) p.2
  let K2_ao : Y → A × Bool → ℝ := fun y p => L.actProb t h y p.1 * bernP (Q2 p.1) p.2
  have hK1_dist : ∀ y, IsProb (K1_ao y) := fun y =>
    ⟨fun ⟨a, o⟩ => mn (L.actProb_nonneg t h y a) (bernProb_nonneg (hP2 a).1 (hP2 a).2 o), by
        rw [sum_prod_type]
        have h1 : ∀ a : A, ∑ o : Bool, L.actProb t h y a * bernP (P2 a) o = L.actProb t h y a := fun a => by rw [← mul_sum, (bern_prob (hP2 a).1 (hP2 a).2).2, mul_one]
        simp_rw [K1_ao, h1, L.actProb_sum t h y]⟩
  have hK12_ac : ∀ y p, K1_ao y p ≠ 0 → 0 < K2_ao y p := fun y ⟨a, o⟩ hne => by
    dsimp only [K1_ao, K2_ao] at hne ⊢
    exact mp (lt_of_le_of_ne (L.actProb_nonneg t h y a) (Ne.symm (fun h0 => hne (by simp [h0]))))
      (bernProb_pos (hQ2 a).1 (hQ2 a).2 o)
  have hstep1 := klDiv_prod_kernel
    (pushf_prob (L.probe t h) hP1) (pushf_prob (L.probe t h) hQ1) (pushf_ac (L.probe t h) hQ1.1 hac1) hK1_dist hK12_ac
  change klDiv (fun p : Y × A × Bool => pushf (L.probe t h) P1 p.1 * K1_ao p.1 p.2)
    (fun p : Y × A × Bool => pushf (L.probe t h) Q1 p.1 * K2_ao p.1 p.2) = _
  rw [hstep1]; congr 1
  refine scr rfl (fun y _ => ?_); congr 1
  have hact_dist : IsProb (L.actProb t h y) := ⟨L.actProb_nonneg t h y, L.actProb_sum t h y⟩
  have hstep2 := klDiv_prod_kernel hact_dist hact_dist
    (fun a hne => lt_of_le_of_ne (L.actProb_nonneg t h y a) (Ne.symm hne))
    (fun a => bern_prob (hP2 a).1 (hP2 a).2)
    (fun a o _ => bernProb_pos (hQ2 a).1 (hQ2 a).2 o)
  change klDiv (fun p : A × Bool => L.actProb t h y p.1 * bernP (P2 p.1) p.2)
    (fun p : A × Bool => L.actProb t h y p.1 * bernP (Q2 p.1) p.2) = _
  rw [hstep2, klDiv_self, zero_add]; exact scr rfl (fun a _ => by rw [klDiv_bernProb])
lemma traj_kl_chain {d : ℕ} {Y A : Type} [Fintype Y] [DecidableEq Y] [Fintype A] [DecidableEq A] (L : ProbeLearner d Y A) {P1 Q1 : Cube d → ℝ} {P2 Q2 : A → ℝ} (hP1 : IsProb P1) (hQ1 : IsProb Q1) (hac1 : ∀ x, P1 x ≠ 0 → 0 < Q1 x) (hP2 : ∀ a, 0 ≤ P2 a ∧ P2 a ≤ 1) (hQ2 : ∀ a, 0 < Q2 a ∧ Q2 a < 1) : ∀ K : ℕ, klDiv (trajP L P1 P2 K) (trajP L Q1 Q2 K) = (∑ t ∈ range K, ∑ h : Hist Y A t, trajP L P1 P2 t h * klDiv (pushf (L.probe t h) P1) (pushf (L.probe t h) Q1)) + ∑ a : A, expP L P1 P2 K a * klBer (P2 a) (Q2 a)
  | 0 => by
    change klDiv (fun _ : Unit => (1 : ℝ)) (fun _ : Unit => (1 : ℝ)) = _
    simp [klDiv, klTerm, expP, pullC]
  | K + 1 => by
    have ih := traj_kl_chain L hP1 hQ1 hac1 hP2 hQ2 K
    have hprod := klDiv_prod_kernel
      (traj_prob L hP1 hP2 K) (traj_prob L hQ1 (fun a => ⟨llt (hQ2 a).1, llt (hQ2 a).2⟩) K)
      (trajProb_ac L hQ1 hac1 hQ2 K) (step_prob L hP1 hP2 K) (stepKernel_ac L hQ1 hac1 hQ2 K)
    change klDiv (fun p : Hist Y A K × (Y × A × Bool) =>
        trajP L P1 P2 K p.1 * stepK L P1 P2 K p.1 p.2)
      (fun p : Hist Y A K × (Y × A × Bool) => trajP L Q1 Q2 K p.1 * stepK L Q1 Q2 K p.1 p.2) = _
    rw [hprod, ih, sum_range_succ]; simp_rw [stepKernel_kl L hP1 hQ1 hac1 hP2 hQ2 K, mul_add, sum_add_distrib]
    have hpulls : ∑ a : A, expP L P1 P2 (K + 1) a * klBer (P2 a) (Q2 a) = (∑ a : A, expP L P1 P2 K a * klBer (P2 a) (Q2 a)) + ∑ h : Hist Y A K, trajP L P1 P2 K h * ∑ y : Y, pushf (L.probe K h) P1 y * ∑ a : A, L.actProb K h y a * klBer (P2 a) (Q2 a) := by
      simp_rw [expPulls_succ L hP1 hP2 K, add_mul, sum_add_distrib]; congr 1; simp_rw [sum_mul]; rw [sum_comm]
      refine scr rfl (fun h _ => ?_)
      simp_rw [mul_assoc]; rw [← mul_sum]; congr 1; simp_rw [sum_mul]; rw [sum_comm]
      refine scr rfl (fun y _ => ?_)
      simp_rw [mul_assoc]; rw [← mul_sum]
    rw [hpulls]; ring
lemma kl_pushf_unit {α : Type*} [Fintype α] (v : α → Unit) {P Q : α → ℝ} (hP : IsProb P) (hQ : IsProb Q) : klDiv (pushf v P) (pushf v Q) = 0 := by
  have h1 : pushf v P () = 1 := by simpa using (pushf_prob v hP).2
  have h2 : pushf v Q () = 1 := by simpa using (pushf_prob v hQ).2
  unfold klDiv klTerm; simp [h1, h2]
lemma arm_minimax {d : ℕ} {Y A : Type} [Fintype Y] [DecidableEq Y] [Fintype A] [DecidableEq A] (L : ProbeLearner d Y A) (P1_0 : Cube d → ℝ) (P1_alt : A → Cube d → ℝ) (P2_0 : A → ℝ) (P2_alt : A → A → ℝ) (hP1_0 : IsProb P1_0) (hP1_alt : ∀ a, IsProb (P1_alt a)) (hac1 : ∀ a x, P1_0 x ≠ 0 → 0 < P1_alt a x) (hP2_0 : ∀ a, 0 ≤ P2_0 a ∧ P2_0 a ≤ 1) (hP2_alt : ∀ a b, 0 < P2_alt a b ∧ P2_alt a b < 1) (K : ℕ) (gap C_KL : ℝ) (hgap : 0 ≤ gap) (hM : 2 ≤ Fintype.card A) (hCKL_nn : 0 ≤ C_KL) (hkl_sum : ∑ a : A, klDiv (trajP L P1_0 P2_0 K)
        (trajP L (P1_alt a) (P2_alt a) K) ≤ C_KL) :
    ∃ a_star : A, gap * ((K : ℝ) - expP L (P1_alt a_star) (P2_alt a_star) K a_star) ≥ gap * (K : ℝ) * (1 / 2 - sqrt (C_KL / (2 * (Fintype.card A : ℝ)))) := by
  set M : ℝ := (Fintype.card A : ℝ)
  have hM_ge2 : (2 : ℝ) ≤ M := by dsimp only [M]; exact_mod_cast hM
  have hM_pos : 0 < M := by linarith
  haveI : Nonempty A := Fintype.card_pos_iff.mp (by omega); have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K; let P0 := trajP L P1_0 P2_0 K; let Pa := fun a : A => trajP L (P1_alt a) (P2_alt a) K
  have hP0 : IsProb P0 := traj_prob L hP1_0 hP2_0 K; have hPa : ∀ a, IsProb (Pa a) := fun a => traj_prob L (hP1_alt a) (fun b => ⟨llt (hP2_alt a b).1, llt (hP2_alt a b).2⟩) K
  have hdiff : ∀ a : A, expP L (P1_alt a) (P2_alt a) K a - expP L P1_0 P2_0 K a ≤ (K : ℝ) * sqrt ((1 / 2 : ℝ) * klDiv P0 (Pa a)) := by
    intro a; have htv_b := tv_expectation_bound (hPa a) hP0 (pullCount_nonneg a K) (pullCount_le a K)
    have hsub_eq : expP L (P1_alt a) (P2_alt a) K a - expP L P1_0 P2_0 K a = ∑ h : Hist Y A K, (Pa a h - P0 h) * pullC a K h := by
      unfold expP; rw [← sum_sub_distrib]; exact scr rfl (fun h _ => by ring)
    have htv_symm : tvDist (Pa a) P0 = tvDist P0 (Pa a) := by unfold tvDist; congr 1; exact scr rfl (fun h _ => abs_sub_comm _ _)
    have hpin := pinsker_general_ac hP0 (hPa a) (trajProb_ac L (hP1_alt a) (hac1 a) (hP2_alt a) K); have htv_nn : 0 ≤ tvDist P0 (Pa a) := mn (by norm_num) (sge (fun _ _ => abs_nonneg _))
    have htv_le : tvDist P0 (Pa a) ≤ sqrt ((1 / 2 : ℝ) * klDiv P0 (Pa a)) := by rw [← sqrt_sq htv_nn]; exact sqrt_le_sqrt (by linarith)
    rw [hsub_eq, ← htv_symm] at *
    exact le_trans htv_b (ml (by rwa [htv_symm]) hK_nn)
  have hsum_sqrt : ∑ a : A, sqrt ((1 / 2 : ℝ) * klDiv P0 (Pa a)) ≤ sqrt (M * ((1 / 2 : ℝ) * C_KL)) := by
    have hcs := sq_sum_le_card_mul_sum_sq' (fun a : A => sqrt ((1 / 2 : ℝ) * klDiv P0 (Pa a)))
    have hkl_nn : ∀ a : A, 0 ≤ klDiv P0 (Pa a) := fun a => kl_nonneg hP0 (hPa a) (trajProb_ac L (hP1_alt a) (hac1 a) (hP2_alt a) K)
    have hsq_eq : ∑ a : A, sqrt ((1 / 2 : ℝ) * klDiv P0 (Pa a)) ^ 2 = (1 / 2 : ℝ) * ∑ a : A, klDiv P0 (Pa a) := by
      rw [mul_sum]; exact scr rfl (fun a _ => sq_sqrt (by linarith [hkl_nn a]))
    rw [hsq_eq] at hcs; have hle_sq : (∑ a : A, sqrt ((1 / 2 : ℝ) * klDiv P0 (Pa a))) ^ 2 ≤ M * ((1 / 2 : ℝ) * C_KL) := le_trans hcs (ml (by linarith) (llt hM_pos))
    rw [← sqrt_sq (sge (fun _ _ => sqrt_nonneg _))]
    exact sqrt_le_sqrt hle_sq
  have hsum_pulls : ∑ a : A, expP L (P1_alt a) (P2_alt a) K a ≤ (K : ℝ) + (K : ℝ) * sqrt (M * ((1 / 2 : ℝ) * C_KL)) := by
    have h0 := sls (fun a (_ : a ∈ univ) => hdiff a)
    rw [sum_sub_distrib, expPulls_sum L hP1_0 hP2_0 K, ← mul_sum] at h0; linarith [ml hsum_sqrt hK_nn]
  have hsqrt_div : sqrt (M * ((1 / 2 : ℝ) * C_KL)) / M = sqrt (C_KL / (2 * M)) := by
    calc sqrt (M * ((1 / 2 : ℝ) * C_KL)) / M
        = sqrt (M * ((1 / 2 : ℝ) * C_KL)) / sqrt (M ^ 2) := by rw [sqrt_sq (llt hM_pos)]
      _ = sqrt (M * ((1 / 2 : ℝ) * C_KL) / M ^ 2) := (sqrt_div (by positivity) _).symm
      _ = sqrt (C_KL / (2 * M)) := by congr 1; field_simp [ngt hM_pos]
  have havg_reg : M * (gap * (K : ℝ) * (1 / 2 - sqrt (C_KL / (2 * M)))) ≤ ∑ a : A, gap * ((K : ℝ) - expP L (P1_alt a) (P2_alt a) K a) := by
    have hsum_eq : ∑ a : A, gap * ((K : ℝ) - expP L (P1_alt a) (P2_alt a) K a) = gap * (M * (K : ℝ) - ∑ a : A, expP L (P1_alt a) (P2_alt a) K a) := by rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    rw [hsum_eq]
    have hM_half : (K : ℝ) ≤ (1 / 2 : ℝ) * (M * (K : ℝ)) := by linarith [mr hM_ge2 hK_nn]
    have hmul_sqrt : M * ((K : ℝ) * sqrt (C_KL / (2 * M))) = (K : ℝ) * sqrt (M * ((1 / 2 : ℝ) * C_KL)) := by rw [← hsqrt_div]; field_simp [ngt hM_pos]
    have hcore : M * ((K : ℝ) * (1 / 2 - sqrt (C_KL / (2 * M)))) ≤ M * (K : ℝ) - ∑ a : A, expP L (P1_alt a) (P2_alt a) K a := by linarith
    linarith [ml hcore hgap]
  by_contra hnone; push_neg at hnone
  have hlt : ∑ a : A, gap * ((K : ℝ) - expP L (P1_alt a) (P2_alt a) K a) < ∑ _a : A, gap * (K : ℝ) * (1 / 2 - sqrt (C_KL / (2 * M))) := sum_lt_sum_of_nonempty univ_nonempty (fun a _ => hnone a)
  rw [sum_const, card_univ, nsmul_eq_mul] at hlt; linarith
lemma vtr_minimax {d : ℕ} {A : Type} [Fintype A] [DecidableEq A] (K : ℕ) (hK : 1 ≤ K) (hM : 2 ≤ Fintype.card A) (L : ProbeLearner d Unit A) (P1_alt : A → Cube d → ℝ) (hP1_alt : ∀ a, IsProb (P1_alt a)) (hac1 : ∀ a x, p0Cube d x ≠ 0 → 0 < P1_alt a x) : let M : ℝ := (Fintype.card A : ℝ); let Δ : ℝ := min (1 / 4 : ℝ) ((sqrt 3 / 8) * sqrt (M / (K : ℝ))); 0 < Δ ∧ Δ ≤ 1 / 4 ∧ ∃ a_star : A, min ((K : ℝ) / 16) ((sqrt 3 / 32) * sqrt (M * (K : ℝ))) ≤ Δ * ((K : ℝ) - expP L (P1_alt a_star)
          (fun a => (1 / 2 : ℝ) + Δ * if a = a_star then 1 else 0) K a_star) := by
  dsimp only; set M : ℝ := (Fintype.card A : ℝ); set Δ : ℝ := min (1 / 4 : ℝ) ((sqrt 3 / 8) * sqrt (M / (K : ℝ))); have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_pos : 0 < M := by dsimp only [M]; exact Nat.cast_pos.mpr (by omega)
  have hΔ_pos : 0 < Δ := lt_min (by norm_num) (mp (by positivity) (sqrt_pos.mpr (dp hM_pos hK_pos))); have hΔ_le : Δ ≤ 1 / 4 := min_le_left _ _
  refine ⟨hΔ_pos, hΔ_le, ?_⟩
  let P2_alt : A → A → ℝ := fun a_star a => (1 / 2 : ℝ) + Δ * if a = a_star then 1 else 0
  have hP2_alt : ∀ a_star a, 0 < P2_alt a_star a ∧ P2_alt a_star a < 1 := fun a_star a => by dsimp only [P2_alt]; split_ifs <;> constructor <;> linarith
  have hkl_each : ∀ a_star : A, klDiv (trajP L (p0Cube d) (fun _ => 1 / 2) K)
        (trajP L (P1_alt a_star) (P2_alt a_star) K) ≤
      (8 / 3 : ℝ) * Δ ^ 2 * expP L (p0Cube d) (fun _ => 1 / 2) K a_star := by
    intro a_star; rw [traj_kl_chain L (p0_prob d) (hP1_alt a_star) (hac1 a_star)
      (fun _ => ⟨by norm_num, by norm_num⟩) (hP2_alt a_star) K]
    have hstage1 : ∑ t ∈ range K, ∑ h : Hist Unit A t, trajP L (p0Cube d) (fun _ => 1 / 2) t h * klDiv (pushf (L.probe t h) (p0Cube d))
            (pushf (L.probe t h) (P1_alt a_star)) = 0 :=
      sez (fun t _ => sez (fun h _ => by rw [kl_pushf_unit _ (p0_prob d) (hP1_alt a_star), mul_zero]))
    rw [hstage1, zero_add]
    have hsingle : ∑ a : A, expP L (p0Cube d) (fun _ => 1 / 2) K a * klBer (1 / 2) (P2_alt a_star a) = expP L (p0Cube d) (fun _ => 1 / 2) K a_star * klBer (1 / 2) (1 / 2 + Δ) := by
      rw [sum_eq_single a_star]
      · dsimp only [P2_alt]; simp only [↓reduceIte, mul_one]
      · intro a _ ha
        have hkl0 : klBer (1 / 2) (P2_alt a_star a) = 0 := by dsimp only [P2_alt]; unfold klBer klTerm; simp [ha]
        rw [hkl0, mul_zero]
      · intro h; exact absurd (mem_univ a_star) h
    rw [hsingle]; have hkl_ub := (lemma1_2_reverse_bernoulli_kl.2 Δ (llt hΔ_pos) hΔ_le).2
    have hep_nn : 0 ≤ expP L (p0Cube d) (fun _ => 1 / 2) K a_star := sge (fun h _ => mn
        ((traj_prob L (p0_prob d)
          (fun _ => ⟨by norm_num, by norm_num⟩) K).1 h) (pullCount_nonneg a_star K h))
    linarith [ml hkl_ub hep_nn]
  have hkl_sum : ∑ a_star : A, klDiv (trajP L (p0Cube d) (fun _ => 1 / 2) K)
        (trajP L (P1_alt a_star) (P2_alt a_star) K) ≤
      (8 / 3 : ℝ) * Δ ^ 2 * (K : ℝ) := by
    calc ∑ a_star : A, klDiv (trajP L (p0Cube d) (fun _ => 1 / 2) K)
            (trajP L (P1_alt a_star) (P2_alt a_star) K)
        ≤ ∑ a_star : A, (8 / 3 : ℝ) * Δ ^ 2 * expP L (p0Cube d) (fun _ => 1 / 2) K a_star := sls (fun a_star _ => hkl_each a_star)
      _ = (8 / 3 : ℝ) * Δ ^ 2 * (K : ℝ) := by
          rw [← mul_sum, expPulls_sum L (p0_prob d)
            (fun _ => ⟨by norm_num, by norm_num⟩) K]
  obtain ⟨a_star, hreg⟩ := arm_minimax L (p0Cube d) P1_alt
    (fun _ => 1 / 2) P2_alt (p0_prob d) hP1_alt hac1
    (fun _ => ⟨by norm_num, by norm_num⟩) hP2_alt K Δ ((8 / 3 : ℝ) * Δ ^ 2 * (K : ℝ))
    (llt hΔ_pos) hM (by positivity) hkl_sum
  refine ⟨a_star, ?_⟩
  have hsqrt_le : sqrt ((8 / 3 : ℝ) * Δ ^ 2 * (K : ℝ) / (2 * M)) ≤ 1 / 4 := by
    have hΔ_sq : Δ ^ 2 ≤ (3 / 64 : ℝ) * (M / (K : ℝ)) := by
      have h1 := pow_le_pow_left₀ (llt hΔ_pos) (min_le_right _ _) 2
      have h2 : ((sqrt 3 / 8) * sqrt (M / (K : ℝ))) ^ 2 = (3 / 64 : ℝ) * (M / (K : ℝ)) := by
        rw [mul_pow, div_pow, sq_sqrt (by norm_num), sq_sqrt (llt (dp hM_pos hK_pos))]; norm_num
      linarith
    have harg : (8 / 3 : ℝ) * Δ ^ 2 * (K : ℝ) / (2 * M) ≤ (1 / 4 : ℝ) ^ 2 := by
      have hmul : (8 / 3 : ℝ) * Δ ^ 2 * (K : ℝ) ≤ (8 / 3 : ℝ) * ((3 / 64 : ℝ) * (M / (K : ℝ))) * (K : ℝ) := mr (ml hΔ_sq (by norm_num)) (llt hK_pos)
      have hsimp : (8 / 3 : ℝ) * ((3 / 64 : ℝ) * (M / (K : ℝ))) * (K : ℝ) = M / 8 := by field_simp [ngt hK_pos]; ring
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * M)]; linarith
    calc sqrt ((8 / 3 : ℝ) * Δ ^ 2 * (K : ℝ) / (2 * M))
        ≤ sqrt ((1 / 4 : ℝ) ^ 2) := sqrt_le_sqrt harg
      _ = 1 / 4 := sqrt_sq (by norm_num)
  have hstep : Δ * (K : ℝ) / 4 ≤ Δ * (K : ℝ) * (1 / 2 - sqrt ((8 / 3 : ℝ) * Δ ^ 2 * (K : ℝ) / (2 * M))) := by
    linarith [ml
      (show (1 / 4 : ℝ) ≤ 1 / 2 - sqrt ((8 / 3 : ℝ) * Δ ^ 2 * (K : ℝ) / (2 * M)) by linarith) (mn (llt hΔ_pos) (llt hK_pos))]
  have hmin_eq : Δ * (K : ℝ) / 4 = min ((K : ℝ) / 16) ((sqrt 3 / 32) * sqrt (M * (K : ℝ))) := by
    dsimp only [Δ]; rw [min_mul_of_nonneg _ _ (llt hK_pos), min_div_of_pos (by norm_num : (0 : ℝ) < 4)]; congr 1
    · ring
    · have hsqrt_mk : sqrt (M / (K : ℝ)) * (K : ℝ) = sqrt (M * (K : ℝ)) := by
        rw [sqrt_div (llt hM_pos), sqrt_mul (llt hM_pos)]; field_simp [ngt (sqrt_pos.mpr hK_pos)]; exact (sq_sqrt (llt hK_pos)).symm
      calc (sqrt 3 / 8) * sqrt (M / (K : ℝ)) * (K : ℝ) / 4
          = (sqrt 3 / 32) * (sqrt (M / (K : ℝ)) * (K : ℝ)) := by ring
        _ = (sqrt 3 / 32) * sqrt (M * (K : ℝ)) := by rw [hsqrt_mk]
  linarith
end AdaptiveProtocol
/-! ## Section 5: Theorem 1 — Exponential Separation on `P_lock(d)` -/
section Theorem1Lock
def lockP1 {d : ℕ} (θ x : Cube d) : ℝ := if x = θ then 1 else 0
def lockBSC {d : ℕ} (p : ℝ) (θ x : Cube d) : ℝ := ∏ j : Fin d, if x j = θ j then 1 - p else p
noncomputable def lockP2 {d : ℕ} (Δ : ℝ) (θ : Cube d) (a : Cube d) : ℝ := (1 / 2 : ℝ) + Δ * if a = θ then 1 else 0
noncomputable def lockV2Star {d : ℕ} (Δ : ℝ) (θ : Cube d) (_x : Cube d) : ℝ := univ.sup' univ_nonempty (fun a : Cube d => lockP2 Δ θ a)
lemma lockP1_isProbDist {d : ℕ} (θ : Cube d) : IsProb (lockP1 θ) := ⟨fun x => by unfold lockP1; split_ifs <;> norm_num, by simp [lockP1]⟩
lemma lockP1BSC_isProbDist {d : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (θ : Cube d) : IsProb (lockBSC p θ) := by
  refine ⟨fun x => prod_nonneg (fun j _ => by split_ifs <;> linarith), ?_⟩
  unfold lockBSC; rw [← prod_sum (fun j b => if b = θ j then 1 - p else p)]
  exact prod_eq_one (fun j _ => by cases θ j <;> simp)
def prop1_2_lock_bellman_and_vtr_residual_stmt : Prop := (∀ {d : ℕ} {Δ : ℝ}, 0 ≤ Δ → ∀ (θ x : Cube d), lockV2Star Δ θ x = 1 / 2 + Δ) ∧ (∀ {d : ℕ} (P1 : Cube d → ℝ) (c : ℝ) (s2 : Cube d), ∑ x : Cube d, P1 x = 1 → (∑ x : Cube d, P1 x * c) - c = 0 ∧ (∀ (θ : Cube d) (p : ℝ), 0 ≤ p → p ≤ 1 → IsProb (lockP1 θ) ∧ IsProb (lockBSC p θ) ∧ (0 < lockP1 θ s2 ↔ s2 = θ)))
theorem prop1_2_lock_bellman_and_vtr_residual : prop1_2_lock_bellman_and_vtr_residual_stmt := by
  refine ⟨?_, ?_⟩
  · intro d Δ hΔ θ x; unfold lockV2Star
    apply le_antisymm
    · exact sup'_le _ _ (fun a _ => by unfold lockP2; split_ifs <;> linarith)
    · simpa [lockP2] using le_sup' (f := fun a => lockP2 Δ θ a) (mem_univ θ)
  · intro d P1 c s2 hsum
    refine ⟨by rw [← sum_mul, hsum, one_mul, sub_self], fun θ p hp0 hp1 => ⟨lockP1_isProbDist θ, lockP1BSC_isProbDist hp0 hp1 θ, by unfold lockP1; by_cases h : s2 = θ <;> simp [h]⟩⟩
abbrev LockQuery (d : ℕ) := Unit ⊕ (Cube d × Cube d)
noncomputable def lockF {d : ℕ} (Δ : ℝ) (θ : Cube d) : LockQuery d → ℝ
  | Sum.inl () => 1 / 2 + Δ
  | Sum.inr (_, a) => lockP2 Δ θ a
def lockFCls (d : ℕ) (Δ : ℝ) : Set (LockQuery d → ℝ) := {f | ∃ θ : Cube d, f = lockF Δ θ}
def IsEpsInd {X : Type*} (F : Set (X → ℝ)) (ε : ℝ) {n : ℕ} (pref : Fin n → X) (z : X) : Prop :=
  ∃ f ∈ F, ∃ g ∈ F, sqrt (∑ i : Fin n, (f (pref i) - g (pref i)) ^ 2) ≤ ε ∧ ε < |f z - g z|
def IsEludSeq {X : Type*} (F : Set (X → ℝ)) (ε : ℝ) (L : ℕ) (seq : Fin L → X) : Prop := ∃ ε' : ℝ, ε ≤ ε' ∧ ∀ t : Fin L, IsEpsInd F ε' (fun i : Fin t.1 => seq ⟨i.1, Nat.lt_trans i.2 t.2⟩) (seq t)
def prop1_2_lock_exact_eluder_dimension_stmt : Prop := ∀ (d : ℕ), 1 ≤ d → ∀ {Δ ε : ℝ}, 0 < Δ → 0 < ε → (ε < Δ → (∃ seq : Fin (2 ^ d - 1) → LockQuery d, IsEludSeq (lockFCls d Δ) ε (2 ^ d - 1) seq) ∧ (∀ (L : ℕ) (seq : Fin L → LockQuery d), IsEludSeq (lockFCls d Δ) ε L seq → L ≤ 2 ^ d - 1)) ∧ (Δ ≤ ε → ∀ (L : ℕ) (seq : Fin L → LockQuery d), IsEludSeq (lockFCls d Δ) ε L seq → L = 0)
theorem prop1_2_lock_exact_eluder_dimension : prop1_2_lock_exact_eluder_dimension_stmt := by
  intro d hd Δ ε hΔ hε; have hM_ge2 : 2 ≤ 2 ^ d := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hd)
  have hdiff_le : ∀ (θ₁ θ₂ : Cube d) (q : LockQuery d),
      |lockF Δ θ₁ q - lockF Δ θ₂ q| ≤ Δ := by
    intro θ₁ θ₂ q
    cases q with
    | inl u => simp [lockF, llt hΔ]
    | inr xa =>
      rcases xa with ⟨x, a⟩
      dsimp only [lockF, lockP2]
      by_cases h1 : a = θ₁ <;> by_cases h2 : a = θ₂
      · rw [if_pos h1, if_pos h2, sub_self, abs_zero]; exact llt hΔ
      · rw [if_pos h1, if_neg h2]; simp [abs_of_pos hΔ]
      · rw [if_neg h1, if_pos h2]; simp [abs_of_pos hΔ]
      · rw [if_neg h1, if_neg h2, sub_self, abs_zero]; exact llt hΔ
  constructor
  · intro hεΔ
    constructor
    · let e : Cube d ≃ Fin (2 ^ d) := Fintype.equivFinOfCardEq (card_cube d)
      let x0 : Cube d := fun _ => false
      let seq : Fin (2 ^ d - 1) → LockQuery d := fun t => Sum.inr (x0, e.symm ⟨t.1, by omega⟩)
      refine ⟨seq, ε, le_rfl, fun t => ?_⟩
      let θ1 : Cube d := e.symm ⟨t.1, by omega⟩; let θ2 : Cube d := e.symm ⟨2 ^ d - 1, by omega⟩
      refine ⟨lockF Δ θ1, ⟨θ1, rfl⟩, lockF Δ θ2, ⟨θ2, rfl⟩, ?_, ?_⟩
      · have hzero : ∑ i : Fin t.1, (lockF Δ θ1 (seq ⟨i.1, Nat.lt_trans i.2 t.2⟩) - lockF Δ θ2 (seq ⟨i.1, Nat.lt_trans i.2 t.2⟩)) ^ 2 = 0 := sez (fun i _ => by
            have hne1 : e.symm ⟨i.1, by omega⟩ ≠ θ1 := fun heq => by
              have := congrArg (fun z => (e z).1) heq
              simp only [θ1, Equiv.apply_symm_apply] at this; omega
            have hne2 : e.symm ⟨i.1, by omega⟩ ≠ θ2 := fun heq => by
              have := congrArg (fun z => (e z).1) heq
              simp only [θ2, Equiv.apply_symm_apply] at this; omega
            simp [seq, lockF, lockP2, hne1, hne2])
        rw [hzero, sqrt_zero]; exact llt hε
      · have hne : θ1 ≠ θ2 := fun heq => by
          have := congrArg (fun z => (e z).1) heq
          simp only [θ1, θ2, Equiv.apply_symm_apply] at this; omega
        have hval : |lockF Δ θ1 (seq t) - lockF Δ θ2 (seq t)| = Δ := by change |(1 / 2 + Δ * if θ1 = θ1 then 1 else 0) - (1 / 2 + Δ * if θ1 = θ2 then 1 else 0)| = Δ; simp only [↓reduceIte, hne, mul_one, mul_zero, add_zero, add_sub_cancel_left, abs_of_pos hΔ]
        rw [hval]; exact hεΔ
    · intro L seq ⟨ε', hεε', hseq⟩
      have hε'_pos : 0 < ε' := lt_of_lt_of_le hε hεε'
      have hstage2 : ∀ t : Fin L, ∃ x a, seq t = Sum.inr (x, a) := fun t => by
        obtain ⟨_, ⟨θ1, rfl⟩, _, ⟨θ2, rfl⟩, _, hgt⟩ := hseq t
        cases hq : seq t with
        | inl u => rw [hq] at hgt; simp [lockF] at hgt; linarith
        | inr xa => exact ⟨xa.1, xa.2, rfl⟩
      let actOf : Fin L → Cube d := fun t =>
        match seq t with | Sum.inl () => fun _ => false | Sum.inr (_, a) => a
      have hact_eq : ∀ θ (t : Fin L), lockF Δ θ (seq t) = lockP2 Δ θ (actOf t) := fun θ t => by obtain ⟨x, a, hq⟩ := hstage2 t; simp [hq, actOf, lockF]
      have hno_repeat : ∀ s t : Fin L, s.1 < t.1 → actOf s ≠ actOf t := by
        intro s t hlt hst; obtain ⟨_, ⟨θ1, rfl⟩, _, ⟨θ2, rfl⟩, hpref, hgt⟩ := hseq t
        have hsingle : (lockF Δ θ1 (seq s) - lockF Δ θ2 (seq s)) ^ 2 ≤ ∑ i : Fin t.1, (lockF Δ θ1 (seq ⟨i.1, Nat.lt_trans i.2 t.2⟩) - lockF Δ θ2 (seq ⟨i.1, Nat.lt_trans i.2 t.2⟩)) ^ 2 := single_le_sum (f := fun i : Fin t.1 =>
            (lockF Δ θ1 (seq ⟨i.1, Nat.lt_trans i.2 t.2⟩) - lockF Δ θ2 (seq ⟨i.1, Nat.lt_trans i.2 t.2⟩)) ^ 2) (fun _ _ => sqn _) (mem_univ ⟨s.1, hlt⟩)
        have heq_st : |lockF Δ θ1 (seq t) - lockF Δ θ2 (seq t)| =
            |lockF Δ θ1 (seq s) - lockF Δ θ2 (seq s)| := by
          rw [hact_eq θ1 t, hact_eq θ2 t, hact_eq θ1 s, hact_eq θ2 s, hst]
        have hle_sqrt : |lockF Δ θ1 (seq s) - lockF Δ θ2 (seq s)| ≤ sqrt (∑ i : Fin t.1, (lockF Δ θ1 (seq ⟨i.1, Nat.lt_trans i.2 t.2⟩) - lockF Δ θ2 (seq ⟨i.1, Nat.lt_trans i.2 t.2⟩)) ^ 2) := by rw [← sqrt_sq_eq_abs]; exact sqrt_le_sqrt hsingle
        linarith
      have hinj : Function.Injective actOf := fun s t hst => by
        by_contra hne
        rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact hno_repeat s t hlt hst
        · exact hno_repeat t s hgt hst.symm
      have hL_le : L ≤ 2 ^ d := by
        have := Fintype.card_le_of_injective actOf hinj; rwa [Fintype.card_fin, card_cube] at this
      by_contra hgt_M
      have hL_eq : L = 2 ^ d := by omega
      subst hL_eq
      have hbij : Function.Bijective actOf := (Fintype.bijective_iff_injective_and_card actOf).mpr
          ⟨hinj, by rw [Fintype.card_fin, card_cube]⟩
      let t_last : Fin (2 ^ d) := ⟨2 ^ d - 1, by omega⟩; obtain ⟨_, ⟨θ1, rfl⟩, _, ⟨θ2, rfl⟩, hpref, hgt⟩ := hseq t_last
      rw [hact_eq θ1 t_last, hact_eq θ2 t_last] at hgt; have hθ_ne : θ1 ≠ θ2 := fun h => by subst h; simp at hgt; linarith
      have hone_eq : actOf t_last = θ1 ∨ actOf t_last = θ2 := by
        by_contra hneither; push_neg at hneither; simp [lockP2, hneither.1, hneither.2] at hgt; linarith
      have hε'_lt_Δ : ε' < Δ := by
        have hle := hdiff_le θ1 θ2 (seq t_last); rw [hact_eq θ1 t_last, hact_eq θ2 t_last] at hle; linarith
      have hex_s : ∃ s : Fin t_last.1,
          |lockF Δ θ1 (seq ⟨s.1, Nat.lt_trans s.2 t_last.2⟩) - lockF Δ θ2 (seq ⟨s.1, Nat.lt_trans s.2 t_last.2⟩)| = Δ := by
        rcases hone_eq with h1 | h2
        · obtain ⟨s0, hs0⟩ := hbij.2 θ2
          have hs0_lt : s0.1 < t_last.1 := by
            have := Fin.val_ne_of_ne (fun heq : s0 = t_last => hθ_ne (by rw [← h1, ← heq, hs0]))
            dsimp only [t_last] at this ⊢; omega
          refine ⟨⟨s0.1, hs0_lt⟩, ?_⟩
          have hfin : (⟨s0.1, Nat.lt_trans hs0_lt t_last.2⟩ : Fin (2 ^ d)) = s0 := Fin.ext rfl
          rw [hfin, hact_eq θ1 s0, hact_eq θ2 s0, hs0]; unfold lockP2; simp only [Ne.symm hθ_ne, ↓reduceIte, mul_zero, add_zero, mul_one, sub_add_cancel_left, abs_neg, abs_of_pos hΔ]
        · obtain ⟨s0, hs0⟩ := hbij.2 θ1
          have hs0_lt : s0.1 < t_last.1 := by
            have := Fin.val_ne_of_ne (fun heq : s0 = t_last => hθ_ne (by rw [← h2, ← heq, hs0]))
            dsimp only [t_last] at this ⊢; omega
          refine ⟨⟨s0.1, hs0_lt⟩, ?_⟩
          have hfin : (⟨s0.1, Nat.lt_trans hs0_lt t_last.2⟩ : Fin (2 ^ d)) = s0 := Fin.ext rfl
          rw [hfin, hact_eq θ1 s0, hact_eq θ2 s0, hs0]; unfold lockP2; simp only [hθ_ne, ↓reduceIte, mul_one, mul_zero, add_zero, add_sub_cancel_left, abs_of_pos hΔ]
      obtain ⟨s, hs⟩ := hex_s
      have hsingle : (lockF Δ θ1 (seq ⟨s.1, Nat.lt_trans s.2 t_last.2⟩) - lockF Δ θ2 (seq ⟨s.1, Nat.lt_trans s.2 t_last.2⟩)) ^ 2 ≤ ∑ i : Fin t_last.1, (lockF Δ θ1 (seq ⟨i.1, Nat.lt_trans i.2 t_last.2⟩) - lockF Δ θ2 (seq ⟨i.1, Nat.lt_trans i.2 t_last.2⟩)) ^ 2 := single_le_sum (f := fun i : Fin t_last.1 =>
          (lockF Δ θ1 (seq ⟨i.1, Nat.lt_trans i.2 t_last.2⟩) - lockF Δ θ2 (seq ⟨i.1, Nat.lt_trans i.2 t_last.2⟩)) ^ 2) (fun _ _ => sqn _) (mem_univ s)
      have hΔ_le : Δ ≤ sqrt (∑ i : Fin t_last.1, (lockF Δ θ1 (seq ⟨i.1, Nat.lt_trans i.2 t_last.2⟩) - lockF Δ θ2 (seq ⟨i.1, Nat.lt_trans i.2 t_last.2⟩)) ^ 2) :=
        calc Δ = |lockF Δ θ1 (seq ⟨s.1, Nat.lt_trans s.2 t_last.2⟩) - lockF Δ θ2 (seq ⟨s.1, Nat.lt_trans s.2 t_last.2⟩)| := hs.symm
          _ = sqrt ((lockF Δ θ1 (seq ⟨s.1, Nat.lt_trans s.2 t_last.2⟩) - lockF Δ θ2 (seq ⟨s.1, Nat.lt_trans s.2 t_last.2⟩)) ^ 2) := (sqrt_sq_eq_abs _).symm
          _ ≤ sqrt (∑ i : Fin t_last.1, (lockF Δ θ1 (seq ⟨i.1, Nat.lt_trans i.2 t_last.2⟩) - lockF Δ θ2 (seq ⟨i.1, Nat.lt_trans i.2 t_last.2⟩)) ^ 2) := sqrt_le_sqrt hsingle
      linarith
  · intro hΔε L seq ⟨ε', hεε', hseq⟩
    by_contra hL0; obtain ⟨_, ⟨θ1, rfl⟩, _, ⟨θ2, rfl⟩, _, hgt⟩ := hseq ⟨0, Nat.pos_of_ne_zero hL0⟩; linarith [hdiff_le θ1 θ2 (seq ⟨0, Nat.pos_of_ne_zero hL0⟩)]
def hammD {d : ℕ} (θ₁ θ₂ : Cube d) : ℕ := (univ.filter (fun j : Fin d => θ₁ j ≠ θ₂ j)).card
def theorem1_1_lock_obs_mle_bounds_stmt : Prop := (∀ {d : ℕ} {Δ : ℝ} (θ_star a1 : Cube d) (K : ℕ), 0 ≤ Δ → Δ ≤ 1 / 4 → (∀ s1 : Cube d, 0 < lockP1 θ_star s1 → s1 = θ_star) ∧ (∑ k ∈ range K, (lockP2 Δ θ_star θ_star - lockP2 Δ θ_star (if k = 0 then a1 else θ_star))) ≤ 1 / 4) ∧ (∀ {d : ℕ} {p : ℝ} (θ₁ θ₂ : Cube d), 0 < p → p < 1 / 2 → klDiv (lockBSC p θ₁) (lockBSC p θ₂) = (hammD θ₁ θ₂ : ℝ) * klBer (1 - p) p ∧ 2 * (hammD θ₁ θ₂ : ℝ) * (1 - 2 * p) ^ 2 ≤ klDiv (lockBSC p θ₁) (lockBSC p θ₂) ∧ (∀ m : ℕ, (2 * sqrt (p * (1 - p))) ^ m ≤ exp (-((m : ℝ) * (1 - 2 * p) ^ 2 / 2))))
theorem theorem1_1_lock_obs_mle_bounds : theorem1_1_lock_obs_mle_bounds_stmt := by
  refine ⟨?_, ?_⟩
  · intro d Δ θ_star a1 K hΔ0 hΔ1
    refine ⟨fun s1 hs1 => by unfold lockP1 at hs1; split_ifs at hs1 with h; exact h; linarith, ?_⟩
    cases K with
    | zero => simp
    | succ K' =>
      rw [sum_range_succ']; have hrest : ∑ k ∈ range K', (lockP2 Δ θ_star θ_star - lockP2 Δ θ_star (if k + 1 = 0 then a1 else θ_star)) = 0 := sez (fun k _ => by simp)
      rw [hrest, zero_add]; unfold lockP2
      by_cases h : a1 = θ_star
      · simp [h]
      · simp [h]; linarith
  · intro d p θ₁ θ₂ hp0 hp1
    have h1p : 0 < 1 - p := by linarith
    let bitP : Cube d → Cube d → Fin d → ℝ := fun θ x j => if x j = θ j then 1 - p else p
    have hkl_pos : ∀ x, 0 < lockBSC p θ₁ x := fun x => prod_pos (fun j _ => by split_ifs <;> linarith)
    have hfactor : ∀ x, log (lockBSC p θ₁ x / lockBSC p θ₂ x) = ∑ j : Fin d, log (bitP θ₁ x j / bitP θ₂ x j) := fun x => by
      unfold lockBSC; rw [← prod_div_distrib]
      exact log_prod (s := univ) (f := fun j : Fin d => bitP θ₁ x j / bitP θ₂ x j)
        (fun j _ => by dsimp only [bitP]; split_ifs <;> exact ngt (dp (by linarith) (by linarith)))
    have hkl_eq : klDiv (lockBSC p θ₁) (lockBSC p θ₂) = (hammD θ₁ θ₂ : ℝ) * klBer (1 - p) p := by
      unfold klDiv klTerm
      have hterm : ∀ x, (if lockBSC p θ₁ x = 0 then 0 else
            lockBSC p θ₁ x * log (lockBSC p θ₁ x / lockBSC p θ₂ x)) =
          ∑ j : Fin d, lockBSC p θ₁ x * log (bitP θ₁ x j / bitP θ₂ x j) := fun x => by
        simp only [ngt (hkl_pos x), ↓reduceIte, hfactor x, mul_sum]
      simp_rw [hterm]; rw [sum_comm]
      have hcoord : ∀ j : Fin d, ∑ x : Cube d, lockBSC p θ₁ x * log (bitP θ₁ x j / bitP θ₂ x j) = if θ₁ j ≠ θ₂ j then klBer (1 - p) p else 0 := by
        intro j; by_cases hjj : θ₁ j = θ₂ j
        · simp only [hjj, ne_eq, not_true_eq_false, ↓reduceIte]
          refine sez (fun x _ => ?_)
          have hpos_j : bitP θ₂ x j ≠ 0 := by dsimp [bitP]; split_ifs <;> linarith
          have hbe : bitP θ₁ x j = bitP θ₂ x j := by simp [bitP, hjj]
          rw [hbe, div_self hpos_j, log_one, mul_zero]
        · simp only [ne_eq, hjj, not_false_eq_true, ↓reduceIte]
          let e : Cube d ≃ Bool × (∀ i : {i : Fin d // i ≠ j}, Bool) := Equiv.piSplitAt j (fun _ => Bool)
          rw [← Equiv.sum_comp e.symm, sum_prod_type]
          have hsplit : ∀ b r, lockBSC p θ₁ (e.symm (b, r)) = (if b = θ₁ j then 1 - p else p) * ∏ i : {i : Fin d // i ≠ j}, if r i = θ₁ i.1 then 1 - p else p := fun b r => by
            unfold lockBSC; rw [← mul_prod_erase univ _ (mem_univ j)]
            have he0 : e.symm (b, r) j = b := by simp [e]
            rw [he0]; congr 1
            exact prod_bij (fun k hk => ⟨k, (mem_erase.mp hk).1⟩)
              (fun _ _ => mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun i _ => ⟨i.1, mem_erase.mpr ⟨i.2, mem_univ _⟩, rfl⟩)
              (fun k hk => by
                have hne : k ≠ j := (mem_erase.mp hk).1
                have hek : e.symm (b, r) k = r ⟨k, hne⟩ := by simp [e, hne]
                rw [hek])
          have hsum_rest : ∑ r : (∀ i : {i : Fin d // i ≠ j}, Bool), ∏ i : {i : Fin d // i ≠ j}, (if r i = θ₁ i.1 then 1 - p else p) = 1 := by
            rw [← prod_sum (fun (i : {i : Fin d // i ≠ j}) (b : Bool) => if b = θ₁ i.1 then 1 - p else p)]
            exact prod_eq_one (fun i _ => by cases θ₁ i.1 <;> simp)
          have hinner : ∀ b : Bool, ∑ r : (∀ i : {i : Fin d // i ≠ j}, Bool), lockBSC p θ₁ (e.symm (b, r)) * log (bitP θ₁ (e.symm (b, r)) j / bitP θ₂ (e.symm (b, r)) j) = (if b = θ₁ j then 1 - p else p) * log ((if b = θ₁ j then 1 - p else p) / (if b = θ₂ j then 1 - p else p)) := by
            intro b
            have hrewrite : ∀ r, lockBSC p θ₁ (e.symm (b, r)) * log (bitP θ₁ (e.symm (b, r)) j / bitP θ₂ (e.symm (b, r)) j) = ((if b = θ₁ j then 1 - p else p) * log ((if b = θ₁ j then 1 - p else p) / (if b = θ₂ j then 1 - p else p))) * ∏ i : {i : Fin d // i ≠ j}, (if r i = θ₁ i.1 then 1 - p else p) := fun r => by
              have hbj : e.symm (b, r) j = b := by simp [e]
              dsimp only [bitP]; rw [hsplit b r, hbj]; ring
            simp_rw [hrewrite, ← mul_sum, hsum_rest, mul_one]
          simp_rw [hinner, sum_bool]; unfold klBer klTerm; rw [show 1 - (1 - p) = p by ring]; simp only [ngt h1p, ngt hp0, ↓reduceIte]
          cases h1 : θ₁ j <;> cases h2 : θ₂ j
          · exact absurd (h1.trans h2.symm) hjj
          · simp [add_comm]
          · simp
          · exact absurd (h1.trans h2.symm) hjj
      simp_rw [hcoord]; rw [← sum_filter, sum_const, nsmul_eq_mul]; rfl
    refine ⟨hkl_eq, ?_, ?_⟩
    · rw [hkl_eq]
      linarith [ml (lemma1_3_bsc_kl_lower p hp0 hp1).2 (Nat.cast_nonneg (hammD θ₁ θ₂))]
    · intro m
      have h2s_le : 2 * sqrt (p * (1 - p)) ≤ 1 - (1 - 2 * p) ^ 2 / 2 := by
        have hsqrt_id : (sqrt (1 - p) - sqrt p) ^ 2 = 1 - 2 * sqrt (p * (1 - p)) := by
          have hprod : sqrt (1 - p) * sqrt p = sqrt (p * (1 - p)) := by rw [mul_comm, ← sqrt_mul (llt hp0)]
          have hs1 := sq_sqrt (llt h1p); have hs2 := sq_sqrt (llt hp0); nlinarith only [hs1, hs2, hprod]
        have hsum_le : (sqrt (1 - p) + sqrt p) ^ 2 ≤ 2 := by
          have h1 : (sqrt (1 - p) - sqrt p) ^ 2 ≥ 0 := sqn _; have hs1 := sq_sqrt (llt h1p); have hs2 := sq_sqrt (llt hp0); nlinarith only [h1, hs1, hs2]
        have hdiff_sq : (sqrt (1 - p) - sqrt p) ^ 2 * (sqrt (1 - p) + sqrt p) ^ 2 = (1 - 2 * p) ^ 2 := by
          rw [← mul_pow]; congr 1; have hs1 := sq_sqrt (llt h1p); have hs2 := sq_sqrt (llt hp0); nlinarith only [hs1, hs2]
        have hlb : (1 - 2 * p) ^ 2 ≤ (sqrt (1 - p) - sqrt p) ^ 2 * 2 := by rw [← hdiff_sq]; exact ml hsum_le (sqn _)
        linarith
      have h1exp : 2 * sqrt (p * (1 - p)) ≤ exp (-((1 - 2 * p) ^ 2 / 2)) := by linarith [add_one_le_exp (-((1 - 2 * p) ^ 2 / 2))]
      calc (2 * sqrt (p * (1 - p))) ^ m
          ≤ exp (-((1 - 2 * p) ^ 2 / 2)) ^ m := pow_le_pow_left₀ (by positivity) h1exp m
        _ = exp ((m : ℝ) * (-((1 - 2 * p) ^ 2 / 2))) := (exp_nat_mul _ m).symm
        _ = exp (-((m : ℝ) * (1 - 2 * p) ^ 2 / 2)) := by congr 1; ring
def theorem1_2_lock_vtr_minimax_lower_bound_stmt : Prop := ∀ (d K : ℕ), 1 ≤ d → 1 ≤ K → ∀ (L : ProbeLearner d Unit (Cube d)),
      let Δ : ℝ := min (1 / 4 : ℝ) ((sqrt 3 / 8) * sqrt ((2 : ℝ) ^ d / (K : ℝ))); 0 < Δ ∧ Δ ≤ 1 / 4 ∧
      ∃ θ : Cube d, min ((K : ℝ) / 16) ((sqrt 3 / 32) * sqrt ((2 : ℝ) ^ d * (K : ℝ))) ≤ Δ * ((K : ℝ) - expP L (p0Cube d) (lockP2 Δ θ) K θ)
theorem theorem1_2_lock_vtr_minimax_lower_bound : theorem1_2_lock_vtr_minimax_lower_bound_stmt := by
  intro d K hd hK L
  have hM_ge2 : 2 ≤ Fintype.card (Cube d) := by
    rw [card_cube]; exact le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hd)
  have h := vtr_minimax K hK hM_ge2 L (fun _ => p0Cube d)
    (fun _ => p0_prob d) (fun _ _ _ => uWt_pos d)
  have hcard : (Fintype.card (Cube d) : ℝ) = (2 : ℝ) ^ d := by rw [card_cube]; push_cast; rfl
  simpa only [hcard, lockP2] using h
end Theorem1Lock
/-! ## Section 6: Theorems 2 & 3 — Linear Mixture MDP `P_lin(d)` -/
section Theorems2And3LinearMixture
noncomputable def linB1 (d : ℕ) : Fin (d + 1) → Cube d → ℝ := Fin.cases (fun _ => uWt d) (fun j x => uWt d * (1 + rad (x j)))
noncomputable def linB2 (d : ℕ) : Fin (d + 1) → Cube d → Fin d → ℝ := Fin.cases (fun _ _ => 1 / 2) (fun j _ a => 1 / 2 + if a = j then 1 / 2 else 0)
noncomputable def linMix1 (d : ℕ) (θ : Fin (d + 1) → ℝ) (x : Cube d) : ℝ := ∑ j : Fin (d + 1), θ j * linB1 d j x
noncomputable def linM2 (d : ℕ) (θ : Fin (d + 1) → ℝ) (x : Cube d) (a : Fin d) : ℝ := ∑ j : Fin (d + 1), θ j * linB2 d j x a
noncomputable def linV2Star {d : ℕ} [NeZero d] (θ : Fin (d + 1) → ℝ) (x : Cube d) : ℝ := univ.sup' ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩, mem_univ _⟩ (fun a : Fin d => linM2 d θ x a)
def prop2_1_lin_mixture_validity_and_moments_stmt : Prop := ∀ (d : ℕ), (∀ j : Fin (d + 1), IsProb (linB1 d j) ∧ ∀ (x : Cube d) (a : Fin d), 0 ≤ linB2 d j x a ∧ linB2 d j x a ≤ 1) ∧ (∀ (θ : Fin (d + 1) → ℝ), IsProb θ → (∀ x : Cube d, linMix1 d θ x = uWt d * (1 + ∑ j : Fin d, θ j.succ * rad (x j))) ∧ (∀ j : Fin d, ∑ x : Cube d, linMix1 d θ x * rad (x j) = θ j.succ) ∧ (∀ i j : Fin d, i ≠ j → ∑ x : Cube d, linMix1 d θ x * (rad (x i) * rad (x j)) = 0) ∧ (∀ (x : Cube d) (a : Fin d), linM2 d θ x a = 1 / 2 + (1 / 2 : ℝ) * θ a.succ) ∧ (∀ [NeZero d] (x y : Cube d), linV2Star θ x = linV2Star θ y))
theorem prop2_1_lin_mixture_validity_and_moments : prop2_1_lin_mixture_validity_and_moments_stmt := by
  intro d
  constructor
  · intro j
    refine Fin.cases ?_ ?_ j
    · refine ⟨p0_prob d, fun _ _ => ?_⟩
      simp only [linB2, Fin.cases_zero]; constructor <;> norm_num
    · intro k
      have hk : linB1 d k.succ = pTilt d 1 k := by funext x; simp [linB1, pTilt]
      refine ⟨by rw [hk]; exact pTilt_prob (by norm_num) k, fun _ a => ?_⟩
      simp only [linB2, Fin.cases_succ]; split_ifs <;> constructor <;> norm_num
  · intro θ hθ
    have hsum_succ : θ 0 + ∑ j : Fin d, θ j.succ = 1 := by simpa [Fin.sum_univ_succ] using hθ.2
    have hmix1 : ∀ x : Cube d, linMix1 d θ x = uWt d * (1 + ∑ j : Fin d, θ j.succ * rad (x j)) := fun x => by
      unfold linMix1; rw [Fin.sum_univ_succ]; simp only [linB1, Fin.cases_zero, Fin.cases_succ]
      have hterm : ∀ j : Fin d, θ j.succ * (uWt d * (1 + rad (x j))) = uWt d * (θ j.succ + θ j.succ * rad (x j)) := fun j => by ring
      simp_rw [hterm, ← mul_sum, sum_add_distrib]
      calc θ 0 * uWt d + uWt d * ((∑ j : Fin d, θ j.succ) + ∑ j : Fin d, θ j.succ * rad (x j))
          = uWt d * ((θ 0 + ∑ j : Fin d, θ j.succ) + ∑ j : Fin d, θ j.succ * rad (x j)) := by ring
        _ = uWt d * (1 + ∑ j : Fin d, θ j.succ * rad (x j)) := by rw [hsum_succ]
    have hmean : ∀ j : Fin d, ∑ x : Cube d, linMix1 d θ x * rad (x j) = θ j.succ := fun j => by
      simp_rw [hmix1]
      have hsplit : ∀ x : Cube d, uWt d * (1 + ∑ i : Fin d, θ i.succ * rad (x i)) * rad (x j) = uWt d * rad (x j) + uWt d * ∑ i : Fin d, θ i.succ * (rad (x i) * rad (x j)) := fun x => by
        rw [mul_add, mul_one, add_mul]; congr 1; rw [mul_assoc, sum_mul]; congr 1; exact scr rfl (fun i _ => by ring)
      simp_rw [hsplit, sum_add_distrib, ← mul_sum, sum_rad_eq_zero j, mul_zero, zero_add]; rw [sum_comm]
      have hinner : ∀ i : Fin d, ∑ x : Cube d, θ i.succ * (rad (x i) * rad (x j)) = if i = j then θ j.succ * (2 : ℝ) ^ d else 0 := fun i => by
        rw [← mul_sum]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte]
          have hsq : ∀ x : Cube d, rad (x i) * rad (x i) = 1 := fun x => by simpa [sq] using rad_sq (x i)
          simp_rw [hsq, sum_const, card_univ, card_cube, nsmul_eq_mul, mul_one]; push_cast; rfl
        · simp only [hij, ↓reduceIte, sum_rad_mul_eq_zero hij, mul_zero]
      simp_rw [hinner]; simp only [sum_ite_eq', mem_univ, ↓reduceIte]
      calc uWt d * (θ j.succ * (2 : ℝ) ^ d)
          = (uWt d * (2 : ℝ) ^ d) * θ j.succ := by ring
        _ = θ j.succ := by rw [uWt_pow, one_mul]
    have hcross : ∀ i j : Fin d, i ≠ j → ∑ x : Cube d, linMix1 d θ x * (rad (x i) * rad (x j)) = 0 := fun i j hij => by
      simp_rw [hmix1]
      have hsplit : ∀ x : Cube d, uWt d * (1 + ∑ l : Fin d, θ l.succ * rad (x l)) * (rad (x i) * rad (x j)) = uWt d * (rad (x i) * rad (x j)) + uWt d * ∑ l : Fin d, θ l.succ * (rad (x l) * (rad (x i) * rad (x j))) := fun x => by
        rw [mul_add, mul_one, add_mul]; congr 1; rw [mul_assoc, sum_mul]; congr 1; exact scr rfl (fun l _ => by ring)
      simp_rw [hsplit, sum_add_distrib, ← mul_sum, sum_rad_mul_eq_zero hij, mul_zero, zero_add]; rw [sum_comm]
      have hzero : ∑ l : Fin d, ∑ x : Cube d, θ l.succ * (rad (x l) * (rad (x i) * rad (x j))) = 0 := sez (fun l _ => by rw [← mul_sum, sum_rad_triple_eq_zero hij, mul_zero])
      rw [hzero, mul_zero]
    have hmix2 : ∀ (x : Cube d) (a : Fin d), linM2 d θ x a = 1 / 2 + (1 / 2 : ℝ) * θ a.succ := fun x a => by
      unfold linM2; rw [Fin.sum_univ_succ]; simp only [linB2, Fin.cases_zero, Fin.cases_succ]
      have hterm : ∀ j : Fin d, θ j.succ * ((1 / 2 : ℝ) + if a = j then 1 / 2 else 0) = (1 / 2 : ℝ) * θ j.succ + if j = a then (1 / 2 : ℝ) * θ j.succ else 0 := fun j => by
        by_cases h : a = j
        · subst h; simp; ring
        · have h' : j ≠ a := Ne.symm h; simp [h, h']; ring
      simp_rw [hterm, sum_add_distrib, ← mul_sum]; simp only [sum_ite_eq', mem_univ, ↓reduceIte]
      calc θ 0 * (1 / 2 : ℝ) + ((1 / 2 : ℝ) * ∑ j : Fin d, θ j.succ + (1 / 2 : ℝ) * θ a.succ)
          = (1 / 2 : ℝ) * (θ 0 + ∑ j : Fin d, θ j.succ) + (1 / 2 : ℝ) * θ a.succ := by ring
        _ = 1 / 2 + (1 / 2 : ℝ) * θ a.succ := by rw [hsum_succ]; ring
    refine ⟨hmix1, hmean, hcross, hmix2, ?_⟩
    intro _ x y; unfold linV2Star; congr 1; funext a; rw [hmix2 x a, hmix2 y a]
noncomputable def linF1 (d : ℕ) (c : ℝ) (j : Fin (d + 1)) : ℝ := ∑ x : Cube d, linB1 d j x * c
def prop2_2_primal_tangent_gram_invariance_stmt : Prop := ∀ (d K : ℕ) (c : Fin K → ℝ) (M_no_s1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (u : Fin (d + 1) → ℝ), (∑ i : Fin (d + 1), u i = 0) → (∀ t : Fin K, ∀ j : Fin (d + 1), linF1 d (c t) j = c t) ∧ (let M_full : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.of (fun i j => M_no_s1 i j + ∑ t : Fin K, linF1 d (c t) i * linF1 d (c t) j)
      ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), u i * M_full i j * u j =
      ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), u i * M_no_s1 i j * u j) ∧
    (∀ α : ℝ,
      let M_s1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := 1 + α • Matrix.of (fun _ _ => (1 : ℝ))
      M_s1.mulVec u = u)
theorem prop2_2_primal_tangent_gram_invariance : prop2_2_primal_tangent_gram_invariance_stmt := by
  intro d K c M_no_s1 u hu; have hfeat : ∀ (val : ℝ) (j : Fin (d + 1)), linF1 d val j = val := fun val j => by unfold linF1; rw [← sum_mul, ((prop2_1_lin_mixture_validity_and_moments d).1 j).1.2, one_mul]
  refine ⟨fun t j => hfeat (c t) j, ?_, ?_⟩
  · dsimp only
    simp only [Matrix.of_apply]
    have hsplit : ∀ i j : Fin (d + 1), u i * (M_no_s1 i j + ∑ t : Fin K, linF1 d (c t) i * linF1 d (c t) j) * u j = u i * M_no_s1 i j * u j + (∑ t : Fin K, c t ^ 2) * (u i * u j) := fun i j => by
      have hsq : ∀ t : Fin K, c t * c t = c t ^ 2 := fun t => (sq (c t)).symm
      simp_rw [hfeat, hsq]; ring
    simp_rw [hsplit, sum_add_distrib, ← mul_sum]; simp [hu]
  · intro α; dsimp only; funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]
    have hsplit : ∀ j : Fin (d + 1), ((if i = j then (1 : ℝ) else 0) + α) * u j = (if j = i then u j else 0) + α * u j := fun j => by
      by_cases h : i = j
      · subst h; simp; ring
      · have h' : j ≠ i := Ne.symm h; simp [h, h']
    simp_rw [hsplit, sum_add_distrib, ← mul_sum, hu, mul_zero, add_zero]; rw [sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro h; exact absurd (mem_univ i) h
def prop2_1_4_hellinger_equivalence_stmt : Prop := ∀ (d : ℕ) (θ θ' : Fin (d + 1) → ℝ), IsProb θ → IsProb θ' → 1 / 2 ≤ θ 0 → 1 / 2 ≤ θ' 0 → (1 / 12 : ℝ) * ∑ j : Fin d, (θ j.succ - θ' j.succ) ^ 2 ≤ hellSq (linMix1 d θ) (linMix1 d θ') ∧ hellSq (linMix1 d θ) (linMix1 d θ') ≤ (1 / 4 : ℝ) * ∑ j : Fin d, (θ j.succ - θ' j.succ) ^ 2
theorem prop2_1_4_hellinger_equivalence : prop2_1_4_hellinger_equivalence_stmt := by
  intro d θ θ' hθ hθ' hθ0 hθ'0
  have hbound : ∀ (ψ : Fin (d + 1) → ℝ), IsProb ψ → 1 / 2 ≤ ψ 0 → ∀ x : Cube d, 1 / 2 ≤ 1 + ∑ j : Fin d, ψ j.succ * rad (x j) ∧ 1 + ∑ j : Fin d, ψ j.succ * rad (x j) ≤ 3 / 2 := by
    intro ψ hψ hψ0 x
    have hsum1 : ∑ j : Fin d, ψ j.succ ≤ 1 / 2 := by have h := hψ.2; rw [Fin.sum_univ_succ] at h; linarith
    have hlb : -(∑ j : Fin d, ψ j.succ) ≤ ∑ j : Fin d, ψ j.succ * rad (x j) := by
      rw [← sum_neg_distrib]
      exact sls (fun j _ => by
        have hnn := hψ.1 j.succ; cases x j
        · simp [rad]
        · simp [rad]; linarith)
    have hub : ∑ j : Fin d, ψ j.succ * rad (x j) ≤ ∑ j : Fin d, ψ j.succ := sls (fun j _ => by
        have hnn := hψ.1 j.succ; cases x j
        · simp [rad]; linarith
        · simp [rad])
    exact ⟨by linarith, by linarith⟩
  have hmix := (prop2_1_lin_mixture_validity_and_moments d).2
  have hpt : ∀ x : Cube d, (1 / 6 : ℝ) * (∑ j : Fin d, (θ j.succ - θ' j.succ) * rad (x j)) ^ 2 ≤ (sqrt (1 + ∑ j : Fin d, θ j.succ * rad (x j)) - sqrt (1 + ∑ j : Fin d, θ' j.succ * rad (x j))) ^ 2 ∧ (sqrt (1 + ∑ j : Fin d, θ j.succ * rad (x j)) - sqrt (1 + ∑ j : Fin d, θ' j.succ * rad (x j))) ^ 2 ≤ (1 / 2 : ℝ) * (∑ j : Fin d, (θ j.succ - θ' j.succ) * rad (x j)) ^ 2 := by
    intro x; set a := 1 + ∑ j : Fin d, θ j.succ * rad (x j); set b := 1 + ∑ j : Fin d, θ' j.succ * rad (x j); have ha := hbound θ hθ hθ0 x; have hb := hbound θ' hθ' hθ'0 x
    have hdiff : a - b = ∑ j : Fin d, (θ j.succ - θ' j.succ) * rad (x j) := by
      dsimp only [a, b]
      have : (∑ j : Fin d, θ j.succ * rad (x j)) - (∑ j : Fin d, θ' j.succ * rad (x j)) = ∑ j : Fin d, (θ j.succ - θ' j.succ) * rad (x j) := by rw [← sum_sub_distrib]; exact scr rfl (fun j _ => by ring)
      linarith
    have hsq_prod : (sqrt a - sqrt b) ^ 2 * (sqrt a + sqrt b) ^ 2 = (a - b) ^ 2 := by
      rw [← mul_pow]; congr 1; have ha_sq := sq_sqrt (by linarith : (0 : ℝ) ≤ a); have hb_sq := sq_sqrt (by linarith : (0 : ℝ) ≤ b); nlinarith only [ha_sq, hb_sq]
    have hden_lb : (2 : ℝ) ≤ (sqrt a + sqrt b) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity)
        (show 2 * sqrt (1 / 2) ≤ sqrt a + sqrt b by
          linarith [sqrt_le_sqrt ha.1, sqrt_le_sqrt hb.1]) 2
      have hval : (2 * sqrt (1 / 2)) ^ 2 = 2 := by rw [mul_pow, sq_sqrt (by norm_num)]; norm_num
      linarith
    have hden_ub : (sqrt a + sqrt b) ^ 2 ≤ 6 := by
      have hsq := pow_le_pow_left₀ (by positivity)
        (show sqrt a + sqrt b ≤ 2 * sqrt (3 / 2) by
          linarith [sqrt_le_sqrt ha.2, sqrt_le_sqrt hb.2]) 2
      have hval : (2 * sqrt (3 / 2)) ^ 2 = 6 := by rw [mul_pow, sq_sqrt (by norm_num)]; norm_num
      linarith
    rw [← hdiff]; exact ⟨by linarith [ml hden_ub (sqn (sqrt a - sqrt b))], by linarith [ml hden_lb (sqn (sqrt a - sqrt b))]⟩
  have hhell_eq : hellSq (linMix1 d θ) (linMix1 d θ') = (1 / 2 : ℝ) * (uWt d * ∑ x : Cube d, (sqrt (1 + ∑ j : Fin d, θ j.succ * rad (x j)) - sqrt (1 + ∑ j : Fin d, θ' j.succ * rad (x j))) ^ 2) := by
    unfold hellSq; congr 1; rw [mul_sum]
    refine scr rfl (fun x _ => ?_)
    rw [(hmix θ hθ).1 x, (hmix θ' hθ').1 x, sqrt_mul (llt (uWt_pos d)), sqrt_mul (llt (uWt_pos d)), ← mul_sub, mul_pow, sq_sqrt (llt (uWt_pos d))]
  have hpars := cube_parseval (fun j : Fin d => θ j.succ - θ' j.succ)
  rw [hhell_eq]
  constructor
  · have hsum := sls (fun x (_ : x ∈ univ) => (hpt x).1)
    rw [← mul_sum] at hsum; linarith [ml hsum (llt (uWt_pos d))]
  · have hsum := sls (fun x (_ : x ∈ univ) => (hpt x).2)
    rw [← mul_sum] at hsum; linarith [ml hsum (llt (uWt_pos d))]
def theorem2_obs_predictive_analytical_bounds_stmt : Prop := (∀ K : ℕ, ∑ k ∈ range K, (1 : ℝ) / sqrt ((k : ℝ) + 1) ≤ 2 * sqrt (K : ℝ)) ∧ (∀ {d : ℕ} (j_k j_star : Fin d) {α_k α_star β n : ℝ}, j_k ≠ j_star → 0 ≤ α_star → α_star ≤ α_k → α_k ≤ 1 / 2 → 0 ≤ β → 0 < n → hellSq (pTilt d α_k j_k) (pTilt d α_star j_star) ≤ 2 * β / n → α_star / 2 ≤ sqrt (3 * β / n))
theorem theorem2_obs_predictive_analytical_bounds : theorem2_obs_predictive_analytical_bounds_stmt := by
  refine ⟨?_, ?_⟩
  · intro K; induction K with
    | zero => simp
    | succ K ih =>
      rw [sum_range_succ]
      have hstep : 2 * sqrt (K : ℝ) + 1 / sqrt ((K : ℝ) + 1) ≤ 2 * sqrt ((K + 1 : ℕ) : ℝ) := by
        push_cast; have hpos : 0 < sqrt ((K : ℝ) + 1) := sqrt_pos.mpr (by positivity); have hsq := sq_sqrt (show (0 : ℝ) ≤ (K : ℝ) + 1 by positivity); have hKsq := sq_sqrt (Nat.cast_nonneg K)
        have hle_prod : sqrt (K : ℝ) * sqrt ((K : ℝ) + 1) ≤ (K : ℝ) + 1 / 2 := by
          have h1 : (sqrt ((K : ℝ) + 1) - sqrt (K : ℝ)) ^ 2 ≥ 0 := sqn _; nlinarith only [h1, hsq, hKsq]
        have hmul : (2 * sqrt (K : ℝ) + 1 / sqrt ((K : ℝ) + 1)) * sqrt ((K : ℝ) + 1) ≤ (2 * sqrt ((K : ℝ) + 1)) * sqrt ((K : ℝ) + 1) := by
          have hl : (2 * sqrt (K : ℝ) + 1 / sqrt ((K : ℝ) + 1)) * sqrt ((K : ℝ) + 1) = 2 * (sqrt (K : ℝ) * sqrt ((K : ℝ) + 1)) + 1 := by field_simp [ngt hpos]
          have hr : (2 * sqrt ((K : ℝ) + 1)) * sqrt ((K : ℝ) + 1) = 2 * ((K : ℝ) + 1) := by nlinarith only [hsq]
          linarith
        exact le_of_mul_le_mul_right hmul hpos
      linarith
  · intro d j_k j_star α_k α_star β n hne hα0 hopt hαk hβ hn hH
    let θ_k : Fin (d + 1) → ℝ := Fin.cases (1 - α_k) (fun j => if j = j_k then α_k else 0)
    let θ_s : Fin (d + 1) → ℝ := Fin.cases (1 - α_star) (fun j => if j = j_star then α_star else 0)
    have hθk_dist : IsProb θ_k := ⟨fun i => Fin.cases (by dsimp [θ_k]; linarith) (fun j => by dsimp [θ_k]; split_ifs <;> linarith) i, by rw [Fin.sum_univ_succ]; simp [θ_k]⟩
    have hθs_dist : IsProb θ_s := ⟨fun i => Fin.cases (by dsimp [θ_s]; linarith) (fun j => by dsimp [θ_s]; split_ifs <;> linarith) i, by rw [Fin.sum_univ_succ]; simp [θ_s]⟩
    have hmix_k : linMix1 d θ_k = pTilt d α_k j_k := by funext x; rw [((prop2_1_lin_mixture_validity_and_moments d).2 θ_k hθk_dist).1 x]; unfold pTilt; simp [θ_k]
    have hmix_s : linMix1 d θ_s = pTilt d α_star j_star := by funext x; rw [((prop2_1_lin_mixture_validity_and_moments d).2 θ_s hθs_dist).1 x]; unfold pTilt; simp [θ_s]
    have hlb := (prop2_1_4_hellinger_equivalence d θ_k θ_s hθk_dist hθs_dist
      (by simp [θ_k]; linarith) (by simp [θ_s]; linarith)).1
    rw [hmix_k, hmix_s] at hlb
    have hnorm : ∑ j : Fin d, (θ_k j.succ - θ_s j.succ) ^ 2 = α_k ^ 2 + α_star ^ 2 := by
      have hterm : ∀ j : Fin d, (θ_k j.succ - θ_s j.succ) ^ 2 = (if j = j_k then α_k ^ 2 else 0) + (if j = j_star then α_star ^ 2 else 0) := fun j => by
        simp only [θ_k, θ_s, Fin.cases_succ]
        by_cases h1 : j = j_k
        · subst h1; simp [hne]
        · by_cases h2 : j = j_star
          · subst h2; simp [h1]
          · simp [h1, h2]
      simp_rw [hterm, sum_add_distrib]; simp
    rw [hnorm] at hlb
    have hsq_le : (α_star / 2) ^ 2 ≤ 3 * β / n := by
      have h1 : α_star ^ 2 ≤ α_k ^ 2 := pow_le_pow_left₀ hα0 hopt 2
      have h2 : (α_star / 2) ^ 2 = (1 / 4 : ℝ) * α_star ^ 2 := by ring
      have h3 : (1 / 6 : ℝ) * α_star ^ 2 ≤ 2 * β / n := by linarith
      have h4 : (3 : ℝ) * β / n = (3 / 2 : ℝ) * (2 * β / n) := by ring
      linarith
    rw [← sqrt_sq (by linarith : 0 ≤ α_star / 2)]; exact sqrt_le_sqrt hsq_le
noncomputable def lin1P2 {d : ℕ} (ε : ℝ) (j : Fin d) (a : Fin d) : ℝ := (1 / 2 : ℝ) + (ε / 2) * if a = j then 1 else 0
def theorem3_1_lin_vtr_minimax_lower_bound_stmt : Prop := ∀ (d K : ℕ), 2 ≤ d → 1 ≤ K → ∀ (L : ProbeLearner d Unit (Fin d)),
      let ε : ℝ := min (1 / 2 : ℝ) ((sqrt 3 / 4) * sqrt ((d : ℝ) / (K : ℝ))); 0 < ε ∧ ε ≤ 1 / 2 ∧
      ∃ j : Fin d, min ((K : ℝ) / 16) ((sqrt 3 / 32) * sqrt ((d : ℝ) * (K : ℝ))) ≤ (ε / 2) * ((K : ℝ) - expP L (pTilt d ε j) (lin1P2 ε j) K j)
theorem theorem3_1_lin_vtr_minimax_lower_bound : theorem3_1_lin_vtr_minimax_lower_bound_stmt := by
  intro d K hd hK L; dsimp only; set ε : ℝ := min (1 / 2 : ℝ) ((sqrt 3 / 4) * sqrt ((d : ℝ) / (K : ℝ)))
  have hε_half : ε / 2 = min (1 / 4 : ℝ) ((sqrt 3 / 8) * sqrt ((d : ℝ) / (K : ℝ))) := by
    dsimp only [ε]; rw [min_div_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1 <;> ring
  have hε_pos : 0 < ε := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega); have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    exact lt_min (by norm_num) (mp (by positivity) (sqrt_pos.mpr (dp hd_pos hK_pos)))
  have hε_le : ε ≤ 1 / 2 := min_le_left _ _; have hε_abs : |ε| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h := vtr_minimax K hK (by simpa [Fintype.card_fin] using hd) L
    (fun j => pTilt d ε j) (fun j => pTilt_prob hε_abs j)
    (fun j x _ => mp (uWt_pos d) (by cases x j <;> simp [rad] <;> linarith))
  dsimp only at h; rw [Fintype.card_fin, ← hε_half] at h
  refine ⟨hε_pos, hε_le, ?_⟩
  obtain ⟨_, _, j_star, hj⟩ := h; exact ⟨j_star, by simpa only [lin1P2] using hj⟩
def theorem3_2_lin_mprobe_minimax_lower_bound_stmt : Prop := ∀ (d m K : ℕ), 2 ≤ d → 2 ≤ m → 1 ≤ K → ∀ (L : ProbeLearner d (Fin m) (Fin d)),
      let c_m : ℝ := 4 * log (m : ℝ) + 2 / 3; let ε : ℝ := min (1 / 2 : ℝ) ((1 / 4 : ℝ) * sqrt (2 * (d : ℝ) / ((K : ℝ) * c_m))); 0 < ε ∧ ε ≤ 1 / 2 ∧
      ∃ j : Fin d, min ((K : ℝ) / 16) ((1 / 32 : ℝ) * sqrt (2 * (d : ℝ) * (K : ℝ) / (5 * log (m : ℝ)))) ≤ (ε / 2) * ((K : ℝ) - expP L (pTilt d ε j) (lin1P2 ε j) K j)
theorem theorem3_2_lin_mprobe_minimax_lower_bound : theorem3_2_lin_mprobe_minimax_lower_bound_stmt := by
  intro d m K hd hm hK L; dsimp only; haveI : NeZero m := ⟨by omega⟩; have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega); have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlogm_ge : (2 / 3 : ℝ) ≤ log (m : ℝ) := le_trans two_thirds_le_log_two (log_le_log (by norm_num) hm_ge2); set c_m : ℝ := 4 * log (m : ℝ) + 2 / 3
  have hcm_pos : 0 < c_m := by dsimp only [c_m]; linarith
  have hcm_le : c_m ≤ 5 * log (m : ℝ) := by dsimp only [c_m]; linarith
  set ε : ℝ := min (1 / 2 : ℝ) ((1 / 4 : ℝ) * sqrt (2 * (d : ℝ) / ((K : ℝ) * c_m)))
  have hε_pos : 0 < ε := lt_min (by norm_num)
    (mp (by norm_num) (sqrt_pos.mpr (dp (by positivity) (mp hK_pos hcm_pos))))
  have hε_le : ε ≤ 1 / 2 := min_le_left _ _
  have hε_lt1 : ε < 1 := by linarith
  have hε_abs : |ε| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨hε_pos, hε_le, ?_⟩
  let P0 := trajP L (p0Cube d) (fun _ => 1 / 2)
  have hP0_dist : ∀ t, IsProb (P0 t) := fun t => traj_prob L (p0_prob d) (fun _ => ⟨by norm_num, by norm_num⟩) t
  have hP1_alt : ∀ j : Fin d, IsProb (pTilt d ε j) := fun j => pTilt_prob hε_abs j
  have hac1 : ∀ (j : Fin d) (x : Cube d), p0Cube d x ≠ 0 → 0 < pTilt d ε j x := fun j x _ => mp (uWt_pos d) (by cases x j <;> simp [rad] <;> linarith)
  have hP2_alt : ∀ j a : Fin d, 0 < lin1P2 ε j a ∧ lin1P2 ε j a < 1 := fun j a => by unfold lin1P2; split_ifs <;> constructor <;> linarith
  have hkl_sum : ∑ j : Fin d, klDiv (P0 K) (trajP L (pTilt d ε j) (lin1P2 ε j) K) ≤ (K : ℝ) * ε ^ 2 * c_m := by
    have hchain : ∀ j : Fin d, klDiv (P0 K) (trajP L (pTilt d ε j) (lin1P2 ε j) K) ≤ (∑ t ∈ range K, ∑ h : Hist (Fin m) (Fin d) t, P0 t h * klDiv (pushf (L.probe t h) (p0Cube d))
            (pushf (L.probe t h) (pTilt d ε j))) +
        (2 / 3 : ℝ) * ε ^ 2 * expP L (p0Cube d) (fun _ => 1 / 2) K j := by
      intro j; rw [traj_kl_chain L (p0_prob d) (hP1_alt j) (hac1 j)
        (fun _ => ⟨by norm_num, by norm_num⟩) (hP2_alt j) K]
      have hsingle : ∑ a : Fin d, expP L (p0Cube d) (fun _ => 1 / 2) K a * klBer (1 / 2) (lin1P2 ε j a) = expP L (p0Cube d) (fun _ => 1 / 2) K j * klBer (1 / 2) ((1 + ε) / 2) := by
        rw [sum_eq_single j]
        · unfold lin1P2; simp only [↓reduceIte, mul_one]; congr 2; ring
        · intro a _ ha
          have hkl0 : klBer (1 / 2) (lin1P2 ε j a) = 0 := by unfold lin1P2 klBer klTerm; simp [ha]
          rw [hkl0, mul_zero]
        · intro h; exact absurd (mem_univ j) h
      rw [hsingle]; have hep_nn : 0 ≤ expP L (p0Cube d) (fun _ => 1 / 2) K j := sge (fun h _ => mn ((hP0_dist K).1 h) (pullCount_nonneg j K h))
      linarith [ml (lemma1_2_reverse_bernoulli_kl.1 ε (llt hε_pos) hε_le).2 hep_nn]
    have hsum1 : ∑ j : Fin d, ∑ t ∈ range K, ∑ h : Hist (Fin m) (Fin d) t, P0 t h * klDiv (pushf (L.probe t h) (p0Cube d))
          (pushf (L.probe t h) (pTilt d ε j)) ≤
        (K : ℝ) * (4 * ε ^ 2 * log (m : ℝ)) := by
      rw [sum_comm]
      calc ∑ t ∈ range K, ∑ j : Fin d, ∑ h : Hist (Fin m) (Fin d) t, P0 t h * klDiv (pushf (L.probe t h) (p0Cube d))
              (pushf (L.probe t h) (pTilt d ε j))
          = ∑ t ∈ range K, ∑ h : Hist (Fin m) (Fin d) t, P0 t h * ∑ j : Fin d, klDiv (pushf (L.probe t h) (p0Cube d))
                (pushf (L.probe t h) (pTilt d ε j)) := by
            refine scr rfl (fun t _ => ?_); rw [sum_comm]
            exact scr rfl (fun h _ => by rw [← mul_sum])
        _ ≤ ∑ t ∈ range K, ∑ h : Hist (Fin m) (Fin d) t, P0 t h * (4 * ε ^ 2 * log (m : ℝ)) := sls (fun t _ => sls (fun h _ =>
              ml
                ((lemma3_probe_kl_bottleneck (L.probe t h) hε_pos hε_lt1).2.2.1.2.2 hε_le) ((hP0_dist t).1 h)))
        _ = (K : ℝ) * (4 * ε ^ 2 * log (m : ℝ)) := by
            have h1 : ∀ t ∈ range K, ∑ h : Hist (Fin m) (Fin d) t, P0 t h * (4 * ε ^ 2 * log (m : ℝ)) = 4 * ε ^ 2 * log (m : ℝ) := fun t _ => by rw [← sum_mul, (hP0_dist t).2, one_mul]
            rw [scr rfl h1, sum_const, card_range, nsmul_eq_mul]
    have hsum2 : ∑ j : Fin d, (2 / 3 : ℝ) * ε ^ 2 * expP L (p0Cube d) (fun _ => 1 / 2) K j = (2 / 3 : ℝ) * ε ^ 2 * (K : ℝ) := by
      rw [← mul_sum, expPulls_sum L (p0_prob d)
        (fun _ => ⟨by norm_num, by norm_num⟩) K]
    have hle := sls (fun j (_ : j ∈ univ) => hchain j)
    rw [sum_add_distrib, hsum2] at hle; dsimp only [c_m]; linarith
  obtain ⟨j_star, hreg⟩ := arm_minimax L (p0Cube d) (fun j => pTilt d ε j)
    (fun _ => 1 / 2) (fun j => lin1P2 ε j) (p0_prob d) hP1_alt hac1
    (fun _ => ⟨by norm_num, by norm_num⟩) hP2_alt K (ε / 2) ((K : ℝ) * ε ^ 2 * c_m)
    (by linarith) (by simpa [Fintype.card_fin] using hd) (by positivity) hkl_sum
  refine ⟨j_star, ?_⟩
  rw [Fintype.card_fin] at hreg
  have hsqrt_le : sqrt ((K : ℝ) * ε ^ 2 * c_m / (2 * (d : ℝ))) ≤ 1 / 4 := by
    have hε_sq : ε ^ 2 ≤ (1 / 16 : ℝ) * (2 * (d : ℝ) / ((K : ℝ) * c_m)) := by
      have h1 := pow_le_pow_left₀ (llt hε_pos) (min_le_right _ _) 2
      have h2 : ((1 / 4 : ℝ) * sqrt (2 * (d : ℝ) / ((K : ℝ) * c_m))) ^ 2 = (1 / 16 : ℝ) * (2 * (d : ℝ) / ((K : ℝ) * c_m)) := by
        rw [mul_pow, sq_sqrt (llt (dp (by positivity) (mp hK_pos hcm_pos)))]; norm_num
      linarith
    have harg : (K : ℝ) * ε ^ 2 * c_m / (2 * (d : ℝ)) ≤ (1 / 4 : ℝ) ^ 2 := by
      have hmul : (K : ℝ) * ε ^ 2 * c_m ≤ (K : ℝ) * ((1 / 16 : ℝ) * (2 * (d : ℝ) / ((K : ℝ) * c_m))) * c_m := mr (ml hε_sq (llt hK_pos)) (llt hcm_pos)
      have hsimp : (K : ℝ) * ((1 / 16 : ℝ) * (2 * (d : ℝ) / ((K : ℝ) * c_m))) * c_m = (d : ℝ) / 8 := by field_simp [ngt hK_pos, ngt hcm_pos]; ring
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (d : ℝ))]; linarith
    calc sqrt ((K : ℝ) * ε ^ 2 * c_m / (2 * (d : ℝ)))
        ≤ sqrt ((1 / 4 : ℝ) ^ 2) := sqrt_le_sqrt harg
      _ = 1 / 4 := sqrt_sq (by norm_num)
  have hstep : ε * (K : ℝ) / 8 ≤ (ε / 2) * (K : ℝ) * (1 / 2 - sqrt ((K : ℝ) * ε ^ 2 * c_m / (2 * (d : ℝ)))) := by
    linarith [ml
      (show (1 / 4 : ℝ) ≤ 1 / 2 - sqrt ((K : ℝ) * ε ^ 2 * c_m / (2 * (d : ℝ))) by linarith) (mn (by linarith : 0 ≤ ε / 2) (llt hK_pos))]
  have hmin_ge : min ((K : ℝ) / 16)
      ((1 / 32 : ℝ) * sqrt (2 * (d : ℝ) * (K : ℝ) / (5 * log (m : ℝ)))) ≤ ε * (K : ℝ) / 8 := by
    have hmin_eq : ε * (K : ℝ) / 8 = min ((K : ℝ) / 16) ((1 / 32 : ℝ) * sqrt (2 * (d : ℝ) * (K : ℝ) / c_m)) := by
      dsimp only [ε]; rw [min_mul_of_nonneg _ _ (llt hK_pos), min_div_of_pos (by norm_num : (0 : ℝ) < 8)]; congr 1
      · ring
      · have hsqrt_simp : sqrt (2 * (d : ℝ) / ((K : ℝ) * c_m)) * (K : ℝ) = sqrt (2 * (d : ℝ) * (K : ℝ) / c_m) := by
          have h1 : 2 * (d : ℝ) / ((K : ℝ) * c_m) = (2 * (d : ℝ) / c_m) / (K : ℝ) := by field_simp [ngt hK_pos, ngt hcm_pos]
          have h2 : 2 * (d : ℝ) * (K : ℝ) / c_m = (2 * (d : ℝ) / c_m) * (K : ℝ) := by ring
          rw [h1, h2, sqrt_div (by positivity), sqrt_mul (by positivity)]; field_simp [ngt (sqrt_pos.mpr hK_pos)]; exact (sq_sqrt (llt hK_pos)).symm
        calc (1 / 4 : ℝ) * sqrt (2 * (d : ℝ) / ((K : ℝ) * c_m)) * (K : ℝ) / 8
            = (1 / 32 : ℝ) * (sqrt (2 * (d : ℝ) / ((K : ℝ) * c_m)) * (K : ℝ)) := by ring
          _ = (1 / 32 : ℝ) * sqrt (2 * (d : ℝ) * (K : ℝ) / c_m) := by rw [hsqrt_simp]
    rw [hmin_eq]; exact min_le_min le_rfl (ml
      (sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) hcm_pos hcm_le)) (by norm_num))
  linarith
end Theorems2And3LinearMixture
/-! ## Section 7: Theorem 4A — Cube Linear Mixture `P_hc(d)` & Universal Assouad Lower Bound -/
section Theorem4AHypercube
abbrev HCIndex (d : ℕ) := Unit ⊕ (Fin d × Bool)
noncomputable def hcBas {d : ℕ} : HCIndex d → Cube d → ℝ
  | Sum.inl (), _ => 1 / 2
  | Sum.inr (j, true), a => (1 + rad (a j)) / 2
  | Sum.inr (j, false), a => (1 - rad (a j)) / 2
noncomputable def hcW (d : ℕ) (ε : ℝ) (σ : Cube d) : HCIndex d → ℝ
  | Sum.inl () => 1 - 2 * ε * sqrt (d : ℝ)
  | Sum.inr (j, true) => if σ j then 2 * ε / sqrt (d : ℝ) else 0
  | Sum.inr (j, false) => if σ j then 0 else 2 * ε / sqrt (d : ℝ)
noncomputable def hcProb (d : ℕ) (ε : ℝ) (σ a : Cube d) : ℝ := 1 / 2 + (ε / sqrt (d : ℝ)) * ∑ j : Fin d, rad (σ j) * rad (a j)
def flipC {d : ℕ} (j : Fin d) (σ : Cube d) : Cube d := Function.update σ j (!σ j)
lemma flipCoord_involutive {d : ℕ} (j : Fin d) : Function.Involutive (flipC j) := fun σ => by
  funext i; by_cases h : i = j
  · subst h; simp [flipC]
  · simp [flipC, h]
def coordC {d : ℕ} {Y : Type} (j : Fin d) (val : Bool) : ∀ t : ℕ, Hist Y (Cube d) t → ℝ
  | 0, _ => 0
  | t + 1, (h, (_, a, _)) => coordC j val t h + if a j = val then 1 else 0
lemma coordCount_nonneg {d : ℕ} {Y : Type} (j : Fin d) (val : Bool) : ∀ t (h : Hist Y (Cube d) t), 0 ≤ coordC j val t h
  | 0, _ => le_rfl
  | t + 1, (h, (_, a, _)) => add_nonneg (coordCount_nonneg j val t h) (by split_ifs <;> norm_num)
lemma coordCount_le {d : ℕ} {Y : Type} (j : Fin d) (val : Bool) : ∀ t (h : Hist Y (Cube d) t), coordC j val t h ≤ (t : ℝ)
  | 0, _ => by simp [coordC]
  | t + 1, (h, (_, a, _)) => by
    have ih := coordCount_le j val t h
    have hind : (if a j = val then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    change coordC j val t h + (if a j = val then 1 else 0) ≤ ((t + 1 : ℕ) : ℝ); push_cast; linarith
lemma coordCount_add_not {d : ℕ} {Y : Type} (j : Fin d) (val : Bool) : ∀ t (h : Hist Y (Cube d) t), coordC j val t h + coordC j (!val) t h = (t : ℝ)
  | 0, _ => by simp [coordC]
  | t + 1, (h, (_, a, _)) => by
    have ih := coordCount_add_not j val t h; change (coordC j val t h + if a j = val then 1 else 0) + (coordC j (!val) t h + if a j = !val then 1 else 0) = ((t + 1 : ℕ) : ℝ)
    have h1 : (if a j = val then (1 : ℝ) else 0) + (if a j = !val then 1 else 0) = 1 := by
      cases a j <;> cases val <;> norm_num
    push_cast; linarith
noncomputable def expCC {d : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y] (L : ProbeLearner d Y (Cube d)) (P1 : Cube d → ℝ) (P2 : Cube d → ℝ) (j : Fin d) (val : Bool) (K : ℕ) : ℝ :=
  ∑ h : Hist Y (Cube d) K, trajP L P1 P2 K h * coordC j val K h
noncomputable def hcReg {d : ℕ} (L : ProbeLearner d Unit (Cube d)) (ε : ℝ) (σ : Cube d) (K : ℕ) : ℝ :=
  (2 * ε / sqrt (d : ℝ)) * ∑ j : Fin d, expCC L (p0Cube d) (hcProb d ε σ) j (!σ j) K
def theorem4A_hc_validity_and_assouad_lower_bound_stmt : Prop := ∀ (d K : ℕ), 1 ≤ d → 1 ≤ K →
    let ε : ℝ := min (1 / (4 * sqrt (d : ℝ))) ((1 / 2 : ℝ) * sqrt (3 * (d : ℝ) / (32 * (K : ℝ))));
    (∀ idx : HCIndex d, ∀ a : Cube d, 0 ≤ hcBas idx a ∧ hcBas idx a ≤ 1) ∧
    (∀ σ : Cube d, IsProb (hcW d ε σ) ∧ 1 / 2 ≤ hcW d ε σ (Sum.inl ()) ∧ ∀ a : Cube d, (∑ idx : HCIndex d, hcW d ε σ idx * hcBas idx a = hcProb d ε σ a) ∧ 1 / 4 ≤ hcProb d ε σ a ∧ hcProb d ε σ a ≤ 3 / 4 ∧ hcProb d ε σ σ - hcProb d ε σ a = (2 * ε / sqrt (d : ℝ)) * ∑ j : Fin d, if a j = !σ j then 1 else 0) ∧
    (∀ (σ a : Cube d) (j : Fin d), klBer (hcProb d ε σ a) (hcProb d ε (flipC j σ) a) ≤ (64 / 3 : ℝ) * ε ^ 2 / (d : ℝ)) ∧
    (∀ (L : ProbeLearner d Unit (Cube d)), ∃ σ : Cube d, min ((K : ℝ) / 8) ((sqrt 6 / 32) * (d : ℝ) * sqrt (K : ℝ)) ≤ hcReg L ε σ K)
theorem theorem4A_hc_validity_and_assouad_lower_bound : theorem4A_hc_validity_and_assouad_lower_bound_stmt := by
  intro d K hd hK; dsimp only; have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega); have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega); have hsd_pos : 0 < sqrt (d : ℝ) := sqrt_pos.mpr hd_pos
  have hsd_sq : sqrt (d : ℝ) ^ 2 = (d : ℝ) := sq_sqrt (llt hd_pos)
  set ε : ℝ := min (1 / (4 * sqrt (d : ℝ))) ((1 / 2 : ℝ) * sqrt (3 * (d : ℝ) / (32 * (K : ℝ))))
  have hε_pos : 0 < ε := lt_min (dp one_pos (by positivity))
    (mp (by norm_num) (sqrt_pos.mpr (dp (by positivity) (by positivity))))
  have hε_cap : ε * sqrt (d : ℝ) ≤ 1 / 4 := by
    have h1 := mr (min_le_left _ _ : ε ≤ 1 / (4 * sqrt (d : ℝ))) (llt hsd_pos)
    have h2 : 1 / (4 * sqrt (d : ℝ)) * sqrt (d : ℝ) = 1 / 4 := by field_simp [ngt hsd_pos]
    linarith only [h1, h2]
  have hbasis_valid : ∀ (idx : HCIndex d) (a : Cube d), 0 ≤ hcBas idx a ∧ hcBas idx a ≤ 1 := fun idx a => by
    rcases idx with ⟨⟩ | ⟨j, b⟩
    · simp [hcBas]; norm_num
    · cases b
      · cases h : a j <;> simp [hcBas, rad, h]
      · cases h : a j <;> simp [hcBas, rad, h]
  have hhc_props : ∀ σ : Cube d, IsProb (hcW d ε σ) ∧ 1 / 2 ≤ hcW d ε σ (Sum.inl ()) ∧ ∀ a : Cube d, (∑ idx : HCIndex d, hcW d ε σ idx * hcBas idx a = hcProb d ε σ a) ∧ 1 / 4 ≤ hcProb d ε σ a ∧ hcProb d ε σ a ≤ 3 / 4 ∧ hcProb d ε σ σ - hcProb d ε σ a = (2 * ε / sqrt (d : ℝ)) * ∑ j : Fin d, if a j = !σ j then 1 else 0 := by
    intro σ
    have hw_dist : IsProb (hcW d ε σ) := by
      refine ⟨fun idx => ?_, ?_⟩
      · rcases idx with ⟨⟩ | ⟨j, b⟩
        · unfold hcW; linarith only [hε_cap]
        · cases b <;> dsimp [hcW] <;> split_ifs <;> positivity
      · rw [Fintype.sum_sum_type, Fintype.sum_unique, sum_prod_type]
        have hpair : ∀ j : Fin d, ∑ b : Bool, hcW d ε σ (Sum.inr (j, b)) = 2 * ε / sqrt (d : ℝ) := fun j => by rw [sum_bool]; cases h : σ j <;> simp [hcW, h]
        simp_rw [hpair, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; unfold hcW
        have hmul : (d : ℝ) * (2 * ε / sqrt (d : ℝ)) = 2 * ε * sqrt (d : ℝ) := by field_simp [ngt hsd_pos]; nlinarith only [hsd_sq]
        linarith
    refine ⟨hw_dist, by unfold hcW; linarith only [hε_cap], fun a => ?_⟩
    have hmix_eq : ∑ idx : HCIndex d, hcW d ε σ idx * hcBas idx a = hcProb d ε σ a := by
      rw [Fintype.sum_sum_type, Fintype.sum_unique, sum_prod_type]
      have hpair : ∀ j : Fin d, ∑ b : Bool, hcW d ε σ (Sum.inr (j, b)) * hcBas (Sum.inr (j, b)) a = (ε / sqrt (d : ℝ)) * (1 + rad (σ j) * rad (a j)) := fun j => by
        rw [sum_bool]
        cases h : σ j <;> cases ha : a j <;>
          (simp only [hcW, hcBas, rad, h, ha, ↓reduceIte, Bool.false_eq_true]; ring)
      simp_rw [hpair, ← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; unfold hcW hcBas hcProb
      have hmul : (ε / sqrt (d : ℝ)) * (d : ℝ) = ε * sqrt (d : ℝ) := by field_simp [ngt hsd_pos]; nlinarith only [hsd_sq]
      linarith
    have hsum_abs : -(d : ℝ) ≤ ∑ j : Fin d, rad (σ j) * rad (a j) ∧ ∑ j : Fin d, rad (σ j) * rad (a j) ≤ (d : ℝ) :=
      ⟨by rw [show -(d : ℝ) = ∑ _j : Fin d, (-1 : ℝ) by simp]; exact sls (fun j _ => by cases σ j <;> cases a j <;> simp [rad]),
       by rw [show (d : ℝ) = ∑ _j : Fin d, (1 : ℝ) by simp]; exact sls (fun j _ => by cases σ j <;> cases a j <;> simp [rad])⟩
    have hshift_ub : (ε / sqrt (d : ℝ)) * (d : ℝ) ≤ 1 / 4 := by
      have hmul : (ε / sqrt (d : ℝ)) * (d : ℝ) = ε * sqrt (d : ℝ) := by field_simp [ngt hsd_pos]; nlinarith only [hsd_sq]
      linarith only [hmul, hε_cap]
    have hprob_bounds : 1 / 4 ≤ hcProb d ε σ a ∧ hcProb d ε σ a ≤ 3 / 4 := by
      unfold hcProb; have h1 := ml hsum_abs.1 (dn (llt hε_pos) (llt hsd_pos)); have h2 := ml hsum_abs.2 (dn (llt hε_pos) (llt hsd_pos)); exact ⟨by linarith only [h1, hshift_ub], by linarith only [h2, hshift_ub]⟩
    have hreg_id : hcProb d ε σ σ - hcProb d ε σ a = (2 * ε / sqrt (d : ℝ)) * ∑ j : Fin d, if a j = !σ j then 1 else 0 := by
      unfold hcProb
      have hsub : (∑ j : Fin d, rad (σ j) * rad (σ j)) - (∑ j : Fin d, rad (σ j) * rad (a j)) = 2 * ∑ j : Fin d, if a j = !σ j then 1 else 0 := by
        rw [← sum_sub_distrib, mul_sum]; exact scr rfl (fun j _ => by cases σ j <;> cases a j <;> simp [rad] <;> norm_num)
      calc (1 / 2 + ε / sqrt (d : ℝ) * ∑ j : Fin d, rad (σ j) * rad (σ j)) - (1 / 2 + ε / sqrt (d : ℝ) * ∑ j : Fin d, rad (σ j) * rad (a j))
          = (ε / sqrt (d : ℝ)) * ((∑ j : Fin d, rad (σ j) * rad (σ j)) - (∑ j : Fin d, rad (σ j) * rad (a j))) := by ring
        _ = (2 * ε / sqrt (d : ℝ)) * ∑ j : Fin d, if a j = !σ j then 1 else 0 := by rw [hsub]; ring
    exact ⟨hmix_eq, hprob_bounds.1, hprob_bounds.2, hreg_id⟩
  have hflip_kl : ∀ (σ a : Cube d) (j : Fin d), klBer (hcProb d ε σ a) (hcProb d ε (flipC j σ) a) ≤ (64 / 3 : ℝ) * ε ^ 2 / (d : ℝ) := by
    intro σ a j; set p := hcProb d ε σ a; set q := hcProb d ε (flipC j σ) a; have hp_b := (hhc_props σ).2.2 a; have hq_b := (hhc_props (flipC j σ)).2.2 a
    have hp0 : 0 < p := by linarith only [hp_b.2.1]
    have hp1 : p < 1 := by linarith only [hp_b.2.2.1]
    have hq0 : 0 < q := by linarith only [hq_b.2.1]
    have hq1 : q < 1 := by linarith only [hq_b.2.2.1]
    have hkl_chi : klBer p q ≤ (p - q) ^ 2 / (q * (1 - q)) := by
      have hle := kl_le_chiSq (bern_prob (llt hp0) (llt hp1))
        (bern_prob (llt hq0) (llt hq1)) (fun o _ => bernProb_pos hq0 hq1 o)
      rw [klDiv_bernProb] at hle
      have hchi_eq : chiSq (bernP p) (bernP q) = (p - q) ^ 2 / (q * (1 - q)) := by unfold chiSq; rw [sum_bool]; simp only [bernP, ↓reduceIte, Bool.false_eq_true, ngt hq0, ngt (sub_pos.mpr hq1)]; field_simp [ngt hq0, ngt (sub_pos.mpr hq1)]; ring
      linarith only [hle, hchi_eq]
    have hdiff_sq : (p - q) ^ 2 = 4 * ε ^ 2 / (d : ℝ) := by
      have hsum_diff : (∑ i : Fin d, rad (σ i) * rad (a i)) - (∑ i : Fin d, rad (flipC j σ i) * rad (a i)) = 2 * rad (σ j) * rad (a j) := by
        rw [← sum_sub_distrib, sum_eq_single j]
        · simp only [flipC, Function.update_self]
          cases σ j <;> cases a j <;> simp [rad] <;> norm_num
        · intro i _ hij; simp [flipC, hij]
        · intro h; exact absurd (mem_univ j) h
      have hsub : p - q = (ε / sqrt (d : ℝ)) * (2 * rad (σ j) * rad (a j)) := by dsimp only [p, q, hcProb]; linarith only [congrArg ((ε / sqrt (d : ℝ)) * ·) hsum_diff]
      rw [hsub, mul_pow, div_pow, hsd_sq]
      have hrad2 : (2 * rad (σ j) * rad (a j)) ^ 2 = 4 := by
        calc (2 * rad (σ j) * rad (a j)) ^ 2 = 4 * rad (σ j) ^ 2 * rad (a j) ^ 2 := by ring
          _ = 4 := by rw [rad_sq, rad_sq]; ring
      rw [hrad2]; ring
    have hq_prod : (3 / 16 : ℝ) ≤ q * (1 - q) := by
      have h1 : (q - 1 / 4) * (3 / 4 - q) ≥ 0 := mn (by linarith only [hq_b.2.1]) (by linarith only [hq_b.2.2.1]); linarith only [h1]
    calc klBer p q ≤ (p - q) ^ 2 / (q * (1 - q)) := hkl_chi
      _ ≤ (4 * ε ^ 2 / (d : ℝ)) / (3 / 16 : ℝ) := by rw [hdiff_sq]; exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hq_prod
      _ = (64 / 3 : ℝ) * ε ^ 2 / (d : ℝ) := by ring
  refine ⟨hbasis_valid, hhc_props, hflip_kl, ?_⟩
  intro L; let P : Cube d → ∀ t, Hist Unit (Cube d) t → ℝ := fun σ => trajP L (p0Cube d) (hcProb d ε σ)
  let E : Cube d → Fin d → Bool → ℝ := fun σ j b => expCC L (p0Cube d) (hcProb d ε σ) j b K
  have hprob_open : ∀ σ a, 0 < hcProb d ε σ a ∧ hcProb d ε σ a < 1 := fun σ a => ⟨by linarith only [((hhc_props σ).2.2 a).2.1], by linarith only [((hhc_props σ).2.2 a).2.2.1]⟩
  have hprob_cl : ∀ σ a, 0 ≤ hcProb d ε σ a ∧ hcProb d ε σ a ≤ 1 := fun σ a => ⟨llt (hprob_open σ a).1, llt (hprob_open σ a).2⟩
  have htraj_kl : ∀ σ j, klDiv (P σ K) (P (flipC j σ) K) ≤ (64 / 3 : ℝ) * (K : ℝ) * ε ^ 2 / (d : ℝ) := by
    intro σ j; rw [traj_kl_chain L (p0_prob d) (p0_prob d)
      (fun _ _ => uWt_pos d) (hprob_cl σ) (hprob_open (flipC j σ)) K]
    have hstage1 : ∑ t ∈ range K, ∑ h : Hist Unit (Cube d) t, P σ t h * klDiv (pushf (L.probe t h) (p0Cube d)) (pushf (L.probe t h) (p0Cube d)) = 0 := sez (fun t _ => sez (fun h _ => by rw [kl_pushf_unit _ (p0_prob d) (p0_prob d), mul_zero]))
    rw [hstage1, zero_add]
    calc ∑ a : Cube d, expP L (p0Cube d) (hcProb d ε σ) K a * klBer (hcProb d ε σ a) (hcProb d ε (flipC j σ) a)
        ≤ ∑ a : Cube d, expP L (p0Cube d) (hcProb d ε σ) K a * ((64 / 3 : ℝ) * ε ^ 2 / (d : ℝ)) := sls (fun a _ => ml (hflip_kl σ a j)
            (sge (fun h _ => mn
              ((traj_prob L (p0_prob d) (hprob_cl σ) K).1 h) (pullCount_nonneg a K h))))
      _ = (64 / 3 : ℝ) * (K : ℝ) * ε ^ 2 / (d : ℝ) := by rw [← sum_mul, expPulls_sum L (p0_prob d) (hprob_cl σ) K]; ring
  have hpair_lb : ∀ σ j, (K : ℝ) / 2 ≤ E σ j (!σ j) + E (flipC j σ) j (σ j) := by
    intro σ j; set σ' := flipC j σ; have hP := traj_prob L (p0_prob d) (hprob_cl σ) K; have hQ := traj_prob L (p0_prob d) (hprob_cl σ') K
    have hcomp : E σ j (!σ j) + E σ j (σ j) = (K : ℝ) := by
      dsimp only [E, expCC]; rw [← sum_add_distrib]; change ∑ h : Hist Unit (Cube d) K, (P σ K h * coordC j (!σ j) K h + P σ K h * coordC j (σ j) K h) = (K : ℝ)
      have h1 : ∀ h : Hist Unit (Cube d) K, P σ K h * coordC j (!σ j) K h + P σ K h * coordC j (σ j) K h = P σ K h * (K : ℝ) := fun h => by rw [← mul_add, add_comm (coordC j (!σ j) K h), coordCount_add_not j (σ j) K h]
      rw [scr rfl (fun h _ => h1 h), ← sum_mul]
      change (∑ h : Hist Unit (Cube d) K, trajP L (p0Cube d) (hcProb d ε σ) K h) * (K : ℝ) = (K : ℝ); rw [hP.2, one_mul]
    have hdiff_le : E σ j (σ j) - E σ' j (σ j) ≤ (K : ℝ) * tvDist (P σ K) (P σ' K) := by
      have heq : E σ j (σ j) - E σ' j (σ j) = ∑ h : Hist Unit (Cube d) K, (P σ K h - P σ' K h) * coordC j (σ j) K h := by
        dsimp only [E, expCC]; rw [← sum_sub_distrib]; exact scr rfl (fun h _ => by ring)
      rw [heq]; exact tv_expectation_bound hP hQ (coordCount_nonneg j (σ j) K) (coordCount_le j (σ j) K)
    have hpin := pinsker_general_ac hP hQ
      (trajProb_ac L (p0_prob d) (fun _ _ => uWt_pos d) (hprob_open σ') K)
    have hε_sq : ε ^ 2 ≤ (1 / 4 : ℝ) * (3 * (d : ℝ) / (32 * (K : ℝ))) := by
      have h1 := pow_le_pow_left₀ (llt hε_pos) (min_le_right _ _) 2
      have h2 : ((1 / 2 : ℝ) * sqrt (3 * (d : ℝ) / (32 * (K : ℝ)))) ^ 2 = (1 / 4 : ℝ) * (3 * (d : ℝ) / (32 * (K : ℝ))) := by rw [mul_pow, sq_sqrt (by positivity)]; norm_num
      linarith only [h1, h2]
    have hkl_half : klDiv (P σ K) (P σ' K) ≤ 1 / 2 := by
      have hmul : (64 / 3 : ℝ) * (K : ℝ) * ε ^ 2 ≤ (64 / 3 : ℝ) * (K : ℝ) * ((1 / 4 : ℝ) * (3 * (d : ℝ) / (32 * (K : ℝ)))) := ml hε_sq (by positivity)
      have hsimp : (64 / 3 : ℝ) * (K : ℝ) * ((1 / 4 : ℝ) * (3 * (d : ℝ) / (32 * (K : ℝ)))) = (d : ℝ) / 2 := by field_simp [ngt hK_pos]; ring
      have h2 : (64 / 3 : ℝ) * (K : ℝ) * ε ^ 2 / (d : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hd_pos]; linarith only [hmul, hsimp]
      linarith only [h2, htraj_kl σ j]
    have htv_nn : 0 ≤ tvDist (P σ K) (P σ' K) := mn (by norm_num) (sge (fun _ _ => abs_nonneg _))
    have htv_le : tvDist (P σ K) (P σ' K) ≤ 1 / 2 := by
      rw [← sqrt_sq htv_nn]; exact le_trans (sqrt_le_sqrt (by linarith only [hpin, hkl_half])) (le_of_eq (sqrt_sq (by norm_num)))
    linarith only [hcomp, hdiff_le, ml htv_le (llt hK_pos)]
  have hsum_j : ∀ j : Fin d, (2 : ℝ) ^ d * ((K : ℝ) / 4) ≤ ∑ σ : Cube d, E σ j (!σ j) := by
    intro j
    have hinv : ∑ σ : Cube d, E σ j (!σ j) = ∑ σ : Cube d, E (flipC j σ) j (σ j) := by
      let e : Cube d ≃ Cube d := (flipCoord_involutive j).toPerm (flipC j); rw [← Equiv.sum_comp e]
      refine scr rfl (fun σ _ => ?_)
      have hbit : (!flipC j σ j) = σ j := by simp [flipC]
      change E (flipC j σ) j (!flipC j σ j) = E (flipC j σ) j (σ j); rw [hbit]
    have hdouble : (2 : ℝ) ^ d * ((K : ℝ) / 2) ≤ 2 * ∑ σ : Cube d, E σ j (!σ j) := by
      rw [show 2 * ∑ σ : Cube d, E σ j (!σ j) = ∑ σ : Cube d, (E σ j (!σ j) + E (flipC j σ) j (σ j)) by
        rw [sum_add_distrib, ← hinv]; ring]
      calc (2 : ℝ) ^ d * ((K : ℝ) / 2) = ∑ _σ : Cube d, ((K : ℝ) / 2) := by
            rw [sum_const, card_univ, card_cube, nsmul_eq_mul]; push_cast; rfl
        _ ≤ ∑ σ : Cube d, (E σ j (!σ j) + E (flipC j σ) j (σ j)) := sls (fun σ _ => hpair_lb σ j)
    linarith only [hdouble]
  have hsum_reg : (2 : ℝ) ^ d * ((ε * (K : ℝ) * sqrt (d : ℝ)) / 2) ≤ ∑ σ : Cube d, hcReg L ε σ K := by
    unfold hcReg; rw [← mul_sum, sum_comm]; have hsum_all := sls (fun j (_ : j ∈ univ) => hsum_j j)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_all
    have hmul := ml hsum_all
      (dn (show (0 : ℝ) ≤ 2 * ε by linarith only [hε_pos]) (llt hsd_pos))
    have hsimp : (2 * ε / sqrt (d : ℝ)) * ((d : ℝ) * ((2 : ℝ) ^ d * ((K : ℝ) / 4))) = (2 : ℝ) ^ d * (ε * (K : ℝ) * sqrt (d : ℝ) / 2) := by field_simp [ngt hsd_pos]; nlinarith only [hsd_sq]
    linarith only [hmul, hsimp]
  have hmin_eq : ε * (K : ℝ) * sqrt (d : ℝ) / 2 = min ((K : ℝ) / 8) ((sqrt 6 / 32) * (d : ℝ) * sqrt (K : ℝ)) := by
    dsimp only [ε]; rw [min_mul_of_nonneg _ _ (llt hK_pos), min_mul_of_nonneg _ _ (llt hsd_pos), min_div_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1
    · field_simp [ngt hsd_pos]; ring
    · have hsqrt_alg : sqrt (3 * (d : ℝ) / (32 * (K : ℝ))) * (K : ℝ) * sqrt (d : ℝ) = (sqrt 6 / 8) * (d : ℝ) * sqrt (K : ℝ) := by
        rw [show 3 * (d : ℝ) / (32 * (K : ℝ)) = (6 / 64 : ℝ) * ((d : ℝ) / (K : ℝ)) by rw [div_mul_eq_div_div]; ring, sqrt_mul (by norm_num), sqrt_div (by norm_num), sqrt_div (llt hd_pos), show sqrt (64 : ℝ) = 8 by rw [show (64 : ℝ) = 8 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
        have hKsq := mul_self_sqrt (llt hK_pos); have hdsq := mul_self_sqrt (llt hd_pos); field_simp [ngt (sqrt_pos.mpr hK_pos)]; nlinarith only [hKsq, hdsq]
      calc (1 / 2 : ℝ) * sqrt (3 * (d : ℝ) / (32 * (K : ℝ))) * (K : ℝ) * sqrt (d : ℝ) / 2
          = (1 / 4 : ℝ) * (sqrt (3 * (d : ℝ) / (32 * (K : ℝ))) * (K : ℝ) * sqrt (d : ℝ)) := by ring
        _ = (sqrt 6 / 32) * (d : ℝ) * sqrt (K : ℝ) := by rw [hsqrt_alg]; ring
  rw [hmin_eq] at hsum_reg; by_contra hnone; push_neg at hnone
  have hlt : ∑ σ : Cube d, hcReg L ε σ K < ∑ _σ : Cube d, min ((K : ℝ) / 8) ((sqrt 6 / 32) * (d : ℝ) * sqrt (K : ℝ)) := sum_lt_sum_of_nonempty univ_nonempty (fun σ _ => hnone σ)
  rw [sum_const, card_univ, card_cube, nsmul_eq_mul] at hlt; push_cast at hlt; linarith only [hsum_reg, hlt]
end Theorem4AHypercube


end H15_10

-- Public target comparisons and axiom reports.
example : H15_10.theorem4B_1_dpi_equality_stmt := H15_10.theorem4B_1_dpi_equality
#print axioms H15_10.theorem4B_1_dpi_equality
example : H15_10.theorem4B_2_binary_support_stmt := H15_10.theorem4B_2_binary_support
#print axioms H15_10.theorem4B_2_binary_support
example : H15_10.lemma1_1_bernoulli_kl_sandwich_stmt := H15_10.lemma1_1_bernoulli_kl_sandwich
#print axioms H15_10.lemma1_1_bernoulli_kl_sandwich
example : H15_10.lemma1_2_reverse_bernoulli_kl_stmt := H15_10.lemma1_2_reverse_bernoulli_kl
#print axioms H15_10.lemma1_2_reverse_bernoulli_kl
example : H15_10.lemma1_3_bsc_kl_lower_stmt := H15_10.lemma1_3_bsc_kl_lower
#print axioms H15_10.lemma1_3_bsc_kl_lower
example : H15_10.lemma2_level1_walsh_fourier_stmt := H15_10.lemma2_level1_walsh_fourier
#print axioms H15_10.lemma2_level1_walsh_fourier
example : H15_10.lemma3_probe_kl_bottleneck_stmt := H15_10.lemma3_probe_kl_bottleneck
#print axioms H15_10.lemma3_probe_kl_bottleneck
example : H15_10.prop1_2_lock_bellman_and_vtr_residual_stmt := H15_10.prop1_2_lock_bellman_and_vtr_residual
#print axioms H15_10.prop1_2_lock_bellman_and_vtr_residual
example : H15_10.prop1_2_lock_exact_eluder_dimension_stmt := H15_10.prop1_2_lock_exact_eluder_dimension
#print axioms H15_10.prop1_2_lock_exact_eluder_dimension
example : H15_10.theorem1_1_lock_obs_mle_bounds_stmt := H15_10.theorem1_1_lock_obs_mle_bounds
#print axioms H15_10.theorem1_1_lock_obs_mle_bounds
example : H15_10.theorem1_2_lock_vtr_minimax_lower_bound_stmt := H15_10.theorem1_2_lock_vtr_minimax_lower_bound
#print axioms H15_10.theorem1_2_lock_vtr_minimax_lower_bound
example : H15_10.prop2_1_lin_mixture_validity_and_moments_stmt := H15_10.prop2_1_lin_mixture_validity_and_moments
#print axioms H15_10.prop2_1_lin_mixture_validity_and_moments
example : H15_10.prop2_2_primal_tangent_gram_invariance_stmt := H15_10.prop2_2_primal_tangent_gram_invariance
#print axioms H15_10.prop2_2_primal_tangent_gram_invariance
example : H15_10.prop2_1_4_hellinger_equivalence_stmt := H15_10.prop2_1_4_hellinger_equivalence
#print axioms H15_10.prop2_1_4_hellinger_equivalence
example : H15_10.theorem2_obs_predictive_analytical_bounds_stmt := H15_10.theorem2_obs_predictive_analytical_bounds
#print axioms H15_10.theorem2_obs_predictive_analytical_bounds
example : H15_10.theorem3_1_lin_vtr_minimax_lower_bound_stmt := H15_10.theorem3_1_lin_vtr_minimax_lower_bound
#print axioms H15_10.theorem3_1_lin_vtr_minimax_lower_bound
example : H15_10.theorem3_2_lin_mprobe_minimax_lower_bound_stmt := H15_10.theorem3_2_lin_mprobe_minimax_lower_bound
#print axioms H15_10.theorem3_2_lin_mprobe_minimax_lower_bound
example : H15_10.theorem4A_hc_validity_and_assouad_lower_bound_stmt := H15_10.theorem4A_hc_validity_and_assouad_lower_bound
#print axioms H15_10.theorem4A_hc_validity_and_assouad_lower_bound

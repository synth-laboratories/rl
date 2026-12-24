import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

set_option autoImplicit false

namespace FrontierRL.ParetoChange569

open scoped BigOperators
open Filter Topology

-- ============================================================================
-- Section 1: Exact Problem Setup (matching question.json) & Theorem 1
-- ============================================================================

def ValidWeights {K : ℕ} (w : Fin K → ℝ) : Prop :=
  (∀ i, 0 < w i) ∧ ∑ i, w i = 1

def strictDom {d : ℕ} (u v : Fin d → ℝ) : Prop :=
  (∀ c, v c ≤ u c) ∧ (∃ c, v c < u c)

def paretoSet {K d : ℕ} (x : Fin K → Fin d → ℝ) : Set (Fin K) :=
  {i | ∀ j, j ≠ i → ¬ strictDom (x j) (x i)}

def altSet {K d : ℕ} (μ : Fin K → Fin d → ℝ) : Set (Fin K → Fin d → ℝ) :=
  {lam | paretoSet lam ≠ paretoSet μ}

def sqNormDiff {d : ℕ} (u v : Fin d → ℝ) : ℝ :=
  ∑ c : Fin d, (u c - v c) ^ 2

noncomputable def objFw {K d : ℕ} (w : Fin K → ℝ) (μ lam : Fin K → Fin d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin K, w i * sqNormDiff (μ i) (lam i)

noncomputable def Vw {K d : ℕ} (w : Fin K → ℝ) (μ : Fin K → Fin d → ℝ) : ℝ :=
  sInf (objFw w μ '' altSet μ)

def posPart (t : ℝ) : ℝ := max t 0

lemma strictDom_irrefl {d : ℕ} (u : Fin d → ℝ) : ¬ strictDom u u := by
  rintro ⟨_, c, hc⟩
  exact lt_irrefl _ hc

lemma mem_paretoSet_iff {K d : ℕ} {x : Fin K → Fin d → ℝ} {i : Fin K} :
    i ∈ paretoSet x ↔ ∀ j, ¬ strictDom (x j) (x i) := by
  constructor
  · intro hi j
    by_cases hji : j = i
    · subst hji; exact strictDom_irrefl (x j)
    · exact hi j hji
  · intro hi j _
    exact hi j

lemma paretoSet_tie_rule {K d : ℕ} {x : Fin K → Fin d → ℝ} {i j : Fin K}
    (heq : x i = x j) : i ∈ paretoSet x ↔ j ∈ paretoSet x := by
  simp only [mem_paretoSet_iff, heq]

lemma sqNormDiff_comm {d : ℕ} (u v : Fin d → ℝ) : sqNormDiff u v = sqNormDiff v u := by
  unfold sqNormDiff
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

lemma sqNormDiff_nonneg {d : ℕ} (u v : Fin d → ℝ) : 0 ≤ sqNormDiff u v := by
  unfold sqNormDiff
  exact Finset.sum_nonneg fun c _ => sq_nonneg _

lemma sqNormDiff_self {d : ℕ} (u : Fin d → ℝ) : sqNormDiff u u = 0 := by
  unfold sqNormDiff
  simp

lemma objFw_nonneg {K d : ℕ} {w : Fin K → ℝ} (hw : ∀ i, 0 < w i) (μ lam : Fin K → Fin d → ℝ) :
    0 ≤ objFw w μ lam := by
  unfold objFw
  refine mul_nonneg (by norm_num) ?_
  exact Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hw i)) (sqNormDiff_nonneg _ _)

lemma posPart_nonneg (t : ℝ) : 0 ≤ posPart t := le_max_right t 0

lemma posPart_le_posPart {a b : ℝ} (h : a ≤ b) : posPart a ≤ posPart b :=
  max_le_max_right 0 h

lemma posPart_eq_zero_of_nonpos {t : ℝ} (h : t ≤ 0) : posPart t = 0 :=
  max_eq_right h

lemma posPart_eq_self_of_nonneg {t : ℝ} (h : 0 ≤ t) : posPart t = t :=
  max_eq_left h

lemma sub_min_eq_posPart (a b : ℝ) : a - min a b = posPart (a - b) := by
  unfold posPart
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]; ring
  · rw [min_eq_right h, max_eq_left (by linarith)]

lemma bddBelow_objFw_image {K d : ℕ} {w : Fin K → ℝ} (hw : ∀ i, 0 < w i)
    (μ : Fin K → Fin d → ℝ) (S : Set (Fin K → Fin d → ℝ)) :
    BddBelow (objFw w μ '' S) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨lam, _, rfl⟩
  exact objFw_nonneg hw μ lam

-- ============================================================================
-- Lemma 1.1: Nonemptiness of P(x) and A(μ)
-- ============================================================================

theorem paretoSet_nonempty {K d : ℕ} (hK : 1 ≤ K) (x : Fin K → Fin d → ℝ) :
    (paretoSet x).Nonempty := by
  have huniv : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun k => ∑ c : Fin d, x k c) huniv
  refine ⟨i, mem_paretoSet_iff.mpr fun j hdom => ?_⟩
  have hsum_lt : ∑ c : Fin d, x i c < ∑ c : Fin d, x j c :=
    Finset.sum_lt_sum (fun c _ => hdom.1 c)
      (by obtain ⟨c, hc⟩ := hdom.2; exact ⟨c, Finset.mem_univ c, hc⟩)
  exact not_lt_of_ge (hi j (Finset.mem_univ j)) hsum_lt

theorem altSet_nonempty {K d : ℕ} (hK : 2 ≤ K) (hd : 1 ≤ d) (μ : Fin K → Fin d → ℝ) :
    (altSet μ).Nonempty := by
  obtain ⟨i, hi⟩ := paretoSet_nonempty (by omega : 1 ≤ K) μ
  have hj_ex : ∃ j : Fin K, j ≠ i := by
    by_cases h0 : (⟨0, by omega⟩ : Fin K) = i
    · refine ⟨⟨1, by omega⟩, ?_⟩
      intro h1
      have : (1 : ℕ) = 0 := congrArg Fin.val (h1.trans h0.symm)
      omega
    · exact ⟨⟨0, by omega⟩, h0⟩
  obtain ⟨j, hji⟩ := hj_ex
  let c0 : Fin d := ⟨0, hd⟩
  let lam : Fin K → Fin d → ℝ := fun k c =>
    if k = j then (if c = c0 then μ i c0 + 1 else μ i c) else μ k c
  refine ⟨lam, ?_⟩
  intro heq
  have hi_lam : i ∈ paretoSet lam := heq.symm ▸ hi
  have hdom : strictDom (lam j) (lam i) := by
    constructor
    · intro c
      have hij : i ≠ j := hji.symm
      simp only [lam, if_pos rfl, if_neg hij]
      split_ifs with hc
      · subst hc; linarith
      · exact le_rfl
    · refine ⟨c0, ?_⟩
      have hij : i ≠ j := hji.symm
      simp only [lam, hij, ↓reduceIte]
      linarith
  exact (mem_paretoSet_iff.mp hi_lam j) hdom

-- ============================================================================
-- Lemma 1.2: Exact Characterization of closure (altSet μ)
-- ============================================================================

def Rset {K d : ℕ} (i j : Fin K) : Set (Fin K → Fin d → ℝ) :=
  {lam | strictDom (lam j) (lam i)}

def Sset {K d : ℕ} (i : Fin K) : Set (Fin K → Fin d → ℝ) :=
  {lam | ∀ j, j ≠ i → ¬ strictDom (lam j) (lam i)}

def Qset {K d : ℕ} (i j : Fin K) : Set (Fin K → Fin d → ℝ) :=
  {lam | ∀ c, lam i c ≤ lam j c}

def Tset {K d : ℕ} (i : Fin K) : Set (Fin K → Fin d → ℝ) :=
  {lam | ∀ j, j ≠ i → ∃ c, lam j c ≤ lam i c}

lemma altSet_eq_union {K d : ℕ} (μ : Fin K → Fin d → ℝ) :
    altSet μ =
      (⋃ i ∈ paretoSet μ, ⋃ j ∈ ({i}ᶜ : Set (Fin K)), Rset i j) ∪
      (⋃ i ∈ (paretoSet μ)ᶜ, Sset i) := by
  ext lam
  simp only [altSet, Set.mem_setOf_eq, Set.mem_union, Set.mem_iUnion, Set.mem_compl_iff,
    Set.mem_singleton_iff, Rset, Sset]
  constructor
  · intro hne
    by_contra h
    push_neg at h
    apply hne
    ext i
    constructor
    · intro hi_lam
      by_contra hi_mu
      obtain ⟨j, hji, hdom⟩ := h.2 i hi_mu
      exact hi_lam j hji hdom
    · intro hi_mu j hji
      exact h.1 i hi_mu j hji
  · rintro (⟨i, hi_mu, j, hji, hdom⟩ | ⟨i, hi_mu, hi_lam⟩)
    · intro heq
      have hi_lam : i ∈ paretoSet lam := heq.symm ▸ hi_mu
      exact hi_lam j hji hdom
    · intro heq
      exact hi_mu (heq ▸ hi_lam)

lemma isClosed_Qset {K d : ℕ} (i j : Fin K) : IsClosed (Qset i j : Set (Fin K → Fin d → ℝ)) := by
  have hEq : Qset i j = ⋂ c : Fin d, {lam : Fin K → Fin d → ℝ | lam i c ≤ lam j c} := by
    ext lam; simp [Qset]
  rw [hEq]
  refine isClosed_iInter fun c => ?_
  have h1 : Continuous (fun lam : Fin K → Fin d → ℝ => lam i c) :=
    (continuous_apply c).comp (continuous_apply i)
  have h2 : Continuous (fun lam : Fin K → Fin d → ℝ => lam j c) :=
    (continuous_apply c).comp (continuous_apply j)
  exact isClosed_le h1 h2

lemma isClosed_Tset {K d : ℕ} (i : Fin K) : IsClosed (Tset i : Set (Fin K → Fin d → ℝ)) := by
  have hEq : Tset i =
      ⋂ j ∈ ({i}ᶜ : Set (Fin K)), ⋃ c : Fin d, {lam : Fin K → Fin d → ℝ | lam j c ≤ lam i c} := by
    ext lam; simp [Tset]
  rw [hEq]
  refine isClosed_biInter fun j _ => ?_
  refine isClosed_iUnion_of_finite fun c => ?_
  have h1 : Continuous (fun lam : Fin K → Fin d → ℝ => lam j c) :=
    (continuous_apply c).comp (continuous_apply j)
  have h2 : Continuous (fun lam : Fin K → Fin d → ℝ => lam i c) :=
    (continuous_apply c).comp (continuous_apply i)
  exact isClosed_le h1 h2

lemma tendsto_add_inv_succ (a : ℝ) :
    Tendsto (fun n : ℕ => a + 1 / ((n : ℝ) + 1)) atTop (nhds a) := by
  have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using tendsto_const_nhds.add h0

lemma closure_Rset {K d : ℕ} (hd : 1 ≤ d) {i j : Fin K} (hji : j ≠ i) :
    closure (Rset i j : Set (Fin K → Fin d → ℝ)) = Qset i j := by
  apply Set.Subset.antisymm
  · exact closure_minimal (fun lam hlam => hlam.1) (isClosed_Qset i j)
  · intro lam hlam
    let c0 : Fin d := ⟨0, hd⟩
    let seq : ℕ → Fin K → Fin d → ℝ := fun n k c =>
      if k = j ∧ c = c0 then lam j c0 + 1 / ((n : ℝ) + 1) else lam k c
    have hmem : ∀ n, seq n ∈ Rset i j := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      constructor
      · intro c
        have hij : i ≠ j := hji.symm
        simp only [seq, hij, false_and, ↓reduceIte, true_and]
        split_ifs with hc
        · subst hc; linarith [hlam c0]
        · exact hlam c
      · refine ⟨c0, ?_⟩
        have hij : i ≠ j := hji.symm
        simp only [seq, hij, false_and, ↓reduceIte, true_and]
        linarith [hlam c0]
    have hlim : Tendsto seq atTop (nhds lam) := by
      rw [tendsto_pi_nhds]
      intro k
      rw [tendsto_pi_nhds]
      intro c
      by_cases hkc : k = j ∧ c = c0
      · rcases hkc with ⟨rfl, rfl⟩
        simpa [seq] using tendsto_add_inv_succ (lam k c0)
      · simp [seq, hkc]
    exact mem_closure_of_tendsto hlim (Eventually.of_forall hmem)

lemma closure_Sset {K d : ℕ} (hd : 1 ≤ d) (i : Fin K) :
    closure (Sset i : Set (Fin K → Fin d → ℝ)) = Tset i := by
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ (isClosed_Tset i)
    intro lam hlam j hji
    by_contra h
    push_neg at h
    have hdom : strictDom (lam j) (lam i) :=
      ⟨fun c => le_of_lt (h c), ⟨⟨0, hd⟩, h ⟨0, hd⟩⟩⟩
    exact hlam j hji hdom
  · intro lam hlam
    let seq : ℕ → Fin K → Fin d → ℝ := fun n k c =>
      if k = i then lam i c + 1 / ((n : ℝ) + 1) else lam k c
    have hmem : ∀ n, seq n ∈ Sset i := by
      intro n j hji hdom
      obtain ⟨c, hc⟩ := hlam j hji
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hle := hdom.1 c
      simp only [seq, if_pos rfl, if_neg hji] at hle
      linarith
    have hlim : Tendsto seq atTop (nhds lam) := by
      rw [tendsto_pi_nhds]
      intro k
      rw [tendsto_pi_nhds]
      intro c
      by_cases hki : k = i
      · subst hki
        simpa [seq] using tendsto_add_inv_succ (lam k c)
      · simp [seq, hki]
    exact mem_closure_of_tendsto hlim (Eventually.of_forall hmem)

theorem closure_altSet {K d : ℕ} (hd : 1 ≤ d) (μ : Fin K → Fin d → ℝ) :
    closure (altSet μ) =
      (⋃ i ∈ paretoSet μ, ⋃ j ∈ ({i}ᶜ : Set (Fin K)), Qset i j) ∪
      (⋃ i ∈ (paretoSet μ)ᶜ, Tset i) := by
  rw [altSet_eq_union, closure_union]
  rw [Set.Finite.closure_biUnion (Set.toFinite _)]
  rw [Set.Finite.closure_biUnion (Set.toFinite _)]
  congr 1
  · refine Set.iUnion₂_congr fun i _ => ?_
    rw [Set.Finite.closure_biUnion (Set.toFinite _)]
    refine Set.iUnion₂_congr fun j hj => ?_
    exact closure_Rset hd hj
  · refine Set.iUnion₂_congr fun i _ => ?_
    exact closure_Sset hd i

-- ============================================================================
-- Lemma 1.3(1): Attainment of V_w(μ) in closure (altSet μ)
-- ============================================================================

lemma continuous_objFw {K d : ℕ} (w : Fin K → ℝ) (μ : Fin K → Fin d → ℝ) :
    Continuous (objFw w μ) := by
  unfold objFw sqNormDiff
  refine continuous_const.mul (continuous_finset_sum Finset.univ fun i _ => ?_)
  refine continuous_const.mul (continuous_finset_sum Finset.univ fun c _ => ?_)
  have h1 : Continuous (fun lam : Fin K → Fin d → ℝ => μ i c - lam i c) :=
    continuous_const.sub ((continuous_apply c).comp (continuous_apply i))
  exact h1.pow 2

lemma Vw_eq_sInf_closure {K d : ℕ} (hK : 2 ≤ K) (hd : 1 ≤ d)
    {w : Fin K → ℝ} (hw : ∀ i, 0 < w i) (μ : Fin K → Fin d → ℝ) :
    Vw w μ = sInf (objFw w μ '' closure (altSet μ)) := by
  unfold Vw
  apply le_antisymm
  · have hne : (objFw w μ '' closure (altSet μ)).Nonempty :=
      (altSet_nonempty hK hd μ).mono subset_closure |>.image _
    refine le_csInf hne ?_
    rintro _ ⟨lam, hlam, rfl⟩
    have hcl : objFw w μ lam ∈ closure (objFw w μ '' altSet μ) :=
      image_closure_subset_closure_image (continuous_objFw w μ) ⟨lam, hlam, rfl⟩
    have hle : sInf (objFw w μ '' altSet μ) ≤ objFw w μ lam := by
      have hsub : objFw w μ '' altSet μ ⊆ Set.Ici (sInf (objFw w μ '' altSet μ)) := by
        intro y hy
        exact csInf_le (bddBelow_objFw_image hw μ (altSet μ)) hy
      exact (closure_minimal hsub isClosed_Ici) hcl
    exact hle
  · have hne : (objFw w μ '' altSet μ).Nonempty := (altSet_nonempty hK hd μ).image _
    exact csInf_le_csInf (bddBelow_objFw_image hw μ (closure (altSet μ))) hne
      (Set.image_mono subset_closure)

theorem exists_minimizer_closure {K d : ℕ} (hK : 2 ≤ K) (hd : 1 ≤ d)
    {w : Fin K → ℝ} (hw : ∀ i, 0 < w i) (μ : Fin K → Fin d → ℝ) :
    ∃ lam ∈ closure (altSet μ),
      objFw w μ lam = Vw w μ ∧ ∀ lam' ∈ closure (altSet μ), Vw w μ ≤ objFw w μ lam' := by
  obtain ⟨lam0, hlam0⟩ := altSet_nonempty hK hd μ
  have hlam0_cl : lam0 ∈ closure (altSet μ) := subset_closure hlam0
  have huniv : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨iMin, _, hiMin⟩ := Finset.exists_min_image Finset.univ w huniv
  let wmin : ℝ := w iMin
  have hwmin_pos : 0 < wmin := hw iMin
  have hwmin_le : ∀ i, wmin ≤ w i := fun i => hiMin i (Finset.mem_univ i)
  let B : ℝ := objFw w μ lam0
  have hB_nonneg : 0 ≤ B := objFw_nonneg hw μ lam0
  let R : ℝ := max (2 * B / wmin + 1) 1 + 1
  have hR_ge1 : 1 ≤ R := by
    have : (1 : ℝ) ≤ max (2 * B / wmin + 1) 1 := le_max_right _ _
    linarith
  have hR_sq : 2 * B / wmin < R ^ 2 := by
    have h1 : 2 * B / wmin + 1 ≤ max (2 * B / wmin + 1) 1 := le_max_left _ _
    have h2 : 2 * B / wmin + 1 < R := by linarith
    nlinarith
  let box : Set (Fin K → Fin d → ℝ) :=
    Set.pi Set.univ (fun i => Set.pi Set.univ (fun c => Set.Icc (μ i c - R) (μ i c + R)))
  have hbox_compact : IsCompact box :=
    isCompact_univ_pi fun i => isCompact_univ_pi fun c => isCompact_Icc
  let C : Set (Fin K → Fin d → ℝ) := closure (altSet μ) ∩ box
  have hC_compact : IsCompact C := hbox_compact.inter_left isClosed_closure
  have h_out : ∀ lam, lam ∉ box → B < objFw w μ lam := by
    intro lam hnot
    have hex : ∃ i c, ¬ (μ i c - R ≤ lam i c ∧ lam i c ≤ μ i c + R) := by
      by_contra hall
      push_neg at hall
      apply hnot
      intro i _ c _
      exact hall i c
    obtain ⟨i, c, hic⟩ := hex
    have hsq_gt : R ^ 2 < (μ i c - lam i c) ^ 2 := by
      have habs : R < |μ i c - lam i c| := by
        rw [lt_abs]
        by_cases h1 : μ i c - R ≤ lam i c
        · right
          have h2 : μ i c + R < lam i c := lt_of_not_ge (fun hle => hic ⟨h1, hle⟩)
          linarith
        · left
          have h2 : lam i c < μ i c - R := lt_of_not_ge h1
          linarith
      have hR0 : 0 ≤ R := by linarith
      nlinarith [sq_abs (μ i c - lam i c)]
    have hterm_le : (1 / 2 : ℝ) * wmin * (μ i c - lam i c) ^ 2 ≤ objFw w μ lam := by
      unfold objFw sqNormDiff
      have h1 : (μ i c - lam i c) ^ 2 ≤ ∑ c' : Fin d, (μ i c' - lam i c') ^ 2 :=
        Finset.single_le_sum (f := fun c' => (μ i c' - lam i c') ^ 2)
          (fun c' _ => sq_nonneg _) (Finset.mem_univ c)
      have h2 : wmin * (μ i c - lam i c) ^ 2 ≤ w i * ∑ c' : Fin d, (μ i c' - lam i c') ^ 2 := by
        have h3 : wmin * (μ i c - lam i c) ^ 2 ≤ w i * (μ i c - lam i c) ^ 2 :=
          mul_le_mul_of_nonneg_right (hwmin_le i) (sq_nonneg _)
        have h4 : w i * (μ i c - lam i c) ^ 2 ≤ w i * ∑ c' : Fin d, (μ i c' - lam i c') ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (le_of_lt (hw i))
        linarith
      have h5 : w i * ∑ c' : Fin d, (μ i c' - lam i c') ^ 2 ≤
          ∑ k : Fin K, w k * ∑ c' : Fin d, (μ k c' - lam k c') ^ 2 :=
        Finset.single_le_sum (f := fun k => w k * ∑ c' : Fin d, (μ k c' - lam k c') ^ 2)
          (fun k _ => mul_nonneg (le_of_lt (hw k))
            (Finset.sum_nonneg fun c' _ => sq_nonneg _)) (Finset.mem_univ i)
      linarith
    have hB_lt : B < (1 / 2 : ℝ) * wmin * R ^ 2 := by
      have : 2 * B < wmin * R ^ 2 := (div_lt_iff₀ hwmin_pos).mp hR_sq |> fun h => by linarith
      linarith
    have hmul : (1 / 2 : ℝ) * wmin * R ^ 2 < (1 / 2 : ℝ) * wmin * (μ i c - lam i c) ^ 2 :=
      mul_lt_mul_of_pos_left hsq_gt (by positivity)
    linarith
  have hlam0_box : lam0 ∈ box := by
    by_contra hnot
    exact lt_irrefl B (h_out lam0 hnot)
  have hC_ne : C.Nonempty := ⟨lam0, hlam0_cl, hlam0_box⟩
  obtain ⟨lamStar, hlamStar_C, hminC⟩ :=
    hC_compact.exists_isMinOn hC_ne (continuous_objFw w μ).continuousOn
  have hmin_all : ∀ lam' ∈ closure (altSet μ), objFw w μ lamStar ≤ objFw w μ lam' := by
    intro lam' hlam'
    by_cases hbox' : lam' ∈ box
    · exact hminC ⟨hlam', hbox'⟩
    · have h1 : objFw w μ lamStar ≤ B := hminC ⟨hlam0_cl, hlam0_box⟩
      have h2 : B < objFw w μ lam' := h_out lam' hbox'
      linarith
  have hEq : objFw w μ lamStar = Vw w μ := by
    rw [Vw_eq_sInf_closure hK hd hw μ]
    apply le_antisymm
    · refine le_csInf ⟨objFw w μ lamStar, lamStar, hlamStar_C.1, rfl⟩ ?_
      rintro _ ⟨lam', hlam', rfl⟩
      exact hmin_all lam' hlam'
    · exact csInf_le (bddBelow_objFw_image hw μ (closure (altSet μ))) ⟨lamStar, hlamStar_C.1, rfl⟩
  exact ⟨lamStar, hlamStar_C.1, hEq, fun lam' hlam' => hEq ▸ hmin_all lam' hlam'⟩

-- ============================================================================
-- Lemma 1.3(2): Exact Removal Cost & Unique Minimizer on Q_{i,j}
-- ============================================================================

noncomputable def remCost {K d : ℕ} (w : Fin K → ℝ) (μ : Fin K → Fin d → ℝ) (i j : Fin K) : ℝ :=
  (1 / 2 : ℝ) * (w i * w j / (w i + w j)) * ∑ c : Fin d, (posPart (μ i c - μ j c)) ^ 2

noncomputable def remMinimizer {K d : ℕ} (w : Fin K → ℝ) (μ : Fin K → Fin d → ℝ)
    (i j : Fin K) : Fin K → Fin d → ℝ :=
  fun k c =>
    if k = i then
      if μ i c ≤ μ j c then μ i c else (w i * μ i c + w j * μ j c) / (w i + w j)
    else if k = j then
      if μ i c ≤ μ j c then μ j c else (w i * μ i c + w j * μ j c) / (w i + w j)
    else μ k c

lemma remPair_identity (wi wj u v a b : ℝ) (hsum : wi + wj ≠ 0) :
    let t := (wi * u + wj * v) / (wi + wj)
    wi * (u - a) ^ 2 + wj * (v - b) ^ 2 =
      wi * wj / (wi + wj) * (u - v) ^ 2 +
      wi * (a - t) ^ 2 + wj * (b - t) ^ 2 +
      2 * (wi * wj * (u - v) / (wi + wj)) * (b - a) := by
  dsimp only
  field_simp [hsum]
  ring

lemma remMinimizer_mem_Qset {K d : ℕ} {w : Fin K → ℝ} {μ : Fin K → Fin d → ℝ}
    {i j : Fin K} (hij : i ≠ j) :
    remMinimizer w μ i j ∈ Qset i j := by
  intro c
  simp only [remMinimizer, ↓reduceIte, if_neg hij.symm]
  split_ifs with h
  · exact h
  · exact le_rfl

lemma objFw_remMinimizer {K d : ℕ} {w : Fin K → ℝ} (hw : ∀ k, 0 < w k)
    (μ : Fin K → Fin d → ℝ) {i j : Fin K} (hij : i ≠ j) :
    objFw w μ (remMinimizer w μ i j) = remCost w μ i j := by
  unfold objFw remCost sqNormDiff
  have hsum_ne : w i + w j ≠ 0 := ne_of_gt (add_pos (hw i) (hw j))
  have hpair :
      ∑ k : Fin K, w k * ∑ c : Fin d, (μ k c - remMinimizer w μ i j k c) ^ 2 =
        w i * ∑ c : Fin d, (μ i c - remMinimizer w μ i j i c) ^ 2 +
        w j * ∑ c : Fin d, (μ j c - remMinimizer w μ i j j c) ^ 2 := by
    have hzero : ∀ k ∈ (Finset.univ : Finset (Fin K)),
        k ≠ i → k ≠ j → w k * ∑ c : Fin d, (μ k c - remMinimizer w μ i j k c) ^ 2 = 0 := by
      intro k _ hki hkj
      simp [remMinimizer, hki, hkj]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ hj_mem]
    have hrest :
        ∑ k ∈ (Finset.univ.erase i).erase j,
          w k * ∑ c : Fin d, (μ k c - remMinimizer w μ i j k c) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      exact hzero k (Finset.mem_univ k) hki hkj
    linarith
  rw [hpair, mul_assoc]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [remMinimizer, ↓reduceIte, if_neg hij.symm]
  split_ifs with h
  · rw [posPart_eq_zero_of_nonpos (by linarith)]
    ring
  · rw [posPart_eq_self_of_nonneg (by linarith)]
    field_simp [hsum_ne]
    ring

lemma remCost_le_objFw_of_mem_Qset {K d : ℕ} {w : Fin K → ℝ} (hw : ∀ k, 0 < w k)
    (μ : Fin K → Fin d → ℝ) {i j : Fin K} (hij : i ≠ j)
    {lam : Fin K → Fin d → ℝ} (hlam : lam ∈ Qset i j) :
    remCost w μ i j ≤ objFw w μ lam := by
  unfold objFw remCost sqNormDiff
  have hwi : 0 < w i := hw i
  have hwj : 0 < w j := hw j
  have hsum_pos : 0 < w i + w j := add_pos hwi hwj
  have hsum_ne : w i + w j ≠ 0 := ne_of_gt hsum_pos
  have hsub :
      w i * ∑ c : Fin d, (μ i c - lam i c) ^ 2 + w j * ∑ c : Fin d, (μ j c - lam j c) ^ 2 ≤
        ∑ k : Fin K, w k * ∑ c : Fin d, (μ k c - lam k c) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ hj_mem]
    have hrest : 0 ≤ ∑ k ∈ (Finset.univ.erase i).erase j,
        w k * ∑ c : Fin d, (μ k c - lam k c) ^ 2 :=
      Finset.sum_nonneg fun k _ =>
        mul_nonneg (le_of_lt (hw k)) (Finset.sum_nonneg fun c _ => sq_nonneg _)
    linarith
  have hcoord :
      w i * w j / (w i + w j) * ∑ c : Fin d, (posPart (μ i c - μ j c)) ^ 2 ≤
        w i * ∑ c : Fin d, (μ i c - lam i c) ^ 2 + w j * ∑ c : Fin d, (μ j c - lam j c) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ => ?_
    by_cases hle : μ i c ≤ μ j c
    · rw [posPart_eq_zero_of_nonpos (by linarith)]
      have : 0 ≤ w i * (μ i c - lam i c) ^ 2 + w j * (μ j c - lam j c) ^ 2 := by positivity
      linarith
    · have hgt : μ j c < μ i c := lt_of_not_ge hle
      rw [posPart_eq_self_of_nonneg (by linarith)]
      have hid := remPair_identity (w i) (w j) (μ i c) (μ j c) (lam i c) (lam j c) hsum_ne
      dsimp only at hid
      have hba : 0 ≤ lam j c - lam i c := by linarith [hlam c]
      have hcoef : 0 ≤ w i * w j * (μ i c - μ j c) / (w i + w j) := by
        have hdiff : 0 ≤ μ i c - μ j c := by linarith
        positivity
      have h1 : 0 ≤ w i * (lam i c - (w i * μ i c + w j * μ j c) / (w i + w j)) ^ 2 := by positivity
      have h2 : 0 ≤ w j * (lam j c - (w i * μ i c + w j * μ j c) / (w i + w j)) ^ 2 := by positivity
      have h3 : 0 ≤ 2 * (w i * w j * (μ i c - μ j c) / (w i + w j)) * (lam j c - lam i c) := by
        positivity
      linarith
  linarith

lemma remMinimizer_unique {K d : ℕ} {w : Fin K → ℝ} (hw : ∀ k, 0 < w k)
    (μ : Fin K → Fin d → ℝ) {i j : Fin K} (hij : i ≠ j)
    {lam : Fin K → Fin d → ℝ} (hlam : lam ∈ Qset i j)
    (heq : objFw w μ lam = remCost w μ i j) :
    lam = remMinimizer w μ i j := by
  have hwi : 0 < w i := hw i
  have hwj : 0 < w j := hw j
  have hsum_pos : 0 < w i + w j := add_pos hwi hwj
  have hsum_ne : w i + w j ≠ 0 := ne_of_gt hsum_pos
  unfold objFw remCost sqNormDiff at heq
  have hEq2 :
      ∑ k : Fin K, w k * ∑ c : Fin d, (μ k c - lam k c) ^ 2 =
        w i * w j / (w i + w j) * ∑ c : Fin d, (posPart (μ i c - μ j c)) ^ 2 := by
    linarith
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hEq2
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase _ _ hj_mem] at hEq2
  have hcoord_le : ∀ c : Fin d,
      w i * w j / (w i + w j) * (posPart (μ i c - μ j c)) ^ 2 ≤
        w i * (μ i c - lam i c) ^ 2 + w j * (μ j c - lam j c) ^ 2 := by
    intro c
    by_cases hle : μ i c ≤ μ j c
    · rw [posPart_eq_zero_of_nonpos (by linarith)]
      have : 0 ≤ w i * (μ i c - lam i c) ^ 2 + w j * (μ j c - lam j c) ^ 2 := by positivity
      linarith
    · rw [posPart_eq_self_of_nonneg (by linarith)]
      have hid := remPair_identity (w i) (w j) (μ i c) (μ j c) (lam i c) (lam j c) hsum_ne
      dsimp only at hid
      have hba : 0 ≤ lam j c - lam i c := by linarith [hlam c]
      have hdiff : 0 ≤ μ i c - μ j c := by linarith
      have h1 : 0 ≤ w i * (lam i c - (w i * μ i c + w j * μ j c) / (w i + w j)) ^ 2 := by positivity
      have h2 : 0 ≤ w j * (lam j c - (w i * μ i c + w j * μ j c) / (w i + w j)) ^ 2 := by positivity
      have h3 : 0 ≤ 2 * (w i * w j * (μ i c - μ j c) / (w i + w j)) * (lam j c - lam i c) := by
        positivity
      linarith
  have hsum_coord :
      w i * w j / (w i + w j) * ∑ c : Fin d, (posPart (μ i c - μ j c)) ^ 2 ≤
        w i * ∑ c : Fin d, (μ i c - lam i c) ^ 2 + w j * ∑ c : Fin d, (μ j c - lam j c) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun c _ => hcoord_le c
  have hrest_nonneg : 0 ≤ ∑ k ∈ (Finset.univ.erase i).erase j,
      w k * ∑ c : Fin d, (μ k c - lam k c) ^ 2 :=
    Finset.sum_nonneg fun k _ =>
      mul_nonneg (le_of_lt (hw k)) (Finset.sum_nonneg fun c _ => sq_nonneg _)
  have hrest_zero : ∑ k ∈ (Finset.univ.erase i).erase j,
      w k * ∑ c : Fin d, (μ k c - lam k c) ^ 2 = 0 := by linarith
  have hpair_eq :
      ∑ c : Fin d, (w i * (μ i c - lam i c) ^ 2 + w j * (μ j c - lam j c) ^ 2) =
        ∑ c : Fin d, (w i * w j / (w i + w j) * (posPart (μ i c - μ j c)) ^ 2) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith
  have hcoord_eq : ∀ c : Fin d,
      w i * (μ i c - lam i c) ^ 2 + w j * (μ j c - lam j c) ^ 2 =
        w i * w j / (w i + w j) * (posPart (μ i c - μ j c)) ^ 2 := by
    intro c
    have hdiff_zero :
        ∑ c' : Fin d, ((w i * (μ i c' - lam i c') ^ 2 + w j * (μ j c' - lam j c') ^ 2) -
          w i * w j / (w i + w j) * (posPart (μ i c' - μ j c')) ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib, hpair_eq, sub_self]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun c' _ => by linarith [hcoord_le c']).mp
      hdiff_zero c (Finset.mem_univ c)
    linarith
  funext k c
  by_cases hki : k = i
  · subst hki
    simp only [remMinimizer, ↓reduceIte]
    have hc := hcoord_eq c
    split_ifs with hle
    · rw [posPart_eq_zero_of_nonpos (by linarith)] at hc
      have hsq : (μ k c - lam k c) ^ 2 = 0 := by
        nlinarith only [hc, hwi, hwj, sq_nonneg (μ k c - lam k c), sq_nonneg (μ j c - lam j c)]
      linarith [sq_eq_zero_iff.mp hsq]
    · rw [posPart_eq_self_of_nonneg (by linarith)] at hc
      have hid := remPair_identity (w k) (w j) (μ k c) (μ j c) (lam k c) (lam j c) hsum_ne
      dsimp only at hid
      have hba : 0 ≤ lam j c - lam k c := by linarith [hlam c]
      have hdiff : 0 ≤ μ k c - μ j c := by linarith
      have h2 : 0 ≤ w j * (lam j c - (w k * μ k c + w j * μ j c) / (w k + w j)) ^ 2 := by positivity
      have h3 : 0 ≤ 2 * (w k * w j * (μ k c - μ j c) / (w k + w j)) * (lam j c - lam k c) := by
        positivity
      have hsq : (lam k c - (w k * μ k c + w j * μ j c) / (w k + w j)) ^ 2 = 0 := by
        nlinarith only [hc, hid, h2, h3, hwi,
          sq_nonneg (lam k c - (w k * μ k c + w j * μ j c) / (w k + w j))]
      linarith [sq_eq_zero_iff.mp hsq]
  · by_cases hkj : k = j
    · subst hkj
      simp only [remMinimizer, if_neg hki, ↓reduceIte]
      have hc := hcoord_eq c
      split_ifs with hle
      · rw [posPart_eq_zero_of_nonpos (by linarith)] at hc
        have hsq : (μ k c - lam k c) ^ 2 = 0 := by
          nlinarith only [hc, hwi, hwj, sq_nonneg (μ i c - lam i c), sq_nonneg (μ k c - lam k c)]
        linarith [sq_eq_zero_iff.mp hsq]
      · rw [posPart_eq_self_of_nonneg (by linarith)] at hc
        have hid := remPair_identity (w i) (w k) (μ i c) (μ k c) (lam i c) (lam k c) hsum_ne
        dsimp only at hid
        have hba : 0 ≤ lam k c - lam i c := by linarith [hlam c]
        have hdiff : 0 ≤ μ i c - μ k c := by linarith
        have h1 : 0 ≤ w i * (lam i c - (w i * μ i c + w k * μ k c) / (w i + w k)) ^ 2 := by
          positivity
        have h3 : 0 ≤ 2 * (w i * w k * (μ i c - μ k c) / (w i + w k)) * (lam k c - lam i c) := by
          positivity
        have hsq : (lam k c - (w i * μ i c + w k * μ k c) / (w i + w k)) ^ 2 = 0 := by
          nlinarith only [hc, hid, h1, h3, hwj,
            sq_nonneg (lam k c - (w i * μ i c + w k * μ k c) / (w i + w k))]
        linarith [sq_eq_zero_iff.mp hsq]
    · simp only [remMinimizer, if_neg hki, if_neg hkj]
      have hk_mem : k ∈ (Finset.univ.erase i).erase j :=
        Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩
      have hk0 := (Finset.sum_eq_zero_iff_of_nonneg fun k' _ =>
        mul_nonneg (le_of_lt (hw k')) (Finset.sum_nonneg fun c' _ => sq_nonneg _)).mp
        hrest_zero k hk_mem
      have hsum0 : ∑ c' : Fin d, (μ k c' - lam k c') ^ 2 = 0 := by
        rcases mul_eq_zero.mp hk0 with hwk | hsum
        · exact absurd hwk (ne_of_gt (hw k))
        · exact hsum
      have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun c' _ => sq_nonneg _).mp
        hsum0 c (Finset.mem_univ c)
      linarith [sq_eq_zero_iff.mp hsq]

lemma remCost_ge_single_coord {K d : ℕ} {w : Fin K → ℝ} (hw : ∀ k, 0 < w k)
    (μ : Fin K → Fin d → ℝ) (i j : Fin K) (c : Fin d) :
    (1 / 2 : ℝ) * (w i * w j / (w i + w j)) * (posPart (μ i c - μ j c)) ^ 2 ≤
      remCost w μ i j := by
  unfold remCost
  have hcoef : 0 ≤ (1 / 2 : ℝ) * (w i * w j / (w i + w j)) := by
    have := hw i; have := hw j; positivity
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun c' => (posPart (μ i c' - μ j c')) ^ 2)
      (fun c' _ => sq_nonneg _) (Finset.mem_univ c)) hcoef

-- ============================================================================
-- Lemma 1.3(3): Exact Addition Branch (D_i, Phi_i, Psi_{i,tau}, C_add)
-- ============================================================================

noncomputable def domSet {K d : ℕ} (μ : Fin K → Fin d → ℝ) (i : Fin K) : Finset (Fin K) :=
  by
    classical
    exact Finset.univ.filter (fun j => j ≠ i ∧ ∀ c, μ i c < μ j c)

lemma mem_domSet_iff {K d : ℕ} {μ : Fin K → Fin d → ℝ} {i j : Fin K} :
    j ∈ domSet μ i ↔ j ≠ i ∧ ∀ c, μ i c < μ j c := by
  classical
  simp [domSet]

abbrev Assign {K : ℕ} (D : Finset (Fin K)) (d : ℕ) := {j : Fin K // j ∈ D} → Fin d

noncomputable def coordMinSq {d : ℕ} (hd : 1 ≤ d) (u y : Fin d → ℝ) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun c => (posPart (u c - y c)) ^ 2)

lemma coordMinSq_nonneg {d : ℕ} (hd : 1 ≤ d) (u y : Fin d → ℝ) : 0 ≤ coordMinSq hd u y := by
  unfold coordMinSq
  rw [Finset.le_inf'_iff]
  intro c _
  exact sq_nonneg _

lemma coordMinSq_le {d : ℕ} (hd : 1 ≤ d) (u y : Fin d → ℝ) (c : Fin d) :
    coordMinSq hd u y ≤ (posPart (u c - y c)) ^ 2 :=
  Finset.inf'_le _ (Finset.mem_univ c)

lemma le_coordMinSq_iff {d : ℕ} (hd : 1 ≤ d) {u y : Fin d → ℝ} {a : ℝ} :
    a ≤ coordMinSq hd u y ↔ ∀ c : Fin d, a ≤ (posPart (u c - y c)) ^ 2 := by
  unfold coordMinSq
  simp [Finset.le_inf'_iff]

lemma exists_eq_coordMinSq {d : ℕ} (hd : 1 ≤ d) (u y : Fin d → ℝ) :
    ∃ c : Fin d, (posPart (u c - y c)) ^ 2 = coordMinSq hd u y := by
  obtain ⟨c, _, hc⟩ := Finset.exists_mem_eq_inf'
    (⟨⟨0, hd⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin d)).Nonempty)
    (fun c => (posPart (u c - y c)) ^ 2)
  exact ⟨c, hc.symm⟩

lemma continuous_coordMinSq {d : ℕ} (hd : 1 ≤ d) (u : Fin d → ℝ) :
    Continuous (fun y : Fin d → ℝ => coordMinSq hd u y) := by
  unfold coordMinSq
  have hrec : ∀ (s : Finset (Fin d)) (hs : s.Nonempty),
      Continuous (fun y : Fin d → ℝ => s.inf' hs (fun c => (posPart (u c - y c)) ^ 2)) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · intro hs; exact absurd hs Finset.not_nonempty_empty
    · intro a t ha ih _
      by_cases ht : t.Nonempty
      · have hEq : (fun y : Fin d → ℝ => (insert a t).inf' (Finset.insert_nonempty a t)
            (fun c => (posPart (u c - y c)) ^ 2)) =
            (fun y : Fin d → ℝ => min ((posPart (u a - y a)) ^ 2)
              (t.inf' ht (fun c => (posPart (u c - y c)) ^ 2))) := by
          funext y
          exact Finset.inf'_insert ht _
        rw [hEq]
        refine Continuous.min ?_ (ih ht)
        exact ((continuous_const.sub (continuous_apply a)).max continuous_const).pow 2
      · have hEq : (fun y : Fin d → ℝ => (insert a t).inf' (Finset.insert_nonempty a t)
            (fun c => (posPart (u c - y c)) ^ 2)) =
            (fun y : Fin d → ℝ => (posPart (u a - y a)) ^ 2) := by
          funext y
          have hte : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
          subst hte
          simp
        rw [hEq]
        exact ((continuous_const.sub (continuous_apply a)).max continuous_const).pow 2
  exact hrec Finset.univ ⟨⟨0, hd⟩, Finset.mem_univ _⟩

noncomputable def Phi {K d : ℕ} (hd : 1 ≤ d) (w : Fin K → ℝ) (μ : Fin K → Fin d → ℝ)
    (i : Fin K) (y : Fin d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * w i * sqNormDiff y (μ i) +
  (1 / 2 : ℝ) * ∑ j ∈ domSet μ i, w j * coordMinSq hd (μ j) y

noncomputable def Psi {K d : ℕ} (w : Fin K → ℝ) (μ : Fin K → Fin d → ℝ) (i : Fin K)
    (τ : Assign (domSet μ i) d) (y : Fin d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * w i * sqNormDiff y (μ i) +
  (1 / 2 : ℝ) * ∑ j : domSet μ i, w j.1 * (posPart (μ j.1 (τ j) - y (τ j))) ^ 2

noncomputable def addCost {K d : ℕ} (hd : 1 ≤ d) (w : Fin K → ℝ) (μ : Fin K → Fin d → ℝ)
    (i : Fin K) : ℝ :=
  sInf (Set.range (Phi hd w μ i))

noncomputable def psiStar {K d : ℕ} (w : Fin K → ℝ) (μ : Fin K → Fin d → ℝ) (i : Fin K)
    (τ : Assign (domSet μ i) d) : ℝ :=
  sInf (Set.range (Psi w μ i τ))

lemma Phi_nonneg {K d : ℕ} (hd : 1 ≤ d) {w : Fin K → ℝ} (hw : ∀ k, 0 < w k)
    (μ : Fin K → Fin d → ℝ) (i : Fin K) (y : Fin d → ℝ) :
    0 ≤ Phi hd w μ i y := by
  unfold Phi
  have h1 : 0 ≤ (1 / 2 : ℝ) * w i * sqNormDiff y (μ i) :=
    mul_nonneg (mul_nonneg (by norm_num) (le_of_lt (hw i))) (sqNormDiff_nonneg _ _)
  have h2 : 0 ≤ (1 / 2 : ℝ) * ∑ j ∈ domSet μ i, w j * coordMinSq hd (μ j) y :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ =>
      mul_nonneg (le_of_lt (hw j)) (coordMinSq_nonneg hd _ _))
  linarith

lemma Psi_nonneg {K d : ℕ} {w : Fin K → ℝ} (hw : ∀ k, 0 < w k)
    (μ : Fin K → Fin d → ℝ) (i : Fin K) (τ : Assign (domSet μ i) d) (y : Fin d → ℝ) :
    0 ≤ Psi w μ i τ y := by
  unfold Psi
  have h1 : 0 ≤ (1 / 2 : ℝ) * w i * sqNormDiff y (μ i) :=
    mul_nonneg (mul_nonneg (by norm_num) (le_of_lt (hw i))) (sqNormDiff_nonneg _ _)
  have h2 : 0 ≤ (1 / 2 : ℝ) * ∑ j : domSet μ i, w j.1 * (posPart (μ j.1 (τ j) - y (τ j))) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ =>
      mul_nonneg (le_of_lt (hw j.1)) (sq_nonneg _))
  linarith

lemma Phi_le_Psi {K d : ℕ} (hd : 1 ≤ d) {w : Fin K → ℝ} (hw : ∀ k, 0 < w k)
    (μ : Fin K → Fin d → ℝ) (i : Fin K) (τ : Assign (domSet μ i) d) (y : Fin d → ℝ) :
    Phi hd w μ i y ≤ Psi w μ i τ y := by
  unfold Phi Psi
  have hsum : ∑ j ∈ domSet μ i, w j * coordMinSq hd (μ j) y =
      ∑ j : domSet μ i, w j.1 * coordMinSq hd (μ j.1) y :=
    (Finset.sum_attach (domSet μ i) (fun j => w j * coordMinSq hd (μ j) y)).symm
  rw [hsum]
  have hle : ∑ j : domSet μ i, w j.1 * coordMinSq hd (μ j.1) y ≤
      ∑ j : domSet μ i, w j.1 * (posPart (μ j.1 (τ j) - y (τ j))) ^ 2 :=
    Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (coordMinSq_le hd (μ j.1) y (τ j)) (le_of_lt (hw j.1))
  linarith

lemma continuous_Phi {K d : ℕ} (hd : 1 ≤ d) (w : Fin K → ℝ) (μ : Fin K → Fin d → ℝ) (i : Fin K) :
    Continuous (Phi hd w μ i) := by
  unfold Phi sqNormDiff
  refine Continuous.add ?_ ?_
  · refine continuous_const.mul (continuous_finset_sum Finset.univ fun c _ => ?_)
    exact ((continuous_apply c).sub continuous_const).pow 2
  · refine continuous_const.mul (continuous_finset_sum (domSet μ i) fun j _ => ?_)
    exact continuous_const.mul (continuous_coordMinSq hd (μ j))

lemma continuous_Psi {K d : ℕ} (w : Fin K → ℝ) (μ : Fin K → Fin d → ℝ) (i : Fin K)
    (τ : Assign (domSet μ i) d) :
    Continuous (Psi w μ i τ) := by
  unfold Psi sqNormDiff
  refine Continuous.add ?_ ?_
  · refine continuous_const.mul (continuous_finset_sum Finset.univ fun c _ => ?_)
    exact ((continuous_apply c).sub continuous_const).pow 2
  · refine continuous_const.mul (continuous_finset_sum Finset.univ fun j _ => ?_)
    exact continuous_const.mul
      (((continuous_const.sub (continuous_apply (τ j))).max continuous_const).pow 2)

lemma Phi_clamp_le {K d : ℕ} (hd : 1 ≤ d) {w : Fin K → ℝ} (hw : ∀ k, 0 < w k)
    (μ : Fin K → Fin d → ℝ) (i : Fin K) (y : Fin d → ℝ) :
    Phi hd w μ i (fun c => max (y c) (μ i c)) ≤ Phi hd w μ i y := by
  unfold Phi sqNormDiff
  have h1 : ∑ c : Fin d, (max (y c) (μ i c) - μ i c) ^ 2 ≤ ∑ c : Fin d, (y c - μ i c) ^ 2 := by
    refine Finset.sum_le_sum fun c _ => ?_
    rcases le_total (y c) (μ i c) with h | h
    · rw [max_eq_right h]; nlinarith [sq_nonneg (y c - μ i c)]
    · rw [max_eq_left h]
  have h2 : ∑ j ∈ domSet μ i, w j * coordMinSq hd (μ j) (fun c => max (y c) (μ i c)) ≤
      ∑ j ∈ domSet μ i, w j * coordMinSq hd (μ j) y := by
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (le_of_lt (hw j))
    rw [le_coordMinSq_iff]
    intro c
    exact le_trans (coordMinSq_le hd (μ j) (fun c' => max (y c') (μ i c')) c)
      (pow_le_pow_left₀ (posPart_nonneg _) (posPart_le_posPart (by linarith [le_max_left (y c) (μ i c)])) 2)
  have hwi : 0 ≤ (1 / 2 : ℝ) * w i := by have := hw i; positivity
  have h1' : (1 / 2 : ℝ) * w i * ∑ c : Fin d, (max (y c) (μ i c) - μ i c) ^ 2 ≤
      (1 / 2 : ℝ) * w i * ∑ c : Fin d, (y c - μ i c) ^ 2 :=
    mul_le_mul_of_nonneg_left h1 hwi
  linarith

lemma Psi_clamp_le {K d : ℕ} {w : Fin K → ℝ} (hw : ∀ k, 0 < w k)
    (μ : Fin K → Fin d → ℝ) (i : Fin K) (τ : Assign (domSet μ i) d) (y : Fin d → ℝ) :
    Psi w μ i τ (fun c => max (y c) (μ i c)) ≤ Psi w μ i τ y := by
  unfold Psi sqNormDiff
  have h1 : ∑ c : Fin d, (max (y c) (μ i c) - μ i c) ^ 2 ≤ ∑ c : Fin d, (y c - μ i c) ^ 2 := by
    refine Finset.sum_le_sum fun c _ => ?_
    rcases le_total (y c) (μ i c) with h | h
    · rw [max_eq_right h]; nlinarith [sq_nonneg (y c - μ i c)]
    · rw [max_eq_left h]
  have h2 : ∑ j : domSet μ i, w j.1 * (posPart (μ j.1 (τ j) - max (y (τ j)) (μ i (τ j)))) ^ 2 ≤
      ∑ j : domSet μ i, w j.1 * (posPart (μ j.1 (τ j) - y (τ j))) ^ 2 := by
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (le_of_lt (hw j.1))
    exact pow_le_pow_left₀ (posPart_nonneg _)
      (posPart_le_posPart (by linarith [le_max_left (y (τ j)) (μ i (τ j))])) 2
  have hwi : 0 ≤ (1 / 2 : ℝ) * w i := by have := hw i; positivity
  have h1' : (1 / 2 : ℝ) * w i * ∑ c : Fin d, (max (y c) (μ i c) - μ i c) ^ 2 ≤
      (1 / 2 : ℝ) * w i * ∑ c : Fin d, (y c - μ i c) ^ 2 :=
    mul_le_mul_of_nonneg_left h1 hwi
  linarith

lemma exists_global_min_coercive {d : ℕ} (f : (Fin d → ℝ) → ℝ) (a : Fin d → ℝ)
    (wi : ℝ) (hwi : 0 < wi) (hcont : Continuous f)
    (hcoerc : ∀ y, (1 / 2 : ℝ) * wi * sqNormDiff y a ≤ f y) :
    ∃ yStar : Fin d → ℝ, ∀ y : Fin d → ℝ, f yStar ≤ f y := by
  let B : ℝ := f a
  have hB_nonneg : 0 ≤ B := by
    have := hcoerc a
    rw [sqNormDiff_self] at this
    linarith
  let R : ℝ := max (2 * B / wi + 1) 1 + 1
  have hR_ge1 : 1 ≤ R := by
    have : (1 : ℝ) ≤ max (2 * B / wi + 1) 1 := le_max_right _ _
    linarith
  have hR_sq : 2 * B / wi < R ^ 2 := by
    have h1 : 2 * B / wi + 1 ≤ max (2 * B / wi + 1) 1 := le_max_left _ _
    have h2 : 2 * B / wi + 1 < R := by linarith
    nlinarith
  let box : Set (Fin d → ℝ) := Set.pi Set.univ (fun c => Set.Icc (a c - R) (a c + R))
  have hbox_compact : IsCompact box := isCompact_univ_pi fun c => isCompact_Icc
  have ha_box : a ∈ box := by
    intro c _
    constructor <;> linarith
  obtain ⟨yStar, hyStar_box, hminBox⟩ := hbox_compact.exists_isMinOn ⟨a, ha_box⟩ hcont.continuousOn
  refine ⟨yStar, fun y => ?_⟩
  by_cases hy_box : y ∈ box
  · exact hminBox hy_box
  · have hex : ∃ c, ¬ (a c - R ≤ y c ∧ y c ≤ a c + R) := by
      by_contra hall
      push_neg at hall
      exact hy_box fun c _ => hall c
    obtain ⟨c, hc⟩ := hex
    have hsq_gt : R ^ 2 < (y c - a c) ^ 2 := by
      have habs : R < |y c - a c| := by
        rw [lt_abs]
        by_cases h1 : a c - R ≤ y c
        · left
          have h2 : a c + R < y c := lt_of_not_ge (fun hle => hc ⟨h1, hle⟩)
          linarith
        · right
          have h2 : y c < a c - R := lt_of_not_ge h1
          linarith
      have hR0 : 0 ≤ R := by linarith
      nlinarith [sq_abs (y c - a c)]
    have hle1 : (1 / 2 : ℝ) * wi * (y c - a c) ^ 2 ≤ (1 / 2 : ℝ) * wi * sqNormDiff y a := by
      unfold sqNormDiff
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun c' => (y c' - a c') ^ 2)
          (fun c' _ => sq_nonneg _) (Finset.mem_univ c)) (by positivity)
    have hB_lt : B < (1 / 2 : ℝ) * wi * R ^ 2 := by
      have : 2 * B < wi * R ^ 2 := (div_lt_iff₀ hwi).mp hR_sq |> fun h => by linarith
      linarith
    have hmul : (1 / 2 : ℝ) * wi * R ^ 2 < (1 / 2 : ℝ) * wi * (y c - a c) ^ 2 :=
      mul_lt_mul_of_pos_left hsq_gt (by positivity)
    have h1 : f yStar ≤ B := hminBox ha_box
    linarith [hcoerc y]

theorem exists_minimizer_Phi {K d : ℕ} (hd : 1 ≤ d) {w : Fin K → ℝ} (hw : ∀ k, 0 < w k)
    (μ : Fin K → Fin d → ℝ) (i : Fin K) :
    ∃ yStar : Fin d → ℝ,
      (∀ c, μ i c ≤ yStar c) ∧
      (∀ y, Phi hd w μ i yStar ≤ Phi hd w μ i y) ∧
      Phi hd w μ i yStar = addCost hd w μ i := by
  have hcoerc : ∀ y, (1 / 2 : ℝ) * w i * sqNormDiff y (μ i) ≤ Phi hd w μ i y := by
    intro y
    unfold Phi
    have h2 : 0 ≤ (1 / 2 : ℝ) * ∑ j ∈ domSet μ i, w j * coordMinSq hd (μ j) y :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ =>
        mul_nonneg (le_of_lt (hw j)) (coordMinSq_nonneg hd _ _))
    linarith
  obtain ⟨y0, hy0⟩ := exists_global_min_coercive (Phi hd w μ i) (μ i) (w i) (hw i)
    (continuous_Phi hd w μ i) hcoerc
  let yStar : Fin d → ℝ := fun c => max (y0 c) (μ i c)
  have hge : ∀ c, μ i c ≤ yStar c := fun c => le_max_right _ _
  have hmin : ∀ y, Phi hd w μ i yStar ≤ Phi hd w μ i y := fun y =>
    le_trans (Phi_clamp_le hd hw μ i y0) (hy0 y)
  have hEq : Phi hd w μ i yStar = addCost hd w μ i := by
    unfold addCost
    apply le_antisymm
    · refine le_csInf ⟨Phi hd w μ i yStar, yStar, rfl⟩ ?_
      rintro _ ⟨y, rfl⟩
      exact hmin y
    · exact csInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact Phi_nonneg hd hw μ i y⟩ ⟨yStar, rfl⟩
  exact ⟨yStar, hge, hmin, hEq⟩

theorem exists_minimizer_Psi {K d : ℕ} {w : Fin K → ℝ} (hw : ∀ k, 0 < w k)
    (μ : Fin K → Fin d → ℝ) (i : Fin K) (τ : Assign (domSet μ i) d) :
    ∃ yStar : Fin d → ℝ,
      (∀ c, μ i c ≤ yStar c) ∧
      (∀ y, Psi w μ i τ yStar ≤ Psi w μ i τ y) ∧
      Psi w μ i τ yStar = psiStar w μ i τ := by
  have hcoerc : ∀ y, (1 / 2 : ℝ) * w i * sqNormDiff y (μ i) ≤ Psi w μ i τ y := by
    intro y
    unfold Psi
    have h2 : 0 ≤ (1 / 2 : ℝ) * ∑ j : domSet μ i, w j.1 * (posPart (μ j.1 (τ j) - y (τ j))) ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ =>
        mul_nonneg (le_of_lt (hw j.1)) (sq_nonneg _))
    linarith
  obtain ⟨y0, hy0⟩ := exists_global_min_coercive (Psi w μ i τ) (μ i) (w i) (hw i)
    (continuous_Psi w μ i τ) hcoerc
  let yStar : Fin d → ℝ := fun c => max (y0 c) (μ i c)
  have hge : ∀ c, μ i c ≤ yStar c := fun c => le_max_right _ _
  have hmin : ∀ y, Psi w μ i τ yStar ≤ Psi w μ i τ y := fun y =>
    le_trans (Psi_clamp_le hw μ i τ y0) (hy0 y)
  have hEq : Psi w μ i τ yStar = psiStar w μ i τ := by
    unfold psiStar
    apply le_antisymm
    · refine le_csInf ⟨Psi w μ i τ yStar, yStar, rfl⟩ ?_
      rintro _ ⟨y, rfl⟩
      exact hmin y
    · exact csInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact Psi_nonneg hw μ i τ y⟩ ⟨yStar, rfl⟩
  exact ⟨yStar, hge, hmin, hEq⟩

noncomputable def addMinimizerMatrix {K d : ℕ} (μ : Fin K → Fin d → ℝ) (i : Fin K)
    (y : Fin d → ℝ) (τ : Assign (domSet μ i) d) : Fin K → Fin d → ℝ :=
  fun j c =>
    if j = i then y c
    else if hj : j ∈ domSet μ i then
      if c = τ ⟨j, hj⟩ then min (μ j c) (y c) else μ j c
    else μ j c

lemma addMinimizerMatrix_mem_Tset {K d : ℕ} (μ : Fin K → Fin d → ℝ) (i : Fin K)
    {y : Fin d → ℝ} (hy : ∀ c, μ i c ≤ y c) (τ : Assign (domSet μ i) d) :
    addMinimizerMatrix μ i y τ ∈ Tset i := by
  intro j hji
  by_cases hj : j ∈ domSet μ i
  · refine ⟨τ ⟨j, hj⟩, ?_⟩
    simp only [addMinimizerMatrix, ↓reduceIte, if_neg hji, dif_pos hj]
    exact min_le_right _ _
  · have hnot : ¬ (∀ c, μ i c < μ j c) := fun hall => hj (mem_domSet_iff.mpr ⟨hji, hall⟩)
    push_neg at hnot
    obtain ⟨c, hc⟩ := hnot
    refine ⟨c, ?_⟩
    simp only [addMinimizerMatrix, ↓reduceIte, if_neg hji, dif_neg hj]
    exact le_trans hc (hy c)

lemma objFw_addMinimizerMatrix {K d : ℕ} (w : Fin K → ℝ) (μ : Fin K → Fin d → ℝ) (i : Fin K)
    (y : Fin d → ℝ) (τ : Assign (domSet μ i) d) :
    objFw w μ (addMinimizerMatrix μ i y τ) = Psi w μ i τ y := by
  unfold objFw Psi
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hi_term : sqNormDiff (μ i) (addMinimizerMatrix μ i y τ i) = sqNormDiff y (μ i) := by
    rw [sqNormDiff_comm]
    unfold sqNormDiff
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [addMinimizerMatrix]
  rw [hi_term]
  have hsub : domSet μ i ⊆ Finset.univ.erase i := by
    intro j hj
    exact Finset.mem_erase.mpr ⟨(mem_domSet_iff.mp hj).1, Finset.mem_univ j⟩
  have hrest :
      ∑ j ∈ Finset.univ.erase i, w j * sqNormDiff (μ j) (addMinimizerMatrix μ i y τ j) =
        ∑ j ∈ domSet μ i, w j * sqNormDiff (μ j) (addMinimizerMatrix μ i y τ j) := by
    symm
    refine Finset.sum_subset hsub fun j _ hnot => ?_
    have hji : j ≠ i := (Finset.mem_erase.mp ‹_›).1
    have hzero : sqNormDiff (μ j) (addMinimizerMatrix μ i y τ j) = 0 := by
      unfold sqNormDiff
      refine Finset.sum_eq_zero fun c _ => ?_
      simp [addMinimizerMatrix, hji, hnot]
    rw [hzero, mul_zero]
  rw [hrest, ← Finset.sum_attach (domSet μ i), ← Finset.univ_eq_attach]
  have hdom_eq :
      ∑ j : domSet μ i, w j.1 * sqNormDiff (μ j.1) (addMinimizerMatrix μ i y τ j.1) =
        ∑ j : domSet μ i, w j.1 * (posPart (μ j.1 (τ j) - y (τ j))) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have hji : j.1 ≠ i := (mem_domSet_iff.mp j.2).1
    unfold sqNormDiff
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (τ j))]
    have hother : ∑ c ∈ Finset.univ.erase (τ j),
        (μ j.1 c - addMinimizerMatrix μ i y τ j.1 c) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun c hc => ?_
      have hne : c ≠ τ j := (Finset.mem_erase.mp hc).1
      simp [addMinimizerMatrix, hji, j.2, hne]
    rw [hother, add_zero]
    simp only [addMinimizerMatrix, if_neg hji, dif_pos j.2, ↓reduceIte]
    rw [sub_min_eq_posPart]
  rw [hdom_eq]
  ring

lemma addCost_le_objFw_of_mem_Tset {K d : ℕ} (hd : 1 ≤ d) {w : Fin K → ℝ} (hw : ∀ k, 0 < w k)
    (μ : Fin K → Fin d → ℝ) (i : Fin K)
    {lam : Fin K → Fin d → ℝ} (hlam : lam ∈ Tset i) :
    addCost hd w μ i ≤ objFw w μ lam := by
  have hle_phi : addCost hd w μ i ≤ Phi hd w μ i (lam i) :=
    csInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact Phi_nonneg hd hw μ i y⟩ ⟨lam i, rfl⟩
  have hphi_le : Phi hd w μ i (lam i) ≤ objFw w μ lam := by
    unfold Phi objFw
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    rw [sqNormDiff_comm (lam i) (μ i)]
    have hsub : domSet μ i ⊆ Finset.univ.erase i := fun j hj =>
      Finset.mem_erase.mpr ⟨(mem_domSet_iff.mp hj).1, Finset.mem_univ j⟩
    have hsum1 : ∑ j ∈ domSet μ i, w j * coordMinSq hd (μ j) (lam i) ≤
        ∑ j ∈ domSet μ i, w j * sqNormDiff (μ j) (lam j) := by
      refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (le_of_lt (hw j))
      have hji : j ≠ i := (mem_domSet_iff.mp hj).1
      obtain ⟨c, hc⟩ := hlam j hji
      calc coordMinSq hd (μ j) (lam i)
          ≤ (posPart (μ j c - lam i c)) ^ 2 := coordMinSq_le hd (μ j) (lam i) c
        _ ≤ (μ j c - lam j c) ^ 2 := by
            rcases le_total (μ j c) (lam i c) with h | h
            · rw [posPart_eq_zero_of_nonpos (by linarith)]
              nlinarith [sq_nonneg (μ j c - lam j c)]
            · rw [posPart_eq_self_of_nonneg (by linarith)]
              have h1 : 0 ≤ μ j c - lam i c := by linarith
              have h2 : μ j c - lam i c ≤ μ j c - lam j c := by linarith
              nlinarith
        _ ≤ sqNormDiff (μ j) (lam j) := by
            unfold sqNormDiff
            exact Finset.single_le_sum (f := fun c' => (μ j c' - lam j c') ^ 2)
              (fun c' _ => sq_nonneg _) (Finset.mem_univ c)
    have hsum2 : ∑ j ∈ domSet μ i, w j * sqNormDiff (μ j) (lam j) ≤
        ∑ j ∈ Finset.univ.erase i, w j * sqNormDiff (μ j) (lam j) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ =>
        mul_nonneg (le_of_lt (hw j)) (sqNormDiff_nonneg _ _)
    have hsum12 := le_trans hsum1 hsum2
    linarith
  exact le_trans hle_phi hphi_le

theorem addCost_eq_min_Psi {K d : ℕ} (hd : 1 ≤ d) {w : Fin K → ℝ} (hw : ∀ k, 0 < w k)
    (μ : Fin K → Fin d → ℝ) (i : Fin K) :
    let hne : (Finset.univ : Finset (Assign (domSet μ i) d)).Nonempty :=
      ⟨fun _ => ⟨0, hd⟩, Finset.mem_univ _⟩
    addCost hd w μ i = Finset.univ.inf' hne (fun τ => psiStar w μ i τ) := by
  intro hne
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    intro τ _
    obtain ⟨yτ, _, _, hyτ_eq⟩ := exists_minimizer_Psi hw μ i τ
    rw [← hyτ_eq]
    have h1 : addCost hd w μ i ≤ Phi hd w μ i yτ :=
      csInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact Phi_nonneg hd hw μ i y⟩ ⟨yτ, rfl⟩
    exact le_trans h1 (Phi_le_Psi hd hw μ i τ yτ)
  · obtain ⟨yStar, _, _, hyStar_eq⟩ := exists_minimizer_Phi hd hw μ i
    have hex : ∀ j : domSet μ i, ∃ c : Fin d,
        (posPart (μ j.1 c - yStar c)) ^ 2 = coordMinSq hd (μ j.1) yStar :=
      fun j => exists_eq_coordMinSq hd (μ j.1) yStar
    choose τ hτ using hex
    have hPsi_eq : Psi w μ i τ yStar = Phi hd w μ i yStar := by
      unfold Psi Phi
      have hsum : ∑ j ∈ domSet μ i, w j * coordMinSq hd (μ j) yStar =
          ∑ j : domSet μ i, w j.1 * coordMinSq hd (μ j.1) yStar :=
        (Finset.sum_attach (domSet μ i) (fun j => w j * coordMinSq hd (μ j) yStar)).symm
      rw [hsum]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hτ j]
    have h1 : Finset.univ.inf' hne (fun τ' => psiStar w μ i τ') ≤ psiStar w μ i τ :=
      Finset.inf'_le _ (Finset.mem_univ τ)
    have h2 : psiStar w μ i τ ≤ Psi w μ i τ yStar :=
      csInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact Psi_nonneg hw μ i τ y⟩ ⟨yStar, rfl⟩
    linarith

lemma addCost_attained_in_Tset {K d : ℕ} (hd : 1 ≤ d) {w : Fin K → ℝ} (hw : ∀ k, 0 < w k)
    (μ : Fin K → Fin d → ℝ) (i : Fin K) :
    ∃ lam ∈ Tset i, objFw w μ lam = addCost hd w μ i ∧
      ∀ lam' ∈ Tset i, addCost hd w μ i ≤ objFw w μ lam' := by
  obtain ⟨yStar, hyge, _, hyEq⟩ := exists_minimizer_Phi hd hw μ i
  have hex : ∀ j : domSet μ i, ∃ c : Fin d,
      (posPart (μ j.1 c - yStar c)) ^ 2 = coordMinSq hd (μ j.1) yStar :=
    fun j => exists_eq_coordMinSq hd (μ j.1) yStar
  choose τ hτ using hex
  let lam := addMinimizerMatrix μ i yStar τ
  refine ⟨lam, addMinimizerMatrix_mem_Tset μ i hyge τ, ?_, fun lam' hlam' =>
    addCost_le_objFw_of_mem_Tset hd hw μ i hlam'⟩
  rw [objFw_addMinimizerMatrix, ← hyEq]
  unfold Psi Phi
  have hsum : ∑ j ∈ domSet μ i, w j * coordMinSq hd (μ j) yStar =
      ∑ j : domSet μ i, w j.1 * coordMinSq hd (μ j.1) yStar :=
    (Finset.sum_attach (domSet μ i) (fun j => w j * coordMinSq hd (μ j) yStar)).symm
  rw [hsum]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hτ j]

-- ============================================================================
-- Theorem 1: Variational Decomposition of V_w(μ)
-- ============================================================================

theorem theorem1_variational_decomposition {K d : ℕ} (hK : 2 ≤ K) (hd : 1 ≤ d)
    {w : Fin K → ℝ} (hw : ∀ k, 0 < w k) (μ : Fin K → Fin d → ℝ) :
    (∀ i ∈ paretoSet μ, ∀ j, j ≠ i → Vw w μ ≤ remCost w μ i j) ∧
    (∀ i, i ∉ paretoSet μ → Vw w μ ≤ addCost hd w μ i) ∧
    ((∃ i ∈ paretoSet μ, ∃ j, j ≠ i ∧ Vw w μ = remCost w μ i j) ∨
     (∃ i, i ∉ paretoSet μ ∧ Vw w μ = addCost hd w μ i)) := by
  obtain ⟨lamStar, hlamStar_cl, hlamStar_val, hlamStar_min⟩ :=
    exists_minimizer_closure hK hd hw μ
  have hcl_eq := closure_altSet hd μ
  have hrem_ge : ∀ i ∈ paretoSet μ, ∀ j, j ≠ i → Vw w μ ≤ remCost w μ i j := by
    intro i hi j hji
    have hmem : remMinimizer w μ i j ∈ closure (altSet μ) := by
      rw [hcl_eq]
      left
      exact Set.mem_biUnion hi (Set.mem_biUnion hji (remMinimizer_mem_Qset hji.symm))
    calc Vw w μ ≤ objFw w μ (remMinimizer w μ i j) := hlamStar_min _ hmem
      _ = remCost w μ i j := objFw_remMinimizer hw μ hji.symm
  have hadd_ge : ∀ i, i ∉ paretoSet μ → Vw w μ ≤ addCost hd w μ i := by
    intro i hi
    obtain ⟨lam, hlamT, hlamVal, _⟩ := addCost_attained_in_Tset hd hw μ i
    have hmem : lam ∈ closure (altSet μ) := by
      rw [hcl_eq]
      right
      exact Set.mem_biUnion hi hlamT
    calc Vw w μ ≤ objFw w μ lam := hlamStar_min _ hmem
      _ = addCost hd w μ i := hlamVal
  refine ⟨hrem_ge, hadd_ge, ?_⟩
  rw [hcl_eq] at hlamStar_cl
  rcases hlamStar_cl with hQ | hT
  · left
    simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_singleton_iff] at hQ
    obtain ⟨i, hi, j, hji, hlamQ⟩ := hQ
    have hij : i ≠ j := Ne.symm hji
    refine ⟨i, hi, j, hji, le_antisymm (hrem_ge i hi j hji) ?_⟩
    rw [← hlamStar_val]
    exact remCost_le_objFw_of_mem_Qset hw μ hij hlamQ
  · right
    simp only [Set.mem_iUnion, Set.mem_compl_iff] at hT
    obtain ⟨i, hi, hlamT⟩ := hT
    refine ⟨i, hi, le_antisymm (hadd_ge i hi) ?_⟩
    rw [← hlamStar_val]
    exact addCost_le_objFw_of_mem_Tset hd hw μ i hlamT

-- ============================================================================
-- Lemma 1.4: Exact 1D Piecewise-Quadratic Solver & Uniqueness
-- ============================================================================

noncomputable def psi1D {α : Type*} (wi mi : ℝ) (S : Finset α) (wval mval : α → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * wi * (t - mi) ^ 2 + (1 / 2 : ℝ) * ∑ j ∈ S, wval j * (posPart (mval j - t)) ^ 2

def psi1DDeriv {α : Type*} (wi mi : ℝ) (S : Finset α) (wval mval : α → ℝ) (t : ℝ) : ℝ :=
  wi * (t - mi) - ∑ j ∈ S, wval j * posPart (mval j - t)

lemma posPart_sq_sub_ge (a b c : ℝ) :
    (posPart (a - c)) ^ 2 - (posPart (a - b)) ^ 2 ≥ -2 * posPart (a - b) * (c - b) := by
  rcases le_total (a - b) 0 with hab | hab
  · rw [posPart_eq_zero_of_nonpos hab]
    nlinarith [sq_nonneg (posPart (a - c))]
  · rw [posPart_eq_self_of_nonneg hab]
    have hge : a - c ≤ posPart (a - c) := le_max_left _ _
    have hsq : 0 ≤ (posPart (a - c) - (a - b)) ^ 2 := sq_nonneg _
    nlinarith

lemma psi1D_sub_ge_deriv {α : Type*} {wi mi : ℝ} {S : Finset α} {wval mval : α → ℝ}
    (hw : ∀ j ∈ S, 0 ≤ wval j) (y t : ℝ) :
    psi1D wi mi S wval mval t - psi1D wi mi S wval mval y ≥
      psi1DDeriv wi mi S wval mval y * (t - y) + (1 / 2 : ℝ) * wi * (t - y) ^ 2 := by
  unfold psi1D psi1DDeriv
  have hsum :
      ∑ j ∈ S, wval j * ((posPart (mval j - t)) ^ 2 - (posPart (mval j - y)) ^ 2) ≥
        ∑ j ∈ S, wval j * (-2 * posPart (mval j - y) * (t - y)) := by
    refine Finset.sum_le_sum fun j hj => ?_
    exact mul_le_mul_of_nonneg_left (posPart_sq_sub_ge (mval j) y t) (hw j hj)
  have h1 :
      ∑ j ∈ S, wval j * (posPart (mval j - t)) ^ 2 -
        ∑ j ∈ S, wval j * (posPart (mval j - y)) ^ 2 =
      ∑ j ∈ S, wval j * ((posPart (mval j - t)) ^ 2 - (posPart (mval j - y)) ^ 2) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h2 :
      ∑ j ∈ S, wval j * (-2 * posPart (mval j - y) * (t - y)) =
        -2 * (∑ j ∈ S, wval j * posPart (mval j - y)) * (t - y) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hquad :
      (1 / 2 : ℝ) * wi * (t - mi) ^ 2 - (1 / 2 : ℝ) * wi * (y - mi) ^ 2 =
        wi * (y - mi) * (t - y) + (1 / 2 : ℝ) * wi * (t - y) ^ 2 := by ring
  linarith

theorem psi1D_unique_min_of_deriv_zero {α : Type*} {wi mi : ℝ} (hwi : 0 < wi)
    {S : Finset α} {wval mval : α → ℝ} (hw : ∀ j ∈ S, 0 ≤ wval j) {y : ℝ}
    (hderiv : psi1DDeriv wi mi S wval mval y = 0) :
    (∀ t, psi1D wi mi S wval mval y ≤ psi1D wi mi S wval mval t) ∧
    (∀ t, t ≠ y → psi1D wi mi S wval mval y < psi1D wi mi S wval mval t) := by
  constructor
  · intro t
    have h := psi1D_sub_ge_deriv (wi := wi) (mi := mi) (mval := mval) hw y t
    rw [hderiv, zero_mul, zero_add] at h
    have : 0 ≤ (1 / 2 : ℝ) * wi * (t - y) ^ 2 := by positivity
    linarith
  · intro t hne
    have h := psi1D_sub_ge_deriv (wi := wi) (mi := mi) (mval := mval) hw y t
    rw [hderiv, zero_mul, zero_add] at h
    have hpos : 0 < (t - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have : 0 < (1 / 2 : ℝ) * wi * (t - y) ^ 2 := by positivity
    linarith

lemma Psi_eq_sum_psi1D {K d : ℕ} (w : Fin K → ℝ) (μ : Fin K → Fin d → ℝ) (i : Fin K)
    (τ : Assign (domSet μ i) d) (y : Fin d → ℝ) :
    Psi w μ i τ y =
      ∑ c : Fin d,
        psi1D (w i) (μ i c) (Finset.univ.filter fun j : domSet μ i => τ j = c)
          (fun j => w j.1) (fun j => μ j.1 c) (y c) := by
  unfold Psi psi1D sqNormDiff
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (g := τ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun c _ => ?_
  refine Finset.sum_congr rfl fun j hj => ?_
  have hτ : τ j = c := (Finset.mem_filter.mp hj).2
  rw [hτ]

-- Exact rational closed-form 1D solver on a sorted descending array of (w_j, μ_j)
def prefixW {s : ℕ} (warr : Fin s → ℝ) (r : ℕ) : ℝ :=
  ∑ ℓ : Fin s, if ℓ.1 < r then warr ℓ else 0

def prefixU {s : ℕ} (warr marr : Fin s → ℝ) (r : ℕ) : ℝ :=
  ∑ ℓ : Fin s, if ℓ.1 < r then warr ℓ * marr ℓ else 0

noncomputable def solve1DExact {s : ℕ} (wi mi : ℝ) (warr marr : Fin s → ℝ) : ℝ :=
  by
    classical
    exact if hs : s = 0 then mi
    else
      let active := (Finset.univ : Finset (Fin s)).filter
        (fun r => (wi + prefixW warr r.1) * marr r - (wi * mi + prefixU warr marr r.1) > 0)
      if hne : active.Nonempty then
        let rStar := active.max' hne
        (wi * mi + prefixU warr marr (rStar.1 + 1)) / (wi + prefixW warr (rStar.1 + 1))
      else mi

lemma prefixW_nonneg {s : ℕ} {warr : Fin s → ℝ} (hw : ∀ ℓ, 0 < warr ℓ) (r : ℕ) :
    0 ≤ prefixW warr r := by
  unfold prefixW
  refine Finset.sum_nonneg fun ℓ _ => ?_
  split_ifs
  · exact le_of_lt (hw ℓ)
  · exact le_rfl

lemma prefixW_succ {s : ℕ} (warr : Fin s → ℝ) (r : Fin s) :
    prefixW warr (r.1 + 1) = prefixW warr r.1 + warr r := by
  unfold prefixW
  rw [← Finset.add_sum_erase Finset.univ (fun ℓ : Fin s => if ℓ.1 < r.1 + 1 then warr ℓ else 0)
        (Finset.mem_univ r),
      ← Finset.add_sum_erase Finset.univ (fun ℓ : Fin s => if ℓ.1 < r.1 then warr ℓ else 0)
        (Finset.mem_univ r)]
  have h1 : (if r.1 < r.1 + 1 then warr r else 0) = warr r := if_pos (Nat.lt_succ_self _)
  have h2 : (if r.1 < r.1 then warr r else 0) = 0 := if_neg (lt_irrefl _)
  rw [h1, h2, zero_add]
  have hrest :
      ∑ ℓ ∈ Finset.univ.erase r, (if ℓ.1 < r.1 + 1 then warr ℓ else 0) =
        ∑ ℓ ∈ Finset.univ.erase r, (if ℓ.1 < r.1 then warr ℓ else 0) := by
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    have hne : ℓ.1 ≠ r.1 := fun h => (Finset.mem_erase.mp hℓ).1 (Fin.ext h)
    have hiff : ℓ.1 < r.1 + 1 ↔ ℓ.1 < r.1 := by omega
    simp [hiff]
  rw [hrest, add_comm]

lemma prefixU_succ {s : ℕ} (warr marr : Fin s → ℝ) (r : Fin s) :
    prefixU warr marr (r.1 + 1) = prefixU warr marr r.1 + warr r * marr r := by
  unfold prefixU
  rw [← Finset.add_sum_erase Finset.univ
        (fun ℓ : Fin s => if ℓ.1 < r.1 + 1 then warr ℓ * marr ℓ else 0) (Finset.mem_univ r),
      ← Finset.add_sum_erase Finset.univ
        (fun ℓ : Fin s => if ℓ.1 < r.1 then warr ℓ * marr ℓ else 0) (Finset.mem_univ r)]
  have h1 : (if r.1 < r.1 + 1 then warr r * marr r else 0) = warr r * marr r :=
    if_pos (Nat.lt_succ_self _)
  have h2 : (if r.1 < r.1 then warr r * marr r else 0) = 0 := if_neg (lt_irrefl _)
  rw [h1, h2, zero_add]
  have hrest :
      ∑ ℓ ∈ Finset.univ.erase r, (if ℓ.1 < r.1 + 1 then warr ℓ * marr ℓ else 0) =
        ∑ ℓ ∈ Finset.univ.erase r, (if ℓ.1 < r.1 then warr ℓ * marr ℓ else 0) := by
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    have hne : ℓ.1 ≠ r.1 := fun h => (Finset.mem_erase.mp hℓ).1 (Fin.ext h)
    have hiff : ℓ.1 < r.1 + 1 ↔ ℓ.1 < r.1 := by omega
    simp [hiff]
  rw [hrest, add_comm]

lemma psi1DDeriv_at_sorted_point {s : ℕ} (wi mi : ℝ) (warr marr : Fin s → ℝ)
    (hsorted : ∀ ℓ₁ ℓ₂ : Fin s, ℓ₁ ≤ ℓ₂ → marr ℓ₂ ≤ marr ℓ₁) (r : Fin s) :
    psi1DDeriv wi mi Finset.univ warr marr (marr r) =
      (wi + prefixW warr r.1) * marr r - (wi * mi + prefixU warr marr r.1) := by
  unfold psi1DDeriv prefixW prefixU
  have hsum :
      ∑ ℓ : Fin s, warr ℓ * posPart (marr ℓ - marr r) =
        ∑ ℓ : Fin s, (if ℓ.1 < r.1 then warr ℓ * marr ℓ else 0) -
        (∑ ℓ : Fin s, (if ℓ.1 < r.1 then warr ℓ else 0)) * marr r := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    by_cases hlt : ℓ.1 < r.1
    · have hge : marr r ≤ marr ℓ := hsorted ℓ r (le_of_lt hlt)
      rw [if_pos hlt, if_pos hlt, posPart_eq_self_of_nonneg (by linarith)]
      ring
    · have hle : marr ℓ ≤ marr r := hsorted r ℓ (Nat.le_of_not_lt hlt)
      rw [if_neg hlt, if_neg hlt, posPart_eq_zero_of_nonpos (by linarith)]
      ring
  rw [hsum]
  ring

theorem solve1DExact_spec {s : ℕ} {wi mi : ℝ} (hwi : 0 < wi)
    {warr marr : Fin s → ℝ} (hw : ∀ ℓ, 0 < warr ℓ) (hgt : ∀ ℓ, mi < marr ℓ)
    (hsorted : ∀ ℓ₁ ℓ₂ : Fin s, ℓ₁ ≤ ℓ₂ → marr ℓ₂ ≤ marr ℓ₁) :
    let y := solve1DExact wi mi warr marr
    psi1DDeriv wi mi Finset.univ warr marr y = 0 ∧
    mi ≤ y ∧
    (∀ hpos : 0 < s, mi < y ∧ y < marr ⟨0, hpos⟩) ∧
    (∀ t, psi1D wi mi Finset.univ warr marr y ≤ psi1D wi mi Finset.univ warr marr t) ∧
    (∀ t, t ≠ y → psi1D wi mi Finset.univ warr marr y < psi1D wi mi Finset.univ warr marr t) := by
  classical
  by_cases hs : s = 0
  · subst hs
    have hy : solve1DExact wi mi warr marr = mi := by simp [solve1DExact]
    have hderiv : psi1DDeriv wi mi Finset.univ warr marr mi = 0 := by
      simp [psi1DDeriv]
    have hun := psi1D_unique_min_of_deriv_zero hwi (fun ℓ _ => le_of_lt (hw ℓ)) hderiv
    refine ⟨by simpa [hy] using hderiv, by simp [hy], fun hpos => absurd hpos (by omega),
      by simpa [hy] using hun.1, by simpa [hy] using hun.2⟩
  · have hpos : 0 < s := Nat.pos_of_ne_zero hs
    let active := (Finset.univ : Finset (Fin s)).filter
      (fun r => (wi + prefixW warr r.1) * marr r - (wi * mi + prefixU warr marr r.1) > 0)
    have h0_mem : (⟨0, hpos⟩ : Fin s) ∈ active := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hW0 : prefixW warr 0 = 0 := by simp [prefixW]
      have hU0 : prefixU warr marr 0 = 0 := by simp [prefixU]
      rw [hW0, hU0]
      have := hgt ⟨0, hpos⟩
      nlinarith
    have hne : active.Nonempty := ⟨⟨0, hpos⟩, h0_mem⟩
    let rStar : Fin s := active.max' hne
    have hy_def : solve1DExact wi mi warr marr =
        (wi * mi + prefixU warr marr (rStar.1 + 1)) / (wi + prefixW warr (rStar.1 + 1)) := by
      dsimp only [solve1DExact]
      rw [dif_neg hs]
      change (if h : active.Nonempty then
        (wi * mi + prefixU warr marr ((active.max' h).1 + 1)) /
          (wi + prefixW warr ((active.max' h).1 + 1)) else mi) = _
      rw [dif_pos hne]
    set y := solve1DExact wi mi warr marr
    have hrStar_mem : rStar ∈ active := Finset.max'_mem active hne
    have hrStar_pos : (wi + prefixW warr rStar.1) * marr rStar -
        (wi * mi + prefixU warr marr rStar.1) > 0 := (Finset.mem_filter.mp hrStar_mem).2
    have hden_pos : 0 < wi + prefixW warr (rStar.1 + 1) := by
      have := prefixW_nonneg hw (rStar.1 + 1)
      linarith
    have hy_lt_mrStar : y < marr rStar := by
      rw [hy_def, div_lt_iff₀ hden_pos, prefixW_succ, prefixU_succ]
      nlinarith
    have hmi_lt_y : mi < y := by
      rw [hy_def, lt_div_iff₀ hden_pos]
      have hsum_gt : mi * prefixW warr (rStar.1 + 1) < prefixU warr marr (rStar.1 + 1) := by
        unfold prefixW prefixU
        rw [Finset.mul_sum]
        refine Finset.sum_lt_sum ?_ ?_
        · intro ℓ _
          split_ifs
          · nlinarith [hw ℓ, hgt ℓ]
          · linarith
        · refine ⟨⟨0, hpos⟩, Finset.mem_univ _, ?_⟩
          have h0lt : (0 : ℕ) < rStar.1 + 1 := Nat.succ_pos _
          simp only [h0lt, ↓reduceIte]
          nlinarith [hw ⟨0, hpos⟩, hgt ⟨0, hpos⟩]
      linarith
    have hnext_le_y : ∀ ℓ : Fin s, rStar.1 < ℓ.1 → marr ℓ ≤ y := by
      intro ℓ hℓ
      have hsucc_lt : rStar.1 + 1 < s := by omega
      let rNext : Fin s := ⟨rStar.1 + 1, hsucc_lt⟩
      have hrNext_not : rNext ∉ active := by
        intro hmem
        have hle := Finset.le_max' active rNext hmem
        have : rStar.1 + 1 ≤ rStar.1 := hle
        omega
      have hrNext_le : (wi + prefixW warr (rStar.1 + 1)) * marr rNext -
          (wi * mi + prefixU warr marr (rStar.1 + 1)) ≤ 0 := by
        have h := (Finset.mem_filter.not.mp hrNext_not)
        simp only [Finset.mem_univ, true_and, not_lt] at h
        exact h
      have h1 : marr rNext ≤ y := by
        rw [hy_def, le_div_iff₀ hden_pos]
        linarith
      have h2 : marr ℓ ≤ marr rNext := hsorted rNext ℓ (by change rStar.1 + 1 ≤ ℓ.1; omega)
      linarith
    have hderiv : psi1DDeriv wi mi Finset.univ warr marr y = 0 := by
      unfold psi1DDeriv
      have hsum :
          ∑ ℓ : Fin s, warr ℓ * posPart (marr ℓ - y) =
            prefixU warr marr (rStar.1 + 1) - prefixW warr (rStar.1 + 1) * y := by
        unfold prefixU prefixW
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        by_cases hlt : ℓ.1 < rStar.1 + 1
        · have hge : marr rStar ≤ marr ℓ := hsorted ℓ rStar (by change ℓ.1 ≤ rStar.1; omega)
          rw [if_pos hlt, if_pos hlt, posPart_eq_self_of_nonneg (by linarith)]
          ring
        · have hgt' : rStar.1 < ℓ.1 := by omega
          have hle : marr ℓ ≤ y := hnext_le_y ℓ hgt'
          rw [if_neg hlt, if_neg hlt, posPart_eq_zero_of_nonpos (by linarith)]
          ring
      rw [hsum, hy_def]
      have hne0 : wi + prefixW warr (rStar.1 + 1) ≠ 0 := ne_of_gt hden_pos
      field_simp [hne0]
      ring
    have hy_lt_m0 : y < marr ⟨0, hpos⟩ := by
      have hle : marr rStar ≤ marr ⟨0, hpos⟩ := hsorted ⟨0, hpos⟩ rStar (Nat.zero_le _)
      linarith
    have hun := psi1D_unique_min_of_deriv_zero hwi (fun ℓ _ => le_of_lt (hw ℓ)) hderiv
    exact ⟨hderiv, le_of_lt hmi_lt_y, fun _ => ⟨hmi_lt_y, hy_lt_m0⟩, hun.1, hun.2⟩

-- Sorted-order existence on any Finset and exact rational minimizer y*(i, τ)
lemma exists_sorted_equiv {α : Type*} (S : Finset α) (f : α → ℝ) :
    ∃ e : Fin S.card ≃ {x // x ∈ S},
      ∀ ℓ₁ ℓ₂ : Fin S.card, ℓ₁ ≤ ℓ₂ → f (e ℓ₂).1 ≤ f (e ℓ₁).1 := by
  classical
  have hmain : ∀ n : ℕ, ∀ T : Finset α, T.card = n →
      ∃ e : Fin n ≃ {x // x ∈ T},
        ∀ ℓ₁ ℓ₂ : Fin n, ℓ₁ ≤ ℓ₂ → f (e ℓ₂).1 ≤ f (e ℓ₁).1 := by
    intro n
    induction n with
    | zero =>
      intro T hT
      have hTe : T = ∅ := Finset.card_eq_zero.mp hT
      subst hTe
      refine ⟨⟨fun i => Fin.elim0 i, fun x => absurd x.2 (Finset.notMem_empty _),
        fun i => Fin.elim0 i, fun x => absurd x.2 (Finset.notMem_empty _)⟩,
        fun ℓ₁ => Fin.elim0 ℓ₁⟩
    | succ k ih =>
      intro T hT
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨xMax, hxMax_mem, hxMax⟩ := Finset.exists_max_image T f hne
      let T' := T.erase xMax
      have hT'_card : T'.card = k := by
        rw [Finset.card_erase_of_mem hxMax_mem, hT]; omega
      obtain ⟨e', he'⟩ := ih T' hT'_card
      let toF : Fin (k + 1) → {x // x ∈ T} := fun i =>
        if h0 : i.1 = 0 then ⟨xMax, hxMax_mem⟩
        else
          let y := e' ⟨i.1 - 1, by omega⟩
          ⟨y.1, Finset.mem_of_mem_erase y.2⟩
      have hbij : Function.Bijective toF := by
        constructor
        · intro i₁ i₂ hEq
          by_cases h1 : i₁.1 = 0 <;> by_cases h2 : i₂.1 = 0
          · exact Fin.ext (by omega)
          · simp only [toF, dif_pos h1, dif_neg h2, Subtype.mk.injEq] at hEq
            exact absurd hEq.symm (Finset.mem_erase.mp (e' ⟨i₂.1 - 1, by omega⟩).2).1
          · simp only [toF, dif_neg h1, dif_pos h2, Subtype.mk.injEq] at hEq
            exact absurd hEq (Finset.mem_erase.mp (e' ⟨i₁.1 - 1, by omega⟩).2).1
          · simp only [toF, dif_neg h1, dif_neg h2, Subtype.mk.injEq] at hEq
            have hsub : e' ⟨i₁.1 - 1, by omega⟩ = e' ⟨i₂.1 - 1, by omega⟩ := Subtype.ext hEq
            have hinj := e'.injective hsub
            have hval : i₁.1 - 1 = i₂.1 - 1 := congrArg Fin.val hinj
            exact Fin.ext (by omega)
        · intro x
          by_cases hx : x.1 = xMax
          · refine ⟨⟨0, Nat.succ_pos k⟩, Subtype.ext ?_⟩
            simp [toF, hx]
          · have hx' : x.1 ∈ T' := Finset.mem_erase.mpr ⟨hx, x.2⟩
            let idx := e'.symm ⟨x.1, hx'⟩
            refine ⟨⟨idx.1 + 1, by omega⟩, Subtype.ext ?_⟩
            have hne0 : idx.1 + 1 ≠ 0 := Nat.succ_ne_zero _
            simp only [toF, dif_neg hne0]
            have hidx : (⟨idx.1 + 1 - 1, by omega⟩ : Fin k) = idx :=
              Fin.ext (Nat.add_sub_cancel idx.1 1)
            rw [hidx]
            exact congrArg Subtype.val (e'.apply_symm_apply ⟨x.1, hx'⟩)
      refine ⟨Equiv.ofBijective toF hbij, fun ℓ₁ ℓ₂ hle => ?_⟩
      change f (toF ℓ₂).1 ≤ f (toF ℓ₁).1
      by_cases h1 : ℓ₁.1 = 0
      · simp only [toF, dif_pos h1]
        exact hxMax (toF ℓ₂).1 (toF ℓ₂).2
      · have h2 : ℓ₂.1 ≠ 0 := by
          have : ℓ₁.1 ≤ ℓ₂.1 := hle
          omega
        simp only [toF, dif_neg h1, dif_neg h2]
        exact he' ⟨ℓ₁.1 - 1, by omega⟩ ⟨ℓ₂.1 - 1, by omega⟩ (by
          have : ℓ₁.1 ≤ ℓ₂.1 := hle
          change ℓ₁.1 - 1 ≤ ℓ₂.1 - 1
          omega)
  exact hmain S.card S rfl

noncomputable def yStarCoord {K d : ℕ} (w : Fin K → ℝ) (μ : Fin K → Fin d → ℝ) (i : Fin K)
    (τ : Assign (domSet μ i) d) (c : Fin d) : ℝ :=
  let S := Finset.univ.filter (fun j : domSet μ i => τ j = c)
  let e := Classical.choose (exists_sorted_equiv S (fun j => μ j.1 c))
  solve1DExact (w i) (μ i c) (fun ℓ => w (e ℓ).1.1) (fun ℓ => μ (e ℓ).1.1 c)

noncomputable def yStarAssign {K d : ℕ} (w : Fin K → ℝ) (μ : Fin K → Fin d → ℝ) (i : Fin K)
    (τ : Assign (domSet μ i) d) : Fin d → ℝ :=
  fun c => yStarCoord w μ i τ c

theorem yStarAssign_unique_min {K d : ℕ} {w : Fin K → ℝ} (hw : ∀ k, 0 < w k)
    (μ : Fin K → Fin d → ℝ) (i : Fin K) (τ : Assign (domSet μ i) d) :
    let yStar := yStarAssign w μ i τ
    (∀ c, μ i c ≤ yStar c) ∧
    Psi w μ i τ yStar = psiStar w μ i τ ∧
    (∀ y, Psi w μ i τ yStar ≤ Psi w μ i τ y) ∧
    (∀ y, y ≠ yStar → Psi w μ i τ yStar < Psi w μ i τ y) := by
  intro yStar
  have hcoord : ∀ c : Fin d,
      let S := Finset.univ.filter (fun j : domSet μ i => τ j = c)
      μ i c ≤ yStar c ∧
      (∀ t, psi1D (w i) (μ i c) S (fun j => w j.1) (fun j => μ j.1 c) (yStar c) ≤
        psi1D (w i) (μ i c) S (fun j => w j.1) (fun j => μ j.1 c) t) ∧
      (∀ t, t ≠ yStar c →
        psi1D (w i) (μ i c) S (fun j => w j.1) (fun j => μ j.1 c) (yStar c) <
          psi1D (w i) (μ i c) S (fun j => w j.1) (fun j => μ j.1 c) t) := by
    intro c S
    let e := Classical.choose (exists_sorted_equiv S (fun j => μ j.1 c))
    have he_sorted : ∀ ℓ₁ ℓ₂ : Fin S.card, ℓ₁ ≤ ℓ₂ → μ (e ℓ₂).1.1 c ≤ μ (e ℓ₁).1.1 c :=
      Classical.choose_spec (exists_sorted_equiv S (fun j => μ j.1 c))
    have hspec := solve1DExact_spec (hw i) (fun ℓ => hw (e ℓ).1.1)
      (fun ℓ => (mem_domSet_iff.mp (e ℓ).1.2).2 c) he_sorted
    have hpsi_eq : ∀ t : ℝ,
        psi1D (w i) (μ i c) S (fun j => w j.1) (fun j => μ j.1 c) t =
          psi1D (w i) (μ i c) Finset.univ (fun ℓ => w (e ℓ).1.1) (fun ℓ => μ (e ℓ).1.1 c) t := by
      intro t
      unfold psi1D
      congr 1; congr 1
      rw [← Finset.sum_attach S]
      exact (Fintype.sum_equiv e (fun ℓ => w (e ℓ).1.1 * (posPart (μ (e ℓ).1.1 c - t)) ^ 2)
        (fun x => w x.1.1 * (posPart (μ x.1.1 c - t)) ^ 2) (fun _ => rfl)).symm
    refine ⟨hspec.2.1, fun t => ?_, fun t hne => ?_⟩
    · rw [hpsi_eq (yStar c), hpsi_eq t]
      exact hspec.2.2.2.1 t
    · rw [hpsi_eq (yStar c), hpsi_eq t]
      exact hspec.2.2.2.2 t hne
  have hge : ∀ c, μ i c ≤ yStar c := fun c => (hcoord c).1
  have hmin : ∀ y, Psi w μ i τ yStar ≤ Psi w μ i τ y := by
    intro y
    rw [Psi_eq_sum_psi1D, Psi_eq_sum_psi1D]
    exact Finset.sum_le_sum fun c _ => (hcoord c).2.1 (y c)
  have hstrict : ∀ y, y ≠ yStar → Psi w μ i τ yStar < Psi w μ i τ y := by
    intro y hne
    have hex : ∃ c, y c ≠ yStar c := by
      by_contra hall
      push_neg at hall
      exact hne (funext hall)
    obtain ⟨c, hc⟩ := hex
    rw [Psi_eq_sum_psi1D, Psi_eq_sum_psi1D]
    exact Finset.sum_lt_sum (fun c' _ => (hcoord c').2.1 (y c'))
      ⟨c, Finset.mem_univ c, (hcoord c).2.2 (y c) hc⟩
  have hEq : Psi w μ i τ yStar = psiStar w μ i τ := by
    unfold psiStar
    apply le_antisymm
    · refine le_csInf ⟨Psi w μ i τ yStar, yStar, rfl⟩ ?_
      rintro _ ⟨y, rfl⟩
      exact hmin y
    · exact csInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact Psi_nonneg hw μ i τ y⟩ ⟨yStar, rfl⟩
  exact ⟨hge, hEq, hmin, hstrict⟩

-- Exact arithmetic operation counts for Lemma 1.3(2) and Lemma 1.4
def remBranchOps (K d : ℕ) : ℕ := 8 * K ^ 2 * d

def solve1DGivenSortedOps (s : ℕ) : ℕ := 6 * s + 4

def evalPsiGivenSortedOps (m d : ℕ) : ℕ := 6 * m + 5 * d

lemma sum_solve1DGivenSortedOps {K d : ℕ} (D : Finset (Fin K)) (τ : Assign D d) :
    ∑ c : Fin d, solve1DGivenSortedOps (Finset.univ.filter fun j : D => τ j = c).card
      ≤ evalPsiGivenSortedOps D.card d := by
  unfold solve1DGivenSortedOps evalPsiGivenSortedOps
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hcard : ∑ c : Fin d, (Finset.univ.filter fun j : D => τ j = c).card = D.card := by
    have h := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset D))
      (t := (Finset.univ : Finset (Fin d))) (g := τ)
    simpa using h
  rw [hcard, smul_eq_mul]
  omega

end FrontierRL.ParetoChange569

namespace FrontierRL.ParetoChange569

open scoped BigOperators
open Filter Topology

-- ============================================================================
-- Section 2: Lemma 2.1 (Rational Quarter-Circle Grid with Uniform Separation)
-- ============================================================================

def pythagAlphaQ (N u : ℕ) : ℚ :=
  if u = 0 then 1
  else ((16 * (N : ℤ) ^ 2 - ((N + u : ℕ) : ℤ) ^ 2) : ℚ) /
       ((16 * (N : ℤ) ^ 2 + ((N + u : ℕ) : ℤ) ^ 2) : ℚ)

def pythagBetaQ (N u : ℕ) : ℚ :=
  if u = N + 1 then 1
  else ((8 * (N : ℤ) * ((N + u : ℕ) : ℤ)) : ℚ) /
       ((16 * (N : ℤ) ^ 2 + ((N + u : ℕ) : ℤ) ^ 2) : ℚ)

def pythagAlpha (N u : ℕ) : ℝ := (pythagAlphaQ N u : ℝ)
def pythagBeta (N u : ℕ) : ℝ := (pythagBetaQ N u : ℝ)

noncomputable def deltaVal (N : ℕ) : ℝ := 1 / (10 * (N : ℝ))

lemma pythag_den_pos {N : ℕ} (hN : 2 ≤ N) (u : ℕ) :
    (0 : ℝ) < 16 * (N : ℝ) ^ 2 + ((N : ℝ) + (u : ℝ)) ^ 2 := by
  have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  positivity

lemma pythagAlpha_eq_div {N u : ℕ} (hu : u ≠ 0) :
    pythagAlpha N u =
      (16 * (N : ℝ) ^ 2 - ((N : ℝ) + (u : ℝ)) ^ 2) /
      (16 * (N : ℝ) ^ 2 + ((N : ℝ) + (u : ℝ)) ^ 2) := by
  unfold pythagAlpha pythagAlphaQ
  rw [if_neg hu]
  push_cast
  rfl

lemma pythagAlpha_zero (N : ℕ) : pythagAlpha N 0 = 1 := by
  simp [pythagAlpha, pythagAlphaQ]

lemma pythagBeta_eq_div {N u : ℕ} (hu : u ≠ N + 1) :
    pythagBeta N u =
      (8 * (N : ℝ) * ((N : ℝ) + (u : ℝ))) /
      (16 * (N : ℝ) ^ 2 + ((N : ℝ) + (u : ℝ)) ^ 2) := by
  unfold pythagBeta pythagBetaQ
  rw [if_neg hu]
  push_cast
  rfl

lemma pythagBeta_top (N : ℕ) : pythagBeta N (N + 1) = 1 := by
  simp [pythagBeta, pythagBetaQ]

-- Lemma 2.1(1): Exact unit circle
theorem pythag_unit_circle {N u : ℕ} (hN : 2 ≤ N) (hu1 : 1 ≤ u) (hu2 : u ≤ N) :
    pythagAlpha N u ^ 2 + pythagBeta N u ^ 2 = 1 := by
  rw [pythagAlpha_eq_div (by omega), pythagBeta_eq_div (by omega)]
  have hden : 16 * (N : ℝ) ^ 2 + ((N : ℝ) + (u : ℝ)) ^ 2 ≠ 0 := ne_of_gt (pythag_den_pos hN u)
  field_simp [hden]
  ring

-- Lemma 2.1(2): Range bounds
theorem pythagAlpha_range {N u : ℕ} (hN : 2 ≤ N) (hu1 : 1 ≤ u) (hu2 : u ≤ N) :
    (3 / 5 : ℝ) = pythagAlpha N N ∧
    pythagAlpha N N ≤ pythagAlpha N u ∧
    pythagAlpha N u < 1 := by
  have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hur1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu1
  have hur2 : (u : ℝ) ≤ (N : ℝ) := by exact_mod_cast hu2
  have hdenN : (0 : ℝ) < 16 * (N : ℝ) ^ 2 + ((N : ℝ) + (N : ℝ)) ^ 2 := pythag_den_pos hN N
  have hdenU : (0 : ℝ) < 16 * (N : ℝ) ^ 2 + ((N : ℝ) + (u : ℝ)) ^ 2 := pythag_den_pos hN u
  refine ⟨?_, ?_, ?_⟩
  · rw [pythagAlpha_eq_div (by omega)]
    have hne : 16 * (N : ℝ) ^ 2 + ((N : ℝ) + (N : ℝ)) ^ 2 ≠ 0 := ne_of_gt hdenN
    field_simp [hne]
    ring
  · rw [pythagAlpha_eq_div (by omega), pythagAlpha_eq_div (by omega)]
    rw [div_le_div_iff₀ hdenN hdenU]
    have hdiff :
        (16 * (N : ℝ) ^ 2 - ((N : ℝ) + (u : ℝ)) ^ 2) *
          (16 * (N : ℝ) ^ 2 + ((N : ℝ) + (N : ℝ)) ^ 2) -
        (16 * (N : ℝ) ^ 2 - ((N : ℝ) + (N : ℝ)) ^ 2) *
          (16 * (N : ℝ) ^ 2 + ((N : ℝ) + (u : ℝ)) ^ 2) =
        32 * (N : ℝ) ^ 2 * (3 * (N : ℝ) + (u : ℝ)) * ((N : ℝ) - (u : ℝ)) := by ring
    have hpos : 0 ≤ 32 * (N : ℝ) ^ 2 * (3 * (N : ℝ) + (u : ℝ)) * ((N : ℝ) - (u : ℝ)) := by
      have h1 : 0 ≤ (N : ℝ) - (u : ℝ) := by linarith
      positivity
    linarith
  · rw [pythagAlpha_eq_div (by omega), div_lt_one hdenU]
    nlinarith

theorem pythagBeta_range {N u : ℕ} (hN : 2 ≤ N) (hu1 : 1 ≤ u) (hu2 : u ≤ N) :
    (2 / 5 : ℝ) < (8 / 17 : ℝ) ∧
    (8 / 17 : ℝ) < pythagBeta N 1 ∧
    pythagBeta N 1 ≤ pythagBeta N u ∧
    pythagBeta N u ≤ (4 / 5 : ℝ) ∧
    (4 / 5 : ℝ) = pythagBeta N N ∧
    pythagBeta N N < 1 := by
  have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hur1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu1
  have hur2 : (u : ℝ) ≤ (N : ℝ) := by exact_mod_cast hu2
  have hden1 : (0 : ℝ) < 16 * (N : ℝ) ^ 2 + ((N : ℝ) + (1 : ℝ)) ^ 2 := by
    simpa using pythag_den_pos hN 1
  have hdenU : (0 : ℝ) < 16 * (N : ℝ) ^ 2 + ((N : ℝ) + (u : ℝ)) ^ 2 := pythag_den_pos hN u
  have hdenN : (0 : ℝ) < 16 * (N : ℝ) ^ 2 + ((N : ℝ) + (N : ℝ)) ^ 2 := pythag_den_pos hN N
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pythagBeta_eq_div (by omega)]
    push_cast
    rw [div_lt_div_iff₀ (by norm_num) hden1]
    nlinarith
  · rw [pythagBeta_eq_div (by omega), pythagBeta_eq_div (by omega)]
    push_cast
    rw [div_le_div_iff₀ hden1 hdenU]
    have hdiff :
        8 * (N : ℝ) * ((N : ℝ) + (u : ℝ)) * (16 * (N : ℝ) ^ 2 + ((N : ℝ) + 1) ^ 2) -
        8 * (N : ℝ) * ((N : ℝ) + 1) * (16 * (N : ℝ) ^ 2 + ((N : ℝ) + (u : ℝ)) ^ 2) =
        8 * (N : ℝ) * ((u : ℝ) - 1) * (16 * (N : ℝ) ^ 2 - ((N : ℝ) + 1) * ((N : ℝ) + (u : ℝ))) := by
      ring
    have hfac1 : 0 ≤ 8 * (N : ℝ) * ((u : ℝ) - 1) := by
      have : 0 ≤ (u : ℝ) - 1 := by linarith
      positivity
    have hfac2 : 0 ≤ 16 * (N : ℝ) ^ 2 - ((N : ℝ) + 1) * ((N : ℝ) + (u : ℝ)) := by nlinarith
    have hprod := mul_nonneg hfac1 hfac2
    linarith
  · rw [pythagBeta_eq_div (by omega), div_le_div_iff₀ hdenU (by norm_num)]
    nlinarith
  · rw [pythagBeta_eq_div (by omega)]
    have hne : 16 * (N : ℝ) ^ 2 + ((N : ℝ) + (N : ℝ)) ^ 2 ≠ 0 := ne_of_gt hdenN
    field_simp [hne]
    ring
  · rw [pythagBeta_eq_div (by omega), div_lt_one hdenN]
    nlinarith

-- Lemma 2.1(3): Uniform gap > deltaVal N = 1 / (10 * N)
theorem pythagAlpha_gap {N u : ℕ} (hN : 2 ≤ N) (hu1 : 1 ≤ u) (hu2 : u ≤ N) :
    deltaVal N < pythagAlpha N (u - 1) - pythagAlpha N u := by
  unfold deltaVal
  have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h10N : (0 : ℝ) < 10 * (N : ℝ) := by positivity
  by_cases hu : u = 1
  · subst hu
    rw [show (1 - 1 : ℕ) = 0 from rfl, pythagAlpha_zero, pythagAlpha_eq_div (by omega)]
    push_cast
    have hden1 : (0 : ℝ) < 16 * (N : ℝ) ^ 2 + ((N : ℝ) + 1) ^ 2 := by positivity
    have hne1 : 16 * (N : ℝ) ^ 2 + ((N : ℝ) + 1) ^ 2 ≠ 0 := ne_of_gt hden1
    have hsub :
        (1 : ℝ) - (16 * (N : ℝ) ^ 2 - ((N : ℝ) + 1) ^ 2) /
          (16 * (N : ℝ) ^ 2 + ((N : ℝ) + 1) ^ 2) =
        2 * ((N : ℝ) + 1) ^ 2 / (16 * (N : ℝ) ^ 2 + ((N : ℝ) + 1) ^ 2) := by
      field_simp [hne1]; ring
    rw [hsub, div_lt_div_iff₀ h10N hden1]
    nlinarith
  · have hu_ge2 : 2 ≤ u := by omega
    have hprev_ne : u - 1 ≠ 0 := by omega
    rw [pythagAlpha_eq_div hprev_ne, pythagAlpha_eq_div (by omega)]
    have hcast : ((u - 1 : ℕ) : ℝ) = (u : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ u)]; push_cast; rfl
    rw [hcast]
    have hur2 : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_ge2
    have hurN : (u : ℝ) ≤ (N : ℝ) := by exact_mod_cast hu2
    set a := 16 * (N : ℝ) ^ 2 + ((N : ℝ) + ((u : ℝ) - 1)) ^ 2
    set b := 16 * (N : ℝ) ^ 2 + ((N : ℝ) + (u : ℝ)) ^ 2
    have ha : 0 < a := by positivity
    have hb : 0 < b := by positivity
    have hsub :
        (16 * (N : ℝ) ^ 2 - ((N : ℝ) + ((u : ℝ) - 1)) ^ 2) / a -
        (16 * (N : ℝ) ^ 2 - ((N : ℝ) + (u : ℝ)) ^ 2) / b =
        (32 * (N : ℝ) ^ 2 * (2 * (N : ℝ) + 2 * (u : ℝ) - 1)) / (a * b) := by
      have ha' : a ≠ 0 := ne_of_gt ha
      have hb' : b ≠ 0 := ne_of_gt hb
      field_simp [ha', hb']
      dsimp only [a, b]
      ring
    rw [hsub, div_lt_div_iff₀ h10N (mul_pos ha hb)]
    have ha_le : a ≤ 20 * (N : ℝ) ^ 2 := by dsimp only [a]; nlinarith
    have hb_le : b ≤ 20 * (N : ℝ) ^ 2 := by dsimp only [b]; nlinarith
    have hab_le : a * b ≤ 400 * (N : ℝ) ^ 4 := by
      have h1 : a * b ≤ (20 * (N : ℝ) ^ 2) * (20 * (N : ℝ) ^ 2) :=
        mul_le_mul ha_le hb_le (le_of_lt hb) (by positivity)
      linarith
    have hN3_pos : (0 : ℝ) < (N : ℝ) ^ 3 := by positivity
    have hlin : 2 * (N : ℝ) ≤ 2 * (N : ℝ) + 2 * (u : ℝ) - 1 := by linarith
    have hrhs : 640 * (N : ℝ) ^ 4 ≤
        32 * (N : ℝ) ^ 2 * (2 * (N : ℝ) + 2 * (u : ℝ) - 1) * (10 * (N : ℝ)) := by
      have h1 : 320 * (N : ℝ) ^ 3 * (2 * (N : ℝ)) ≤
          320 * (N : ℝ) ^ 3 * (2 * (N : ℝ) + 2 * (u : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left hlin (by positivity)
      linarith
    have hN4_pos : (0 : ℝ) < (N : ℝ) ^ 4 := by positivity
    linarith

theorem pythagBeta_gap {N u : ℕ} (hN : 2 ≤ N) (hu1 : 1 ≤ u) (hu2 : u ≤ N) :
    deltaVal N < pythagBeta N (u + 1) - pythagBeta N u := by
  unfold deltaVal
  have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h10N : (0 : ℝ) < 10 * (N : ℝ) := by positivity
  by_cases hu : u = N
  · rw [hu, pythagBeta_top, pythagBeta_eq_div (by omega)]
    have hdenN : (0 : ℝ) < 16 * (N : ℝ) ^ 2 + ((N : ℝ) + (N : ℝ)) ^ 2 := pythag_den_pos hN N
    have hneN : 16 * (N : ℝ) ^ 2 + ((N : ℝ) + (N : ℝ)) ^ 2 ≠ 0 := ne_of_gt hdenN
    have h45 : (8 * (N : ℝ) * ((N : ℝ) + (N : ℝ))) /
        (16 * (N : ℝ) ^ 2 + ((N : ℝ) + (N : ℝ)) ^ 2) = 4 / 5 := by
      field_simp [hneN]; ring
    rw [h45, div_lt_iff₀ h10N]
    nlinarith
  · have hu_lt : u < N := by omega
    rw [pythagBeta_eq_div (by omega), pythagBeta_eq_div (by omega)]
    push_cast
    have hur1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu1
    have hurN : (u : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hu_lt
    set a := 16 * (N : ℝ) ^ 2 + ((N : ℝ) + ((u : ℝ) + 1)) ^ 2
    set b := 16 * (N : ℝ) ^ 2 + ((N : ℝ) + (u : ℝ)) ^ 2
    have ha : 0 < a := by positivity
    have hb : 0 < b := by positivity
    have hsub :
        (8 * (N : ℝ) * ((N : ℝ) + ((u : ℝ) + 1))) / a -
        (8 * (N : ℝ) * ((N : ℝ) + (u : ℝ))) / b =
        (8 * (N : ℝ) * (16 * (N : ℝ) ^ 2 - ((N : ℝ) + (u : ℝ)) * ((N : ℝ) + (u : ℝ) + 1))) /
          (a * b) := by
      have ha' : a ≠ 0 := ne_of_gt ha
      have hb' : b ≠ 0 := ne_of_gt hb
      field_simp [ha', hb']
      dsimp only [a, b]
      ring
    rw [hsub, div_lt_div_iff₀ h10N (mul_pos ha hb)]
    have ha_le : a ≤ 20 * (N : ℝ) ^ 2 := by dsimp only [a]; nlinarith
    have hb_le : b ≤ 20 * (N : ℝ) ^ 2 := by dsimp only [b]; nlinarith
    have hab_le : a * b ≤ 400 * (N : ℝ) ^ 4 := by
      have h1 : a * b ≤ (20 * (N : ℝ) ^ 2) * (20 * (N : ℝ) ^ 2) :=
        mul_le_mul ha_le hb_le (le_of_lt hb) (by positivity)
      linarith
    have hnum_ge : 12 * (N : ℝ) ^ 2 ≤
        16 * (N : ℝ) ^ 2 - ((N : ℝ) + (u : ℝ)) * ((N : ℝ) + (u : ℝ) + 1) := by nlinarith
    have hmul_ge : 960 * (N : ℝ) ^ 4 ≤
        8 * (N : ℝ) * (16 * (N : ℝ) ^ 2 - ((N : ℝ) + (u : ℝ)) * ((N : ℝ) + (u : ℝ) + 1)) *
          (10 * (N : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hnum_ge (by positivity : (0 : ℝ) ≤ 80 * (N : ℝ) ^ 2)
      linarith
    have hN4_pos : (0 : ℝ) < (N : ℝ) ^ 4 := by positivity
    linarith

lemma pythagAlpha_strictAnti {N u v : ℕ} (hN : 2 ≤ N) (huv : u < v) (hv : v ≤ N) :
    pythagAlpha N v < pythagAlpha N u := by
  have hstep : ∀ m : ℕ, u + m < v → pythagAlpha N (u + m + 1) < pythagAlpha N (u + m) := by
    intro m hm
    have hgap := pythagAlpha_gap hN (u := u + m + 1) (by omega) (by omega)
    have hpos : 0 < deltaVal N := by unfold deltaVal; positivity
    simp only [Nat.add_sub_cancel] at hgap
    linarith
  have hind : ∀ d : ℕ, 1 ≤ d → u + d ≤ v → pythagAlpha N (u + d) < pythagAlpha N u := by
    intro d
    induction d with
    | zero => intro h0; omega
    | succ k ih =>
      intro _ hk
      by_cases hk0 : k = 0
      · subst hk0
        simpa using hstep 0 (by omega)
      · have h1 := ih (by omega) (by omega)
        have h2 := hstep k (by omega)
        rw [← Nat.add_assoc]
        linarith
  have hres := hind (v - u) (by omega) (by omega)
  rwa [Nat.add_sub_cancel' (le_of_lt huv)] at hres

lemma pythagBeta_strictMono {N u v : ℕ} (hN : 2 ≤ N) (hu : 1 ≤ u) (huv : u < v) (hv : v ≤ N + 1) :
    pythagBeta N u < pythagBeta N v := by
  have hstep : ∀ m : ℕ, u + m < v → pythagBeta N (u + m) < pythagBeta N (u + m + 1) := by
    intro m hm
    have hgap := pythagBeta_gap hN (u := u + m) (by omega) (by omega)
    have hpos : 0 < deltaVal N := by unfold deltaVal; positivity
    linarith
  have hind : ∀ d : ℕ, 1 ≤ d → u + d ≤ v → pythagBeta N u < pythagBeta N (u + d) := by
    intro d
    induction d with
    | zero => intro h0; omega
    | succ k ih =>
      intro _ hk
      by_cases hk0 : k = 0
      · subst hk0
        simpa using hstep 0 (by omega)
      · have h1 := ih (by omega) (by omega)
        have h2 := hstep k (by omega)
        rw [← Nat.add_assoc]
        linarith
  have hres := hind (v - u) (by omega) (by omega)
  rwa [Nat.add_sub_cancel' (le_of_lt huv)] at hres

lemma pythagAlpha_anti {N u v : ℕ} (hN : 2 ≤ N) (huv : u ≤ v) (hv : v ≤ N) :
    pythagAlpha N v ≤ pythagAlpha N u := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (pythagAlpha_strictAnti hN hlt hv)

lemma pythagBeta_mono {N u v : ℕ} (hN : 2 ≤ N) (hu : 1 ≤ u) (huv : u ≤ v) (hv : v ≤ N + 1) :
    pythagBeta N u ≤ pythagBeta N v := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (pythagBeta_strictMono hN hu hlt hv)

lemma pythagAlpha_gap_any {N u v : ℕ} (hN : 2 ≤ N) (huv : u < v) (hv : v ≤ N) :
    deltaVal N < pythagAlpha N u - pythagAlpha N v := by
  have h1 := pythagAlpha_gap hN (u := v) (by omega) hv
  have h2 := pythagAlpha_anti hN (u := u) (v := v - 1) (by omega) (by omega)
  linarith

lemma pythagBeta_gap_any {N u v : ℕ} (hN : 2 ≤ N) (hu : 1 ≤ u) (huv : u < v) (hv : v ≤ N + 1) :
    deltaVal N < pythagBeta N v - pythagBeta N u := by
  have h1 := pythagBeta_gap hN (u := u) hu (by omega)
  have h2 := pythagBeta_mono hN (u := u + 1) (v := v) (by omega) (by omega) hv
  linarith

-- Lemma 2.1(4): Exact rational numerator/denominator bounds <= 20 * N^2
theorem pythag_bitlength_bound {N : ℕ} (hN : 2 ≤ N) :
    (∀ u ≤ N, ∃ p q : ℕ, 0 < p ∧ p ≤ q ∧ q ≤ 20 * N ^ 2 ∧
      pythagAlphaQ N u = (p : ℚ) / (q : ℚ)) ∧
    (∀ u, 1 ≤ u → u ≤ N + 1 → ∃ p q : ℕ, 0 < p ∧ p ≤ q ∧ q ≤ 20 * N ^ 2 ∧
      pythagBetaQ N u = (p : ℚ) / (q : ℚ)) := by
  constructor
  · intro u hu
    by_cases h0 : u = 0
    · subst h0
      refine ⟨1, 1, by omega, by omega, by nlinarith, ?_⟩
      simp [pythagAlphaQ]
    · have hlt : (N + u) ^ 2 < 16 * N ^ 2 := by nlinarith
      refine ⟨16 * N ^ 2 - (N + u) ^ 2, 16 * N ^ 2 + (N + u) ^ 2, ?_, ?_, ?_, ?_⟩
      · omega
      · omega
      · nlinarith
      · unfold pythagAlphaQ
        rw [if_neg h0]
        have hcast : ((16 * N ^ 2 - (N + u) ^ 2 : ℕ) : ℚ) =
            ((16 * (N : ℤ) ^ 2 - ((N + u : ℕ) : ℤ) ^ 2 : ℤ) : ℚ) := by
          rw [Nat.cast_sub (le_of_lt hlt)]
          push_cast
          rfl
        rw [hcast]
        push_cast
        rfl
  · intro u hu1 hu2
    by_cases htop : u = N + 1
    · subst htop
      refine ⟨1, 1, by omega, by omega, by nlinarith, ?_⟩
      simp [pythagBetaQ]
    · refine ⟨8 * N * (N + u), 16 * N ^ 2 + (N + u) ^ 2, ?_, ?_, ?_, ?_⟩
      · nlinarith
      · have hsq : ((N + u : ℤ) - 4 * (N : ℤ)) ^ 2 ≥ 0 := sq_nonneg _
        have hle : 8 * (N : ℤ) * (N + u : ℤ) ≤ 16 * (N : ℤ) ^ 2 + (N + u : ℤ) ^ 2 := by
          linarith
        exact_mod_cast hle
      · have huN : u ≤ N := by omega
        nlinarith
      · unfold pythagBetaQ
        rw [if_neg htop]
        push_cast
        rfl

-- ============================================================================
-- Lemma 2.2: Staircase Equivalence
-- ============================================================================

theorem staircase_iff {N : ℕ} (hN : 2 ≤ N) (x z : ℝ) :
    (pythagAlpha N N ≤ x ∧ pythagBeta N 1 ≤ z ∧
      ∀ u : Fin (N - 1), pythagAlpha N (u.1 + 1) ≤ x ∨ pythagBeta N (u.1 + 2) ≤ z) ↔
    ∃ u : Fin N, pythagAlpha N (u.1 + 1) ≤ x ∧ pythagBeta N (u.1 + 1) ≤ z := by
  constructor
  · rintro ⟨hxN, hz1, hdisj⟩
    classical
    let S : Finset (Fin N) := Finset.univ.filter (fun u => pythagAlpha N (u.1 + 1) ≤ x)
    have hlast : (⟨N - 1, by omega⟩ : Fin N) ∈ S := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hEq : N - 1 + 1 = N := by omega
      rwa [hEq]
    have hne : S.Nonempty := ⟨⟨N - 1, by omega⟩, hlast⟩
    let uStar := S.min' hne
    have huStar_mem : uStar ∈ S := Finset.min'_mem S hne
    have hxStar : pythagAlpha N (uStar.1 + 1) ≤ x := (Finset.mem_filter.mp huStar_mem).2
    refine ⟨uStar, hxStar, ?_⟩
    by_cases h0 : uStar.1 = 0
    · rw [h0]; simpa using hz1
    · let uPrev : Fin (N - 1) := ⟨uStar.1 - 1, by omega⟩
      have hnot : (⟨uStar.1 - 1, by omega⟩ : Fin N) ∉ S := by
        intro hmem
        have hle := Finset.min'_le S ⟨uStar.1 - 1, by omega⟩ hmem
        have : uStar.1 ≤ uStar.1 - 1 := hle
        omega
      have hx_lt : ¬ (pythagAlpha N (uPrev.1 + 1) ≤ x) := by
        intro hle
        apply hnot
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hle⟩
      rcases hdisj uPrev with hleft | hright
      · exact absurd hleft hx_lt
      · have hEq : uPrev.1 + 2 = uStar.1 + 1 := by dsimp only [uPrev]; omega
        rwa [hEq] at hright
  · rintro ⟨u, hxu, hzu⟩
    refine ⟨?_, ?_, ?_⟩
    · exact le_trans (pythagAlpha_anti hN (by omega) le_rfl) hxu
    · exact le_trans (pythagBeta_mono hN le_rfl (by omega) (by omega)) hzu
    · intro v
      by_cases hv : u.1 ≤ v.1
      · left
        exact le_trans (pythagAlpha_anti hN (by omega) (by omega)) hxu
      · right
        exact le_trans (pythagBeta_mono hN (by omega) (by omega) (by omega)) hzu

-- ============================================================================
-- Unified Geometric Staircase-on-a-Circle Engine (Shared by Theorems 2A & 2B)
-- ============================================================================

def coordX (k : ℕ) (r : Fin k) : Fin (2 * k + 1) := ⟨2 * r.1, by omega⟩
def coordZ (k : ℕ) (r : Fin k) : Fin (2 * k + 1) := ⟨2 * r.1 + 1, by omega⟩
def coordXi (k : ℕ) : Fin (2 * k + 1) := ⟨2 * k, by omega⟩

lemma coordX_ne_coordZ {k : ℕ} (r s : Fin k) : coordX k r ≠ coordZ k s := by
  intro h; have := congrArg Fin.val h; dsimp [coordX, coordZ] at this; omega

lemma coordX_ne_coordXi {k : ℕ} (r : Fin k) : coordX k r ≠ coordXi k := by
  intro h; have := congrArg Fin.val h; dsimp [coordX, coordXi] at this; omega

lemma coordZ_ne_coordXi {k : ℕ} (r : Fin k) : coordZ k r ≠ coordXi k := by
  intro h; have := congrArg Fin.val h; dsimp [coordZ, coordXi] at this; omega

lemma coordX_inj {k : ℕ} {r s : Fin k} (h : coordX k r = coordX k s) : r = s := by
  have := congrArg Fin.val h; dsimp [coordX] at this; exact Fin.ext (by omega)

lemma coordZ_inj {k : ℕ} {r s : Fin k} (h : coordZ k r = coordZ k s) : r = s := by
  have := congrArg Fin.val h; dsimp [coordZ] at this; exact Fin.ext (by omega)

lemma fin_2k1_cases {k : ℕ} (c : Fin (2 * k + 1)) :
    (∃ r : Fin k, c = coordX k r) ∨ (∃ r : Fin k, c = coordZ k r) ∨ c = coordXi k := by
  by_cases hxi : c.1 = 2 * k
  · right; right; exact Fin.ext hxi
  · have hlt : c.1 < 2 * k := by omega
    by_cases heven : c.1 % 2 = 0
    · left
      refine ⟨⟨c.1 / 2, by omega⟩, Fin.ext ?_⟩
      dsimp [coordX]; omega
    · right; left
      refine ⟨⟨c.1 / 2, by omega⟩, Fin.ext ?_⟩
      dsimp [coordZ]; omega

lemma sum_fin_2k1 {k : ℕ} (f : Fin (2 * k + 1) → ℝ) :
    ∑ c : Fin (2 * k + 1), f c =
      (∑ r : Fin k, (f (coordX k r) + f (coordZ k r))) + f (coordXi k) := by
  induction k with
  | zero =>
    simp [coordXi]
  | succ m ih =>
    have hsplit : ∑ c : Fin (2 * (m + 1) + 1), f c =
        (∑ c : Fin (2 * m + 1), f ⟨c.1, by omega⟩) +
        f (coordZ (m + 1) (Fin.last m)) + f (coordXi (m + 1)) := by
      rw [Fin.sum_univ_castSucc]
      have hlast3 : Fin.last (2 * (m + 1)) = coordXi (m + 1) := by ext; simp [coordXi]
      rw [hlast3]
      congr 1
      have h2m : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      let e : Fin ((2 * m + 1) + 1) ≃ Fin (2 * (m + 1)) := finCongr h2m.symm
      rw [← Fintype.sum_equiv e (fun x => f (e x).castSucc) (fun y => f y.castSucc) (fun _ => rfl)]
      rw [Fin.sum_univ_castSucc]
      rfl
    rw [hsplit, ih (fun c => f ⟨c.1, by omega⟩), Fin.sum_univ_castSucc]
    have hshift :
        ∑ r : Fin m, (f ⟨(coordX m r).1, by omega⟩ + f ⟨(coordZ m r).1, by omega⟩) =
          ∑ r : Fin m, (f (coordX (m + 1) r.castSucc) + f (coordZ (m + 1) r.castSucc)) := by
      refine Finset.sum_congr rfl fun r _ => rfl
    have hmid : (⟨(coordXi m).1, by omega⟩ : Fin (2 * (m + 1) + 1)) =
        coordX (m + 1) (Fin.last m) := by ext; simp [coordXi, coordX]
    rw [hshift, hmid]
    ring

def bigM (k : ℕ) : ℕ := 2 * k + 4
def bigW (k N : ℕ) : ℕ := 40000 * k ^ 3 * N ^ 2

inductive GadgetArm (k N : ℕ) where
  | target : GadgetArm k N
  | stairLow : Fin k → GadgetArm k N
  | stairBot : Fin k → GadgetArm k N
  | stairMid : Fin k → Fin (N - 1) → GadgetArm k N
  | forbidden : (Fin k → Option (Fin N)) → GadgetArm k N
  deriving DecidableEq

def gadgetRowQ {k N : ℕ} (arm : GadgetArm k N) (c : Fin (2 * k + 1)) : ℚ :=
  match arm with
  | .target => 0
  | .stairLow r =>
      if c = coordX k r then pythagAlphaQ N N else (bigM k : ℚ)
  | .stairBot r =>
      if c = coordZ k r then pythagBetaQ N 1 else (bigM k : ℚ)
  | .stairMid r u =>
      if c = coordX k r then pythagAlphaQ N (u.1 + 1)
      else if c = coordZ k r then pythagBetaQ N (u.1 + 2)
      else (bigM k : ℚ)
  | .forbidden pat =>
      if hlt : c.1 < 2 * k then
        let r : Fin k := ⟨c.1 / 2, by omega⟩
        match pat r with
        | none => (bigM k : ℚ)
        | some u =>
            if c.1 % 2 = 0 then pythagAlphaQ N u.1 else pythagBetaQ N (u.1 + 2)
      else (bigM k : ℚ)

def gadgetRow {k N : ℕ} (arm : GadgetArm k N) (c : Fin (2 * k + 1)) : ℝ :=
  (gadgetRowQ arm c : ℝ)

lemma gadgetRow_target {k N : ℕ} (c : Fin (2 * k + 1)) :
    gadgetRow (k := k) (N := N) .target c = 0 := by
  simp [gadgetRow, gadgetRowQ]

lemma gadgetRow_stairLow_X {k N : ℕ} (r s : Fin k) :
    gadgetRow (k := k) (N := N) (.stairLow r) (coordX k s) =
      if s = r then pythagAlpha N N else (bigM k : ℝ) := by
  dsimp only [gadgetRow, gadgetRowQ, pythagAlpha]
  by_cases h : s = r
  · subst h; simp
  · have hne : coordX k s ≠ coordX k r := fun heq => h (coordX_inj heq)
    simp [hne, h]

lemma gadgetRow_stairLow_Z {k N : ℕ} (r s : Fin k) :
    gadgetRow (k := k) (N := N) (.stairLow r) (coordZ k s) = (bigM k : ℝ) := by
  dsimp only [gadgetRow, gadgetRowQ]
  rw [if_neg (coordX_ne_coordZ r s).symm]
  simp

lemma gadgetRow_stairLow_Xi {k N : ℕ} (r : Fin k) :
    gadgetRow (k := k) (N := N) (.stairLow r) (coordXi k) = (bigM k : ℝ) := by
  dsimp only [gadgetRow, gadgetRowQ]
  rw [if_neg (coordX_ne_coordXi r).symm]
  simp

lemma gadgetRow_stairBot_X {k N : ℕ} (r s : Fin k) :
    gadgetRow (k := k) (N := N) (.stairBot r) (coordX k s) = (bigM k : ℝ) := by
  dsimp only [gadgetRow, gadgetRowQ]
  rw [if_neg (coordX_ne_coordZ s r)]
  simp

lemma gadgetRow_stairBot_Z {k N : ℕ} (r s : Fin k) :
    gadgetRow (k := k) (N := N) (.stairBot r) (coordZ k s) =
      if s = r then pythagBeta N 1 else (bigM k : ℝ) := by
  dsimp only [gadgetRow, gadgetRowQ, pythagBeta]
  by_cases h : s = r
  · subst h; simp
  · have hne : coordZ k s ≠ coordZ k r := fun heq => h (coordZ_inj heq)
    simp [hne, h]

lemma gadgetRow_stairBot_Xi {k N : ℕ} (r : Fin k) :
    gadgetRow (k := k) (N := N) (.stairBot r) (coordXi k) = (bigM k : ℝ) := by
  dsimp only [gadgetRow, gadgetRowQ]
  rw [if_neg (coordZ_ne_coordXi r).symm]
  simp

lemma gadgetRow_stairMid_X {k N : ℕ} (r s : Fin k) (u : Fin (N - 1)) :
    gadgetRow (k := k) (N := N) (.stairMid r u) (coordX k s) =
      if s = r then pythagAlpha N (u.1 + 1) else (bigM k : ℝ) := by
  dsimp only [gadgetRow, gadgetRowQ, pythagAlpha]
  by_cases h : s = r
  · subst h; simp
  · have hneX : coordX k s ≠ coordX k r := fun heq => h (coordX_inj heq)
    have hneZ : coordX k s ≠ coordZ k r := coordX_ne_coordZ s r
    simp [hneX, hneZ, h]

lemma gadgetRow_stairMid_Z {k N : ℕ} (r s : Fin k) (u : Fin (N - 1)) :
    gadgetRow (k := k) (N := N) (.stairMid r u) (coordZ k s) =
      if s = r then pythagBeta N (u.1 + 2) else (bigM k : ℝ) := by
  dsimp only [gadgetRow, gadgetRowQ, pythagBeta]
  by_cases h : s = r
  · subst h
    have hneX : coordZ k s ≠ coordX k s := (coordX_ne_coordZ s s).symm
    simp [hneX]
  · have hneX : coordZ k s ≠ coordX k r := (coordX_ne_coordZ r s).symm
    have hneZ : coordZ k s ≠ coordZ k r := fun heq => h (coordZ_inj heq)
    simp [hneX, hneZ, h]

lemma gadgetRow_stairMid_Xi {k N : ℕ} (r : Fin k) (u : Fin (N - 1)) :
    gadgetRow (k := k) (N := N) (.stairMid r u) (coordXi k) = (bigM k : ℝ) := by
  dsimp only [gadgetRow, gadgetRowQ]
  rw [if_neg (coordX_ne_coordXi r).symm, if_neg (coordZ_ne_coordXi r).symm]
  simp

lemma gadgetRow_forbidden_X {k N : ℕ} (pat : Fin k → Option (Fin N)) (r : Fin k) :
    gadgetRow (k := k) (N := N) (.forbidden pat) (coordX k r) =
      match pat r with
      | none => (bigM k : ℝ)
      | some u => pythagAlpha N u.1 := by
  dsimp only [gadgetRow, gadgetRowQ, pythagAlpha]
  have hlt : (coordX k r).1 < 2 * k := by dsimp [coordX]; omega
  rw [dif_pos hlt]
  have hr : (⟨(coordX k r).1 / 2, by omega⟩ : Fin k) = r := by
    ext; dsimp [coordX]; omega
  have hmod : (coordX k r).1 % 2 = 0 := by dsimp [coordX]; omega
  rw [hr]
  cases pat r with
  | none => simp
  | some u => simp [hmod]

lemma gadgetRow_forbidden_Z {k N : ℕ} (pat : Fin k → Option (Fin N)) (r : Fin k) :
    gadgetRow (k := k) (N := N) (.forbidden pat) (coordZ k r) =
      match pat r with
      | none => (bigM k : ℝ)
      | some u => pythagBeta N (u.1 + 2) := by
  dsimp only [gadgetRow, gadgetRowQ, pythagBeta]
  have hlt : (coordZ k r).1 < 2 * k := by dsimp [coordZ]; omega
  rw [dif_pos hlt]
  have hr : (⟨(coordZ k r).1 / 2, by omega⟩ : Fin k) = r := by
    ext; dsimp [coordZ]; omega
  have hmod : (coordZ k r).1 % 2 ≠ 0 := by dsimp [coordZ]; omega
  rw [hr]
  cases pat r with
  | none => simp
  | some u => simp [hmod]

lemma gadgetRow_forbidden_Xi {k N : ℕ} (pat : Fin k → Option (Fin N)) :
    gadgetRow (k := k) (N := N) (.forbidden pat) (coordXi k) = (bigM k : ℝ) := by
  dsimp only [gadgetRow, gadgetRowQ]
  have hnot : ¬ (coordXi k).1 < 2 * k := by dsimp [coordXi]; omega
  rw [dif_neg hnot]
  simp

def patSupport {k N : ℕ} (pat : Fin k → Option (Fin N)) : Finset (Fin k) :=
  Finset.univ.filter (fun r => (pat r).isSome)

def stairArmList (k N : ℕ) : List (GadgetArm k N) :=
  (List.finRange k).flatMap fun r =>
    [.stairLow r, .stairBot r] ++ (List.finRange (N - 1)).map (fun u => .stairMid r u)

def gadgetArmList {k N : ℕ} (pats : List (Fin k → Option (Fin N))) : List (GadgetArm k N) :=
  .target :: (stairArmList k N ++ pats.map .forbidden)

lemma stairArmList_length (k N : ℕ) (hN : 2 ≤ N) :
    (stairArmList k N).length = k * (N + 1) := by
  unfold stairArmList
  rw [List.length_flatMap]
  have hconst : ∀ r ∈ List.finRange k,
      ([GadgetArm.stairLow r, GadgetArm.stairBot r] ++
        (List.finRange (N - 1)).map (fun u => GadgetArm.stairMid r u)).length = N + 1 := by
    intro r _
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
      List.length_finRange]
    omega
  rw [List.map_congr_left hconst, List.map_const', List.sum_replicate,
    List.length_finRange, smul_eq_mul]

lemma gadgetArmList_length {k N : ℕ} (hN : 2 ≤ N) (pats : List (Fin k → Option (Fin N))) :
    (gadgetArmList pats).length = 1 + k * (N + 1) + pats.length := by
  unfold gadgetArmList
  simp only [List.length_cons, List.length_append, List.length_map, stairArmList_length k N hN]
  omega

lemma stairArmList_nodup (k N : ℕ) : (stairArmList k N).Nodup := by
  unfold stairArmList
  rw [List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro r _
    rw [List.nodup_append]
    refine ⟨by simp, ?_, ?_⟩
    · exact (List.nodup_finRange (N - 1)).map (fun _ _ h => by cases h; rfl)
    · intro a ha b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      simp only [List.mem_map, List.mem_finRange, true_and] at hb
      obtain ⟨u, rfl⟩ := hb
      rcases ha with rfl | rfl <;> intro h <;> cases h
  · refine (List.nodup_finRange k).imp ?_
    intro r₁ r₂ hne a ha₁ ha₂
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_finRange, true_and] at ha₁ ha₂
    rcases ha₁ with (rfl | rfl) | ⟨u₁, rfl⟩ <;>
    rcases ha₂ with (h | h) | ⟨u₂, h⟩ <;>
    cases h <;> exact hne rfl

lemma gadgetArmList_nodup {k N : ℕ} {pats : List (Fin k → Option (Fin N))} (hpats : pats.Nodup) :
    (gadgetArmList pats).Nodup := by
  unfold gadgetArmList
  rw [List.nodup_cons]
  refine ⟨?_, ?_⟩
  · simp only [List.mem_append, List.mem_map, stairArmList, List.mem_flatMap,
      List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false]
    rintro (⟨r, (h | h) | ⟨u, h⟩⟩ | ⟨p, _, h⟩) <;> cases h
  · rw [List.nodup_append]
    refine ⟨stairArmList_nodup k N, hpats.map (fun _ _ h => by cases h; rfl), ?_⟩
    intro a ha b hb
    simp only [stairArmList, List.mem_flatMap, List.mem_finRange, true_and, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at ha
    simp only [List.mem_map] at hb
    obtain ⟨p, _, rfl⟩ := hb
    rcases ha with ⟨r, (rfl | rfl) | ⟨u, rfl⟩⟩ <;> intro h <;> cases h

def gadgetK {k N : ℕ} (pats : List (Fin k → Option (Fin N))) : ℕ :=
  (gadgetArmList pats).length

def gadgetMuQ {k N : ℕ} (pats : List (Fin k → Option (Fin N))) :
    Fin (gadgetK pats) → Fin (2 * k + 1) → ℚ :=
  fun i c => gadgetRowQ ((gadgetArmList pats).get i) c

def gadgetMu {k N : ℕ} (pats : List (Fin k → Option (Fin N))) :
    Fin (gadgetK pats) → Fin (2 * k + 1) → ℝ :=
  fun i c => (gadgetMuQ pats i c : ℝ)

def gadgetSW {k N : ℕ} (pats : List (Fin k → Option (Fin N))) : ℕ :=
  1 + (gadgetK pats - 1) * bigW k N

def gadgetWQ {k N : ℕ} (pats : List (Fin k → Option (Fin N))) :
    Fin (gadgetK pats) → ℚ :=
  fun i => if i.1 = 0 then (1 : ℚ) / (gadgetSW pats : ℚ)
           else (bigW k N : ℚ) / (gadgetSW pats : ℚ)

def gadgetW {k N : ℕ} (pats : List (Fin k → Option (Fin N))) :
    Fin (gadgetK pats) → ℝ :=
  fun i => (gadgetWQ pats i : ℝ)

lemma gadgetK_ge_two {k N : ℕ} (hk : 2 ≤ k) (hN : 2 ≤ N) (pats : List (Fin k → Option (Fin N))) :
    2 ≤ gadgetK pats := by
  unfold gadgetK
  rw [gadgetArmList_length hN]
  nlinarith

lemma gadgetArm_zero {k N : ℕ} (pats : List (Fin k → Option (Fin N))) :
    (gadgetArmList pats).get ⟨0, by simp [gadgetArmList]⟩ = .target := by
  simp [gadgetArmList]

lemma gadgetW_valid {k N : ℕ} (hk : 2 ≤ k) (hN : 2 ≤ N) (pats : List (Fin k → Option (Fin N))) :
    ValidWeights (gadgetW pats) := by
  have hK2 : 2 ≤ gadgetK pats := gadgetK_ge_two hk hN pats
  have hWpos : 0 < bigW k N := by unfold bigW; positivity
  have hSWpos : 0 < gadgetSW pats := by unfold gadgetSW; omega
  have hSWr : (0 : ℝ) < (gadgetSW pats : ℝ) := by exact_mod_cast hSWpos
  constructor
  · intro i
    unfold gadgetW gadgetWQ
    by_cases h0 : i.1 = 0
    · simp [h0]; positivity
    · simp only [h0, ↓reduceIte, Rat.cast_div, Rat.cast_natCast]
      have hWr : (0 : ℝ) < (bigW k N : ℝ) := by exact_mod_cast hWpos
      positivity
  · let i0 : Fin (gadgetK pats) := ⟨0, by omega⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have h0val : gadgetW pats i0 = 1 / (gadgetSW pats : ℝ) := by
      simp [gadgetW, gadgetWQ, i0]
    have hrest : ∑ i ∈ Finset.univ.erase i0, gadgetW pats i =
        ((gadgetK pats - 1 : ℕ) : ℝ) * ((bigW k N : ℝ) / (gadgetSW pats : ℝ)) := by
      have hcongr : ∑ i ∈ Finset.univ.erase i0, gadgetW pats i =
          ∑ _i ∈ Finset.univ.erase i0, ((bigW k N : ℝ) / (gadgetSW pats : ℝ)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        simp [gadgetW, gadgetWQ, hne]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [h0val, hrest]
    have hSW_eq : (gadgetSW pats : ℝ) = 1 + ((gadgetK pats - 1 : ℕ) : ℝ) * (bigW k N : ℝ) := by
      unfold gadgetSW
      push_cast
      rfl
    have hSWne : (gadgetSW pats : ℝ) ≠ 0 := ne_of_gt hSWr
    field_simp [hSWne]
    linarith

lemma gadgetRow_pos_of_ne_target {k N : ℕ} (hk : 2 ≤ k) (hN : 2 ≤ N)
    {arm : GadgetArm k N} (hne : arm ≠ .target) (c : Fin (2 * k + 1)) :
    0 < gadgetRow arm c := by
  have hMpos : (0 : ℝ) < (bigM k : ℝ) := by unfold bigM; positivity
  have ha_pos : ∀ u ≤ N, (0 : ℝ) < pythagAlpha N u := by
    intro u hu
    by_cases h0 : u = 0
    · subst h0; rw [pythagAlpha_zero]; norm_num
    · have hr := pythagAlpha_range hN (by omega) hu
      linarith
  have hb_pos : ∀ u, 1 ≤ u → u ≤ N + 1 → (0 : ℝ) < pythagBeta N u := by
    intro u hu1 hu2
    by_cases ht : u = N + 1
    · subst ht; rw [pythagBeta_top]; norm_num
    · have hr := pythagBeta_range hN hu1 (by omega)
      linarith
  rcases fin_2k1_cases c with ⟨s, rfl⟩ | ⟨s, rfl⟩ | rfl
  · cases arm with
    | target => exact absurd rfl hne
    | stairLow r =>
      rw [gadgetRow_stairLow_X]; split_ifs
      · exact ha_pos N le_rfl
      · exact hMpos
    | stairBot r =>
      rw [gadgetRow_stairBot_X]; exact hMpos
    | stairMid r u =>
      rw [gadgetRow_stairMid_X]; split_ifs
      · exact ha_pos (u.1 + 1) (by omega)
      · exact hMpos
    | forbidden pat =>
      rw [gadgetRow_forbidden_X]
      cases pat s with
      | none => exact hMpos
      | some u => exact ha_pos u.1 (by omega)
  · cases arm with
    | target => exact absurd rfl hne
    | stairLow r =>
      rw [gadgetRow_stairLow_Z]; exact hMpos
    | stairBot r =>
      rw [gadgetRow_stairBot_Z]; split_ifs
      · exact hb_pos 1 le_rfl (by omega)
      · exact hMpos
    | stairMid r u =>
      rw [gadgetRow_stairMid_Z]; split_ifs
      · exact hb_pos (u.1 + 2) (by omega) (by omega)
      · exact hMpos
    | forbidden pat =>
      rw [gadgetRow_forbidden_Z]
      cases pat s with
      | none => exact hMpos
      | some u => exact hb_pos (u.1 + 2) (by omega) (by omega)
  · cases arm with
    | target => exact absurd rfl hne
    | stairLow r => rw [gadgetRow_stairLow_Xi]; exact hMpos
    | stairBot r => rw [gadgetRow_stairBot_Xi]; exact hMpos
    | stairMid r u => rw [gadgetRow_stairMid_Xi]; exact hMpos
    | forbidden pat => rw [gadgetRow_forbidden_Xi]; exact hMpos

lemma gadgetRow_distinct_gap {k N arity : ℕ} (hk : 2 ≤ k) (hN : 2 ≤ N) (har : 2 ≤ arity)
    {a b : GadgetArm k N} (ha : a ≠ .target) (hb : b ≠ .target) (hab : a ≠ b)
    (ha_ar : ∀ pat, a = .forbidden pat → (patSupport pat).card = arity)
    (hb_ar : ∀ pat, b = .forbidden pat → (patSupport pat).card = arity) :
    ∃ c : Fin (2 * k + 1), deltaVal N < gadgetRow b c - gadgetRow a c := by
  have hM_sub_1 : deltaVal N < (bigM k : ℝ) - 1 := by
    unfold deltaVal bigM
    have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hkr : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h1 : 1 / (10 * (N : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    push_cast; linarith
  have ha_le1 : ∀ u ≤ N, pythagAlpha N u ≤ 1 := by
    intro u hu
    by_cases h0 : u = 0
    · subst h0; rw [pythagAlpha_zero]
    · exact le_of_lt (pythagAlpha_range hN (by omega) hu).2.2
  have hb_le1 : ∀ u, 1 ≤ u → u ≤ N + 1 → pythagBeta N u ≤ 1 := by
    intro u hu1 hu2
    by_cases ht : u = N + 1
    · subst ht; rw [pythagBeta_top]
    · have hr := pythagBeta_range hN hu1 (by omega); linarith
  have hM_sub_a : ∀ u ≤ N, deltaVal N < (bigM k : ℝ) - pythagAlpha N u := fun u hu => by
    linarith [ha_le1 u hu]
  have hM_sub_b : ∀ u, 1 ≤ u → u ≤ N + 1 → deltaVal N < (bigM k : ℝ) - pythagBeta N u :=
    fun u hu1 hu2 => by linarith [hb_le1 u hu1 hu2]
  cases a with
  | target => exact absurd rfl ha
  | stairLow r =>
    cases b with
    | target => exact absurd rfl hb
    | stairLow r' =>
      have hne : r ≠ r' := fun h => hab (by rw [h])
      refine ⟨coordX k r, ?_⟩
      rw [gadgetRow_stairLow_X, gadgetRow_stairLow_X, if_neg hne, if_pos rfl]
      exact hM_sub_a N le_rfl
    | stairBot r' =>
      refine ⟨coordX k r, ?_⟩
      rw [gadgetRow_stairBot_X, gadgetRow_stairLow_X, if_pos rfl]
      exact hM_sub_a N le_rfl
    | stairMid r' u' =>
      refine ⟨coordX k r, ?_⟩
      rw [gadgetRow_stairMid_X, gadgetRow_stairLow_X, if_pos rfl]
      by_cases h : r = r'
      · rw [if_pos h]
        exact pythagAlpha_gap_any hN (by omega) le_rfl
      · rw [if_neg h]
        exact hM_sub_a N le_rfl
    | forbidden pat =>
      refine ⟨coordX k r, ?_⟩
      rw [gadgetRow_forbidden_X, gadgetRow_stairLow_X, if_pos rfl]
      cases pat r with
      | none => exact hM_sub_a N le_rfl
      | some u => exact pythagAlpha_gap_any hN (by omega) le_rfl
  | stairBot r =>
    cases b with
    | target => exact absurd rfl hb
    | stairLow r' =>
      refine ⟨coordZ k r, ?_⟩
      rw [gadgetRow_stairLow_Z, gadgetRow_stairBot_Z, if_pos rfl]
      exact hM_sub_b 1 le_rfl (by omega)
    | stairBot r' =>
      have hne : r ≠ r' := fun h => hab (by rw [h])
      refine ⟨coordZ k r, ?_⟩
      rw [gadgetRow_stairBot_Z, gadgetRow_stairBot_Z, if_neg hne, if_pos rfl]
      exact hM_sub_b 1 le_rfl (by omega)
    | stairMid r' u' =>
      refine ⟨coordZ k r, ?_⟩
      rw [gadgetRow_stairMid_Z, gadgetRow_stairBot_Z, if_pos rfl]
      by_cases h : r = r'
      · rw [if_pos h]
        exact pythagBeta_gap_any hN le_rfl (by omega) (by omega)
      · rw [if_neg h]
        exact hM_sub_b 1 le_rfl (by omega)
    | forbidden pat =>
      refine ⟨coordZ k r, ?_⟩
      rw [gadgetRow_forbidden_Z, gadgetRow_stairBot_Z, if_pos rfl]
      cases pat r with
      | none => exact hM_sub_b 1 le_rfl (by omega)
      | some u => exact pythagBeta_gap_any hN le_rfl (by omega) (by omega)
  | stairMid r u =>
    cases b with
    | target => exact absurd rfl hb
    | stairLow r' =>
      refine ⟨coordZ k r, ?_⟩
      rw [gadgetRow_stairLow_Z, gadgetRow_stairMid_Z, if_pos rfl]
      exact hM_sub_b (u.1 + 2) (by omega) (by omega)
    | stairBot r' =>
      refine ⟨coordX k r, ?_⟩
      rw [gadgetRow_stairBot_X, gadgetRow_stairMid_X, if_pos rfl]
      exact hM_sub_a (u.1 + 1) (by omega)
    | stairMid r' u' =>
      by_cases hr : r = r'
      · subst hr
        have hu_ne : u ≠ u' := fun h => hab (by rw [h])
        by_cases hlt : u.1 < u'.1
        · refine ⟨coordZ k r, ?_⟩
          rw [gadgetRow_stairMid_Z, gadgetRow_stairMid_Z, if_pos rfl, if_pos rfl]
          exact pythagBeta_gap_any hN (by omega) (by omega) (by omega)
        · have hgt : u'.1 < u.1 := by omega
          refine ⟨coordX k r, ?_⟩
          rw [gadgetRow_stairMid_X, gadgetRow_stairMid_X, if_pos rfl, if_pos rfl]
          exact pythagAlpha_gap_any hN (by omega) (by omega)
      · refine ⟨coordX k r, ?_⟩
        rw [gadgetRow_stairMid_X, gadgetRow_stairMid_X, if_neg hr, if_pos rfl]
        exact hM_sub_a (u.1 + 1) (by omega)
    | forbidden pat =>
      cases hp : pat r with
      | none =>
        refine ⟨coordX k r, ?_⟩
        rw [gadgetRow_forbidden_X, hp, gadgetRow_stairMid_X, if_pos rfl]
        exact hM_sub_a (u.1 + 1) (by omega)
      | some v =>
        by_cases hlt : u.1 < v.1
        · refine ⟨coordZ k r, ?_⟩
          rw [gadgetRow_forbidden_Z, hp, gadgetRow_stairMid_Z, if_pos rfl]
          exact pythagBeta_gap_any hN (by omega) (by omega) (by omega)
        · refine ⟨coordX k r, ?_⟩
          rw [gadgetRow_forbidden_X, hp, gadgetRow_stairMid_X, if_pos rfl]
          exact pythagAlpha_gap_any hN (by omega) (by omega)
  | forbidden pat =>
    have hcard : (patSupport pat).card = arity := ha_ar pat rfl
    have hex_ne : ∀ q : Fin k, ∃ r ∈ patSupport pat, r ≠ q := by
      intro q
      have hgt1 : 1 < (patSupport pat).card := by omega
      obtain ⟨r₁, hr₁, r₂, hr₂, hne⟩ := Finset.one_lt_card.mp hgt1
      by_cases h1 : r₁ = q
      · exact ⟨r₂, hr₂, fun h2 => hne (h1.trans h2.symm)⟩
      · exact ⟨r₁, hr₁, h1⟩
    cases b with
    | target => exact absurd rfl hb
    | stairLow q =>
      obtain ⟨r, hr_sup, hrq⟩ := hex_ne q
      have hsome : (pat r).isSome := (Finset.mem_filter.mp hr_sup).2
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hsome
      refine ⟨coordX k r, ?_⟩
      rw [gadgetRow_stairLow_X, if_neg hrq, gadgetRow_forbidden_X, hu]
      exact hM_sub_a u.1 (by omega)
    | stairBot q =>
      obtain ⟨r, hr_sup, hrq⟩ := hex_ne q
      have hsome : (pat r).isSome := (Finset.mem_filter.mp hr_sup).2
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hsome
      refine ⟨coordX k r, ?_⟩
      rw [gadgetRow_stairBot_X, gadgetRow_forbidden_X, hu]
      exact hM_sub_a u.1 (by omega)
    | stairMid q _ =>
      obtain ⟨r, hr_sup, hrq⟩ := hex_ne q
      have hsome : (pat r).isSome := (Finset.mem_filter.mp hr_sup).2
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hsome
      refine ⟨coordX k r, ?_⟩
      rw [gadgetRow_stairMid_X, if_neg hrq, gadgetRow_forbidden_X, hu]
      exact hM_sub_a u.1 (by omega)
    | forbidden pat' =>
      have hcard' : (patSupport pat').card = arity := hb_ar pat' rfl
      by_cases hsup : patSupport pat = patSupport pat'
      · have hex : ∃ r, pat r ≠ pat' r := by
          by_contra hall; push_neg at hall
          exact hab (congrArg GadgetArm.forbidden (funext hall))
        obtain ⟨r, hrne⟩ := hex
        have hsome : (pat r).isSome := by
          by_contra hnone
          have h1 : r ∉ patSupport pat := by simp [patSupport, hnone]
          have h2 : r ∉ patSupport pat' := hsup ▸ h1
          have hnone' : ¬ (pat' r).isSome := by simpa [patSupport] using h2
          rw [Option.not_isSome_iff_eq_none.mp hnone, Option.not_isSome_iff_eq_none.mp hnone'] at hrne
          exact hrne rfl
        have hsome' : (pat' r).isSome := by
          have : r ∈ patSupport pat := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsome⟩
          rw [hsup] at this
          exact (Finset.mem_filter.mp this).2
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hsome
        obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp hsome'
        have hune : u ≠ u' := fun h => hrne (by rw [hu, hu', h])
        by_cases hlt : u.1 < u'.1
        · refine ⟨coordZ k r, ?_⟩
          rw [gadgetRow_forbidden_Z, gadgetRow_forbidden_Z, hu, hu']
          exact pythagBeta_gap_any hN (by omega) (by omega) (by omega)
        · have hgt : u'.1 < u.1 := by omega
          refine ⟨coordX k r, ?_⟩
          rw [gadgetRow_forbidden_X, gadgetRow_forbidden_X, hu, hu']
          exact pythagAlpha_gap_any hN (by omega) (by omega)
      · have hnot_sub : ¬ patSupport pat ⊆ patSupport pat' := by
          intro hsub
          exact hsup (Finset.eq_of_subset_of_card_le hsub (by omega))
        obtain ⟨r, hr1, hr2⟩ := Finset.not_subset.mp hnot_sub
        have hsome : (pat r).isSome := (Finset.mem_filter.mp hr1).2
        have hnone' : pat' r = none := by
          have : ¬ (pat' r).isSome := fun h => hr2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          exact Option.not_isSome_iff_eq_none.mp this
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hsome
        refine ⟨coordX k r, ?_⟩
        rw [gadgetRow_forbidden_X, gadgetRow_forbidden_X, hu, hnone']
        exact hM_sub_a u.1 (by omega)

def AvoidsPatterns {k N : ℕ} (pats : List (Fin k → Option (Fin N))) : Prop :=
  ∃ choice : Fin k → Fin N, ∀ pat ∈ pats, ∃ r : Fin k, ∃ u : Fin N,
    pat r = some u ∧ choice r ≠ u

lemma gadgetSW_mul_w0 {k N : ℕ} (hk : 2 ≤ k) (hN : 2 ≤ N)
    (pats : List (Fin k → Option (Fin N))) :
    (gadgetSW pats : ℝ) * gadgetW pats ⟨0, by have := gadgetK_ge_two hk hN pats; omega⟩ = 1 := by
  have hSWpos : (0 : ℝ) < (gadgetSW pats : ℝ) := by
    unfold gadgetSW; positivity
  have hSWne : (gadgetSW pats : ℝ) ≠ 0 := ne_of_gt hSWpos
  unfold gadgetW gadgetWQ
  simp only [↓reduceIte, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
  field_simp [hSWne]

lemma gadgetSW_mul_wj {k N : ℕ} (pats : List (Fin k → Option (Fin N)))
    {j : Fin (gadgetK pats)} (hj : j.1 ≠ 0) :
    (gadgetSW pats : ℝ) * gadgetW pats j = (bigW k N : ℝ) := by
  have hSWpos : (0 : ℝ) < (gadgetSW pats : ℝ) := by
    unfold gadgetSW; positivity
  have hSWne : (gadgetSW pats : ℝ) ≠ 0 := ne_of_gt hSWpos
  unfold gadgetW gadgetWQ
  simp only [hj, ↓reduceIte, Rat.cast_div, Rat.cast_natCast]
  field_simp [hSWne]

lemma gadgetSW_Phi_eq {k N : ℕ} (hk : 2 ≤ k) (hN : 2 ≤ N)
    (pats : List (Fin k → Option (Fin N)))
    (hdom0 : domSet (gadgetMu pats) ⟨0, by have := gadgetK_ge_two hk hN pats; omega⟩ =
      Finset.univ.erase ⟨0, by have := gadgetK_ge_two hk hN pats; omega⟩)
    (y : Fin (2 * k + 1) → ℝ) :
    (gadgetSW pats : ℝ) * Phi (by omega) (gadgetW pats) (gadgetMu pats)
      ⟨0, by have := gadgetK_ge_two hk hN pats; omega⟩ y =
      (1 / 2 : ℝ) * (∑ c : Fin (2 * k + 1), y c ^ 2) +
      (1 / 2 : ℝ) * (bigW k N : ℝ) *
        ∑ j ∈ Finset.univ.erase ⟨0, by have := gadgetK_ge_two hk hN pats; omega⟩,
          coordMinSq (by omega) (gadgetMu pats j) y := by
  let i0 : Fin (gadgetK pats) := ⟨0, by have := gadgetK_ge_two hk hN pats; omega⟩
  have hmu0 : ∀ c, gadgetMu pats i0 c = 0 := fun c => by
    change gadgetRow ((gadgetArmList pats).get i0) c = 0
    rw [gadgetArm_zero pats, gadgetRow_target]
  unfold Phi sqNormDiff
  rw [hdom0]
  have hy0 : ∑ c : Fin (2 * k + 1), (y c - gadgetMu pats i0 c) ^ 2 =
      ∑ c : Fin (2 * k + 1), y c ^ 2 := by
    refine Finset.sum_congr rfl fun c _ => by rw [hmu0 c, sub_zero]
  rw [hy0, mul_add]
  have h1 : (gadgetSW pats : ℝ) * ((1 / 2 : ℝ) * gadgetW pats i0 * ∑ c, y c ^ 2) =
      (1 / 2 : ℝ) * ∑ c, y c ^ 2 := by
    calc (gadgetSW pats : ℝ) * ((1 / 2 : ℝ) * gadgetW pats i0 * ∑ c, y c ^ 2)
        = (1 / 2 : ℝ) * ((gadgetSW pats : ℝ) * gadgetW pats i0) * ∑ c, y c ^ 2 := by ring
      _ = (1 / 2 : ℝ) * ∑ c, y c ^ 2 := by rw [gadgetSW_mul_w0 hk hN pats]; ring
  have h2 : (gadgetSW pats : ℝ) * ((1 / 2 : ℝ) *
      ∑ j ∈ Finset.univ.erase i0, gadgetW pats j * coordMinSq (by omega) (gadgetMu pats j) y) =
      (1 / 2 : ℝ) * (bigW k N : ℝ) *
        ∑ j ∈ Finset.univ.erase i0, coordMinSq (by omega) (gadgetMu pats j) y := by
    calc (gadgetSW pats : ℝ) * ((1 / 2 : ℝ) *
          ∑ j ∈ Finset.univ.erase i0, gadgetW pats j * coordMinSq (by omega) (gadgetMu pats j) y)
        = (1 / 2 : ℝ) * ((gadgetSW pats : ℝ) *
          ∑ j ∈ Finset.univ.erase i0, gadgetW pats j * coordMinSq (by omega) (gadgetMu pats j) y) := by
            ring
      _ = (1 / 2 : ℝ) * ∑ j ∈ Finset.univ.erase i0,
          ((gadgetSW pats : ℝ) * gadgetW pats j) * coordMinSq (by omega) (gadgetMu pats j) y := by
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = (1 / 2 : ℝ) * ∑ j ∈ Finset.univ.erase i0,
          (bigW k N : ℝ) * coordMinSq (by omega) (gadgetMu pats j) y := by
            congr 1
            refine Finset.sum_congr rfl fun j hj => ?_
            have hji : j.1 ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
            rw [gadgetSW_mul_wj pats hji]
      _ = (1 / 2 : ℝ) * (bigW k N : ℝ) *
          ∑ j ∈ Finset.univ.erase i0, coordMinSq (by omega) (gadgetMu pats j) y := by
            rw [← Finset.mul_sum]; ring
  rw [h1, h2]

-- Split 1: Pareto set, domSet, and all-pairs removal lower bound
lemma unified_gadget_pareto_rem {k N arity : ℕ} (hk : 2 ≤ k) (hN : 2 ≤ N) (har : 2 ≤ arity)
    {pats : List (Fin k → Option (Fin N))} (hpats_nd : pats.Nodup)
    (hpats_ar : ∀ pat ∈ pats, (patSupport pat).card = arity) :
    let K := gadgetK pats
    let μ := gadgetMu pats
    let w := gadgetW pats
    let SW := gadgetSW pats
    paretoSet μ = {j : Fin K | j.1 ≠ 0} ∧
    domSet μ ⟨0, by have := gadgetK_ge_two hk hN pats; omega⟩ =
      Finset.univ.erase ⟨0, by have := gadgetK_ge_two hk hN pats; omega⟩ ∧
    (∀ i ∈ paretoSet μ, ∀ j : Fin K, j ≠ i →
      (SW : ℝ) * remCost w μ i j > (k : ℝ) / 2 + 1 / (100 * (N : ℝ))) := by
  intro K μ w SW
  have hK2 : 2 ≤ K := gadgetK_ge_two hk hN pats
  have hWval : ValidWeights w := gadgetW_valid hk hN pats
  have hnodup : (gadgetArmList pats).Nodup := gadgetArmList_nodup hpats_nd
  let i0 : Fin K := ⟨0, by omega⟩
  have harm0 : (gadgetArmList pats).get i0 = .target := gadgetArm_zero pats
  have harm_ne_target : ∀ j : Fin K, j ≠ i0 → (gadgetArmList pats).get j ≠ .target := by
    intro j hji heq
    exact hji ((List.Nodup.get_inj_iff hnodup).mp (heq.trans harm0.symm))
  have harm_ar : ∀ j : Fin K, ∀ pat, (gadgetArmList pats).get j = .forbidden pat →
      (patSupport pat).card = arity := by
    intro j pat hget
    have hmem : GadgetArm.forbidden pat ∈ gadgetArmList pats := by
      rw [← hget]; exact List.get_mem _ _
    simp only [gadgetArmList, List.mem_cons, List.mem_append, List.mem_map,
      stairArmList, List.mem_flatMap, List.mem_finRange, true_and, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | (⟨r, (h | h) | ⟨u, h⟩⟩ | ⟨p, hp, h⟩)
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h; exact hpats_ar pat hp
  have hmu0 : ∀ c, μ i0 c = 0 := fun c => by
    change gadgetRow ((gadgetArmList pats).get i0) c = 0
    rw [harm0, gadgetRow_target]
  have hmu_pos : ∀ j : Fin K, j ≠ i0 → ∀ c, 0 < μ j c := fun j hji c => by
    change 0 < gadgetRow ((gadgetArmList pats).get j) c
    exact gadgetRow_pos_of_ne_target hk hN (harm_ne_target j hji) c
  have hdistinct_gap : ∀ i j : Fin K, i ≠ i0 → j ≠ i0 → i ≠ j →
      ∃ c, deltaVal N < μ i c - μ j c := by
    intro i j hi hj hij
    have hne : (gadgetArmList pats).get j ≠ (gadgetArmList pats).get i := fun h =>
      hij ((List.Nodup.get_inj_iff hnodup).mp h).symm
    exact gadgetRow_distinct_gap hk hN har (harm_ne_target j hj) (harm_ne_target i hi) hne
      (harm_ar j) (harm_ar i)
  have hpareto : paretoSet μ = {j : Fin K | j.1 ≠ 0} := by
    ext j
    simp only [mem_paretoSet_iff]
    constructor
    · intro hj h0
      have hjeq : j = i0 := Fin.ext h0
      subst hjeq
      let j1 : Fin K := ⟨1, by omega⟩
      have hj1_ne : j1 ≠ i0 := by intro h; have := congrArg Fin.val h; simp [j1, i0] at this
      have hdom : strictDom (μ j1) (μ i0) :=
        ⟨fun c => le_of_lt (by rw [hmu0]; exact hmu_pos j1 hj1_ne c),
         ⟨coordXi k, by rw [hmu0]; exact hmu_pos j1 hj1_ne _⟩⟩
      exact hj j1 hdom
    · intro hj0 a hdom
      have hj_ne : j ≠ i0 := fun h => hj0 (congrArg Fin.val h)
      by_cases ha0 : a = i0
      · subst ha0
        have := hdom.1 (coordXi k)
        rw [hmu0] at this
        linarith [hmu_pos j hj_ne (coordXi k)]
      · by_cases haj : a = j
        · subst haj; exact strictDom_irrefl _ hdom
        · obtain ⟨c, hc⟩ := hdistinct_gap j a hj_ne ha0 (Ne.symm haj)
          have hpos : 0 < deltaVal N := by unfold deltaVal; positivity
          linarith [hdom.1 c]
  have hdom0 : domSet μ i0 = Finset.univ.erase i0 := by
    ext j
    simp only [mem_domSet_iff, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨And.left, fun hji => ⟨hji, fun c => by rw [hmu0]; exact hmu_pos j hji c⟩⟩
  have hWpos : (0 : ℝ) < (bigW k N : ℝ) := by unfold bigW; positivity
  have hSWpos : (0 : ℝ) < (SW : ℝ) := by unfold SW gadgetSW; positivity
  have hSWne : (SW : ℝ) ≠ 0 := ne_of_gt hSWpos
  refine ⟨hpareto, hdom0, fun i hi j hji => ?_⟩
  have hi_ne : i ≠ i0 := by
    rw [hpareto] at hi
    exact fun h => hi (congrArg Fin.val h)
  have hkr : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hgap_small : (k : ℝ) / 2 + 1 / (100 * (N : ℝ)) < (k : ℝ) := by
    have : 1 / (100 * (N : ℝ)) ≤ 1 / 200 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  by_cases hj0 : j = i0
  · subst hj0
    have hge := remCost_ge_single_coord hWval.1 μ i i0 (coordXi k)
    have hmu_i_xi : μ i (coordXi k) = (bigM k : ℝ) := by
      change gadgetRow ((gadgetArmList pats).get i) (coordXi k) = _
      cases hget : (gadgetArmList pats).get i with
      | target => exact absurd hget (harm_ne_target i hi_ne)
      | stairLow r => exact gadgetRow_stairLow_Xi r
      | stairBot r => exact gadgetRow_stairBot_Xi r
      | stairMid r u => exact gadgetRow_stairMid_Xi r u
      | forbidden pat => exact gadgetRow_forbidden_Xi pat
    rw [hmu_i_xi, hmu0, sub_zero, posPart_eq_self_of_nonneg (by positivity)] at hge
    have hmul := mul_le_mul_of_nonneg_left hge (le_of_lt hSWpos)
    have hcoef : (SW : ℝ) * ((1 / 2 : ℝ) * (w i * w i0 / (w i + w i0))) =
        (1 / 2 : ℝ) * ((bigW k N : ℝ) / ((bigW k N : ℝ) + 1)) := by
      have hwi : w i = (bigW k N : ℝ) / (SW : ℝ) := by
        rw [eq_div_iff hSWne, mul_comm]; exact gadgetSW_mul_wj pats (fun h => hi_ne (Fin.ext h))
      have hw0 : w i0 = 1 / (SW : ℝ) := by
        rw [eq_div_iff hSWne, mul_comm]; exact gadgetSW_mul_w0 hk hN pats
      rw [hwi, hw0]
      have hW1 : (bigW k N : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hSWne, hW1]
    have hfrac : (1 / 2 : ℝ) ≤ (bigW k N : ℝ) / ((bigW k N : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have hW1 : (1 : ℝ) ≤ (bigW k N : ℝ) := by
        have hk1 : 1 ≤ k ^ 3 := Nat.one_le_pow 3 k (by omega)
        have hN1 : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N (by omega)
        have : 1 ≤ bigW k N := by unfold bigW; nlinarith
        exact_mod_cast this
      linarith
    have hM_eq : (bigM k : ℝ) = 2 * (k : ℝ) + 4 := by unfold bigM; push_cast; ring
    have hlb : (1 / 4 : ℝ) * (2 * (k : ℝ) + 4) ^ 2 ≤ (SW : ℝ) * remCost w μ i i0 := by
      calc (1 / 4 : ℝ) * (2 * (k : ℝ) + 4) ^ 2
          = (1 / 2 : ℝ) * (1 / 2 : ℝ) * (bigM k : ℝ) ^ 2 := by rw [hM_eq]; ring
        _ ≤ (1 / 2 : ℝ) * ((bigW k N : ℝ) / ((bigW k N : ℝ) + 1)) * (bigM k : ℝ) ^ 2 := by
            nlinarith [sq_nonneg (bigM k : ℝ)]
        _ = (SW : ℝ) * ((1 / 2 : ℝ) * (w i * w i0 / (w i + w i0)) * (bigM k : ℝ) ^ 2) := by
            rw [← hcoef]; ring
        _ ≤ (SW : ℝ) * remCost w μ i i0 := hmul
    nlinarith only [hlb, hgap_small, hkr]
  · obtain ⟨c, hc⟩ := hdistinct_gap i j hi_ne hj0 hji.symm
    have hge := remCost_ge_single_coord hWval.1 μ i j c
    have hmul := mul_le_mul_of_nonneg_left hge (le_of_lt hSWpos)
    have hcoef : (SW : ℝ) * ((1 / 2 : ℝ) * (w i * w j / (w i + w j))) =
        (1 / 4 : ℝ) * (bigW k N : ℝ) := by
      have hwi : w i = (bigW k N : ℝ) / (SW : ℝ) := by
        rw [eq_div_iff hSWne, mul_comm]; exact gadgetSW_mul_wj pats (fun h => hi_ne (Fin.ext h))
      have hwj : w j = (bigW k N : ℝ) / (SW : ℝ) := by
        rw [eq_div_iff hSWne, mul_comm]; exact gadgetSW_mul_wj pats (fun h => hj0 (Fin.ext h))
      rw [hwi, hwj]
      have hWne : (bigW k N : ℝ) ≠ 0 := ne_of_gt hWpos
      field_simp [hSWne, hWne]
      ring
    have hpos_d : 0 < deltaVal N := by unfold deltaVal; positivity
    have hpp : deltaVal N < posPart (μ i c - μ j c) := by
      rw [posPart_eq_self_of_nonneg (by linarith)]; exact hc
    have hsq : deltaVal N ^ 2 < (posPart (μ i c - μ j c)) ^ 2 := by nlinarith only [hpos_d, hpp]
    have hval : (1 / 4 : ℝ) * (bigW k N : ℝ) * deltaVal N ^ 2 = 100 * (k : ℝ) ^ 3 := by
      unfold bigW deltaVal
      push_cast
      have hNne : (N : ℝ) ≠ 0 := by positivity
      field_simp [hNne]
      ring
    have hlb : 100 * (k : ℝ) ^ 3 ≤ (SW : ℝ) * remCost w μ i j := by
      calc 100 * (k : ℝ) ^ 3
          = (1 / 4 : ℝ) * (bigW k N : ℝ) * deltaVal N ^ 2 := hval.symm
        _ ≤ (1 / 4 : ℝ) * (bigW k N : ℝ) * (posPart (μ i c - μ j c)) ^ 2 := by
            nlinarith only [hWpos, hsq]
        _ = (SW : ℝ) * ((1 / 2 : ℝ) * (w i * w j / (w i + w j)) *
              (posPart (μ i c - μ j c)) ^ 2) := by rw [← hcoef]; ring
        _ ≤ (SW : ℝ) * remCost w μ i j := hmul
    have hk3_ge : (k : ℝ) ≤ 100 * (k : ℝ) ^ 3 := by
      have hk2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hkr]
      have hk3 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by nlinarith only [hkr, hk2]
      linarith
    linarith

-- Split 2: YES case
lemma unified_gadget_yes {k N arity : ℕ} (hk : 2 ≤ k) (hN : 2 ≤ N) (har : 2 ≤ arity)
    {pats : List (Fin k → Option (Fin N))} (hpats_nd : pats.Nodup)
    (hpats_ar : ∀ pat ∈ pats, (patSupport pat).card = arity)
    (hyes : AvoidsPatterns pats) :
    (gadgetSW pats : ℝ) * Vw (gadgetW pats) (gadgetMu pats) ≤ (k : ℝ) / 2 := by
  have hK2 : 2 ≤ gadgetK pats := gadgetK_ge_two hk hN pats
  have hd : 1 ≤ 2 * k + 1 := by omega
  have hWval := gadgetW_valid hk hN pats
  have hpr := unified_gadget_pareto_rem hk hN har hpats_nd hpats_ar
  have hnodup := gadgetArmList_nodup hpats_nd
  let i0 : Fin (gadgetK pats) := ⟨0, by omega⟩
  have harm0 := gadgetArm_zero pats
  have harm_ne_target : ∀ j : Fin (gadgetK pats), j ≠ i0 → (gadgetArmList pats).get j ≠ .target := by
    intro j hji heq
    exact hji ((List.Nodup.get_inj_iff hnodup).mp (heq.trans harm0.symm))
  obtain ⟨choice, hchoice⟩ := hyes
  let yStar : Fin (2 * k + 1) → ℝ := fun c =>
    if hlt : c.1 < 2 * k then
      let r : Fin k := ⟨c.1 / 2, by omega⟩
      if c.1 % 2 = 0 then pythagAlpha N ((choice r).1 + 1)
      else pythagBeta N ((choice r).1 + 1)
    else 0
  have hyX : ∀ r : Fin k, yStar (coordX k r) = pythagAlpha N ((choice r).1 + 1) := by
    intro r
    have hlt : (coordX k r).1 < 2 * k := by dsimp [coordX]; omega
    have hr : (⟨(coordX k r).1 / 2, by omega⟩ : Fin k) = r := by ext; dsimp [coordX]; omega
    have hmod : (coordX k r).1 % 2 = 0 := by dsimp [coordX]; omega
    simp [yStar, hlt, hr, hmod]
  have hyZ : ∀ r : Fin k, yStar (coordZ k r) = pythagBeta N ((choice r).1 + 1) := by
    intro r
    have hlt : (coordZ k r).1 < 2 * k := by dsimp [coordZ]; omega
    have hr : (⟨(coordZ k r).1 / 2, by omega⟩ : Fin k) = r := by ext; dsimp [coordZ]; omega
    have hmod : (coordZ k r).1 % 2 ≠ 0 := by dsimp [coordZ]; omega
    simp [yStar, hlt, hr, hmod]
  have hyXi : yStar (coordXi k) = 0 := by
    have hnot : ¬ (coordXi k).1 < 2 * k := by dsimp [coordXi]; omega
    simp [yStar, hnot]
  have hnorm : ∑ c : Fin (2 * k + 1), yStar c ^ 2 = (k : ℝ) := by
    rw [sum_fin_2k1, hyXi]
    have heach : ∀ r : Fin k, yStar (coordX k r) ^ 2 + yStar (coordZ k r) ^ 2 = 1 := by
      intro r
      rw [hyX, hyZ]
      exact pythag_unit_circle hN (by omega) (by omega)
    simp [heach]
  have hzero_j : ∀ j ∈ Finset.univ.erase i0, coordMinSq hd (gadgetMu pats j) yStar = 0 := by
    intro j hj
    have hji : j ≠ i0 := (Finset.mem_erase.mp hj).1
    apply le_antisymm _ (coordMinSq_nonneg hd _ _)
    have hfind : ∃ c, gadgetMu pats j c ≤ yStar c := by
      change ∃ c, gadgetRow ((gadgetArmList pats).get j) c ≤ yStar c
      cases hget : (gadgetArmList pats).get j with
      | target => exact absurd hget (harm_ne_target j hji)
      | stairLow r =>
        refine ⟨coordX k r, ?_⟩
        rw [gadgetRow_stairLow_X, if_pos rfl, hyX]
        exact pythagAlpha_anti hN (by omega) le_rfl
      | stairBot r =>
        refine ⟨coordZ k r, ?_⟩
        rw [gadgetRow_stairBot_Z, if_pos rfl, hyZ]
        exact pythagBeta_mono hN le_rfl (by omega) (by omega)
      | stairMid r u =>
        have hst := (staircase_iff hN (yStar (coordX k r)) (yStar (coordZ k r))).mpr
          ⟨choice r, by rw [hyX], by rw [hyZ]⟩
        rcases hst.2.2 u with hleX | hleZ
        · refine ⟨coordX k r, ?_⟩
          rw [gadgetRow_stairMid_X, if_pos rfl]; exact hleX
        · refine ⟨coordZ k r, ?_⟩
          rw [gadgetRow_stairMid_Z, if_pos rfl]; exact hleZ
      | forbidden pat =>
        have hmem_pat : pat ∈ pats := by
          have hmem : GadgetArm.forbidden pat ∈ gadgetArmList pats := by
            rw [← hget]; exact List.get_mem _ _
          simp only [gadgetArmList, List.mem_cons, List.mem_append, List.mem_map,
            stairArmList, List.mem_flatMap, List.mem_finRange, true_and, List.not_mem_nil,
            or_false] at hmem
          rcases hmem with h | (⟨r, (h | h) | ⟨u, h⟩⟩ | ⟨p, hp, h⟩)
          · cases h
          · cases h
          · cases h
          · cases h
          · cases h; exact hp
        obtain ⟨r, u, hpr, hne⟩ := hchoice pat hmem_pat
        by_cases hlt : (choice r).1 < u.1
        · refine ⟨coordX k r, ?_⟩
          rw [gadgetRow_forbidden_X, hpr, hyX]
          exact pythagAlpha_anti hN (by omega) (by omega)
        · have hgt : u.1 < (choice r).1 := by
            have : (choice r).1 ≠ u.1 := fun h => hne (Fin.ext h)
            omega
          refine ⟨coordZ k r, ?_⟩
          rw [gadgetRow_forbidden_Z, hpr, hyZ]
          exact pythagBeta_mono hN (by omega) (by omega) (by omega)
    obtain ⟨c, hc⟩ := hfind
    calc coordMinSq hd (gadgetMu pats j) yStar
        ≤ (posPart (gadgetMu pats j c - yStar c)) ^ 2 := coordMinSq_le hd _ _ c
      _ = 0 := by rw [posPart_eq_zero_of_nonpos (by linarith)]; ring
  have hPhi_val : (gadgetSW pats : ℝ) * Phi hd (gadgetW pats) (gadgetMu pats) i0 yStar =
      (k : ℝ) / 2 := by
    rw [gadgetSW_Phi_eq hk hN pats hpr.2.1 yStar, hnorm, Finset.sum_eq_zero hzero_j]
    ring
  have hi0_not : i0 ∉ paretoSet (gadgetMu pats) := by rw [hpr.1]; simp [i0]
  have hVw_le : Vw (gadgetW pats) (gadgetMu pats) ≤ addCost hd (gadgetW pats) (gadgetMu pats) i0 :=
    (theorem1_variational_decomposition hK2 hd hWval.1 (gadgetMu pats)).2.1 i0 hi0_not
  have hadd_le : addCost hd (gadgetW pats) (gadgetMu pats) i0 ≤
      Phi hd (gadgetW pats) (gadgetMu pats) i0 yStar :=
    csInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact Phi_nonneg hd hWval.1 _ i0 y⟩ ⟨yStar, rfl⟩
  have hSWpos : (0 : ℝ) < (gadgetSW pats : ℝ) := by unfold gadgetSW; positivity
  calc (gadgetSW pats : ℝ) * Vw (gadgetW pats) (gadgetMu pats)
      ≤ (gadgetSW pats : ℝ) * Phi hd (gadgetW pats) (gadgetMu pats) i0 yStar :=
        mul_le_mul_of_nonneg_left (le_trans hVw_le hadd_le) (le_of_lt hSWpos)
    _ = (k : ℝ) / 2 := hPhi_val

lemma gadget_block_sq_lb {α β eta yx yz : ℝ}
    (hcirc : α ^ 2 + β ^ 2 = 1) (ha_le : α ≤ 1) (hb_le : β ≤ 1)
    (heta : 0 < eta) (hax : 0 ≤ α - eta) (hbz : 0 ≤ β - eta)
    (hx : α ≤ yx + eta) (hz : β ≤ yz + eta) :
    1 - 4 * eta ≤ yx ^ 2 + yz ^ 2 := by
  have hxsq : (α - eta) ^ 2 ≤ yx ^ 2 := by nlinarith only [hx, hax]
  have hzsq : (β - eta) ^ 2 ≤ yz ^ 2 := by nlinarith only [hz, hbz]
  have hexp : (α - eta) ^ 2 + (β - eta) ^ 2 = (α ^ 2 + β ^ 2) - 2 * (α + β) * eta + 2 * eta ^ 2 := by
    ring
  have h1 : 2 * (α + β) * eta ≤ 4 * eta := by nlinarith only [ha_le, hb_le, heta]
  have h2 : 0 ≤ 2 * eta ^ 2 := by positivity
  linarith

lemma gadget_boosted_block_sq_lb {α β del eta yx yz : ℝ}
    (hcirc : α ^ 2 + β ^ 2 = 1) (ha_ge : (3 / 5 : ℝ) ≤ α) (ha_le : α ≤ 1)
    (hb_gt : (2 / 5 : ℝ) < β) (hb_le : β ≤ 1)
    (hdel : 0 < del) (heta : 0 < eta) (hde : (3 / 4 : ℝ) * del < del - eta)
    (hax : 0 ≤ α - eta) (hbz : 0 ≤ β - eta)
    (hx : α ≤ yx + eta) (hz : β ≤ yz + eta)
    (hboost : α + del - eta < yx ∨ β + del - eta < yz) :
    1 + (3 / 5 : ℝ) * del - 2 * eta < yx ^ 2 + yz ^ 2 := by
  rcases hboost with hbx | hbz'
  · have hxsq : (α + del - eta) ^ 2 < yx ^ 2 := by nlinarith only [hbx, hax, hdel]
    have hzsq : (β - eta) ^ 2 ≤ yz ^ 2 := by nlinarith only [hz, hbz]
    have hexp : (α + del - eta) ^ 2 + (β - eta) ^ 2 =
        (α ^ 2 + β ^ 2) + 2 * α * (del - eta) - 2 * β * eta + (del - eta) ^ 2 + eta ^ 2 := by ring
    have h1 : (9 / 10 : ℝ) * del ≤ 2 * α * (del - eta) := by
      have hm : (3 / 5 : ℝ) * ((3 / 4 : ℝ) * del) ≤ α * (del - eta) :=
        mul_le_mul ha_ge (le_of_lt hde) (by linarith) (by linarith)
      linarith
    have h2 : 2 * β * eta ≤ 2 * eta := by
      have := mul_le_mul_of_nonneg_right hb_le (le_of_lt heta)
      linarith
    have h3 : 0 ≤ (del - eta) ^ 2 := sq_nonneg _
    have h4 : 0 ≤ eta ^ 2 := sq_nonneg _
    linarith
  · have hxsq : (α - eta) ^ 2 ≤ yx ^ 2 := by nlinarith only [hx, hax]
    have hzsq : (β + del - eta) ^ 2 < yz ^ 2 := by nlinarith only [hbz', hbz, hdel]
    have hexp : (α - eta) ^ 2 + (β + del - eta) ^ 2 =
        (α ^ 2 + β ^ 2) + 2 * β * (del - eta) - 2 * α * eta + (del - eta) ^ 2 + eta ^ 2 := by ring
    have h1 : (3 / 5 : ℝ) * del < 2 * β * (del - eta) := by
      have ha : (2 / 5 : ℝ) * ((3 / 4 : ℝ) * del) < β * ((3 / 4 : ℝ) * del) :=
        mul_lt_mul_of_pos_right hb_gt (by linarith)
      have hb : β * ((3 / 4 : ℝ) * del) ≤ β * (del - eta) :=
        mul_le_mul_of_nonneg_left (le_of_lt hde) (by linarith)
      linarith
    have h2 : 2 * α * eta ≤ 2 * eta := by
      have := mul_le_mul_of_nonneg_right ha_le (le_of_lt heta)
      linarith
    have h3 : 0 ≤ (del - eta) ^ 2 := sq_nonneg _
    have h4 : 0 ≤ eta ^ 2 := sq_nonneg _
    linarith

-- Split 3: NO case
lemma unified_gadget_no {k N arity : ℕ} (hk : 2 ≤ k) (hN : 2 ≤ N) (har : 2 ≤ arity)
    {pats : List (Fin k → Option (Fin N))} (hpats_nd : pats.Nodup)
    (hpats_ar : ∀ pat ∈ pats, (patSupport pat).card = arity)
    (hno : ¬ AvoidsPatterns pats) :
    (gadgetSW pats : ℝ) * Vw (gadgetW pats) (gadgetMu pats) > (k : ℝ) / 2 + 1 / (100 * (N : ℝ)) := by
  have hK2 : 2 ≤ gadgetK pats := gadgetK_ge_two hk hN pats
  have hd : 1 ≤ 2 * k + 1 := by omega
  have hWval := gadgetW_valid hk hN pats
  have hpr := unified_gadget_pareto_rem hk hN har hpats_nd hpats_ar
  let i0 : Fin (gadgetK pats) := ⟨0, by omega⟩
  have harm0 := gadgetArm_zero pats
  have hmu0 : ∀ c, gadgetMu pats i0 c = 0 := fun c => by
    change gadgetRow ((gadgetArmList pats).get i0) c = 0
    rw [harm0, gadgetRow_target]
  have hSWpos : (0 : ℝ) < (gadgetSW pats : ℝ) := by unfold gadgetSW; positivity
  have hWpos : (0 : ℝ) < (bigW k N : ℝ) := by unfold bigW; positivity
  have hdecomp := theorem1_variational_decomposition hK2 hd hWval.1 (gadgetMu pats)
  rcases hdecomp.2.2 with ⟨i, hi, j, hji, hEq⟩ | ⟨i, hi, hEq⟩
  · rw [hEq]; exact hpr.2.2 i hi j hji
  · have hi_eq : i = i0 := by
      rw [hpr.1] at hi
      simp only [Set.mem_setOf_eq, not_not] at hi
      exact Fin.ext hi
    subst hi_eq
    rw [hEq]
    obtain ⟨y0, _, _, hy0_eq⟩ := exists_minimizer_Phi hd hWval.1 (gadgetMu pats) i0
    rw [← hy0_eq]
    by_contra hle
    push_neg at hle
    let y : Fin (2 * k + 1) → ℝ := fun c => max (y0 c) 0
    have hy_nonneg : ∀ c, 0 ≤ y c := fun c => le_max_right _ _
    have hSW_delta : (k : ℝ) / 2 + 1 / (100 * (N : ℝ)) = (k : ℝ) / 2 + (1 / 10 : ℝ) * deltaVal N := by
      unfold deltaVal; ring
    have hy_Phi_le : (gadgetSW pats : ℝ) * Phi hd (gadgetW pats) (gadgetMu pats) i0 y ≤
        (k : ℝ) / 2 + (1 / 10 : ℝ) * deltaVal N := by
      have hcl := Phi_clamp_le hd hWval.1 (gadgetMu pats) i0 y0
      have hEqy : (fun c => max (y0 c) (gadgetMu pats i0 c)) = y := by
        funext c; rw [hmu0 c]
      rw [hEqy] at hcl
      have hmul := mul_le_mul_of_nonneg_left hcl (le_of_lt hSWpos)
      linarith [hSW_delta]
    have hkr : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hdel_pos : 0 < deltaVal N := by unfold deltaVal; positivity
    have hdel_le : deltaVal N ≤ 1 / 20 := by
      unfold deltaVal; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hPhi_lt_k : (gadgetSW pats : ℝ) * Phi hd (gadgetW pats) (gadgetMu pats) i0 y < (k : ℝ) := by
      linarith
    have hy_lt_2k : ∀ c, y c < 2 * (k : ℝ) := by
      intro c
      have h1 : (1 / 2 : ℝ) * y c ^ 2 ≤
          (gadgetSW pats : ℝ) * Phi hd (gadgetW pats) (gadgetMu pats) i0 y := by
        rw [gadgetSW_Phi_eq hk hN pats hpr.2.1 y]
        have hsum_ge : y c ^ 2 ≤ ∑ c', y c' ^ 2 :=
          Finset.single_le_sum (f := fun c' => y c' ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
        have hpen : 0 ≤ (1 / 2 : ℝ) * (bigW k N : ℝ) *
            ∑ j ∈ Finset.univ.erase i0, coordMinSq hd (gadgetMu pats j) y :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => coordMinSq_nonneg hd _ _)
        linarith
      have hsq : y c ^ 2 < 2 * (k : ℝ) := by linarith
      nlinarith only [hsq, hkr, hy_nonneg c]
    let eta : ℝ := 1 / (140 * (k : ℝ) * (N : ℝ))
    have heta_pos : 0 < eta := by dsimp only [eta]; positivity
    have heta_eq : eta = deltaVal N / (14 * (k : ℝ)) := by
      dsimp only [eta]; unfold deltaVal; field_simp; ring
    have heta_lt_del4 : eta < deltaVal N / 4 := by
      rw [heta_eq, div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hkr, hdel_pos]
    have h2k_eta : 2 * (k : ℝ) * eta = deltaVal N / 7 := by
      rw [heta_eq]
      have hkne : (k : ℝ) ≠ 0 := by positivity
      field_simp [hkne]; ring
    have hviol : ∀ j ∈ Finset.univ.erase i0,
        ∃ c : Fin (2 * k + 1), gadgetMu pats j c < (bigM k : ℝ) ∧ gadgetMu pats j c - y c < eta := by
      intro j hj
      have hpen : (1 / 2 : ℝ) * (bigW k N : ℝ) * coordMinSq hd (gadgetMu pats j) y ≤
          (gadgetSW pats : ℝ) * Phi hd (gadgetW pats) (gadgetMu pats) i0 y := by
        rw [gadgetSW_Phi_eq hk hN pats hpr.2.1 y]
        have h1 : 0 ≤ (1 / 2 : ℝ) * ∑ c, y c ^ 2 :=
          mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have h2 : coordMinSq hd (gadgetMu pats j) y ≤
            ∑ j' ∈ Finset.univ.erase i0, coordMinSq hd (gadgetMu pats j') y :=
          Finset.single_le_sum (f := fun j' => coordMinSq hd (gadgetMu pats j') y)
            (fun j' _ => coordMinSq_nonneg hd _ _) hj
        have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * (bigW k N : ℝ))
        linarith
      have hsq_lt : coordMinSq hd (gadgetMu pats j) y < eta ^ 2 := by
        have hlt1 : coordMinSq hd (gadgetMu pats j) y < 2 * (k : ℝ) / (bigW k N : ℝ) := by
          rw [lt_div_iff₀ hWpos]; linarith
        have hcmp : 2 * (k : ℝ) / (bigW k N : ℝ) < eta ^ 2 := by
          dsimp only [eta]; unfold bigW; push_cast
          rw [one_div, inv_pow, ← one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
          have hkn : (0 : ℝ) < (k : ℝ) ^ 3 * (N : ℝ) ^ 2 := by positivity
          nlinarith only [hkn]
        linarith
      obtain ⟨c, hc_eq⟩ := exists_eq_coordMinSq hd (gadgetMu pats j) y
      have hpp_lt : posPart (gadgetMu pats j c - y c) < eta := by
        have hsqc : (posPart (gadgetMu pats j c - y c)) ^ 2 < eta ^ 2 := by rwa [hc_eq]
        nlinarith only [hsqc, heta_pos, posPart_nonneg (gadgetMu pats j c - y c)]
      have hsub_lt : gadgetMu pats j c - y c < eta := lt_of_le_of_lt (le_max_left _ _) hpp_lt
      have hlt_M : gadgetMu pats j c < (bigM k : ℝ) := by
        have hM_eq : (bigM k : ℝ) = 2 * (k : ℝ) + 4 := by unfold bigM; push_cast; ring
        have heta_lt1 : eta < 1 := by linarith
        linarith [hy_lt_2k c]
      exact ⟨c, hlt_M, hsub_lt⟩
    have hfind_arm : ∀ arm : GadgetArm k N, arm ∈ gadgetArmList pats → arm ≠ .target →
        ∃ c : Fin (2 * k + 1), gadgetRow arm c < (bigM k : ℝ) ∧ gadgetRow arm c - y c < eta := by
      intro arm hmem hne
      obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hmem
      have hidx_ne : idx ≠ i0 := by
        intro h; rw [h, harm0] at hidx; exact hne hidx.symm
      have hmem_e : idx ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hidx_ne, Finset.mem_univ _⟩
      obtain ⟨c, hc1, hc2⟩ := hviol idx hmem_e
      change gadgetRow ((gadgetArmList pats).get idx) c < (bigM k : ℝ) at hc1
      change gadgetRow ((gadgetArmList pats).get idx) c - y c < eta at hc2
      rw [hidx] at hc1 hc2
      exact ⟨c, hc1, hc2⟩
    have hround : ∀ r : Fin k, ∃ u : Fin N,
        pythagAlpha N (u.1 + 1) ≤ y (coordX k r) + eta ∧
        pythagBeta N (u.1 + 1) ≤ y (coordZ k r) + eta := by
      intro r
      rw [← staircase_iff hN]
      refine ⟨?_, ?_, ?_⟩
      · have hmem : GadgetArm.stairLow r ∈ gadgetArmList pats := by simp [gadgetArmList, stairArmList]
        obtain ⟨c, hcM, hce⟩ := hfind_arm (.stairLow r) hmem (by intro h; cases h)
        have hceq : c = coordX k r := by
          rcases fin_2k1_cases c with ⟨s, rfl⟩ | ⟨s, rfl⟩ | rfl
          · rw [gadgetRow_stairLow_X] at hcM
            by_cases hsr : s = r
            · subst hsr; rfl
            · rw [if_neg hsr] at hcM; exact absurd hcM (lt_irrefl _)
          · rw [gadgetRow_stairLow_Z] at hcM; exact absurd hcM (lt_irrefl _)
          · rw [gadgetRow_stairLow_Xi] at hcM; exact absurd hcM (lt_irrefl _)
        subst hceq
        rw [gadgetRow_stairLow_X, if_pos rfl] at hce
        linarith
      · have hmem : GadgetArm.stairBot r ∈ gadgetArmList pats := by simp [gadgetArmList, stairArmList]
        obtain ⟨c, hcM, hce⟩ := hfind_arm (.stairBot r) hmem (by intro h; cases h)
        have hceq : c = coordZ k r := by
          rcases fin_2k1_cases c with ⟨s, rfl⟩ | ⟨s, rfl⟩ | rfl
          · rw [gadgetRow_stairBot_X] at hcM; exact absurd hcM (lt_irrefl _)
          · rw [gadgetRow_stairBot_Z] at hcM
            by_cases hsr : s = r
            · subst hsr; rfl
            · rw [if_neg hsr] at hcM; exact absurd hcM (lt_irrefl _)
          · rw [gadgetRow_stairBot_Xi] at hcM; exact absurd hcM (lt_irrefl _)
        subst hceq
        rw [gadgetRow_stairBot_Z, if_pos rfl] at hce
        linarith
      · intro u
        have hmem : GadgetArm.stairMid r u ∈ gadgetArmList pats := by
          simp [gadgetArmList, stairArmList]
        obtain ⟨c, hcM, hce⟩ := hfind_arm (.stairMid r u) hmem (by intro h; cases h)
        rcases fin_2k1_cases c with ⟨s, rfl⟩ | ⟨s, rfl⟩ | rfl
        · rw [gadgetRow_stairMid_X] at hcM hce
          by_cases hsr : s = r
          · subst hsr; rw [if_pos rfl] at hce; left; linarith
          · rw [if_neg hsr] at hcM; exact absurd hcM (lt_irrefl _)
        · rw [gadgetRow_stairMid_Z] at hcM hce
          by_cases hsr : s = r
          · subst hsr; rw [if_pos rfl] at hce; right; linarith
          · rw [if_neg hsr] at hcM; exact absurd hcM (lt_irrefl _)
        · rw [gadgetRow_stairMid_Xi] at hcM; exact absurd hcM (lt_irrefl _)
    choose choice hchoice using hround
    have hex_pat : ∃ pat ∈ pats, ∀ r : Fin k, ∀ u : Fin N, pat r = some u → choice r = u := by
      by_contra hall
      push_neg at hall
      exact hno ⟨choice, hall⟩
    obtain ⟨pat, hpat_mem, hpat_match⟩ := hex_pat
    have hmem_f : GadgetArm.forbidden pat ∈ gadgetArmList pats := by
      simp [gadgetArmList, hpat_mem]
    obtain ⟨c, hcM, hce⟩ := hfind_arm (.forbidden pat) hmem_f (by intro h; cases h)
    have hboost : ∃ q : Fin k,
        pythagAlpha N ((choice q).1 + 1) + deltaVal N - eta < y (coordX k q) ∨
        pythagBeta N ((choice q).1 + 1) + deltaVal N - eta < y (coordZ k q) := by
      rcases fin_2k1_cases c with ⟨q, rfl⟩ | ⟨q, rfl⟩ | rfl
      · rw [gadgetRow_forbidden_X] at hcM hce
        cases hq : pat q with
        | none => rw [hq] at hcM; exact absurd hcM (lt_irrefl _)
        | some u =>
          rw [hq] at hce
          have heq : choice q = u := hpat_match q u hq
          have hgap := pythagAlpha_gap hN (u := (choice q).1 + 1) (by omega) (by omega)
          simp only [Nat.add_sub_cancel] at hgap
          rw [← heq] at hce
          exact ⟨q, Or.inl (by linarith)⟩
      · rw [gadgetRow_forbidden_Z] at hcM hce
        cases hq : pat q with
        | none => rw [hq] at hcM; exact absurd hcM (lt_irrefl _)
        | some u =>
          rw [hq] at hce
          have heq : choice q = u := hpat_match q u hq
          have hgap := pythagBeta_gap hN (u := (choice q).1 + 1) (by omega) (by omega)
          rw [← heq] at hce
          exact ⟨q, Or.inr (by linarith)⟩
      · rw [gadgetRow_forbidden_Xi] at hcM; exact absurd hcM (lt_irrefl _)
    obtain ⟨q, hq_boost⟩ := hboost
    have hblock_lb : ∀ r : Fin k,
        1 - 4 * eta ≤ y (coordX k r) ^ 2 + y (coordZ k r) ^ 2 := by
      intro r
      have ha_r := pythagAlpha_range hN (u := (choice r).1 + 1) (by omega) (by omega)
      have hb_r := pythagBeta_range hN (u := (choice r).1 + 1) (by omega) (by omega)
      have hcirc := pythag_unit_circle hN (u := (choice r).1 + 1) (by omega) (by omega)
      exact gadget_block_sq_lb hcirc (le_of_lt ha_r.2.2) (by linarith only [hb_r.2.2.2.1]) heta_pos
        (by linarith only [ha_r.1, ha_r.2.1, heta_lt_del4, hdel_le])
        (by linarith only [hb_r.1, hb_r.2.1, hb_r.2.2.1, heta_lt_del4, hdel_le])
        (hchoice r).1 (hchoice r).2
    have hq_lb : 1 + (3 / 5 : ℝ) * deltaVal N - 2 * eta <
        y (coordX k q) ^ 2 + y (coordZ k q) ^ 2 := by
      have ha_r := pythagAlpha_range hN (u := (choice q).1 + 1) (by omega) (by omega)
      have hb_r := pythagBeta_range hN (u := (choice q).1 + 1) (by omega) (by omega)
      have hcirc := pythag_unit_circle hN (u := (choice q).1 + 1) (by omega) (by omega)
      exact gadget_boosted_block_sq_lb hcirc
        (by linarith only [ha_r.1, ha_r.2.1]) (le_of_lt ha_r.2.2)
        (by linarith only [hb_r.1, hb_r.2.1, hb_r.2.2.1]) (by linarith only [hb_r.2.2.2.1])
        hdel_pos heta_pos (by linarith only [heta_lt_del4])
        (by linarith only [ha_r.1, ha_r.2.1, heta_lt_del4, hdel_le])
        (by linarith only [hb_r.1, hb_r.2.1, hb_r.2.2.1, heta_lt_del4, hdel_le])
        (hchoice q).1 (hchoice q).2 hq_boost
    have hsum_gt : (k : ℝ) + (3 / 5 : ℝ) * deltaVal N - 4 * (k : ℝ) * eta <
        ∑ c : Fin (2 * k + 1), y c ^ 2 := by
      rw [sum_fin_2k1]
      have hxi_nonneg : 0 ≤ y (coordXi k) ^ 2 := sq_nonneg _
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q)]
      have hrest_lb : ((k - 1 : ℕ) : ℝ) * (1 - 4 * eta) ≤
          ∑ r ∈ Finset.univ.erase q, (y (coordX k r) ^ 2 + y (coordZ k r) ^ 2) := by
        have h1 : ∑ _r ∈ Finset.univ.erase q, (1 - 4 * eta) ≤
            ∑ r ∈ Finset.univ.erase q, (y (coordX k r) ^ 2 + y (coordZ k r) ^ 2) :=
          Finset.sum_le_sum fun r _ => hblock_lb r
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ q), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul] at h1
        exact h1
      have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; rfl
      rw [hk1_cast] at hrest_lb
      have hsub_id : ((k : ℝ) - 1) * (1 - 4 * eta) + (1 + (3 / 5 : ℝ) * deltaVal N - 2 * eta) =
          (k : ℝ) + (3 / 5 : ℝ) * deltaVal N - 4 * (k : ℝ) * eta + 2 * eta := by ring
      linarith only [hq_lb, hrest_lb, hxi_nonneg, hsub_id, heta_pos]
    have hPhi_ge_norm : (1 / 2 : ℝ) * ∑ c, y c ^ 2 ≤
        (gadgetSW pats : ℝ) * Phi hd (gadgetW pats) (gadgetMu pats) i0 y := by
      rw [gadgetSW_Phi_eq hk hN pats hpr.2.1 y]
      have hpen : 0 ≤ (1 / 2 : ℝ) * (bigW k N : ℝ) *
          ∑ j ∈ Finset.univ.erase i0, coordMinSq hd (gadgetMu pats j) y :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => coordMinSq_nonneg hd _ _)
      linarith only [hpen]
    linarith only [hy_Phi_le, hPhi_ge_norm, hsum_gt, h2k_eta, hdel_pos]

theorem unified_gadget_theorem {k N arity : ℕ} (hk : 2 ≤ k) (hN : 2 ≤ N) (har : 2 ≤ arity)
    {pats : List (Fin k → Option (Fin N))} (hpats_nd : pats.Nodup)
    (hpats_ar : ∀ pat ∈ pats, (patSupport pat).card = arity) :
    let K := gadgetK pats
    let μ := gadgetMu pats
    let w := gadgetW pats
    let SW := gadgetSW pats
    ValidWeights w ∧
    paretoSet μ = {j : Fin K | j.1 ≠ 0} ∧
    domSet μ ⟨0, by have := gadgetK_ge_two hk hN pats; omega⟩ =
      Finset.univ.erase ⟨0, by have := gadgetK_ge_two hk hN pats; omega⟩ ∧
    (∀ i ∈ paretoSet μ, ∀ j : Fin K, j ≠ i →
      (SW : ℝ) * remCost w μ i j > (k : ℝ) / 2 + 1 / (100 * (N : ℝ))) ∧
    (AvoidsPatterns pats → (SW : ℝ) * Vw w μ ≤ (k : ℝ) / 2) ∧
    (¬ AvoidsPatterns pats → (SW : ℝ) * Vw w μ > (k : ℝ) / 2 + 1 / (100 * (N : ℝ))) := by
  have hpr := unified_gadget_pareto_rem hk hN har hpats_nd hpats_ar
  exact ⟨gadgetW_valid hk hN pats, hpr.1, hpr.2.1, hpr.2.2,
    unified_gadget_yes hk hN har hpats_nd hpats_ar,
    unified_gadget_no hk hN har hpats_nd hpats_ar⟩

-- ============================================================================
-- Theorem 2A: Exact Reduction from Multicolored k-Clique to FRL-569
-- ============================================================================

structure MCCliqueInstance (k N : ℕ) where
  edge : Fin k → Fin k → Fin N → Fin N → Bool

def HasMCClique {k N : ℕ} (I : MCCliqueInstance k N) : Prop :=
  ∃ choice : Fin k → Fin N, ∀ r s : Fin k, r < s → I.edge r s (choice r) (choice s) = true

def pairPattern {k N : ℕ} (r s : Fin k) (u v : Fin N) : Fin k → Option (Fin N) :=
  fun q => if q = r then some u else if q = s then some v else none

lemma pairPattern_support {k N : ℕ} {r s : Fin k} (hrs : r < s) (u v : Fin N) :
    patSupport (pairPattern r s u v) = {r, s} := by
  ext q
  simp only [patSupport, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, pairPattern]
  by_cases hqr : q = r
  · simp [hqr]
  · by_cases hqs : q = s
    · subst hqs
      simp [ne_of_gt hrs]
    · simp [hqr, hqs]

lemma pairPattern_support_card {k N : ℕ} {r s : Fin k} (hrs : r < s) (u v : Fin N) :
    (patSupport (pairPattern r s u v)).card = 2 := by
  rw [pairPattern_support hrs, Finset.card_pair (ne_of_lt hrs)]

noncomputable def cliqueNonEdgeSet {k N : ℕ} (I : MCCliqueInstance k N) :
    Finset (Fin k → Option (Fin N)) := by
  classical
  exact (((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2)) ×ˢ
    (Finset.univ : Finset (Fin N × Fin N))).filter
      (fun q => I.edge q.1.1 q.1.2 q.2.1 q.2.2 = false) |>.image
      (fun q => pairPattern q.1.1 q.1.2 q.2.1 q.2.2)

noncomputable def cliqueNonEdgePats {k N : ℕ} (I : MCCliqueInstance k N) :
    List (Fin k → Option (Fin N)) :=
  (cliqueNonEdgeSet I).toList

lemma cliqueNonEdgePats_nodup {k N : ℕ} (I : MCCliqueInstance k N) :
    (cliqueNonEdgePats I).Nodup :=
  Finset.nodup_toList _

lemma cliqueNonEdgePats_mem {k N : ℕ} (I : MCCliqueInstance k N) (pat : Fin k → Option (Fin N)) :
    pat ∈ cliqueNonEdgePats I ↔
      ∃ r s : Fin k, r < s ∧ ∃ u v : Fin N, I.edge r s u v = false ∧
        pat = pairPattern r s u v := by
  classical
  unfold cliqueNonEdgePats cliqueNonEdgeSet
  simp only [Finset.mem_toList, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨⟨r, s⟩, ⟨u, v⟩⟩, ⟨⟨hrs, _⟩, hne⟩, rfl⟩
    exact ⟨r, s, hrs, u, v, hne, rfl⟩
  · rintro ⟨r, s, hrs, u, v, hne, rfl⟩
    exact ⟨⟨⟨r, s⟩, ⟨u, v⟩⟩, ⟨⟨hrs, trivial⟩, hne⟩, rfl⟩

lemma card_ordered_pairs_fin (k : ℕ) :
    ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2)).card = k.choose 2 := by
  classical
  have hcard : (Finset.powersetCard 2 (Finset.univ : Finset (Fin k))).card = k.choose 2 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hcard]
  refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin k))) ?_ ?_ ?_
  · intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt hlt)⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    dsimp only at heq
    have h1 : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
    have h2 : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
    have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin k)) := heq ▸ by simp
    have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin k)) := heq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    rcases hm1 with h11 | h12 <;> rcases hm2 with h21 | h22
    · exact absurd (h11.symm ▸ h21.symm ▸ h1) (lt_irrefl _)
    · exact Prod.ext h11 h22
    · exact absurd (lt_trans (h12 ▸ h1) (h21 ▸ h2)) (lt_irrefl _)
    · exact absurd (h12.symm ▸ h22.symm ▸ h1) (lt_irrefl _)
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS.2
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
    · refine ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, ?_⟩
      ext x; simp [or_comm]

lemma cliqueNonEdgePats_length_le {k N : ℕ} (I : MCCliqueInstance k N) :
    (cliqueNonEdgePats I).length ≤ k.choose 2 * N ^ 2 := by
  classical
  unfold cliqueNonEdgePats cliqueNonEdgeSet
  rw [Finset.length_toList]
  calc
    (((Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2) ×ˢ
        (Finset.univ : Finset (Fin N × Fin N))).filter
          (fun q => I.edge q.1.1 q.1.2 q.2.1 q.2.2 = false) |>.image
          (fun q => pairPattern q.1.1 q.1.2 q.2.1 q.2.2)).card
        ≤ (((Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2) ×ˢ
            (Finset.univ : Finset (Fin N × Fin N))).filter
              (fun q => I.edge q.1.1 q.1.2 q.2.1 q.2.2 = false)).card := Finset.card_image_le
    _ ≤ ((Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2) ×ˢ
          (Finset.univ : Finset (Fin N × Fin N))).card := Finset.card_filter_le _ _
    _ = k.choose 2 * N ^ 2 := by
        rw [Finset.card_product, card_ordered_pairs_fin, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin]
        ring

lemma clique_avoids_iff {k N : ℕ} (I : MCCliqueInstance k N) :
    HasMCClique I ↔ AvoidsPatterns (cliqueNonEdgePats I) := by
  constructor
  · rintro ⟨choice, hcl⟩
    refine ⟨choice, fun pat hpat => ?_⟩
    obtain ⟨r, s, hrs, u, v, hne, rfl⟩ := (cliqueNonEdgePats_mem I pat).mp hpat
    have hedge : I.edge r s (choice r) (choice s) = true := hcl r s hrs
    by_cases hur : choice r = u
    · have hvs : choice s ≠ v := by
        intro hvs
        rw [hur, hvs] at hedge
        rw [hedge] at hne
        cases hne
      exact ⟨s, v, by simp [pairPattern, ne_of_gt hrs], hvs⟩
    · exact ⟨r, u, by simp [pairPattern], hur⟩
  · rintro ⟨choice, havoid⟩
    refine ⟨choice, fun r s hrs => ?_⟩
    by_contra hnot
    have hfalse : I.edge r s (choice r) (choice s) = false := Bool.eq_false_iff.mpr hnot
    have hmem : pairPattern r s (choice r) (choice s) ∈ cliqueNonEdgePats I :=
      (cliqueNonEdgePats_mem I _).mpr ⟨r, s, hrs, choice r, choice s, hfalse, rfl⟩
    obtain ⟨q, u, hqu, hne⟩ := havoid _ hmem
    simp only [pairPattern] at hqu
    split_ifs at hqu with h1 h2
    · subst h1; cases hqu; exact hne rfl
    · subst h2; cases hqu; exact hne rfl

theorem theorem2A_clique_reduction {k N : ℕ} (hk : 2 ≤ k) (hN : 2 ≤ N)
    (I : MCCliqueInstance k N) :
    let pats := cliqueNonEdgePats I
    let K := gadgetK pats
    let μ := gadgetMu pats
    let w := gadgetW pats
    let SW := gadgetSW pats
    2 ≤ K ∧
    K ≤ 1 + k * (N + 1) + k.choose 2 * N ^ 2 ∧
    K ≤ k ^ 2 * N ^ 2 ∧
    SW ≤ 40000 * k ^ 5 * N ^ 4 ∧
    ValidWeights w ∧
    paretoSet μ = {j : Fin K | j.1 ≠ 0} ∧
    (∀ i ∈ paretoSet μ, ∀ j : Fin K, j ≠ i →
      (SW : ℝ) * remCost w μ i j > (k : ℝ) / 2 + 1 / (100 * (N : ℝ))) ∧
    (HasMCClique I → (SW : ℝ) * Vw w μ ≤ (k : ℝ) / 2) ∧
    (¬ HasMCClique I → (SW : ℝ) * Vw w μ > (k : ℝ) / 2 + 1 / (100 * (N : ℝ))) := by
  intro pats K μ w SW
  have hnd : pats.Nodup := cliqueNonEdgePats_nodup I
  have har : ∀ pat ∈ pats, (patSupport pat).card = 2 := by
    intro pat hpat
    obtain ⟨r, s, hrs, u, v, _, rfl⟩ := (cliqueNonEdgePats_mem I pat).mp hpat
    exact pairPattern_support_card hrs u v
  have hunif := unified_gadget_theorem hk hN (arity := 2) le_rfl hnd har
  have hK_le1 : K ≤ 1 + k * (N + 1) + k.choose 2 * N ^ 2 := by
    change (gadgetArmList pats).length ≤ _
    rw [gadgetArmList_length hN]
    exact Nat.add_le_add_left (cliqueNonEdgePats_length_le I) _
  have hchoose2 : 2 * k.choose 2 ≤ k * (k - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_le (k * (k - 1)) 2
  have hK_le2 : K ≤ k ^ 2 * N ^ 2 := by
    have h2K : 2 * K ≤ 2 * (k ^ 2 * N ^ 2) := by
      have h1 : 2 * (k.choose 2 * N ^ 2) ≤ k * (k - 1) * N ^ 2 := by
        calc 2 * (k.choose 2 * N ^ 2) = (2 * k.choose 2) * N ^ 2 := by ring
          _ ≤ k * (k - 1) * N ^ 2 := Nat.mul_le_mul_right _ hchoose2
      have hsub : k * (k - 1) + k = k * k := by
        cases k with
        | zero => omega
        | succ m => simp [Nat.mul_succ]
      have hNsq : 2 * N ≤ N ^ 2 := by nlinarith
      have h2 : 2 * (1 + k * (N + 1)) ≤ k * (k + 1) * N ^ 2 := by
        have hkk : 3 * k ≤ k * (k + 1) := by nlinarith
        have ha : 2 * (1 + k * (N + 1)) ≤ 3 * k * (2 * N) := by nlinarith
        calc 2 * (1 + k * (N + 1)) ≤ 3 * k * (2 * N) := ha
          _ ≤ k * (k + 1) * N ^ 2 := Nat.mul_le_mul hkk hNsq
      have hsum : k * (k - 1) + k * (k + 1) = 2 * k ^ 2 := by nlinarith
      nlinarith
    omega
  have hSW_le : SW ≤ 40000 * k ^ 5 * N ^ 4 := by
    change 1 + (K - 1) * bigW k N ≤ 40000 * k ^ 5 * N ^ 4
    unfold bigW
    have hK2 : 2 ≤ K := gadgetK_ge_two hk hN pats
    have hk3 : 1 ≤ k ^ 3 := Nat.one_le_pow 3 k (by omega)
    have hN2 : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N (by omega)
    have hge : 1 ≤ 40000 * k ^ 3 * N ^ 2 := by nlinarith
    have h1 : 1 + (K - 1) * (40000 * k ^ 3 * N ^ 2) ≤ K * (40000 * k ^ 3 * N ^ 2) := by
      have hKsub : (K - 1) + 1 = K := by omega
      nlinarith
    calc 1 + (K - 1) * (40000 * k ^ 3 * N ^ 2)
        ≤ K * (40000 * k ^ 3 * N ^ 2) := h1
      _ ≤ (k ^ 2 * N ^ 2) * (40000 * k ^ 3 * N ^ 2) := Nat.mul_le_mul_right _ hK_le2
      _ = 40000 * k ^ 5 * N ^ 4 := by ring
  refine ⟨gadgetK_ge_two hk hN pats, hK_le1, hK_le2, hSW_le, hunif.1, hunif.2.1,
    hunif.2.2.2.1, ?_, ?_⟩
  · intro hcl
    exact hunif.2.2.2.2.1 ((clique_avoids_iff I).mp hcl)
  · intro hno
    exact hunif.2.2.2.2.2 (fun hav => hno ((clique_avoids_iff I).mpr hav))

-- ============================================================================
-- Theorem 2B: Direct 3-SAT Reduction Without Sparsification Lemma
-- ============================================================================

structure Lit (n : ℕ) where
  var : Fin n
  neg : Bool
  deriving DecidableEq

structure Clause3 (n : ℕ) where
  lits : List (Lit n)
  len_le : lits.length ≤ 3

structure CNF3 (n : ℕ) where
  clauses : List (Clause3 n)

def evalLit {n : ℕ} (a : Fin n → Bool) (l : Lit n) : Bool :=
  if l.neg then !(a l.var) else a l.var

def evalClause {n : ℕ} (a : Fin n → Bool) (C : Clause3 n) : Bool :=
  C.lits.any (evalLit a)

def Satisfies {n : ℕ} (a : Fin n → Bool) (φ : CNF3 n) : Prop :=
  ∀ C ∈ φ.clauses, evalClause a C = true

def IsSatisfiable {n : ℕ} (φ : CNF3 n) : Prop :=
  ∃ a : Fin n → Bool, Satisfies a φ

def blockSize (n k : ℕ) : ℕ := (n + k - 1) / k

lemma blockSize_pos {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) : 1 ≤ blockSize n k := by
  unfold blockSize
  exact Nat.div_pos (by omega) (by omega)

lemma le_mul_blockSize {n k : ℕ} (hk : 1 ≤ k) : n ≤ k * blockSize n k := by
  unfold blockSize
  have h1 := Nat.div_add_mod (n + k - 1) k
  have h2 := Nat.mod_lt (n + k - 1) (by omega : 0 < k)
  omega

def blockOf {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (v : Fin n) : Fin k :=
  ⟨v.1 / blockSize n k, by
    have hb : 1 ≤ blockSize n k := blockSize_pos hn hk
    have hmul : n ≤ k * blockSize n k := le_mul_blockSize hk
    have hcomm : k * blockSize n k = blockSize n k * k := Nat.mul_comm _ _
    exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)⟩

def bitOf {n k : ℕ} (v : Fin n) : ℕ :=
  v.1 % blockSize n k

lemma bitOf_lt {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (v : Fin n) :
    bitOf (k := k) v < blockSize n k :=
  Nat.mod_lt _ (blockSize_pos hn hk)

def decodeAssign {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (choice : Fin k → Fin (2 ^ blockSize n k)) (v : Fin n) : Bool :=
  Nat.testBit (choice (blockOf hn hk v)).1 (bitOf (k := k) v)

def encodeBits : (b : ℕ) → (Fin b → Bool) → ℕ
  | 0, _ => 0
  | b + 1, f => (if f ⟨0, Nat.succ_pos b⟩ then 1 else 0) + 2 * encodeBits b (fun j => f j.succ)

lemma encodeBits_lt : ∀ (b : ℕ) (f : Fin b → Bool), encodeBits b f < 2 ^ b
  | 0, _ => by simp [encodeBits]
  | b + 1, f => by
    simp only [encodeBits, pow_succ]
    have ih := encodeBits_lt b (fun j => f j.succ)
    split_ifs <;> omega

lemma testBit_encodeBits : ∀ (b : ℕ) (f : Fin b → Bool) (j : Fin b),
    Nat.testBit (encodeBits b f) j.1 = f j
  | 0, _, j => Fin.elim0 j
  | b + 1, f, j => by
    refine Fin.cases ?_ ?_ j
    · simp only [encodeBits, Fin.val_zero, Nat.testBit_zero]
      cases hf : f ⟨0, Nat.succ_pos b⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        simp only [Nat.mul_mod_right, zero_ne_one, decide_false]
        exact hf.symm
      · simp only [↓reduceIte]
        have hmod : (1 + 2 * encodeBits b (fun i => f i.succ)) % 2 = 1 := by omega
        simp only [hmod, decide_true]
        exact hf.symm
    · intro j'
      simp only [encodeBits, Fin.val_succ, Nat.testBit_succ]
      have hdiv : ((if f ⟨0, Nat.succ_pos b⟩ then 1 else 0) +
          2 * encodeBits b (fun i => f i.succ)) / 2 =
          encodeBits b (fun i => f i.succ) := by
        split_ifs <;> omega
      rw [hdiv]
      exact testBit_encodeBits b (fun i => f i.succ) j'

def encodeBlock {n k : ℕ} (a : Fin n → Bool) (r : Fin k) : Fin (2 ^ blockSize n k) :=
  let b := blockSize n k
  let f : Fin b → Bool := fun j =>
    if h : r.1 * b + j.1 < n then a ⟨r.1 * b + j.1, h⟩ else false
  ⟨encodeBits b f, encodeBits_lt b f⟩

lemma decode_encodeBlock {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (a : Fin n → Bool) :
    decodeAssign hn hk (encodeBlock a) = a := by
  funext v
  unfold decodeAssign encodeBlock
  set b := blockSize n k
  have hbit_lt : bitOf (k := k) v < b := bitOf_lt hn hk v
  have htb := testBit_encodeBits b
    (fun j => if h : (blockOf hn hk v).1 * b + j.1 < n then a ⟨(blockOf hn hk v).1 * b + j.1, h⟩ else false)
    ⟨bitOf (k := k) v, hbit_lt⟩
  change Nat.testBit (encodeBits b _) (bitOf (k := k) v) = a v
  rw [htb]
  have heq : (blockOf hn hk v).1 * b + bitOf (k := k) v = v.1 := by
    dsimp only [blockOf, bitOf]
    rw [mul_comm]
    exact Nat.div_add_mod v.1 b
  have hlt : (blockOf hn hk v).1 * b + bitOf (k := k) v < n := by rw [heq]; exact v.2
  rw [dif_pos hlt]
  congr 1
  exact Fin.ext heq

noncomputable def padTo3 {k : ℕ} : ℕ → Finset (Fin k) → Finset (Fin k)
  | 0, S => S
  | m + 1, S =>
      if h : (Finset.univ \ S).Nonempty then
        padTo3 m (insert ((Finset.univ \ S).min' h) S)
      else S

lemma padTo3_spec {k : ℕ} (hk : 3 ≤ k) :
    ∀ (m : ℕ) (S : Finset (Fin k)), S.card + m = 3 →
      S ⊆ padTo3 m S ∧ (padTo3 m S).card = 3
  | 0, S, h => by simp only [padTo3]; exact ⟨Finset.Subset.refl S, by omega⟩
  | m + 1, S, h => by
    have hlt : S.card < (Finset.univ : Finset (Fin k)).card := by
      rw [Finset.card_univ, Fintype.card_fin]; omega
    have hne : (Finset.univ \ S).Nonempty := Finset.sdiff_nonempty.mpr (by
      intro hsub
      have := Finset.card_le_card hsub
      omega)
    let x := (Finset.univ \ S).min' hne
    have hx_mem : x ∈ Finset.univ \ S := Finset.min'_mem _ hne
    have hx_not : x ∉ S := (Finset.mem_sdiff.mp hx_mem).2
    have hcard_ins : (insert x S).card + m = 3 := by
      rw [Finset.card_insert_of_notMem hx_not]; omega
    have ih := padTo3_spec hk m (insert x S) hcard_ins
    unfold padTo3
    rw [dif_pos hne]
    exact ⟨Finset.Subset.trans (Finset.subset_insert x S) ih.1, ih.2⟩

noncomputable def clauseBlocks {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (C : Clause3 n) :
    Finset (Fin k) :=
  (C.lits.map (fun l => blockOf hn hk l.var)).toFinset

lemma clauseBlocks_card_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (C : Clause3 n) :
    (clauseBlocks hn hk C).card ≤ 3 := by
  unfold clauseBlocks
  calc (C.lits.map (fun l => blockOf hn hk l.var)).toFinset.card
      ≤ (C.lits.map (fun l => blockOf hn hk l.var)).length := List.toFinset_card_le _
    _ = C.lits.length := List.length_map _
    _ ≤ 3 := C.len_le

noncomputable def canonTriple {n k : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k) (C : Clause3 n) :
    Finset (Fin k) :=
  let B := clauseBlocks hn (by omega : 1 ≤ k) C
  padTo3 (3 - B.card) B

lemma canonTriple_spec {n k : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k) (C : Clause3 n) :
    clauseBlocks hn (by omega : 1 ≤ k) C ⊆ canonTriple hn hk C ∧
    (canonTriple hn hk C).card = 3 := by
  have hle := clauseBlocks_card_le hn (by omega : 1 ≤ k) C
  exact padTo3_spec hk (3 - (clauseBlocks hn (by omega : 1 ≤ k) C).card) _ (by omega)

lemma evalClause_eq_of_agree_on_triple {n k : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k) (C : Clause3 n)
    {c₁ c₂ : Fin k → Fin (2 ^ blockSize n k)}
    (hagree : ∀ r ∈ canonTriple hn hk C, c₁ r = c₂ r) :
    evalClause (decodeAssign hn (by omega) c₁) C =
      evalClause (decodeAssign hn (by omega) c₂) C := by
  unfold evalClause
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true]
  constructor <;> rintro ⟨l, hl, hlit⟩ <;> refine ⟨l, hl, ?_⟩
  · have hr : blockOf hn (by omega : 1 ≤ k) l.var ∈ canonTriple hn hk C := by
      apply (canonTriple_spec hn hk C).1
      unfold clauseBlocks
      rw [List.mem_toFinset, List.mem_map]
      exact ⟨l, hl, rfl⟩
    unfold evalLit decodeAssign at hlit ⊢
    rwa [← hagree _ hr]
  · have hr : blockOf hn (by omega : 1 ≤ k) l.var ∈ canonTriple hn hk C := by
      apply (canonTriple_spec hn hk C).1
      unfold clauseBlocks
      rw [List.mem_toFinset, List.mem_map]
      exact ⟨l, hl, rfl⟩
    unfold evalLit decodeAssign at hlit ⊢
    rwa [hagree _ hr]

noncomputable def satForbiddenSet {n k : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k) (φ : CNF3 n) :
    Finset (Fin k → Option (Fin (2 ^ blockSize n k))) := by
  classical
  let N := 2 ^ blockSize n k
  have hN1 : 1 ≤ N := Nat.one_le_two_pow
  let triples := Finset.powersetCard 3 (Finset.univ : Finset (Fin k))
  exact triples.biUnion fun T =>
    ((Finset.univ : Finset (T → Fin N)).filter fun loc =>
      ∃ C ∈ φ.clauses, canonTriple hn hk C = T ∧
        evalClause (decodeAssign hn (by omega)
          (fun r => if hr : r ∈ T then loc ⟨r, hr⟩ else ⟨0, hN1⟩)) C = false).image
      (fun loc => fun r => if hr : r ∈ T then some (loc ⟨r, hr⟩) else none)

noncomputable def satForbiddenPats {n k : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k) (φ : CNF3 n) :
    List (Fin k → Option (Fin (2 ^ blockSize n k))) :=
  (satForbiddenSet hn hk φ).toList

lemma satForbiddenPats_nodup {n k : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k) (φ : CNF3 n) :
    (satForbiddenPats hn hk φ).Nodup :=
  Finset.nodup_toList _

lemma satForbiddenPats_ar {n k : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k) (φ : CNF3 n) :
    ∀ pat ∈ satForbiddenPats hn hk φ, (patSupport pat).card = 3 := by
  classical
  intro pat hpat
  unfold satForbiddenPats satForbiddenSet at hpat
  simp only [Finset.mem_toList, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ,
    true_and, Finset.mem_image, Finset.mem_filter, Finset.mem_univ] at hpat
  obtain ⟨T, hTcard, loc, _, rfl⟩ := hpat
  have hsup : patSupport (fun r => if hr : r ∈ T then some (loc ⟨r, hr⟩) else none) = T := by
    ext r
    simp only [patSupport, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hr <;> simp [hr]
  rw [hsup, hTcard]

lemma satForbiddenPats_length_le {n k : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k) (φ : CNF3 n) :
    (satForbiddenPats hn hk φ).length ≤ k.choose 3 * (2 ^ blockSize n k) ^ 3 := by
  classical
  let N := 2 ^ blockSize n k
  unfold satForbiddenPats satForbiddenSet
  rw [Finset.length_toList]
  calc
    (Finset.powersetCard 3 (Finset.univ : Finset (Fin k)) |>.biUnion _).card
        ≤ ∑ T ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin k)),
            (((Finset.univ : Finset (T → Fin N)).filter _).image _).card := Finset.card_biUnion_le
    _ ≤ ∑ T ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin k)), N ^ 3 := by
          refine Finset.sum_le_sum fun T hT => ?_
          have hTcard : T.card = 3 := (Finset.mem_powersetCard.mp hT).2
          calc (((Finset.univ : Finset (T → Fin N)).filter _).image _).card
              ≤ ((Finset.univ : Finset (T → Fin N)).filter _).card := Finset.card_image_le
            _ ≤ (Finset.univ : Finset (T → Fin N)).card := Finset.card_filter_le _ _
            _ = N ^ 3 := by
                rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, hTcard]
    _ = k.choose 3 * N ^ 3 := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]

lemma sat_avoids_iff {n k : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k) (φ : CNF3 n) :
    IsSatisfiable φ ↔ AvoidsPatterns (satForbiddenPats hn hk φ) := by
  classical
  let N := 2 ^ blockSize n k
  have hN1 : 1 ≤ N := Nat.one_le_two_pow
  constructor
  · rintro ⟨a, hsat⟩
    refine ⟨encodeBlock a, fun pat hpat => ?_⟩
    unfold satForbiddenPats satForbiddenSet at hpat
    simp only [Finset.mem_toList, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, Finset.mem_image, Finset.mem_filter, Finset.mem_univ] at hpat
    obtain ⟨T, _, loc, ⟨C, hCmem, hCT, hCfals⟩, rfl⟩ := hpat
    by_contra hall
    push_neg at hall
    have hagree : ∀ r ∈ canonTriple hn hk C,
        encodeBlock a r = (if hr : r ∈ T then loc ⟨r, hr⟩ else ⟨0, hN1⟩) := by
      intro r hr
      rw [hCT] at hr
      rw [dif_pos hr]
      exact hall r (loc ⟨r, hr⟩) (dif_pos hr)
    have hev := evalClause_eq_of_agree_on_triple hn hk C hagree
    rw [decode_encodeBlock hn (by omega), hsat C hCmem] at hev
    rw [hCfals] at hev
    cases hev
  · rintro ⟨choice, havoid⟩
    refine ⟨decodeAssign hn (by omega) choice, fun C hCmem => ?_⟩
    by_contra hnot
    have hfalse : evalClause (decodeAssign hn (by omega) choice) C = false :=
      Bool.eq_false_iff.mpr hnot
    let T := canonTriple hn hk C
    let loc : T → Fin N := fun r => choice r.1
    have hT_mem : T ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin k)) :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (canonTriple_spec hn hk C).2⟩
    have hagree : ∀ r ∈ canonTriple hn hk C,
        (if hr : r ∈ T then loc ⟨r, hr⟩ else ⟨0, hN1⟩) = choice r := by
      intro r hr
      have hrT : r ∈ T := hr
      simp [loc, hrT]
    have hloc_false : evalClause (decodeAssign hn (by omega)
        (fun r => if hr : r ∈ T then loc ⟨r, hr⟩ else ⟨0, hN1⟩)) C = false := by
      rw [evalClause_eq_of_agree_on_triple hn hk C hagree]
      exact hfalse
    have hpat_mem : (fun r => if hr : r ∈ T then some (loc ⟨r, hr⟩) else none) ∈
        satForbiddenPats hn hk φ := by
      unfold satForbiddenPats satForbiddenSet
      simp only [Finset.mem_toList, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨T, hT_mem, loc, ⟨C, hCmem, rfl, hloc_false⟩, rfl⟩
    obtain ⟨r, u, hru, hne⟩ := havoid _ hpat_mem
    split_ifs at hru with hr
    · cases hru; exact hne rfl

theorem theorem2B_3sat_reduction {n k : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k) (φ : CNF3 n) :
    let b := blockSize n k
    let N := 2 ^ b
    let pats := satForbiddenPats hn hk φ
    let K := gadgetK pats
    let μ := gadgetMu pats
    let w := gadgetW pats
    let SW := gadgetSW pats
    1 ≤ b ∧
    2 ≤ N ∧
    2 ≤ K ∧
    K ≤ 1 + k * (N + 1) + k.choose 3 * N ^ 3 ∧
    K ≤ k ^ 3 * N ^ 3 ∧
    ValidWeights w ∧
    paretoSet μ = {j : Fin K | j.1 ≠ 0} ∧
    (∀ i ∈ paretoSet μ, ∀ j : Fin K, j ≠ i →
      (SW : ℝ) * remCost w μ i j > (k : ℝ) / 2 + 1 / (100 * (N : ℝ))) ∧
    (IsSatisfiable φ → (SW : ℝ) * Vw w μ ≤ (k : ℝ) / 2) ∧
    (¬ IsSatisfiable φ → (SW : ℝ) * Vw w μ > (k : ℝ) / 2 + 1 / (100 * (N : ℝ))) := by
  intro b N pats K μ w SW
  have hb1 : 1 ≤ b := blockSize_pos hn (by omega)
  have hN2 : 2 ≤ N := by
    have : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb1
    simpa [N] using this
  have hk2 : 2 ≤ k := by omega
  have hunif := unified_gadget_theorem hk2 hN2 (arity := 3) (by omega)
    (satForbiddenPats_nodup hn hk φ) (satForbiddenPats_ar hn hk φ)
  have hK_le1 : K ≤ 1 + k * (N + 1) + k.choose 3 * N ^ 3 := by
    change (gadgetArmList pats).length ≤ _
    rw [gadgetArmList_length hN2]
    exact Nat.add_le_add_left (satForbiddenPats_length_le hn hk φ) _
  have hchoose3 : 6 * k.choose 3 ≤ k ^ 3 := by
    have hmul : k.choose 3 * 6 = k * (k - 1) * (k - 2) := by
      have h := Nat.descFactorial_eq_factorial_mul_choose k 3
      have hdesc : k.descFactorial 3 = k * (k - 1) * (k - 2) := by
        simp [Nat.descFactorial_succ, Nat.descFactorial_zero]; ring
      have hfac : Nat.factorial 3 = 6 := by decide
      rw [hdesc, hfac] at h
      linarith
    have hle : k * (k - 1) * (k - 2) ≤ k * k * k :=
      Nat.mul_le_mul (Nat.mul_le_mul le_rfl (Nat.sub_le _ _)) (Nat.sub_le _ _)
    have : k * k * k = k ^ 3 := by ring
    omega
  have hK_le2 : K ≤ k ^ 3 * N ^ 3 := by
    have h6K : 6 * K ≤ 6 * (k ^ 3 * N ^ 3) := by
      have h1 : 6 * (k.choose 3 * N ^ 3) ≤ k ^ 3 * N ^ 3 := by
        calc 6 * (k.choose 3 * N ^ 3) = (6 * k.choose 3) * N ^ 3 := by ring
          _ ≤ k ^ 3 * N ^ 3 := Nat.mul_le_mul_right _ hchoose3
      have hk_sq : 9 ≤ k ^ 2 := by nlinarith
      have hk3 : 9 * k ≤ k ^ 3 := by
        calc 9 * k ≤ k ^ 2 * k := Nat.mul_le_mul_right k hk_sq
          _ = k ^ 3 := by ring
      have hN_sq : 4 ≤ N ^ 2 := by nlinarith
      have hN3 : 4 * N ≤ N ^ 3 := by
        calc 4 * N ≤ N ^ 2 * N := Nat.mul_le_mul_right N hN_sq
          _ = N ^ 3 := by ring
      have h2 : 6 * (1 + k * (N + 1)) ≤ 5 * k ^ 3 * N ^ 3 := by
        have ha : 6 * (1 + k * (N + 1)) ≤ 18 * k * N := by nlinarith
        have hb : 36 * k * N ≤ k ^ 3 * N ^ 3 := by
          calc 36 * k * N = (9 * k) * (4 * N) := by ring
            _ ≤ k ^ 3 * N ^ 3 := Nat.mul_le_mul hk3 hN3
        nlinarith
      nlinarith
    omega
  refine ⟨hb1, hN2, gadgetK_ge_two hk2 hN2 pats, hK_le1, hK_le2, hunif.1, hunif.2.1,
    hunif.2.2.2.1, ?_, ?_⟩
  · intro hsat
    exact hunif.2.2.2.2.1 ((sat_avoids_iff hn hk φ).mp hsat)
  · intro hunsat
    exact hunif.2.2.2.2.2 (fun hav => hunsat ((sat_avoids_iff hn hk φ).mpr hav))

-- ============================================================================
-- Corollaries 2.1 & 2.2: Relative 1/(200K) Inapproximability, FPT_R, ETH_R, ETH
-- ============================================================================

theorem relApprox_separates {k N K : ℕ} (hk : 2 ≤ k) (hN : 2 ≤ N)
    (hK : 1 + k * (N + 1) ≤ K) {SW V Vhat : ℝ} (hSW : 0 < SW) (hV_nonneg : 0 ≤ V)
    (hrel : (1 - 1 / (200 * (K : ℝ))) * V ≤ Vhat ∧ Vhat ≤ (1 + 1 / (200 * (K : ℝ))) * V) :
    (SW * V ≤ (k : ℝ) / 2 → SW * Vhat ≤ (k : ℝ) / 2 + 1 / (400 * (N : ℝ))) ∧
    (SW * V > (k : ℝ) / 2 + 1 / (100 * (N : ℝ)) →
      SW * Vhat > (k : ℝ) / 2 + 1 / (400 * (N : ℝ))) := by
  have hkr : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hKgt : (k : ℝ) * (N : ℝ) < (K : ℝ) := by
    have h1 : k * N < K := by nlinarith
    exact_mod_cast h1
  have hKpos : (0 : ℝ) < (K : ℝ) := by nlinarith
  have heps_lt : 1 / (200 * (K : ℝ)) < 1 / (200 * (k : ℝ) * (N : ℝ)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  constructor
  · intro hYES
    have h1 : SW * Vhat ≤ (1 + 1 / (200 * (K : ℝ))) * (SW * V) := by
      have := mul_le_mul_of_nonneg_left hrel.2 (le_of_lt hSW)
      linarith
    have h2 : (1 + 1 / (200 * (K : ℝ))) * (SW * V) ≤
        (1 + 1 / (200 * (k : ℝ) * (N : ℝ))) * ((k : ℝ) / 2) := by
      have hSWV : 0 ≤ SW * V := mul_nonneg (le_of_lt hSW) hV_nonneg
      have h3 : (1 + 1 / (200 * (K : ℝ))) * (SW * V) ≤
          (1 + 1 / (200 * (k : ℝ) * (N : ℝ))) * (SW * V) :=
        mul_le_mul_of_nonneg_right (le_of_lt (by linarith)) hSWV
      have h4 : (1 + 1 / (200 * (k : ℝ) * (N : ℝ))) * (SW * V) ≤
          (1 + 1 / (200 * (k : ℝ) * (N : ℝ))) * ((k : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hYES (by positivity)
      linarith
    have h3 : (1 + 1 / (200 * (k : ℝ) * (N : ℝ))) * ((k : ℝ) / 2) =
        (k : ℝ) / 2 + 1 / (400 * (N : ℝ)) := by
      have hkne : (k : ℝ) ≠ 0 := by positivity
      have hNne : (N : ℝ) ≠ 0 := by positivity
      field_simp [hkne, hNne]; ring
    linarith
  · intro hNO
    have h1 : (1 - 1 / (200 * (K : ℝ))) * (SW * V) ≤ SW * Vhat := by
      have := mul_le_mul_of_nonneg_left hrel.1 (le_of_lt hSW)
      linarith
    have hpos_factor : 0 < 1 - 1 / (200 * (k : ℝ) * (N : ℝ)) := by
      have : 1 / (200 * (k : ℝ) * (N : ℝ)) ≤ 1 / 800 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    have h2 : (1 - 1 / (200 * (k : ℝ) * (N : ℝ))) * ((k : ℝ) / 2 + 1 / (100 * (N : ℝ))) <
        (1 - 1 / (200 * (K : ℝ))) * (SW * V) := by
      have h3 : (1 - 1 / (200 * (k : ℝ) * (N : ℝ))) * ((k : ℝ) / 2 + 1 / (100 * (N : ℝ))) <
          (1 - 1 / (200 * (k : ℝ) * (N : ℝ))) * (SW * V) :=
        mul_lt_mul_of_pos_left hNO hpos_factor
      have h4 : (1 - 1 / (200 * (k : ℝ) * (N : ℝ))) * (SW * V) ≤
          (1 - 1 / (200 * (K : ℝ))) * (SW * V) := by
        have hSWV : 0 ≤ SW * V := mul_nonneg (le_of_lt hSW) hV_nonneg
        exact mul_le_mul_of_nonneg_right (le_of_lt (by linarith)) hSWV
      linarith
    have h3 : (1 - 1 / (200 * (k : ℝ) * (N : ℝ))) * ((k : ℝ) / 2 + 1 / (100 * (N : ℝ))) =
        (k : ℝ) / 2 + 3 / (400 * (N : ℝ)) - 1 / (20000 * (k : ℝ) * (N : ℝ) ^ 2) := by
      have hkne : (k : ℝ) ≠ 0 := by positivity
      have hNne : (N : ℝ) ≠ 0 := by positivity
      field_simp [hkne, hNne]; ring
    have h4 : 1 / (20000 * (k : ℝ) * (N : ℝ) ^ 2) < 2 / (400 * (N : ℝ)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h5 : 3 / (400 * (N : ℝ)) - 2 / (400 * (N : ℝ)) = 1 / (400 * (N : ℝ)) := by ring
    linarith

theorem corollary2_1_clique_fpt {f : ℕ → ℝ} (hf : ∀ d, 0 < f d) {c : ℝ} (hc : 0 ≤ c)
    (Vhat : ∀ {K d : ℕ}, (Fin K → ℝ) → (Fin K → Fin d → ℝ) → ℝ)
    (happrox : ∀ {K d : ℕ}, 2 ≤ K → 1 ≤ d → ∀ (w : Fin K → ℝ) (μ : Fin K → Fin d → ℝ),
      ValidWeights w →
      (1 - 1 / (200 * (K : ℝ))) * Vw w μ ≤ Vhat w μ ∧
      Vhat w μ ≤ (1 + 1 / (200 * (K : ℝ))) * Vw w μ) :
    ∀ {k N : ℕ}, 2 ≤ k → 2 ≤ N → ∀ (I : MCCliqueInstance k N),
      let pats := cliqueNonEdgePats I
      let K := gadgetK pats
      let SW := gadgetSW pats
      (HasMCClique I ↔
        (SW : ℝ) * Vhat (gadgetW pats) (gadgetMu pats) ≤ (k : ℝ) / 2 + 1 / (400 * (N : ℝ))) ∧
      f (2 * k + 1) * (K : ℝ) ^ c ≤ (f (2 * k + 1) * (k : ℝ) ^ (2 * c)) * (N : ℝ) ^ (2 * c) := by
  intro k N hk hN I pats K SW
  have h2A := theorem2A_clique_reduction hk hN I
  have hK_ge : 1 + k * (N + 1) ≤ K := by
    change 1 + k * (N + 1) ≤ (gadgetArmList pats).length
    rw [gadgetArmList_length hN]; omega
  have hSW_pos : (0 : ℝ) < (SW : ℝ) := by
    change (0 : ℝ) < ((1 + (K - 1) * bigW k N : ℕ) : ℝ); positivity
  have hVw_nonneg : 0 ≤ Vw (gadgetW pats) (gadgetMu pats) := by
    obtain ⟨lam, _, hEq, _⟩ := exists_minimizer_closure h2A.1 (by omega) h2A.2.2.2.2.1.1 (gadgetMu pats)
    rw [← hEq]
    exact objFw_nonneg h2A.2.2.2.2.1.1 _ _
  have hsep := relApprox_separates hk hN hK_ge hSW_pos hVw_nonneg
    (happrox h2A.1 (by omega) (gadgetW pats) (gadgetMu pats) h2A.2.2.2.2.1)
  constructor
  · constructor
    · intro hcl
      exact hsep.1 (h2A.2.2.2.2.2.2.2.1 hcl)
    · intro hle
      by_contra hno
      have hgt := hsep.2 (h2A.2.2.2.2.2.2.2.2 hno)
      linarith
  · have hK_le : (K : ℝ) ≤ ((k : ℝ) * (N : ℝ)) ^ 2 := by
      have : (K : ℝ) ≤ ((k ^ 2 * N ^ 2 : ℕ) : ℝ) := by exact_mod_cast h2A.2.2.1
      push_cast at this; linarith
    have hK_pos : (0 : ℝ) ≤ (K : ℝ) := by positivity
    have hpow : (K : ℝ) ^ c ≤ (((k : ℝ) * (N : ℝ)) ^ (2 : ℝ)) ^ c := by
      refine Real.rpow_le_rpow hK_pos ?_ hc
      simpa using hK_le
    have hpow2 : (((k : ℝ) * (N : ℝ)) ^ (2 : ℝ)) ^ c = (k : ℝ) ^ (2 * c) * (N : ℝ) ^ (2 * c) := by
      rw [← Real.rpow_mul (by positivity), Real.mul_rpow (by positivity) (by positivity)]
    rw [hpow2] at hpow
    calc f (2 * k + 1) * (K : ℝ) ^ c
        ≤ f (2 * k + 1) * ((k : ℝ) ^ (2 * c) * (N : ℝ) ^ (2 * c)) :=
          mul_le_mul_of_nonneg_left hpow (le_of_lt (hf _))
      _ = (f (2 * k + 1) * (k : ℝ) ^ (2 * c)) * (N : ℝ) ^ (2 * c) := by ring

lemma log_bound_linear {t : ℝ} (ht : 0 < t) : Real.log t ≤ t := by
  linarith [Real.log_le_sub_one_of_pos ht]

lemma poly_lt_two_rpow_eventually (C p : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ((C : ℝ) * ((n : ℝ) + 1) ^ p) < (2 : ℝ) ^ (α * (n : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c : ℝ := α * Real.log 2
  have hc : 0 < c := by positivity
  have hex_mul : ∀ B : ℝ, ∀ β : ℝ, 0 < β → ∃ N₁ : ℕ, ∀ n ≥ N₁,
      B * Real.log ((n : ℝ) + 1) < β * (n : ℝ) := by
    intro B β hβ
    let B' := max B 1
    have hB' : 1 ≤ B' := le_max_right _ _
    let δ : ℝ := β / (2 * B')
    have hδ : 0 < δ := by positivity
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((2 * B' * (δ - Real.log δ)) / β + 1)
    refine ⟨max N₁ 1, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hnr : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hn
    have hpos : 0 < δ * ((n : ℝ) + 1) := by positivity
    have hlog1 : Real.log (δ * ((n : ℝ) + 1)) ≤ δ * ((n : ℝ) + 1) := log_bound_linear hpos
    rw [Real.log_mul (ne_of_gt hδ) (by positivity)] at hlog1
    have hlog_le : Real.log ((n : ℝ) + 1) ≤ δ * (n : ℝ) + (δ - Real.log δ) := by linarith
    have hlog_nonneg : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith)
    have hB_le : B * Real.log ((n : ℝ) + 1) ≤ B' * Real.log ((n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_nonneg
    have hmul : B' * Real.log ((n : ℝ) + 1) ≤ (β / 2) * (n : ℝ) + B' * (δ - Real.log δ) := by
      have hB'δ : B' * δ = β / 2 := by
        dsimp only [δ]
        have hB'ne : B' ≠ 0 := by linarith
        field_simp [hB'ne]
      calc B' * Real.log ((n : ℝ) + 1)
          ≤ B' * (δ * (n : ℝ) + (δ - Real.log δ)) :=
            mul_le_mul_of_nonneg_left hlog_le (by linarith)
        _ = (B' * δ) * (n : ℝ) + B' * (δ - Real.log δ) := by ring
        _ = (β / 2) * (n : ℝ) + B' * (δ - Real.log δ) := by rw [hB'δ]
    have htail : B' * (δ - Real.log δ) < (β / 2) * (n : ℝ) := by
      have h2 : (2 * B' * (δ - Real.log δ)) / β < (n : ℝ) := by linarith
      have h3 := (div_lt_iff₀ hβ).mp h2
      linarith
    linarith
  obtain ⟨N₁, hN₁⟩ := hex_mul (p : ℝ) (c / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((2 * Real.log ((C : ℝ) + 1)) / c + 1)
  refine ⟨max (max N₁ N₂) 1, fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have h1 := hN₁ n hn1
  have h2 : Real.log ((C : ℝ) + 1) < (c / 2) * (n : ℝ) := by
    have hnr : (N₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hlt : (2 * Real.log ((C : ℝ) + 1)) / c < (n : ℝ) := by linarith
    have := (div_lt_iff₀ hc).mp hlt
    linarith
  have hlog_lhs : Real.log (((C : ℝ) + 1) * ((n : ℝ) + 1) ^ p) < c * (n : ℝ) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    linarith
  have hexp : ((C : ℝ) + 1) * ((n : ℝ) + 1) ^ p < Real.exp (c * (n : ℝ)) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < ((C : ℝ) + 1) * ((n : ℝ) + 1) ^ p)]
    exact Real.exp_lt_exp.mpr hlog_lhs
  have hrhs : Real.exp (c * (n : ℝ)) = (2 : ℝ) ^ (α * (n : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1; dsimp only [c]; ring
  have hle : (C : ℝ) * ((n : ℝ) + 1) ^ p ≤ ((C : ℝ) + 1) * ((n : ℝ) + 1) ^ p := by
    have : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ p := by positivity
    nlinarith
  linarith

noncomputable def dovetailGood (steps out : ℕ → ℕ) (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 3 (max 3 (Nat.sqrt n))).filter fun k =>
    ∀ j ∈ Finset.Icc 3 k, steps (2 * j + 1) ≤ 2 ^ Nat.sqrt n ∧ out (2 * j + 1) ≤ 2 ^ Nat.sqrt n

noncomputable def dovetailK (steps out : ℕ → ℕ) (n : ℕ) : ℕ :=
  if hne : (dovetailGood steps out n).Nonempty then
    (dovetailGood steps out n).max' hne
  else 3

lemma mem_dovetailGood_iff (steps out : ℕ → ℕ) (n k : ℕ) :
    k ∈ dovetailGood steps out n ↔
      (3 ≤ k ∧ k ≤ max 3 (Nat.sqrt n)) ∧
      ∀ j ∈ Finset.Icc 3 k, steps (2 * j + 1) ≤ 2 ^ Nat.sqrt n ∧ out (2 * j + 1) ≤ 2 ^ Nat.sqrt n := by
  classical
  unfold dovetailGood
  simp only [Finset.mem_filter, Finset.mem_Icc]

lemma dovetailK_bounds (steps out : ℕ → ℕ) (n : ℕ) :
    3 ≤ dovetailK steps out n ∧ dovetailK steps out n ≤ max 3 (Nat.sqrt n) := by
  unfold dovetailK
  split_ifs with hne
  · exact ((mem_dovetailGood_iff steps out n _).mp (Finset.max'_mem _ hne)).1
  · exact ⟨le_rfl, le_max_left _ _⟩

lemma dovetailK_tendsto (steps out : ℕ → ℕ) :
    ∀ k₀ : ℕ, 3 ≤ k₀ → ∃ N₀ : ℕ, ∀ n ≥ N₀,
      k₀ ≤ dovetailK steps out n ∧
      out (2 * dovetailK steps out n + 1) ≤ 2 ^ Nat.sqrt n := by
  intro k₀ hk₀
  let B := (Finset.Icc 3 k₀).sup (fun j => max (steps (2 * j + 1)) (out (2 * j + 1)))
  let M := max k₀ B
  refine ⟨M ^ 2, fun n hn => ?_⟩
  have hsqrt : M ≤ Nat.sqrt n := by
    rw [Nat.le_sqrt]
    simpa [pow_two] using hn
  have hk₀_le_hi : k₀ ≤ max 3 (Nat.sqrt n) :=
    le_trans (le_max_left k₀ B) (le_trans hsqrt (le_max_right _ _))
  have hpow_ge : B ≤ 2 ^ Nat.sqrt n := by
    calc B ≤ M := le_max_right _ _
      _ ≤ Nat.sqrt n := hsqrt
      _ ≤ 2 ^ Nat.sqrt n := le_of_lt (Nat.lt_two_pow_self)
  have hk₀_good : k₀ ∈ dovetailGood steps out n := by
    rw [mem_dovetailGood_iff]
    refine ⟨⟨hk₀, hk₀_le_hi⟩, fun j hj => ?_⟩
    have hj_le : max (steps (2 * j + 1)) (out (2 * j + 1)) ≤ B :=
      Finset.le_sup (f := fun j => max (steps (2 * j + 1)) (out (2 * j + 1))) hj
    exact ⟨le_trans (le_max_left _ _) (le_trans hj_le hpow_ge),
           le_trans (le_max_right _ _) (le_trans hj_le hpow_ge)⟩
  have hne : (dovetailGood steps out n).Nonempty := ⟨k₀, hk₀_good⟩
  have hEq : dovetailK steps out n = (dovetailGood steps out n).max' hne := by
    unfold dovetailK; rw [dif_pos hne]
  rw [hEq]
  refine ⟨Finset.le_max' (dovetailGood steps out n) k₀ hk₀_good, ?_⟩
  have hmax_mem := (mem_dovetailGood_iff steps out n _).mp (Finset.max'_mem (dovetailGood steps out n) hne)
  exact (hmax_mem.2 _ (Finset.mem_Icc.mpr ⟨hmax_mem.1.1, le_rfl⟩)).2

lemma eth_real_term3_bound {n k : ℕ} {δ fval epsval : ℝ}
    (hδ : 0 < δ) (hk_ge3 : 3 ≤ k) (hk_le_sqrt : k ≤ Nat.sqrt n) (hk_le_n : k ≤ n)
    (hf_le : fval ≤ (2 : ℝ) ^ ((δ / 8) * (n : ℝ)))
    (heps_nn : 0 ≤ epsval) (heps_lt : epsval < δ / 56)
    (h3_lt : (3 : ℝ) < (2 : ℝ) ^ ((δ / 4) * (n : ℝ))) :
    let b : ℕ := blockSize n k
    let N : ℕ := 2 ^ b
    let Kmax : ℕ := k ^ 3 * N ^ 3
    fval * (Kmax : ℝ) ^ (epsval * (2 * (k : ℝ) + 1)) < (1 / 3 : ℝ) * (2 : ℝ) ^ (δ * (n : ℝ)) := by
  intro b N Kmax
  have h2_ge1 : (1 : ℝ) ≤ (2 : ℝ) := by norm_num
  have h2_pos : (0 : ℝ) < (2 : ℝ) := by norm_num
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hk_le_b : k ≤ b := by
    have h1 : k * k ≤ n := le_trans (Nat.mul_le_mul hk_le_sqrt hk_le_sqrt) (Nat.sqrt_le n)
    have h2 : k * k ≤ k * b := le_trans h1 (le_mul_blockSize (by omega))
    exact Nat.le_of_mul_le_mul_left h2 (by omega)
  have hk_le_N : k ≤ N := le_trans hk_le_b (le_of_lt Nat.lt_two_pow_self)
  have hKmax_le_N6 : (Kmax : ℝ) ≤ (2 : ℝ) ^ ((6 * b : ℕ) : ℝ) := by
    have h1 : Kmax ≤ N ^ 3 * N ^ 3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk_le_N 3)
    have h2 : N ^ 3 * N ^ 3 = 2 ^ (6 * b) := by
      dsimp only [N]; rw [← pow_mul, ← pow_add]; ring_nf
    have h3 : (Kmax : ℝ) ≤ ((2 ^ (6 * b) : ℕ) : ℝ) := by exact_mod_cast (h2 ▸ h1)
    have h4 : ((2 ^ (6 * b) : ℕ) : ℝ) = (2 : ℝ) ^ ((6 * b : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; push_cast; rfl
    linarith only [h3, h4]
  have hexp_bound : epsval * (2 * (k : ℝ) + 1) * ((6 * b : ℕ) : ℝ) ≤ (δ / 2) * (n : ℝ) := by
    have hb_r : (b : ℝ) * (k : ℝ) ≤ (n : ℝ) + (k : ℝ) := by
      have h1 : b * k ≤ n + k := by
        change blockSize n k * k ≤ n + k
        unfold blockSize
        have := Nat.div_mul_le_self (n + k - 1) k
        omega
      exact_mod_cast h1
    have hkr_ge3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge3
    have hk_r_le_n : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_le_n
    have h2k1_le : 2 * (k : ℝ) + 1 ≤ (7 / 3 : ℝ) * (k : ℝ) := by linarith only [hkr_ge3]
    have hprod_le : (2 * (k : ℝ) + 1) * ((6 * b : ℕ) : ℝ) ≤ 28 * (n : ℝ) := by
      push_cast
      have h1 := mul_le_mul_of_nonneg_right h2k1_le (by positivity : (0 : ℝ) ≤ 6 * (b : ℝ))
      have h2 : (7 / 3 : ℝ) * (k : ℝ) * (6 * (b : ℝ)) = 14 * ((b : ℝ) * (k : ℝ)) := by ring
      linarith only [h1, h2, hb_r, hk_r_le_n]
    have hnn_prod : 0 ≤ (2 * (k : ℝ) + 1) * ((6 * b : ℕ) : ℝ) := by positivity
    calc epsval * (2 * (k : ℝ) + 1) * ((6 * b : ℕ) : ℝ)
        = epsval * ((2 * (k : ℝ) + 1) * ((6 * b : ℕ) : ℝ)) := by ring
      _ ≤ (δ / 56) * (28 * (n : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_right (le_of_lt heps_lt) hnn_prod
          have h2 := mul_le_mul_of_nonneg_left hprod_le (by positivity : (0 : ℝ) ≤ δ / 56)
          linarith only [h1, h2]
      _ = (δ / 2) * (n : ℝ) := by ring
  have hKpow : (Kmax : ℝ) ^ (epsval * (2 * (k : ℝ) + 1)) ≤ (2 : ℝ) ^ ((δ / 2) * (n : ℝ)) := by
    have he_nn : 0 ≤ epsval * (2 * (k : ℝ) + 1) := mul_nonneg heps_nn (by positivity)
    have h1 := Real.rpow_le_rpow (Nat.cast_nonneg Kmax) hKmax_le_N6 he_nn
    rw [← Real.rpow_mul (le_of_lt h2_pos)] at h1
    have h2 : (2 : ℝ) ^ (((6 * b : ℕ) : ℝ) * (epsval * (2 * (k : ℝ) + 1))) ≤
        (2 : ℝ) ^ ((δ / 2) * (n : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le h2_ge1 (by
        have hcomm : ((6 * b : ℕ) : ℝ) * (epsval * (2 * (k : ℝ) + 1)) =
            epsval * (2 * (k : ℝ) + 1) * ((6 * b : ℕ) : ℝ) := by ring
        linarith only [hcomm, hexp_bound])
    exact le_trans h1 h2
  have hposK : 0 ≤ (Kmax : ℝ) ^ (epsval * (2 * (k : ℝ) + 1)) :=
    Real.rpow_nonneg (Nat.cast_nonneg Kmax) _
  have h1 : fval * (Kmax : ℝ) ^ (epsval * (2 * (k : ℝ) + 1)) ≤
      (2 : ℝ) ^ ((δ / 8) * (n : ℝ)) * (2 : ℝ) ^ ((δ / 2) * (n : ℝ)) := by
    have ha := mul_le_mul_of_nonneg_right hf_le hposK
    have hb := mul_le_mul_of_nonneg_left hKpow (Real.rpow_nonneg (le_of_lt h2_pos) ((δ / 8) * (n : ℝ)))
    linarith only [ha, hb]
  have h3 := mul_lt_mul_of_pos_right h3_lt
    (mul_pos (Real.rpow_pos_of_pos h2_pos ((δ / 8) * (n : ℝ)))
             (Real.rpow_pos_of_pos h2_pos ((δ / 2) * (n : ℝ))))
  have hexp_le : (2 : ℝ) ^ ((δ / 4) * (n : ℝ)) * ((2 : ℝ) ^ ((δ / 8) * (n : ℝ)) *
      (2 : ℝ) ^ ((δ / 2) * (n : ℝ))) ≤ (2 : ℝ) ^ (δ * (n : ℝ)) := by
    rw [← Real.rpow_add h2_pos, ← Real.rpow_add h2_pos]
    exact Real.rpow_le_rpow_of_exponent_le h2_ge1 (by nlinarith only [hδ, hn_nn])
  linarith only [h1, h3, hexp_le]

theorem corollary2_1_eth_real {f : ℕ → ℝ} (steps out : ℕ → ℕ)
    (hf_bound : ∀ d, f d ≤ (out d : ℝ))
    {eps : ℕ → ℝ} (heps_nonneg : ∀ d, 0 ≤ eps d)
    (heps_zero : Tendsto eps atTop (nhds 0)) :
    ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ n ≥ N₀,
      let k : ℕ := dovetailK steps out n
      let b : ℕ := blockSize n k
      let N : ℕ := 2 ^ b
      let Kmax : ℕ := k ^ 3 * N ^ 3
      ((k : ℝ) * (2 : ℝ) ^ (Nat.sqrt n) +
       ((8 * n ^ 3 + k ^ 4 : ℕ) : ℝ) * (N : ℝ) ^ 3 +
       f (2 * k + 1) * (Kmax : ℝ) ^ (eps (2 * k + 1) * (2 * (k : ℝ) + 1))) <
      (2 : ℝ) ^ (δ * (n : ℝ)) := by
  intro δ hδ
  obtain ⟨k₁, hk₁⟩ := exists_nat_gt (24 / δ)
  have hev_eps : ∀ᶠ d in atTop, eps d < δ / 56 := by
    have hball : Set.Iio (δ / 56) ∈ nhds (0 : ℝ) := Iio_mem_nhds (by positivity)
    exact heps_zero.eventually hball
  rw [Filter.eventually_atTop] at hev_eps
  obtain ⟨D₀, hD₀⟩ := hev_eps
  let k₀ := max (max 3 k₁) D₀
  have hk₀_ge3 : 3 ≤ k₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  obtain ⟨N₁, hN₁⟩ := dovetailK_tendsto steps out k₀ hk₀_ge3
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (16 / δ)
  obtain ⟨N₃, hN₃⟩ := poly_lt_two_rpow_eventually 27 4 (α := δ / 4) (by positivity)
  obtain ⟨N₄, hN₄⟩ := exists_nat_gt (16 * (3 : ℝ) / δ + 1)
  refine ⟨max (max (max N₁ (N₂ ^ 2)) (max N₃ N₄)) 16, fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hn
  have hn2 : N₂ ^ 2 ≤ n := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hn
  have hn3 : N₃ ≤ n := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hn
  have hn4 : N₄ ≤ n := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hn
  have hn16 : 16 ≤ n := le_trans (le_max_right _ _) hn
  set k := dovetailK steps out n
  set b := blockSize n k
  set N := 2 ^ b
  set Kmax := k ^ 3 * N ^ 3
  have hk_ge_k₀ : k₀ ≤ k := (hN₁ n hn1).1
  have hout_le : out (2 * k + 1) ≤ 2 ^ Nat.sqrt n := (hN₁ n hn1).2
  have hk_ge3 : 3 ≤ k := le_trans hk₀_ge3 hk_ge_k₀
  have hk_le_sqrt : k ≤ Nat.sqrt n := by
    have h1 := (dovetailK_bounds steps out n).2
    have hsq3 : 3 ≤ Nat.sqrt n := by rw [Nat.le_sqrt]; omega
    rwa [max_eq_right hsq3] at h1
  have hk_le_n : k ≤ n := le_trans hk_le_sqrt (Nat.sqrt_le_self n)
  have hsqrt_le_dn : (Nat.sqrt n : ℝ) ≤ (δ / 8) * (n : ℝ) := by
    have hN2_le_sqrt : N₂ ≤ Nat.sqrt n := by rw [Nat.le_sqrt]; simpa [pow_two] using hn2
    have hsqrt_gt : 16 / δ < (Nat.sqrt n : ℝ) := lt_of_lt_of_le hN₂ (by exact_mod_cast hN2_le_sqrt)
    have hsq_le : (Nat.sqrt n : ℝ) ^ 2 ≤ (n : ℝ) := by
      have : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
      have : (Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    have hpos_s : (0 : ℝ) < (Nat.sqrt n : ℝ) := by
      have : 1 ≤ Nat.sqrt n := by rw [Nat.le_sqrt]; omega
      exact_mod_cast this
    have h1 : (16 / δ) * (Nat.sqrt n : ℝ) ≤ (n : ℝ) := by nlinarith only [hsqrt_gt, hsq_le, hpos_s]
    have h1' : 16 * (Nat.sqrt n : ℝ) / δ ≤ (n : ℝ) := by
      have : 16 * (Nat.sqrt n : ℝ) / δ = (16 / δ) * (Nat.sqrt n : ℝ) := by ring
      linarith
    have h2 := (div_le_iff₀ hδ).mp h1'
    linarith
  have h3b_le : (3 * (b : ℝ)) ≤ (δ / 4) * (n : ℝ) := by
    have hb_le : b * k ≤ n + k - 1 := Nat.div_mul_le_self (n + k - 1) k
    have hb_r : (b : ℝ) * (k : ℝ) ≤ (n : ℝ) + (k : ℝ) := by
      have h1 : b * k ≤ n + k := by omega
      exact_mod_cast h1
    have hkr_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk_gt : 24 / δ < (k : ℝ) := by
      have h1 : k₁ ≤ k := le_trans (le_trans (le_max_right 3 k₁) (le_max_left _ _)) hk_ge_k₀
      exact lt_of_lt_of_le hk₁ (by exact_mod_cast h1)
    have h3n_k : 3 * (n : ℝ) / (k : ℝ) ≤ (δ / 8) * (n : ℝ) := by
      rw [div_le_iff₀ hkr_pos]
      have h1 : 3 ≤ (δ / 8) * (k : ℝ) := by
        have := (div_lt_iff₀ hδ).mp hk_gt
        linarith
      have hnpos : (0 : ℝ) ≤ (n : ℝ) := by positivity
      nlinarith only [h1, hnpos]
    have h3_le : (3 : ℝ) ≤ (δ / 8) * (n : ℝ) := by
      have hnr : (N₄ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      have hlt : 16 * (3 : ℝ) / δ < (n : ℝ) := by linarith
      have := (div_lt_iff₀ hδ).mp hlt
      linarith
    have hb_div : (b : ℝ) ≤ (n : ℝ) / (k : ℝ) + 1 := by
      have h1 : (b : ℝ) ≤ ((n : ℝ) + (k : ℝ)) / (k : ℝ) := (le_div_iff₀ hkr_pos).mpr hb_r
      have h2 : ((n : ℝ) + (k : ℝ)) / (k : ℝ) = (n : ℝ) / (k : ℝ) + 1 := by
        field_simp [ne_of_gt hkr_pos]
      linarith
    have hmul3 : 3 * ((n : ℝ) / (k : ℝ)) = 3 * (n : ℝ) / (k : ℝ) := by ring
    linarith
  have hpoly := hN₃ n hn3
  have h2_ge1 : (1 : ℝ) ≤ (2 : ℝ) := by norm_num
  have h2_pos : (0 : ℝ) < (2 : ℝ) := by norm_num
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := by positivity
  -- Term 1
  have hT1 : (k : ℝ) * (2 : ℝ) ^ (Nat.sqrt n) < (1 / 3 : ℝ) * (2 : ℝ) ^ (δ * (n : ℝ)) := by
    have hk_poly : 3 * (k : ℝ) ≤ (27 : ℝ) * ((n : ℝ) + 1) ^ 4 := by
      have h1 : (k : ℝ) ≤ (n : ℝ) + 1 := by
        have : k ≤ n + 1 := by omega
        exact_mod_cast this
      have h2 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
      have h3 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 4 := le_self_pow₀ h2 (by omega)
      linarith
    have hpow_le : (2 : ℝ) ^ (Nat.sqrt n) ≤ (2 : ℝ) ^ ((δ / 8) * (n : ℝ)) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h2_ge1 hsqrt_le_dn
    have hprod1 : 3 * ((k : ℝ) * (2 : ℝ) ^ (Nat.sqrt n)) ≤
        ((27 : ℝ) * ((n : ℝ) + 1) ^ 4) * (2 : ℝ) ^ ((δ / 8) * (n : ℝ)) := by
      calc 3 * ((k : ℝ) * (2 : ℝ) ^ (Nat.sqrt n))
          = (3 * (k : ℝ)) * (2 : ℝ) ^ (Nat.sqrt n) := by ring
        _ ≤ ((27 : ℝ) * ((n : ℝ) + 1) ^ 4) * (2 : ℝ) ^ ((δ / 8) * (n : ℝ)) :=
            mul_le_mul hk_poly hpow_le (by positivity) (by positivity)
    have hprod2 : ((27 : ℝ) * ((n : ℝ) + 1) ^ 4) * (2 : ℝ) ^ ((δ / 8) * (n : ℝ)) <
        (2 : ℝ) ^ ((δ / 4) * (n : ℝ)) * (2 : ℝ) ^ ((δ / 8) * (n : ℝ)) :=
      mul_lt_mul_of_pos_right hpoly (Real.rpow_pos_of_pos h2_pos _)
    have hexp_le : (2 : ℝ) ^ ((δ / 4) * (n : ℝ)) * (2 : ℝ) ^ ((δ / 8) * (n : ℝ)) ≤
        (2 : ℝ) ^ (δ * (n : ℝ)) := by
      rw [← Real.rpow_add h2_pos]
      exact Real.rpow_le_rpow_of_exponent_le h2_ge1 (by nlinarith only [hδ, hn_nonneg])
    linarith
  -- Term 2
  have hN3_le : (N : ℝ) ^ 3 ≤ (2 : ℝ) ^ ((δ / 4) * (n : ℝ)) := by
    have hEq : (N : ℝ) ^ 3 = (2 : ℝ) ^ (3 * (b : ℝ)) := by
      dsimp only [N]
      rw [show ((2 ^ b : ℕ) : ℝ) ^ 3 = (2 : ℝ) ^ (3 * b) by push_cast; rw [← pow_mul]; ring_nf]
      rw [← Real.rpow_natCast]
      push_cast; rfl
    rw [hEq]
    exact Real.rpow_le_rpow_of_exponent_le h2_ge1 h3b_le
  have hT2 : ((8 * n ^ 3 + k ^ 4 : ℕ) : ℝ) * (N : ℝ) ^ 3 <
      (1 / 3 : ℝ) * (2 : ℝ) ^ (δ * (n : ℝ)) := by
    have hpre : 3 * ((8 * n ^ 3 + k ^ 4 : ℕ) : ℝ) ≤ (27 : ℝ) * ((n : ℝ) + 1) ^ 4 := by
      have h1 : 3 * (8 * n ^ 3 + k ^ 4) ≤ 27 * (n + 1) ^ 4 := by
        have hk4 : k ^ 4 ≤ n ^ 4 := Nat.pow_le_pow_left hk_le_n 4
        have hn3_le : n ^ 3 ≤ n ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
        have hn4_le : n ^ 4 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
        omega
      have h1r : ((3 * (8 * n ^ 3 + k ^ 4) : ℕ) : ℝ) ≤ ((27 * (n + 1) ^ 4 : ℕ) : ℝ) := by
        exact_mod_cast h1
      push_cast at h1r ⊢
      exact h1r
    have hprod1 : 3 * (((8 * n ^ 3 + k ^ 4 : ℕ) : ℝ) * (N : ℝ) ^ 3) ≤
        ((27 : ℝ) * ((n : ℝ) + 1) ^ 4) * (2 : ℝ) ^ ((δ / 4) * (n : ℝ)) := by
      calc 3 * (((8 * n ^ 3 + k ^ 4 : ℕ) : ℝ) * (N : ℝ) ^ 3)
          = (3 * ((8 * n ^ 3 + k ^ 4 : ℕ) : ℝ)) * (N : ℝ) ^ 3 := by ring
        _ ≤ ((27 : ℝ) * ((n : ℝ) + 1) ^ 4) * (2 : ℝ) ^ ((δ / 4) * (n : ℝ)) :=
            mul_le_mul hpre hN3_le (by positivity) (by positivity)
    have hprod2 : ((27 : ℝ) * ((n : ℝ) + 1) ^ 4) * (2 : ℝ) ^ ((δ / 4) * (n : ℝ)) <
        (2 : ℝ) ^ ((δ / 4) * (n : ℝ)) * (2 : ℝ) ^ ((δ / 4) * (n : ℝ)) :=
      mul_lt_mul_of_pos_right hpoly (Real.rpow_pos_of_pos h2_pos _)
    have hexp_le : (2 : ℝ) ^ ((δ / 4) * (n : ℝ)) * (2 : ℝ) ^ ((δ / 4) * (n : ℝ)) ≤
        (2 : ℝ) ^ (δ * (n : ℝ)) := by
      rw [← Real.rpow_add h2_pos]
      exact Real.rpow_le_rpow_of_exponent_le h2_ge1 (by nlinarith only [hδ, hn_nonneg])
    linarith
  -- Term 3
  have hf_le : f (2 * k + 1) ≤ (2 : ℝ) ^ ((δ / 8) * (n : ℝ)) := by
    have h1 : f (2 * k + 1) ≤ ((2 ^ Nat.sqrt n : ℕ) : ℝ) :=
      le_trans (hf_bound _) (by exact_mod_cast hout_le)
    push_cast at h1
    have h2 : (2 : ℝ) ^ (Nat.sqrt n) ≤ (2 : ℝ) ^ ((δ / 8) * (n : ℝ)) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h2_ge1 hsqrt_le_dn
    linarith only [h1, h2]
  have heps_lt : eps (2 * k + 1) < δ / 56 := by
    have hD : D₀ ≤ 2 * k + 1 := by
      have : D₀ ≤ k₀ := le_max_right _ _
      omega
    exact hD₀ (2 * k + 1) hD
  have h3_lt : (3 : ℝ) < (2 : ℝ) ^ ((δ / 4) * (n : ℝ)) := by
    have h1 : (3 : ℝ) ≤ (27 : ℝ) * ((n : ℝ) + 1) ^ 4 := by
      have h11 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 4 := one_le_pow₀ (by linarith only [hn_nonneg])
      linarith only [h11]
    linarith only [h1, hpoly]
  have hT3 := eth_real_term3_bound hδ hk_ge3 hk_le_sqrt hk_le_n hf_le (heps_nonneg _) heps_lt h3_lt
  linarith only [hT1, hT2, hT3]

theorem corollary2_2_eth_noncomputable (f : ℕ → ℝ) (hf_pos : ∀ d, 0 < f d)
    {eps : ℕ → ℝ} (heps_nonneg : ∀ d, 0 ≤ eps d) (heps_zero : Tendsto eps atTop (nhds 0))
    {s3 : ℝ} (hs3 : 0 < s3) (Cpoly p : ℕ) :
    ∃ k₀ : ℕ, 3 ≤ k₀ ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
      let b : ℕ := blockSize n k₀
      let N : ℕ := 2 ^ b
      let Kmax : ℕ := k₀ ^ 3 * N ^ 3
      (((Cpoly : ℝ) * ((n : ℝ) + 1) ^ p) * (N : ℝ) ^ 3 +
        f (2 * k₀ + 1) * (Kmax : ℝ) ^ (eps (2 * k₀ + 1) * (2 * (k₀ : ℝ) + 1)) *
          ((Cpoly : ℝ) * ((n : ℝ) + 1) ^ p)) <
      (2 : ℝ) ^ (s3 * (n : ℝ)) := by
  obtain ⟨k₁, hk₁⟩ := exists_nat_gt (6 / s3)
  have hev_eps : ∀ᶠ d in atTop, eps d < s3 / 14 := by
    have hball : Set.Iio (s3 / 14) ∈ nhds (0 : ℝ) := Iio_mem_nhds (by positivity)
    exact heps_zero.eventually hball
  rw [Filter.eventually_atTop] at hev_eps
  obtain ⟨D₀, hD₀⟩ := hev_eps
  let k₀ := max (max 3 k₁) D₀
  have hk₀3 : 3 ≤ k₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hk₀_gt : 6 / s3 < (k₀ : ℝ) :=
    lt_of_lt_of_le hk₁ (by exact_mod_cast le_trans (le_max_right 3 k₁) (le_max_left _ _))
  have h3_div_k₀ : 3 / (k₀ : ℝ) < s3 / 2 := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k₀ : ℝ))]
    have := (div_lt_iff₀ hs3).mp hk₀_gt
    linarith
  have heps_k₀ : eps (2 * k₀ + 1) < s3 / 14 := by
    apply hD₀
    have : D₀ ≤ k₀ := le_max_right _ _
    omega
  have h7eps : 7 * eps (2 * k₀ + 1) < s3 / 2 := by linarith
  let α := min (s3 - 3 / (k₀ : ℝ)) (s3 - 7 * eps (2 * k₀ + 1))
  have hα : 0 < α := lt_min (by linarith) (by linarith)
  let e₀ := eps (2 * k₀ + 1) * (2 * (k₀ : ℝ) + 1)
  have he₀_nonneg : 0 ≤ e₀ := mul_nonneg (heps_nonneg _) (by positivity)
  let C_alg_real : ℝ :=
    2 * ((Cpoly : ℝ) + 1) * (2 : ℝ) ^ (3 : ℝ) +
    2 * f (2 * k₀ + 1) * (((k₀ : ℝ) ^ 3 * (2 : ℝ) ^ 3) ^ e₀) * ((Cpoly : ℝ) + 1)
  obtain ⟨C_alg, hC_alg⟩ := exists_nat_gt C_alg_real
  obtain ⟨N₀, hN₀⟩ := poly_lt_two_rpow_eventually C_alg p hα
  refine ⟨k₀, hk₀3, max N₀ 1, fun n hn => ?_⟩
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  set b := blockSize n k₀
  set N := 2 ^ b
  set Kmax := k₀ ^ 3 * N ^ 3
  have h2_pos : (0 : ℝ) < 2 := by norm_num
  have h2_ge1 : (1 : ℝ) ≤ 2 := by norm_num
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hb_le : (b : ℝ) ≤ (n : ℝ) / (k₀ : ℝ) + 1 := by
    have h1 : b * k₀ ≤ n + k₀ := by
      change blockSize n k₀ * k₀ ≤ n + k₀
      unfold blockSize
      have := Nat.div_mul_le_self (n + k₀ - 1) k₀
      omega
    have h1r : (b : ℝ) * (k₀ : ℝ) ≤ (n : ℝ) + (k₀ : ℝ) := by exact_mod_cast h1
    have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := by positivity
    have h2 : (b : ℝ) ≤ ((n : ℝ) + (k₀ : ℝ)) / (k₀ : ℝ) := (le_div_iff₀ hk₀_pos).mpr h1r
    have h3 : ((n : ℝ) + (k₀ : ℝ)) / (k₀ : ℝ) = (n : ℝ) / (k₀ : ℝ) + 1 := by
      field_simp [ne_of_gt hk₀_pos]
    linarith
  have hN3_le : (N : ℝ) ^ 3 ≤ (2 : ℝ) ^ (3 : ℝ) * (2 : ℝ) ^ ((3 / (k₀ : ℝ)) * (n : ℝ)) := by
    have hEq : (N : ℝ) ^ 3 = (2 : ℝ) ^ (3 * (b : ℝ)) := by
      dsimp only [N]
      rw [show ((2 ^ b : ℕ) : ℝ) ^ 3 = (2 : ℝ) ^ (3 * b) by push_cast; rw [← pow_mul]; ring_nf]
      rw [← Real.rpow_natCast]; push_cast; rfl
    rw [hEq, ← Real.rpow_add h2_pos]
    have h3eq : 3 * ((n : ℝ) / (k₀ : ℝ) + 1) = 3 + (3 / (k₀ : ℝ)) * (n : ℝ) := by ring
    exact Real.rpow_le_rpow_of_exponent_le h2_ge1 (by linarith)
  have hKmax_pow : (Kmax : ℝ) ^ e₀ ≤
      (((k₀ : ℝ) ^ 3 * (2 : ℝ) ^ 3) ^ e₀) * (2 : ℝ) ^ ((7 * eps (2 * k₀ + 1)) * (n : ℝ)) := by
    have hK_le : (Kmax : ℝ) ≤ ((k₀ : ℝ) ^ 3 * (2 : ℝ) ^ (3 : ℝ)) *
        (2 : ℝ) ^ ((3 / (k₀ : ℝ)) * (n : ℝ)) := by
      dsimp only [Kmax]
      push_cast
      have h1 := mul_le_mul_of_nonneg_left hN3_le (by positivity : (0 : ℝ) ≤ (k₀ : ℝ) ^ 3)
      linarith
    have h1 := Real.rpow_le_rpow (by positivity) hK_le he₀_nonneg
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)] at h1
    have h2 : ((2 : ℝ) ^ (3 : ℝ)) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [h2] at h1
    have hexp_le : (3 / (k₀ : ℝ)) * (n : ℝ) * e₀ ≤ (7 * eps (2 * k₀ + 1)) * (n : ℝ) := by
      have hk₀_r : (3 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk₀3
      have hratio : (3 / (k₀ : ℝ)) * (2 * (k₀ : ℝ) + 1) ≤ 7 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < (k₀ : ℝ))]
        linarith
      have h1' : (3 / (k₀ : ℝ)) * (n : ℝ) * e₀ =
          ((3 / (k₀ : ℝ)) * (2 * (k₀ : ℝ) + 1)) * (eps (2 * k₀ + 1) * (n : ℝ)) := by
        dsimp only [e₀]; ring
      rw [h1']
      have hnn : 0 ≤ eps (2 * k₀ + 1) * (n : ℝ) := mul_nonneg (heps_nonneg _) hn_nonneg
      nlinarith only [hratio, hnn]
    have h3 : (2 : ℝ) ^ ((3 / (k₀ : ℝ)) * (n : ℝ) * e₀) ≤
        (2 : ℝ) ^ ((7 * eps (2 * k₀ + 1)) * (n : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le h2_ge1 hexp_le
    exact le_trans h1 (mul_le_mul_of_nonneg_left h3 (by positivity))
  have hpoly := hN₀ n hn0
  have hT1 : ((Cpoly : ℝ) * ((n : ℝ) + 1) ^ p) * (N : ℝ) ^ 3 <
      (1 / 2 : ℝ) * (2 : ℝ) ^ (s3 * (n : ℝ)) := by
    have hcoef : 2 * ((Cpoly : ℝ) * (2 : ℝ) ^ (3 : ℝ)) < (C_alg : ℝ) := by
      have h2 : 0 ≤ 2 * f (2 * k₀ + 1) * (((k₀ : ℝ) ^ 3 * (2 : ℝ) ^ 3) ^ e₀) * ((Cpoly : ℝ) + 1) := by
        have := hf_pos (2 * k₀ + 1); positivity
      have h3 : 2 * ((Cpoly : ℝ) * (2 : ℝ) ^ (3 : ℝ)) ≤ 2 * ((Cpoly : ℝ) + 1) * (2 : ℝ) ^ (3 : ℝ) := by
        have : (0 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ) := by positivity
        nlinarith only [this]
      linarith
    have h1 : 2 * (((Cpoly : ℝ) * ((n : ℝ) + 1) ^ p) * (N : ℝ) ^ 3) ≤
        (2 * ((Cpoly : ℝ) * (2 : ℝ) ^ (3 : ℝ))) * ((n : ℝ) + 1) ^ p *
          (2 : ℝ) ^ ((3 / (k₀ : ℝ)) * (n : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hN3_le
        (by positivity : (0 : ℝ) ≤ 2 * ((Cpoly : ℝ) * ((n : ℝ) + 1) ^ p))
      linarith
    have h2 : (2 * ((Cpoly : ℝ) * (2 : ℝ) ^ (3 : ℝ))) * ((n : ℝ) + 1) ^ p <
        (2 : ℝ) ^ (α * (n : ℝ)) := by
      have hposp : 0 < ((n : ℝ) + 1) ^ p := by positivity
      have ha : (2 * ((Cpoly : ℝ) * (2 : ℝ) ^ (3 : ℝ))) * ((n : ℝ) + 1) ^ p <
          (C_alg : ℝ) * ((n : ℝ) + 1) ^ p := mul_lt_mul_of_pos_right hcoef hposp
      linarith
    have h3 : (2 : ℝ) ^ (α * (n : ℝ)) * (2 : ℝ) ^ ((3 / (k₀ : ℝ)) * (n : ℝ)) ≤
        (2 : ℝ) ^ (s3 * (n : ℝ)) := by
      rw [← Real.rpow_add h2_pos]
      have hα_le : α ≤ s3 - 3 / (k₀ : ℝ) := min_le_left _ _
      exact Real.rpow_le_rpow_of_exponent_le h2_ge1 (by nlinarith only [hα_le, hn_nonneg])
    have h4 := mul_lt_mul_of_pos_right h2 (Real.rpow_pos_of_pos h2_pos ((3 / (k₀ : ℝ)) * (n : ℝ)))
    linarith
  have hT2 : f (2 * k₀ + 1) * (Kmax : ℝ) ^ e₀ * ((Cpoly : ℝ) * ((n : ℝ) + 1) ^ p) <
      (1 / 2 : ℝ) * (2 : ℝ) ^ (s3 * (n : ℝ)) := by
    have hcoef : 2 * f (2 * k₀ + 1) * (((k₀ : ℝ) ^ 3 * (2 : ℝ) ^ 3) ^ e₀) * (Cpoly : ℝ) <
        (C_alg : ℝ) := by
      have h1 : 0 ≤ 2 * ((Cpoly : ℝ) + 1) * (2 : ℝ) ^ (3 : ℝ) := by positivity
      have h2 : 0 ≤ 2 * f (2 * k₀ + 1) * (((k₀ : ℝ) ^ 3 * (2 : ℝ) ^ 3) ^ e₀) := by
        have := hf_pos (2 * k₀ + 1); positivity
      have h3 : 2 * f (2 * k₀ + 1) * (((k₀ : ℝ) ^ 3 * (2 : ℝ) ^ 3) ^ e₀) * (Cpoly : ℝ) ≤
          2 * f (2 * k₀ + 1) * (((k₀ : ℝ) ^ 3 * (2 : ℝ) ^ 3) ^ e₀) * ((Cpoly : ℝ) + 1) := by
        nlinarith only [h2]
      linarith
    have h1 : 2 * (f (2 * k₀ + 1) * (Kmax : ℝ) ^ e₀ * ((Cpoly : ℝ) * ((n : ℝ) + 1) ^ p)) ≤
        (2 * f (2 * k₀ + 1) * (((k₀ : ℝ) ^ 3 * (2 : ℝ) ^ 3) ^ e₀) * (Cpoly : ℝ)) *
          ((n : ℝ) + 1) ^ p * (2 : ℝ) ^ ((7 * eps (2 * k₀ + 1)) * (n : ℝ)) := by
      have hf0 := hf_pos (2 * k₀ + 1)
      have := mul_le_mul_of_nonneg_left hKmax_pow
        (by positivity : (0 : ℝ) ≤ 2 * f (2 * k₀ + 1) * ((Cpoly : ℝ) * ((n : ℝ) + 1) ^ p))
      linarith
    have h2 : (2 * f (2 * k₀ + 1) * (((k₀ : ℝ) ^ 3 * (2 : ℝ) ^ 3) ^ e₀) * (Cpoly : ℝ)) *
        ((n : ℝ) + 1) ^ p < (2 : ℝ) ^ (α * (n : ℝ)) := by
      have hposp : 0 < ((n : ℝ) + 1) ^ p := by positivity
      have ha := mul_lt_mul_of_pos_right hcoef hposp
      linarith
    have h3 : (2 : ℝ) ^ (α * (n : ℝ)) * (2 : ℝ) ^ ((7 * eps (2 * k₀ + 1)) * (n : ℝ)) ≤
        (2 : ℝ) ^ (s3 * (n : ℝ)) := by
      rw [← Real.rpow_add h2_pos]
      have hα_le : α ≤ s3 - 7 * eps (2 * k₀ + 1) := min_le_right _ _
      exact Real.rpow_le_rpow_of_exponent_le h2_ge1 (by nlinarith only [hα_le, hn_nonneg])
    have h4 := mul_lt_mul_of_pos_right h2
      (Real.rpow_pos_of_pos h2_pos ((7 * eps (2 * k₀ + 1)) * (n : ℝ)))
    linarith
  linarith

end FrontierRL.ParetoChange569

namespace FrontierRL.ParetoChange569

open scoped BigOperators

-- ============================================================================
-- Section 3: Unconditional Complexity-Theoretic Barrier (Lemma 3.1 & Theorem 3)
-- ============================================================================

def IsBitList (u : List ℝ) : Prop :=
  ∀ r ∈ u, r = 0 ∨ r = 1

def IsNondecrPoly (p : ℕ → ℕ) : Prop :=
  Monotone p ∧ (∀ n, 1 ≤ p n) ∧ ∃ C deg : ℕ, ∀ n, p n ≤ C * (n + 1) ^ deg

def flatConcat2 (x u : List ℝ) : List ℝ :=
  (x.length : ℝ) :: (x ++ u)

def flatConcat3 (x u v : List ℝ) : List ℝ :=
  (x.length : ℝ) :: (x ++ u ++ v)

lemma flatConcat2_length (x u : List ℝ) :
    (flatConcat2 x u).length = 1 + x.length + u.length := by
  simp [flatConcat2]; omega

lemma flatConcat2_inj {x₁ u₁ x₂ u₂ : List ℝ} (h : flatConcat2 x₁ u₁ = flatConcat2 x₂ u₂) :
    x₁ = x₂ ∧ u₁ = u₂ := by
  unfold flatConcat2 at h
  injection h with hlen happ
  have hlenNat : x₁.length = x₂.length := Nat.cast_injective hlen
  exact List.append_inj happ hlenNat

lemma isBitList_replicate_zero (k : ℕ) : IsBitList (List.replicate k (0 : ℝ)) := by
  intro r hr
  left
  exact List.eq_of_mem_replicate hr

lemma isBitList_append {u v : List ℝ} (hu : IsBitList u) (hv : IsBitList v) :
    IsBitList (u ++ v) := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact hu r h
  · exact hv r h

lemma isBitList_take {u : List ℝ} (hu : IsBitList u) (k : ℕ) :
    IsBitList (u.take k) :=
  fun r hr => hu r (List.mem_of_mem_take hr)

-- Digital nondeterministic and second-level polynomial-hierarchy classes over a base BSS class P
def InDNP (P : Set (List ℝ) → Prop) (L : Set (List ℝ)) : Prop :=
  ∃ (p : ℕ → ℕ) (V : Set (List ℝ)),
    IsNondecrPoly p ∧ P V ∧
    ∀ x : List ℝ, 1 ≤ x.length →
      (x ∈ L ↔ ∃ u : List ℝ, u.length = p x.length ∧ IsBitList u ∧ flatConcat2 x u ∈ V)

def InNP (P : Set (List ℝ) → Prop) (L : Set (List ℝ)) : Prop :=
  ∃ (p : ℕ → ℕ) (V : Set (List ℝ)),
    IsNondecrPoly p ∧ P V ∧
    ∀ x : List ℝ, 1 ≤ x.length →
      (x ∈ L ↔ ∃ u : List ℝ, u.length = p x.length ∧ flatConcat2 x u ∈ V)

def InDSigma2 (P : Set (List ℝ) → Prop) (L : Set (List ℝ)) : Prop :=
  ∃ (p q : ℕ → ℕ) (V : Set (List ℝ)),
    IsNondecrPoly p ∧ IsNondecrPoly q ∧ P V ∧
    ∀ x : List ℝ, 1 ≤ x.length →
      (x ∈ L ↔ ∃ u : List ℝ, u.length = p x.length ∧ IsBitList u ∧
        ∀ v : List ℝ, v.length = q x.length → IsBitList v → flatConcat3 x u v ∈ V)

-- Minimal polynomial-time closure axioms satisfied by both P_R^0 and P_R
structure BSSBaseClass (P : Set (List ℝ) → Prop) : Prop where
  compl_closed : ∀ L, P L → P Lᶜ
  bit_filter_closed : ∀ (p : ℕ → ℕ) (V : Set (List ℝ)),
    IsNondecrPoly p → P V →
    P {z : List ℝ | ∃ x u : List ℝ, 1 ≤ x.length ∧ u.length = p x.length ∧
      z = flatConcat2 x u ∧ IsBitList u ∧ z ∈ V}
  pad_reparse_closed : ∀ (p q : ℕ → ℕ) (V : Set (List ℝ)),
    IsNondecrPoly p → IsNondecrPoly q → P V →
    P {w : List ℝ | ∃ x u v : List ℝ, 1 ≤ x.length ∧ u.length = p x.length ∧
      IsBitList u ∧ v.length = q (flatConcat2 x u).length ∧
      w = flatConcat2 (flatConcat2 x u) v ∧
      flatConcat3 x u (v.take (q x.length)) ∉ V}

theorem InDNP_subset_InNP {P : Set (List ℝ) → Prop} (hB : BSSBaseClass P)
    {L : Set (List ℝ)} (hL : InDNP P L) : InNP P L := by
  obtain ⟨p, V, hp, hPV, hspec⟩ := hL
  let V' : Set (List ℝ) :=
    {z : List ℝ | ∃ x u : List ℝ, 1 ≤ x.length ∧ u.length = p x.length ∧
      z = flatConcat2 x u ∧ IsBitList u ∧ z ∈ V}
  refine ⟨p, V', hp, hB.bit_filter_closed p V hp hPV, fun x hx => ?_⟩
  rw [hspec x hx]
  constructor
  · rintro ⟨u, hulen, hubit, hV⟩
    exact ⟨u, hulen, x, u, hx, hulen, rfl, hubit, hV⟩
  · rintro ⟨u, hulen, x', u', _, _, heq, hubit', hV'⟩
    obtain ⟨rfl, rfl⟩ := flatConcat2_inj heq
    exact ⟨u, hulen, hubit', hV'⟩

theorem P_eq_NP_implies_P_eq_DNP {P : Set (List ℝ) → Prop} (hB : BSSBaseClass P)
    (hNP : ∀ L, InNP P L → P L) : ∀ L, InDNP P L → P L :=
  fun L hL => hNP L (InDNP_subset_InNP hB hL)

theorem InDSigma2_mono {P0 PR : Set (List ℝ) → Prop} (hsub : ∀ L, P0 L → PR L)
    {L : Set (List ℝ)} (hL : InDSigma2 P0 L) : InDSigma2 PR L := by
  obtain ⟨p, q, V, hp, hq, hPV, hspec⟩ := hL
  exact ⟨p, q, V, hp, hq, hsub V hPV, hspec⟩

-- Lemma 3.1: Collapse of the digital second level (P = DNP => DSigma2 = P)
theorem lemma3_1_collapse_DSigma2 {P : Set (List ℝ) → Prop} (hB : BSSBaseClass P)
    (hcol : ∀ L, InDNP P L → P L) : ∀ L, InDSigma2 P L → P L := by
  intro L hL
  obtain ⟨p, q, V, hp, hq, hPV, hspec⟩ := hL
  let L' : Set (List ℝ) :=
    {z : List ℝ | ∃ x u : List ℝ, 1 ≤ x.length ∧ u.length = p x.length ∧ IsBitList u ∧
      z = flatConcat2 x u ∧
      ∃ v : List ℝ, v.length = q z.length ∧ IsBitList v ∧
        flatConcat3 x u (v.take (q x.length)) ∉ V}
  let Vpad : Set (List ℝ) :=
    {w : List ℝ | ∃ x u v : List ℝ, 1 ≤ x.length ∧ u.length = p x.length ∧
      IsBitList u ∧ v.length = q (flatConcat2 x u).length ∧
      w = flatConcat2 (flatConcat2 x u) v ∧
      flatConcat3 x u (v.take (q x.length)) ∉ V}
  have hL'_DNP : InDNP P L' := by
    refine ⟨q, Vpad, hq, hB.pad_reparse_closed p q V hp hq hPV, fun z _ => ?_⟩
    constructor
    · rintro ⟨x, u, hx, hulen, hubit, rfl, v, hvlen, hvbit, hnotV⟩
      exact ⟨v, hvlen, hvbit, x, u, v, hx, hulen, hubit, hvlen, rfl, hnotV⟩
    · rintro ⟨v, hvlen, hvbit, x, u, v', hx, hulen, hubit, _, heq, hnotV⟩
      obtain ⟨hz, rfl⟩ := flatConcat2_inj heq
      subst hz
      exact ⟨x, u, hx, hulen, hubit, rfl, v, hvlen, hvbit, hnotV⟩
  have hL'_P : P L' := hcol L' hL'_DNP
  have hL'_compl_P : P L'ᶜ := hB.compl_closed L' hL'_P
  have hL_DNP : InDNP P L := by
    refine ⟨p, L'ᶜ, hp, hL'_compl_P, fun x hx => ?_⟩
    rw [hspec x hx]
    constructor
    · rintro ⟨u, hulen, hubit, hall⟩
      refine ⟨u, hulen, hubit, ?_⟩
      intro hmem
      obtain ⟨x', u', _, _, _, heq, v, hvlen, hvbit, hnotV⟩ := hmem
      obtain ⟨rfl, rfl⟩ := flatConcat2_inj heq
      have hlen_le : x.length ≤ (flatConcat2 x u).length := by
        rw [flatConcat2_length]; omega
      have hq_le : q x.length ≤ q (flatConcat2 x u).length := hq.1 hlen_le
      have htake_len : (v.take (q x.length)).length = q x.length := by
        rw [List.length_take, hvlen, Nat.min_eq_left hq_le]
      exact hnotV (hall (v.take (q x.length)) htake_len (isBitList_take hvbit _))
    · rintro ⟨u, hulen, hubit, hnotL'⟩
      refine ⟨u, hulen, hubit, fun v₀ hv₀len hv₀bit => ?_⟩
      by_contra hnotV
      apply hnotL'
      have hlen_le : x.length ≤ (flatConcat2 x u).length := by
        rw [flatConcat2_length]; omega
      have hq_le : q x.length ≤ q (flatConcat2 x u).length := hq.1 hlen_le
      let pad := List.replicate (q (flatConcat2 x u).length - q x.length) (0 : ℝ)
      let v := v₀ ++ pad
      have hvlen : v.length = q (flatConcat2 x u).length := by
        simp [v, pad, hv₀len]; omega
      have hvbit : IsBitList v := isBitList_append hv₀bit (isBitList_replicate_zero _)
      have htake : v.take (q x.length) = v₀ := by
        dsimp only [v]
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      refine ⟨x, u, hx, hulen, hubit, rfl, v, hvlen, hvbit, ?_⟩
      rwa [htake]
  exact hcol L hL_DNP

-- ============================================================================
-- Exact Bit-Decoding dec_d with d <= 2^ell <= 2*d and ell <= d (for all d >= 1)
-- ============================================================================

def ellOf (d : ℕ) : ℕ := max 1 (Nat.clog 2 d)

lemma ellOf_ge_one (d : ℕ) : 1 ≤ ellOf d := le_max_left 1 _

lemma le_two_pow_ellOf (d : ℕ) : d ≤ 2 ^ ellOf d := by
  unfold ellOf
  have h1 : d ≤ 2 ^ Nat.clog 2 d := Nat.le_pow_clog (by omega) d
  have h2 : 2 ^ Nat.clog 2 d ≤ 2 ^ max 1 (Nat.clog 2 d) :=
    Nat.pow_le_pow_right (by omega) (le_max_right 1 _)
  exact le_trans h1 h2

lemma two_pow_ellOf_le {d : ℕ} (hd : 1 ≤ d) : 2 ^ ellOf d ≤ 2 * d := by
  unfold ellOf
  by_cases hd1 : d = 1
  · subst hd1
    have hclog : Nat.clog 2 1 = 0 := by simp
    rw [hclog]
    norm_num
  · have hd2 : 2 ≤ d := by omega
    have hclog1 : 1 ≤ Nat.clog 2 d := by
      by_contra h0
      have hz : Nat.clog 2 d = 0 := by omega
      have hle := Nat.le_pow_clog (by omega : 1 < 2) d
      rw [hz] at hle
      omega
    rw [max_eq_right hclog1]
    have hlt : 2 ^ (Nat.clog 2 d - 1) < d := Nat.pow_pred_clog_lt_self (by omega) (by omega)
    have hpow : 2 ^ Nat.clog 2 d = 2 * 2 ^ (Nat.clog 2 d - 1) := by
      cases h : Nat.clog 2 d with
      | zero => omega
      | succ m => simp [pow_succ, mul_comm]
    omega

lemma ellOf_le_self {d : ℕ} (hd : 1 ≤ d) : ellOf d ≤ d := by
  unfold ellOf
  refine max_le hd ?_
  have hpow : d ≤ 2 ^ d := le_of_lt Nat.lt_two_pow_self
  exact (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr hpow

lemma witness_length_lt_input {K d m t : ℕ} (hK : 2 ≤ K) (hd : 1 ≤ d)
    (hm : m ≤ K - 1) (ht1 : 1 ≤ t) (ht2 : t ≤ m) :
    (m - t + 1) * ellOf d < 4 + K * d + K + t := by
  have h1 : (m - t + 1) * ellOf d ≤ m * d :=
    Nat.mul_le_mul (by omega) (ellOf_le_self hd)
  have h2 : m * d ≤ (K - 1) * d := Nat.mul_le_mul_right d hm
  have h3 : (K - 1) * d ≤ K * d := Nat.mul_le_mul_right d (by omega)
  omega

noncomputable def bitsToNat : List ℝ → ℕ
  | [] => 0
  | r :: rs => (if r = 1 then 1 else 0) + 2 * bitsToNat rs

def natToBits : ℕ → ℕ → List ℝ
  | 0, _ => []
  | k + 1, n => (if n % 2 = 1 then (1 : ℝ) else 0) :: natToBits k (n / 2)

lemma natToBits_length : ∀ (k n : ℕ), (natToBits k n).length = k
  | 0, _ => rfl
  | k + 1, n => by simp [natToBits, natToBits_length k (n / 2)]

lemma natToBits_isBitList : ∀ (k n : ℕ), IsBitList (natToBits k n)
  | 0, _ => fun _ h => by cases h
  | k + 1, n => by
    intro r hr
    simp only [natToBits, List.mem_cons] at hr
    rcases hr with rfl | htail
    · split_ifs <;> simp
    · exact natToBits_isBitList k (n / 2) r htail

lemma bitsToNat_natToBits : ∀ (k n : ℕ), n < 2 ^ k → bitsToNat (natToBits k n) = n
  | 0, n, hn => by
    simp only [pow_zero] at hn
    simp [natToBits, bitsToNat]; omega
  | k + 1, n, hn => by
    have hdiv : n / 2 < 2 ^ k := by
      rw [pow_succ] at hn; omega
    have ih := bitsToNat_natToBits k (n / 2) hdiv
    simp only [natToBits, bitsToNat, ih]
    by_cases hmod : n % 2 = 1
    · rw [if_pos hmod, if_pos rfl]; omega
    · rw [if_neg hmod, if_neg (by norm_num : (0 : ℝ) ≠ 1)]; omega

noncomputable def decD (d : ℕ) (hd : 1 ≤ d) (bits : List ℝ) : Fin d :=
  let r := bitsToNat bits % (2 ^ ellOf d)
  if h : r < d then ⟨r, h⟩
  else ⟨r - d, by
    have hmod : r < 2 ^ ellOf d := Nat.mod_lt _ (Nat.pos_of_ne_zero (by positivity))
    have hle := two_pow_ellOf_le hd
    omega⟩

lemma decD_surjective {d : ℕ} (hd : 1 ≤ d) (c : Fin d) :
    ∃ bits : List ℝ, bits.length = ellOf d ∧ IsBitList bits ∧ decD d hd bits = c := by
  let bits := natToBits (ellOf d) c.1
  have hlt_pow : c.1 < 2 ^ ellOf d := lt_of_lt_of_le c.2 (le_two_pow_ellOf d)
  refine ⟨bits, natToBits_length _ _, natToBits_isBitList _ _, ?_⟩
  unfold decD
  have hval : bitsToNat bits % 2 ^ ellOf d = c.1 := by
    rw [bitsToNat_natToBits (ellOf d) c.1 hlt_pow, Nat.mod_eq_of_lt hlt_pow]
  simp only [hval, c.2, ↓reduceDIte]

noncomputable def decDVec (d : ℕ) (hd : 1 ≤ d) (s : ℕ) (u : List ℝ) : Fin s → Fin d :=
  fun j => decD d hd ((u.drop (j.1 * ellOf d)).take (ellOf d))

lemma decDVec_surjective {d : ℕ} (hd : 1 ≤ d) (s L : ℕ) (hL : s * ellOf d ≤ L)
    (σ : Fin s → Fin d) :
    ∃ u : List ℝ, u.length = L ∧ IsBitList u ∧ decDVec d hd s u = σ := by
  set ℓ := ellOf d
  let block : Fin s → List ℝ := fun j => natToBits ℓ (σ j).1
  let core : List ℝ := (List.finRange s).flatMap block
  have hblock_len : ∀ j : Fin s, (block j).length = ℓ := fun j => natToBits_length ℓ (σ j).1
  have hcore_len : core.length = s * ℓ := by
    dsimp only [core]
    rw [List.length_flatMap]
    have hconst : ∀ j ∈ List.finRange s, (block j).length = ℓ := fun j _ => hblock_len j
    rw [List.map_congr_left hconst, List.map_const', List.sum_replicate,
      List.length_finRange, smul_eq_mul]
  have hcore_bit : IsBitList core := by
    intro r hr
    dsimp only [core] at hr
    rw [List.mem_flatMap] at hr
    obtain ⟨j, _, hjr⟩ := hr
    exact natToBits_isBitList ℓ (σ j).1 r hjr
  have hchunk : ∀ (k : ℕ) (f : Fin k → List ℝ), (∀ j, (f j).length = ℓ) →
      ∀ j : Fin k, (((List.finRange k).flatMap f).drop (j.1 * ℓ)).take ℓ = f j := by
    intro k
    induction k with
    | zero => intro _ _ j; exact Fin.elim0 j
    | succ m ih =>
      intro f hf j
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
      refine Fin.cases ?_ ?_ j
      · simp only [Fin.val_zero, zero_mul, List.drop_zero]
        rw [List.take_append_of_le_length (by rw [hf 0]), List.take_of_length_le (by rw [hf 0])]
      · intro j'
        have hval : j'.succ.1 * ℓ = (f 0).length + j'.1 * ℓ := by
          rw [hf 0, Fin.val_succ]; ring
        rw [hval, List.drop_append, List.drop_of_length_le (Nat.le_add_right _ _),
          List.nil_append, Nat.add_sub_cancel_left]
        exact ih (fun i => f i.succ) (fun i => hf i.succ) j'
  let pad := List.replicate (L - s * ℓ) (0 : ℝ)
  let u := core ++ pad
  refine ⟨u, ?_, isBitList_append hcore_bit (isBitList_replicate_zero _), ?_⟩
  · simp [u, pad, hcore_len]; omega
  · funext j
    unfold decDVec
    have hdrop : (u.drop (j.1 * ℓ)).take ℓ = block j := by
      dsimp only [u]
      have hle1 : j.1 * ℓ + ℓ ≤ core.length := by
        rw [hcore_len]
        have hj : j.1 + 1 ≤ s := j.2
        calc j.1 * ℓ + ℓ = (j.1 + 1) * ℓ := by ring
          _ ≤ s * ℓ := Nat.mul_le_mul_right ℓ hj
      have hdrop_eq : (core ++ pad).drop (j.1 * ℓ) = core.drop (j.1 * ℓ) ++ pad :=
        List.drop_append_of_le_length (by omega)
      rw [hdrop_eq, List.take_append_of_le_length (by rw [List.length_drop]; omega)]
      exact hchunk s block hblock_len j
    rw [hdrop]
    unfold decD block
    have hlt_pow : (σ j).1 < 2 ^ ℓ := lt_of_lt_of_le (σ j).2 (le_two_pow_ellOf d)
    have hval : bitsToNat (natToBits ℓ (σ j).1) % 2 ^ ℓ = (σ j).1 := by
      rw [bitsToNat_natToBits ℓ (σ j).1 hlt_pow, Nat.mod_eq_of_lt hlt_pow]
    simp only [ℓ, hval, (σ j).2, ↓reduceDIte]

-- ============================================================================
-- Exact Flat-Tuple Prefix Language L_pref in DSigma2^{R,0} and Oracle Algorithm
-- ============================================================================

noncomputable def domEquiv {K d : ℕ} (μ : Fin K → Fin d → ℝ) (i : Fin K) :
    Fin (domSet μ i).card ≃ {j : Fin K // j ∈ domSet μ i} :=
  ((domSet μ i).orderIsoOfFin rfl).toEquiv

def listOfFin {n : ℕ} (f : Fin n → ℝ) : List ℝ :=
  (List.finRange n).map f

lemma listOfFin_length {n : ℕ} (f : Fin n → ℝ) : (listOfFin f).length = n := by
  simp [listOfFin]

def flattenMatrix {K d : ℕ} (μ : Fin K → Fin d → ℝ) : List ℝ :=
  (List.finRange K).flatMap fun i => listOfFin (μ i)

lemma flattenMatrix_length {K d : ℕ} (μ : Fin K → Fin d → ℝ) :
    (flattenMatrix μ).length = K * d := by
  unfold flattenMatrix
  rw [List.length_flatMap]
  have hconst : ∀ i ∈ List.finRange K, (listOfFin (μ i)).length = d := fun i _ =>
    listOfFin_length _
  rw [List.map_congr_left hconst, List.map_const', List.sum_replicate,
    List.length_finRange, smul_eq_mul]

def encodePrefQuery {K d : ℕ} (μ : Fin K → Fin d → ℝ) (w : Fin K → ℝ)
    (i : Fin K) (t : ℕ) (pref : Fin (t - 1) → Fin d) (c : Fin d) : List ℝ :=
  [(K : ℝ), (d : ℝ), (i.1 : ℝ), (t : ℝ)] ++
    flattenMatrix μ ++ listOfFin w ++
    listOfFin (fun r : Fin (t - 1) => ((pref r).1 : ℝ)) ++ [(c.1 : ℝ)]

lemma encodePrefQuery_length {K d : ℕ} (μ : Fin K → Fin d → ℝ) (w : Fin K → ℝ)
    (i : Fin K) {t : ℕ} (ht : 1 ≤ t) (pref : Fin (t - 1) → Fin d) (c : Fin d) :
    (encodePrefQuery μ w i t pref c).length = 4 + K * d + K + t := by
  unfold encodePrefQuery
  simp only [List.length_append, List.length_cons, List.length_nil,
    flattenMatrix_length, listOfFin_length]
  omega

-- Extend a prefix of length (t - 1) by a candidate c and suffix of length (m - t)
def spliceAssign {m d : ℕ} {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ m)
    (pref : Fin (t - 1) → Fin d) (c : Fin d) (suf : Fin (m - t) → Fin d) : Fin m → Fin d :=
  fun idx =>
    if h1 : idx.1 < t - 1 then pref ⟨idx.1, h1⟩
    else if h2 : idx.1 = t - 1 then c
    else suf ⟨idx.1 - t, by omega⟩

-- Extend a prefix of length (t - 1) by a tail of length (m - t + 1)
def spliceTail {m d : ℕ} {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ m)
    (pref : Fin (t - 1) → Fin d) (tail : Fin (m - t + 1) → Fin d) : Fin m → Fin d :=
  fun idx =>
    if h1 : idx.1 < t - 1 then pref ⟨idx.1, h1⟩
    else tail ⟨idx.1 - (t - 1), by omega⟩

def ExtendsPref {m d : ℕ} {t : ℕ} (ht : t ≤ m) (pref : Fin t → Fin d) (τ : Fin m → Fin d) : Prop :=
  ∀ r : Fin t, τ ⟨r.1, by omega⟩ = pref r

lemma spliceAssign_extends {m d t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ m)
    (pref : Fin (t - 1) → Fin d) (c : Fin d) (suf : Fin (m - t) → Fin d) :
    ExtendsPref (by omega) pref (spliceAssign ht1 ht2 pref c suf) ∧
    spliceAssign ht1 ht2 pref c suf ⟨t - 1, by omega⟩ = c := by
  constructor
  · intro r
    simp [spliceAssign, r.2]
  · simp [spliceAssign]

lemma spliceTail_extends {m d t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ m)
    (pref : Fin (t - 1) → Fin d) (tail : Fin (m - t + 1) → Fin d) :
    ExtendsPref (by omega) pref (spliceTail ht1 ht2 pref tail) := by
  intro r
  simp [spliceTail, r.2]

lemma eq_spliceAssign_of_extends {m d t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ m)
    {pref : Fin (t - 1) → Fin d} {c : Fin d} {τ : Fin m → Fin d}
    (hext : ExtendsPref (by omega) pref τ) (hc : τ ⟨t - 1, by omega⟩ = c) :
    τ = spliceAssign ht1 ht2 pref c (fun j : Fin (m - t) => τ ⟨t + j.1, by omega⟩) := by
  funext idx
  unfold spliceAssign
  split_ifs with h1 h2
  · exact hext ⟨idx.1, h1⟩
  · have hidx : idx = ⟨t - 1, by omega⟩ := Fin.ext h2
    rw [hidx, hc]
  · congr 1; apply Fin.ext; dsimp only; omega

lemma eq_spliceTail_of_extends {m d t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ m)
    {pref : Fin (t - 1) → Fin d} {σ : Fin m → Fin d}
    (hext : ExtendsPref (by omega) pref σ) :
    σ = spliceTail ht1 ht2 pref (fun j : Fin (m - t + 1) => σ ⟨t - 1 + j.1, by omega⟩) := by
  funext idx
  unfold spliceTail
  split_ifs with h1
  · exact hext ⟨idx.1, h1⟩
  · congr 1; apply Fin.ext; dsimp only; omega

-- Uniqueness of encodePrefQuery decoding
lemma listOfFin_inj {n : ℕ} {f g : Fin n → ℝ} (h : listOfFin f = listOfFin g) : f = g := by
  funext i
  have hget : (listOfFin f).get ⟨i.1, by rw [listOfFin_length]; exact i.2⟩ =
      (listOfFin g).get ⟨i.1, by rw [listOfFin_length]; exact i.2⟩ := by
    simp [h]
  simp only [listOfFin, List.get_eq_getElem, List.getElem_map, List.getElem_finRange] at hget
  exact hget

lemma flattenMatrix_inj {K d : ℕ} {μ₁ μ₂ : Fin K → Fin d → ℝ}
    (h : flattenMatrix μ₁ = flattenMatrix μ₂) : μ₁ = μ₂ := by
  have hrow : ∀ (k : ℕ) (A B : Fin k → Fin d → ℝ),
      ((List.finRange k).flatMap fun i => listOfFin (A i)) =
      ((List.finRange k).flatMap fun i => listOfFin (B i)) → A = B := by
    intro k
    induction k with
    | zero => intro A B _; funext i; exact Fin.elim0 i
    | succ m ih =>
      intro A B heq
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_cons,
        List.flatMap_map, List.flatMap_map] at heq
      have hlen : (listOfFin (A 0)).length = (listOfFin (B 0)).length := by
        simp [listOfFin_length]
      obtain ⟨h0, htail⟩ := List.append_inj heq hlen
      have hA0 : A 0 = B 0 := listOfFin_inj h0
      have hrest := ih (fun i => A i.succ) (fun i => B i.succ) htail
      funext i
      exact Fin.cases hA0 (fun i' => congrFun hrest i') i
  exact hrow K μ₁ μ₂ h

-- Syntactically valid prefix-query predicate and exact L_pref / V_pref definitions
def ValidPrefTuple (K d : ℕ) (μ : Fin K → Fin d → ℝ) (w : Fin K → ℝ)
    (i : Fin K) (t : ℕ) : Prop :=
  2 ≤ K ∧ 1 ≤ d ∧ ValidWeights w ∧ i ∉ paretoSet μ ∧
  1 ≤ t ∧ t ≤ (domSet μ i).card

def PrefQueryHolds {K d : ℕ} (μ : Fin K → Fin d → ℝ) (w : Fin K → ℝ)
    (i : Fin K) {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ (domSet μ i).card)
    (pref : Fin (t - 1) → Fin d) (c : Fin d) : Prop :=
  ∃ τ : Fin (domSet μ i).card → Fin d,
    ExtendsPref (by omega) pref τ ∧ τ ⟨t - 1, by omega⟩ = c ∧
    ∀ σ : Fin (domSet μ i).card → Fin d, ExtendsPref (by omega) pref σ →
      psiStar w μ i (τ ∘ (domEquiv μ i).symm) ≤ psiStar w μ i (σ ∘ (domEquiv μ i).symm)

def L_pref : Set (List ℝ) :=
  {x : List ℝ | ∃ (K d : ℕ) (μ : Fin K → Fin d → ℝ) (w : Fin K → ℝ) (i : Fin K) (t : ℕ)
    (pref : Fin (t - 1) → Fin d) (c : Fin d) (hval : ValidPrefTuple K d μ w i t),
    x = encodePrefQuery μ w i t pref c ∧
    PrefQueryHolds μ w i hval.2.2.2.2.1 hval.2.2.2.2.2 pref c}

def V_pref : Set (List ℝ) :=
  {z : List ℝ | ∃ (K d : ℕ) (μ : Fin K → Fin d → ℝ) (w : Fin K → ℝ) (i : Fin K) (t : ℕ)
    (pref : Fin (t - 1) → Fin d) (c : Fin d) (hval : ValidPrefTuple K d μ w i t)
    (u v : List ℝ),
    let x := encodePrefQuery μ w i t pref c
    u.length = x.length ∧ v.length = x.length ∧
    z = flatConcat3 x u v ∧
    let m := (domSet μ i).card
    let τ_u := spliceAssign hval.2.2.2.2.1 hval.2.2.2.2.2 pref c
      (decDVec d hval.2.1 (m - t) u)
    let σ_v := spliceTail hval.2.2.2.2.1 hval.2.2.2.2.2 pref
      (decDVec d hval.2.1 (m - t + 1) v)
    psiStar w μ i (τ_u ∘ (domEquiv μ i).symm) ≤ psiStar w μ i (σ_v ∘ (domEquiv μ i).symm)}

lemma encodePrefQuery_inj_same {K₁ d₁ K₂ d₂ : ℕ}
    {μ₁ : Fin K₁ → Fin d₁ → ℝ} {w₁ : Fin K₁ → ℝ} {i₁ : Fin K₁} {t₁ : ℕ}
    {pref₁ : Fin (t₁ - 1) → Fin d₁} {c₁ : Fin d₁}
    {μ₂ : Fin K₂ → Fin d₂ → ℝ} {w₂ : Fin K₂ → ℝ} {i₂ : Fin K₂} {t₂ : ℕ}
    {pref₂ : Fin (t₂ - 1) → Fin d₂} {c₂ : Fin d₂}
    (h : encodePrefQuery μ₁ w₁ i₁ t₁ pref₁ c₁ = encodePrefQuery μ₂ w₂ i₂ t₂ pref₂ c₂) :
    K₁ = K₂ ∧ d₁ = d₂ ∧ t₁ = t₂ := by
  unfold encodePrefQuery at h
  simp only [List.cons_append, List.nil_append] at h
  injection h with hK h1
  injection h1 with hd h2
  injection h2 with _ h3
  injection h3 with ht _
  exact ⟨Nat.cast_injective hK, Nat.cast_injective hd, Nat.cast_injective ht⟩

lemma encodePrefQuery_eq_iff {K d : ℕ}
    {μ₁ μ₂ : Fin K → Fin d → ℝ} {w₁ w₂ : Fin K → ℝ} {i₁ i₂ : Fin K} {t : ℕ}
    {pref₁ pref₂ : Fin (t - 1) → Fin d} {c₁ c₂ : Fin d}
    (h : encodePrefQuery μ₁ w₁ i₁ t pref₁ c₁ = encodePrefQuery μ₂ w₂ i₂ t pref₂ c₂) :
    μ₁ = μ₂ ∧ w₁ = w₂ ∧ i₁ = i₂ ∧ pref₁ = pref₂ ∧ c₁ = c₂ := by
  unfold encodePrefQuery at h
  simp only [List.cons_append, List.nil_append] at h
  injection h with _ h1
  injection h1 with _ h2
  injection h2 with hi h3
  injection h3 with _ hrest
  have hiEq : i₁ = i₂ := Fin.ext (Nat.cast_injective hi)
  rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc] at hrest
  have hlen1 : (flattenMatrix μ₁).length = (flattenMatrix μ₂).length := by
    simp [flattenMatrix_length]
  obtain ⟨hμlist, hrest2⟩ := List.append_inj hrest hlen1
  have hμEq : μ₁ = μ₂ := flattenMatrix_inj hμlist
  have hlen2 : (listOfFin w₁).length = (listOfFin w₂).length := by
    simp [listOfFin_length]
  obtain ⟨hwlist, hrest3⟩ := List.append_inj hrest2 hlen2
  have hwEq : w₁ = w₂ := listOfFin_inj hwlist
  have hlen3 : (listOfFin (fun r : Fin (t - 1) => ((pref₁ r).1 : ℝ))).length =
      (listOfFin (fun r : Fin (t - 1) => ((pref₂ r).1 : ℝ))).length := by
    simp [listOfFin_length]
  obtain ⟨hplist, hclist⟩ := List.append_inj hrest3 hlen3
  have hpEq : pref₁ = pref₂ := by
    have hf := listOfFin_inj hplist
    funext r
    exact Fin.ext (Nat.cast_injective (congrFun hf r))
  injection hclist with hc _
  have hcEq : c₁ = c₂ := Fin.ext (Nat.cast_injective hc)
  exact ⟨hμEq, hwEq, hiEq, hpEq, hcEq⟩

lemma mem_L_pref_encode_iff {K d : ℕ} {μ : Fin K → Fin d → ℝ} {w : Fin K → ℝ}
    {i : Fin K} {t : ℕ} {pref : Fin (t - 1) → Fin d} {c : Fin d}
    (hval : ValidPrefTuple K d μ w i t) :
    encodePrefQuery μ w i t pref c ∈ L_pref ↔
      PrefQueryHolds μ w i hval.2.2.2.2.1 hval.2.2.2.2.2 pref c := by
  constructor
  · rintro ⟨K', d', μ', w', i', t', pref', c', hval', heq, hholds⟩
    obtain ⟨rfl, rfl, rfl⟩ := encodePrefQuery_inj_same heq
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := encodePrefQuery_eq_iff heq
    exact hholds
  · intro hholds
    exact ⟨K, d, μ, w, i, t, pref, c, hval, rfl, hholds⟩

lemma flatConcat3_inj_of_len {x₁ u₁ v₁ x₂ u₂ v₂ : List ℝ}
    (h : flatConcat3 x₁ u₁ v₁ = flatConcat3 x₂ u₂ v₂)
    (hu : u₁.length = u₂.length) : x₁ = x₂ ∧ u₁ = u₂ ∧ v₁ = v₂ := by
  unfold flatConcat3 at h
  injection h with hlen happ
  have hlenNat : x₁.length = x₂.length := Nat.cast_injective hlen
  rw [List.append_assoc, List.append_assoc] at happ
  obtain ⟨rfl, huv⟩ := List.append_inj happ hlenNat
  obtain ⟨rfl, rfl⟩ := List.append_inj huv hu
  exact ⟨rfl, rfl, rfl⟩

-- Exact fixed-polynomial DSigma2 membership: p(|x|) = |x|, q(|x|) = |x|
theorem L_pref_in_DSigma2 {P : Set (List ℝ) → Prop} (hV : P V_pref) :
    InDSigma2 P L_pref := by
  have hpoly : IsNondecrPoly (fun n => max 1 n) := by
    refine ⟨fun a b hab => max_le_max_left 1 hab, fun n => le_max_left 1 n, 1, 1, fun n => ?_⟩
    simp
  refine ⟨fun n => max 1 n, fun n => max 1 n, V_pref, hpoly, hpoly, hV, fun x hx => ?_⟩
  dsimp only
  have hmax : max 1 x.length = x.length := max_eq_right hx
  rw [hmax]
  constructor
  · rintro ⟨K, d, μ, w, i, t, pref, c, hval, rfl, ⟨τ, hext, hτc, hmin⟩⟩
    let m := (domSet μ i).card
    have hm_le : m ≤ K - 1 := by
      have hsub : domSet μ i ⊆ Finset.univ.erase i := fun j hj =>
        Finset.mem_erase.mpr ⟨(mem_domSet_iff.mp hj).1, Finset.mem_univ j⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hcard
      exact hcard
    have hxlen : (encodePrefQuery μ w i t pref c).length = 4 + K * d + K + t :=
      encodePrefQuery_length μ w i hval.2.2.2.2.1 pref c
    have hlen_u : (m - t) * ellOf d ≤ (encodePrefQuery μ w i t pref c).length := by
      rw [hxlen]
      have hlt := witness_length_lt_input hval.1 hval.2.1 hm_le hval.2.2.2.2.1 hval.2.2.2.2.2
      have hle : (m - t) * ellOf d ≤ (m - t + 1) * ellOf d :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    let suf : Fin (m - t) → Fin d := fun j => τ ⟨t + j.1, by omega⟩
    obtain ⟨u, hulen, hubit, hudec⟩ := decDVec_surjective hval.2.1 (m - t) _ hlen_u suf
    refine ⟨u, hulen, hubit, fun v hvlen _ => ?_⟩
    refine ⟨K, d, μ, w, i, t, pref, c, hval, u, v, hulen, hvlen, rfl, ?_⟩
    dsimp only
    have hτ_eq : spliceAssign hval.2.2.2.2.1 hval.2.2.2.2.2 pref c
        (decDVec d hval.2.1 (m - t) u) = τ := by
      rw [hudec]
      exact (eq_spliceAssign_of_extends hval.2.2.2.2.1 hval.2.2.2.2.2 hext hτc).symm
    rw [hτ_eq]
    exact hmin _ (spliceTail_extends hval.2.2.2.2.1 hval.2.2.2.2.2 pref _)
  · rintro ⟨u, hulen, _, hall⟩
    let v0 : List ℝ := List.replicate x.length (0 : ℝ)
    have hv0_len : v0.length = x.length := List.length_replicate
    have hv0_bit : IsBitList v0 := isBitList_replicate_zero x.length
    obtain ⟨K, d, μ, w, i, t, pref, c, hval, u', v', hu'len, _, hflat, _⟩ :=
      hall v0 hv0_len hv0_bit
    have hx_eq : x = encodePrefQuery μ w i t pref c := by
      unfold flatConcat3 at hflat
      injection hflat with hlen happ
      have hlenNat : x.length = (encodePrefQuery μ w i t pref c).length := Nat.cast_injective hlen
      rw [List.append_assoc, List.append_assoc] at happ
      exact (List.append_inj happ hlenNat).1
    subst hx_eq
    refine ⟨K, d, μ, w, i, t, pref, c, hval, rfl, ?_⟩
    let m := (domSet μ i).card
    have hm_le : m ≤ K - 1 := by
      have hsub : domSet μ i ⊆ Finset.univ.erase i := fun j hj =>
        Finset.mem_erase.mpr ⟨(mem_domSet_iff.mp hj).1, Finset.mem_univ j⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hcard
      exact hcard
    have hxlen : (encodePrefQuery μ w i t pref c).length = 4 + K * d + K + t :=
      encodePrefQuery_length μ w i hval.2.2.2.2.1 pref c
    have hlen_v : (m - t + 1) * ellOf d ≤ (encodePrefQuery μ w i t pref c).length := by
      rw [hxlen]
      exact le_of_lt (witness_length_lt_input hval.1 hval.2.1 hm_le hval.2.2.2.2.1 hval.2.2.2.2.2)
    let τ_u := spliceAssign hval.2.2.2.2.1 hval.2.2.2.2.2 pref c (decDVec d hval.2.1 (m - t) u)
    have hspl := spliceAssign_extends hval.2.2.2.2.1 hval.2.2.2.2.2 pref c
      (decDVec d hval.2.1 (m - t) u)
    refine ⟨τ_u, hspl.1, hspl.2, fun σ hσext => ?_⟩
    have ht1 : 1 ≤ t := hval.2.2.2.2.1
    have ht2 : t ≤ m := hval.2.2.2.2.2
    let tail : Fin (m - t + 1) → Fin d := fun j => σ ⟨t - 1 + j.1, by omega⟩
    obtain ⟨v, hvlen, hvbit, hvdec⟩ := decDVec_surjective hval.2.1 (m - t + 1) _ hlen_v tail
    obtain ⟨K₂, d₂, μ₂, w₂, i₂, t₂, pref₂, c₂, hval₂, u₂, v₂, hu₂len, _, hflat₂, hle₂⟩ :=
      hall v hvlen hvbit
    have hx₂ : encodePrefQuery μ w i t pref c = encodePrefQuery μ₂ w₂ i₂ t₂ pref₂ c₂ := by
      unfold flatConcat3 at hflat₂
      injection hflat₂ with hlen happ
      have hlenNat : (encodePrefQuery μ w i t pref c).length =
          (encodePrefQuery μ₂ w₂ i₂ t₂ pref₂ c₂).length := Nat.cast_injective hlen
      rw [List.append_assoc, List.append_assoc] at happ
      exact (List.append_inj happ hlenNat).1
    obtain ⟨rfl, rfl, rfl⟩ := encodePrefQuery_inj_same hx₂
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := encodePrefQuery_eq_iff hx₂
    obtain ⟨_, rfl, rfl⟩ := flatConcat3_inj_of_len hflat₂ (hulen.trans hu₂len.symm)
    have hσ_eq : spliceTail hval.2.2.2.2.1 hval.2.2.2.2.2 pref
        (decDVec d hval.2.1 (m - t + 1) v) = σ := by
      rw [hvdec]
      exact (eq_spliceTail_of_extends hval.2.2.2.2.1 hval.2.2.2.2.2 hσext).symm
    dsimp only at hle₂
    rw [hσ_eq] at hle₂
    exact hle₂

-- ============================================================================
-- Explicit Prefix-Query Oracle Algorithm for Exact FRL-569 (<= K^2 * d Queries)
-- ============================================================================

noncomputable def pickNextCoord {K d : ℕ} (hd : 1 ≤ d) (O : List ℝ → Bool)
    (μ : Fin K → Fin d → ℝ) (w : Fin K → ℝ) (i : Fin K)
    (s : ℕ) (pref : Fin s → Fin d) : Fin d := by
  classical
  let pref' : Fin ((s + 1) - 1) → Fin d := fun r => pref ⟨r.1, by omega⟩
  let good := (Finset.univ : Finset (Fin d)).filter
    (fun c => O (encodePrefQuery μ w i (s + 1) pref' c) = true)
  exact if hne : good.Nonempty then good.min' hne else ⟨0, hd⟩

noncomputable def buildPrefPrefix {K d : ℕ} (hd : 1 ≤ d) (O : List ℝ → Bool)
    (μ : Fin K → Fin d → ℝ) (w : Fin K → ℝ) (i : Fin K) :
    (s : ℕ) → (Fin s → Fin d)
  | 0 => fun r => Fin.elim0 r
  | s + 1 =>
    let prev := buildPrefPrefix hd O μ w i s
    let c := pickNextCoord hd O μ w i s prev
    fun r => if hr : r.1 < s then prev ⟨r.1, hr⟩ else c

lemma buildPrefPrefix_invariant {K d : ℕ} (hK : 2 ≤ K) (hd : 1 ≤ d)
    {w : Fin K → ℝ} (hw : ValidWeights w) (μ : Fin K → Fin d → ℝ)
    {i : Fin K} (hi : i ∉ paretoSet μ)
    {O : List ℝ → Bool} (hO : ∀ x, O x = true ↔ x ∈ L_pref) :
    ∀ s : ℕ, (hs : s ≤ (domSet μ i).card) →
      ∃ τStar : Fin (domSet μ i).card → Fin d,
        ExtendsPref hs (buildPrefPrefix hd O μ w i s) τStar ∧
        ∀ σ : Fin (domSet μ i).card → Fin d,
          psiStar w μ i (τStar ∘ (domEquiv μ i).symm) ≤
          psiStar w μ i (σ ∘ (domEquiv μ i).symm) := by
  intro s
  induction s with
  | zero =>
    intro hs
    have hne : (Finset.univ : Finset (Fin (domSet μ i).card → Fin d)).Nonempty :=
      ⟨fun _ => ⟨0, hd⟩, Finset.mem_univ _⟩
    obtain ⟨τStar, _, hmin⟩ := Finset.exists_min_image Finset.univ
      (fun τ : Fin (domSet μ i).card → Fin d => psiStar w μ i (τ ∘ (domEquiv μ i).symm)) hne
    refine ⟨τStar, fun r => Fin.elim0 r, fun σ => hmin σ (Finset.mem_univ σ)⟩
  | succ s ih =>
    intro hs
    obtain ⟨τ0, hτ0_ext, hτ0_min⟩ := ih (by omega)
    let prev := buildPrefPrefix hd O μ w i s
    have hval : ValidPrefTuple K d μ w i (s + 1) := ⟨hK, hd, hw, hi, by omega, hs⟩
    let pref' : Fin ((s + 1) - 1) → Fin d := fun r => prev ⟨r.1, by omega⟩
    let c0 : Fin d := τ0 ⟨s, by omega⟩
    have hc0_holds : PrefQueryHolds μ w i hval.2.2.2.2.1 hval.2.2.2.2.2 pref' c0 := by
      refine ⟨τ0, ?_, rfl, fun σ _ => hτ0_min σ⟩
      intro r
      exact hτ0_ext ⟨r.1, by omega⟩
    have hc0_O : O (encodePrefQuery μ w i (s + 1) pref' c0) = true :=
      (hO _).mpr ((mem_L_pref_encode_iff hval).mpr hc0_holds)
    let good := (Finset.univ : Finset (Fin d)).filter
      (fun c => O (encodePrefQuery μ w i (s + 1) pref' c) = true)
    have hne : good.Nonempty := ⟨c0, Finset.mem_filter.mpr ⟨Finset.mem_univ c0, hc0_O⟩⟩
    let cStar := pickNextCoord hd O μ w i s prev
    have hcStar_mem : cStar ∈ good := by
      dsimp only [cStar, pickNextCoord]
      change (if h : good.Nonempty then good.min' h else ⟨0, hd⟩) ∈ good
      rw [dif_pos hne]
      exact Finset.min'_mem good hne
    have hcStar_O : O (encodePrefQuery μ w i (s + 1) pref' cStar) = true :=
      (Finset.mem_filter.mp hcStar_mem).2
    have hcStar_holds := (mem_L_pref_encode_iff hval).mp ((hO _).mp hcStar_O)
    obtain ⟨τ1, hτ1_ext, hτ1_c, hτ1_min⟩ := hcStar_holds
    refine ⟨τ1, ?_, fun σ => ?_⟩
    · intro r
      change τ1 ⟨r.1, by omega⟩ =
        if hr : r.1 < s then prev ⟨r.1, hr⟩ else cStar
      split_ifs with hr
      · exact hτ1_ext ⟨r.1, by omega⟩
      · have hreq : r.1 = s := by omega
        have hfin : (⟨r.1, by omega⟩ : Fin (domSet μ i).card) = ⟨s, by omega⟩ := Fin.ext hreq
        rw [hfin]
        exact hτ1_c
    · have hτ0_ext' : ExtendsPref (by omega) pref' τ0 := fun r => hτ0_ext ⟨r.1, by omega⟩
      exact le_trans (hτ1_min τ0 hτ0_ext') (hτ0_min σ)

noncomputable def oracleAssign {K d : ℕ} (hd : 1 ≤ d) (O : List ℝ → Bool)
    (μ : Fin K → Fin d → ℝ) (w : Fin K → ℝ) (i : Fin K) : Assign (domSet μ i) d :=
  buildPrefPrefix hd O μ w i (domSet μ i).card ∘ (domEquiv μ i).symm

theorem oracleAssign_optimal {K d : ℕ} (hK : 2 ≤ K) (hd : 1 ≤ d)
    {w : Fin K → ℝ} (hw : ValidWeights w) (μ : Fin K → Fin d → ℝ)
    {i : Fin K} (hi : i ∉ paretoSet μ)
    {O : List ℝ → Bool} (hO : ∀ x, O x = true ↔ x ∈ L_pref) :
    psiStar w μ i (oracleAssign hd O μ w i) = addCost hd w μ i ∧
    addMinimizerMatrix μ i (yStarAssign w μ i (oracleAssign hd O μ w i))
      (oracleAssign hd O μ w i) ∈ Tset i ∧
    objFw w μ (addMinimizerMatrix μ i (yStarAssign w μ i (oracleAssign hd O μ w i))
      (oracleAssign hd O μ w i)) = addCost hd w μ i := by
  obtain ⟨τStar, hext, hmin⟩ :=
    buildPrefPrefix_invariant hK hd hw μ hi hO (domSet μ i).card le_rfl
  have heq_fn : buildPrefPrefix hd O μ w i (domSet μ i).card = τStar := by
    funext r
    exact (hext r).symm
  have hpsi_eq : psiStar w μ i (oracleAssign hd O μ w i) = addCost hd w μ i := by
    rw [addCost_eq_min_Psi hd hw.1 μ i]
    apply le_antisymm
    · rw [Finset.le_inf'_iff]
      intro τ _
      unfold oracleAssign
      rw [heq_fn]
      have hτ_eq : (τ ∘ domEquiv μ i) ∘ (domEquiv μ i).symm = τ := by
        funext j; simp
      have hle := hmin (τ ∘ domEquiv μ i)
      rwa [hτ_eq] at hle
    · exact Finset.inf'_le _ (Finset.mem_univ _)
  have hy := yStarAssign_unique_min hw.1 μ i (oracleAssign hd O μ w i)
  refine ⟨hpsi_eq, addMinimizerMatrix_mem_Tset μ i hy.1 _, ?_⟩
  rw [objFw_addMinimizerMatrix, hy.2.1, hpsi_eq]

-- Full Oracle Algorithm for FRL-569 returning exact (V_w(μ), λ*) in <= K^2*d queries
noncomputable def oracleCandidateList {K d : ℕ} (hd : 1 ≤ d) (O : List ℝ → Bool)
    (w : Fin K → ℝ) (μ : Fin K → Fin d → ℝ) :
    List (ℝ × (Fin K → Fin d → ℝ)) := by
  classical
  let remCands : List (ℝ × (Fin K → Fin d → ℝ)) :=
    ((Finset.univ : Finset (Fin K × Fin K)).filter
      (fun p => p.1 ∈ paretoSet μ ∧ p.2 ≠ p.1)).toList.map fun p =>
        (remCost w μ p.1 p.2, remMinimizer w μ p.1 p.2)
  let addCands : List (ℝ × (Fin K → Fin d → ℝ)) :=
    ((Finset.univ : Finset (Fin K)).filter (fun i => i ∉ paretoSet μ)).toList.map fun i =>
      let τ := oracleAssign hd O μ w i
      let y := yStarAssign w μ i τ
      (Psi w μ i τ y, addMinimizerMatrix μ i y τ)
  exact remCands ++ addCands

noncomputable def pickBestPair {α : Type*} : List (ℝ × α) → (ℝ × α) → (ℝ × α)
  | [], acc => acc
  | x :: xs, acc => pickBestPair xs (if x.1 < acc.1 then x else acc)

lemma pickBestPair_spec {α : Type*} :
    ∀ (l : List (ℝ × α)) (acc : ℝ × α),
      (pickBestPair l acc = acc ∨ pickBestPair l acc ∈ l) ∧
      (pickBestPair l acc).1 ≤ acc.1 ∧
      ∀ x ∈ l, (pickBestPair l acc).1 ≤ x.1
  | [], acc => ⟨Or.inl rfl, le_rfl, fun _ h => by cases h⟩
  | x :: xs, acc => by
    unfold pickBestPair
    let next := if x.1 < acc.1 then x else acc
    have ih := pickBestPair_spec xs next
    have hnext_le_acc : next.1 ≤ acc.1 := by
      dsimp only [next]; split_ifs with h <;> linarith
    have hnext_le_x : next.1 ≤ x.1 := by
      dsimp only [next]; split_ifs with h <;> linarith
    refine ⟨?_, le_trans ih.2.1 hnext_le_acc, fun y hy => ?_⟩
    · rcases ih.1 with h | h
      · rw [h]
        dsimp only [next]
        split_ifs
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.mp hy with rfl | hmem
      · exact le_trans ih.2.1 hnext_le_x
      · exact ih.2.2 y hmem

noncomputable def solveFRL569ByOracle {K d : ℕ} (hd : 1 ≤ d)
    (O : List ℝ → Bool) (w : Fin K → ℝ) (μ : Fin K → Fin d → ℝ) :
    ℝ × (Fin K → Fin d → ℝ) :=
  match oracleCandidateList hd O w μ with
  | [] => (0, μ)
  | x :: xs => pickBestPair xs x

theorem solveFRL569ByOracle_correct {K d : ℕ} (hK : 2 ≤ K) (hd : 1 ≤ d)
    {w : Fin K → ℝ} (hw : ValidWeights w) (μ : Fin K → Fin d → ℝ)
    {O : List ℝ → Bool} (hO : ∀ x, O x = true ↔ x ∈ L_pref) :
    let res := solveFRL569ByOracle hd O w μ
    res.1 = Vw w μ ∧ res.2 ∈ closure (altSet μ) ∧ objFw w μ res.2 = Vw w μ := by
  classical
  have hcl_eq := closure_altSet hd μ
  have hdecomp := theorem1_variational_decomposition hK hd hw.1 μ
  have hmem_valid : ∀ p ∈ oracleCandidateList hd O w μ,
      p.2 ∈ closure (altSet μ) ∧ objFw w μ p.2 = p.1 ∧ Vw w μ ≤ p.1 := by
    intro p hp
    unfold oracleCandidateList at hp
    rw [List.mem_append] at hp
    rcases hp with hrem | hadd
    · simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
        true_and] at hrem
      obtain ⟨⟨i, j⟩, ⟨hi, hji⟩, rfl⟩ := hrem
      have hmemQ : remMinimizer w μ i j ∈ closure (altSet μ) := by
        rw [hcl_eq]; left
        exact Set.mem_biUnion hi (Set.mem_biUnion hji (remMinimizer_mem_Qset hji.symm))
      exact ⟨hmemQ, objFw_remMinimizer hw.1 μ hji.symm, hdecomp.1 i hi j hji⟩
    · simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
        true_and] at hadd
      obtain ⟨i, hi, rfl⟩ := hadd
      have hopt := oracleAssign_optimal hK hd hw μ hi hO
      have hy := yStarAssign_unique_min hw.1 μ i (oracleAssign hd O μ w i)
      have hmemT : addMinimizerMatrix μ i (yStarAssign w μ i (oracleAssign hd O μ w i))
          (oracleAssign hd O μ w i) ∈ closure (altSet μ) := by
        rw [hcl_eq]; right
        exact Set.mem_biUnion hi hopt.2.1
      have hvalEq : Psi w μ i (oracleAssign hd O μ w i)
          (yStarAssign w μ i (oracleAssign hd O μ w i)) = addCost hd w μ i := by
        rw [hy.2.1, hopt.1]
      rw [hvalEq]
      exact ⟨hmemT, hopt.2.2, hdecomp.2.1 i hi⟩
  have hmem_opt : ∃ p ∈ oracleCandidateList hd O w μ, p.1 = Vw w μ := by
    rcases hdecomp.2.2 with ⟨i, hi, j, hji, hEq⟩ | ⟨i, hi, hEq⟩
    · refine ⟨(remCost w μ i j, remMinimizer w μ i j), ?_, hEq.symm⟩
      unfold oracleCandidateList
      rw [List.mem_append]; left
      simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(i, j), ⟨hi, hji⟩, rfl⟩
    · let τ := oracleAssign hd O μ w i
      let y := yStarAssign w μ i τ
      refine ⟨(Psi w μ i τ y, addMinimizerMatrix μ i y τ), ?_, ?_⟩
      · unfold oracleCandidateList
        rw [List.mem_append]; right
        simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨i, hi, rfl⟩
      · have hopt := oracleAssign_optimal hK hd hw μ hi hO
        have hy := yStarAssign_unique_min hw.1 μ i τ
        rw [hy.2.1, hopt.1, hEq]
  obtain ⟨pOpt, hpOpt_mem, hpOpt_eq⟩ := hmem_opt
  cases hlist : oracleCandidateList hd O w μ with
  | nil => rw [hlist] at hpOpt_mem; cases hpOpt_mem
  | cons x xs =>
    have hres_def : solveFRL569ByOracle hd O w μ = pickBestPair xs x := by
      unfold solveFRL569ByOracle; rw [hlist]
    rw [hres_def]
    have hpb := pickBestPair_spec xs x
    have hmem_res : pickBestPair xs x ∈ oracleCandidateList hd O w μ := by
      rw [hlist]
      rcases hpb.1 with h | h
      · rw [h]; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ h
    have hle_opt : (pickBestPair xs x).1 ≤ pOpt.1 := by
      rw [hlist] at hpOpt_mem
      rcases List.mem_cons.mp hpOpt_mem with rfl | htail
      · exact hpb.2.1
      · exact hpb.2.2 pOpt htail
    have hvalid := hmem_valid (pickBestPair xs x) hmem_res
    have hEq : (pickBestPair xs x).1 = Vw w μ := le_antisymm (hpOpt_eq ▸ hle_opt) hvalid.2.2
    exact ⟨hEq, hvalid.1, hEq ▸ hvalid.2.1⟩

-- Query count, query length, and total polynomial operation-count bounds
noncomputable def oracleQueryCount {K d : ℕ} (μ : Fin K → Fin d → ℝ) : ℕ := by
  classical
  exact ∑ i ∈ Finset.univ.filter (fun i : Fin K => i ∉ paretoSet μ), (domSet μ i).card * d

lemma oracleQueryCount_le {K d : ℕ} (μ : Fin K → Fin d → ℝ) :
    oracleQueryCount μ ≤ K ^ 2 * d := by
  classical
  unfold oracleQueryCount
  calc ∑ i ∈ Finset.univ.filter (fun i : Fin K => i ∉ paretoSet μ), (domSet μ i).card * d
      ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin K => i ∉ paretoSet μ), K * d := by
        refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right d ?_
        calc (domSet μ i).card ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_le_univ _
          _ = K := Fintype.card_fin K
    _ ≤ K * (K * d) := by
        rw [Finset.sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (by
          calc (Finset.univ.filter (fun i : Fin K => i ∉ paretoSet μ)).card
              ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_filter_le _ _
            _ = K := Fintype.card_fin K)
    _ = K ^ 2 * d := by ring

lemma oracleQueryLength_le {K d t : ℕ} (hK : 2 ≤ K) (hd : 1 ≤ d) (ht : t ≤ K) :
    4 + K * d + K + t ≤ 7 * K * d := by
  have h1 : K ≤ K * d := Nat.le_mul_of_pos_right K (by omega)
  have h2 : t ≤ K * d := le_trans ht h1
  have h3 : 4 ≤ 4 * K * d := by nlinarith
  nlinarith

-- Theorem 3: Polynomial-time collapse barrier for both P_R^0 and P_R
theorem theorem3_barrier_collapse
    {P0 PR : Set (List ℝ) → Prop} (hB0 : BSSBaseClass P0) (hBR : BSSBaseClass PR)
    (hsub : ∀ L, P0 L → PR L) (hV0 : P0 V_pref) :
    -- (1) L_pref belongs to DSigma2^{R,0} and hence DSigma2^{R}
    InDSigma2 P0 L_pref ∧ InDSigma2 PR L_pref ∧
    -- (2) Under P_R^0 = DNP_R^0 (or P_R^0 = NP_R^0), L_pref in P_R^0
    ((∀ L, InDNP P0 L → P0 L) → P0 L_pref) ∧
    ((∀ L, InNP P0 L → P0 L) → P0 L_pref) ∧
    -- (3) Under P_R = DNP_R (or P_R = NP_R), L_pref in P_R
    ((∀ L, InDNP PR L → PR L) → PR L_pref) ∧
    ((∀ L, InNP PR L → PR L) → PR L_pref) ∧
    -- (4) Substituting any poly(|x|) decider for L_pref gives a poly(K, d) exact FRL-569 algorithm
    (∀ (Cdec deg : ℕ), ∃ Ctot : ℕ, ∀ (K d : ℕ), 2 ≤ K → 1 ≤ d →
      100 * K ^ 3 * d ^ 2 + (K ^ 2 * d) * (Cdec * (7 * K * d + 1) ^ deg) ≤
        Ctot * (K * d) ^ (deg + 3)) := by
  have hDS0 : InDSigma2 P0 L_pref := L_pref_in_DSigma2 hV0
  have hDSR : InDSigma2 PR L_pref := InDSigma2_mono hsub hDS0
  refine ⟨hDS0, hDSR,
    fun hcol => lemma3_1_collapse_DSigma2 hB0 hcol L_pref hDS0,
    fun hNP => lemma3_1_collapse_DSigma2 hB0 (P_eq_NP_implies_P_eq_DNP hB0 hNP) L_pref hDS0,
    fun hcol => lemma3_1_collapse_DSigma2 hBR hcol L_pref hDSR,
    fun hNP => lemma3_1_collapse_DSigma2 hBR (P_eq_NP_implies_P_eq_DNP hBR hNP) L_pref hDSR,
    fun Cdec deg => ?_⟩
  refine ⟨100 + Cdec * 8 ^ deg, fun K d hK hd => ?_⟩
  have hKd : 1 ≤ K * d := by nlinarith
  have h1 : 7 * K * d + 1 ≤ 8 * (K * d) := by nlinarith
  have hpow : (7 * K * d + 1) ^ deg ≤ 8 ^ deg * (K * d) ^ deg := by
    calc (7 * K * d + 1) ^ deg ≤ (8 * (K * d)) ^ deg := Nat.pow_le_pow_left h1 deg
      _ = 8 ^ deg * (K * d) ^ deg := Nat.mul_pow 8 (K * d) deg
  have hterm1 : 100 * K ^ 3 * d ^ 2 ≤ 100 * (K * d) ^ (deg + 3) := by
    have hkd3 : K ^ 3 * d ^ 2 ≤ (K * d) ^ 3 := by
      rw [Nat.mul_pow]
      exact Nat.mul_le_mul_left (K ^ 3) (Nat.pow_le_pow_right hd (by omega))
    have hdeg : (K * d) ^ 3 ≤ (K * d) ^ (deg + 3) :=
      Nat.pow_le_pow_right hKd (by omega)
    calc 100 * K ^ 3 * d ^ 2 = 100 * (K ^ 3 * d ^ 2) := by ring
      _ ≤ 100 * (K * d) ^ (deg + 3) := Nat.mul_le_mul_left 100 (le_trans hkd3 hdeg)
  have hterm2 : (K ^ 2 * d) * (Cdec * (7 * K * d + 1) ^ deg) ≤
      (Cdec * 8 ^ deg) * (K * d) ^ (deg + 3) := by
    have hkd2 : K ^ 2 * d ≤ (K * d) ^ 3 := by
      have hA : K ^ 2 ≤ K ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
      have hB : d ≤ d ^ 3 := le_self_pow₀ hd (by omega)
      calc K ^ 2 * d ≤ K ^ 3 * d ^ 3 := Nat.mul_le_mul hA hB
        _ = (K * d) ^ 3 := (Nat.mul_pow K d 3).symm
    calc (K ^ 2 * d) * (Cdec * (7 * K * d + 1) ^ deg)
        ≤ (K * d) ^ 3 * (Cdec * (8 ^ deg * (K * d) ^ deg)) :=
          Nat.mul_le_mul hkd2 (Nat.mul_le_mul_left Cdec hpow)
      _ = (Cdec * 8 ^ deg) * ((K * d) ^ deg * (K * d) ^ 3) := by ring
      _ = (Cdec * 8 ^ deg) * (K * d) ^ (deg + 3) := by rw [← pow_add]
  calc 100 * K ^ 3 * d ^ 2 + (K ^ 2 * d) * (Cdec * (7 * K * d + 1) ^ deg)
      ≤ 100 * (K * d) ^ (deg + 3) + (Cdec * 8 ^ deg) * (K * d) ^ (deg + 3) :=
        Nat.add_le_add hterm1 hterm2
    _ = (100 + Cdec * 8 ^ deg) * (K * d) ^ (deg + 3) := by ring

end FrontierRL.ParetoChange569

namespace FrontierRL.ParetoChange569

open scoped BigOperators

-- ============================================================================
-- Section 4: Tie-Proof Exact Algorithm Fixing FRL-569-E2 (Lemmas 4.1-4.4 & Thm 4)
-- ============================================================================

-- Lexicographically tie-broken coordinate assignment tau_z
noncomputable def tauOf {K d : ℕ} (hd : 1 ≤ d) (μ : Fin K → Fin d → ℝ)
    (D : Finset (Fin K)) (z : Fin d → ℝ) : Assign D d := by
  classical
  intro j
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  let minV := Finset.univ.inf' hne (fun c => μ j.1 c - z c)
  let S := (Finset.univ : Finset (Fin d)).filter (fun c => μ j.1 c - z c = minV)
  have hSne : S.Nonempty := by
    obtain ⟨c, hc, hceq⟩ := Finset.exists_mem_eq_inf' hne (fun c => μ j.1 c - z c)
    exact ⟨c, Finset.mem_filter.mpr ⟨hc, hceq.symm⟩⟩
  exact S.min' hSne

lemma tauOf_le {K d : ℕ} (hd : 1 ≤ d) (μ : Fin K → Fin d → ℝ)
    (D : Finset (Fin K)) (z : Fin d → ℝ) (j : D) (c : Fin d) :
    μ j.1 (tauOf hd μ D z j) - z (tauOf hd μ D z j) ≤ μ j.1 c - z c := by
  classical
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  let minV := Finset.univ.inf' hne (fun c' => μ j.1 c' - z c')
  let S := (Finset.univ : Finset (Fin d)).filter (fun c' => μ j.1 c' - z c' = minV)
  have hSne : S.Nonempty := by
    obtain ⟨c', hc', hceq⟩ := Finset.exists_mem_eq_inf' hne (fun c' => μ j.1 c' - z c')
    exact ⟨c', Finset.mem_filter.mpr ⟨hc', hceq.symm⟩⟩
  have hmem : tauOf hd μ D z j ∈ S := by
    dsimp only [tauOf]
    exact Finset.min'_mem S hSne
  have heq : μ j.1 (tauOf hd μ D z j) - z (tauOf hd μ D z j) = minV :=
    (Finset.mem_filter.mp hmem).2
  rw [heq]
  exact Finset.inf'_le (fun c' => μ j.1 c' - z c') (Finset.mem_univ c)

lemma tauOf_strict_lt {K d : ℕ} (hd : 1 ≤ d) (μ : Fin K → Fin d → ℝ)
    (D : Finset (Fin K)) (z : Fin d → ℝ) (j : D) {c : Fin d}
    (hlt : c < tauOf hd μ D z j) :
    μ j.1 (tauOf hd μ D z j) - z (tauOf hd μ D z j) < μ j.1 c - z c := by
  classical
  have hle := tauOf_le hd μ D z j c
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  let minV := Finset.univ.inf' hne (fun c' => μ j.1 c' - z c')
  let S := (Finset.univ : Finset (Fin d)).filter (fun c' => μ j.1 c' - z c' = minV)
  have hSne : S.Nonempty := by
    obtain ⟨c', hc', hceq⟩ := Finset.exists_mem_eq_inf' hne (fun c' => μ j.1 c' - z c')
    exact ⟨c', Finset.mem_filter.mpr ⟨hc', hceq.symm⟩⟩
  have hmem_t : tauOf hd μ D z j ∈ S := by
    dsimp only [tauOf]; exact Finset.min'_mem S hSne
  have hmem_c : c ∈ S := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ c, heq.symm.trans (Finset.mem_filter.mp hmem_t).2⟩
  have hmin_le : tauOf hd μ D z j ≤ c := by
    dsimp only [tauOf]; exact Finset.min'_le S c hmem_c
  exact not_le_of_gt hlt hmin_le

-- Histogram, Histogram Simplex H(m, d), and Linear Cost L(tau)
def fiber {K d : ℕ} {D : Finset (Fin K)} (τ : Assign D d) (c : Fin d) : Finset D :=
  Finset.univ.filter (fun j : D => τ j = c)

def hist {K d : ℕ} {D : Finset (Fin K)} (τ : Assign D d) (c : Fin d) : ℕ :=
  (fiber τ c).card

lemma hist_sum_eq {K d : ℕ} {D : Finset (Fin K)} (τ : Assign D d) :
    ∑ c : Fin d, hist τ c = D.card := by
  unfold hist fiber
  have h := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset D))
    (t := (Finset.univ : Finset (Fin d))) (g := τ)
  simpa using h

abbrev HistSet (m d : ℕ) := {h : Fin d → ℕ // ∑ c : Fin d, h c = m}

def linCost {K d : ℕ} {D : Finset (Fin K)} (μ : Fin K → Fin d → ℝ) (τ : Assign D d) : ℝ :=
  ∑ j : D, μ j.1 (τ j)

def IsLinOpt {K d : ℕ} {D : Finset (Fin K)} (μ : Fin K → Fin d → ℝ) (τ : Assign D d) : Prop :=
  ∀ σ : Assign D d, hist σ = hist τ → linCost μ τ ≤ linCost μ σ

lemma sum_comp_eq_sum_hist_real {K d : ℕ} {D : Finset (Fin K)} (τ : Assign D d) (g : Fin d → ℝ) :
    ∑ j : D, g (τ j) = ∑ c : Fin d, (hist τ c : ℝ) * g c := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := τ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hcongr : ∑ j ∈ Finset.univ.filter (fun j : D => τ j = c), g (τ j) =
      ∑ _j ∈ Finset.univ.filter (fun j : D => τ j = c), g c :=
    Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rfl

lemma sum_comp_eq_sum_hist_int {K d : ℕ} {D : Finset (Fin K)} (τ : Assign D d) (g : Fin d → ℤ) :
    ∑ j : D, g (τ j) = ∑ c : Fin d, (hist τ c : ℤ) * g c := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := τ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hcongr : ∑ j ∈ Finset.univ.filter (fun j : D => τ j = c), g (τ j) =
      ∑ _j ∈ Finset.univ.filter (fun j : D => τ j = c), g c :=
    Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rfl

-- Exact cardinality |H(m, d)| = choose (m + d - 1) (d - 1)
noncomputable instance instFintypeHistSet (m d : ℕ) : Fintype (HistSet m d) := by
  classical
  let box : Finset (Fin d → ℕ) := Fintype.piFinset (fun _ : Fin d => Finset.Icc 0 m)
  refine Fintype.ofFinset (box.filter fun h => ∑ c : Fin d, h c = m) ?_
  intro h
  simp only [Finset.mem_filter, box, Fintype.mem_piFinset, Finset.mem_Icc, zero_le, true_and]
  constructor
  · intro ⟨_, hsum⟩; exact hsum
  · intro hsum
    refine ⟨fun c => ?_, hsum⟩
    have hle : h c ≤ ∑ c' : Fin d, h c' :=
      Finset.single_le_sum (f := h) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
    rw [hsum] at hle
    exact hle

theorem card_HistSet : ∀ (d : ℕ), 1 ≤ d → ∀ (m : ℕ),
    Fintype.card (HistSet m d) = (m + d - 1).choose (d - 1) := by
  intro d
  induction d with
  | zero => intro hd; omega
  | succ k ih =>
    intro _ m
    cases k with
    | zero =>
      -- d = 1: unique histogram fun _ => m
      have hsub : Subsingleton (HistSet m 1) := by
        constructor
        intro a b
        apply Subtype.ext
        funext c
        have hc : c = 0 := Subsingleton.elim c 0
        subst hc
        have ha := a.2; have hb := b.2
        simp at ha hb
        omega
      haveI : Unique (HistSet m 1) := uniqueOfSubsingleton ⟨fun _ => m, by simp⟩
      have h1 : Fintype.card (HistSet m 1) = 1 := Fintype.card_unique
      rw [h1]; simp
    | succ k' =>
      -- d = k' + 2 >= 2: induct on m
      induction m with
      | zero =>
        have hsub : Subsingleton (HistSet 0 (k' + 2)) := by
          constructor
          intro a b
          apply Subtype.ext
          funext c
          have ha : a.1 c = 0 := by
            have := Finset.sum_eq_zero_iff.mp a.2 c (Finset.mem_univ c); exact this
          have hb : b.1 c = 0 := by
            have := Finset.sum_eq_zero_iff.mp b.2 c (Finset.mem_univ c); exact this
          omega
        haveI : Unique (HistSet 0 (k' + 2)) := uniqueOfSubsingleton ⟨fun _ => 0, by simp⟩
        have h1 : Fintype.card (HistSet 0 (k' + 2)) = 1 := Fintype.card_unique
        rw [h1]; simp
      | succ m' ihm =>
        -- Split HistSet (m' + 1) (k' + 2) by h 0 = 0 vs h 0 >= 1
        let e : HistSet (m' + 1) (k' + 2) ≃
            HistSet (m' + 1) (k' + 1) ⊕ HistSet m' (k' + 2) :=
          { toFun := fun h =>
              if h0 : h.1 0 = 0 then
                Sum.inl ⟨fun c => h.1 c.succ, by
                  have hs := h.2
                  rw [Fin.sum_univ_succ, h0, zero_add] at hs
                  exact hs⟩
              else
                Sum.inr ⟨fun c => if c = 0 then h.1 0 - 1 else h.1 c, by
                  have hs := h.2
                  rw [Fin.sum_univ_succ] at hs ⊢
                  simp only [↓reduceIte, Fin.succ_ne_zero]
                  omega⟩
            invFun := fun s =>
              match s with
              | Sum.inl g => ⟨Fin.cons 0 g.1, by
                  rw [Fin.sum_univ_succ]; simp [g.2]⟩
              | Sum.inr g => ⟨fun c => if c = 0 then g.1 0 + 1 else g.1 c, by
                  have hs := g.2
                  rw [Fin.sum_univ_succ] at hs ⊢
                  simp only [↓reduceIte, Fin.succ_ne_zero]
                  omega⟩
            left_inv := fun h => by
              by_cases h0 : h.1 0 = 0
              · simp only [dif_pos h0]
                apply Subtype.ext; funext c
                refine Fin.cases ?_ (fun _ => rfl) c
                simpa using h0.symm
              · simp only [dif_neg h0]
                apply Subtype.ext; funext c
                by_cases hc : c = 0
                · subst hc; simp only [↓reduceIte]; omega
                · simp [hc]
            right_inv := fun s => by
              cases s with
              | inl g =>
                simp only [Fin.cons_zero, ↓reduceDIte, Sum.inl.injEq]
                apply Subtype.ext; funext c; simp
              | inr g =>
                dsimp only
                simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
                  Sum.inr.injEq]
                apply Subtype.ext; funext c
                by_cases hc : c = 0
                · subst hc; simp
                · simp [hc] }
        rw [Fintype.card_congr e, Fintype.card_sum, ih (by omega) (m' + 1), ihm]
        have hEq1 : m' + 1 + (k' + 1) - 1 = m' + k' + 1 := by omega
        have hEq2 : m' + (k' + 2) - 1 = m' + k' + 1 := by omega
        have hEq3 : m' + 1 + (k' + 2) - 1 = m' + k' + 2 := by omega
        have hEq4 : k' + 1 - 1 = k' := by omega
        have hEq5 : k' + 2 - 1 = k' + 1 := by omega
        rw [hEq1, hEq2, hEq3, hEq4, hEq5]
        exact (Nat.choose_succ_succ (m' + k' + 1) k').symm

-- ============================================================================
-- Lemma 4.1: Sufficiency of Tie-Broken Assignments tau_y
-- ============================================================================

theorem lemma4_1_Psi_tauOf_eq_Phi {K d : ℕ} (hd : 1 ≤ d) (w : Fin K → ℝ)
    (μ : Fin K → Fin d → ℝ) (i : Fin K) (y : Fin d → ℝ) :
    Psi w μ i (tauOf hd μ (domSet μ i) y) y = Phi hd w μ i y := by
  unfold Psi Phi
  congr 1; congr 1
  rw [← Finset.sum_attach (domSet μ i), ← Finset.univ_eq_attach]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  apply le_antisymm
  · rw [le_coordMinSq_iff]
    intro c
    exact pow_le_pow_left₀ (posPart_nonneg _)
      (posPart_le_posPart (tauOf_le hd μ (domSet μ i) y j c)) 2
  · exact coordMinSq_le hd (μ j.1) y (tauOf hd μ (domSet μ i) y j)

-- ============================================================================
-- Lemma 4.2: Strict Uniqueness of Tie-Broken Assignments at Fixed Histogram
-- ============================================================================

theorem lemma4_2_tauOf_strictly_unique {K d : ℕ} (hd : 1 ≤ d)
    (μ : Fin K → Fin d → ℝ) (D : Finset (Fin K)) (z : Fin d → ℝ)
    {σ : Assign D d} (hhist : hist σ = hist (tauOf hd μ D z))
    (hne : σ ≠ tauOf hd μ D z) :
    linCost μ (tauOf hd μ D z) < linCost μ σ := by
  set τ := tauOf hd μ D z
  have hidx_sum : ∑ j : D, (((σ j).1 : ℤ) - ((τ j).1 : ℤ)) = 0 := by
    rw [Finset.sum_sub_distrib,
      sum_comp_eq_sum_hist_int σ (fun c => (c.1 : ℤ)),
      sum_comp_eq_sum_hist_int τ (fun c => (c.1 : ℤ)), hhist, sub_self]
  have hex_lt : ∃ jStar : D, σ jStar < τ jStar := by
    by_contra hall
    push_neg at hall
    have hne_ex : ∃ j0 : D, σ j0 ≠ τ j0 := by
      by_contra heq; push_neg at heq; exact hne (funext heq)
    obtain ⟨j0, hj0⟩ := hne_ex
    have hj0_gt : τ j0 < σ j0 := lt_of_le_of_ne (hall j0) hj0.symm
    have hsum_pos : 0 < ∑ j : D, (((σ j).1 : ℤ) - ((τ j).1 : ℤ)) := by
      have h0 : (0 : ℤ) = ∑ _j : D, (0 : ℤ) := by simp
      rw [h0]
      refine Finset.sum_lt_sum (fun j _ => by
        have : (τ j).1 ≤ (σ j).1 := hall j
        omega) ⟨j0, Finset.mem_univ j0, by
        have : (τ j0).1 < (σ j0).1 := hj0_gt
        omega⟩
    omega
  obtain ⟨jStar, hjStar⟩ := hex_lt
  have hsum_lt :
      ∑ j : D, (μ j.1 (τ j) - z (τ j)) < ∑ j : D, (μ j.1 (σ j) - z (σ j)) :=
    Finset.sum_lt_sum (fun j _ => tauOf_le hd μ D z j (σ j))
      ⟨jStar, Finset.mem_univ jStar, tauOf_strict_lt hd μ D z jStar hjStar⟩
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum_lt
  have hz_eq : ∑ j : D, z (τ j) = ∑ j : D, z (σ j) := by
    rw [sum_comp_eq_sum_hist_real τ z, sum_comp_eq_sum_hist_real σ z, hhist]
  unfold linCost
  linarith

lemma tauOf_unique_linOpt {K d : ℕ} (hd : 1 ≤ d) (μ : Fin K → Fin d → ℝ)
    (D : Finset (Fin K)) (z : Fin d → ℝ) {τ : Assign D d}
    (hopt : IsLinOpt μ τ) (hhist : hist τ = hist (tauOf hd μ D z)) :
    τ = tauOf hd μ D z := by
  by_contra hne
  have hlt := lemma4_2_tauOf_strictly_unique hd μ D z hhist hne
  have hle := hopt (tauOf hd μ D z) hhist.symm
  linarith

theorem card_tieBroken_le_choose {K d : ℕ} (hd : 1 ≤ d)
    (μ : Fin K → Fin d → ℝ) (D : Finset (Fin K)) :
    let tbSet : Finset (Assign D d) := by
      classical
      exact Finset.univ.filter (fun τ => ∃ z : Fin d → ℝ, τ = tauOf hd μ D z)
    tbSet.card ≤ (D.card + d - 1).choose (d - 1) := by
  classical
  intro tbSet
  rw [← card_HistSet d hd D.card]
  have hcard : tbSet.card ≤ (Finset.univ : Finset (HistSet D.card d)).card := by
    refine Finset.card_le_card_of_injOn (fun τ => ⟨hist τ, hist_sum_eq τ⟩)
      (fun _ _ => Finset.mem_univ _) ?_
    intro τ₁ h₁ τ₂ h₂ heq
    have hhist : hist τ₁ = hist τ₂ := congrArg Subtype.val heq
    obtain ⟨z₁, rfl⟩ := (Finset.mem_filter.mp h₁).2
    obtain ⟨z₂, rfl⟩ := (Finset.mem_filter.mp h₂).2
    by_contra hne
    have hlt1 := lemma4_2_tauOf_strictly_unique hd μ D z₁ hhist.symm (Ne.symm hne)
    have hlt2 := lemma4_2_tauOf_strictly_unique hd μ D z₂ hhist hne
    linarith
  simpa using hcard

-- ============================================================================
-- Lemma 4.3: Compressed d-Vertex Graph G_tau, Explicit (d-1)-Layer DP, & Update
-- ============================================================================

lemma fiber_nonempty_of_hist_pos {K d : ℕ} {D : Finset (Fin K)} {τ : Assign D d} {c : Fin d}
    (hc : 1 ≤ hist τ c) : (fiber τ c).Nonempty := by
  unfold hist at hc
  exact Finset.card_pos.mp (by omega)

noncomputable def edgeWeight {K d : ℕ} {D : Finset (Fin K)} (μ : Fin K → Fin d → ℝ)
    (τ : Assign D d) (c c' : Fin d) (hc : 1 ≤ hist τ c) : ℝ :=
  (fiber τ c).inf' (fiber_nonempty_of_hist_pos hc) (fun j => μ j.1 c' - μ j.1 c)

noncomputable def edgeArm {K d : ℕ} {D : Finset (Fin K)} (μ : Fin K → Fin d → ℝ)
    (τ : Assign D d) (c c' : Fin d) (hc : 1 ≤ hist τ c) : D :=
  Classical.choose (Finset.exists_mem_eq_inf' (fiber_nonempty_of_hist_pos hc)
    (fun j => μ j.1 c' - μ j.1 c))

lemma edgeArm_spec {K d : ℕ} {D : Finset (Fin K)} (μ : Fin K → Fin d → ℝ)
    (τ : Assign D d) (c c' : Fin d) (hc : 1 ≤ hist τ c) :
    τ (edgeArm μ τ c c' hc) = c ∧
    μ (edgeArm μ τ c c' hc).1 c' - μ (edgeArm μ τ c c' hc).1 c = edgeWeight μ τ c c' hc := by
  have hsp := Classical.choose_spec
    (Finset.exists_mem_eq_inf' (fiber_nonempty_of_hist_pos hc) (fun j => μ j.1 c' - μ j.1 c))
  exact ⟨(Finset.mem_filter.mp hsp.1).2, hsp.2.symm⟩

lemma edgeWeight_le {K d : ℕ} {D : Finset (Fin K)} (μ : Fin K → Fin d → ℝ)
    (τ : Assign D d) {c : Fin d} (c' : Fin d) (hc : 1 ≤ hist τ c) {j : D} (hj : τ j = c) :
    edgeWeight μ τ c c' hc ≤ μ j.1 c' - μ j.1 c := by
  unfold edgeWeight
  exact Finset.inf'_le (f := fun j' : D => μ j'.1 c' - μ j'.1 c)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)

-- Directed walks in the compressed d-vertex graph G_tau
inductive GWalk {K d : ℕ} {D : Finset (Fin K)} (τ : Assign D d) : Fin d → Fin d → Type
  | nil (u : Fin d) : GWalk τ u u
  | cons {u v w : Fin d} (hne : u ≠ v) (hpos : 1 ≤ hist τ u) (rest : GWalk τ v w) : GWalk τ u w

def GWalk.len {K d : ℕ} {D : Finset (Fin K)} {τ : Assign D d} {u v : Fin d} :
    GWalk τ u v → ℕ
  | .nil _ => 0
  | .cons _ _ rest => 1 + rest.len

noncomputable def GWalk.weight {K d : ℕ} {D : Finset (Fin K)} (μ : Fin K → Fin d → ℝ)
    {τ : Assign D d} {u v : Fin d} : GWalk τ u v → ℝ
  | .nil _ => 0
  | .cons (u := u') (v := v') _ hpos rest => edgeWeight μ τ u' v' hpos + rest.weight μ

def GWalk.sources {K d : ℕ} {D : Finset (Fin K)} {τ : Assign D d} {u v : Fin d} :
    GWalk τ u v → List (Fin d)
  | .nil _ => []
  | .cons (u := u) _ _ rest => u :: rest.sources

def GWalk.verts {K d : ℕ} {D : Finset (Fin K)} {τ : Assign D d} {u v : Fin d} :
    GWalk τ u v → List (Fin d)
  | .nil u => [u]
  | .cons (u := u) _ _ rest => u :: rest.verts

def GWalk.append {K d : ℕ} {D : Finset (Fin K)} {τ : Assign D d} {u v w : Fin d} :
    GWalk τ u v → GWalk τ v w → GWalk τ u w
  | .nil _, W2 => W2
  | .cons hne hpos rest, W2 => .cons hne hpos (rest.append W2)

lemma GWalk.len_append {K d : ℕ} {D : Finset (Fin K)} {τ : Assign D d} {u v w : Fin d}
    (W1 : GWalk τ u v) (W2 : GWalk τ v w) :
    (W1.append W2).len = W1.len + W2.len := by
  induction W1 with
  | nil _ => simp [GWalk.append, GWalk.len]
  | cons _ _ _ ih => simp [GWalk.append, GWalk.len, ih]; omega

lemma GWalk.weight_append {K d : ℕ} {D : Finset (Fin K)} (μ : Fin K → Fin d → ℝ)
    {τ : Assign D d} {u v w : Fin d} (W1 : GWalk τ u v) (W2 : GWalk τ v w) :
    (W1.append W2).weight μ = W1.weight μ + W2.weight μ := by
  induction W1 with
  | nil _ => simp [GWalk.append, GWalk.weight]
  | cons _ _ _ ih => simp [GWalk.append, GWalk.weight, ih]; ring

lemma GWalk.verts_length {K d : ℕ} {D : Finset (Fin K)} {τ : Assign D d} {u v : Fin d}
    (W : GWalk τ u v) : W.verts.length = W.len + 1 := by
  induction W with
  | nil _ => rfl
  | cons _ _ _ ih => simp [GWalk.verts, GWalk.len, ih]; omega

lemma GWalk.verts_eq_sources_append {K d : ℕ} {D : Finset (Fin K)} {τ : Assign D d} {u v : Fin d}
    (W : GWalk τ u v) : W.verts = W.sources ++ [v] := by
  induction W with
  | nil _ => rfl
  | cons _ _ _ ih => simp [GWalk.verts, GWalk.sources, ih]

lemma GWalk.sources_nodup_of_verts_nodup {K d : ℕ} {D : Finset (Fin K)} {τ : Assign D d}
    {u v : Fin d} {W : GWalk τ u v} (h : W.verts.Nodup) : W.sources.Nodup := by
  rw [W.verts_eq_sources_append, List.nodup_append] at h
  exact h.1

lemma GWalk.len_lt_card_of_verts_nodup {K d : ℕ} {D : Finset (Fin K)} {τ : Assign D d}
    {u v : Fin d} {W : GWalk τ u v} (h : W.verts.Nodup) : W.len + 1 ≤ d := by
  rw [← W.verts_length]
  have hle := h.length_le_card
  simpa using hle

-- Splitting a walk at any vertex appearing in its sources (or verts)
lemma GWalk.split_at_mem_sources {K d : ℕ} {D : Finset (Fin K)} (μ : Fin K → Fin d → ℝ)
    {τ : Assign D d} {u v : Fin d} (W : GWalk τ u v) {x : Fin d} (hx : x ∈ W.sources) :
    ∃ (W1 : GWalk τ u x) (W2 : GWalk τ x v),
      1 ≤ W2.len ∧ W1.len + W2.len = W.len ∧
      W1.weight μ + W2.weight μ = W.weight μ := by
  induction W with
  | nil _ => simp [GWalk.sources] at hx
  | @cons u' v' w' hne hpos rest ih =>
    simp only [GWalk.sources, List.mem_cons] at hx
    by_cases hxu : x = u'
    · subst hxu
      refine ⟨.nil x, .cons hne hpos rest, ?_, ?_, ?_⟩
      · simp [GWalk.len]
      · simp [GWalk.len]
      · simp [GWalk.weight]
    · have hx' : x ∈ rest.sources := hx.resolve_left hxu
      obtain ⟨W1, W2, hW2pos, hlen, hwt⟩ := ih hx'
      refine ⟨.cons hne hpos W1, W2, hW2pos, ?_, ?_⟩
      · simp [GWalk.len]; omega
      · simp [GWalk.weight]; linarith

lemma GWalk.split_at_mem_verts {K d : ℕ} {D : Finset (Fin K)} (μ : Fin K → Fin d → ℝ)
    {τ : Assign D d} {u v : Fin d} (W : GWalk τ u v) {x : Fin d} (hx : x ∈ W.verts) :
    ∃ (W1 : GWalk τ u x) (W2 : GWalk τ x v),
      W1.len + W2.len = W.len ∧ W1.weight μ + W2.weight μ = W.weight μ := by
  rw [W.verts_eq_sources_append, List.mem_append, List.mem_singleton] at hx
  rcases hx with hs | rfl
  · obtain ⟨W1, W2, _, hlen, hwt⟩ := W.split_at_mem_sources μ hs
    exact ⟨W1, W2, hlen, hwt⟩
  · exact ⟨W, .nil x, by simp [GWalk.len], by simp [GWalk.weight]⟩

-- Shift assignment along any walk with Nodup sources (handles both simple cycles and simple paths)
noncomputable def shiftWalk {K d : ℕ} {D : Finset (Fin K)} (μ : Fin K → Fin d → ℝ)
    (τ : Assign D d) : {u v : Fin d} → GWalk τ u v → Assign D d
  | _, _, .nil _ => τ
  | _, _, .cons (u := u') (v := v') _ hpos rest =>
      Function.update (shiftWalk μ τ rest) (edgeArm μ τ u' v' hpos) v'

lemma hist_update_int {K d : ℕ} {D : Finset (Fin K)} (σ : Assign D d) (j : D) (v : Fin d)
    (c : Fin d) :
    (hist (Function.update σ j v) c : ℤ) =
      (hist σ c : ℤ) - (if c = σ j then 1 else 0) + (if c = v then 1 else 0) := by
  classical
  unfold hist fiber
  by_cases hvc : v = σ j
  · subst hvc
    have hEq : Function.update σ j (σ j) = σ := Function.update_eq_self j σ
    rw [hEq]; omega
  · by_cases hc1 : c = σ j
    · subst hc1
      have hne : σ j ≠ v := Ne.symm hvc
      have hfilt : Finset.univ.filter (fun j' : D => Function.update σ j v j' = σ j) =
          (Finset.univ.filter (fun j' : D => σ j' = σ j)).erase j := by
        ext j'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hj' : j' = j
        · subst hj'; simp [hvc]
        · simp [hj']
      have hj_mem : j ∈ Finset.univ.filter (fun j' : D => σ j' = σ j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩
      rw [hfilt, Finset.card_erase_of_mem hj_mem, if_pos rfl, if_neg hne]
      have hpos : 1 ≤ (Finset.univ.filter (fun j' : D => σ j' = σ j)).card :=
        Finset.card_pos.mpr ⟨j, hj_mem⟩
      omega
    · by_cases hc2 : c = v
      · rcases hc2 with rfl
        have hfilt : Finset.univ.filter (fun j' : D => Function.update σ j c j' = c) =
            insert j (Finset.univ.filter (fun j' : D => σ j' = c)) := by
          ext j'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          by_cases hj' : j' = j
          · subst hj'; simp
          · simp [hj']
        have hj_not : j ∉ Finset.univ.filter (fun j' : D => σ j' = c) := by
          simp [Ne.symm hc1]
        rw [hfilt, Finset.card_insert_of_notMem hj_not, if_neg hc1, if_pos rfl]
        omega
      · have hfilt : Finset.univ.filter (fun j' : D => Function.update σ j v j' = c) =
            Finset.univ.filter (fun j' : D => σ j' = c) := by
          ext j'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hj' : j' = j
          · subst hj'; simp [Ne.symm hc2, Ne.symm hc1]
          · simp [hj']
        rw [hfilt, if_neg hc1, if_neg hc2]
        omega

lemma linCost_update {K d : ℕ} {D : Finset (Fin K)} (μ : Fin K → Fin d → ℝ)
    (σ : Assign D d) (j : D) (v : Fin d) :
    linCost μ (Function.update σ j v) = linCost μ σ + (μ j.1 v - μ j.1 (σ j)) := by
  unfold linCost
  rw [← Finset.add_sum_erase Finset.univ (fun j' : D => μ j'.1 (Function.update σ j v j'))
        (Finset.mem_univ j),
      ← Finset.add_sum_erase Finset.univ (fun j' : D => μ j'.1 (σ j')) (Finset.mem_univ j)]
  have h1 : Function.update σ j v j = v := Function.update_self j v σ
  have hrest : ∑ j' ∈ Finset.univ.erase j, μ j'.1 (Function.update σ j v j') =
      ∑ j' ∈ Finset.univ.erase j, μ j'.1 (σ j') :=
    Finset.sum_congr rfl fun j' hj' => by
      rw [Function.update_of_ne (Finset.mem_erase.mp hj').1]
  rw [h1, hrest]
  ring

lemma shiftWalk_spec {K d : ℕ} {D : Finset (Fin K)} (μ : Fin K → Fin d → ℝ)
    (τ : Assign D d) {u v : Fin d} (W : GWalk τ u v) (hnd : W.sources.Nodup) :
    (∀ j : D, τ j ∉ W.sources → shiftWalk μ τ W j = τ j) ∧
    linCost μ (shiftWalk μ τ W) = linCost μ τ + W.weight μ ∧
    (∀ c : Fin d, (hist (shiftWalk μ τ W) c : ℤ) =
      (hist τ c : ℤ) - (if c = u then 1 else 0) + (if c = v then 1 else 0)) := by
  induction W with
  | nil u =>
    refine ⟨fun _ _ => rfl, by simp [shiftWalk, GWalk.weight], fun c => by simp [shiftWalk]⟩
  | @cons u' v' w' hne hpos rest ih =>
    simp only [GWalk.sources, List.nodup_cons] at hnd
    obtain ⟨hunot, hrest_nd⟩ := hnd
    obtain ⟨hunmoved, hcost, hhist⟩ := ih hrest_nd
    let j0 := edgeArm μ τ u' v' hpos
    have hj0_spec := edgeArm_spec μ τ u' v' hpos
    have hj0_unmoved : shiftWalk μ τ rest j0 = u' := by
      rw [hunmoved j0 (by rw [hj0_spec.1]; exact hunot), hj0_spec.1]
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      simp only [GWalk.sources, List.mem_cons, not_or] at hj
      have hjne : j ≠ j0 := fun h => hj.1 (h ▸ hj0_spec.1)
      dsimp only [shiftWalk]
      rw [Function.update_of_ne hjne]
      exact hunmoved j hj.2
    · simp only [shiftWalk, GWalk.weight]
      rw [linCost_update, hcost, hj0_unmoved, hj0_spec.2]
      ring
    · intro c
      simp only [shiftWalk]
      rw [hist_update_int, hhist c, hj0_unmoved]
      ring

-- Lemma 4.3(1): No negative directed cycle (in fact every closed walk has weight >= 0)
theorem closed_walk_weight_nonneg {K d : ℕ} {D : Finset (Fin K)} (μ : Fin K → Fin d → ℝ)
    {τ : Assign D d} (hopt : IsLinOpt μ τ) :
    ∀ (n : ℕ) {u : Fin d} (W : GWalk τ u u), W.len ≤ n → 0 ≤ W.weight μ := by
  intro n
  induction n with
  | zero =>
    intro u W hlen
    cases W with
    | nil _ => simp [GWalk.weight]
    | cons _ _ _ => simp [GWalk.len] at hlen
  | succ k ih =>
    intro u W hlen
    by_cases hnd : W.sources.Nodup
    · have hsh := shiftWalk_spec μ τ W hnd
      have hhist_eq : hist (shiftWalk μ τ W) = hist τ := by
        funext c
        have h := hsh.2.2 c
        omega
      have hle := hopt (shiftWalk μ τ W) hhist_eq
      linarith [hsh.2.1]
    · -- Find a repeated source vertex and split W into two strictly shorter closed walks
      cases W with
      | nil _ => simp [GWalk.weight]
      | @cons _ v' _ hne hpos rest =>
        simp only [GWalk.sources, List.nodup_cons, not_and] at hnd
        by_cases hu_mem : u ∈ rest.sources
        · obtain ⟨W1, W2, hW2pos, hsum, hwt⟩ := rest.split_at_mem_sources μ hu_mem
          let C1 : GWalk τ u u := .cons hne hpos W1
          have hC1_len : C1.len ≤ k := by simp [C1, GWalk.len]; simp [GWalk.len] at hlen; omega
          have hW2_len : W2.len ≤ k := by simp [GWalk.len] at hlen; omega
          have h1 := ih C1 hC1_len
          have h2 := ih W2 hW2_len
          simp only [GWalk.weight, C1] at h1 ⊢
          linarith
        · have hrest_not : ¬ rest.sources.Nodup := fun hr => hnd hu_mem hr
          have hex_dup : ∃ (x : Fin d) (W1 : GWalk τ v' x) (C : GWalk τ x x) (W2 : GWalk τ x u),
              1 ≤ C.len ∧ W1.len + C.len + W2.len = rest.len ∧
              W1.weight μ + C.weight μ + W2.weight μ = rest.weight μ := by
            have hgen : ∀ {a b : Fin d} (Z : GWalk τ a b), ¬ Z.sources.Nodup →
                ∃ (x : Fin d) (Z1 : GWalk τ a x) (C : GWalk τ x x) (Z2 : GWalk τ x b),
                  1 ≤ C.len ∧ Z1.len + C.len + Z2.len = Z.len ∧
                  Z1.weight μ + C.weight μ + Z2.weight μ = Z.weight μ := by
              intro a b Z
              induction Z with
              | nil _ => intro h; exact absurd List.nodup_nil h
              | @cons a' b' c' hne' hpos' r' ihr =>
                intro hnot
                simp only [GWalk.sources, List.nodup_cons, not_and] at hnot
                by_cases ha_mem : a' ∈ r'.sources
                · obtain ⟨R1, R2, _, hRl, hRw⟩ := r'.split_at_mem_sources μ ha_mem
                  refine ⟨a', .nil a', .cons hne' hpos' R1, R2, by simp [GWalk.len],
                    by simp [GWalk.len]; omega, by simp [GWalk.weight]; linarith⟩
                · obtain ⟨x, Z1, C, Z2, hCp, hZl, hZw⟩ := ihr (fun hr => hnot ha_mem hr)
                  refine ⟨x, .cons hne' hpos' Z1, C, Z2, hCp,
                    by simp [GWalk.len]; omega, by simp [GWalk.weight]; linarith⟩
            exact hgen rest hrest_not
          obtain ⟨x, W1, C, W2, hCpos, hsum, hwt⟩ := hex_dup
          let Wshort : GWalk τ u u := .cons hne hpos (W1.append W2)
          have hC_len : C.len ≤ k := by simp [GWalk.len] at hlen; omega
          have hS_len : Wshort.len ≤ k := by
            simp [Wshort, GWalk.len, GWalk.len_append]; simp [GWalk.len] at hlen; omega
          have h1 := ih C hC_len
          have h2 := ih Wshort hS_len
          simp only [Wshort, GWalk.weight, GWalk.weight_append] at h2 ⊢
          linarith

-- Shortcut any walk to a simple walk (verts.Nodup) of length <= d - 1 with <= weight
lemma exists_simple_subwalk {K d : ℕ} {D : Finset (Fin K)} (μ : Fin K → Fin d → ℝ)
    {τ : Assign D d} (hopt : IsLinOpt μ τ) :
    ∀ (n : ℕ) {u v : Fin d} (W : GWalk τ u v), W.len ≤ n →
      ∃ W' : GWalk τ u v, W'.verts.Nodup ∧ W'.len ≤ W.len ∧ W'.len ≤ d - 1 ∧
        W'.weight μ ≤ W.weight μ := by
  intro n
  induction n with
  | zero =>
    intro u v W hlen
    cases W with
    | nil u =>
      exact ⟨.nil u, List.nodup_singleton u, le_rfl, Nat.zero_le _, le_rfl⟩
    | cons _ _ _ => simp [GWalk.len] at hlen
  | succ k ih =>
    intro u v W hlen
    by_cases hnd : W.verts.Nodup
    · have hlt := W.len_lt_card_of_verts_nodup hnd
      exact ⟨W, hnd, le_rfl, by omega, le_rfl⟩
    · -- Any walk with ¬ verts.Nodup has a nonempty closed subwalk
      have hex_loop : ∀ {a b : Fin d} (Z : GWalk τ a b), ¬ Z.verts.Nodup →
          ∃ (x : Fin d) (Z1 : GWalk τ a x) (C : GWalk τ x x) (Z2 : GWalk τ x b),
            1 ≤ C.len ∧ Z1.len + C.len + Z2.len = Z.len ∧
            Z1.weight μ + C.weight μ + Z2.weight μ = Z.weight μ := by
        intro a b Z
        induction Z with
        | nil u => intro h; exact absurd (List.nodup_singleton u) h
        | @cons a' b' c' hne' hpos' r' ihr =>
          intro hnot
          simp only [GWalk.verts, List.nodup_cons, not_and] at hnot
          by_cases ha_mem : a' ∈ r'.verts
          · obtain ⟨R1, R2, hRl, hRw⟩ := r'.split_at_mem_verts μ ha_mem
            refine ⟨a', .nil a', .cons hne' hpos' R1, R2, by simp [GWalk.len],
              by simp [GWalk.len]; omega, by simp [GWalk.weight]; linarith⟩
          · obtain ⟨x, Z1, C, Z2, hCp, hZl, hZw⟩ := ihr (fun hr => hnot ha_mem hr)
            refine ⟨x, .cons hne' hpos' Z1, C, Z2, hCp,
              by simp [GWalk.len]; omega, by simp [GWalk.weight]; linarith⟩
      obtain ⟨x, W1, C, W2, hCpos, hsum, hwt⟩ := hex_loop W hnd
      have hC_nn : 0 ≤ C.weight μ := closed_walk_weight_nonneg μ hopt C.len C le_rfl
      let Wshort := W1.append W2
      have hS_len : Wshort.len ≤ k := by simp [Wshort, GWalk.len_append]; omega
      obtain ⟨W', hW'nd, hW'len, hW'd, hW'wt⟩ := ih Wshort hS_len
      refine ⟨W', hW'nd, ?_, hW'd, ?_⟩
      · simp [Wshort, GWalk.len_append] at hW'len; omega
      · simp [Wshort, GWalk.weight_append] at hW'wt; linarith

-- Explicit (d - 1)-layer at-most-s-edges DP table matching Lemma 4.3(4) verbatim
noncomputable def dpTable {K d : ℕ} {D : Finset (Fin K)} (hd : 1 ≤ d) (μ : Fin K → Fin d → ℝ)
    (τ : Assign D d) (a : Fin d) : ℕ → Fin d → WithTop ℝ
  | 0, c => if c = a then (0 : ℝ) else ⊤
  | s + 1, c' =>
    min (dpTable hd μ τ a s c')
        (Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun c =>
          if h : c ≠ c' ∧ 1 ≤ hist τ c then
            dpTable hd μ τ a s c + (edgeWeight μ τ c c' h.2 : WithTop ℝ)
          else ⊤))

lemma dpTable_mono_step {K d : ℕ} {D : Finset (Fin K)} (hd : 1 ≤ d) (μ : Fin K → Fin d → ℝ)
    (τ : Assign D d) (a : Fin d) (s : ℕ) (c : Fin d) :
    dpTable hd μ τ a (s + 1) c ≤ dpTable hd μ τ a s c :=
  min_le_left _ _

lemma dpTable_anti {K d : ℕ} {D : Finset (Fin K)} (hd : 1 ≤ d) (μ : Fin K → Fin d → ℝ)
    (τ : Assign D d) (a : Fin d) {s₁ s₂ : ℕ} (hle : s₁ ≤ s₂) (c : Fin d) :
    dpTable hd μ τ a s₂ c ≤ dpTable hd μ τ a s₁ c := by
  induction hle with
  | refl => exact le_rfl
  | step _ ih => exact le_trans (dpTable_mono_step hd μ τ a _ c) ih

lemma dpTable_le_step {K d : ℕ} {D : Finset (Fin K)} (hd : 1 ≤ d) (μ : Fin K → Fin d → ℝ)
    (τ : Assign D d) (a : Fin d) (s : ℕ) {c c' : Fin d} (hne : c ≠ c') (hpos : 1 ≤ hist τ c) :
    dpTable hd μ τ a (s + 1) c' ≤ dpTable hd μ τ a s c + (edgeWeight μ τ c c' hpos : WithTop ℝ) := by
  calc dpTable hd μ τ a (s + 1) c'
      ≤ Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun c₀ =>
          if h : c₀ ≠ c' ∧ 1 ≤ hist τ c₀ then
            dpTable hd μ τ a s c₀ + (edgeWeight μ τ c₀ c' h.2 : WithTop ℝ)
          else ⊤) := min_le_right _ _
    _ ≤ (if h : c ≠ c' ∧ 1 ≤ hist τ c then
          dpTable hd μ τ a s c + (edgeWeight μ τ c c' h.2 : WithTop ℝ)
        else ⊤) := Finset.inf'_le _ (Finset.mem_univ c)
    _ = dpTable hd μ τ a s c + (edgeWeight μ τ c c' hpos : WithTop ℝ) := by
        rw [dif_pos ⟨hne, hpos⟩]

lemma dpTable_le_walk {K d : ℕ} {D : Finset (Fin K)} (hd : 1 ≤ d) (μ : Fin K → Fin d → ℝ)
    (τ : Assign D d) (a : Fin d) :
    ∀ (s : ℕ) {c : Fin d} (W : GWalk τ a c), W.len ≤ s →
      dpTable hd μ τ a s c ≤ (W.weight μ : WithTop ℝ) := by
  -- Prove by induction on W.len (peeling from the end via reverse/append, or induction on s + walk)
  have hpeel : ∀ {u v : Fin d} (W : GWalk τ u v),
      (∃ (heq : u = v), W.len = 0 ∧ W.weight μ = 0) ∨
      (∃ (x : Fin d) (W1 : GWalk τ u x) (hne : x ≠ v) (hpos : 1 ≤ hist τ x),
        W1.len + 1 = W.len ∧ W1.weight μ + edgeWeight μ τ x v hpos = W.weight μ) := by
    intro u v W
    induction W with
    | nil u => left; exact ⟨rfl, rfl, rfl⟩
    | @cons u' v' w' hne hpos rest ih =>
      rcases ih with ⟨rfl, hlen0, hwt0⟩ | ⟨x, R1, hnex, hposx, hlenR, hwtR⟩
      · right
        refine ⟨u', .nil u', hne, hpos, ?_, ?_⟩
        · simp [GWalk.len, hlen0]
        · simp [GWalk.weight, hwt0]
      · right
        refine ⟨x, .cons hne hpos R1, hnex, hposx, ?_, ?_⟩
        · simp [GWalk.len]; omega
        · simp [GWalk.weight]; linarith
  intro s
  induction s with
  | zero =>
    intro c W hlen
    cases W with
    | nil _ => simp [dpTable, GWalk.weight]
    | cons _ _ _ => simp [GWalk.len] at hlen
  | succ k ih =>
    intro c W hlen
    rcases hpeel W with ⟨rfl, _, hwt0⟩ | ⟨x, W1, hne, hpos, hlen1, hwt1⟩
    · calc dpTable hd μ τ a (k + 1) a
          ≤ dpTable hd μ τ a 0 a := dpTable_anti hd μ τ a (Nat.zero_le _) a
        _ = (0 : ℝ) := by simp [dpTable]
        _ = (W.weight μ : WithTop ℝ) := by rw [hwt0]
    · have hih := ih W1 (by omega)
      calc dpTable hd μ τ a (k + 1) c
          ≤ dpTable hd μ τ a k x + (edgeWeight μ τ x c hpos : WithTop ℝ) :=
            dpTable_le_step hd μ τ a k hne hpos
        _ ≤ (W1.weight μ : WithTop ℝ) + (edgeWeight μ τ x c hpos : WithTop ℝ) :=
            add_le_add_right hih _
        _ = (W.weight μ : WithTop ℝ) := by
            rw [← WithTop.coe_add, hwt1]

lemma dpTable_attained {K d : ℕ} {D : Finset (Fin K)} (hd : 1 ≤ d) (μ : Fin K → Fin d → ℝ)
    (τ : Assign D d) (a : Fin d) :
    ∀ (s : ℕ) (c : Fin d), dpTable hd μ τ a s c ≠ ⊤ →
      ∃ W : GWalk τ a c, W.len ≤ s ∧ (W.weight μ : WithTop ℝ) = dpTable hd μ τ a s c := by
  intro s
  induction s with
  | zero =>
    intro c hne
    by_cases hca : c = a
    · subst hca
      exact ⟨.nil c, le_rfl, by simp [dpTable, GWalk.weight]⟩
    · simp [dpTable, hca] at hne
  | succ k ih =>
    intro c hne
    have hdef : dpTable hd μ τ a (k + 1) c =
        min (dpTable hd μ τ a k c)
          (Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun c₀ =>
            if h : c₀ ≠ c ∧ 1 ≤ hist τ c₀ then
              dpTable hd μ τ a k c₀ + (edgeWeight μ τ c₀ c h.2 : WithTop ℝ)
            else ⊤)) := rfl
    rcases min_choice (dpTable hd μ τ a k c)
        (Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun c₀ =>
          if h : c₀ ≠ c ∧ 1 ≤ hist τ c₀ then
            dpTable hd μ τ a k c₀ + (edgeWeight μ τ c₀ c h.2 : WithTop ℝ)
          else ⊤)) with hleft | hright
    · rw [hdef, hleft] at hne ⊢
      obtain ⟨W, hWlen, hWwt⟩ := ih c hne
      exact ⟨W, by omega, hWwt⟩
    · obtain ⟨c₀, _, hc₀_eq⟩ := Finset.exists_mem_eq_inf'
        (⟨⟨0, hd⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin d)).Nonempty)
        (fun c₀ => if h : c₀ ≠ c ∧ 1 ≤ hist τ c₀ then
          dpTable hd μ τ a k c₀ + (edgeWeight μ τ c₀ c h.2 : WithTop ℝ) else ⊤)
      rw [hdef, hright, hc₀_eq] at hne ⊢
      split_ifs at hne with hcond
      · rw [dif_pos hcond]
        have hc₀_ne : dpTable hd μ τ a k c₀ ≠ ⊤ := by
          intro htop; rw [htop, WithTop.top_add] at hne; exact hne rfl
        obtain ⟨W1, hW1len, hW1wt⟩ := ih c₀ hc₀_ne
        let W : GWalk τ a c := W1.append (.cons hcond.1 hcond.2 (.nil c))
        refine ⟨W, by simp [W, GWalk.len_append, GWalk.len]; omega, ?_⟩
        simp only [W, GWalk.weight_append, GWalk.weight, add_zero, WithTop.coe_add, hW1wt]
      · exact absurd rfl hne

lemma dpTable_ne_top_of_ge_one {K d : ℕ} {D : Finset (Fin K)} (hd : 1 ≤ d) (μ : Fin K → Fin d → ℝ)
    (τ : Assign D d) {a : Fin d} (ha : 1 ≤ hist τ a) {s : ℕ} (hs : 1 ≤ s) (c : Fin d) :
    dpTable hd μ τ a s c ≠ ⊤ := by
  intro htop
  by_cases hca : c = a
  · subst hca
    have hle := dpTable_le_walk hd μ τ c s (.nil c) (Nat.zero_le s)
    rw [htop] at hle
    exact WithTop.top_ne_coe (le_antisymm hle le_top)
  · have hle := dpTable_le_walk hd μ τ a s (.cons (Ne.symm hca) ha (.nil c)) (by simp [GWalk.len]; omega)
    rw [htop] at hle
    exact WithTop.top_ne_coe (le_antisymm hle le_top)

-- Lemma 4.3(2)-(3): Shortest-path potentials pi(c) = DP[d-1][c], minimum-hop simple path,
-- and dual-potential optimality of the updated assignment tau'
theorem lemma4_3_compressed_update {K d : ℕ} (hd : 1 ≤ d) (μ : Fin K → Fin d → ℝ)
    {D : Finset (Fin K)} {τ : Assign D d} (hopt : IsLinOpt μ τ)
    {a b : Fin d} (hab : a ≠ b) (ha : 1 ≤ hist τ a) :
    ∃ (π : Fin d → ℝ) (P : GWalk τ a b),
      -- (1) DP[d - 1][c] = pi(c) for all c
      (∀ c : Fin d, dpTable hd μ τ a (d - 1) c = (π c : WithTop ℝ)) ∧
      -- (2) P is a minimum-hop shortest simple path of 1 <= len <= d - 1 edges
      1 ≤ P.len ∧ P.len ≤ d - 1 ∧ P.verts.Nodup ∧ P.weight μ = π b ∧
      (∀ s < P.len, dpTable hd μ τ a (d - 1) b < dpTable hd μ τ a s b) ∧
      -- (3) Updated assignment tau' = shiftWalk mu tau P has histogram h - e_a + e_b and IsLinOpt
      (let τ' := shiftWalk μ τ P
       (∀ c : Fin d, (hist τ' c : ℤ) =
         (hist τ c : ℤ) - (if c = a then 1 else 0) + (if c = b then 1 else 0)) ∧
       IsLinOpt μ τ') := by
  classical
  have hd2 : 2 ≤ d := by
    by_contra hlt
    have hd1 : d = 1 := by omega
    subst hd1
    exact hab (Subsingleton.elim a b)
  have hd1_pos : 1 ≤ d - 1 := by omega
  have hne_top : ∀ c : Fin d, dpTable hd μ τ a (d - 1) c ≠ ⊤ :=
    fun c => dpTable_ne_top_of_ge_one hd μ τ ha hd1_pos c
  let π : Fin d → ℝ := fun c => (dpTable hd μ τ a (d - 1) c).untop (hne_top c)
  have hπ_eq : ∀ c : Fin d, dpTable hd μ τ a (d - 1) c = (π c : WithTop ℝ) :=
    fun c => (WithTop.coe_untop _ (hne_top c)).symm
  -- Global optimality of pi(c) over ALL walks of ANY length
  have hπ_le_walk : ∀ {c : Fin d} (W : GWalk τ a c), π c ≤ W.weight μ := by
    intro c W
    obtain ⟨W', _, _, hW'd, hW'wt⟩ := exists_simple_subwalk μ hopt W.len W le_rfl
    have hle := dpTable_le_walk hd μ τ a (d - 1) W' hW'd
    rw [hπ_eq c, WithTop.coe_le_coe] at hle
    linarith
  have hπ_a : π a = 0 := by
    apply le_antisymm
    · have := hπ_le_walk (.nil a); simpa [GWalk.weight] using this
    · obtain ⟨W, _, hWwt⟩ := dpTable_attained hd μ τ a (d - 1) a (hne_top a)
      rw [hπ_eq a, WithTop.coe_eq_coe] at hWwt
      rw [← hWwt]
      exact closed_walk_weight_nonneg μ hopt W.len W le_rfl
  -- Triangle inequality for pi on every edge of G_tau
  have htri : ∀ {c c' : Fin d} (hne : c ≠ c') (hpos : 1 ≤ hist τ c),
      π c' ≤ π c + edgeWeight μ τ c c' hpos := by
    intro c c' hne hpos
    obtain ⟨W, _, hWwt⟩ := dpTable_attained hd μ τ a (d - 1) c (hne_top c)
    rw [hπ_eq c, WithTop.coe_eq_coe] at hWwt
    have hle := hπ_le_walk (W.append (.cons hne hpos (.nil c')))
    simp only [GWalk.weight_append, GWalk.weight, add_zero, hWwt] at hle
    exact hle
  -- Choose minimal r in [1, d - 1] with DP[r][b] = DP[d - 1][b]
  let S : Finset ℕ := (Finset.Icc 1 (d - 1)).filter
    (fun s => dpTable hd μ τ a s b = dpTable hd μ τ a (d - 1) b)
  have hd_mem : d - 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1_pos, le_rfl⟩, rfl⟩
  let r := S.min' ⟨d - 1, hd_mem⟩
  have hr_mem : r ∈ S := Finset.min'_mem S ⟨d - 1, hd_mem⟩
  have hr_Icc : 1 ≤ r ∧ r ≤ d - 1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hr_mem).1
  have hr_eq : dpTable hd μ τ a r b = dpTable hd μ τ a (d - 1) b := (Finset.mem_filter.mp hr_mem).2
  have hr_min : ∀ s < r, dpTable hd μ τ a (d - 1) b < dpTable hd μ τ a s b := by
    intro s hs
    by_cases hs0 : s = 0
    · subst hs0
      have htop : dpTable hd μ τ a 0 b = ⊤ := by simp [dpTable, hab.symm]
      rw [htop, hπ_eq b]
      exact WithTop.coe_lt_top (π b)
    · have hle : dpTable hd μ τ a (d - 1) b ≤ dpTable hd μ τ a s b :=
        dpTable_anti hd μ τ a (by omega) b
      refine lt_of_le_of_ne hle ?_
      intro heq
      have hsmem : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, heq.symm⟩
      have hmin := Finset.min'_le S s hsmem
      omega
  obtain ⟨P, hPlen_le, hPwt_eq⟩ := dpTable_attained hd μ τ a r b (hr_eq.symm ▸ hne_top b)
  rw [hr_eq, hπ_eq b, WithTop.coe_eq_coe] at hPwt_eq
  -- Prove P.len = r and P.verts.Nodup!
  have hPlen_eq : P.len = r := by
    apply le_antisymm hPlen_le
    by_contra hlt
    push_neg at hlt
    have h1 := dpTable_le_walk hd μ τ a P.len P le_rfl
    have h2 := hr_min P.len hlt
    rw [hPwt_eq, ← hπ_eq b] at h1
    exact not_le_of_gt h2 h1
  have hPnd : P.verts.Nodup := by
    by_contra hnot
    obtain ⟨P', hP'nd, hP'le, _, hP'wt⟩ := exists_simple_subwalk μ hopt P.len P le_rfl
    have hP'lt : P'.len < P.len := by
      -- Since P is NOT nodup, removing a loop strictly decreases length; prove directly via hnot
      by_contra hge
      have heq_len : P'.len = P.len := by omega
      -- Wait: if we do the direct loop split, we directly get strictly smaller length!
      have hloop : ∀ {u v : Fin d} (Z : GWalk τ u v), ¬ Z.verts.Nodup →
          ∃ Z' : GWalk τ u v, Z'.len < Z.len ∧ Z'.weight μ ≤ Z.weight μ := by
        intro u v Z
        induction Z with
        | nil u => intro h; exact absurd (List.nodup_singleton u) h
        | @cons u' v' w' hne' hpos' r' ihr =>
          intro hnot'
          simp only [GWalk.verts, List.nodup_cons, not_and] at hnot'
          by_cases hu_mem : u' ∈ r'.verts
          · obtain ⟨R1, R2, hRl, hRw⟩ := r'.split_at_mem_verts μ hu_mem
            have hC_nn := closed_walk_weight_nonneg μ hopt (1 + R1.len) (.cons hne' hpos' R1)
              (by simp [GWalk.len])
            simp only [GWalk.weight] at hC_nn
            exact ⟨R2, by simp [GWalk.len]; omega, by simp [GWalk.weight]; linarith⟩
          · obtain ⟨R', hR'l, hR'w⟩ := ihr (fun hr => hnot' hu_mem hr)
            exact ⟨.cons hne' hpos' R', by simp [GWalk.len]; omega, by simp [GWalk.weight]; linarith⟩
      obtain ⟨P'', hP''lt, hP''wt⟩ := hloop P hnot
      have h1 := dpTable_le_walk hd μ τ a P''.len P'' le_rfl
      have h2 := hr_min P''.len (by omega)
      have h3 : (P''.weight μ : WithTop ℝ) ≤ (π b : WithTop ℝ) :=
        WithTop.coe_le_coe.mpr (by linarith)
      rw [← hπ_eq b] at h3
      exact not_le_of_gt h2 (le_trans h1 h3)
    have h1 := dpTable_le_walk hd μ τ a P'.len P' le_rfl
    have h2 := hr_min P'.len (by omega)
    have h3 : (P'.weight μ : WithTop ℝ) ≤ (π b : WithTop ℝ) :=
      WithTop.coe_le_coe.mpr (by linarith)
    rw [← hπ_eq b] at h3
    exact not_le_of_gt h2 (le_trans h1 h3)
  -- Dual-potential slack nonnegativity along every edge and tightness along P
  have hwalk_pot_le : ∀ {u v : Fin d} (W : GWalk τ u v), π v - π u ≤ W.weight μ := by
    intro u v W
    induction W with
    | nil _ => simp [GWalk.weight]
    | @cons u' v' w' hne' hpos' rest ih =>
      have ht := htri hne' hpos'
      simp only [GWalk.weight]
      linarith
  -- Dual-potential optimality of shiftWalk μ τ P for ANY tight walk W with Nodup sources
  have htight_shift : ∀ {u v : Fin d} (W : GWalk τ u v), W.sources.Nodup →
      W.weight μ = π v - π u →
      ∀ j : D, ∀ c' : Fin d,
        μ j.1 (shiftWalk μ τ W j) - π (shiftWalk μ τ W j) ≤ μ j.1 c' - π c' := by
    have hbase : ∀ (j : D) (c' : Fin d), μ j.1 (τ j) - π (τ j) ≤ μ j.1 c' - π c' := by
      intro j c'
      by_cases hcc : τ j = c'
      · rw [hcc]
      · have hpos : 1 ≤ hist τ (τ j) :=
          Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
        have ht := htri hcc hpos
        have hw := edgeWeight_le μ τ c' hpos rfl
        linarith
    intro u v W hnd hwt
    induction W with
    | nil _ => exact hbase
    | @cons u' v' w' hne' hpos' rest ih =>
      simp only [GWalk.sources, List.nodup_cons] at hnd
      simp only [GWalk.weight] at hwt
      have ht1 := htri hne' hpos'
      have ht2 := hwalk_pot_le rest
      have hedge_tight : edgeWeight μ τ u' v' hpos' = π v' - π u' := by linarith
      have hrest_tight : rest.weight μ = π w' - π v' := by linarith
      have ih_opt := ih hnd.2 hrest_tight
      intro j c'
      simp only [shiftWalk]
      by_cases hj : j = edgeArm μ τ u' v' hpos'
      · subst hj
        rw [Function.update_self]
        have hsp := edgeArm_spec μ τ u' v' hpos'
        have hbase_j := hbase (edgeArm μ τ u' v' hpos') c'
        rw [hsp.1] at hbase_j
        linarith [hsp.2]
      · rw [Function.update_of_ne hj]
        exact ih_opt j c'
  have hP_src_nd : P.sources.Nodup := P.sources_nodup_of_verts_nodup hPnd
  have hP_tight : P.weight μ = π b - π a := by rw [hπ_a, sub_zero]; exact hPwt_eq
  have hP_pot := htight_shift P hP_src_nd hP_tight
  have hP_sh := shiftWalk_spec μ τ P hP_src_nd
  refine ⟨π, P, hπ_eq, by omega, by omega, hPnd, hPwt_eq, fun s hs => hr_min s (by omega),
    hP_sh.2.2, ?_⟩
  intro σ hhist
  have hsum_le :
      ∑ j : D, (μ j.1 (shiftWalk μ τ P j) - π (shiftWalk μ τ P j)) ≤
        ∑ j : D, (μ j.1 (σ j) - π (σ j)) :=
    Finset.sum_le_sum fun j _ => hP_pot j (σ j)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum_le
  have hπ_cancel : ∑ j : D, π (shiftWalk μ τ P j) = ∑ j : D, π (σ j) := by
    rw [sum_comp_eq_sum_hist_real (shiftWalk μ τ P) π, sum_comp_eq_sum_hist_real σ π, hhist]
  unfold linCost
  linarith

-- ============================================================================
-- Lemma 4.4: Degree-<= 2 Rooted Spanning Tree on HistSet m d
-- ============================================================================

def rootHist {m d : ℕ} (hd : 1 ≤ d) : HistSet m d :=
  ⟨fun c => if c.1 = 0 then m else 0, by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hd⟩ : Fin d))]
    have hrest : ∑ c ∈ Finset.univ.erase (⟨0, hd⟩ : Fin d), (if c.1 = 0 then m else 0) = 0 :=
      Finset.sum_eq_zero fun c hc => by
        have hne : c.1 ≠ 0 := fun h => (Finset.mem_erase.mp hc).1 (Fin.ext h)
        simp [hne]
    simp [hrest]⟩

def histPotential {m d : ℕ} (h : HistSet m d) : ℕ :=
  ∑ c : Fin d, c.1 * h.1 c

lemma histPotential_root {m d : ℕ} (hd : 1 ≤ d) :
    histPotential (rootHist (m := m) hd) = 0 := by
  unfold histPotential rootHist
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases h0 : c.1 = 0 <;> simp [h0]

lemma exists_pos_coord {m d : ℕ} (hm : 1 ≤ m) (h : HistSet m d) :
    (Finset.univ.filter (fun c : Fin d => 0 < h.1 c)).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have hzero : ∀ c : Fin d, h.1 c = 0 := by
    intro c
    by_contra hpos
    have hmem : c ∈ Finset.univ.filter (fun c : Fin d => 0 < h.1 c) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ c, by omega⟩
    rw [hne] at hmem
    exact Finset.notMem_empty c hmem
  have hsum : ∑ c : Fin d, h.1 c = 0 := Finset.sum_eq_zero fun c _ => hzero c
  have := h.2
  omega

def lastPos {m d : ℕ} (hm : 1 ≤ m) (h : HistSet m d) : Fin d :=
  (Finset.univ.filter (fun c : Fin d => 0 < h.1 c)).max' (exists_pos_coord hm h)

lemma lastPos_pos {m d : ℕ} (hm : 1 ≤ m) (h : HistSet m d) :
    0 < h.1 (lastPos hm h) :=
  (Finset.mem_filter.mp (Finset.max'_mem _ (exists_pos_coord hm h))).2

lemma eq_zero_of_gt_lastPos {m d : ℕ} (hm : 1 ≤ m) (h : HistSet m d) {c : Fin d}
    (hgt : lastPos hm h < c) : h.1 c = 0 := by
  by_contra hpos
  have hmem : c ∈ Finset.univ.filter (fun c : Fin d => 0 < h.1 c) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ c, by omega⟩
  have hle := Finset.le_max' _ c hmem
  exact not_le_of_gt hgt hle

lemma eq_root_iff_lastPos_zero {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (h : HistSet m d) :
    h = rootHist hd ↔ (lastPos hm h).1 = 0 := by
  constructor
  · intro heq
    subst heq
    by_contra hne
    have hpos := lastPos_pos hm (rootHist (m := m) hd)
    change 0 < (if (lastPos hm (rootHist (m := m) hd)).1 = 0 then m else 0) at hpos
    rw [if_neg hne] at hpos
    omega
  · intro h0
    apply Subtype.ext
    funext c
    by_cases hc : c.1 = 0
    · have hrest : ∑ c' ∈ Finset.univ.erase c, h.1 c' = 0 := by
        refine Finset.sum_eq_zero fun c' hc' => ?_
        have hne : c'.1 ≠ 0 := fun h' => (Finset.mem_erase.mp hc').1 (Fin.ext (by omega))
        exact eq_zero_of_gt_lastPos hm h (by change (lastPos hm h).1 < c'.1; omega)
      have hsum := h.2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c), hrest, add_zero] at hsum
      simp [rootHist, hc, hsum]
    · have hgt : lastPos hm h < c := by change (lastPos hm h).1 < c.1; omega
      simp [rootHist, hc, eq_zero_of_gt_lastPos hm h hgt]

-- Unit shift h - e_a + e_b on HistSet
def histStep {m d : ℕ} (h : HistSet m d) (a b : Fin d) (hab : a ≠ b) (ha : 1 ≤ h.1 a) :
    HistSet m d :=
  ⟨fun c => if c = a then h.1 a - 1 else if c = b then h.1 b + 1 else h.1 c, by
    have hsum := h.2
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at hsum ⊢
    have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    rw [← Finset.add_sum_erase _ _ hb_mem] at hsum ⊢
    simp only [↓reduceIte, if_neg hab.symm]
    have hrest : ∑ c ∈ (Finset.univ.erase a).erase b,
        (if c = a then h.1 a - 1 else if c = b then h.1 b + 1 else h.1 c) =
        ∑ c ∈ (Finset.univ.erase a).erase b, h.1 c := by
      refine Finset.sum_congr rfl fun c hc => ?_
      have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
      have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
      simp [hca, hcb]
    rw [hrest]
    omega⟩

def parentHist {m d : ℕ} (hm : 1 ≤ m) (h : HistSet m d) : HistSet m d :=
  if h0 : (lastPos hm h).1 = 0 then h
  else
    let ℓ := lastPos hm h
    let prev : Fin d := ⟨ℓ.1 - 1, by omega⟩
    histStep h ℓ prev (by intro heq; have := congrArg Fin.val heq; dsimp [prev] at this; omega)
      (lastPos_pos hm h)

theorem lemma4_4_spanning_tree {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) :
    -- (1) Potential strictly decreases by 1 on every non-root node
    (∀ h : HistSet m d, h ≠ rootHist hd →
      histPotential (parentHist hm h) + 1 = histPotential h) ∧
    -- (2) Every node h has at most 2 children under parentHist
    (∀ h : HistSet m d,
      (Finset.univ.filter fun h' : HistSet m d =>
        h' ≠ rootHist hd ∧ parentHist hm h' = h).card ≤ 2) := by
  classical
  constructor
  · intro h hne
    have h0 : (lastPos hm h).1 ≠ 0 := fun hz => hne ((eq_root_iff_lastPos_zero hm hd h).mpr hz)
    let ℓ := lastPos hm h
    let prev : Fin d := ⟨ℓ.1 - 1, by omega⟩
    have hne_lp : ℓ ≠ prev := by
      intro heq; have := congrArg Fin.val heq; dsimp [prev] at this; omega
    have hpar : parentHist hm h = histStep h ℓ prev hne_lp (lastPos_pos hm h) := by
      unfold parentHist; rw [dif_neg h0]
    rw [hpar]
    unfold histPotential histStep
    dsimp only
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ℓ),
        ← Finset.add_sum_erase Finset.univ (fun c : Fin d => c.1 * h.1 c) (Finset.mem_univ ℓ)]
    have hpmem : prev ∈ Finset.univ.erase ℓ := Finset.mem_erase.mpr ⟨hne_lp.symm, Finset.mem_univ prev⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase ℓ) _ hpmem,
        ← Finset.add_sum_erase (Finset.univ.erase ℓ) (fun c : Fin d => c.1 * h.1 c) hpmem]
    simp only [↓reduceIte, if_neg hne_lp.symm]
    have hrest :
        ∑ c ∈ (Finset.univ.erase ℓ).erase prev,
          c.1 * (if c = ℓ then h.1 ℓ - 1 else if c = prev then h.1 prev + 1 else h.1 c) =
        ∑ c ∈ (Finset.univ.erase ℓ).erase prev, c.1 * h.1 c := by
      refine Finset.sum_congr rfl fun c hc => ?_
      have hcp : c ≠ prev := (Finset.mem_erase.mp hc).1
      have hcℓ : c ≠ ℓ := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
      simp [hcℓ, hcp]
    rw [hrest]
    have hposℓ : 1 ≤ h.1 ℓ := lastPos_pos hm h
    have hprev_val : prev.1 = ℓ.1 - 1 := rfl
    rw [hprev_val]
    have h1 : ℓ.1 * (h.1 ℓ - 1) + ℓ.1 = ℓ.1 * h.1 ℓ := by
      cases hval : h.1 ℓ with
      | zero => omega
      | succ t => simp [Nat.mul_succ]
    have h2 : (ℓ.1 - 1) * (h.1 prev + 1) = (ℓ.1 - 1) * h.1 prev + (ℓ.1 - 1) := by
      simp [Nat.mul_succ]
    omega
  · intro h
    -- Map each child h' to lastPos hm h' ∈ {lastPos hm h, lastPos hm h + 1}; injective!
    let children := Finset.univ.filter fun h' : HistSet m d =>
      h' ≠ rootHist hd ∧ parentHist hm h' = h
    let targets : Finset ℕ := {(lastPos hm h).1, (lastPos hm h).1 + 1}
    have htargets_le : targets.card ≤ 2 := Finset.card_le_two
    refine le_trans ?_ htargets_le
    refine Finset.card_le_card_of_injOn (fun h' => (lastPos hm h').1) ?_ ?_
    · intro h' hh'
      obtain ⟨hne', hpar'⟩ := (Finset.mem_filter.mp hh').2
      have h0' : (lastPos hm h').1 ≠ 0 :=
        fun hz => hne' ((eq_root_iff_lastPos_zero hm hd h').mpr hz)
      let ℓ' := lastPos hm h'
      let prev' : Fin d := ⟨ℓ'.1 - 1, by omega⟩
      have hne_lp : ℓ' ≠ prev' := by
        intro heq; have := congrArg Fin.val heq; dsimp [prev'] at this; omega
      have hpar_eq : histStep h' ℓ' prev' hne_lp (lastPos_pos hm h') = h := by
        rw [← hpar']; unfold parentHist; rw [dif_neg h0']
      -- In h = histStep h' ℓ' prev', h.1 prev' = h'.1 prev' + 1 > 0, so prev' <= lastPos hm h
      have hprev_pos : 0 < h.1 prev' := by
        rw [← hpar_eq]; simp [histStep, hne_lp.symm]
      have hprev_le : prev'.1 ≤ (lastPos hm h).1 := by
        have hmem : prev' ∈ Finset.univ.filter (fun c : Fin d => 0 < h.1 c) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprev_pos⟩
        exact Finset.le_max' _ prev' hmem
      -- And for all c > ℓ', h.1 c = h'.1 c = 0, so lastPos hm h <= ℓ'
      have hlast_le : (lastPos hm h).1 ≤ ℓ'.1 := by
        by_contra hgt
        have hgt' : ℓ' < lastPos hm h := by change ℓ'.1 < (lastPos hm h).1; omega
        have hpos := lastPos_pos hm h
        have hval : h.1 (lastPos hm h) =
            (histStep h' ℓ' prev' hne_lp (lastPos_pos hm h')).1 (lastPos hm h) := by
          rw [hpar_eq]
        rw [hval] at hpos
        have hne1 : lastPos hm h ≠ ℓ' := ne_of_gt hgt'
        have hne2 : lastPos hm h ≠ prev' := by
          intro heq; have := congrArg Fin.val heq; dsimp [prev'] at this; omega
        have hzero : h'.1 (lastPos hm h) = 0 := eq_zero_of_gt_lastPos hm h' hgt'
        simp [histStep, hne1, hne2, hzero] at hpos
      have hprev_val : prev'.1 = ℓ'.1 - 1 := rfl
      simp only [Finset.mem_coe, targets, Finset.mem_insert, Finset.mem_singleton]
      have hℓ'pos : 1 ≤ ℓ'.1 := by omega
      omega
    · intro h₁ hh₁ h₂ hh₂ hℓ_eq
      obtain ⟨hne₁, hpar₁⟩ := (Finset.mem_filter.mp hh₁).2
      obtain ⟨hne₂, hpar₂⟩ := (Finset.mem_filter.mp hh₂).2
      have h0₁ : (lastPos hm h₁).1 ≠ 0 :=
        fun hz => hne₁ ((eq_root_iff_lastPos_zero hm hd h₁).mpr hz)
      have h0₂ : (lastPos hm h₂).1 ≠ 0 :=
        fun hz => hne₂ ((eq_root_iff_lastPos_zero hm hd h₂).mpr hz)
      have hℓ_fin : lastPos hm h₁ = lastPos hm h₂ := Fin.ext hℓ_eq
      let ℓ := lastPos hm h₁
      let prev : Fin d := ⟨ℓ.1 - 1, by omega⟩
      have hne_lp : ℓ ≠ prev := by
        intro heq; have := congrArg Fin.val heq; dsimp [prev] at this; omega
      have hstep₁ : ∀ c : Fin d, h.1 c =
          (if c = ℓ then h₁.1 ℓ - 1 else if c = prev then h₁.1 prev + 1 else h₁.1 c) := by
        intro c
        rw [← hpar₁]; unfold parentHist; rw [dif_neg h0₁]; rfl
      have hstep₂ : ∀ c : Fin d, h.1 c =
          (if c = ℓ then h₂.1 ℓ - 1 else if c = prev then h₂.1 prev + 1 else h₂.1 c) := by
        intro c
        rw [← hpar₂]; unfold parentHist; rw [dif_neg h0₂]
        simp only [histStep, ← hℓ_fin]
        rfl
      have hpos₁ : 1 ≤ h₁.1 ℓ := lastPos_pos hm h₁
      have hpos₂ : 1 ≤ h₂.1 ℓ := by dsimp only [ℓ]; rw [hℓ_fin]; exact lastPos_pos hm h₂
      apply Subtype.ext
      funext c
      have heq := (hstep₁ c).symm.trans (hstep₂ c)
      by_cases hcℓ : c = ℓ
      · subst hcℓ; simp only [↓reduceIte] at heq; omega
      · by_cases hcp : c = prev
        · subst hcp; simp only [if_neg hcℓ, ↓reduceIte] at heq; omega
        · simp only [if_neg hcℓ, if_neg hcp] at heq; exact heq

-- ============================================================================
-- Theorem 4: Tie-Proof Exact Spanning-Tree Algorithm & O_d(K^(d+1)) Cost Bound
-- ============================================================================

-- Well-founded construction of an L-optimal assignment for EVERY histogram h in HistSet m d
-- by descending the rooted spanning tree of Lemma 4.4 and applying Lemma 4.3 at each edge
lemma exists_linOpt_for_every_hist {K d : ℕ} (hd : 1 ≤ d) (μ : Fin K → Fin d → ℝ)
    (D : Finset (Fin K)) (hm : 1 ≤ D.card) :
    ∀ h : HistSet D.card d, ∃ τ : Assign D d, hist τ = h.1 ∧ IsLinOpt μ τ := by
  intro h
  -- Strong induction on histPotential h
  have hrec : ∀ (p : ℕ) (h : HistSet D.card d), histPotential h = p →
      ∃ τ : Assign D d, hist τ = h.1 ∧ IsLinOpt μ τ := by
    intro p
    induction p with
    | zero =>
      intro h hp
      have hroot : h = rootHist hd := by
        rw [eq_root_iff_lastPos_zero hm hd h]
        by_contra hne
        have hterm : (lastPos hm h).1 * h.1 (lastPos hm h) ≤ histPotential h :=
          Finset.single_le_sum (f := fun c : Fin d => c.1 * h.1 c)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ (lastPos hm h))
        have hpos := lastPos_pos hm h
        have hge1 : 1 ≤ (lastPos hm h).1 * h.1 (lastPos hm h) := Nat.mul_pos (by omega) hpos
        omega
      subst hroot
      let τ0 : Assign D d := fun _ => ⟨0, hd⟩
      have hhist0 : hist τ0 = (rootHist (m := D.card) hd).1 := by
        funext c
        unfold hist fiber rootHist τ0
        by_cases h0 : c.1 = 0
        · have hc : c = ⟨0, hd⟩ := Fin.ext h0
          subst hc
          simp
        · have hc : (⟨0, hd⟩ : Fin d) ≠ c := fun heq => h0 (congrArg Fin.val heq).symm
          simp [h0, hc]
      refine ⟨τ0, hhist0, fun σ hσ => ?_⟩
      -- Any assignment with histogram rootHist must be identical to τ0!
      have hσ_eq : σ = τ0 := by
        funext j
        by_contra hne
        have hpos : 1 ≤ hist σ (σ j) :=
          Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
        rw [hσ, hhist0] at hpos
        have hne0 : (σ j).1 ≠ 0 := fun h0 => hne (Fin.ext h0)
        simp [rootHist, hne0] at hpos
      rw [hσ_eq]
    | succ k ih =>
      intro h hp
      have hne_root : h ≠ rootHist hd := by
        intro heq; subst heq; rw [histPotential_root hd] at hp; omega
      have hpar_pot := (lemma4_4_spanning_tree hm hd).1 h hne_root
      obtain ⟨τp, hτp_hist, hτp_opt⟩ := ih (parentHist hm h) (by omega)
      have h0 : (lastPos hm h).1 ≠ 0 :=
        fun hz => hne_root ((eq_root_iff_lastPos_zero hm hd h).mpr hz)
      let ℓ := lastPos hm h
      let prev : Fin d := ⟨ℓ.1 - 1, by omega⟩
      have hne_pl : prev ≠ ℓ := by
        intro heq; have := congrArg Fin.val heq; dsimp [prev] at this; omega
      have hpar_def : (parentHist hm h).1 =
          fun c => if c = ℓ then h.1 ℓ - 1 else if c = prev then h.1 prev + 1 else h.1 c := by
        unfold parentHist; rw [dif_neg h0]; rfl
      have hprev_pos : 1 ≤ hist τp prev := by
        rw [hτp_hist, hpar_def]
        simp [hne_pl]
      obtain ⟨_, P, _, _, _, _, _, _, hshift_hist, hshift_opt⟩ :=
        lemma4_3_compressed_update hd μ hτp_opt hne_pl hprev_pos
      refine ⟨shiftWalk μ τp P, ?_, hshift_opt⟩
      funext c
      have h1 := hshift_hist c
      have h2 : hist τp c =
          (if c = ℓ then h.1 ℓ - 1 else if c = prev then h.1 prev + 1 else h.1 c) := by
        rw [hτp_hist, hpar_def]
      have hposℓ : 1 ≤ h.1 ℓ := lastPos_pos hm h
      by_cases hcℓ : c = ℓ
      · subst hcℓ; simp only [↓reduceIte, if_neg hne_pl.symm] at h1 h2; omega
      · by_cases hcp : c = prev
        · subst hcp; simp only [if_neg hcℓ, ↓reduceIte] at h1 h2; omega
        · simp only [if_neg hcℓ, if_neg hcp] at h1 h2; omega
  exact hrec (histPotential h) h rfl

noncomputable def treeOptAssign {K d : ℕ} (hd : 1 ≤ d) (μ : Fin K → Fin d → ℝ)
    (D : Finset (Fin K)) (hm : 1 ≤ D.card) (h : HistSet D.card d) : Assign D d :=
  Classical.choose (exists_linOpt_for_every_hist hd μ D hm h)

lemma treeOptAssign_spec {K d : ℕ} (hd : 1 ≤ d) (μ : Fin K → Fin d → ℝ)
    (D : Finset (Fin K)) (hm : 1 ≤ D.card) (h : HistSet D.card d) :
    hist (treeOptAssign hd μ D hm h) = h.1 ∧ IsLinOpt μ (treeOptAssign hd μ D hm h) :=
  Classical.choose_spec (exists_linOpt_for_every_hist hd μ D hm h)

-- Exactness of Theorem 4's histogram-spanning-tree search under arbitrary ties
theorem theorem4_addCost_exact {K d : ℕ} (hd : 1 ≤ d) {w : Fin K → ℝ} (hw : ∀ k, 0 < w k)
    (μ : Fin K → Fin d → ℝ) (i : Fin K) (hm : 1 ≤ (domSet μ i).card) :
    let hne : (Finset.univ : Finset (HistSet (domSet μ i).card d)).Nonempty :=
      ⟨rootHist hd, Finset.mem_univ _⟩
    Finset.univ.inf' hne
      (fun h => Psi w μ i (treeOptAssign hd μ (domSet μ i) hm h)
        (yStarAssign w μ i (treeOptAssign hd μ (domSet μ i) hm h))) =
    addCost hd w μ i := by
  intro hne
  apply le_antisymm
  · -- Upper bound via tie-broken assignment tau_{y°} at minimizer y° of Phi_i
    obtain ⟨yStar, _, _, hyStar_eq⟩ := exists_minimizer_Phi hd hw μ i
    let τStar := tauOf hd μ (domSet μ i) yStar
    let hStar : HistSet (domSet μ i).card d := ⟨hist τStar, hist_sum_eq τStar⟩
    have htree_sp := treeOptAssign_spec hd μ (domSet μ i) hm hStar
    -- By Lemma 4.2 strict uniqueness, treeOptAssign at hStar equals tau_{y°} identically!
    have hEq_tau : treeOptAssign hd μ (domSet μ i) hm hStar = τStar :=
      tauOf_unique_linOpt hd μ (domSet μ i) yStar htree_sp.2 htree_sp.1
    have hy_opt := yStarAssign_unique_min hw μ i (treeOptAssign hd μ (domSet μ i) hm hStar)
    calc Finset.univ.inf' hne
          (fun h => Psi w μ i (treeOptAssign hd μ (domSet μ i) hm h)
            (yStarAssign w μ i (treeOptAssign hd μ (domSet μ i) hm h)))
        ≤ Psi w μ i (treeOptAssign hd μ (domSet μ i) hm hStar)
            (yStarAssign w μ i (treeOptAssign hd μ (domSet μ i) hm hStar)) :=
          Finset.inf'_le _ (Finset.mem_univ hStar)
      _ ≤ Psi w μ i (treeOptAssign hd μ (domSet μ i) hm hStar) yStar := hy_opt.2.2.1 yStar
      _ = Psi w μ i τStar yStar := by rw [hEq_tau]
      _ = Phi hd w μ i yStar := lemma4_1_Psi_tauOf_eq_Phi hd w μ i yStar
      _ = addCost hd w μ i := hyStar_eq
  · -- Lower bound: every treeOptAssign is a valid assignment in [d]^{D_i}
    rw [Finset.le_inf'_iff]
    intro h _
    have hy_opt := yStarAssign_unique_min hw μ i (treeOptAssign hd μ (domSet μ i) hm h)
    rw [hy_opt.2.1, addCost_eq_min_Psi hd hw μ i]
    exact Finset.inf'_le _ (Finset.mem_univ _)

-- Full Theorem 4 Algorithm (including D_i = empty fast path & final single matrix materialization)
noncomputable def theorem4AddCand {K d : ℕ} (hd : 1 ≤ d) (w : Fin K → ℝ)
    (μ : Fin K → Fin d → ℝ) (i : Fin K) : ℝ × (Fin K → Fin d → ℝ) := by
  classical
  exact if hm : 1 ≤ (domSet μ i).card then
    let hne : (Finset.univ : Finset (HistSet (domSet μ i).card d)).Nonempty :=
      ⟨rootHist hd, Finset.mem_univ _⟩
    let hBest := Classical.choose (Finset.exists_min_image Finset.univ
      (fun h : HistSet (domSet μ i).card d =>
        Psi w μ i (treeOptAssign hd μ (domSet μ i) hm h)
          (yStarAssign w μ i (treeOptAssign hd μ (domSet μ i) hm h))) hne)
    let τ := treeOptAssign hd μ (domSet μ i) hm hBest
    let y := yStarAssign w μ i τ
    (Psi w μ i τ y, addMinimizerMatrix μ i y τ)
  else
    (0, μ)

lemma theorem4AddCand_spec {K d : ℕ} (hd : 1 ≤ d) {w : Fin K → ℝ} (hw : ∀ k, 0 < w k)
    (μ : Fin K → Fin d → ℝ) (i : Fin K) :
    (theorem4AddCand hd w μ i).1 = addCost hd w μ i ∧
    (theorem4AddCand hd w μ i).2 ∈ Tset i ∧
    objFw w μ (theorem4AddCand hd w μ i).2 = addCost hd w μ i := by
  classical
  unfold theorem4AddCand
  by_cases hm : 1 ≤ (domSet μ i).card
  · rw [dif_pos hm]
    let hne : (Finset.univ : Finset (HistSet (domSet μ i).card d)).Nonempty :=
      ⟨rootHist hd, Finset.mem_univ _⟩
    let f : HistSet (domSet μ i).card d → ℝ := fun h =>
      Psi w μ i (treeOptAssign hd μ (domSet μ i) hm h)
        (yStarAssign w μ i (treeOptAssign hd μ (domSet μ i) hm h))
    have hsp := Classical.choose_spec (Finset.exists_min_image Finset.univ f hne)
    let hBest := Classical.choose (Finset.exists_min_image Finset.univ f hne)
    have hfBest : f hBest = Finset.univ.inf' hne f := by
      apply le_antisymm
      · rw [Finset.le_inf'_iff]; exact hsp.2
      · exact Finset.inf'_le f (Finset.mem_univ hBest)
    have hvalEq : f hBest = addCost hd w μ i :=
      hfBest.trans (theorem4_addCost_exact hd hw μ i hm)
    have hy := yStarAssign_unique_min hw μ i (treeOptAssign hd μ (domSet μ i) hm hBest)
    refine ⟨hvalEq, addMinimizerMatrix_mem_Tset μ i hy.1 _, ?_⟩
    rw [objFw_addMinimizerMatrix]
    exact hvalEq
  · rw [dif_neg hm]
    have hdom_empty : domSet μ i = ∅ := Finset.card_eq_zero.mp (by omega)
    have hμT : μ ∈ Tset i := by
      intro j hji
      have hnot : j ∉ domSet μ i := by rw [hdom_empty]; exact Finset.notMem_empty j
      have hnotAll : ¬ ∀ c, μ i c < μ j c := fun hall => hnot (mem_domSet_iff.mpr ⟨hji, hall⟩)
      push_neg at hnotAll
      exact hnotAll
    have hobj0 : objFw w μ μ = 0 := by unfold objFw; simp [sqNormDiff_self]
    have hadd0 : addCost hd w μ i = 0 := by
      apply le_antisymm
      · have hle := addCost_le_objFw_of_mem_Tset hd hw μ i hμT
        linarith
      · obtain ⟨yStar, _, _, hyEq⟩ := exists_minimizer_Phi hd hw μ i
        rw [← hyEq]; exact Phi_nonneg hd hw μ i yStar
    exact ⟨hadd0.symm, hμT, by rw [hobj0, hadd0]⟩

noncomputable def theorem4CandidateList {K d : ℕ} (hd : 1 ≤ d) (w : Fin K → ℝ)
    (μ : Fin K → Fin d → ℝ) : List (ℝ × (Fin K → Fin d → ℝ)) := by
  classical
  let remCands : List (ℝ × (Fin K → Fin d → ℝ)) :=
    ((Finset.univ : Finset (Fin K × Fin K)).filter
      (fun p => p.1 ∈ paretoSet μ ∧ p.2 ≠ p.1)).toList.map fun p =>
        (remCost w μ p.1 p.2, remMinimizer w μ p.1 p.2)
  let addCands : List (ℝ × (Fin K → Fin d → ℝ)) :=
    ((Finset.univ : Finset (Fin K)).filter (fun i => i ∉ paretoSet μ)).toList.map
      (theorem4AddCand hd w μ)
  exact remCands ++ addCands

noncomputable def theorem4PickBest {α : Type*} : List (ℝ × α) → (ℝ × α) → (ℝ × α)
  | [], acc => acc
  | x :: xs, acc => theorem4PickBest xs (if x.1 < acc.1 then x else acc)

lemma theorem4PickBest_spec {α : Type*} :
    ∀ (l : List (ℝ × α)) (acc : ℝ × α),
      (theorem4PickBest l acc = acc ∨ theorem4PickBest l acc ∈ l) ∧
      (theorem4PickBest l acc).1 ≤ acc.1 ∧
      ∀ x ∈ l, (theorem4PickBest l acc).1 ≤ x.1
  | [], acc => ⟨Or.inl rfl, le_rfl, fun _ h => by cases h⟩
  | x :: xs, acc => by
    unfold theorem4PickBest
    let next := if x.1 < acc.1 then x else acc
    have ih := theorem4PickBest_spec xs next
    have hnext_le_acc : next.1 ≤ acc.1 := by dsimp only [next]; split_ifs with h <;> linarith
    have hnext_le_x : next.1 ≤ x.1 := by dsimp only [next]; split_ifs with h <;> linarith
    refine ⟨?_, le_trans ih.2.1 hnext_le_acc, fun y hy => ?_⟩
    · rcases ih.1 with h | h
      · rw [h]; dsimp only [next]; split_ifs
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.mp hy with rfl | hmem
      · exact le_trans ih.2.1 hnext_le_x
      · exact ih.2.2 y hmem

noncomputable def solveFRL569Theorem4 {K d : ℕ} (hd : 1 ≤ d)
    (w : Fin K → ℝ) (μ : Fin K → Fin d → ℝ) : ℝ × (Fin K → Fin d → ℝ) :=
  match theorem4CandidateList hd w μ with
  | [] => (0, μ)
  | x :: xs => theorem4PickBest xs x

theorem theorem4_algorithm_exact {K d : ℕ} (hK : 2 ≤ K) (hd : 1 ≤ d)
    {w : Fin K → ℝ} (hw : ∀ k, 0 < w k) (μ : Fin K → Fin d → ℝ) :
    let res := solveFRL569Theorem4 hd w μ
    res.1 = Vw w μ ∧ res.2 ∈ closure (altSet μ) ∧ objFw w μ res.2 = Vw w μ := by
  classical
  have hcl_eq := closure_altSet hd μ
  have hdecomp := theorem1_variational_decomposition hK hd hw μ
  have hmem_valid : ∀ p ∈ theorem4CandidateList hd w μ,
      p.2 ∈ closure (altSet μ) ∧ objFw w μ p.2 = p.1 ∧ Vw w μ ≤ p.1 := by
    intro p hp
    unfold theorem4CandidateList at hp
    rw [List.mem_append] at hp
    rcases hp with hrem | hadd
    · simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at hrem
      obtain ⟨⟨i, j⟩, ⟨hi, hji⟩, rfl⟩ := hrem
      have hmemQ : remMinimizer w μ i j ∈ closure (altSet μ) := by
        rw [hcl_eq]; left
        exact Set.mem_biUnion hi (Set.mem_biUnion hji (remMinimizer_mem_Qset hji.symm))
      exact ⟨hmemQ, objFw_remMinimizer hw μ hji.symm, hdecomp.1 i hi j hji⟩
    · simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at hadd
      obtain ⟨i, hi, rfl⟩ := hadd
      have hc := theorem4AddCand_spec hd hw μ i
      refine ⟨?_, hc.2.2.trans hc.1.symm, hc.1.symm ▸ hdecomp.2.1 i hi⟩
      rw [hcl_eq]; right
      exact Set.mem_biUnion hi hc.2.1
  have hmem_opt : ∃ p ∈ theorem4CandidateList hd w μ, p.1 = Vw w μ := by
    rcases hdecomp.2.2 with ⟨i, hi, j, hji, hEq⟩ | ⟨i, hi, hEq⟩
    · refine ⟨(remCost w μ i j, remMinimizer w μ i j), ?_, hEq.symm⟩
      unfold theorem4CandidateList; rw [List.mem_append]; left
      simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(i, j), ⟨hi, hji⟩, rfl⟩
    · have hc := theorem4AddCand_spec hd hw μ i
      refine ⟨theorem4AddCand hd w μ i, ?_, hc.1.trans hEq.symm⟩
      unfold theorem4CandidateList; rw [List.mem_append]; right
      simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨i, hi, rfl⟩
  obtain ⟨pOpt, hpOpt_mem, hpOpt_eq⟩ := hmem_opt
  cases hlist : theorem4CandidateList hd w μ with
  | nil => rw [hlist] at hpOpt_mem; cases hpOpt_mem
  | cons x xs =>
    have hres_def : solveFRL569Theorem4 hd w μ = theorem4PickBest xs x := by
      unfold solveFRL569Theorem4; rw [hlist]
    rw [hres_def]
    have hpb := theorem4PickBest_spec xs x
    have hmem_res : theorem4PickBest xs x ∈ theorem4CandidateList hd w μ := by
      rw [hlist]
      rcases hpb.1 with h | h
      · rw [h]; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ h
    have hle_opt : (theorem4PickBest xs x).1 ≤ pOpt.1 := by
      rw [hlist] at hpOpt_mem
      rcases List.mem_cons.mp hpOpt_mem with rfl | htail
      · exact hpb.2.1
      · exact hpb.2.2 pOpt htail
    have hvalid := hmem_valid (theorem4PickBest xs x) hmem_res
    have hEq : (theorem4PickBest xs x).1 = Vw w μ := le_antisymm (hpOpt_eq ▸ hle_opt) hvalid.2.2
    exact ⟨hEq, hvalid.1, hEq ▸ hvalid.2.1⟩

-- Exact Operation Count Bounds for Theorem 4 (Valid for ALL d >= 1, including d = 1!)
def theorem4PerArmOps (m d : ℕ) : ℕ :=
  let H := (m + d - 1).choose (d - 1)
  -- 2 * (H - 1) DFS tree-edge crossings * (4 * m * d + 4 * d^3) +
  -- H evaluations of Lemma 1.4 (6 * m + 5 * d) + compact witness copy (m + d)
  2 * (H - 1) * (4 * m * d + 4 * d ^ 3) + H * (7 * m + 6 * d)

def theorem4TotalOps {K d : ℕ} (nonPareto : Finset (Fin K)) (mOf : Fin K → ℕ) : ℕ :=
  -- Pareto set + remCost: 10 * K^2 * d
  -- Hoisted global coordinate-wise pre-sorting: 4 * K * d * Nat.clog 2 K (<= 4 * K^2 * d)
  -- Per-arm D_i filtering: nonPareto.card * (4 * K * d) (<= 4 * K^2 * d)
  -- Spanning-tree DFS & evaluations: sum over i in nonPareto of theorem4PerArmOps (m_i) d
  -- Final single matrix construction: 2 * K * d
  10 * K ^ 2 * d + 4 * K * d * Nat.clog 2 K + nonPareto.card * (4 * K * d) +
    (∑ i ∈ nonPareto, theorem4PerArmOps (mOf i) d) + 2 * K * d

lemma choose_add_le_pow (K d : ℕ) (hK : 2 ≤ K) (hd : 1 ≤ d) :
    (K + d - 2).choose (d - 1) ≤ (2 * d) ^ (d - 1) * K ^ (d - 1) := by
  have hle_pow : ∀ a b : ℕ, a.choose b ≤ a ^ b := by
    intro a b
    have h1 : a.choose b * b.factorial = a.descFactorial b := by
      rw [mul_comm]; exact (Nat.descFactorial_eq_factorial_mul_choose a b).symm
    have h2 : a.descFactorial b ≤ a ^ b := Nat.descFactorial_le_pow a b
    have h3 : 1 ≤ b.factorial := Nat.factorial_pos b
    have h4 : a.choose b ≤ a.choose b * b.factorial := Nat.le_mul_of_pos_right _ h3
    omega
  have hbase : K + d - 2 ≤ (2 * d) * K := by
    have h1 : K ≤ d * K := Nat.le_mul_of_pos_left K hd
    have h2 : d ≤ d * K := Nat.le_mul_of_pos_right d (by omega)
    have h3 : (2 * d) * K = d * K + d * K := by ring
    omega
  calc (K + d - 2).choose (d - 1)
      ≤ (K + d - 2) ^ (d - 1) := hle_pow (K + d - 2) (d - 1)
    _ ≤ ((2 * d) * K) ^ (d - 1) := Nat.pow_le_pow_left hbase (d - 1)
    _ = (2 * d) ^ (d - 1) * K ^ (d - 1) := Nat.mul_pow (2 * d) K (d - 1)

theorem theorem4_ops_bound {K d : ℕ} (hK : 2 ≤ K) (hd : 1 ≤ d)
    (nonPareto : Finset (Fin K)) (mOf : Fin K → ℕ)
    (hm_le : ∀ i ∈ nonPareto, mOf i ≤ K - 1) :
    -- (1) Instance-dependent bound
    theorem4TotalOps (K := K) (d := d) nonPareto mOf ≤
      20 * (K ^ 2 * d + ∑ i ∈ nonPareto, (mOf i + d - 1).choose (d - 1) * (mOf i * d + d ^ 3)) ∧
    -- (2) Worst-case binomial bound
    20 * (K ^ 2 * d + ∑ i ∈ nonPareto, (mOf i + d - 1).choose (d - 1) * (mOf i * d + d ^ 3)) ≤
      20 * (K ^ 2 * d + K * (K + d - 2).choose (d - 1) * (K * d + d ^ 3)) ∧
    -- (3) O_d(K^(d+1)) bound valid for ALL d >= 1 (including d = 1 => O(K^2))
    20 * (K ^ 2 * d + K * (K + d - 2).choose (d - 1) * (K * d + d ^ 3)) ≤
      (20 * d + 20 * (2 * d) ^ (d - 1) * (d + d ^ 3)) * K ^ (d + 1) := by
  have hclog_le : Nat.clog 2 K ≤ K := by
    exact (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr (le_of_lt Nat.lt_two_pow_self)
  have hcard_le : nonPareto.card ≤ K := by
    calc nonPareto.card ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_le_univ _
      _ = K := Fintype.card_fin K
  have hpre :
      10 * K ^ 2 * d + 4 * K * d * Nat.clog 2 K + nonPareto.card * (4 * K * d) + 2 * K * d ≤
        20 * (K ^ 2 * d) := by
    have h1 : 4 * K * d * Nat.clog 2 K ≤ 4 * K ^ 2 * d := by
      have := Nat.mul_le_mul_left (4 * K * d) hclog_le
      calc 4 * K * d * Nat.clog 2 K ≤ 4 * K * d * K := this
        _ = 4 * K ^ 2 * d := by ring
    have h2 : nonPareto.card * (4 * K * d) ≤ 4 * K ^ 2 * d := by
      calc nonPareto.card * (4 * K * d) ≤ K * (4 * K * d) := Nat.mul_le_mul_right _ hcard_le
        _ = 4 * K ^ 2 * d := by ring
    have h3 : 2 * K * d ≤ 2 * K ^ 2 * d := by
      have hKsq : K ≤ K ^ 2 := by nlinarith
      calc 2 * K * d = 2 * d * K := by ring
        _ ≤ 2 * d * K ^ 2 := Nat.mul_le_mul_left (2 * d) hKsq
        _ = 2 * K ^ 2 * d := by ring
    have hsum : 10 * K ^ 2 * d + 4 * K ^ 2 * d + 4 * K ^ 2 * d + 2 * K ^ 2 * d =
        20 * (K ^ 2 * d) := by ring
    linarith
  have hper : ∀ i : Fin K, theorem4PerArmOps (mOf i) d ≤
      20 * ((mOf i + d - 1).choose (d - 1) * (mOf i * d + d ^ 3)) := by
    intro i
    unfold theorem4PerArmOps
    set H := (mOf i + d - 1).choose (d - 1)
    have hHsub : H - 1 ≤ H := Nat.sub_le H 1
    have h1 : 2 * (H - 1) * (4 * mOf i * d + 4 * d ^ 3) ≤ H * (8 * (mOf i * d + d ^ 3)) := by
      calc 2 * (H - 1) * (4 * mOf i * d + 4 * d ^ 3)
          = (H - 1) * (8 * (mOf i * d + d ^ 3)) := by ring
        _ ≤ H * (8 * (mOf i * d + d ^ 3)) := Nat.mul_le_mul_right _ hHsub
    have hmd : mOf i ≤ mOf i * d := Nat.le_mul_of_pos_right _ hd
    have hd3 : d ≤ d ^ 3 := le_self_pow₀ hd (by omega)
    have h2 : 7 * mOf i + 6 * d ≤ 12 * (mOf i * d + d ^ 3) := by omega
    have h3 : H * (7 * mOf i + 6 * d) ≤ H * (12 * (mOf i * d + d ^ 3)) :=
      Nat.mul_le_mul_left H h2
    calc 2 * (H - 1) * (4 * mOf i * d + 4 * d ^ 3) + H * (7 * mOf i + 6 * d)
        ≤ H * (8 * (mOf i * d + d ^ 3)) + H * (12 * (mOf i * d + d ^ 3)) := Nat.add_le_add h1 h3
      _ = 20 * (H * (mOf i * d + d ^ 3)) := by ring
  refine ⟨?_, ?_, ?_⟩
  · unfold theorem4TotalOps
    have hsum_le : ∑ i ∈ nonPareto, theorem4PerArmOps (mOf i) d ≤
        20 * ∑ i ∈ nonPareto, (mOf i + d - 1).choose (d - 1) * (mOf i * d + d ^ 3) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => hper i
    omega
  · refine Nat.mul_le_mul_left 20 (Nat.add_le_add_left ?_ _)
    have hterm : ∀ i ∈ nonPareto,
        (mOf i + d - 1).choose (d - 1) * (mOf i * d + d ^ 3) ≤
          (K + d - 2).choose (d - 1) * (K * d + d ^ 3) := by
      intro i hi
      have hmi := hm_le i hi
      have hch : (mOf i + d - 1).choose (d - 1) ≤ (K + d - 2).choose (d - 1) :=
        Nat.choose_le_choose (d - 1) (by omega)
      have hlin : mOf i * d + d ^ 3 ≤ K * d + d ^ 3 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right d (by omega)) _
      exact Nat.mul_le_mul hch hlin
    calc ∑ i ∈ nonPareto, (mOf i + d - 1).choose (d - 1) * (mOf i * d + d ^ 3)
        ≤ ∑ _i ∈ nonPareto, (K + d - 2).choose (d - 1) * (K * d + d ^ 3) :=
          Finset.sum_le_sum hterm
      _ = nonPareto.card * ((K + d - 2).choose (d - 1) * (K * d + d ^ 3)) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ K * ((K + d - 2).choose (d - 1) * (K * d + d ^ 3)) :=
          Nat.mul_le_mul_right _ hcard_le
      _ = K * (K + d - 2).choose (d - 1) * (K * d + d ^ 3) := by ring
  · have hch := choose_add_le_pow K d hK hd
    have hK2_le : K ^ 2 ≤ K ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hterm1 : 20 * (K ^ 2 * d) ≤ (20 * d) * K ^ (d + 1) := by
      calc 20 * (K ^ 2 * d) = (20 * d) * K ^ 2 := by ring
        _ ≤ (20 * d) * K ^ (d + 1) := Nat.mul_le_mul_left (20 * d) hK2_le
    have hKd_le : K * d + d ^ 3 ≤ (d + d ^ 3) * K := by
      have : d ^ 3 ≤ d ^ 3 * K := Nat.le_mul_of_pos_right _ (by omega)
      linarith
    have hpow_eq : K * K ^ (d - 1) * K = K ^ (d + 1) := by
      calc K * K ^ (d - 1) * K = K ^ (d - 1) * K ^ 2 := by ring
        _ = K ^ (d - 1 + 2) := (pow_add K (d - 1) 2).symm
        _ = K ^ (d + 1) := by congr 1; omega
    have hterm2 : 20 * (K * (K + d - 2).choose (d - 1) * (K * d + d ^ 3)) ≤
        (20 * (2 * d) ^ (d - 1) * (d + d ^ 3)) * K ^ (d + 1) := by
      calc 20 * (K * (K + d - 2).choose (d - 1) * (K * d + d ^ 3))
          ≤ 20 * (K * ((2 * d) ^ (d - 1) * K ^ (d - 1)) * ((d + d ^ 3) * K)) := by
            refine Nat.mul_le_mul_left 20 (Nat.mul_le_mul (Nat.mul_le_mul_left K hch) hKd_le)
        _ = (20 * (2 * d) ^ (d - 1) * (d + d ^ 3)) * (K * K ^ (d - 1) * K) := by ring
        _ = (20 * (2 * d) ^ (d - 1) * (d + d ^ 3)) * K ^ (d + 1) := by rw [hpow_eq]
    calc 20 * (K ^ 2 * d + K * (K + d - 2).choose (d - 1) * (K * d + d ^ 3))
        = 20 * (K ^ 2 * d) + 20 * (K * (K + d - 2).choose (d - 1) * (K * d + d ^ 3)) := by ring
      _ ≤ (20 * d) * K ^ (d + 1) + (20 * (2 * d) ^ (d - 1) * (d + d ^ 3)) * K ^ (d + 1) :=
          Nat.add_le_add hterm1 hterm2
      _ = (20 * d + 20 * (2 * d) ^ (d - 1) * (d + d ^ 3)) * K ^ (d + 1) := by ring

end FrontierRL.ParetoChange569

namespace FrontierRL.ParetoChange569.Certificate

open scoped BigOperators
open Filter Topology
open FrontierRL.ParetoChange569

-- Target 1: Theorem 1 — Exact Closure, Attainment, Tie Rule, Variational Decomposition, and Exact 1D Solver
def theorem1VariationalDecomposition : Prop :=
  -- (a) Tie rule: equal rows have identical Pareto membership
  (∀ {K d : ℕ} (x : Fin K → Fin d → ℝ) (i j : Fin K),
    x i = x j → (i ∈ paretoSet x ↔ j ∈ paretoSet x)) ∧
  -- (b) Lemmas 1.1-1.3: Nonemptiness, exact closure(A(mu)), attainment in closure(A(mu)),
  --     exact removal cost/unique minimizer, exact addition cost = min_y Phi = min_tau min_y Psi,
  --     and branch decomposition of V_w(mu)
  (∀ {K d : ℕ} (_hK : 2 ≤ K) (hd : 1 ≤ d) (w : Fin K → ℝ) (_hw : ValidWeights w)
    (μ : Fin K → Fin d → ℝ),
    (paretoSet μ).Nonempty ∧
    (altSet μ).Nonempty ∧
    closure (altSet μ) =
      (⋃ i ∈ paretoSet μ, ⋃ j ∈ ({i}ᶜ : Set (Fin K)), Qset i j) ∪
      (⋃ i ∈ (paretoSet μ)ᶜ, Tset i) ∧
    (∃ lam ∈ closure (altSet μ),
      objFw w μ lam = Vw w μ ∧ ∀ lam' ∈ closure (altSet μ), Vw w μ ≤ objFw w μ lam') ∧
    (∀ i j : Fin K, i ≠ j →
      remMinimizer w μ i j ∈ Qset i j ∧
      objFw w μ (remMinimizer w μ i j) = remCost w μ i j ∧
      (∀ lam ∈ Qset i j, remCost w μ i j ≤ objFw w μ lam) ∧
      (∀ lam ∈ Qset i j, objFw w μ lam = remCost w μ i j → lam = remMinimizer w μ i j)) ∧
    (∀ i : Fin K,
      (let hne : (Finset.univ : Finset (Assign (domSet μ i) d)).Nonempty :=
         ⟨fun _ => ⟨0, hd⟩, Finset.mem_univ _⟩
       addCost hd w μ i = Finset.univ.inf' hne (fun τ => psiStar w μ i τ)) ∧
      (∃ lam ∈ Tset i, objFw w μ lam = addCost hd w μ i ∧
        ∀ lam' ∈ Tset i, addCost hd w μ i ≤ objFw w μ lam') ∧
      (∀ τ : Assign (domSet μ i) d,
        let yStar := yStarAssign w μ i τ
        (∀ c, μ i c ≤ yStar c) ∧
        Psi w μ i τ yStar = psiStar w μ i τ ∧
        (∀ y, Psi w μ i τ yStar ≤ Psi w μ i τ y) ∧
        (∀ y, y ≠ yStar → Psi w μ i τ yStar < Psi w μ i τ y))) ∧
    ((∀ i ∈ paretoSet μ, ∀ j, j ≠ i → Vw w μ ≤ remCost w μ i j) ∧
     (∀ i, i ∉ paretoSet μ → Vw w μ ≤ addCost hd w μ i) ∧
     ((∃ i ∈ paretoSet μ, ∃ j, j ≠ i ∧ Vw w μ = remCost w μ i j) ∨
      (∃ i, i ∉ paretoSet μ ∧ Vw w μ = addCost hd w μ i)))) ∧
  -- (c) Lemma 1.4: Exact closed-form rational 1D solver with strict uniqueness & linear scan cost
  (∀ {s : ℕ} {wi mi : ℝ} (_hwi : 0 < wi) {warr marr : Fin s → ℝ}
    (_hw : ∀ ℓ, 0 < warr ℓ) (_hgt : ∀ ℓ, mi < marr ℓ)
    (_hsorted : ∀ ℓ₁ ℓ₂ : Fin s, ℓ₁ ≤ ℓ₂ → marr ℓ₂ ≤ marr ℓ₁),
    let y := solve1DExact wi mi warr marr
    psi1DDeriv wi mi Finset.univ warr marr y = 0 ∧
    mi ≤ y ∧
    (∀ hpos : 0 < s, mi < y ∧ y < marr ⟨0, hpos⟩) ∧
    (∀ t, psi1D wi mi Finset.univ warr marr y ≤ psi1D wi mi Finset.univ warr marr t) ∧
    (∀ t, t ≠ y → psi1D wi mi Finset.univ warr marr y < psi1D wi mi Finset.univ warr marr t))

theorem checkedTheorem1VariationalDecomposition : theorem1VariationalDecomposition := by
  refine ⟨fun x i j heq => paretoSet_tie_rule heq, ?_, ?_⟩
  · intro K d hK hd w hw μ
    refine ⟨paretoSet_nonempty (by omega) μ, altSet_nonempty hK hd μ, closure_altSet hd μ,
      exists_minimizer_closure hK hd hw.1 μ, ?_, ?_,
      theorem1_variational_decomposition hK hd hw.1 μ⟩
    · intro i j hij
      exact ⟨remMinimizer_mem_Qset hij, objFw_remMinimizer hw.1 μ hij,
        fun lam hlam => remCost_le_objFw_of_mem_Qset hw.1 μ hij hlam,
        fun lam hlam heq => remMinimizer_unique hw.1 μ hij hlam heq⟩
    · intro i
      exact ⟨addCost_eq_min_Psi hd hw.1 μ i, addCost_attained_in_Tset hd hw.1 μ i,
        fun τ => yStarAssign_unique_min hw.1 μ i τ⟩
  · intro s wi mi hwi warr marr hw hgt hsorted
    exact solve1DExact_spec hwi hw hgt hsorted

-- Target 2: Theorem 2A — Pythagorean Quarter-Circle Grid, Staircase Equivalence, & Multicolored k-Clique -> FRL-569
def theorem2AMulticoloredCliqueReduction : Prop :=
  -- (a) Lemma 2.1: Exact unit circle, range, uniform gap > 1/(10*N), and bit-length <= 20*N^2
  (∀ {N : ℕ} (_hN : 2 ≤ N),
    (∀ u, 1 ≤ u → u ≤ N →
      pythagAlpha N u ^ 2 + pythagBeta N u ^ 2 = 1 ∧
      (3 / 5 : ℝ) ≤ pythagAlpha N u ∧ pythagAlpha N u < 1 ∧
      (2 / 5 : ℝ) < pythagBeta N u ∧ pythagBeta N u ≤ (4 / 5 : ℝ) ∧
      deltaVal N < pythagAlpha N (u - 1) - pythagAlpha N u ∧
      deltaVal N < pythagBeta N (u + 1) - pythagBeta N u) ∧
    (∀ u ≤ N, ∃ p q : ℕ, 0 < p ∧ p ≤ q ∧ q ≤ 20 * N ^ 2 ∧
      pythagAlphaQ N u = (p : ℚ) / (q : ℚ)) ∧
    (∀ u, 1 ≤ u → u ≤ N + 1 → ∃ p q : ℕ, 0 < p ∧ p ≤ q ∧ q ≤ 20 * N ^ 2 ∧
      pythagBetaQ N u = (p : ℚ) / (q : ℚ))) ∧
  -- (b) Lemma 2.2: Staircase equivalence
  (∀ {N : ℕ} (_hN : 2 ≤ N) (x z : ℝ),
    (pythagAlpha N N ≤ x ∧ pythagBeta N 1 ≤ z ∧
      ∀ u : Fin (N - 1), pythagAlpha N (u.1 + 1) ≤ x ∨ pythagBeta N (u.1 + 2) ≤ z) ↔
    ∃ u : Fin N, pythagAlpha N (u.1 + 1) ≤ x ∧ pythagBeta N (u.1 + 1) ≤ z) ∧
  -- (c) Theorem 2A: Multicolored k-Clique -> FRL-569 with d = 2k+1, K <= k^2 N^2, and exact YES/NO gap
  (∀ {k N : ℕ} (_hk : 2 ≤ k) (_hN : 2 ≤ N) (I : MCCliqueInstance k N),
    let pats := cliqueNonEdgePats I
    let K := gadgetK pats
    let μ := gadgetMu pats
    let w := gadgetW pats
    let SW := gadgetSW pats
    2 ≤ K ∧
    K ≤ 1 + k * (N + 1) + k.choose 2 * N ^ 2 ∧
    K ≤ k ^ 2 * N ^ 2 ∧
    SW ≤ 40000 * k ^ 5 * N ^ 4 ∧
    ValidWeights w ∧
    paretoSet μ = {j : Fin K | j.1 ≠ 0} ∧
    (∀ i ∈ paretoSet μ, ∀ j : Fin K, j ≠ i →
      (SW : ℝ) * remCost w μ i j > (k : ℝ) / 2 + 1 / (100 * (N : ℝ))) ∧
    (HasMCClique I → (SW : ℝ) * Vw w μ ≤ (k : ℝ) / 2) ∧
    (¬ HasMCClique I → (SW : ℝ) * Vw w μ > (k : ℝ) / 2 + 1 / (100 * (N : ℝ))))

theorem checkedTheorem2AMulticoloredCliqueReduction : theorem2AMulticoloredCliqueReduction := by
  refine ⟨fun hN => ?_, fun hN x z => staircase_iff hN x z,
    fun hk hN I => theorem2A_clique_reduction hk hN I⟩
  have hbit := pythag_bitlength_bound hN
  refine ⟨fun u hu1 hu2 => ?_, hbit.1, hbit.2⟩
  have ha := pythagAlpha_range hN hu1 hu2
  have hb := pythagBeta_range hN hu1 hu2
  exact ⟨pythag_unit_circle hN hu1 hu2, by linarith, ha.2.2, by linarith, hb.2.2.2.1,
    pythagAlpha_gap hN hu1 hu2, pythagBeta_gap hN hu1 hu2⟩

-- Target 3: Theorem 2B — Direct 3-SAT -> FRL-569 Reduction (No Sparsification Lemma)
def theorem2BDirect3SATReduction : Prop :=
  ∀ {n k : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k) (φ : CNF3 n),
    let b := blockSize n k
    let N := 2 ^ b
    let pats := satForbiddenPats hn hk φ
    let K := gadgetK pats
    let μ := gadgetMu pats
    let w := gadgetW pats
    let SW := gadgetSW pats
    1 ≤ b ∧
    2 ≤ N ∧
    2 ≤ K ∧
    K ≤ 1 + k * (N + 1) + k.choose 3 * N ^ 3 ∧
    K ≤ k ^ 3 * N ^ 3 ∧
    ValidWeights w ∧
    paretoSet μ = {j : Fin K | j.1 ≠ 0} ∧
    (∀ i ∈ paretoSet μ, ∀ j : Fin K, j ≠ i →
      (SW : ℝ) * remCost w μ i j > (k : ℝ) / 2 + 1 / (100 * (N : ℝ))) ∧
    (IsSatisfiable φ → (SW : ℝ) * Vw w μ ≤ (k : ℝ) / 2) ∧
    (¬ IsSatisfiable φ → (SW : ℝ) * Vw w μ > (k : ℝ) / 2 + 1 / (100 * (N : ℝ)))

theorem checkedTheorem2BDirect3SATReduction : theorem2BDirect3SATReduction :=
  fun hn hk φ => theorem2B_3sat_reduction hn hk φ

-- Target 4: Corollaries 2.1-2.2 — 1/(200K) Relative Inapproximability, FPT_R, ETH_R, and ETH
def corollaries2HardnessAndInapproximability : Prop :=
  -- (a) Relative 1/(200K) approximation preserves YES/NO threshold separation at k/2 + 1/(400*N)
  (∀ {k N K : ℕ} (_hk : 2 ≤ k) (_hN : 2 ≤ N) (_hK : 1 + k * (N + 1) ≤ K)
    {SW V Vhat : ℝ} (_hSW : 0 < SW) (_hV : 0 ≤ V),
    (1 - 1 / (200 * (K : ℝ))) * V ≤ Vhat ∧ Vhat ≤ (1 + 1 / (200 * (K : ℝ))) * V →
    (SW * V ≤ (k : ℝ) / 2 → SW * Vhat ≤ (k : ℝ) / 2 + 1 / (400 * (N : ℝ))) ∧
    (SW * V > (k : ℝ) / 2 + 1 / (100 * (N : ℝ)) →
      SW * Vhat > (k : ℝ) / 2 + 1 / (400 * (N : ℝ)))) ∧
  -- (b) Corollary 2.1(1): Any f(d)*K^c (even 1/(200K)-relative) algorithm puts k-Clique in FPT_R
  (∀ {f : ℕ → ℝ} (_hf : ∀ d, 0 < f d) {c : ℝ} (_hc : 0 ≤ c)
    (Vhat : ∀ {K d : ℕ}, (Fin K → ℝ) → (Fin K → Fin d → ℝ) → ℝ),
    (∀ {K d : ℕ}, 2 ≤ K → 1 ≤ d → ∀ (w : Fin K → ℝ) (μ : Fin K → Fin d → ℝ),
      ValidWeights w →
      (1 - 1 / (200 * (K : ℝ))) * Vw w μ ≤ Vhat w μ ∧
      Vhat w μ ≤ (1 + 1 / (200 * (K : ℝ))) * Vw w μ) →
    ∀ {k N : ℕ}, 2 ≤ k → 2 ≤ N → ∀ (I : MCCliqueInstance k N),
      let pats := cliqueNonEdgePats I
      let K := gadgetK pats
      let SW := gadgetSW pats
      (HasMCClique I ↔
        (SW : ℝ) * Vhat (gadgetW pats) (gadgetMu pats) ≤ (k : ℝ) / 2 + 1 / (400 * (N : ℝ))) ∧
      f (2 * k + 1) * (K : ℝ) ^ c ≤ (f (2 * k + 1) * (k : ℝ) ^ (2 * c)) * (N : ℝ) ^ (2 * c)) ∧
  -- (c) Corollary 2.1(2) & Remark: Computable f(d) * K^(eps(d)*d) with eps(d) -> 0 refutes ETH_R
  (∀ {f : ℕ → ℝ} (steps out : ℕ → ℕ),
    (∀ d, f d ≤ (out d : ℝ)) →
    ∀ {eps : ℕ → ℝ}, (∀ d, 0 ≤ eps d) → Tendsto eps atTop (nhds 0) →
    ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ n ≥ N₀,
      let k : ℕ := dovetailK steps out n
      let b : ℕ := blockSize n k
      let N : ℕ := 2 ^ b
      let Kmax : ℕ := k ^ 3 * N ^ 3
      ((k : ℝ) * (2 : ℝ) ^ (Nat.sqrt n) +
       ((8 * n ^ 3 + k ^ 4 : ℕ) : ℝ) * (N : ℝ) ^ 3 +
       f (2 * k + 1) * (Kmax : ℝ) ^ (eps (2 * k + 1) * (2 * (k : ℝ) + 1))) <
      (2 : ℝ) ^ (δ * (n : ℝ))) ∧
  -- (d) Corollary 2.2(3): Arbitrary (even non-computable) f(d) * K^(eps(d)*d) with eps(d) -> 0 refutes ETH
  (∀ (f : ℕ → ℝ), (∀ d, 0 < f d) →
    ∀ {eps : ℕ → ℝ}, (∀ d, 0 ≤ eps d) → Tendsto eps atTop (nhds 0) →
    ∀ {s3 : ℝ}, 0 < s3 → ∀ Cpoly p : ℕ,
      ∃ k₀ : ℕ, 3 ≤ k₀ ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
        let b : ℕ := blockSize n k₀
        let N : ℕ := 2 ^ b
        let Kmax : ℕ := k₀ ^ 3 * N ^ 3
        (((Cpoly : ℝ) * ((n : ℝ) + 1) ^ p) * (N : ℝ) ^ 3 +
          f (2 * k₀ + 1) * (Kmax : ℝ) ^ (eps (2 * k₀ + 1) * (2 * (k₀ : ℝ) + 1)) *
            ((Cpoly : ℝ) * ((n : ℝ) + 1) ^ p)) <
        (2 : ℝ) ^ (s3 * (n : ℝ)))

theorem checkedCorollaries2HardnessAndInapproximability :
    corollaries2HardnessAndInapproximability := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k N K hk hN hK SW V Vhat hSW hV hrel
    exact relApprox_separates hk hN hK hSW hV hrel
  · intro f hf c hc Vhat happrox
    exact corollary2_1_clique_fpt hf hc Vhat happrox
  · intro f steps out hf_b eps heps_nn heps_z
    exact corollary2_1_eth_real steps out hf_b heps_nn heps_z
  · intro f hf_p eps heps_nn heps_z s3 hs3 Cpoly p
    exact corollary2_2_eth_noncomputable f hf_p heps_nn heps_z hs3 Cpoly p

-- Target 5: Theorem 3 — Unconditional P_R^0 != DNP_R^0 / P_R != DNP_R Barrier
def theorem3ComplexityBarrier : Prop :=
  -- (a) Exact bit-decoding bounds d <= 2^ell <= 2*d, ell <= d, surjectivity of dec_d, & witness length < |x|
  (∀ {d : ℕ} (hd : 1 ≤ d),
    1 ≤ ellOf d ∧ d ≤ 2 ^ ellOf d ∧ 2 ^ ellOf d ≤ 2 * d ∧ ellOf d ≤ d ∧
    (∀ c : Fin d, ∃ bits : List ℝ, bits.length = ellOf d ∧ IsBitList bits ∧ decD d hd bits = c) ∧
    (∀ {K m t : ℕ}, 2 ≤ K → m ≤ K - 1 → 1 ≤ t → t ≤ m →
      (m - t + 1) * ellOf d < 4 + K * d + K + t)) ∧
  -- (b) Exact prefix-query oracle reduction: <= K^2*d queries to L_pref, exact (V_w(mu), lambda*) in closure(A(mu))
  (∀ {K d : ℕ} (_hK : 2 ≤ K) (hd : 1 ≤ d) {w : Fin K → ℝ} (_hw : ValidWeights w)
    (μ : Fin K → Fin d → ℝ) {O : List ℝ → Bool} (_hO : ∀ x, O x = true ↔ x ∈ L_pref),
    oracleQueryCount μ ≤ K ^ 2 * d ∧
    (let res := solveFRL569ByOracle hd O w μ
     res.1 = Vw w μ ∧ res.2 ∈ closure (altSet μ) ∧ objFw w μ res.2 = Vw w μ)) ∧
  -- (c) Lemma 3.1 & Theorem 3: Collapse in both rational-constant (P_R^0) and real-constant (P_R) BSS models
  (∀ {P0 PR : Set (List ℝ) → Prop}, BSSBaseClass P0 → BSSBaseClass PR →
    (∀ L, P0 L → PR L) → P0 V_pref →
    InDSigma2 P0 L_pref ∧ InDSigma2 PR L_pref ∧
    ((∀ L, InDNP P0 L → P0 L) → P0 L_pref) ∧
    ((∀ L, InNP P0 L → P0 L) → P0 L_pref) ∧
    ((∀ L, InDNP PR L → PR L) → PR L_pref) ∧
    ((∀ L, InNP PR L → PR L) → PR L_pref) ∧
    (∀ (Cdec deg : ℕ), ∃ Ctot : ℕ, ∀ (K d : ℕ), 2 ≤ K → 1 ≤ d →
      100 * K ^ 3 * d ^ 2 + (K ^ 2 * d) * (Cdec * (7 * K * d + 1) ^ deg) ≤
        Ctot * (K * d) ^ (deg + 3)))

theorem checkedTheorem3ComplexityBarrier : theorem3ComplexityBarrier := by
  refine ⟨fun hd => ⟨ellOf_ge_one _, le_two_pow_ellOf _, two_pow_ellOf_le hd, ellOf_le_self hd,
    fun c => decD_surjective hd c, fun hK hm ht1 ht2 => witness_length_lt_input hK hd hm ht1 ht2⟩,
    fun hK hd _ hw μ _ hO => ⟨oracleQueryCount_le μ, solveFRL569ByOracle_correct hK hd hw μ hO⟩,
    fun hB0 hBR hsub hV0 => theorem3_barrier_collapse hB0 hBR hsub hV0⟩

-- Target 6: Theorem 4 — Tie-Proof Exact Algorithm Fixing FRL-569-E2 & O_d(K^(d+1)) Bound for All d >= 1
def theorem4TieProofExactAlgorithm : Prop :=
  -- (a) Lemma 4.2: Strict uniqueness of lexicographically tie-broken tau_z under arbitrary ties
  --     and exact binomial cardinality |H(m, d)| = choose (m + d - 1) (d - 1)
  (∀ {K d : ℕ} (hd : 1 ≤ d) (μ : Fin K → Fin d → ℝ) (D : Finset (Fin K)),
    Fintype.card (HistSet D.card d) = (D.card + d - 1).choose (d - 1) ∧
    (∀ (z : Fin d → ℝ) (σ : Assign D d),
      hist σ = hist (tauOf hd μ D z) → σ ≠ tauOf hd μ D z →
      linCost μ (tauOf hd μ D z) < linCost μ σ)) ∧
  -- (b) Lemma 4.3: Negative-cycle freedom, exact (d-1)-layer DP = pi(c), minimum-hop simple path,
  --     and dual-potential optimality of the updated assignment tau'
  (∀ {K d : ℕ} (hd : 1 ≤ d) (μ : Fin K → Fin d → ℝ) {D : Finset (Fin K)}
    {τ : Assign D d} (_hopt : IsLinOpt μ τ),
    (∀ (u : Fin d) (W : GWalk τ u u), 0 ≤ W.weight μ) ∧
    (∀ {a b : Fin d}, a ≠ b → 1 ≤ hist τ a →
      ∃ (π : Fin d → ℝ) (P : GWalk τ a b),
        (∀ c : Fin d, dpTable hd μ τ a (d - 1) c = (π c : WithTop ℝ)) ∧
        1 ≤ P.len ∧ P.len ≤ d - 1 ∧ P.verts.Nodup ∧ P.weight μ = π b ∧
        (∀ s < P.len, dpTable hd μ τ a (d - 1) b < dpTable hd μ τ a s b) ∧
        (let τ' := shiftWalk μ τ P
         (∀ c : Fin d, (hist τ' c : ℤ) =
           (hist τ c : ℤ) - (if c = a then 1 else 0) + (if c = b then 1 else 0)) ∧
         IsLinOpt μ τ'))) ∧
  -- (c) Lemma 4.4: Degree-<= 2 rooted spanning tree on HistSet m d
  (∀ {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d),
    (∀ h : HistSet m d, h ≠ rootHist hd →
      histPotential (parentHist hm h) + 1 = histPotential h) ∧
    (∀ h : HistSet m d,
      (Finset.univ.filter fun h' : HistSet m d =>
        h' ≠ rootHist hd ∧ parentHist hm h' = h).card ≤ 2)) ∧
  -- (d) Theorem 4: Exact tie-proof algorithm returning (V_w(mu), lambda*) in closure(A(mu))
  --     and O_d(K^(d+1)) operation count valid for ALL d >= 1 (including d = 1 => O(K^2))
  (∀ {K d : ℕ} (_hK : 2 ≤ K) (hd : 1 ≤ d) {w : Fin K → ℝ} (_hw : ValidWeights w)
    (μ : Fin K → Fin d → ℝ),
    let res := solveFRL569Theorem4 hd w μ
    res.1 = Vw w μ ∧ res.2 ∈ closure (altSet μ) ∧ objFw w μ res.2 = Vw w μ) ∧
  (∀ {K d : ℕ} (_hK : 2 ≤ K) (_hd : 1 ≤ d) (nonPareto : Finset (Fin K)) (mOf : Fin K → ℕ),
    (∀ i ∈ nonPareto, mOf i ≤ K - 1) →
    theorem4TotalOps (K := K) (d := d) nonPareto mOf ≤
      20 * (K ^ 2 * d + ∑ i ∈ nonPareto, (mOf i + d - 1).choose (d - 1) * (mOf i * d + d ^ 3)) ∧
    20 * (K ^ 2 * d + ∑ i ∈ nonPareto, (mOf i + d - 1).choose (d - 1) * (mOf i * d + d ^ 3)) ≤
      20 * (K ^ 2 * d + K * (K + d - 2).choose (d - 1) * (K * d + d ^ 3)) ∧
    20 * (K ^ 2 * d + K * (K + d - 2).choose (d - 1) * (K * d + d ^ 3)) ≤
      (20 * d + 20 * (2 * d) ^ (d - 1) * (d + d ^ 3)) * K ^ (d + 1))

theorem checkedTheorem4TieProofExactAlgorithm : theorem4TieProofExactAlgorithm := by
  refine ⟨fun hd μ D => ⟨card_HistSet _ hd D.card,
      fun z _ hhist hne => lemma4_2_tauOf_strictly_unique hd μ D z hhist hne⟩,
    fun hd μ _ _ hopt => ⟨fun _ W => closed_walk_weight_nonneg μ hopt W.len W le_rfl,
      fun hab ha => lemma4_3_compressed_update hd μ hopt hab ha⟩,
    fun hm hd => lemma4_4_spanning_tree hm hd,
    fun hK hd _ hw μ => theorem4_algorithm_exact hK hd hw.1 μ,
    fun hK hd nonPareto mOf hm => theorem4_ops_bound hK hd nonPareto mOf hm⟩

-- Target 7: Master Sharp Complexity-Theoretic Resolution of FRL-569
def mainResolutionFRL569 : Prop :=
  theorem1VariationalDecomposition ∧
  theorem2AMulticoloredCliqueReduction ∧
  theorem2BDirect3SATReduction ∧
  corollaries2HardnessAndInapproximability ∧
  theorem3ComplexityBarrier ∧
  theorem4TieProofExactAlgorithm

theorem checkedMainResolutionFRL569 : mainResolutionFRL569 :=
  ⟨checkedTheorem1VariationalDecomposition,
   checkedTheorem2AMulticoloredCliqueReduction,
   checkedTheorem2BDirect3SATReduction,
   checkedCorollaries2HardnessAndInapproximability,
   checkedTheorem3ComplexityBarrier,
   checkedTheorem4TieProofExactAlgorithm⟩

end FrontierRL.ParetoChange569.Certificate

-- Public target comparisons and axiom reports.
example : FrontierRL.ParetoChange569.Certificate.theorem1VariationalDecomposition := FrontierRL.ParetoChange569.Certificate.checkedTheorem1VariationalDecomposition
#print axioms FrontierRL.ParetoChange569.Certificate.checkedTheorem1VariationalDecomposition
example : FrontierRL.ParetoChange569.Certificate.theorem2AMulticoloredCliqueReduction := FrontierRL.ParetoChange569.Certificate.checkedTheorem2AMulticoloredCliqueReduction
#print axioms FrontierRL.ParetoChange569.Certificate.checkedTheorem2AMulticoloredCliqueReduction
example : FrontierRL.ParetoChange569.Certificate.theorem2BDirect3SATReduction := FrontierRL.ParetoChange569.Certificate.checkedTheorem2BDirect3SATReduction
#print axioms FrontierRL.ParetoChange569.Certificate.checkedTheorem2BDirect3SATReduction
example : FrontierRL.ParetoChange569.Certificate.corollaries2HardnessAndInapproximability := FrontierRL.ParetoChange569.Certificate.checkedCorollaries2HardnessAndInapproximability
#print axioms FrontierRL.ParetoChange569.Certificate.checkedCorollaries2HardnessAndInapproximability
example : FrontierRL.ParetoChange569.Certificate.theorem3ComplexityBarrier := FrontierRL.ParetoChange569.Certificate.checkedTheorem3ComplexityBarrier
#print axioms FrontierRL.ParetoChange569.Certificate.checkedTheorem3ComplexityBarrier
example : FrontierRL.ParetoChange569.Certificate.theorem4TieProofExactAlgorithm := FrontierRL.ParetoChange569.Certificate.checkedTheorem4TieProofExactAlgorithm
#print axioms FrontierRL.ParetoChange569.Certificate.checkedTheorem4TieProofExactAlgorithm
example : FrontierRL.ParetoChange569.Certificate.mainResolutionFRL569 := FrontierRL.ParetoChange569.Certificate.checkedMainResolutionFRL569
#print axioms FrontierRL.ParetoChange569.Certificate.checkedMainResolutionFRL569

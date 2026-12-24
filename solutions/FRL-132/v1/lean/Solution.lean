import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.MeasureTheory.Function.AEMeasurableSequence
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Kernel.Basic
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Disintegration.Density
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.ProperSpace.Real

set_option autoImplicit false

-- Resolution of FRL-132: Constant Payoff Property in Regular Zero-Sum Repeated Games
-- (Sorin, Venel, Vigeral 2009/2010 Conjecture 5.4)
-- Formalizes Lemmas 1-3, Lemma 4 (Method B / R-Op), Lemma 5 (Method A / R-Stoc),
-- Theorem 1, Corollary 1, and Proposition 7 (perfect-recall behavioral realization).

namespace FrontierRL.SteadyPayoff132

section ConvexGeometry

open scoped BigOperators
open Finset Set Metric

-- Section 1: Finite-dimensional convex geometry in (Fin K -> Real)

def l1Norm {K : ℕ} (u : Fin K → ℝ) : ℝ :=
  ∑ j : Fin K, |u j|

def dotProd {K : ℕ} (u x : Fin K → ℝ) : ℝ :=
  ∑ j : Fin K, u j * x j

def sqDist {K : ℕ} (a b : Fin K → ℝ) : ℝ :=
  ∑ j : Fin K, (b j - a j) ^ 2

lemma l1Norm_nonneg {K : ℕ} (u : Fin K → ℝ) : 0 ≤ l1Norm u :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

lemma l1Norm_eq_zero_iff {K : ℕ} (u : Fin K → ℝ) : l1Norm u = 0 ↔ u = 0 := by
  constructor
  · intro h
    ext j
    have h0 : ∀ i ∈ (Finset.univ : Finset (Fin K)), |u i| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (u i))).mp h
    exact abs_eq_zero.mp (h0 j (Finset.mem_univ j))
  · intro h
    subst h
    simp [l1Norm]

lemma l1Norm_pos_of_ne_zero {K : ℕ} {u : Fin K → ℝ} (hu : u ≠ 0) : 0 < l1Norm u :=
  lt_of_le_of_ne (l1Norm_nonneg u) (Ne.symm (mt (l1Norm_eq_zero_iff u).mp hu))

lemma l1Norm_smul {K : ℕ} (c : ℝ) (u : Fin K → ℝ) : l1Norm (c • u) = |c| * l1Norm u := by
  simp only [l1Norm, Pi.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]

lemma dotProd_smul_left {K : ℕ} (c : ℝ) (u x : Fin K → ℝ) :
    dotProd (c • u) x = c * dotProd u x := by
  simp only [dotProd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

lemma dotProd_sub_right {K : ℕ} (u x y : Fin K → ℝ) :
    dotProd u (x - y) = dotProd u x - dotProd u y := by
  simp only [dotProd, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma dotProd_add_right {K : ℕ} (u x y : Fin K → ℝ) :
    dotProd u (x + y) = dotProd u x + dotProd u y := by
  simp only [dotProd, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma dotProd_self_eq_sqDist_zero {K : ℕ} (w : Fin K → ℝ) :
    dotProd w w = ∑ j : Fin K, (w j) ^ 2 := by
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

lemma sqDist_nonneg {K : ℕ} (a b : Fin K → ℝ) : 0 ≤ sqDist a b :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma sqDist_pos_of_ne {K : ℕ} {a b : Fin K → ℝ} (hab : a ≠ b) : 0 < sqDist a b := by
  refine lt_of_le_of_ne (sqDist_nonneg a b) (Ne.symm ?_)
  intro h
  apply hab
  ext j
  have h0 : ∀ i ∈ (Finset.univ : Finset (Fin K)), (b i - a i) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp h
  have hj : b j - a j = 0 := sq_eq_zero_iff.mp (h0 j (Finset.mem_univ j))
  linarith

lemma continuous_sqDist {K : ℕ} :
    Continuous (fun p : (Fin K → ℝ) × (Fin K → ℝ) => sqDist p.1 p.2) := by
  unfold sqDist
  refine continuous_finset_sum _ (fun j _ => ?_)
  exact ((continuous_apply j).comp continuous_snd |>.sub
    ((continuous_apply j).comp continuous_fst)).pow 2

lemma continuous_dotProd {K : ℕ} (u : Fin K → ℝ) :
    Continuous (fun x : Fin K → ℝ => dotProd u x) := by
  unfold dotProd
  refine continuous_finset_sum _ (fun j _ => ?_)
  exact continuous_const.mul (continuous_apply j)

private lemma convex_closedBall_fin {K : ℕ} (x0 : Fin K → ℝ) (r : ℝ) :
    Convex ℝ (Metric.closedBall x0 r) := by
  intro x hx y hy a b ha hb hab
  rw [Metric.mem_closedBall, dist_eq_norm] at hx hy ⊢
  have hrew : (a • x + b • y) - x0 = a • (x - x0) + b • (y - x0) := by
    ext j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    calc a * x j + b * y j - x0 j
        = a * x j + b * y j - (a + b) * x0 j := by rw [hab, one_mul]
      _ = a * (x j - x0 j) + b * (y j - x0 j) := by ring
  rw [hrew]
  calc ‖a • (x - x0) + b • (y - x0)‖
      ≤ ‖a • (x - x0)‖ + ‖b • (y - x0)‖ := norm_add_le _ _
    _ = a * ‖x - x0‖ + b * ‖y - x0‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * r + b * r := by gcongr
    _ = (a + b) * r := by ring
    _ = r := by rw [hab, one_mul]

private lemma nonpos_of_quad_le {c d : ℝ} (hd : 0 ≤ d)
    (h : ∀ θ : ℝ, 0 < θ → θ ≤ 1 → 0 ≤ -2 * θ * c + θ ^ 2 * d) : c ≤ 0 := by
  by_contra hc
  push_neg at hc
  by_cases hd0 : d = 0
  · have h1 := h 1 zero_lt_one le_rfl
    rw [hd0] at h1
    linarith
  · have hdpos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
    set θ := min 1 (c / d)
    have hθpos : 0 < θ := lt_min zero_lt_one (div_pos hc hdpos)
    have hθle1 : θ ≤ 1 := min_le_left _ _
    have hθle : θ ≤ c / d := min_le_right _ _
    have h1 := h θ hθpos hθle1
    have h2 : θ * d ≤ c := (le_div_iff₀ hdpos).mp hθle
    nlinarith

private lemma sqDist_left_seg {K : ℕ} (a0 b0 a : Fin K → ℝ) (θ : ℝ) :
    sqDist ((1 - θ) • a0 + θ • a) b0 - sqDist a0 b0 =
      -2 * θ * dotProd (b0 - a0) (a - a0) + θ ^ 2 * sqDist a0 a := by
  unfold sqDist dotProd
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

private lemma sqDist_right_seg {K : ℕ} (a0 b0 b : Fin K → ℝ) (θ : ℝ) :
    sqDist a0 ((1 - θ) • b0 + θ • b) - sqDist a0 b0 =
      -2 * θ * dotProd (b0 - a0) (b0 - b) + θ ^ 2 * sqDist b0 b := by
  unfold sqDist dotProd
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

-- Lemma 1: Strict Separating Hyperplane Theorem in R^K
theorem strict_separating_hyperplane {K : ℕ}
    {P Q : Set (Fin K → ℝ)}
    (hPne : P.Nonempty) (hQne : Q.Nonempty)
    (hdisj : Disjoint P Q)
    (hPcomp : IsCompact P) (hQcomp : IsCompact Q)
    (hPconv : Convex ℝ P) (hQconv : Convex ℝ Q) :
    ∃ u : Fin K → ℝ, l1Norm u = 1 ∧
      sSup ((fun a => dotProd u a) '' P) < sInf ((fun b => dotProd u b) '' Q) := by
  have hPQcomp : IsCompact (P ×ˢ Q) := hPcomp.prod hQcomp
  have hPQne : (P ×ˢ Q).Nonempty := hPne.prod hQne
  obtain ⟨⟨a0, b0⟩, hmem0, hmin⟩ :=
    hPQcomp.exists_isMinOn hPQne continuous_sqDist.continuousOn
  have ha0 : a0 ∈ P := hmem0.1
  have hb0 : b0 ∈ Q := hmem0.2
  have hne : a0 ≠ b0 := fun heq => Set.disjoint_left.mp hdisj ha0 (heq ▸ hb0)
  let w : Fin K → ℝ := b0 - a0
  have hw_ne : w ≠ 0 := sub_ne_zero.mpr hne.symm
  have hw_sq_pos : 0 < dotProd w w := by
    rw [dotProd_self_eq_sqDist_zero]
    exact sqDist_pos_of_ne hne
  have hP_le : ∀ a ∈ P, dotProd w a ≤ dotProd w a0 := by
    intro a ha
    have hq : ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
        0 ≤ -2 * θ * dotProd w (a - a0) + θ ^ 2 * sqDist a0 a := by
      intro θ hθ0 hθ1
      have hseg : (1 - θ) • a0 + θ • a ∈ P :=
        hPconv ha0 ha (by linarith) (le_of_lt hθ0) (by ring)
      have hm : sqDist a0 b0 ≤ sqDist ((1 - θ) • a0 + θ • a) b0 :=
        hmin (Set.mk_mem_prod hseg hb0)
      have hexp := sqDist_left_seg a0 b0 a θ
      linarith
    have hle := nonpos_of_quad_le (sqDist_nonneg a0 a) hq
    rw [dotProd_sub_right] at hle
    linarith
  have hQ_ge : ∀ b ∈ Q, dotProd w b0 ≤ dotProd w b := by
    intro b hb
    have hq : ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
        0 ≤ -2 * θ * dotProd w (b0 - b) + θ ^ 2 * sqDist b0 b := by
      intro θ hθ0 hθ1
      have hseg : (1 - θ) • b0 + θ • b ∈ Q :=
        hQconv hb0 hb (by linarith) (le_of_lt hθ0) (by ring)
      have hm : sqDist a0 b0 ≤ sqDist a0 ((1 - θ) • b0 + θ • b) :=
        hmin (Set.mk_mem_prod ha0 hseg)
      have hexp := sqDist_right_seg a0 b0 b θ
      linarith
    have hle := nonpos_of_quad_le (sqDist_nonneg b0 b) hq
    rw [dotProd_sub_right] at hle
    linarith
  have hw1_pos : 0 < l1Norm w := l1Norm_pos_of_ne_zero hw_ne
  let u : Fin K → ℝ := (l1Norm w)⁻¹ • w
  refine ⟨u, ?_, ?_⟩
  · show l1Norm ((l1Norm w)⁻¹ • w) = 1
    rw [l1Norm_smul, abs_of_pos (inv_pos.mpr hw1_pos), inv_mul_cancel₀ (ne_of_gt hw1_pos)]
  · have hsup : sSup ((fun a => dotProd u a) '' P) ≤ dotProd u a0 := by
      refine csSup_le (hPne.image _) ?_
      rintro _ ⟨a, ha, rfl⟩
      simp only [u, dotProd_smul_left]
      exact mul_le_mul_of_nonneg_left (hP_le a ha) (le_of_lt (inv_pos.mpr hw1_pos))
    have hinf : dotProd u b0 ≤ sInf ((fun b => dotProd u b) '' Q) := by
      refine le_csInf (hQne.image _) ?_
      rintro _ ⟨b, hb, rfl⟩
      simp only [u, dotProd_smul_left]
      exact mul_le_mul_of_nonneg_left (hQ_ge b hb) (le_of_lt (inv_pos.mpr hw1_pos))
    have hstrict : dotProd u a0 < dotProd u b0 := by
      have hdiff : dotProd u b0 - dotProd u a0 = (l1Norm w)⁻¹ * dotProd w w := by
        rw [← dotProd_sub_right, dotProd_smul_left]
      have hpos : 0 < dotProd u b0 - dotProd u a0 := by
        rw [hdiff]
        exact mul_pos (inv_pos.mpr hw1_pos) hw_sq_pos
      linarith
    linarith

-- Helper for Lemma 2: reduction step when m + 1 >= K + 2
private lemma caratheodory_reduce_succ {K m : ℕ} {E : Set (Fin K → ℝ)} {a : Fin K → ℝ}
    (hm : K + 1 ≤ m)
    (e : Fin (m + 1) → (Fin K → ℝ)) (lam : Fin (m + 1) → ℝ)
    (he : ∀ i, e i ∈ E) (hlam_pos : ∀ i, 0 < lam i)
    (hlam_sum : ∑ i : Fin (m + 1), lam i = 1)
    (ha : ∑ i : Fin (m + 1), lam i • e i = a) :
    ∃ (m' : ℕ), m' < m + 1 ∧ 1 ≤ m' ∧
      ∃ (e' : Fin m' → (Fin K → ℝ)) (lam' : Fin m' → ℝ),
        (∀ i, e' i ∈ E) ∧ (∀ i, 0 < lam' i) ∧
        (∑ i : Fin m', lam' i = 1) ∧ (∑ i : Fin m', lam' i • e' i = a) := by
  let v : Fin m → (Fin K → ℝ) := fun j => e j.succ - e 0
  have hnotind : ¬ LinearIndependent ℝ v := by
    intro hind
    have hcard : Fintype.card (Fin m) ≤ Module.finrank ℝ (Fin K → ℝ) := by
      rw [← finrank_span_eq_card hind]
      exact Submodule.finrank_le _
    simp only [Fintype.card_fin, Module.finrank_pi] at hcard
    omega
  rw [Fintype.linearIndependent_iff] at hnotind
  push_neg at hnotind
  obtain ⟨β, hβsum, j0, hj0⟩ := hnotind
  let α : Fin (m + 1) → ℝ := Fin.cons (-(∑ j : Fin m, β j)) β
  have hα_sum : ∑ i : Fin (m + 1), α i = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [α, Fin.cons_zero, Fin.cons_succ, neg_add_cancel]
  have hα_vec : ∑ i : Fin (m + 1), α i • e i = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [α, Fin.cons_zero, Fin.cons_succ]
    have hrew : (-(∑ j : Fin m, β j)) • e 0 + ∑ j : Fin m, β j • e j.succ =
        ∑ j : Fin m, β j • v j := by
      have h1 : ∑ j : Fin m, β j • v j =
          (∑ j : Fin m, β j • e j.succ) - (∑ j : Fin m, β j) • e 0 := by
        simp only [v, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
      rw [h1, neg_smul, add_comm, sub_eq_add_neg]
    rw [hrew, hβsum]
  have hα_ne : ∃ i : Fin (m + 1), α i ≠ 0 := ⟨j0.succ, by simpa [α] using hj0⟩
  have hpos_exists : ∃ i : Fin (m + 1), 0 < α i := by
    by_contra hnone
    push_neg at hnone
    obtain ⟨i1, hi1⟩ := hα_ne
    have hlt : α i1 < 0 := lt_of_le_of_ne (hnone i1) hi1
    have hsum_neg : ∑ i : Fin (m + 1), α i < ∑ _i : Fin (m + 1), (0 : ℝ) :=
      Finset.sum_lt_sum (fun i _ => hnone i) ⟨i1, Finset.mem_univ i1, hlt⟩
    simp only [Finset.sum_const_zero] at hsum_neg
    linarith
  let posSet : Finset (Fin (m + 1)) := Finset.univ.filter (fun i => 0 < α i)
  have hpos_ne : posSet.Nonempty := by
    obtain ⟨i, hi⟩ := hpos_exists
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨istar, histar_mem, histar_min⟩ :=
    posSet.exists_min_image (fun i => lam i / α i) hpos_ne
  have hαstar_pos : 0 < α istar := (Finset.mem_filter.mp histar_mem).2
  let tstar : ℝ := lam istar / α istar
  have htstar_pos : 0 < tstar := div_pos (hlam_pos istar) hαstar_pos
  let lam1 : Fin (m + 1) → ℝ := fun i => lam i - tstar * α i
  have hlam1_nonneg : ∀ i, 0 ≤ lam1 i := by
    intro i
    by_cases hαi : 0 < α i
    · have hi_mem : i ∈ posSet := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hαi⟩
      have hle : tstar ≤ lam i / α i := histar_min i hi_mem
      have hmul : tstar * α i ≤ lam i := (le_div_iff₀ hαi).mp hle
      dsimp only [lam1]
      linarith
    · push_neg at hαi
      have : tstar * α i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt htstar_pos) hαi
      have hli := hlam_pos i
      dsimp only [lam1]
      linarith
  have hlam1_star : lam1 istar = 0 := by
    dsimp only [lam1, tstar]
    rw [div_mul_cancel₀ _ (ne_of_gt hαstar_pos), sub_self]
  have hlam1_sum : ∑ i : Fin (m + 1), lam1 i = 1 := by
    simp only [lam1, Finset.sum_sub_distrib, ← Finset.mul_sum, hα_sum, mul_zero, sub_zero, hlam_sum]
  have hlam1_vec : ∑ i : Fin (m + 1), lam1 i • e i = a := by
    simp only [lam1, sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum,
      hα_vec, smul_zero, sub_zero, ha]
  let supp : Finset (Fin (m + 1)) := Finset.univ.filter (fun i => 0 < lam1 i)
  have histar_not_supp : istar ∉ supp := by
    simp [supp, hlam1_star]
  have hsupp_lt : supp.card < m + 1 := by
    have hss : supp ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_univ _, ?_⟩
      intro heq
      exact histar_not_supp (heq ▸ Finset.mem_univ istar)
    have hlt := Finset.card_lt_card hss
    simpa only [Finset.card_univ, Fintype.card_fin] using hlt
  have hsupp_sum : ∑ i ∈ supp, lam1 i = 1 := by
    rw [← hlam1_sum]
    refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)
    have hnot : ¬ (0 < lam1 i) := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    linarith [hlam1_nonneg i]
  have hsupp_pos : 1 ≤ supp.card := by
    by_contra h0
    have hcard0 : supp.card = 0 := by omega
    have hemp : supp = ∅ := Finset.card_eq_zero.mp hcard0
    rw [hemp, Finset.sum_empty] at hsupp_sum
    norm_num at hsupp_sum
  have hsupp_vec : ∑ i ∈ supp, lam1 i • e i = a := by
    rw [← hlam1_vec]
    refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)
    have hnot : ¬ (0 < lam1 i) := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    have hzero : lam1 i = 0 := le_antisymm (not_lt.mp hnot) (hlam1_nonneg i)
    rw [hzero, zero_smul]
  let equiv := supp.equivFin
  refine ⟨supp.card, hsupp_lt, hsupp_pos,
    fun j => e (equiv.symm j).1, fun j => lam1 (equiv.symm j).1, ?_, ?_, ?_, ?_⟩
  · intro j; exact he _
  · intro j; exact (Finset.mem_filter.mp (equiv.symm j).2).2
  · rw [← hsupp_sum, ← Finset.sum_attach supp lam1]
    exact Fintype.sum_equiv equiv.symm _ _ (fun _ => rfl)
  · rw [← hsupp_vec, ← Finset.sum_attach supp (fun i => lam1 i • e i)]
    exact Fintype.sum_equiv equiv.symm _ _ (fun _ => rfl)

-- Lemma 2: Caratheodory's Theorem in R^K
theorem caratheodory_fin_dim {K : ℕ} {E : Set (Fin K → ℝ)} {a : Fin K → ℝ}
    (ha : a ∈ convexHull ℝ E) :
    ∃ (d : ℕ), 1 ≤ d ∧ d ≤ K + 1 ∧
      ∃ (e : Fin d → (Fin K → ℝ)) (lam : Fin d → ℝ),
        (∀ i, e i ∈ E) ∧ (∀ i, 0 ≤ lam i) ∧
        (∑ i : Fin d, lam i = 1) ∧ (∑ i : Fin d, lam i • e i = a) := by
  rw [_root_.convexHull_eq] at ha
  obtain ⟨ι, t, w, z, hw0, hw1, hz, hcm⟩ := ha
  rw [Finset.centerMass_eq_of_sum_1 t z hw1] at hcm
  let supp : Finset ι := t.filter (fun i => 0 < w i)
  have hsupp_sum : ∑ i ∈ supp, w i = 1 := by
    rw [← hw1]
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun i hi hni => ?_)
    have hnot : ¬ (0 < w i) := fun h => hni (Finset.mem_filter.mpr ⟨hi, h⟩)
    linarith [hw0 i hi]
  have hsupp_vec : ∑ i ∈ supp, w i • z i = a := by
    rw [← hcm]
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun i hi hni => ?_)
    have hnot : ¬ (0 < w i) := fun h => hni (Finset.mem_filter.mpr ⟨hi, h⟩)
    have hzero : w i = 0 := le_antisymm (not_lt.mp hnot) (hw0 i hi)
    rw [hzero, zero_smul]
  have hsupp_pos : 1 ≤ supp.card := by
    by_contra h0
    have hcard0 : supp.card = 0 := by omega
    have hemp : supp = ∅ := Finset.card_eq_zero.mp hcard0
    rw [hemp, Finset.sum_empty] at hsupp_sum
    norm_num at hsupp_sum
  let P : ℕ → Prop := fun m =>
    1 ≤ m ∧ ∃ (e : Fin m → (Fin K → ℝ)) (lam : Fin m → ℝ),
      (∀ i, e i ∈ E) ∧ (∀ i, 0 < lam i) ∧
      (∑ i : Fin m, lam i = 1) ∧ (∑ i : Fin m, lam i • e i = a)
  have hex : ∃ m, P m := by
    let equiv := supp.equivFin
    refine ⟨supp.card, hsupp_pos,
      fun j => z (equiv.symm j).1, fun j => w (equiv.symm j).1, ?_, ?_, ?_, ?_⟩
    · intro j; exact hz _ (Finset.mem_filter.mp (equiv.symm j).2).1
    · intro j; exact (Finset.mem_filter.mp (equiv.symm j).2).2
    · rw [← hsupp_sum, ← Finset.sum_attach supp w]
      exact Fintype.sum_equiv equiv.symm _ _ (fun _ => rfl)
    · rw [← hsupp_vec, ← Finset.sum_attach supp (fun i => w i • z i)]
      exact Fintype.sum_equiv equiv.symm _ _ (fun _ => rfl)
  classical
  let d := Nat.find hex
  have hd : P d := Nat.find_spec hex
  obtain ⟨hd1, e, lam, he, hlam_pos, hlam_sum, ha_eq⟩ := hd
  have hd_le : d ≤ K + 1 := by
    by_contra hgt
    obtain ⟨m, hm_eq⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    have hm : K + 1 ≤ m := by omega
    have hPm : P (m + 1) := hm_eq ▸ ⟨hd1, e, lam, he, hlam_pos, hlam_sum, ha_eq⟩
    obtain ⟨_, e0, lam0, he0, hlam0, hsum0, ha0⟩ := hPm
    obtain ⟨m', hm'lt, hm'1, e', lam', he', hlam', hsum', ha'⟩ :=
      caratheodory_reduce_succ hm e0 lam0 he0 hlam0 hsum0 ha0
    exact Nat.find_min hex (by change m' < d; omega) ⟨hm'1, e', lam', he', hlam', hsum', ha'⟩
  exact ⟨d, hd1, hd_le, e, lam, he, fun i => le_of_lt (hlam_pos i), hlam_sum, ha_eq⟩

-- Lemma 3: Dual lInf / l1 Distance Criterion
theorem dual_lInf_l1_criterion {K : ℕ} {C η : ℝ}
    {E : Set (Fin K → ℝ)} {v : Fin K → ℝ}
    (_hC : 0 ≤ C) (hEne : E.Nonempty) (hEbdd : ∀ x ∈ E, ‖x‖ ≤ C) (hη : 0 < η)
    (hdual : ∀ u : Fin K → ℝ, l1Norm u = 1 → ∃ e ∈ E, -η ≤ dotProd u (e - v)) :
    ∃ a ∈ convexHull ℝ E, ‖a - v‖ < 2 * η := by
  have hconv_ne : (convexHull ℝ E).Nonempty := hEne.mono (subset_convexHull ℝ E)
  let Sdist : Set ℝ := (fun a => ‖a - v‖) '' convexHull ℝ E
  have hSne : Sdist.Nonempty := hconv_ne.image _
  have hSbdd : BddBelow Sdist := ⟨0, by rintro _ ⟨a, _, rfl⟩; exact norm_nonneg _⟩
  let D : ℝ := sInf Sdist
  have hD_le : D ≤ η := by
    by_contra hgt
    push_neg at hgt
    let η' : ℝ := (η + D) / 2
    have hη_lt : η < η' := by simp only [η']; linarith
    have hη'_lt : η' < D := by simp only [η']; linarith
    have hη'_pos : 0 < η' := by linarith
    let P : Set (Fin K → ℝ) := closure (convexHull ℝ E)
    let Q : Set (Fin K → ℝ) := Metric.closedBall v η'
    have hPne : P.Nonempty := hconv_ne.closure
    have hQne : Q.Nonempty := ⟨v, Metric.mem_closedBall_self (le_of_lt hη'_pos)⟩
    have hPconv : Convex ℝ P := (convex_convexHull ℝ E).closure
    have hQconv : Convex ℝ Q := convex_closedBall_fin v η'
    have hQcomp : IsCompact Q := isCompact_closedBall v η'
    have hE_ball : E ⊆ Metric.closedBall (0 : Fin K → ℝ) C := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hEbdd x hx
    have hP_ball : P ⊆ Metric.closedBall (0 : Fin K → ℝ) C :=
      closure_minimal (convexHull_min hE_ball (convex_closedBall_fin 0 C)) isClosed_closedBall
    have hPcomp : IsCompact P :=
      (isCompact_closedBall (0 : Fin K → ℝ) C).of_isClosed_subset isClosed_closure hP_ball
    have hdisj : Disjoint P Q := by
      rw [Set.disjoint_left]
      intro a haP haQ
      have ha_le : ‖a - v‖ ≤ η' := by
        simpa only [Q, Metric.mem_closedBall, dist_eq_norm] using haQ
      have hD_le_a : D ≤ ‖a - v‖ := by
        have hclosed : IsClosed {x : Fin K → ℝ | D ≤ ‖x - v‖} :=
          isClosed_le continuous_const (continuous_id.sub continuous_const).norm
        have hsub : convexHull ℝ E ⊆ {x : Fin K → ℝ | D ≤ ‖x - v‖} := by
          intro x hx
          exact csInf_le hSbdd ⟨x, hx, rfl⟩
        exact closure_minimal hsub hclosed haP
      linarith
    obtain ⟨u, hu1, hsep⟩ :=
      strict_separating_hyperplane hPne hQne hdisj hPcomp hQcomp hPconv hQconv
    let sgn : ℝ → ℝ := fun r => if 0 < r then 1 else if r < 0 then -1 else 0
    let bStar : Fin K → ℝ := fun j => v j - η' * sgn (u j)
    have hbStar_Q : bStar ∈ Q := by
      rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (le_of_lt hη'_pos)]
      intro j
      simp only [bStar, Pi.sub_apply, sub_sub_cancel_left, Real.norm_eq_abs, abs_neg, abs_mul,
        abs_of_pos hη'_pos]
      have hsgn_abs : |sgn (u j)| ≤ 1 := by
        dsimp only [sgn]
        split_ifs <;> norm_num
      nlinarith
    have hdot_bStar : dotProd u bStar = dotProd u v - η' := by
      have h1 : dotProd u bStar = dotProd u v - η' * l1Norm u := by
        simp only [dotProd, l1Norm, bStar, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl (fun j _ => ?_)
        dsimp only [sgn]
        split_ifs with h1 h2
        · rw [abs_of_pos h1]; ring
        · rw [abs_of_neg h2]; ring
        · have h0 : u j = 0 := by linarith
          rw [h0]; simp
      rw [h1, hu1, mul_one]
    obtain ⟨e, heE, he_ge⟩ := hdual u hu1
    have heP : e ∈ P := subset_closure (subset_convexHull ℝ E heE)
    have hP_bdd : BddAbove ((fun a => dotProd u a) '' P) :=
      (hPcomp.image (continuous_dotProd u)).bddAbove
    have hQ_bdd : BddBelow ((fun b => dotProd u b) '' Q) :=
      (hQcomp.image (continuous_dotProd u)).bddBelow
    have hle_sup : dotProd u e ≤ sSup ((fun a => dotProd u a) '' P) :=
      le_csSup hP_bdd ⟨e, heP, rfl⟩
    have hinf_le : sInf ((fun b => dotProd u b) '' Q) ≤ dotProd u bStar :=
      csInf_le hQ_bdd ⟨bStar, hbStar_Q, rfl⟩
    rw [dotProd_sub_right] at he_ge
    linarith
  have hlt : D < 2 * η := by linarith
  obtain ⟨r, ⟨a, ha_conv, rfl⟩, hr_lt⟩ := exists_lt_of_csInf_lt hSne hlt
  exact ⟨a, ha_conv, hr_lt⟩

end ConvexGeometry

section GameAndBlocks

open scoped BigOperators
open Finset Set MeasureTheory

-- Section 2: Repeated zero-sum games, values, and block weights

def IsLowerVal {Strat1 Strat2 : Type*} (payoff : Strat1 → Strat2 → ℝ) (V : ℝ) : Prop :=
  ∀ δ > 0, ∃ σ : Strat1, ∀ τ : Strat2, V - δ ≤ payoff σ τ

def IsUpperVal {Strat1 Strat2 : Type*} (payoff : Strat1 → Strat2 → ℝ) (V : ℝ) : Prop :=
  ∀ δ > 0, ∃ τ : Strat2, ∀ σ : Strat1, payoff σ τ ≤ V + δ

def HasGameValue {Strat1 Strat2 : Type*} (payoff : Strat1 → Strat2 → ℝ) (V : ℝ) : Prop :=
  IsLowerVal payoff V ∧ IsUpperVal payoff V

lemma hasGameValue_unique {Strat1 Strat2 : Type*} [Nonempty Strat1] [Nonempty Strat2]
    {payoff : Strat1 → Strat2 → ℝ} {V₁ V₂ : ℝ}
    (h1 : HasGameValue payoff V₁) (h2 : HasGameValue payoff V₂) : V₁ = V₂ := by
  have hle : ∀ a b : ℝ, HasGameValue payoff a → HasGameValue payoff b → a ≤ b := by
    intro a b ha hb
    by_contra hgt
    push_neg at hgt
    let δ := (a - b) / 3
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    obtain ⟨σ, hσ⟩ := ha.1 δ hδ
    obtain ⟨τ, hτ⟩ := hb.2 δ hδ
    have h1' := hσ τ
    have h2' := hτ σ
    dsimp only [δ] at h1' h2'
    linarith
  exact le_antisymm (hle V₁ V₂ h1 h2) (hle V₂ V₁ h2 h1)

lemma hasGameValue_abs_le {Strat1 Strat2 : Type*} [Nonempty Strat1] [Nonempty Strat2]
    {payoff : Strat1 → Strat2 → ℝ} {V B : ℝ}
    (hB : ∀ σ τ, |payoff σ τ| ≤ B) (hV : HasGameValue payoff V) : |V| ≤ B := by
  rw [abs_le]
  constructor
  · by_contra hlt
    push_neg at hlt
    let δ := (-B - V) / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    obtain ⟨τ, hτ⟩ := hV.2 δ hδ
    obtain ⟨σ⟩ := ‹Nonempty Strat1›
    have h1 := (abs_le.mp (hB σ τ)).1
    have h2 := hτ σ
    dsimp only [δ] at h2
    linarith
  · by_contra hlt
    push_neg at hlt
    let δ := (V - B) / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    obtain ⟨σ, hσ⟩ := hV.1 δ hδ
    obtain ⟨τ⟩ := ‹Nonempty Strat2›
    have h1 := (abs_le.mp (hB σ τ)).2
    have h2 := hσ τ
    dsimp only [δ] at h2
    linarith

lemma hasGameValue_iff_iSup_iInf {Strat1 Strat2 : Type*} [Nonempty Strat1] [Nonempty Strat2]
    {payoff : Strat1 → Strat2 → ℝ} {V : ℝ}
    (hB : ∃ B : ℝ, ∀ σ τ, |payoff σ τ| ≤ B) :
    HasGameValue payoff V ↔
      (⨆ σ : Strat1, ⨅ τ : Strat2, payoff σ τ) = V ∧ (⨅ τ : Strat2, ⨆ σ : Strat1, payoff σ τ) = V := by
  obtain ⟨B, hB⟩ := hB
  have hbdd_below_τ : ∀ σ, BddBelow (Set.range (fun τ => payoff σ τ)) := fun σ =>
    ⟨-B, by rintro _ ⟨τ, rfl⟩; exact (abs_le.mp (hB σ τ)).1⟩
  have hbdd_above_σ : ∀ τ, BddAbove (Set.range (fun σ => payoff σ τ)) := fun τ =>
    ⟨B, by rintro _ ⟨σ, rfl⟩; exact (abs_le.mp (hB σ τ)).2⟩
  have hbdd_above_inf : BddAbove (Set.range (fun σ => ⨅ τ, payoff σ τ)) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨σ, rfl⟩
    obtain ⟨τ0⟩ := ‹Nonempty Strat2›
    exact (ciInf_le (hbdd_below_τ σ) τ0).trans (abs_le.mp (hB σ τ0)).2
  have hbdd_below_sup : BddBelow (Set.range (fun τ => ⨆ σ, payoff σ τ)) := by
    refine ⟨-B, ?_⟩
    rintro _ ⟨τ, rfl⟩
    obtain ⟨σ0⟩ := ‹Nonempty Strat1›
    exact ((abs_le.mp (hB σ0 τ)).1).trans (le_ciSup (hbdd_above_σ τ) σ0)
  have hweak : (⨆ σ : Strat1, ⨅ τ : Strat2, payoff σ τ) ≤ (⨅ τ : Strat2, ⨆ σ : Strat1, payoff σ τ) := by
    refine ciSup_le (fun σ => le_ciInf (fun τ => ?_))
    exact (ciInf_le (hbdd_below_τ σ) τ).trans (le_ciSup (hbdd_above_σ τ) σ)
  constructor
  · rintro ⟨hlow, hupp⟩
    have hge : V ≤ ⨆ σ, ⨅ τ, payoff σ τ := by
      by_contra hlt
      push_neg at hlt
      let δ := (V - ⨆ σ, ⨅ τ, payoff σ τ) / 2
      have hδ : 0 < δ := by dsimp only [δ]; linarith
      obtain ⟨σ, hσ⟩ := hlow δ hδ
      have h1 : V - δ ≤ ⨅ τ, payoff σ τ := le_ciInf hσ
      have h2 : ⨅ τ, payoff σ τ ≤ ⨆ σ', ⨅ τ, payoff σ' τ := le_ciSup hbdd_above_inf σ
      dsimp only [δ] at h1
      linarith
    have hle : (⨅ τ, ⨆ σ, payoff σ τ) ≤ V := by
      by_contra hlt
      push_neg at hlt
      let δ := ((⨅ τ, ⨆ σ, payoff σ τ) - V) / 2
      have hδ : 0 < δ := by dsimp only [δ]; linarith
      obtain ⟨τ, hτ⟩ := hupp δ hδ
      have h1 : ⨆ σ, payoff σ τ ≤ V + δ := ciSup_le hτ
      have h2 : ⨅ τ', ⨆ σ, payoff σ τ' ≤ ⨆ σ, payoff σ τ := ciInf_le hbdd_below_sup τ
      dsimp only [δ] at h1
      linarith
    exact ⟨le_antisymm (hweak.trans hle) hge, le_antisymm hle (hge.trans hweak)⟩
  · rintro ⟨h1, h2⟩
    constructor
    · intro δ hδ
      have hlt : V - δ < ⨆ σ, ⨅ τ, payoff σ τ := by linarith
      obtain ⟨σ, hσ⟩ := exists_lt_of_lt_ciSup hlt
      exact ⟨σ, fun τ => le_of_lt (hσ.trans_le (ciInf_le (hbdd_below_τ σ) τ))⟩
    · intro δ hδ
      have hlt : ⨅ τ, ⨆ σ, payoff σ τ < V + δ := by linarith
      obtain ⟨τ, hτ⟩ := exists_lt_of_ciInf_lt hlt
      exact ⟨τ, fun σ => le_of_lt ((le_ciSup (hbdd_above_σ τ) σ).trans_lt hτ)⟩

-- Core repeated zero-sum game structure
structure RepeatedGame (S Strat1 Strat2 Ω : Type*) [MeasurableSpace Ω] where
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  law : S → Strat1 → Strat2 → Measure Ω
  law_prob : ∀ s σ τ, IsProbabilityMeasure (law s σ τ)
  stagePayoff : ℕ → Ω → ℝ
  stagePayoff_measurable : ∀ m, Measurable (stagePayoff m)
  stagePayoff_bound : ∀ s σ τ m, ∀ᵐ ω ∂(law s σ τ), |stagePayoff m ω| ≤ bound
  val : ℕ → S → ℝ
  hasValue : ∀ (n : ℕ), 1 ≤ n → ∀ s : S,
    HasGameValue
      (fun σ τ => (1 / (n : ℝ)) * ∫ ω, (∑ m ∈ Finset.range n, stagePayoff m ω) ∂(law s σ τ))
      (val n s)
  limitVal : S → ℝ
  regular : ∀ δ > 0, ∃ N : ℕ, 1 ≤ N ∧ ∀ (m : ℕ), N ≤ m → ∀ s : S, |val m s - limitVal s| ≤ δ
  finiteMix : ∀ (s : S) (n : ℕ) (d : ℕ) (σs : Fin d → Strat1) (lam : Fin d → ℝ),
    (∀ i, 0 ≤ lam i) → (∑ i : Fin d, lam i = 1) →
    ∃ σ : Strat1, ∀ τ : Strat2, ∀ m < n,
      ∫ ω, stagePayoff m ω ∂(law s σ τ) =
        ∑ i : Fin d, lam i * ∫ ω, stagePayoff m ω ∂(law s (σs i) τ)

namespace RepeatedGame

variable {S Strat1 Strat2 Ω : Type*} [MeasurableSpace Ω] (G : RepeatedGame S Strat1 Strat2 Ω)

noncomputable def stageExp (s : S) (σ : Strat1) (τ : Strat2) (m : ℕ) : ℝ :=
  ∫ ω, G.stagePayoff m ω ∂(G.law s σ τ)

noncomputable def avgPayoff (n : ℕ) (s : S) (σ : Strat1) (τ : Strat2) : ℝ :=
  (1 / (n : ℝ)) * ∫ ω, (∑ m ∈ Finset.range n, G.stagePayoff m ω) ∂(G.law s σ τ)

noncomputable def weightedPayoff (N : ℕ) (θ : ℕ → ℝ) (s : S) (σ : Strat1) (τ : Strat2) : ℝ :=
  ∫ ω, (∑ m ∈ Finset.range N, θ m * G.stagePayoff m ω) ∂(G.law s σ τ)

noncomputable def blockAvg (L : ℕ) (s : S) (σ : Strat1) (τ : Strat2) (j : ℕ) : ℝ :=
  (1 / (L : ℝ)) * ∫ ω, (∑ m ∈ Finset.range L, G.stagePayoff (j * L + m) ω) ∂(G.law s σ τ)

def IsEpsOpt1 (n : ℕ) (s : S) (ε : ℝ) (σ : Strat1) : Prop :=
  ∀ τ : Strat2, G.val n s - ε ≤ G.avgPayoff n s σ τ

def IsEpsOpt2 (n : ℕ) (s : S) (ε : ℝ) (τ : Strat2) : Prop :=
  ∀ σ : Strat1, G.avgPayoff n s σ τ ≤ G.val n s + ε

lemma stagePayoff_integrable (s : S) (σ : Strat1) (τ : Strat2) (m : ℕ) :
    Integrable (G.stagePayoff m) (G.law s σ τ) := by
  haveI := G.law_prob s σ τ
  refine Integrable.of_bound (G.stagePayoff_measurable m).aestronglyMeasurable G.bound ?_
  filter_upwards [G.stagePayoff_bound s σ τ m] with ω hω
  simpa only [Real.norm_eq_abs] using hω

lemma abs_stageExp_le (s : S) (σ : Strat1) (τ : Strat2) (m : ℕ) :
    |G.stageExp s σ τ m| ≤ G.bound := by
  haveI := G.law_prob s σ τ
  calc |∫ ω, G.stagePayoff m ω ∂(G.law s σ τ)|
      ≤ ∫ ω, |G.stagePayoff m ω| ∂(G.law s σ τ) := abs_integral_le_integral_abs
    _ ≤ ∫ _ω, G.bound ∂(G.law s σ τ) := by
        refine integral_mono_ae (G.stagePayoff_integrable s σ τ m).abs
          (integrable_const G.bound) (G.stagePayoff_bound s σ τ m)
    _ = G.bound := by simp

lemma integral_sum_stagePayoff (s : S) (σ : Strat1) (τ : Strat2) (I : Finset ℕ) :
    ∫ ω, (∑ m ∈ I, G.stagePayoff m ω) ∂(G.law s σ τ) =
      ∑ m ∈ I, G.stageExp s σ τ m :=
  integral_finset_sum I (fun m _ => G.stagePayoff_integrable s σ τ m)

lemma avgPayoff_eq_sum (n : ℕ) (s : S) (σ : Strat1) (τ : Strat2) :
    G.avgPayoff n s σ τ = (1 / (n : ℝ)) * ∑ m ∈ Finset.range n, G.stageExp s σ τ m := by
  unfold avgPayoff
  rw [G.integral_sum_stagePayoff]

lemma blockAvg_eq_sum (L : ℕ) (s : S) (σ : Strat1) (τ : Strat2) (j : ℕ) :
    G.blockAvg L s σ τ j =
      (1 / (L : ℝ)) * ∑ m ∈ Finset.range L, G.stageExp s σ τ (j * L + m) := by
  unfold blockAvg
  rw [integral_finset_sum _ (fun m _ => G.stagePayoff_integrable s σ τ (j * L + m))]
  rfl

lemma abs_avgPayoff_le (n : ℕ) (hn : 1 ≤ n) (s : S) (σ : Strat1) (τ : Strat2) :
    |G.avgPayoff n s σ τ| ≤ G.bound := by
  rw [G.avgPayoff_eq_sum]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hn_pos)]
  calc (1 / (n : ℝ)) * |∑ m ∈ Finset.range n, G.stageExp s σ τ m|
      ≤ (1 / (n : ℝ)) * ∑ m ∈ Finset.range n, |G.stageExp s σ τ m| := by
        gcongr
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (1 / (n : ℝ)) * ∑ _m ∈ Finset.range n, G.bound := by
        gcongr with m
        exact G.abs_stageExp_le s σ τ m
    _ = (1 / (n : ℝ)) * ((n : ℝ) * G.bound) := by simp
    _ = G.bound := by field_simp [ne_of_gt hn_pos]

lemma abs_blockAvg_le (L : ℕ) (hL : 1 ≤ L) (s : S) (σ : Strat1) (τ : Strat2) (j : ℕ) :
    |G.blockAvg L s σ τ j| ≤ G.bound := by
  rw [G.blockAvg_eq_sum]
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hL_pos)]
  calc (1 / (L : ℝ)) * |∑ m ∈ Finset.range L, G.stageExp s σ τ (j * L + m)|
      ≤ (1 / (L : ℝ)) * ∑ m ∈ Finset.range L, |G.stageExp s σ τ (j * L + m)| := by
        gcongr
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (1 / (L : ℝ)) * ∑ _m ∈ Finset.range L, G.bound := by
        gcongr with m
        exact G.abs_stageExp_le s σ τ (j * L + m)
    _ = (1 / (L : ℝ)) * ((L : ℝ) * G.bound) := by simp
    _ = G.bound := by field_simp [ne_of_gt hL_pos]

lemma abs_val_le [Nonempty Strat1] [Nonempty Strat2] (n : ℕ) (hn : 1 ≤ n) (s : S) :
    |G.val n s| ≤ G.bound :=
  hasGameValue_abs_le (fun σ τ => G.abs_avgPayoff_le n hn s σ τ) (G.hasValue n hn s)

lemma abs_limitVal_le [Nonempty Strat1] [Nonempty Strat2] (s : S) :
    |G.limitVal s| ≤ G.bound := by
  by_contra hgt
  push_neg at hgt
  let δ := (|G.limitVal s| - G.bound) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨N, hN1, hN⟩ := G.regular δ hδ
  have h1 := hN N le_rfl s
  have h2 := G.abs_val_le N hN1 s
  have h3 : |G.limitVal s| ≤ |G.val N s| + |G.val N s - G.limitVal s| := by
    have heq : G.limitVal s = G.val N s - (G.val N s - G.limitVal s) := by ring
    calc |G.limitVal s|
        = |G.val N s - (G.val N s - G.limitVal s)| := congrArg abs heq
      _ ≤ |G.val N s| + |G.val N s - G.limitVal s| := abs_sub _ _
  dsimp only [δ] at h1
  linarith

lemma weightedPayoff_eq_sum (N : ℕ) (θ : ℕ → ℝ) (s : S) (σ : Strat1) (τ : Strat2) :
    G.weightedPayoff N θ s σ τ =
      ∑ m ∈ Finset.range N, θ m * G.stageExp s σ τ m := by
  unfold weightedPayoff
  rw [integral_finset_sum _ (fun m _ => (G.stagePayoff_integrable s σ τ m).const_mul (θ m))]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  exact integral_const_mul (θ m) (G.stagePayoff m)

end RepeatedGame

-- Section 3: Perturbed block weights and arithmetic bounds

noncomputable def blockWeight {K : ℕ} (u : Fin K → ℝ) (j : Fin K) : ℝ :=
  1 / (K : ℝ) + (1 / (2 * (K : ℝ))) * u j

noncomputable def tailWeight {K : ℕ} (w : Fin K → ℝ) (r : ℕ) : ℝ :=
  ∑ j : Fin K, if r ≤ j.1 then w j else 0

lemma tailWeight_zero {K : ℕ} (w : Fin K → ℝ) :
    tailWeight w 0 = ∑ j : Fin K, w j := by
  unfold tailWeight
  refine Finset.sum_congr rfl (fun j _ => by simp)

lemma tailWeight_eq_zero_of_ge {K : ℕ} (w : Fin K → ℝ) {r : ℕ} (hr : K ≤ r) :
    tailWeight w r = 0 := by
  unfold tailWeight
  refine Finset.sum_eq_zero (fun j _ => ?_)
  have : ¬ (r ≤ j.1) := by omega
  simp [this]

lemma tailWeight_step {K : ℕ} (w : Fin K → ℝ) (r : ℕ) (hr : r < K) :
    tailWeight w r = w ⟨r, hr⟩ + tailWeight w (r + 1) := by
  unfold tailWeight
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨r, hr⟩ : Fin K))]
  simp only [le_refl, ↓reduceIte]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨r, hr⟩ : Fin K))]
  have hnot : ¬ (r + 1 ≤ r) := by omega
  simp only [hnot, ↓reduceIte, zero_add]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hne : j.1 ≠ r := fun h => Finset.ne_of_mem_erase hj (Fin.ext h)
  have hiff : r ≤ j.1 ↔ r + 1 ≤ j.1 := by omega
  simp [hiff]

lemma blockWeight_bounds {K : ℕ} (hK : 2 ≤ K) {u : Fin K → ℝ} (hu : l1Norm u = 1) (j : Fin K) :
    1 / (2 * (K : ℝ)) ≤ blockWeight u j ∧ blockWeight u j ≤ 3 / (2 * (K : ℝ)) := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have huj_le : |u j| ≤ 1 := by
    rw [← hu]
    exact Finset.single_le_sum (f := fun i : Fin K => |u i|)
      (fun i _ => abs_nonneg (u i)) (Finset.mem_univ j)
  have ⟨hl, hr⟩ := abs_le.mp huj_le
  unfold blockWeight
  have h1 : 1 / (K : ℝ) = 2 * (1 / (2 * (K : ℝ))) := by field_simp [ne_of_gt hKpos]
  have h3 : 3 / (2 * (K : ℝ)) = 3 * (1 / (2 * (K : ℝ))) := by ring
  constructor
  · have : -(1 / (2 * (K : ℝ))) ≤ (1 / (2 * (K : ℝ))) * u j := by
      have hp : 0 ≤ 1 / (2 * (K : ℝ)) := by positivity
      nlinarith
    linarith
  · have : (1 / (2 * (K : ℝ))) * u j ≤ 1 / (2 * (K : ℝ)) := by
      have hp : 0 ≤ 1 / (2 * (K : ℝ)) := by positivity
      nlinarith
    linarith

lemma blockWeight_pos {K : ℕ} (hK : 2 ≤ K) {u : Fin K → ℝ} (hu : l1Norm u = 1) (j : Fin K) :
    0 < blockWeight u j := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have h1 := (blockWeight_bounds hK hu j).1
  have h2 : (0 : ℝ) < 1 / (2 * (K : ℝ)) := by positivity
  linarith

lemma tailWeight_sum_eq {K : ℕ} (hK : 2 ≤ K) (u : Fin K → ℝ) :
    tailWeight (blockWeight u) 0 = 1 + (1 / (2 * (K : ℝ))) * ∑ j : Fin K, u j := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  rw [tailWeight_zero]
  simp only [blockWeight, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  field_simp [ne_of_gt hKpos]

lemma tailWeight_le_five_fourths {K : ℕ} (hK : 2 ≤ K) {u : Fin K → ℝ} (hu : l1Norm u = 1)
    (r : ℕ) : tailWeight (blockWeight u) r ≤ 5 / 4 := by
  have hKge : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hle0 : tailWeight (blockWeight u) r ≤ tailWeight (blockWeight u) 0 := by
    rw [tailWeight_zero]
    unfold tailWeight
    refine Finset.sum_le_sum (fun j _ => ?_)
    split_ifs
    · exact le_rfl
    · exact le_of_lt (blockWeight_pos hK hu j)
  have hsum_le : ∑ j : Fin K, u j ≤ 1 := by
    calc ∑ j : Fin K, u j
        ≤ |∑ j : Fin K, u j| := le_abs_self _
      _ ≤ ∑ j : Fin K, |u j| := Finset.abs_sum_le_sum_abs _ _
      _ = 1 := hu
  have h0_le : tailWeight (blockWeight u) 0 ≤ 5 / 4 := by
    rw [tailWeight_sum_eq hK u]
    have hcoeff : 1 / (2 * (K : ℝ)) ≤ 1 / 4 := by
      rw [one_div_le_one_div (by positivity) (by positivity)]
      linarith
    have hcoeff_pos : 0 ≤ 1 / (2 * (K : ℝ)) := by positivity
    nlinarith
  exact hle0.trans h0_le

lemma tailWeight_ratio_ge_one_third {K : ℕ} (hK : 2 ≤ K) {u : Fin K → ℝ} (hu : l1Norm u = 1)
    (r : ℕ) (hr : r + 1 < K) :
    1 / 3 ≤ tailWeight (blockWeight u) (r + 1) / blockWeight u ⟨r, by omega⟩ := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hwr_pos : 0 < blockWeight u ⟨r, by omega⟩ := blockWeight_pos hK hu ⟨r, by omega⟩
  have hwr_le : blockWeight u ⟨r, by omega⟩ ≤ 3 / (2 * (K : ℝ)) :=
    (blockWeight_bounds hK hu ⟨r, by omega⟩).2
  have hSr1_ge : 1 / (2 * (K : ℝ)) ≤ tailWeight (blockWeight u) (r + 1) := by
    have hlast : blockWeight u ⟨K - 1, by omega⟩ ≤ tailWeight (blockWeight u) (r + 1) := by
      unfold tailWeight
      have hmem : (⟨K - 1, by omega⟩ : Fin K) ∈ Finset.univ := Finset.mem_univ _
      have hge : r + 1 ≤ K - 1 := by omega
      have hterm := Finset.single_le_sum
        (f := fun j : Fin K => if r + 1 ≤ j.1 then blockWeight u j else 0)
        (fun j _ => by
          dsimp only
          split_ifs
          · exact le_of_lt (blockWeight_pos hK hu j)
          · exact le_rfl) hmem
      simpa [hge] using hterm
    exact (blockWeight_bounds hK hu ⟨K - 1, by omega⟩).1.trans hlast
  rw [le_div_iff₀ hwr_pos]
  have h3 : (1 / 3 : ℝ) * (3 / (2 * (K : ℝ))) = 1 / (2 * (K : ℝ)) := by ring
  linarith

noncomputable def blockTailHorizon {K : ℕ} (u : Fin K → ℝ) (L : ℕ) (r : Fin K) : ℕ :=
  Nat.floor ((L : ℝ) * tailWeight (blockWeight u) (r.1 + 1) / blockWeight u r)

lemma blockTailHorizon_ge {K L Nδ : ℕ} (hK : 2 ≤ K) {u : Fin K → ℝ} (hu : l1Norm u = 1)
    (hL : 3 * Nδ + 3 ≤ L) (r : Fin K) (hr : r.1 + 1 < K) :
    Nδ ≤ blockTailHorizon u L r := by
  unfold blockTailHorizon
  have hrat := tailWeight_ratio_ge_one_third hK hu r.1 hr
  have hLreal : (3 : ℝ) * (Nδ : ℝ) + 3 ≤ (L : ℝ) := by exact_mod_cast hL
  have hge : (Nδ : ℝ) ≤ (L : ℝ) * tailWeight (blockWeight u) (r.1 + 1) / blockWeight u r := by
    have hmul : (L : ℝ) * (1 / 3) ≤
        (L : ℝ) * (tailWeight (blockWeight u) (r.1 + 1) / blockWeight u r) :=
      mul_le_mul_of_nonneg_left hrat (by positivity)
    have hmul' : (L : ℝ) * (tailWeight (blockWeight u) (r.1 + 1) / blockWeight u r) =
        (L : ℝ) * tailWeight (blockWeight u) (r.1 + 1) / blockWeight u r := by
      rw [mul_div_assoc]
    linarith
  exact Nat.le_floor hge

lemma blockTailHorizon_approx {K L : ℕ} (hK : 2 ≤ K) (hL : 1 ≤ L)
    {u : Fin K → ℝ} (hu : l1Norm u = 1) (r : Fin K) :
    let w := blockWeight u
    let c := w r / (L : ℝ)
    let M := blockTailHorizon u L r
    0 ≤ tailWeight w (r.1 + 1) - c * (M : ℝ) ∧
    tailWeight w (r.1 + 1) - c * (M : ℝ) < c := by
  intro w c M
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hwr_pos : 0 < w r := blockWeight_pos hK hu r
  have hc_pos : 0 < c := div_pos hwr_pos hLpos
  have hSr1_nonneg : 0 ≤ tailWeight w (r.1 + 1) := by
    unfold tailWeight
    refine Finset.sum_nonneg (fun j _ => ?_)
    split_ifs
    · exact le_of_lt (blockWeight_pos hK hu j)
    · exact le_rfl
  have hratio_eq : tailWeight w (r.1 + 1) / c = (L : ℝ) * tailWeight w (r.1 + 1) / w r := by
    dsimp only [c]
    field_simp [ne_of_gt hLpos, ne_of_gt hwr_pos]
  have hratio_nonneg : 0 ≤ (L : ℝ) * tailWeight w (r.1 + 1) / w r := by positivity
  have hfl_le : (M : ℝ) ≤ (L : ℝ) * tailWeight w (r.1 + 1) / w r :=
    Nat.floor_le hratio_nonneg
  have hlt_fl : (L : ℝ) * tailWeight w (r.1 + 1) / w r < (M : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  rw [← hratio_eq] at hfl_le hlt_fl
  have h1 : c * (M : ℝ) ≤ tailWeight w (r.1 + 1) := by
    rw [le_div_iff₀ hc_pos] at hfl_le
    linarith
  have h2 : tailWeight w (r.1 + 1) < c * ((M : ℝ) + 1) := by
    rw [div_lt_iff₀ hc_pos] at hlt_fl
    linarith
  exact ⟨by linarith, by linarith⟩

-- Section 4: Sup-norm on bounded functions and Framework (R-Op) (Lemma 4)

noncomputable def supNorm {S : Type*} (h : S → ℝ) : ℝ :=
  sSup (Set.range (fun s : S => |h s|))

lemma supNorm_nonneg {S : Type*} [Nonempty S] (h : S → ℝ) (hb : ∃ B : ℝ, ∀ s : S, |h s| ≤ B) :
    0 ≤ supNorm h := by
  obtain ⟨B, hB⟩ := hb
  obtain ⟨s0⟩ := ‹Nonempty S›
  have hbdd : BddAbove (Set.range (fun s : S => |h s|)) :=
    ⟨B, by rintro _ ⟨s, rfl⟩; exact hB s⟩
  exact (abs_nonneg (h s0)).trans (le_csSup hbdd ⟨s0, rfl⟩)

lemma abs_le_supNorm {S : Type*} {h : S → ℝ} (hb : ∃ B : ℝ, ∀ s : S, |h s| ≤ B) (s : S) :
    |h s| ≤ supNorm h := by
  obtain ⟨B, hB⟩ := hb
  have hbdd : BddAbove (Set.range (fun x : S => |h x|)) :=
    ⟨B, by rintro _ ⟨x, rfl⟩; exact hB x⟩
  exact le_csSup hbdd ⟨s, rfl⟩

lemma supNorm_le {S : Type*} [Nonempty S] {h : S → ℝ} {B : ℝ}
    (hB : ∀ s : S, |h s| ≤ B) : supNorm h ≤ B := by
  obtain ⟨s0⟩ := ‹Nonempty S›
  refine csSup_le ⟨|h s0|, s0, rfl⟩ ?_
  rintro _ ⟨s, rfl⟩
  exact hB s

-- Backward Shapley recursion: shapleyBackward Ψ N θ k = U_{N + 1 - k}
noncomputable def shapleyBackward {S : Type*} (Ψ : (S → ℝ) → (S → ℝ))
    (N : ℕ) (θ : ℕ → ℝ) : ℕ → (S → ℝ)
  | 0 => fun _ => 0
  | k + 1 => fun s =>
      θ (N - (k + 1)) * Ψ (fun x => shapleyBackward Ψ N θ k x / θ (N - (k + 1))) s

structure ROpStructure {S Strat1 Strat2 Ω : Type*} [MeasurableSpace Ω]
    (G : RepeatedGame S Strat1 Strat2 Ω) where
  V : Set (S → ℝ)
  V_bdd : ∀ h ∈ V, ∃ B : ℝ, ∀ s : S, |h s| ≤ B
  V_zero : (fun _ : S => (0 : ℝ)) ∈ V
  V_limitVal : G.limitVal ∈ V
  V_smul : ∀ (c : ℝ) (h : S → ℝ), h ∈ V → (fun s => c * h s) ∈ V
  Ψ : (S → ℝ) → (S → ℝ)
  Ψ_mem : ∀ h ∈ V, Ψ h ∈ V
  Ψ_lipschitz : ∀ h₁ ∈ V, ∀ h₂ ∈ V,
    supNorm (fun s => Ψ h₁ s - Ψ h₂ s) ≤ supNorm (fun s => h₁ s - h₂ s)
  weighted_recursion : ∀ (N : ℕ), 1 ≤ N → ∀ (θ : ℕ → ℝ), (∀ m < N, 0 < θ m) → ∀ s : S,
    HasGameValue (G.weightedPayoff N θ s) (shapleyBackward Ψ N θ N s)

lemma shapley_iter_mem {S Strat1 Strat2 Ω : Type*} [MeasurableSpace Ω]
    {G : RepeatedGame S Strat1 Strat2 Ω} (R : ROpStructure G)
    (k : ℕ) {h : S → ℝ} (hh : h ∈ R.V) : (R.Ψ^[k] h) ∈ R.V := by
  induction k with
  | zero => exact hh
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact R.Ψ_mem _ ih

lemma shapley_iter_lipschitz {S Strat1 Strat2 Ω : Type*} [Nonempty S] [MeasurableSpace Ω]
    {G : RepeatedGame S Strat1 Strat2 Ω} (R : ROpStructure G)
    (k : ℕ) {h₁ h₂ : S → ℝ} (h1 : h₁ ∈ R.V) (h2 : h₂ ∈ R.V) :
    supNorm (fun s => R.Ψ^[k] h₁ s - R.Ψ^[k] h₂ s) ≤ supNorm (fun s => h₁ s - h₂ s) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact (R.Ψ_lipschitz _ (shapley_iter_mem R k h1) _ (shapley_iter_mem R k h2)).trans ih

lemma shapleyBackward_mem {S Strat1 Strat2 Ω : Type*} [MeasurableSpace Ω]
    {G : RepeatedGame S Strat1 Strat2 Ω} (R : ROpStructure G)
    (N : ℕ) (θ : ℕ → ℝ) (k : ℕ) : shapleyBackward R.Ψ N θ k ∈ R.V := by
  induction k with
  | zero => exact R.V_zero
  | succ k ih =>
    unfold shapleyBackward
    refine R.V_smul _ _ (R.Ψ_mem _ ?_)
    have hdiv : (fun x => shapleyBackward R.Ψ N θ k x / θ (N - (k + 1))) =
        (fun x => (θ (N - (k + 1)))⁻¹ * shapleyBackward R.Ψ N θ k x) := by
      ext x; ring
    rw [hdiv]
    exact R.V_smul _ _ ih

lemma shapleyBackward_const_block {S : Type*} (Ψ : (S → ℝ) → (S → ℝ))
    (N : ℕ) (θ : ℕ → ℝ) (k₀ t : ℕ) (c : ℝ) (hc : c ≠ 0)
    (hconst : ∀ i < t, θ (N - (k₀ + i + 1)) = c) :
    shapleyBackward Ψ N θ (k₀ + t) =
      fun s => c * (Ψ^[t] (fun x => shapleyBackward Ψ N θ k₀ x / c)) s := by
  induction t with
  | zero =>
    ext s
    simp only [Nat.add_zero, Function.iterate_zero_apply]
    field_simp [hc]
  | succ t ih =>
    have hprev := ih (fun i hi => hconst i (Nat.lt_succ_of_lt hi))
    have ht : θ (N - (k₀ + t + 1)) = c := hconst t (Nat.lt_succ_self t)
    ext s
    have hadd : k₀ + (t + 1) = (k₀ + t) + 1 := by omega
    rw [hadd]
    change θ (N - (k₀ + t + 1)) * Ψ (fun x => shapleyBackward Ψ N θ (k₀ + t) x / θ (N - (k₀ + t + 1))) s = _
    rw [ht, hprev, Function.iterate_succ_apply']
    congr 1
    have hcancel : (fun x => c * (Ψ^[t] (fun y => shapleyBackward Ψ N θ k₀ y / c)) x / c) =
        Ψ^[t] (fun y => shapleyBackward Ψ N θ k₀ y / c) := by
      ext x
      exact mul_div_cancel_left₀ _ hc
    rw [hcancel]

lemma shapley_iter_zero_eq_mul_val {S Strat1 Strat2 Ω : Type*} [Nonempty Strat1] [Nonempty Strat2]
    [MeasurableSpace Ω] {G : RepeatedGame S Strat1 Strat2 Ω} (R : ROpStructure G)
    (n : ℕ) (hn : 1 ≤ n) (s : S) :
    (R.Ψ^[n] (fun _ : S => (0 : ℝ))) s = (n : ℝ) * G.val n s := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let θ : ℕ → ℝ := fun _ => 1 / (n : ℝ)
  have hθ_pos : ∀ m < n, 0 < θ m := fun _ _ => one_div_pos.mpr hn_pos
  have hrec := R.weighted_recursion n hn θ hθ_pos s
  have hpay_eq : G.weightedPayoff n θ s = G.avgPayoff n s := by
    ext σ τ
    rw [G.weightedPayoff_eq_sum, G.avgPayoff_eq_sum, Finset.mul_sum]
  rw [hpay_eq] at hrec
  have hval_eq : shapleyBackward R.Ψ n θ n s = G.val n s :=
    hasGameValue_unique hrec (G.hasValue n hn s)
  have hblock := shapleyBackward_const_block R.Ψ n θ 0 n (1 / (n : ℝ))
    (ne_of_gt (one_div_pos.mpr hn_pos)) (fun _ _ => rfl)
  simp only [Nat.zero_add, shapleyBackward, zero_div] at hblock
  have h1 : (1 / (n : ℝ)) * (R.Ψ^[n] (fun _ => 0)) s = G.val n s := by
    have := congrFun hblock s
    linarith
  field_simp [ne_of_gt hn_pos] at h1
  linarith

-- Piecewise-constant block stage weights
noncomputable def blockStageWeights {K : ℕ} (u : Fin K → ℝ) (L : ℕ) (m : ℕ) : ℝ :=
  if h : m / L < K then blockWeight u ⟨m / L, h⟩ / (L : ℝ) else 1

lemma blockStageWeights_eq {K L : ℕ} (hL : 1 ≤ L) (u : Fin K → ℝ)
    (r : Fin K) (i : ℕ) (hi : i < L) :
    blockStageWeights u L (r.1 * L + i) = blockWeight u r / (L : ℝ) := by
  have hLpos : 0 < L := by omega
  have hdiv : (r.1 * L + i) / L = r.1 := by
    rw [Nat.mul_comm, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hi, Nat.add_zero]
  unfold blockStageWeights
  simp only [hdiv, r.2, ↓reduceDIte]

lemma sum_range_mul_blocks (g : ℕ → ℝ) (K L : ℕ) :
    ∑ m ∈ Finset.range (K * L), g m =
      ∑ j ∈ Finset.range K, ∑ i ∈ Finset.range L, g (j * L + i) := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]

lemma weightedPayoff_blockStageWeights {S Strat1 Strat2 Ω : Type*} [MeasurableSpace Ω]
    (G : RepeatedGame S Strat1 Strat2 Ω) {K L : ℕ} (hL : 1 ≤ L) (u : Fin K → ℝ)
    (s : S) (σ : Strat1) (τ : Strat2) :
    G.weightedPayoff (K * L) (blockStageWeights u L) s σ τ =
      ∑ j : Fin K, blockWeight u j * G.blockAvg L s σ τ j.1 := by
  rw [G.weightedPayoff_eq_sum]
  have hsplit : ∑ m ∈ Finset.range (K * L), blockStageWeights u L m * G.stageExp s σ τ m =
      ∑ j : Fin K, ∑ i ∈ Finset.range L,
        blockStageWeights u L (j.1 * L + i) * G.stageExp s σ τ (j.1 * L + i) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => ∑ i ∈ Finset.range L,
      blockStageWeights u L (j * L + i) * G.stageExp s σ τ (j * L + i))]
    exact sum_range_mul_blocks (fun m => blockStageWeights u L m * G.stageExp s σ τ m) K L
  rw [hsplit]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [G.blockAvg_eq_sum]
  have hterm : ∑ i ∈ Finset.range L,
      blockStageWeights u L (j.1 * L + i) * G.stageExp s σ τ (j.1 * L + i) =
      ∑ i ∈ Finset.range L,
        (blockWeight u j * (1 / (L : ℝ))) * G.stageExp s σ τ (j.1 * L + i) := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [blockStageWeights_eq hL u j i (Finset.mem_range.mp hi)]
    ring
  rw [hterm, ← Finset.mul_sum, mul_assoc]

-- Lemma 4: Block-Weighted Value Bound under Framework (R-Op)
theorem block_weighted_value_bound_ROp {S Strat1 Strat2 Ω : Type*}
    [Nonempty S] [Nonempty Strat1] [Nonempty Strat2] [MeasurableSpace Ω]
    (G : RepeatedGame S Strat1 Strat2 Ω) (R : ROpStructure G)
    {K L Nδ : ℕ} {δ : ℝ} {u : Fin K → ℝ}
    (hK : 2 ≤ K) (hδ : 0 < δ) (hN1 : 1 ≤ Nδ)
    (hNδ : ∀ m ≥ Nδ, ∀ x : S, |G.val m x - G.limitVal x| ≤ δ)
    (hL : 3 * Nδ + 3 ≤ L) (hu : l1Norm u = 1) :
    supNorm (fun s =>
      shapleyBackward R.Ψ (K * L) (blockStageWeights u L) (K * L) s -
        tailWeight (blockWeight u) 0 * G.limitVal s) ≤
      3 * G.bound / (L : ℝ) + 3 * (K : ℝ) * δ := by
  have hL1 : 1 ≤ L := by omega
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  let w := blockWeight u
  let θ := blockStageWeights u L
  -- Define U_r for r = 0, ..., K as shapleyBackward at (K - r) * L
  let U : ℕ → (S → ℝ) := fun r => shapleyBackward R.Ψ (K * L) θ ((K - r) * L)
  let E : ℕ → ℝ := fun r => supNorm (fun s => U r s - tailWeight w r * G.limitVal s)
  have hU_mem : ∀ r, U r ∈ R.V := fun r => shapleyBackward_mem R (K * L) θ ((K - r) * L)
  have hSw_mem : ∀ r, (fun s => tailWeight w r * G.limitVal s) ∈ R.V :=
    fun r => R.V_smul _ _ R.V_limitVal
  -- Base case at r = K - 1
  have hEK1 : E (K - 1) ≤ tailWeight w (K - 1) * δ := by
    have hKsub : K - (K - 1) = 1 := by omega
    have hU_last : U (K - 1) =
        fun s => (w ⟨K - 1, by omega⟩ / (L : ℝ)) * (R.Ψ^[L] (fun _ => 0)) s := by
      dsimp only [U]
      rw [hKsub, Nat.one_mul]
      have h0 := shapleyBackward_const_block R.Ψ (K * L) θ 0 L
        (w ⟨K - 1, by omega⟩ / (L : ℝ))
        (ne_of_gt (div_pos (blockWeight_pos hK hu ⟨K - 1, by omega⟩) hLpos))
        (fun i hi => by
          have heq : K * L - (0 + i + 1) = (K - 1) * L + (L - 1 - i) := by
            have hKL : K * L = (K - 1) * L + L := by
              calc K * L = ((K - 1) + 1) * L := by rw [Nat.sub_add_cancel (by omega)]
                _ = (K - 1) * L + L := by ring
            omega
          rw [heq]
          exact blockStageWeights_eq hL1 u ⟨K - 1, by omega⟩ (L - 1 - i) (by omega))
      simpa only [Nat.zero_add, shapleyBackward, zero_div] using h0
    have hSK : tailWeight w (K - 1) = w ⟨K - 1, by omega⟩ := by
      rw [tailWeight_step w (K - 1) (by omega),
        tailWeight_eq_zero_of_ge w (by omega : K ≤ K - 1 + 1), add_zero]
    refine supNorm_le (fun s => ?_)
    rw [hU_last]
    dsimp only
    rw [shapley_iter_zero_eq_mul_val R L hL1 s, hSK]
    have hrew : w ⟨K - 1, by omega⟩ / (L : ℝ) * ((L : ℝ) * G.val L s) -
        w ⟨K - 1, by omega⟩ * G.limitVal s =
        w ⟨K - 1, by omega⟩ * (G.val L s - G.limitVal s) := by
      field_simp [ne_of_gt hLpos]
    rw [hrew, abs_mul, abs_of_pos (blockWeight_pos hK hu ⟨K - 1, by omega⟩)]
    have hLN : Nδ ≤ L := by omega
    exact mul_le_mul_of_nonneg_left (hNδ L hLN s)
      (le_of_lt (blockWeight_pos hK hu ⟨K - 1, by omega⟩))
  -- Inductive step for r with r + 1 < K
  have hstep : ∀ (r : ℕ) (hr : r + 1 < K),
      E r ≤ E (r + 1) + 2 * w ⟨r, by omega⟩ * G.bound / (L : ℝ) +
        (tailWeight w r + tailWeight w (r + 1)) * δ := by
    intro r hr
    let rf : Fin K := ⟨r, by omega⟩
    let c : ℝ := w rf / (L : ℝ)
    have hc_pos : 0 < c := div_pos (blockWeight_pos hK hu rf) hLpos
    let M : ℕ := blockTailHorizon u L rf
    have hM_ge : Nδ ≤ M := blockTailHorizon_ge hK hu hL rf hr
    have hM1 : 1 ≤ M := le_trans hN1 hM_ge
    have hLM_ge : Nδ ≤ L + M := by omega
    have hLM1 : 1 ≤ L + M := by omega
    have happrox := blockTailHorizon_approx hK hL1 hu rf
    have hS_step : tailWeight w r = w rf + tailWeight w (r + 1) := tailWeight_step w r (by omega)
    have hU_step : U r = fun s => c * (R.Ψ^[L] (fun x => U (r + 1) x / c)) s := by
      dsimp only [U]
      have hidx : (K - r) * L = (K - (r + 1)) * L + L := by
        have h1 : K - r = (K - (r + 1)) + 1 := by omega
        rw [h1, Nat.add_mul, Nat.one_mul]
      rw [hidx]
      refine shapleyBackward_const_block R.Ψ (K * L) θ ((K - (r + 1)) * L) L c
        (ne_of_gt hc_pos) (fun i hi => ?_)
      have heq : K * L - ((K - (r + 1)) * L + i + 1) = r * L + (L - 1 - i) := by
        have hmul : K * L = (K - (r + 1)) * L + r * L + L := by
          have : K = (K - (r + 1)) + r + 1 := by omega
          calc K * L = ((K - (r + 1)) + r + 1) * L := by rw [← this]
            _ = (K - (r + 1)) * L + r * L + L := by ring
        omega
      rw [heq]
      exact blockStageWeights_eq hL1 u rf (L - 1 - i) (by omega)
    -- Three intermediate functions in V
    let f1 : S → ℝ := fun x => U (r + 1) x / c
    let f2 : S → ℝ := fun x => (tailWeight w (r + 1) / c) * G.limitVal x
    let f3 : S → ℝ := R.Ψ^[M] (fun _ => 0)
    have hf1_mem : f1 ∈ R.V := by
      have : f1 = fun x => c⁻¹ * U (r + 1) x := by ext x; dsimp only [f1]; ring
      rw [this]; exact R.V_smul _ _ (hU_mem (r + 1))
    have hf2_mem : f2 ∈ R.V := R.V_smul _ _ R.V_limitVal
    have hf3_mem : f3 ∈ R.V := shapley_iter_mem R M R.V_zero
    -- Term 1 bound: supNorm (R.Ψ^[L] f1 - R.Ψ^[L] f2) ≤ E (r + 1) / c
    have hterm1 : ∀ s : S,
        c * |R.Ψ^[L] f1 s - R.Ψ^[L] f2 s| ≤ E (r + 1) := by
      intro s
      have h1 : |R.Ψ^[L] f1 s - R.Ψ^[L] f2 s| ≤ supNorm (fun x => f1 x - f2 x) := by
        have hbdd : ∃ B, ∀ x, |R.Ψ^[L] f1 x - R.Ψ^[L] f2 x| ≤ B := by
          obtain ⟨B1, hB1⟩ := R.V_bdd _ (shapley_iter_mem R L hf1_mem)
          obtain ⟨B2, hB2⟩ := R.V_bdd _ (shapley_iter_mem R L hf2_mem)
          exact ⟨B1 + B2, fun x => (abs_sub _ _).trans (add_le_add (hB1 x) (hB2 x))⟩
        exact (abs_le_supNorm hbdd s).trans (shapley_iter_lipschitz R L hf1_mem hf2_mem)
      have h2 : supNorm (fun x => f1 x - f2 x) ≤ E (r + 1) / c := by
        refine supNorm_le (fun x => ?_)
        have hrew : f1 x - f2 x = (U (r + 1) x - tailWeight w (r + 1) * G.limitVal x) / c := by
          dsimp only [f1, f2]; ring
        rw [hrew, abs_div, abs_of_pos hc_pos]
        have hbddE : ∃ B, ∀ y, |U (r + 1) y - tailWeight w (r + 1) * G.limitVal y| ≤ B := by
          obtain ⟨B1, hB1⟩ := R.V_bdd _ (hU_mem (r + 1))
          obtain ⟨B2, hB2⟩ := R.V_bdd _ (hSw_mem (r + 1))
          exact ⟨B1 + B2, fun y => (abs_sub _ _).trans (add_le_add (hB1 y) (hB2 y))⟩
        exact div_le_div_of_nonneg_right (abs_le_supNorm hbddE x) (le_of_lt hc_pos)
      have h3 := h1.trans h2
      calc c * |R.Ψ^[L] f1 s - R.Ψ^[L] f2 s|
          ≤ c * (E (r + 1) / c) := mul_le_mul_of_nonneg_left h3 (le_of_lt hc_pos)
        _ = E (r + 1) := mul_div_cancel₀ _ (ne_of_gt hc_pos)
    -- Term 2 bound: c * |R.Ψ^[L] f2 s - R.Ψ^[L] f3 s| ≤ c * C + S_{r+1} * δ
    have hterm2 : ∀ s : S,
        c * |R.Ψ^[L] f2 s - R.Ψ^[L] f3 s| ≤ c * G.bound + tailWeight w (r + 1) * δ := by
      intro s
      have h1 : |R.Ψ^[L] f2 s - R.Ψ^[L] f3 s| ≤ supNorm (fun x => f2 x - f3 x) := by
        have hbdd : ∃ B, ∀ x, |R.Ψ^[L] f2 x - R.Ψ^[L] f3 x| ≤ B := by
          obtain ⟨B1, hB1⟩ := R.V_bdd _ (shapley_iter_mem R L hf2_mem)
          obtain ⟨B2, hB2⟩ := R.V_bdd _ (shapley_iter_mem R L hf3_mem)
          exact ⟨B1 + B2, fun x => (abs_sub _ _).trans (add_le_add (hB1 x) (hB2 x))⟩
        exact (abs_le_supNorm hbdd s).trans (shapley_iter_lipschitz R L hf2_mem hf3_mem)
      have h2 : supNorm (fun x => f2 x - f3 x) ≤
          (c * G.bound + tailWeight w (r + 1) * δ) / c := by
        refine supNorm_le (fun x => ?_)
        have hf3x : f3 x = (M : ℝ) * G.val M x := shapley_iter_zero_eq_mul_val R M hM1 x
        rw [hf3x]
        have hrew : f2 x - (M : ℝ) * G.val M x =
            ((tailWeight w (r + 1) - c * (M : ℝ)) * G.limitVal x +
              (c * (M : ℝ)) * (G.limitVal x - G.val M x)) / c := by
          dsimp only [f2]; field_simp [ne_of_gt hc_pos]; ring
        rw [hrew, abs_div, abs_of_pos hc_pos]
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hc_pos)
        have hbound1 : |(tailWeight w (r + 1) - c * (M : ℝ)) * G.limitVal x| ≤ c * G.bound := by
          rw [abs_mul, abs_of_nonneg happrox.1]
          exact mul_le_mul (le_of_lt happrox.2) (G.abs_limitVal_le x) (abs_nonneg _) (le_of_lt hc_pos)
        have hbound2 : |(c * (M : ℝ)) * (G.limitVal x - G.val M x)| ≤
            tailWeight w (r + 1) * δ := by
          rw [abs_mul, abs_of_nonneg (mul_nonneg (le_of_lt hc_pos) (Nat.cast_nonneg M)),
            abs_sub_comm]
          have hcM_le : c * (M : ℝ) ≤ tailWeight w (r + 1) := by linarith [happrox.1]
          exact mul_le_mul hcM_le (hNδ M hM_ge x) (abs_nonneg _)
            (le_trans (mul_nonneg (le_of_lt hc_pos) (Nat.cast_nonneg M)) hcM_le)
        exact (abs_add_le _ _).trans (add_le_add hbound1 hbound2)
      calc c * |R.Ψ^[L] f2 s - R.Ψ^[L] f3 s|
          ≤ c * ((c * G.bound + tailWeight w (r + 1) * δ) / c) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) (le_of_lt hc_pos)
        _ = c * G.bound + tailWeight w (r + 1) * δ := mul_div_cancel₀ _ (ne_of_gt hc_pos)
    -- Term 3 bound: |c * R.Ψ^[L] f3 s - S_r * v s| ≤ S_r * δ + c * C
    have hterm3 : ∀ s : S,
        |c * R.Ψ^[L] f3 s - tailWeight w r * G.limitVal s| ≤
          tailWeight w r * δ + c * G.bound := by
      intro s
      have hiter : R.Ψ^[L] f3 s = ((L + M : ℕ) : ℝ) * G.val (L + M) s := by
        dsimp only [f3]
        rw [← Function.iterate_add_apply]
        exact shapley_iter_zero_eq_mul_val R (L + M) hLM1 s
      rw [hiter, Nat.cast_add]
      have hSdiff : tailWeight w r - c * ((L : ℝ) + (M : ℝ)) =
          tailWeight w (r + 1) - c * (M : ℝ) := by
        have hcL : c * (L : ℝ) = w rf := div_mul_cancel₀ _ (ne_of_gt hLpos)
        linarith
      have hrew : c * ((L : ℝ) + (M : ℝ)) * G.val (L + M) s - tailWeight w r * G.limitVal s =
          (c * ((L : ℝ) + (M : ℝ))) * (G.val (L + M) s - G.limitVal s) -
            (tailWeight w r - c * ((L : ℝ) + (M : ℝ))) * G.limitVal s := by ring
      rw [show c * (((L : ℝ) + (M : ℝ)) * G.val (L + M) s) - tailWeight w r * G.limitVal s =
          c * ((L : ℝ) + (M : ℝ)) * G.val (L + M) s - tailWeight w r * G.limitVal s by ring,
        hrew]
      have hb1 : |(c * ((L : ℝ) + (M : ℝ))) * (G.val (L + M) s - G.limitVal s)| ≤
          tailWeight w r * δ := by
        have hpos_cLM : 0 ≤ c * ((L : ℝ) + (M : ℝ)) := by positivity
        rw [abs_mul, abs_of_nonneg hpos_cLM]
        have hcLM_le : c * ((L : ℝ) + (M : ℝ)) ≤ tailWeight w r := by linarith [happrox.1, hSdiff]
        exact mul_le_mul hcLM_le (hNδ (L + M) hLM_ge s) (abs_nonneg _)
          (le_trans hpos_cLM hcLM_le)
      have hb2 : |(tailWeight w r - c * ((L : ℝ) + (M : ℝ))) * G.limitVal s| ≤ c * G.bound := by
        rw [hSdiff, abs_mul, abs_of_nonneg happrox.1]
        exact mul_le_mul (le_of_lt happrox.2) (G.abs_limitVal_le s) (abs_nonneg _) (le_of_lt hc_pos)
      exact (abs_sub _ _).trans (add_le_add hb1 hb2)
    -- Combine the three terms
    refine supNorm_le (fun s => ?_)
    rw [hU_step]
    have htri : |c * R.Ψ^[L] f1 s - tailWeight w r * G.limitVal s| ≤
        c * |R.Ψ^[L] f1 s - R.Ψ^[L] f2 s| +
        c * |R.Ψ^[L] f2 s - R.Ψ^[L] f3 s| +
        |c * R.Ψ^[L] f3 s - tailWeight w r * G.limitVal s| := by
      have h1 : c * R.Ψ^[L] f1 s - tailWeight w r * G.limitVal s =
          c * (R.Ψ^[L] f1 s - R.Ψ^[L] f2 s) +
          c * (R.Ψ^[L] f2 s - R.Ψ^[L] f3 s) +
          (c * R.Ψ^[L] f3 s - tailWeight w r * G.limitVal s) := by ring
      rw [h1]
      calc |c * (R.Ψ^[L] f1 s - R.Ψ^[L] f2 s) + c * (R.Ψ^[L] f2 s - R.Ψ^[L] f3 s) +
              (c * R.Ψ^[L] f3 s - tailWeight w r * G.limitVal s)|
          ≤ |c * (R.Ψ^[L] f1 s - R.Ψ^[L] f2 s) + c * (R.Ψ^[L] f2 s - R.Ψ^[L] f3 s)| +
              |c * R.Ψ^[L] f3 s - tailWeight w r * G.limitVal s| := abs_add_le _ _
        _ ≤ |c * (R.Ψ^[L] f1 s - R.Ψ^[L] f2 s)| + |c * (R.Ψ^[L] f2 s - R.Ψ^[L] f3 s)| +
              |c * R.Ψ^[L] f3 s - tailWeight w r * G.limitVal s| := by
            gcongr; exact abs_add_le _ _
        _ = c * |R.Ψ^[L] f1 s - R.Ψ^[L] f2 s| + c * |R.Ψ^[L] f2 s - R.Ψ^[L] f3 s| +
              |c * R.Ψ^[L] f3 s - tailWeight w r * G.limitVal s| := by
            simp only [abs_mul, abs_of_pos hc_pos]
    have hsum3 := htri.trans (add_le_add (add_le_add (hterm1 s) (hterm2 s)) (hterm3 s))
    have hcC : 2 * (c * G.bound) = 2 * w rf * G.bound / (L : ℝ) := by
      dsimp only [c]; ring
    linarith
  -- Sum the inductive step from r = 0 to K - 2
  have hsum_step : ∀ j : ℕ, j ≤ K - 1 →
      E (K - 1 - j) ≤ tailWeight w (K - 1) * δ +
        ∑ i ∈ Finset.range j,
          (2 * w ⟨K - 1 - (i + 1), by omega⟩ * G.bound / (L : ℝ) +
            (tailWeight w (K - 1 - (i + 1)) + tailWeight w (K - 1 - i)) * δ) := by
    intro j hj
    induction j with
    | zero => simpa only [Nat.sub_zero, Finset.sum_range_zero, add_zero] using hEK1
    | succ j ih =>
      have hj' : j ≤ K - 1 := by omega
      have hih := ih hj'
      have hlt : K - 1 - (j + 1) + 1 < K := by omega
      have hst := hstep (K - 1 - (j + 1)) hlt
      have heq1 : K - 1 - (j + 1) + 1 = K - 1 - j := by omega
      rw [heq1] at hst
      rw [Finset.sum_range_succ]
      linarith
  have hE0 := hsum_step (K - 1) le_rfl
  rw [Nat.sub_self] at hE0
  -- Bound each sum cleanly using S_r <= 5/4
  have hterm_le : ∀ i ∈ Finset.range (K - 1),
      2 * w ⟨K - 1 - (i + 1), by omega⟩ * G.bound / (L : ℝ) +
        (tailWeight w (K - 1 - (i + 1)) + tailWeight w (K - 1 - i)) * δ ≤
      2 * w ⟨K - 1 - (i + 1), by omega⟩ * G.bound / (L : ℝ) + (5 / 2 : ℝ) * δ := by
    intro i _
    have h1 := tailWeight_le_five_fourths hK hu (K - 1 - (i + 1))
    have h2 := tailWeight_le_five_fourths hK hu (K - 1 - i)
    nlinarith
  have hsum_bound := Finset.sum_le_sum hterm_le
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_bound
  have hw_sum_le : ∑ i ∈ Finset.range (K - 1),
      2 * w ⟨K - 1 - (i + 1), by omega⟩ * G.bound / (L : ℝ) ≤
      2 * tailWeight w 0 * G.bound / (L : ℝ) := by
    have hpull : ∑ i ∈ Finset.range (K - 1),
        2 * w ⟨K - 1 - (i + 1), by omega⟩ * G.bound / (L : ℝ) =
        (2 * G.bound / (L : ℝ)) * ∑ i ∈ Finset.range (K - 1), w ⟨K - 1 - (i + 1), by omega⟩ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_); ring
    rw [hpull]
    have hsumw : ∑ i ∈ Finset.range (K - 1), w ⟨K - 1 - (i + 1), by omega⟩ ≤ tailWeight w 0 := by
      rw [tailWeight_zero]
      have hinj : ∀ i₁ ∈ Finset.range (K - 1), ∀ i₂ ∈ Finset.range (K - 1),
          (⟨K - 1 - (i₁ + 1), by omega⟩ : Fin K) = ⟨K - 1 - (i₂ + 1), by omega⟩ → i₁ = i₂ := by
        intro i₁ hi₁ i₂ hi₂ heq
        have h1 := Finset.mem_range.mp hi₁
        have h2 := Finset.mem_range.mp hi₂
        have hval := congrArg Fin.val heq
        dsimp only at hval
        omega
      let img := (Finset.range (K - 1)).attach.image
        (fun x => (⟨K - 1 - (x.1 + 1), by have := Finset.mem_range.mp x.2; omega⟩ : Fin K))
      have h1 : ∑ i ∈ Finset.range (K - 1), w ⟨K - 1 - (i + 1), by omega⟩ =
          ∑ j ∈ img, w j := by
        rw [Finset.sum_image (fun x _ y _ heq => Subtype.ext (hinj x.1 x.2 y.1 y.2 heq))]
        rw [← Finset.sum_attach (Finset.range (K - 1))
          (fun i => w ⟨K - 1 - (i + 1), by omega⟩)]
      rw [h1]
      exact Finset.sum_le_univ_sum_of_nonneg (fun j => le_of_lt (blockWeight_pos hK hu j))
    have hCnn0 := G.bound_nonneg
    have hcoeff_nn : 0 ≤ 2 * G.bound / (L : ℝ) := by positivity
    calc (2 * G.bound / (L : ℝ)) * ∑ i ∈ Finset.range (K - 1), w ⟨K - 1 - (i + 1), by omega⟩
        ≤ (2 * G.bound / (L : ℝ)) * tailWeight w 0 := mul_le_mul_of_nonneg_left hsumw hcoeff_nn
      _ = 2 * tailWeight w 0 * G.bound / (L : ℝ) := by ring
  have hS0_le := tailWeight_le_five_fourths hK hu 0
  have hSK_le := tailWeight_le_five_fourths hK hu (K - 1)
  have hC_bound : 2 * tailWeight w 0 * G.bound / (L : ℝ) ≤ 3 * G.bound / (L : ℝ) := by
    have hCnn : 0 ≤ G.bound / (L : ℝ) := div_nonneg G.bound_nonneg (le_of_lt hLpos)
    have : 2 * tailWeight w 0 * G.bound / (L : ℝ) = (2 * tailWeight w 0) * (G.bound / (L : ℝ)) := by ring
    rw [this]
    have : 3 * G.bound / (L : ℝ) = 3 * (G.bound / (L : ℝ)) := by ring
    rw [this]
    nlinarith
  have hKcast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
  have hE0_eq : E 0 = supNorm (fun s =>
      shapleyBackward R.Ψ (K * L) (blockStageWeights u L) (K * L) s -
        tailWeight (blockWeight u) 0 * G.limitVal s) := by
    simp only [E, U, Nat.sub_zero, w, θ]
  rw [← hE0_eq]
  rw [hKcast] at hsum_bound
  have hE0_split : E 0 ≤ tailWeight w (K - 1) * δ +
      (∑ x ∈ Finset.range (K - 1), 2 * w ⟨K - 1 - (x + 1), by omega⟩ * G.bound / (L : ℝ) +
       ∑ x ∈ Finset.range (K - 1), (tailWeight w (K - 1 - (x + 1)) + tailWeight w (K - 1 - x)) * δ) := by
    simpa only [Finset.sum_add_distrib] using hE0
  nlinarith

-- Corollary of Lemma 4: existence of delta-optimal strategy guaranteeing weighted block payoff
theorem block_weighted_guarantee_ROp {S Strat1 Strat2 Ω : Type*}
    [Nonempty S] [Nonempty Strat1] [Nonempty Strat2] [MeasurableSpace Ω]
    (G : RepeatedGame S Strat1 Strat2 Ω) (R : ROpStructure G)
    {K L Nδ : ℕ} {δ : ℝ} {u : Fin K → ℝ}
    (hK : 2 ≤ K) (hδ : 0 < δ) (hN1 : 1 ≤ Nδ)
    (hNδ : ∀ m ≥ Nδ, ∀ x : S, |G.val m x - G.limitVal x| ≤ δ)
    (hL : 3 * Nδ + 3 ≤ L) (hu : l1Norm u = 1) (s : S) :
    ∃ σ : Strat1, ∀ τ : Strat2,
      tailWeight (blockWeight u) 0 * G.limitVal s -
        (3 * G.bound / (L : ℝ) + 5 * (K : ℝ) * δ) ≤
      ∑ j : Fin K, blockWeight u j * G.blockAvg L s σ τ j.1 := by
  have hL1 : 1 ≤ L := by omega
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hKL1 : 1 ≤ K * L := by
    have : 2 * 1 ≤ K * L := Nat.mul_le_mul hK hL1
    omega
  have hθ_pos : ∀ m < K * L, 0 < blockStageWeights u L m := by
    intro m hm
    have hdiv : m / L < K := (Nat.div_lt_iff_lt_mul (by omega : 0 < L)).mpr (by simpa [Nat.mul_comm] using hm)
    unfold blockStageWeights
    simp only [hdiv, ↓reduceDIte]
    exact div_pos (blockWeight_pos hK hu ⟨m / L, hdiv⟩) hLpos
  have hval := R.weighted_recursion (K * L) hKL1 (blockStageWeights u L) hθ_pos s
  obtain ⟨σ, hσ⟩ := hval.1 δ hδ
  have hbound := block_weighted_value_bound_ROp G R hK hδ hN1 hNδ hL hu
  have hbdd : ∃ B, ∀ x,
      |shapleyBackward R.Ψ (K * L) (blockStageWeights u L) (K * L) x -
        tailWeight (blockWeight u) 0 * G.limitVal x| ≤ B := by
    obtain ⟨B1, hB1⟩ := R.V_bdd _ (shapleyBackward_mem R (K * L) (blockStageWeights u L) (K * L))
    obtain ⟨B2, hB2⟩ := R.V_bdd _ (R.V_smul (tailWeight (blockWeight u) 0) G.limitVal R.V_limitVal)
    exact ⟨B1 + B2, fun x => (abs_sub _ _).trans (add_le_add (hB1 x) (hB2 x))⟩
  have hdiff_s := (abs_le_supNorm hbdd s).trans hbound
  have hKge : (2 : ℝ) ≤ K := by exact_mod_cast hK
  refine ⟨σ, fun τ => ?_⟩
  have h1 := hσ τ
  rw [weightedPayoff_blockStageWeights G hL1 u s σ τ] at h1
  have h2 := (abs_le.mp hdiff_s).1
  nlinarith

-- Helper algebra for Lemma 5 pointwise block step (keeps nlinarith context tiny and fast)
private lemma rstoc_block_step_algebra
    {c L M wr Sr Sr1 C δ F Vnext Vx : ℝ}
    (hc_pos : 0 < c) (hδ : 0 < δ) (hC : 0 ≤ C) (hL_pos : 0 < L)
    (hcL_eq : c * L = wr) (hS_step : Sr = wr + Sr1)
    (happrox1 : 0 ≤ Sr1 - c * M) (happrox2 : Sr1 - c * M < c)
    (hcore : (L + M) * (Vx - 4 * δ) ≤ F + M * Vnext)
    (hdiff_v_ge : -(2 * C) ≤ Vnext - Vx) :
    -4 * Sr * δ - 2 * wr * C / L ≤ c * F + Sr1 * Vnext - Sr * Vx := by
  have hmul_c : c * ((L + M) * (Vx - 4 * δ)) ≤ c * (F + M * Vnext) :=
    mul_le_mul_of_nonneg_left hcore (le_of_lt hc_pos)
  have hcLM_le : c * (L + M) ≤ Sr := by linarith
  have hpert1 : (Sr1 - c * M) * (-(2 * C)) ≤ (Sr1 - c * M) * (Vnext - Vx) :=
    mul_le_mul_of_nonneg_left hdiff_v_ge happrox1
  have hpert2 : -(2 * c * C) ≤ (Sr1 - c * M) * (-(2 * C)) := by nlinarith
  have hwrC : 2 * c * C = 2 * wr * C / L := by
    have : c = wr / L := by
      rw [eq_div_iff (ne_of_gt hL_pos)]
      exact hcL_eq
    rw [this]; ring
  have h4S : -4 * Sr * δ ≤ -4 * (c * (L + M)) * δ := by nlinarith
  have hid : c * F + Sr1 * Vnext - Sr * Vx =
      (c * (F + M * Vnext) - c * (L + M) * Vx) + (Sr1 - c * M) * (Vnext - Vx) := by
    calc c * F + Sr1 * Vnext - Sr * Vx
        = c * F + Sr1 * Vnext - (wr + Sr1) * Vx := by rw [hS_step]
      _ = c * F + Sr1 * Vnext - (c * L + Sr1) * Vx := by rw [← hcL_eq]
      _ = (c * (F + M * Vnext) - c * (L + M) * Vx) + (Sr1 - c * M) * (Vnext - Vx) := by ring
  rw [hid]
  have hfirst : -4 * (c * (L + M)) * δ ≤ c * (F + M * Vnext) - c * (L + M) * Vx := by linarith
  linarith

-- Section 5: Framework (R-Stoc) and Lemma 5 (Direct Block-Concatenation Bound)

structure RStocStructure {S Strat1 Strat2 Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    (G : RepeatedGame S Strat1 Strat2 Ω) (MixIdx : Type*) [MeasurableSpace MixIdx] where
  state : ℕ → Ω → S
  state_measurable : ∀ m, Measurable (state m)
  state_init : ∀ s σ τ, ∀ᵐ ω ∂(G.law s σ τ), state 0 ω = s
  val_measurable : ∀ (m : ℕ), 1 ≤ m → Measurable (G.val m)
  behStrat2 : Set Strat2
  behOf : MixIdx → Strat2
  behOf_mem : ∀ ξ, behOf ξ ∈ behStrat2
  mixLaw : Strat2 → Measure MixIdx
  mixLaw_prob : ∀ τ, IsProbabilityMeasure (mixLaw τ)
  mix_stageExp : ∀ s σ τ m,
    Integrable (fun ξ => G.stageExp s σ (behOf ξ) m) (mixLaw τ) ∧
    G.stageExp s σ τ m = ∫ ξ, G.stageExp s σ (behOf ξ) m ∂(mixLaw τ)
  σ_sel : ℕ → ℝ → S → Strat1
  τ_sel : ℕ → ℝ → S → Strat2
  σ_sel_opt : ∀ (m : ℕ), 1 ≤ m → ∀ δ > 0, ∀ x : S, G.IsEpsOpt1 m x δ (σ_sel m δ x)
  τ_sel_beh : ∀ (m : ℕ), 1 ≤ m → ∀ δ > 0, ∀ x : S, τ_sel m δ x ∈ behStrat2
  τ_sel_opt : ∀ (m : ℕ), 1 ≤ m → ∀ δ > 0, ∀ x : S, G.IsEpsOpt2 m x δ (τ_sel m δ x)
  tailSwitch : ∀ (σ : Strat1) (τ : Strat2), τ ∈ behStrat2 → ∀ (x : S) (L M : ℕ), 1 ≤ L → 1 ≤ M →
    ∀ δ > 0, ∃ (τ_tilde : Strat2) (cont1 : Ω → Strat1),
      (∫ ω, (∑ m ∈ Finset.range L, G.stagePayoff m ω) ∂(G.law x σ τ_tilde) =
        ∫ ω, (∑ m ∈ Finset.range L, G.stagePayoff m ω) ∂(G.law x σ τ)) ∧
      (∀ g : S → ℝ, Measurable g → (∃ B, ∀ y, |g y| ≤ B) →
        ∫ ω, g (state L ω) ∂(G.law x σ τ_tilde) = ∫ ω, g (state L ω) ∂(G.law x σ τ)) ∧
      Integrable (fun ω =>
        ∫ ω', (∑ m ∈ Finset.range M, G.stagePayoff m ω')
          ∂(G.law (state L ω) (cont1 ω) (τ_sel M δ (state L ω)))) (G.law x σ τ_tilde) ∧
      (∫ ω, (∑ m ∈ Finset.range M, G.stagePayoff (L + m) ω) ∂(G.law x σ τ_tilde) =
        ∫ ω, (∫ ω', (∑ m ∈ Finset.range M, G.stagePayoff m ω')
          ∂(G.law (state L ω) (cont1 ω) (τ_sel M δ (state L ω)))) ∂(G.law x σ τ_tilde))
  blockConcat : ∀ (K L : ℕ), 2 ≤ K → 1 ≤ L → ∀ δ > 0, ∀ (M : Fin K → ℕ),
    ∃ σ_cat : Strat1, ∀ (s : S) (τ : Strat2), τ ∈ behStrat2 → ∀ r : Fin K,
      ∃ cont2 : Ω → Strat2, (∀ ω, cont2 ω ∈ behStrat2) ∧
      Integrable (fun ω =>
        ∫ ω', (∑ m ∈ Finset.range L, G.stagePayoff m ω')
          ∂(G.law (state (r.1 * L) ω) (σ_sel (L + M r) δ (state (r.1 * L) ω)) (cont2 ω)))
        (G.law s σ_cat τ) ∧
      (∫ ω, (∑ m ∈ Finset.range L, G.stagePayoff (r.1 * L + m) ω) ∂(G.law s σ_cat τ) =
        ∫ ω, (∫ ω', (∑ m ∈ Finset.range L, G.stagePayoff m ω')
          ∂(G.law (state (r.1 * L) ω) (σ_sel (L + M r) δ (state (r.1 * L) ω)) (cont2 ω)))
          ∂(G.law s σ_cat τ)) ∧
      (∀ g : S → ℝ, Measurable g → (∃ B, ∀ y, |g y| ≤ B) →
        Integrable (fun ω =>
          ∫ ω', g (state L ω')
            ∂(G.law (state (r.1 * L) ω) (σ_sel (L + M r) δ (state (r.1 * L) ω)) (cont2 ω)))
          (G.law s σ_cat τ) ∧
        ∫ ω, g (state ((r.1 + 1) * L) ω) ∂(G.law s σ_cat τ) =
          ∫ ω, (∫ ω', g (state L ω')
            ∂(G.law (state (r.1 * L) ω) (σ_sel (L + M r) δ (state (r.1 * L) ω)) (cont2 ω)))
            ∂(G.law s σ_cat τ))

lemma RStocStructure.limitVal_measurable {S Strat1 Strat2 Ω MixIdx : Type*}
    [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace MixIdx]
    {G : RepeatedGame S Strat1 Strat2 Ω} (RS : RStocStructure G MixIdx) :
    Measurable G.limitVal := by
  refine measurable_of_tendsto_metrizable (f := fun k : ℕ => G.val (k + 1))
    (fun k => RS.val_measurable (k + 1) (Nat.succ_le_succ (Nat.zero_le k))) ?_
  rw [tendsto_pi_nhds]
  intro s
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, _hN1, hN⟩ := G.regular (ε / 2) (by linarith)
  refine ⟨N, fun k hk => ?_⟩
  rw [Real.dist_eq]
  have h1 := hN (k + 1) (by omega) s
  linarith

-- Lemma 5: Direct Block-Concatenation Bound under Framework (R-Stoc)
theorem block_concatenation_bound_RStoc {S Strat1 Strat2 Ω MixIdx : Type*}
    [Nonempty Strat1] [Nonempty Strat2]
    [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace MixIdx]
    (G : RepeatedGame S Strat1 Strat2 Ω) (RS : RStocStructure G MixIdx)
    {K L Nδ : ℕ} {δ : ℝ} {u : Fin K → ℝ}
    (hK : 2 ≤ K) (hδ : 0 < δ) (hN1 : 1 ≤ Nδ)
    (hNδ : ∀ m ≥ Nδ, ∀ x : S, |G.val m x - G.limitVal x| ≤ δ)
    (hL : 3 * Nδ + 3 ≤ L) (hu : l1Norm u = 1) :
    ∃ σ_u : Strat1, ∀ (s : S) (τ : Strat2),
      tailWeight (blockWeight u) 0 * G.limitVal s -
        (3 * G.bound / (L : ℝ) + 5 * (K : ℝ) * δ) ≤
      ∑ j : Fin K, blockWeight u j * G.blockAvg L s σ_u τ j.1 := by
  have hL1 : 1 ≤ L := by omega
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  let w := blockWeight u
  let M : Fin K → ℕ := fun r => if r.1 + 1 < K then blockTailHorizon u L r else 0
  obtain ⟨σ_u, hcat⟩ := RS.blockConcat K L hK hL1 δ hδ M
  have hv_meas : Measurable G.limitVal := RS.limitVal_measurable
  have hv_bdd : ∃ B, ∀ y, |G.limitVal y| ≤ B := ⟨G.bound, G.abs_limitVal_le⟩
  -- Helper: any bounded measurable g composed with RS.state k is integrable
  have hg_int : ∀ (s : S) (σ : Strat1) (τ : Strat2) (k : ℕ) (g : S → ℝ),
      Measurable g → (∃ B, ∀ y, |g y| ≤ B) →
      Integrable (fun ω => g (RS.state k ω)) (G.law s σ τ) := by
    intro s σ τ k g hg ⟨B, hB⟩
    haveI := G.law_prob s σ τ
    exact Integrable.of_bound (hg.comp (RS.state_measurable k)).aestronglyMeasurable B
      (ae_of_all _ (fun ω => by simpa only [Real.norm_eq_abs] using hB (RS.state k ω)))
  -- Step 1: Prove the bound for every behavioral opponent strategy τ ∈ RS.behStrat2
  have hbeh : ∀ (s : S) (τ : Strat2), τ ∈ RS.behStrat2 →
      tailWeight w 0 * G.limitVal s -
        (3 * G.bound / (L : ℝ) + 5 * (K : ℝ) * δ) ≤
      ∑ j : Fin K, w j * G.blockAvg L s σ_u τ j.1 := by
    intro s τ hτ_beh
    haveI := G.law_prob s σ_u τ
    -- Per-block telescoping inequality for r : Fin K
    have hblock_ineq : ∀ r : Fin K,
        w r * G.blockAvg L s σ_u τ r.1 +
          tailWeight w (r.1 + 1) * (∫ ω, G.limitVal (RS.state ((r.1 + 1) * L) ω) ∂(G.law s σ_u τ)) -
          tailWeight w r.1 * (∫ ω, G.limitVal (RS.state (r.1 * L) ω) ∂(G.law s σ_u τ)) ≥
        -4 * tailWeight w r.1 * δ - 2 * w r * G.bound / (L : ℝ) := by
      intro r
      obtain ⟨cont2, hcont2_beh, hpay_int, hpay_eq, htrans⟩ := hcat s τ hτ_beh r
      obtain ⟨hv_trans_int, hv_trans_eq⟩ := htrans G.limitVal hv_meas hv_bdd
      have hv_start_int : Integrable (fun ω => G.limitVal (RS.state (r.1 * L) ω)) (G.law s σ_u τ) :=
        hg_int s σ_u τ (r.1 * L) G.limitVal hv_meas hv_bdd
      by_cases hr : r.1 + 1 < K
      · -- Block r < K - 1
        have hMr_eq : M r = blockTailHorizon u L r := by simp [M, hr]
        have hMr_ge : Nδ ≤ M r := by rw [hMr_eq]; exact blockTailHorizon_ge hK hu hL r hr
        have hMr1 : 1 ≤ M r := le_trans hN1 hMr_ge
        have hLMr_ge : Nδ ≤ L + M r := by omega
        have hLMr1 : 1 ≤ L + M r := by omega
        have hLMr_pos : (0 : ℝ) < (L + M r : ℕ) := by exact_mod_cast (by omega : 0 < L + M r)
        have hMr_pos : (0 : ℝ) < M r := by exact_mod_cast (by omega : 0 < M r)
        let c : ℝ := w r / (L : ℝ)
        have hc_pos : 0 < c := div_pos (blockWeight_pos hK hu r) hLpos
        have happrox := blockTailHorizon_approx hK hL1 hu r
        rw [← hMr_eq] at happrox
        have hS_step : tailWeight w r.1 = w r + tailWeight w (r.1 + 1) :=
          tailWeight_step w r.1 r.2
        have hvm_meas : Measurable (G.val (M r)) := RS.val_measurable (M r) hMr1
        have hvm_bdd : ∃ B, ∀ y, |G.val (M r) y| ≤ B := ⟨G.bound, G.abs_val_le (M r) hMr1⟩
        -- Pointwise inequality for every ω : Ω
        have hpt : ∀ ω : Ω,
            -4 * tailWeight w r.1 * δ - 2 * w r * G.bound / (L : ℝ) ≤
            c * (∫ ω', (∑ m ∈ Finset.range L, G.stagePayoff m ω')
              ∂(G.law (RS.state (r.1 * L) ω) (RS.σ_sel (L + M r) δ (RS.state (r.1 * L) ω)) (cont2 ω))) +
            tailWeight w (r.1 + 1) * (∫ ω', G.limitVal (RS.state L ω')
              ∂(G.law (RS.state (r.1 * L) ω) (RS.σ_sel (L + M r) δ (RS.state (r.1 * L) ω)) (cont2 ω))) -
            tailWeight w r.1 * G.limitVal (RS.state (r.1 * L) ω) := by
          intro ω
          let x : S := RS.state (r.1 * L) ω
          let σ1 : Strat1 := RS.σ_sel (L + M r) δ x
          let τ2 : Strat2 := cont2 ω
          haveI := G.law_prob x σ1 τ2
          obtain ⟨τ_tilde, cont1, hfirst, hstate, htail_int, htail_eq⟩ :=
            RS.tailSwitch σ1 τ2 (hcont2_beh ω) x L (M r) hL1 hMr1 δ hδ
          haveI := G.law_prob x σ1 τ_tilde
          -- Player 1 delta-optimality in G_{L + M r}(x) against τ_tilde
          have hopt1 := RS.σ_sel_opt (L + M r) hLMr1 δ hδ x τ_tilde
          unfold RepeatedGame.avgPayoff at hopt1
          have hsum_split :
              ∫ ω', (∑ m ∈ Finset.range (L + M r), G.stagePayoff m ω') ∂(G.law x σ1 τ_tilde) =
              (∫ ω', (∑ m ∈ Finset.range L, G.stagePayoff m ω') ∂(G.law x σ1 τ_tilde)) +
              (∫ ω', (∑ m ∈ Finset.range (M r), G.stagePayoff (L + m) ω') ∂(G.law x σ1 τ_tilde)) := by
            simp_rw [Finset.sum_range_add]
            exact integral_add
              (integrable_finset_sum _ (fun m _ => G.stagePayoff_integrable x σ1 τ_tilde m))
              (integrable_finset_sum _ (fun m _ => G.stagePayoff_integrable x σ1 τ_tilde (L + m)))
          -- Upper bound the tail M r stages via Player 2's selector delta-optimality
          have htail_upper :
              ∫ ω', (∑ m ∈ Finset.range (M r), G.stagePayoff (L + m) ω') ∂(G.law x σ1 τ_tilde) ≤
              (M r : ℝ) * (∫ ω', G.val (M r) (RS.state L ω') ∂(G.law x σ1 τ2) + δ) := by
            rw [htail_eq]
            have hinner_le : ∀ ω',
                ∫ ω'', (∑ m ∈ Finset.range (M r), G.stagePayoff m ω'')
                  ∂(G.law (RS.state L ω') (cont1 ω') (RS.τ_sel (M r) δ (RS.state L ω'))) ≤
                (M r : ℝ) * (G.val (M r) (RS.state L ω') + δ) := by
              intro ω'
              have hopt2 := RS.τ_sel_opt (M r) hMr1 δ hδ (RS.state L ω') (cont1 ω')
              unfold RepeatedGame.avgPayoff at hopt2
              have hmul : (1 / (M r : ℝ)) * (∫ ω'', (∑ m ∈ Finset.range (M r), G.stagePayoff m ω'')
                  ∂(G.law (RS.state L ω') (cont1 ω') (RS.τ_sel (M r) δ (RS.state L ω')))) ≤
                  G.val (M r) (RS.state L ω') + δ := hopt2
              have hmul' := mul_le_mul_of_nonneg_left hmul (le_of_lt hMr_pos)
              have : (M r : ℝ) * ((1 / (M r : ℝ)) *
                  ∫ ω'', (∑ m ∈ Finset.range (M r), G.stagePayoff m ω'')
                    ∂(G.law (RS.state L ω') (cont1 ω') (RS.τ_sel (M r) δ (RS.state L ω')))) =
                  ∫ ω'', (∑ m ∈ Finset.range (M r), G.stagePayoff m ω'')
                    ∂(G.law (RS.state L ω') (cont1 ω') (RS.τ_sel (M r) δ (RS.state L ω'))) := by
                field_simp [ne_of_gt hMr_pos]
              linarith
            have hbound_int : Integrable (fun ω' => (M r : ℝ) * (G.val (M r) (RS.state L ω') + δ))
                (G.law x σ1 τ_tilde) :=
              ((hg_int x σ1 τ_tilde L (G.val (M r)) hvm_meas hvm_bdd).add
                (integrable_const δ)).const_mul (M r : ℝ)
            calc ∫ ω', (∫ ω'', (∑ m ∈ Finset.range (M r), G.stagePayoff m ω'')
                    ∂(G.law (RS.state L ω') (cont1 ω') (RS.τ_sel (M r) δ (RS.state L ω'))))
                    ∂(G.law x σ1 τ_tilde)
                ≤ ∫ ω', (M r : ℝ) * (G.val (M r) (RS.state L ω') + δ) ∂(G.law x σ1 τ_tilde) :=
                  integral_mono htail_int hbound_int hinner_le
              _ = (M r : ℝ) * (∫ ω', G.val (M r) (RS.state L ω') ∂(G.law x σ1 τ_tilde) + δ) := by
                  rw [integral_const_mul,
                    integral_add (hg_int x σ1 τ_tilde L (G.val (M r)) hvm_meas hvm_bdd)
                      (integrable_const δ)]
                  simp
              _ = (M r : ℝ) * (∫ ω', G.val (M r) (RS.state L ω') ∂(G.law x σ1 τ2) + δ) := by
                  rw [hstate (G.val (M r)) hvm_meas hvm_bdd]
          -- Replace v_{M r} by v + δ inside the integral
          have hvm_to_v :
              ∫ ω', G.val (M r) (RS.state L ω') ∂(G.law x σ1 τ2) ≤
              (∫ ω', G.limitVal (RS.state L ω') ∂(G.law x σ1 τ2)) + δ := by
            have h1 : ∀ ω', G.val (M r) (RS.state L ω') ≤ G.limitVal (RS.state L ω') + δ :=
              fun ω' => by linarith [(abs_le.mp (hNδ (M r) hMr_ge (RS.state L ω'))).2]
            calc ∫ ω', G.val (M r) (RS.state L ω') ∂(G.law x σ1 τ2)
                ≤ ∫ ω', (G.limitVal (RS.state L ω') + δ) ∂(G.law x σ1 τ2) :=
                  integral_mono (hg_int x σ1 τ2 L (G.val (M r)) hvm_meas hvm_bdd)
                    ((hg_int x σ1 τ2 L G.limitVal hv_meas hv_bdd).add (integrable_const δ)) h1
              _ = (∫ ω', G.limitVal (RS.state L ω') ∂(G.law x σ1 τ2)) + δ := by
                  rw [integral_add (hg_int x σ1 τ2 L G.limitVal hv_meas hv_bdd)
                    (integrable_const δ)]
                  simp
          -- Combine everything algebraically
          have htotal_ge : ((L + M r : ℕ) : ℝ) * (G.val (L + M r) x - δ) ≤
              (∫ ω', (∑ m ∈ Finset.range L, G.stagePayoff m ω') ∂(G.law x σ1 τ2)) +
              (M r : ℝ) * ((∫ ω', G.limitVal (RS.state L ω') ∂(G.law x σ1 τ2)) + 2 * δ) := by
            have hmul := mul_le_mul_of_nonneg_left hopt1 (le_of_lt hLMr_pos)
            have hcancel : ((L + M r : ℕ) : ℝ) * ((1 / ((L + M r : ℕ) : ℝ)) *
                ∫ ω', (∑ m ∈ Finset.range (L + M r), G.stagePayoff m ω') ∂(G.law x σ1 τ_tilde)) =
                ∫ ω', (∑ m ∈ Finset.range (L + M r), G.stagePayoff m ω') ∂(G.law x σ1 τ_tilde) := by
              field_simp [ne_of_gt hLMr_pos]
            rw [hcancel, hsum_split, hfirst] at hmul
            nlinarith
          have hvLMr_ge : G.limitVal x - δ ≤ G.val (L + M r) x := by
            linarith [(abs_le.mp (hNδ (L + M r) hLMr_ge x)).1]
          have hcore : ((L : ℝ) + (M r : ℝ)) * (G.limitVal x - 4 * δ) ≤
              (∫ ω', (∑ m ∈ Finset.range L, G.stagePayoff m ω') ∂(G.law x σ1 τ2)) +
              (M r : ℝ) * (∫ ω', G.limitVal (RS.state L ω') ∂(G.law x σ1 τ2)) := by
            rw [Nat.cast_add] at htotal_ge
            have hLMr_nn : 0 ≤ (L : ℝ) + (M r : ℝ) := by positivity
            have hMr_nn : 0 ≤ (M r : ℝ) := Nat.cast_nonneg (M r)
            have h1 : ((L : ℝ) + (M r : ℝ)) * (G.limitVal x - 2 * δ) ≤
                ((L : ℝ) + (M r : ℝ)) * (G.val (L + M r) x - δ) :=
              mul_le_mul_of_nonneg_left (by linarith) hLMr_nn
            have h2 : (M r : ℝ) * (2 * δ) ≤ ((L : ℝ) + (M r : ℝ)) * (2 * δ) := by
              nlinarith
            linarith
          have hcL_eq : c * (L : ℝ) = w r := div_mul_cancel₀ _ (ne_of_gt hLpos)
          have hEv_abs : |∫ ω', G.limitVal (RS.state L ω') ∂(G.law x σ1 τ2)| ≤ G.bound := by
            calc |∫ ω', G.limitVal (RS.state L ω') ∂(G.law x σ1 τ2)|
                ≤ ∫ ω', |G.limitVal (RS.state L ω')| ∂(G.law x σ1 τ2) := abs_integral_le_integral_abs
              _ ≤ ∫ _ω', G.bound ∂(G.law x σ1 τ2) :=
                  integral_mono (hg_int x σ1 τ2 L G.limitVal hv_meas hv_bdd).abs
                    (integrable_const G.bound) (fun ω' => G.abs_limitVal_le (RS.state L ω'))
              _ = G.bound := by simp
          have hdiff_v_ge : -(2 * G.bound) ≤
              (∫ ω', G.limitVal (RS.state L ω') ∂(G.law x σ1 τ2)) - G.limitVal x := by
            have h1 := (abs_le.mp hEv_abs).1
            have h2 := (abs_le.mp (G.abs_limitVal_le x)).2
            linarith
          exact rstoc_block_step_algebra hc_pos hδ G.bound_nonneg hLpos hcL_eq hS_step
            happrox.1 happrox.2 hcore hdiff_v_ge
        -- Integrate hpt over ω with respect to G.law s σ_u τ
        let F1 : Ω → ℝ := fun ω =>
          c * (∫ ω', (∑ m ∈ Finset.range L, G.stagePayoff m ω')
            ∂(G.law (RS.state (r.1 * L) ω) (RS.σ_sel (L + M r) δ (RS.state (r.1 * L) ω)) (cont2 ω)))
        let F2 : Ω → ℝ := fun ω =>
          tailWeight w (r.1 + 1) * (∫ ω', G.limitVal (RS.state L ω')
            ∂(G.law (RS.state (r.1 * L) ω) (RS.σ_sel (L + M r) δ (RS.state (r.1 * L) ω)) (cont2 ω)))
        let F3 : Ω → ℝ := fun ω =>
          tailWeight w r.1 * G.limitVal (RS.state (r.1 * L) ω)
        have hF1_int : Integrable F1 (G.law s σ_u τ) := hpay_int.const_mul c
        have hF2_int : Integrable F2 (G.law s σ_u τ) := hv_trans_int.const_mul (tailWeight w (r.1 + 1))
        have hF3_int : Integrable F3 (G.law s σ_u τ) := hv_start_int.const_mul (tailWeight w r.1)
        have hint : ∫ _ω, (-4 * tailWeight w r.1 * δ - 2 * w r * G.bound / (L : ℝ)) ∂(G.law s σ_u τ) ≤
            ∫ ω, (F1 ω + F2 ω - F3 ω) ∂(G.law s σ_u τ) :=
          integral_mono (integrable_const _) ((hF1_int.add hF2_int).sub hF3_int) hpt
        have hsplit_int : ∫ ω, (F1 ω + F2 ω - F3 ω) ∂(G.law s σ_u τ) =
            (∫ ω, F1 ω ∂(G.law s σ_u τ)) + (∫ ω, F2 ω ∂(G.law s σ_u τ)) -
              (∫ ω, F3 ω ∂(G.law s σ_u τ)) := by
          have hF12 : Integrable (fun ω => F1 ω + F2 ω) (G.law s σ_u τ) := hF1_int.add hF2_int
          rw [integral_sub hF12 hF3_int, integral_add hF1_int hF2_int]
        rw [integral_const, smul_eq_mul, MeasureTheory.measureReal_univ_eq_one, one_mul,
          hsplit_int] at hint
        have hI1 : ∫ ω, F1 ω ∂(G.law s σ_u τ) = w r * G.blockAvg L s σ_u τ r.1 := by
          dsimp only [F1]
          rw [integral_const_mul, ← hpay_eq]
          unfold RepeatedGame.blockAvg
          dsimp only [c]; ring
        have hI2 : ∫ ω, F2 ω ∂(G.law s σ_u τ) =
            tailWeight w (r.1 + 1) * ∫ ω, G.limitVal (RS.state ((r.1 + 1) * L) ω) ∂(G.law s σ_u τ) := by
          dsimp only [F2]
          rw [integral_const_mul, ← hv_trans_eq]
        have hI3 : ∫ ω, F3 ω ∂(G.law s σ_u τ) =
            tailWeight w r.1 * ∫ ω, G.limitVal (RS.state (r.1 * L) ω) ∂(G.law s σ_u τ) := by
          dsimp only [F3]
          rw [integral_const_mul]
        rw [hI1, hI2, hI3] at hint
        linarith
      · -- Final block r = K - 1
        have hMr_zero : M r = 0 := by simp [M, hr]
        have hS_next : tailWeight w (r.1 + 1) = 0 :=
          tailWeight_eq_zero_of_ge w (by omega : K ≤ r.1 + 1)
        have hS_curr : tailWeight w r.1 = w r := by
          rw [tailWeight_step w r.1 r.2, hS_next, add_zero]
        have hLN : Nδ ≤ L := by omega
        have hpt : ∀ ω : Ω,
            -2 * w r * δ ≤
            (w r / (L : ℝ)) * (∫ ω', (∑ m ∈ Finset.range L, G.stagePayoff m ω')
              ∂(G.law (RS.state (r.1 * L) ω) (RS.σ_sel (L + M r) δ (RS.state (r.1 * L) ω)) (cont2 ω))) -
            w r * G.limitVal (RS.state (r.1 * L) ω) := by
          intro ω
          have hopt1 := RS.σ_sel_opt L hL1 δ hδ (RS.state (r.1 * L) ω) (cont2 ω)
          unfold RepeatedGame.avgPayoff at hopt1
          have h1 : G.limitVal (RS.state (r.1 * L) ω) - 2 * δ ≤
              (1 / (L : ℝ)) * ∫ ω', (∑ m ∈ Finset.range L, G.stagePayoff m ω')
                ∂(G.law (RS.state (r.1 * L) ω) (RS.σ_sel L δ (RS.state (r.1 * L) ω)) (cont2 ω)) := by
            linarith [(abs_le.mp (hNδ L hLN (RS.state (r.1 * L) ω))).1]
          have hwr_pos := blockWeight_pos hK hu r
          have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hwr_pos)
          rw [hMr_zero, Nat.add_zero]
          have hrew : w r * ((1 / (L : ℝ)) * ∫ ω', (∑ m ∈ Finset.range L, G.stagePayoff m ω')
              ∂(G.law (RS.state (r.1 * L) ω) (RS.σ_sel L δ (RS.state (r.1 * L) ω)) (cont2 ω))) =
              (w r / (L : ℝ)) * ∫ ω', (∑ m ∈ Finset.range L, G.stagePayoff m ω')
                ∂(G.law (RS.state (r.1 * L) ω) (RS.σ_sel L δ (RS.state (r.1 * L) ω)) (cont2 ω)) := by
            ring
          linarith
        let G1 : Ω → ℝ := fun ω =>
          (w r / (L : ℝ)) * (∫ ω', (∑ m ∈ Finset.range L, G.stagePayoff m ω')
            ∂(G.law (RS.state (r.1 * L) ω) (RS.σ_sel (L + M r) δ (RS.state (r.1 * L) ω)) (cont2 ω)))
        let G2 : Ω → ℝ := fun ω => w r * G.limitVal (RS.state (r.1 * L) ω)
        have hG1_int : Integrable G1 (G.law s σ_u τ) := hpay_int.const_mul (w r / (L : ℝ))
        have hG2_int : Integrable G2 (G.law s σ_u τ) := hv_start_int.const_mul (w r)
        have hint : ∫ _ω, (-2 * w r * δ) ∂(G.law s σ_u τ) ≤
            ∫ ω, (G1 ω - G2 ω) ∂(G.law s σ_u τ) :=
          integral_mono (integrable_const _) (hG1_int.sub hG2_int) hpt
        rw [integral_const, smul_eq_mul, MeasureTheory.measureReal_univ_eq_one, one_mul,
          integral_sub hG1_int hG2_int] at hint
        have hI1 : ∫ ω, G1 ω ∂(G.law s σ_u τ) = w r * G.blockAvg L s σ_u τ r.1 := by
          dsimp only [G1]
          rw [integral_const_mul, ← hpay_eq]
          unfold RepeatedGame.blockAvg; ring
        have hI2 : ∫ ω, G2 ω ∂(G.law s σ_u τ) =
            w r * ∫ ω, G.limitVal (RS.state (r.1 * L) ω) ∂(G.law s σ_u τ) := by
          dsimp only [G2]
          rw [integral_const_mul]
        rw [hI1, hI2] at hint
        rw [hS_next, zero_mul, add_zero, hS_curr]
        have hwr_pos := blockWeight_pos hK hu r
        have hCnn0 := G.bound_nonneg
        have hC_nn : 0 ≤ 2 * w r * G.bound / (L : ℝ) := by positivity
        nlinarith
    -- Telescope sum over r : Fin K
    let Φ : ℕ → ℝ := fun r =>
      tailWeight w r * ∫ ω, G.limitVal (RS.state (r * L) ω) ∂(G.law s σ_u τ)
    have hsum_ineq := Finset.sum_le_sum (s := Finset.univ) (fun (r : Fin K) _ => hblock_ineq r)
    have htele : ∑ r : Fin K, (Φ (r.1 + 1) - Φ r.1) = Φ K - Φ 0 := by
      rw [Fin.sum_univ_eq_sum_range (f := fun r => Φ (r + 1) - Φ r)]
      exact Finset.sum_range_sub Φ K
    have hΦK : Φ K = 0 := by
      dsimp only [Φ]
      rw [tailWeight_eq_zero_of_ge w le_rfl, zero_mul]
    have hΦ0 : Φ 0 = tailWeight w 0 * G.limitVal s := by
      dsimp only [Φ]
      rw [Nat.zero_mul]
      have hae : (fun ω => G.limitVal (RS.state 0 ω)) =ᵐ[G.law s σ_u τ] (fun _ => G.limitVal s) := by
        filter_upwards [RS.state_init s σ_u τ] with ω hω
        rw [hω]
      rw [integral_congr_ae hae, integral_const, smul_eq_mul, MeasureTheory.measureReal_univ_eq_one,
        one_mul]
    have hlhs_rew : ∑ r : Fin K, (w r * G.blockAvg L s σ_u τ r.1 + Φ (r.1 + 1) - Φ r.1) =
        (∑ r : Fin K, w r * G.blockAvg L s σ_u τ r.1) - tailWeight w 0 * G.limitVal s := by
      have : ∀ r : Fin K, w r * G.blockAvg L s σ_u τ r.1 + Φ (r.1 + 1) - Φ r.1 =
          w r * G.blockAvg L s σ_u τ r.1 + (Φ (r.1 + 1) - Φ r.1) := fun _ => by ring
      simp_rw [this, Finset.sum_add_distrib, htele, hΦK, hΦ0]
      ring
    have hrhs_bound : -(3 * G.bound / (L : ℝ) + 5 * (K : ℝ) * δ) ≤
        ∑ r : Fin K, (-4 * tailWeight w r.1 * δ - 2 * w r * G.bound / (L : ℝ)) := by
      simp_rw [Finset.sum_sub_distrib]
      have h1 : ∑ r : Fin K, (-4 * tailWeight w r.1 * δ) ≥ -5 * (K : ℝ) * δ := by
        have hle : ∑ r : Fin K, (-5 * δ) ≤ ∑ r : Fin K, (-4 * tailWeight w r.1 * δ) := by
          refine Finset.sum_le_sum (fun r _ => ?_)
          have hSr := tailWeight_le_five_fourths hK hu r.1
          nlinarith
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
        linarith
      have h2 : ∑ r : Fin K, (2 * w r * G.bound / (L : ℝ)) ≤ 3 * G.bound / (L : ℝ) := by
        have hpull : ∑ r : Fin K, (2 * w r * G.bound / (L : ℝ)) =
            (2 * tailWeight w 0) * (G.bound / (L : ℝ)) := by
          rw [tailWeight_zero, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun r _ => ?_); ring
        rw [hpull]
        have hS0 := tailWeight_le_five_fourths hK hu 0
        have hCnn : 0 ≤ G.bound / (L : ℝ) := div_nonneg G.bound_nonneg (le_of_lt hLpos)
        have : 3 * G.bound / (L : ℝ) = 3 * (G.bound / (L : ℝ)) := by ring
        rw [this]
        nlinarith
      linarith
    have hsum_ineq' : ∑ r : Fin K, (-4 * tailWeight w r.1 * δ - 2 * w r * G.bound / (L : ℝ)) ≤
        ∑ r : Fin K, (w r * G.blockAvg L s σ_u τ r.1 + Φ (r.1 + 1) - Φ r.1) := hsum_ineq
    rw [hlhs_rew] at hsum_ineq'
    linarith
  -- Step 2: Extend from behavioral strategies τ ∈ RS.Strat2beh to arbitrary mixed τ : Strat2
  refine ⟨σ_u, fun s τ => ?_⟩
  haveI := RS.mixLaw_prob τ
  have hmix_block : ∀ j : Fin K,
      Integrable (fun ξ => G.blockAvg L s σ_u (RS.behOf ξ) j.1) (RS.mixLaw τ) ∧
      G.blockAvg L s σ_u τ j.1 =
        ∫ ξ, G.blockAvg L s σ_u (RS.behOf ξ) j.1 ∂(RS.mixLaw τ) := by
    intro j
    have hint_m : ∀ m ∈ Finset.range L,
        Integrable (fun ξ => G.stageExp s σ_u (RS.behOf ξ) (j.1 * L + m)) (RS.mixLaw τ) :=
      fun m _ => (RS.mix_stageExp s σ_u τ (j.1 * L + m)).1
    constructor
    · simp_rw [G.blockAvg_eq_sum]
      exact (integrable_finset_sum _ hint_m).const_mul (1 / (L : ℝ))
    · simp_rw [G.blockAvg_eq_sum]
      rw [integral_const_mul, integral_finset_sum _ hint_m]
      congr 1
      refine Finset.sum_congr rfl (fun m _ => (RS.mix_stageExp s σ_u τ (j.1 * L + m)).2)
  have hmix_sum :
      ∑ j : Fin K, w j * G.blockAvg L s σ_u τ j.1 =
      ∫ ξ, (∑ j : Fin K, w j * G.blockAvg L s σ_u (RS.behOf ξ) j.1) ∂(RS.mixLaw τ) := by
    rw [integral_finset_sum _ (fun j _ => (hmix_block j).1.const_mul (w j))]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [integral_const_mul, (hmix_block j).2]
  rw [hmix_sum]
  have hconst_int : Integrable (fun _ : MixIdx =>
      tailWeight w 0 * G.limitVal s - (3 * G.bound / (L : ℝ) + 5 * (K : ℝ) * δ)) (RS.mixLaw τ) :=
    integrable_const _
  have hsum_int : Integrable (fun ξ =>
      ∑ j : Fin K, w j * G.blockAvg L s σ_u (RS.behOf ξ) j.1) (RS.mixLaw τ) :=
    integrable_finset_sum _ (fun j _ => (hmix_block j).1.const_mul (w j))
  calc tailWeight w 0 * G.limitVal s - (3 * G.bound / (L : ℝ) + 5 * (K : ℝ) * δ)
      = ∫ _ξ, (tailWeight w 0 * G.limitVal s - (3 * G.bound / (L : ℝ) + 5 * (K : ℝ) * δ))
          ∂(RS.mixLaw τ) := by
        rw [integral_const, smul_eq_mul, MeasureTheory.measureReal_univ_eq_one, one_mul]
    _ ≤ ∫ ξ, (∑ j : Fin K, w j * G.blockAvg L s σ_u (RS.behOf ξ) j.1) ∂(RS.mixLaw τ) :=
        integral_mono hconst_int hsum_int (fun ξ => hbeh s (RS.behOf ξ) (RS.behOf_mem ξ))

end GameAndBlocks

section MainTheorems

open scoped BigOperators
open Finset Set MeasureTheory

-- Section 6: Prefix deviation, block-guarantee abstraction, and Main Theorem 1 & Corollary 1

namespace RepeatedGame

variable {S Strat1 Strat2 Ω : Type*} [MeasurableSpace Ω] (G : RepeatedGame S Strat1 Strat2 Ω)

noncomputable def prefixError (n : ℕ) (s : S) (σ : Strat1) (τ : Strat2) (t : ℝ) : ℝ :=
  |(1 / (n : ℝ)) *
      (∫ ω, (∑ m ∈ Finset.range ⌊t * (n : ℝ)⌋₊, G.stagePayoff m ω) ∂(G.law s σ τ)) -
    t * G.limitVal s|

noncomputable def supPrefixError (n : ℕ) (s : S) (σ : Strat1) (τ : Strat2) : ℝ :=
  sSup ((fun t => G.prefixError n s σ τ t) '' Set.Icc (0 : ℝ) 1)

lemma prefixError_eq_sum (n : ℕ) (s : S) (σ : Strat1) (τ : Strat2) (t : ℝ) :
    G.prefixError n s σ τ t =
      |(1 / (n : ℝ)) * (∑ m ∈ Finset.range ⌊t * (n : ℝ)⌋₊, G.stageExp s σ τ m) -
        t * G.limitVal s| := by
  unfold prefixError
  rw [G.integral_sum_stagePayoff]

lemma supPrefixError_le_of_forall {n : ℕ} {s : S} {σ : Strat1} {τ : Strat2} {B : ℝ}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, G.prefixError n s σ τ t ≤ B) :
    G.supPrefixError n s σ τ ≤ B := by
  unfold supPrefixError
  refine csSup_le ⟨G.prefixError n s σ τ 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact h t ht

-- Step 2: Block-average vs full-horizon comparison (Eq. 2)
lemma abs_avgPayoff_sub_blockAvg_le {K n : ℕ} (hK : 1 ≤ K) (hn : 1 ≤ n)
    (hKL : 1 ≤ n / K) (s : S) (σ : Strat1) (τ : Strat2) :
    let L := n / K
    |G.avgPayoff n s σ τ - (1 / (K : ℝ)) * ∑ j : Fin K, G.blockAvg L s σ τ j.1| ≤
      2 * (K : ℝ) * G.bound / (n : ℝ) := by
  intro L
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hKL_le : K * L ≤ n := Nat.mul_div_le n K
  have hrem_lt : n - K * L < K := by
    have hdiv : K * L + n % K = n := Nat.div_add_mod n K
    have hmod : n % K < K := Nat.mod_lt n (by omega)
    omega
  have hsum_blocks : ∑ m ∈ Finset.range (K * L), G.stageExp s σ τ m =
      (L : ℝ) * ∑ j : Fin K, G.blockAvg L s σ τ j.1 := by
    rw [sum_range_mul_blocks, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [G.blockAvg_eq_sum]
    field_simp [ne_of_gt hLpos]
  have hsum_n : ∑ m ∈ Finset.range n, G.stageExp s σ τ m =
      (L : ℝ) * (∑ j : Fin K, G.blockAvg L s σ τ j.1) +
        ∑ i ∈ Finset.range (n - K * L), G.stageExp s σ τ (K * L + i) := by
    have hadd : K * L + (n - K * L) = n := Nat.add_sub_of_le hKL_le
    conv_lhs => rw [← hadd]
    rw [Finset.sum_range_add, hsum_blocks]
  have hrew : G.avgPayoff n s σ τ - (1 / (K : ℝ)) * ∑ j : Fin K, G.blockAvg L s σ τ j.1 =
      ((L : ℝ) / (n : ℝ) - 1 / (K : ℝ)) * (∑ j : Fin K, G.blockAvg L s σ τ j.1) +
        (1 / (n : ℝ)) * ∑ i ∈ Finset.range (n - K * L), G.stageExp s σ τ (K * L + i) := by
    rw [G.avgPayoff_eq_sum, hsum_n]
    ring
  rw [hrew]
  have hcoeff_eq : |(L : ℝ) / (n : ℝ) - 1 / (K : ℝ)| =
      ((n - K * L : ℕ) : ℝ) / ((n : ℝ) * (K : ℝ)) := by
    have hsub : (L : ℝ) / (n : ℝ) - 1 / (K : ℝ) =
        -(((n - K * L : ℕ) : ℝ) / ((n : ℝ) * (K : ℝ))) := by
      rw [Nat.cast_sub hKL_le, Nat.cast_mul]
      field_simp [ne_of_gt hn_pos, ne_of_gt hKpos]
      ring
    rw [hsub, abs_neg, abs_of_nonneg (by positivity)]
  have hsumA_le : |∑ j : Fin K, G.blockAvg L s σ τ j.1| ≤ (K : ℝ) * G.bound := by
    calc |∑ j : Fin K, G.blockAvg L s σ τ j.1|
        ≤ ∑ j : Fin K, |G.blockAvg L s σ τ j.1| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin K, G.bound := Finset.sum_le_sum (fun j _ => G.abs_blockAvg_le L hKL s σ τ j.1)
      _ = (K : ℝ) * G.bound := by simp
  have hrem_sum_le : |∑ i ∈ Finset.range (n - K * L), G.stageExp s σ τ (K * L + i)| ≤
      ((n - K * L : ℕ) : ℝ) * G.bound := by
    calc |∑ i ∈ Finset.range (n - K * L), G.stageExp s σ τ (K * L + i)|
        ≤ ∑ i ∈ Finset.range (n - K * L), |G.stageExp s σ τ (K * L + i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range (n - K * L), G.bound :=
          Finset.sum_le_sum (fun i _ => G.abs_stageExp_le s σ τ (K * L + i))
      _ = ((n - K * L : ℕ) : ℝ) * G.bound := by simp
  have hrem_real : ((n - K * L : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_of_lt hrem_lt
  have hCnn := G.bound_nonneg
  have hterm1 : |((L : ℝ) / (n : ℝ) - 1 / (K : ℝ)) * (∑ j : Fin K, G.blockAvg L s σ τ j.1)| ≤
      (K : ℝ) * G.bound / (n : ℝ) := by
    rw [abs_mul, hcoeff_eq]
    calc ((n - K * L : ℕ) : ℝ) / ((n : ℝ) * (K : ℝ)) * |∑ j : Fin K, G.blockAvg L s σ τ j.1|
        ≤ ((n - K * L : ℕ) : ℝ) / ((n : ℝ) * (K : ℝ)) * ((K : ℝ) * G.bound) := by
          exact mul_le_mul_of_nonneg_left hsumA_le (by positivity)
      _ = ((n - K * L : ℕ) : ℝ) * G.bound / (n : ℝ) := by
          field_simp [ne_of_gt hn_pos, ne_of_gt hKpos]
      _ ≤ (K : ℝ) * G.bound / (n : ℝ) := by
          gcongr
  have hterm2 : |(1 / (n : ℝ)) * ∑ i ∈ Finset.range (n - K * L), G.stageExp s σ τ (K * L + i)| ≤
      (K : ℝ) * G.bound / (n : ℝ) := by
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hn_pos)]
    calc (1 / (n : ℝ)) * |∑ i ∈ Finset.range (n - K * L), G.stageExp s σ τ (K * L + i)|
        ≤ (1 / (n : ℝ)) * (((n - K * L : ℕ) : ℝ) * G.bound) :=
          mul_le_mul_of_nonneg_left hrem_sum_le (by positivity)
      _ = ((n - K * L : ℕ) : ℝ) * G.bound / (n : ℝ) := by ring
      _ ≤ (K : ℝ) * G.bound / (n : ℝ) := by gcongr
  have hcomb := (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
  have hsum2 : (K : ℝ) * G.bound / (n : ℝ) + (K : ℝ) * G.bound / (n : ℝ) =
      2 * (K : ℝ) * G.bound / (n : ℝ) := by ring
  linarith only [hcomb, hsum2]

-- Step 5: Uniform prefix bound from uniform block accuracy
lemma prefixError_le_of_blockAvg_bound [Nonempty Strat1] [Nonempty Strat2]
    {K n : ℕ} {η_block : ℝ}
    (hK : 1 ≤ K) (hn : 1 ≤ n) (hL1 : 1 ≤ n / K) (hη : 0 ≤ η_block)
    {s : S} {σ : Strat1} {τ : Strat2}
    (hblock : ∀ j : Fin K, |G.blockAvg (n / K) s σ τ j.1 - G.limitVal s| ≤ η_block)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    G.prefixError n s σ τ t ≤
      η_block + 2 * G.bound / (K : ℝ) + 2 * (K : ℝ) * G.bound / (n : ℝ) := by
  let L := n / K
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hKL_le : K * L ≤ n := Nat.mul_div_le n K
  have hremK : n - K * L < K := by
    have hdiv : K * L + n % K = n := Nat.div_add_mod n K
    have hmod : n % K < K := Nat.mod_lt n (by omega)
    omega
  let mt : ℕ := ⌊t * (n : ℝ)⌋₊
  let r : ℕ := min K (mt / L)
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  have htn_nn : 0 ≤ t * (n : ℝ) := mul_nonneg ht0 (le_of_lt hn_pos)
  have hmt_le_tn : (mt : ℝ) ≤ t * (n : ℝ) := Nat.floor_le htn_nn
  have htn_lt_mt1 : t * (n : ℝ) < (mt : ℝ) + 1 := Nat.lt_floor_add_one (t * (n : ℝ))
  have hmt_le_n : mt ≤ n := by
    have h1 : (mt : ℝ) ≤ (n : ℝ) := hmt_le_tn.trans (by nlinarith)
    exact_mod_cast h1
  have hr_le_K : r ≤ K := min_le_left _ _
  have hrL_le_mt : r * L ≤ mt := by
    calc r * L ≤ (mt / L) * L := Nat.mul_le_mul_right L (min_le_right _ _)
      _ ≤ mt := Nat.div_mul_le_self mt L
  have hrem_mt_lt : mt - r * L < L + K := by
    by_cases hlt : mt < K * L
    · have hdiv_lt : mt / L < K :=
        (Nat.div_lt_iff_lt_mul (by omega : 0 < L)).mpr (by simpa [Nat.mul_comm] using hlt)
      have hr_eq : r = mt / L := min_eq_right (le_of_lt hdiv_lt)
      rw [hr_eq]
      have hdiv := Nat.div_add_mod mt L
      have hmod := Nat.mod_lt mt (by omega : 0 < L)
      have hmul_comm : (mt / L) * L = L * (mt / L) := Nat.mul_comm _ _
      omega
    · push_neg at hlt
      have hdiv_ge : K ≤ mt / L :=
        (Nat.le_div_iff_mul_le (by omega : 0 < L)).mpr hlt
      have hr_eq : r = K := min_eq_left hdiv_ge
      rw [hr_eq]
      omega
  have hrL_le_n : r * L ≤ n := hrL_le_mt.trans hmt_le_n
  -- Decompose sum_{m < mt} stageExp = L * sum_{j < r} blockAvg j + sum_{i < mt - r*L} stageExp (r*L + i)
  have hsum_rL : ∑ m ∈ Finset.range (r * L), G.stageExp s σ τ m =
      (L : ℝ) * ∑ j ∈ Finset.range r, G.blockAvg L s σ τ j := by
    rw [sum_range_mul_blocks, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [G.blockAvg_eq_sum]
    field_simp [ne_of_gt hLpos]
  have hsum_mt : ∑ m ∈ Finset.range mt, G.stageExp s σ τ m =
      (L : ℝ) * (∑ j ∈ Finset.range r, G.blockAvg L s σ τ j) +
        ∑ i ∈ Finset.range (mt - r * L), G.stageExp s σ τ (r * L + i) := by
    have hadd : r * L + (mt - r * L) = mt := Nat.add_sub_of_le hrL_le_mt
    conv_lhs => rw [← hadd]
    rw [Finset.sum_range_add, hsum_rL]
  have hsum_diff :
      (1 / (n : ℝ)) * (∑ m ∈ Finset.range mt, G.stageExp s σ τ m) - t * G.limitVal s =
      ((L : ℝ) / (n : ℝ)) * (∑ j ∈ Finset.range r, (G.blockAvg L s σ τ j - G.limitVal s)) +
      (1 / (n : ℝ)) * (∑ i ∈ Finset.range (mt - r * L), G.stageExp s σ τ (r * L + i)) +
      (((r * L : ℕ) : ℝ) / (n : ℝ) - t) * G.limitVal s := by
    rw [hsum_mt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_mul]
    ring
  rw [G.prefixError_eq_sum]
  change |(1 / (n : ℝ)) * (∑ m ∈ Finset.range mt, G.stageExp s σ τ m) - t * G.limitVal s| ≤ _
  rw [hsum_diff]
  -- Bound each of the three terms
  have ht1_bound : |((L : ℝ) / (n : ℝ)) *
      ∑ j ∈ Finset.range r, (G.blockAvg L s σ τ j - G.limitVal s)| ≤ η_block := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hsum_le : |∑ j ∈ Finset.range r, (G.blockAvg L s σ τ j - G.limitVal s)| ≤
        (r : ℝ) * η_block := by
      calc |∑ j ∈ Finset.range r, (G.blockAvg L s σ τ j - G.limitVal s)|
          ≤ ∑ j ∈ Finset.range r, |G.blockAvg L s σ τ j - G.limitVal s| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.range r, η_block := by
            refine Finset.sum_le_sum (fun j hj => ?_)
            have hjK : j < K := lt_of_lt_of_le (Finset.mem_range.mp hj) hr_le_K
            exact hblock ⟨j, hjK⟩
        _ = (r : ℝ) * η_block := by simp
    have hrL_div : ((L : ℝ) / (n : ℝ)) * (r : ℝ) ≤ 1 := by
      have h1 : (r : ℝ) * (L : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrL_le_n
      rw [show ((L : ℝ) / (n : ℝ)) * (r : ℝ) = ((r : ℝ) * (L : ℝ)) / (n : ℝ) by ring]
      exact (div_le_one hn_pos).mpr h1
    calc ((L : ℝ) / (n : ℝ)) * |∑ j ∈ Finset.range r, (G.blockAvg L s σ τ j - G.limitVal s)|
        ≤ ((L : ℝ) / (n : ℝ)) * ((r : ℝ) * η_block) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (((L : ℝ) / (n : ℝ)) * (r : ℝ)) * η_block := by ring
      _ ≤ 1 * η_block := mul_le_mul_of_nonneg_right hrL_div hη
      _ = η_block := one_mul _
  have hCnn := G.bound_nonneg
  have hmt_rem_real : ((mt - r * L : ℕ) : ℝ) ≤ (L : ℝ) + (K : ℝ) := by
    have : mt - r * L ≤ L + K := le_of_lt hrem_mt_lt
    exact_mod_cast this
  have ht2_bound : |(1 / (n : ℝ)) *
      ∑ i ∈ Finset.range (mt - r * L), G.stageExp s σ τ (r * L + i)| ≤
      ((L : ℝ) + (K : ℝ)) * G.bound / (n : ℝ) := by
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hn_pos)]
    have hsum_le : |∑ i ∈ Finset.range (mt - r * L), G.stageExp s σ τ (r * L + i)| ≤
        ((mt - r * L : ℕ) : ℝ) * G.bound := by
      calc |∑ i ∈ Finset.range (mt - r * L), G.stageExp s σ τ (r * L + i)|
          ≤ ∑ i ∈ Finset.range (mt - r * L), |G.stageExp s σ τ (r * L + i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.range (mt - r * L), G.bound :=
            Finset.sum_le_sum (fun i _ => G.abs_stageExp_le s σ τ (r * L + i))
        _ = ((mt - r * L : ℕ) : ℝ) * G.bound := by simp
    calc (1 / (n : ℝ)) * |∑ i ∈ Finset.range (mt - r * L), G.stageExp s σ τ (r * L + i)|
        ≤ (1 / (n : ℝ)) * (((mt - r * L : ℕ) : ℝ) * G.bound) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ((mt - r * L : ℕ) : ℝ) * G.bound / (n : ℝ) := by ring
      _ ≤ ((L : ℝ) + (K : ℝ)) * G.bound / (n : ℝ) := by gcongr
  have ht3_bound : |(((r * L : ℕ) : ℝ) / (n : ℝ) - t) * G.limitVal s| ≤
      ((L : ℝ) + (K : ℝ)) * G.bound / (n : ℝ) := by
    rw [abs_mul]
    have hdiff_le : |((r * L : ℕ) : ℝ) / (n : ℝ) - t| ≤ ((L : ℝ) + (K : ℝ)) / (n : ℝ) := by
      have h1 : ((r * L : ℕ) : ℝ) ≤ t * (n : ℝ) :=
        (by exact_mod_cast hrL_le_mt : ((r * L : ℕ) : ℝ) ≤ (mt : ℝ)).trans hmt_le_tn
      have h2 : t * (n : ℝ) ≤ ((r * L : ℕ) : ℝ) + ((L : ℝ) + (K : ℝ)) := by
        have hnat : mt + 1 ≤ r * L + (L + K) := by omega
        have hnat_r : (mt : ℝ) + 1 ≤ ((r * L : ℕ) : ℝ) + ((L : ℝ) + (K : ℝ)) := by
          exact_mod_cast hnat
        linarith
      have hnonpos : ((r * L : ℕ) : ℝ) / (n : ℝ) - t ≤ 0 := by
        have : ((r * L : ℕ) : ℝ) / (n : ℝ) ≤ t := (div_le_iff₀ hn_pos).mpr h1
        linarith
      rw [abs_of_nonpos hnonpos]
      have : t - ((r * L : ℕ) : ℝ) / (n : ℝ) = (t * (n : ℝ) - ((r * L : ℕ) : ℝ)) / (n : ℝ) := by
        field_simp [ne_of_gt hn_pos]
      rw [neg_sub, this]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hn_pos)
    calc |((r * L : ℕ) : ℝ) / (n : ℝ) - t| * |G.limitVal s|
        ≤ (((L : ℝ) + (K : ℝ)) / (n : ℝ)) * G.bound :=
          mul_le_mul hdiff_le (G.abs_limitVal_le s) (abs_nonneg _) (by positivity)
      _ = ((L : ℝ) + (K : ℝ)) * G.bound / (n : ℝ) := by ring
  have hL_div_n : (L : ℝ) / (n : ℝ) ≤ 1 / (K : ℝ) := by
    have h1 : (K : ℝ) * (L : ℝ) ≤ (n : ℝ) := by exact_mod_cast hKL_le
    rw [div_le_div_iff₀ hn_pos hKpos]
    linarith
  have hrem_final : 2 * (((L : ℝ) + (K : ℝ)) * G.bound / (n : ℝ)) ≤
      2 * G.bound / (K : ℝ) + 2 * (K : ℝ) * G.bound / (n : ℝ) := by
    have hrew : 2 * (((L : ℝ) + (K : ℝ)) * G.bound / (n : ℝ)) =
        2 * G.bound * ((L : ℝ) / (n : ℝ)) + 2 * (K : ℝ) * G.bound / (n : ℝ) := by ring
    rw [hrew]
    have h1 : 2 * G.bound * ((L : ℝ) / (n : ℝ)) ≤ 2 * G.bound * (1 / (K : ℝ)) :=
      mul_le_mul_of_nonneg_left hL_div_n (by linarith)
    linarith [show 2 * G.bound * (1 / (K : ℝ)) = 2 * G.bound / (K : ℝ) by ring]
  calc |((L : ℝ) / (n : ℝ)) * (∑ j ∈ Finset.range r, (G.blockAvg L s σ τ j - G.limitVal s)) +
          (1 / (n : ℝ)) * (∑ i ∈ Finset.range (mt - r * L), G.stageExp s σ τ (r * L + i)) +
          (((r * L : ℕ) : ℝ) / (n : ℝ) - t) * G.limitVal s|
      ≤ |((L : ℝ) / (n : ℝ)) * (∑ j ∈ Finset.range r, (G.blockAvg L s σ τ j - G.limitVal s)) +
          (1 / (n : ℝ)) * (∑ i ∈ Finset.range (mt - r * L), G.stageExp s σ τ (r * L + i))| +
        |(((r * L : ℕ) : ℝ) / (n : ℝ) - t) * G.limitVal s| := abs_add_le _ _
    _ ≤ |((L : ℝ) / (n : ℝ)) * (∑ j ∈ Finset.range r, (G.blockAvg L s σ τ j - G.limitVal s))| +
        |(1 / (n : ℝ)) * (∑ i ∈ Finset.range (mt - r * L), G.stageExp s σ τ (r * L + i))| +
        |(((r * L : ℕ) : ℝ) / (n : ℝ) - t) * G.limitVal s| := by
        gcongr; exact abs_add_le _ _
    _ ≤ η_block + 2 * G.bound / (K : ℝ) + 2 * (K : ℝ) * G.bound / (n : ℝ) := by
        linarith only [ht1_bound, ht2_bound, ht3_bound, hrem_final]

end RepeatedGame

-- Abstract block-weighted guarantee property (discharged by Lemma 4 under R-Op and Lemma 5 under R-Stoc)
def HasBlockGuarantee {S Strat1 Strat2 Ω : Type*} [MeasurableSpace Ω]
    (G : RepeatedGame S Strat1 Strat2 Ω) : Prop :=
  ∀ (K L Nδ : ℕ) (δ : ℝ) (u : Fin K → ℝ),
    2 ≤ K → 0 < δ → 1 ≤ Nδ →
    (∀ (m : ℕ), Nδ ≤ m → ∀ x : S, |G.val m x - G.limitVal x| ≤ δ) →
    3 * Nδ + 3 ≤ L → l1Norm u = 1 → ∀ s : S,
    ∃ σ : Strat1, ∀ τ : Strat2,
      tailWeight (blockWeight u) 0 * G.limitVal s -
        (3 * G.bound / (L : ℝ) + 5 * (K : ℝ) * δ) ≤
      ∑ j : Fin K, blockWeight u j * G.blockAvg L s σ τ j.1

lemma hasBlockGuarantee_of_ROp {S Strat1 Strat2 Ω : Type*}
    [Nonempty S] [Nonempty Strat1] [Nonempty Strat2] [MeasurableSpace Ω]
    {G : RepeatedGame S Strat1 Strat2 Ω} (R : ROpStructure G) :
    HasBlockGuarantee G :=
  fun _ _ _ _ _ hK hδ hN1 hNδ hL hu s =>
    block_weighted_guarantee_ROp G R hK hδ hN1 hNδ hL hu s

lemma hasBlockGuarantee_of_RStoc {S Strat1 Strat2 Ω MixIdx : Type*}
    [Nonempty Strat1] [Nonempty Strat2]
    [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace MixIdx]
    {G : RepeatedGame S Strat1 Strat2 Ω} (RS : RStocStructure G MixIdx) :
    HasBlockGuarantee G := by
  intro K L Nδ δ u hK hδ hN1 hNδ hL hu s
  obtain ⟨σ_u, hσ_u⟩ := block_concatenation_bound_RStoc G RS hK hδ hN1 hNδ hL hu
  exact ⟨σ_u, hσ_u s⟩

-- Master quantitative theorem: Steps 0-5 of Theorem 1
theorem steady_payoff_master {S Strat1 Strat2 Ω : Type*}
    [Nonempty Strat1] [Nonempty Strat2] [MeasurableSpace Ω]
    (G : RepeatedGame S Strat1 Strat2 Ω)
    (hBG : HasBlockGuarantee G)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ : ℝ) (n₀ : ℕ), 0 < δ ∧ δ < ε ∧ 1 ≤ n₀ ∧
      ∀ (n : ℕ), n₀ ≤ n → ∀ (s : S) (τ_n : Strat2), G.IsEpsOpt2 n s δ τ_n →
        ∃ σ_n : Strat1, G.IsEpsOpt1 n s ε σ_n ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1, G.prefixError n s σ_n τ_n t ≤ (33 / 32 : ℝ) * ε) ∧
          G.supPrefixError n s σ_n τ_n ≤ (33 / 32 : ℝ) * ε := by
  by_cases hC0 : G.bound = 0
  · -- Case 0: C = 0
    refine ⟨ε / 2, 1, by linarith, by linarith, le_rfl, fun n hn s τ_n _ => ?_⟩
    obtain ⟨σ_n⟩ := ‹Nonempty Strat1›
    have hexp0 : ∀ (σ : Strat1) (τ : Strat2) (m : ℕ), G.stageExp s σ τ m = 0 := fun σ τ m =>
      abs_nonpos_iff.mp (hC0 ▸ G.abs_stageExp_le s σ τ m)
    have hval0 : G.val n s = 0 := abs_nonpos_iff.mp (hC0 ▸ G.abs_val_le n hn s)
    have hlim0 : G.limitVal s = 0 := abs_nonpos_iff.mp (hC0 ▸ G.abs_limitVal_le s)
    have hopt1 : G.IsEpsOpt1 n s ε σ_n := by
      intro τ
      rw [G.avgPayoff_eq_sum, hval0]
      simp only [hexp0, Finset.sum_const_zero, mul_zero]
      linarith
    have hpref : ∀ t ∈ Set.Icc (0 : ℝ) 1, G.prefixError n s σ_n τ_n t ≤ (33 / 32 : ℝ) * ε := by
      intro t _
      rw [G.prefixError_eq_sum, hlim0]
      simp only [hexp0, Finset.sum_const_zero, mul_zero, sub_self, abs_zero]
      linarith
    exact ⟨σ_n, hopt1, hpref, G.supPrefixError_le_of_forall hpref⟩
  · -- Case 1: C > 0
    have hCpos : 0 < G.bound := lt_of_le_of_ne G.bound_nonneg (Ne.symm hC0)
    let C := G.bound
    let K : ℕ := max 2 (Nat.ceil (4 * C / ε))
    have hK2 : 2 ≤ K := le_max_left _ _
    have hK1 : 1 ≤ K := by omega
    have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    have hKge2 : (2 : ℝ) ≤ K := by exact_mod_cast hK2
    have hK_ge_ceil : 4 * C / ε ≤ (K : ℝ) := by
      have h1 : (Nat.ceil (4 * C / ε) : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_right 2 _
      exact (Nat.le_ceil _).trans h1
    have hC_div_K : C / (K : ℝ) ≤ ε / 4 := by
      rw [div_le_iff₀ hKpos]
      have hmul := (div_le_iff₀ hε).mp hK_ge_ceil
      linarith
    let h : ℝ := 1 / (2 * (K : ℝ))
    have hh_pos : 0 < h := by positivity
    have h2Ch : 2 * C * h ≤ ε / 4 := by
      have : 2 * C * h = C / (K : ℝ) := by dsimp only [h]; field_simp [ne_of_gt hKpos]
      linarith
    let η : ℝ := ε / 4
    have hη_pos : 0 < η := by dsimp only [η]; linarith
    let δ : ℝ := ε / (16 * (K : ℝ) * (5 * (K : ℝ) + 2))
    have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
    have hδ_lt_ε : δ < ε := by
      dsimp only [δ]
      have hden_gt : (1 : ℝ) < 16 * (K : ℝ) * (5 * (K : ℝ) + 2) := by nlinarith only [hKge2]
      rw [div_lt_iff₀ (by linarith only [hden_gt])]
      nlinarith only [hε, hden_gt]
    have h5K2δ : (5 * (K : ℝ) + 2) * δ = ε / (16 * (K : ℝ)) := by
      dsimp only [δ]
      have h5pos : (0 : ℝ) < 5 * (K : ℝ) + 2 := by positivity
      field_simp [ne_of_gt hKpos, ne_of_gt h5pos]
    obtain ⟨Nδ, hN1, hNδ⟩ := G.regular δ hδ_pos
    let n₀ : ℕ := max (K * (3 * Nδ + 3)) (Nat.ceil (128 * (K : ℝ) ^ 2 * C / ε))
    have hn0_ge1 : 1 ≤ n₀ := by
      have h1 : K * (3 * Nδ + 3) ≤ n₀ := le_max_left _ _
      have h2 : 2 * 6 ≤ K * (3 * Nδ + 3) := Nat.mul_le_mul hK2 (by omega)
      omega
    refine ⟨δ, n₀, hδ_pos, hδ_lt_ε, hn0_ge1, fun n hn s τ_n hτ_opt => ?_⟩
    have hn_ge_block : K * (3 * Nδ + 3) ≤ n := le_trans (le_max_left _ _) hn
    have hn_ge_ceil : 128 * (K : ℝ) ^ 2 * C / ε ≤ (n : ℝ) := by
      have h1 : Nat.ceil (128 * (K : ℝ) ^ 2 * C / ε) ≤ n₀ := le_max_right _ _
      have h1r : (Nat.ceil (128 * (K : ℝ) ^ 2 * C / ε) : ℝ) ≤ (n₀ : ℝ) := Nat.cast_le.mpr h1
      have h2 : (n₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      exact ((Nat.le_ceil _).trans h1r).trans h2
    have hn1 : 1 ≤ n := le_trans hn0_ge1 hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn_ge_Nδ : Nδ ≤ n := by
      have h2 : 2 * (3 * Nδ + 3) ≤ K * (3 * Nδ + 3) := Nat.mul_le_mul_right _ hK2
      omega
    let L : ℕ := n / K
    have hL_ge : 3 * Nδ + 3 ≤ L := by
      dsimp only [L]
      rw [Nat.le_div_iff_mul_le (by omega : 0 < K)]
      simpa [Nat.mul_comm] using hn_ge_block
    have hL1 : 1 ≤ L := by omega
    have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    have hL_ge_half : (n : ℝ) / (2 * (K : ℝ)) ≤ (L : ℝ) := by
      have hdiv : K * L + n % K = n := Nat.div_add_mod n K
      have hmod : n % K < K := Nat.mod_lt n (by omega : 0 < K)
      have hKL_ge : K ≤ K * L := Nat.le_mul_of_pos_right K (by omega : 0 < L)
      have h2KL : 2 * K * L = K * L + K * L := by ring
      have hnat : n ≤ 2 * K * L := by omega
      have hreal : (n : ℝ) ≤ 2 * (K : ℝ) * (L : ℝ) := by exact_mod_cast hnat
      rw [div_le_iff₀ (by positivity)]
      linarith only [hreal]
    -- Key master budget (Eq. 1)
    have h3CL : 3 * C / (L : ℝ) ≤ 6 * (K : ℝ) * C / (n : ℝ) := by
      have h1 : 3 * C / (L : ℝ) ≤ 3 * C / ((n : ℝ) / (2 * (K : ℝ))) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hL_ge_half
      have h2 : 3 * C / ((n : ℝ) / (2 * (K : ℝ))) = 6 * (K : ℝ) * C / (n : ℝ) := by
        field_simp [ne_of_gt hn_pos, ne_of_gt hKpos]
        ring
      linarith only [h1, h2]
    have h8KCn : 8 * (K : ℝ) * C / (n : ℝ) ≤ ε / (16 * (K : ℝ)) := by
      rw [div_le_div_iff₀ hn_pos (by positivity)]
      have hmul := (div_le_iff₀ hε).mp hn_ge_ceil
      nlinarith only [hmul]
    have hbudget : 3 * C / (L : ℝ) + 2 * (K : ℝ) * C / (n : ℝ) + (5 * (K : ℝ) + 2) * δ ≤
        ε / (8 * (K : ℝ)) := by
      have hadd1 : 6 * (K : ℝ) * C / (n : ℝ) + 2 * (K : ℝ) * C / (n : ℝ) =
          8 * (K : ℝ) * C / (n : ℝ) := by ring
      have hadd2 : ε / (16 * (K : ℝ)) + ε / (16 * (K : ℝ)) = ε / (8 * (K : ℝ)) := by
        field_simp [ne_of_gt hKpos]; ring
      linarith only [h3CL, h8KCn, h5K2δ, hadd1, hadd2]
    -- Step 3: Directional strategies σ_u for every l1-unit vector u
    have hdir : ∀ u : Fin K → ℝ, l1Norm u = 1 →
        ∃ σ_u : Strat1, G.IsEpsOpt1 n s ε σ_u ∧
          -η ≤ dotProd u ((fun j : Fin K => G.blockAvg L s σ_u τ_n j.1) -
            (fun _ : Fin K => G.limitVal s)) := by
      intro u hu
      obtain ⟨σ_u, hσ_u⟩ := hBG K L Nδ δ u hK2 hδ_pos hN1 hNδ hL_ge hu s
      -- Rewrite Eq. (3) cleanly
      have heq3 : ∀ τ : Strat2,
          G.limitVal s - (3 * C / (L : ℝ) + 5 * (K : ℝ) * δ) ≤
            (1 / (K : ℝ)) * (∑ j : Fin K, G.blockAvg L s σ_u τ j.1) +
            h * ∑ j : Fin K, u j * (G.blockAvg L s σ_u τ j.1 - G.limitVal s) := by
        intro τ
        have h1 := hσ_u τ
        have hS0 := tailWeight_sum_eq hK2 u
        have hrew : ∑ j : Fin K, blockWeight u j * G.blockAvg L s σ_u τ j.1 -
            h * (∑ j : Fin K, u j) * G.limitVal s =
            (1 / (K : ℝ)) * (∑ j : Fin K, G.blockAvg L s σ_u τ j.1) +
            h * ∑ j : Fin K, u j * (G.blockAvg L s σ_u τ j.1 - G.limitVal s) := by
          have hbw : ∑ j : Fin K, blockWeight u j * G.blockAvg L s σ_u τ j.1 =
              (1 / (K : ℝ)) * (∑ j : Fin K, G.blockAvg L s σ_u τ j.1) +
              h * (∑ j : Fin K, u j * G.blockAvg L s σ_u τ j.1) := by
            simp only [blockWeight, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc, h]
          have hsub : h * ∑ j : Fin K, u j * (G.blockAvg L s σ_u τ j.1 - G.limitVal s) =
              h * (∑ j : Fin K, u j * G.blockAvg L s σ_u τ j.1) -
              h * (∑ j : Fin K, u j) * G.limitVal s := by
            simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
            ring
          linarith only [hbw, hsub]
        rw [hS0] at h1
        have h1' : G.limitVal s + h * (∑ j : Fin K, u j) * G.limitVal s -
            (3 * C / (L : ℝ) + 5 * (K : ℝ) * δ) ≤
            ∑ j : Fin K, blockWeight u j * G.blockAvg L s σ_u τ j.1 := by
          dsimp only [h, C]
          linarith only [h1]
        linarith only [h1', hrew]
      -- Consequence 3a: σ_u is ε-optimal for Player 1 in G_n(s)
      have hopt1_u : G.IsEpsOpt1 n s ε σ_u := by
        intro τ
        have h3 := heq3 τ
        have h2 := G.abs_avgPayoff_sub_blockAvg_le hK1 hn1 hL1 s σ_u τ
        have hpert_abs : |h * ∑ j : Fin K, u j * (G.blockAvg L s σ_u τ j.1 - G.limitVal s)| ≤
            2 * C * h := by
          rw [abs_mul, abs_of_pos hh_pos]
          have hsum_le : |∑ j : Fin K, u j * (G.blockAvg L s σ_u τ j.1 - G.limitVal s)| ≤
              2 * C := by
            calc |∑ j : Fin K, u j * (G.blockAvg L s σ_u τ j.1 - G.limitVal s)|
                ≤ ∑ j : Fin K, |u j * (G.blockAvg L s σ_u τ j.1 - G.limitVal s)| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ j : Fin K, |u j| * (2 * C) := by
                  refine Finset.sum_le_sum (fun j _ => ?_)
                  rw [abs_mul]
                  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                  have hb1 := G.abs_blockAvg_le L hL1 s σ_u τ j.1
                  have hb2 := G.abs_limitVal_le s
                  exact (abs_sub _ _).trans (by dsimp only [C]; linarith only [hb1, hb2])
              _ = l1Norm u * (2 * C) := by rw [← Finset.sum_mul]; rfl
              _ = 2 * C := by rw [hu, one_mul]
          have hmul := mul_le_mul_of_nonneg_left hsum_le (le_of_lt hh_pos)
          linarith only [hmul]
        have hvn_diff := (abs_le.mp (hNδ n hn_ge_Nδ s)).2
        have havg_ge : (1 / (K : ℝ)) * (∑ j : Fin K, G.blockAvg L s σ_u τ j.1) -
            2 * (K : ℝ) * C / (n : ℝ) ≤ G.avgPayoff n s σ_u τ := by
          have h2l := (abs_le.mp h2).1
          dsimp only [C, L] at h2l ⊢
          linarith only [h2l]
        have hpert_le : h * ∑ j : Fin K, u j * (G.blockAvg L s σ_u τ j.1 - G.limitVal s) ≤
            2 * C * h := (abs_le.mp hpert_abs).2
        have hε8K : ε / (8 * (K : ℝ)) ≤ ε / 16 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [hε, hKge2]
        linarith only [h3, havg_ge, hpert_le, hvn_diff, h2Ch, hbudget, hε8K, hδ_pos, hε]
      -- Consequence 3b: directional lower bound against τ_n
      have hdir_u : -η ≤ dotProd u ((fun j : Fin K => G.blockAvg L s σ_u τ_n j.1) -
          (fun _ : Fin K => G.limitVal s)) := by
        have h3 := heq3 τ_n
        have h2 := (abs_le.mp (G.abs_avgPayoff_sub_blockAvg_le hK1 hn1 hL1 s σ_u τ_n)).1
        have hτ2 := hτ_opt σ_u
        have hvn_le : G.val n s ≤ G.limitVal s + δ := by
          linarith only [(abs_le.mp (hNδ n hn_ge_Nδ s)).2]
        have havgA_le : (1 / (K : ℝ)) * (∑ j : Fin K, G.blockAvg L s σ_u τ_n j.1) ≤
            G.limitVal s + 2 * δ + 2 * (K : ℝ) * C / (n : ℝ) := by
          dsimp only [C, L] at h2 ⊢
          linarith only [h2, hτ2, hvn_le]
        have hdot_mul : -(3 * C / (L : ℝ) + 2 * (K : ℝ) * C / (n : ℝ) + (5 * (K : ℝ) + 2) * δ) ≤
            h * dotProd u ((fun j : Fin K => G.blockAvg L s σ_u τ_n j.1) -
              (fun _ : Fin K => G.limitVal s)) := by
          unfold dotProd
          simp only [Pi.sub_apply]
          linarith only [h3, havgA_le]
        have hdot_ge : -(ε / (8 * (K : ℝ))) ≤
            h * dotProd u ((fun j : Fin K => G.blockAvg L s σ_u τ_n j.1) -
              (fun _ : Fin K => G.limitVal s)) := by linarith only [hdot_mul, hbudget]
        have hdiv : -(2 * (K : ℝ)) * (ε / (8 * (K : ℝ))) ≤
            (2 * (K : ℝ)) * (h * dotProd u ((fun j : Fin K => G.blockAvg L s σ_u τ_n j.1) -
              (fun _ : Fin K => G.limitVal s))) := by
          have := mul_le_mul_of_nonneg_left hdot_ge (by positivity : (0 : ℝ) ≤ 2 * (K : ℝ))
          linarith only [this]
        have hcancel1 : (2 * (K : ℝ)) * h = 1 := by
          dsimp only [h]; field_simp [ne_of_gt hKpos]
        have hcancel2 : (2 * (K : ℝ)) * (ε / (8 * (K : ℝ))) = η := by
          dsimp only [η]; field_simp [ne_of_gt hKpos]; ring
        have hmul_assoc : (2 * (K : ℝ)) * (h * dotProd u ((fun j : Fin K => G.blockAvg L s σ_u τ_n j.1) -
            (fun _ : Fin K => G.limitVal s))) =
            dotProd u ((fun j : Fin K => G.blockAvg L s σ_u τ_n j.1) -
              (fun _ : Fin K => G.limitVal s)) := by
          rw [← mul_assoc, hcancel1, one_mul]
        linarith only [hdiv, hcancel2, hmul_assoc]
      exact ⟨σ_u, hopt1_u, hdir_u⟩
    -- Step 4: Convex combination via Lemma 3 (Dual lInf/l1) + Lemma 2 (Caratheodory) + (Mix)
    let E : Set (Fin K → ℝ) :=
      { x | ∃ σ : Strat1, G.IsEpsOpt1 n s ε σ ∧ x = fun j => G.blockAvg L s σ τ_n j.1 }
    have hEne : E.Nonempty := by
      let u0 : Fin K → ℝ := Pi.single ⟨0, by omega⟩ 1
      have hu0 : l1Norm u0 = 1 := by
        unfold l1Norm u0
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      obtain ⟨σ0, hσ0_opt, _⟩ := hdir u0 hu0
      exact ⟨fun j => G.blockAvg L s σ0 τ_n j.1, σ0, hσ0_opt, rfl⟩
    have hEbdd : ∀ x ∈ E, ‖x‖ ≤ C := by
      rintro x ⟨σ, _, rfl⟩
      rw [pi_norm_le_iff_of_nonneg G.bound_nonneg]
      intro j
      simpa only [Real.norm_eq_abs] using G.abs_blockAvg_le L hL1 s σ τ_n j.1
    have hdual_E : ∀ u : Fin K → ℝ, l1Norm u = 1 →
        ∃ e ∈ E, -η ≤ dotProd u (e - fun _ : Fin K => G.limitVal s) := by
      intro u hu
      obtain ⟨σ_u, hσ_opt, hσ_dir⟩ := hdir u hu
      exact ⟨fun j => G.blockAvg L s σ_u τ_n j.1, ⟨σ_u, hσ_opt, rfl⟩, hσ_dir⟩
    obtain ⟨a, ha_conv, ha_close⟩ :=
      dual_lInf_l1_criterion G.bound_nonneg hEne hEbdd hη_pos hdual_E
    obtain ⟨d, _hd1, _hd_le, e, lam, heE, hlam_nn, hlam_sum, ha_eq⟩ :=
      caratheodory_fin_dim ha_conv
    classical
    let σs : Fin d → Strat1 := fun i => Classical.choose (heE i)
    have hσs_opt : ∀ i : Fin d, G.IsEpsOpt1 n s ε (σs i) :=
      fun i => (Classical.choose_spec (heE i)).1
    have hσs_vec : ∀ i : Fin d, e i = fun j => G.blockAvg L s (σs i) τ_n j.1 :=
      fun i => (Classical.choose_spec (heE i)).2
    obtain ⟨σ_n, hσ_mix⟩ := G.finiteMix s n d σs lam hlam_nn hlam_sum
    -- Check ε-optimality of σ_n in G_n(s)
    have hσn_opt : G.IsEpsOpt1 n s ε σ_n := by
      intro τ
      have havg_mix : G.avgPayoff n s σ_n τ = ∑ i : Fin d, lam i * G.avgPayoff n s (σs i) τ := by
        simp_rw [G.avgPayoff_eq_sum]
        have hsum_eq : ∑ m ∈ Finset.range n, G.stageExp s σ_n τ m =
            ∑ i : Fin d, lam i * ∑ m ∈ Finset.range n, G.stageExp s (σs i) τ m := by
          have hpt : ∀ m ∈ Finset.range n,
              G.stageExp s σ_n τ m = ∑ i : Fin d, lam i * G.stageExp s (σs i) τ m :=
            fun m hm => hσ_mix τ m (Finset.mem_range.mp hm)
          rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)
        rw [hsum_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => by ring)
      rw [havg_mix]
      calc G.val n s - ε
          = (∑ i : Fin d, lam i) * (G.val n s - ε) := by rw [hlam_sum, one_mul]
        _ = ∑ i : Fin d, lam i * (G.val n s - ε) := Finset.sum_mul _ _ _
        _ ≤ ∑ i : Fin d, lam i * G.avgPayoff n s (σs i) τ :=
            Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hσs_opt i τ) (hlam_nn i))
    -- Check block-average accuracy of σ_n against τ_n (Eq. 5)
    have hσn_blocks : ∀ j : Fin K, |G.blockAvg L s σ_n τ_n j.1 - G.limitVal s| ≤ 2 * η := by
      intro j
      have hKL_le : K * L ≤ n := Nat.mul_div_le n K
      have hAj_eq : G.blockAvg L s σ_n τ_n j.1 = a j := by
        rw [← ha_eq, Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul, hσs_vec]
        simp_rw [G.blockAvg_eq_sum]
        have hsum_eq : ∑ m ∈ Finset.range L, G.stageExp s σ_n τ_n (j.1 * L + m) =
            ∑ i : Fin d, lam i * ∑ m ∈ Finset.range L, G.stageExp s (σs i) τ_n (j.1 * L + m) := by
          have hpt : ∀ m ∈ Finset.range L,
              G.stageExp s σ_n τ_n (j.1 * L + m) =
                ∑ i : Fin d, lam i * G.stageExp s (σs i) τ_n (j.1 * L + m) := by
            intro m hm
            have hmL : m < L := Finset.mem_range.mp hm
            have hlt_n : j.1 * L + m < n := by
              have h1 : (j.1 + 1) * L ≤ K * L := Nat.mul_le_mul_right L j.2
              have h2 : j.1 * L + m < (j.1 + 1) * L := by
                rw [Nat.add_mul, Nat.one_mul]; omega
              omega
            exact hσ_mix τ_n (j.1 * L + m) hlt_n
          rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)
        rw [hsum_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => by ring)
      rw [hAj_eq]
      have hnorm : |a j - G.limitVal s| ≤ ‖a - fun _ : Fin K => G.limitVal s‖ := by
        simpa only [Real.norm_eq_abs, Pi.sub_apply] using
          norm_le_pi_norm (a - fun _ : Fin K => G.limitVal s) j
      exact le_of_lt (hnorm.trans_lt ha_close)
    -- Step 5: Uniform prefix bound for all t ∈ [0, 1]
    have hpref : ∀ t ∈ Set.Icc (0 : ℝ) 1, G.prefixError n s σ_n τ_n t ≤ (33 / 32 : ℝ) * ε := by
      intro t ht
      have h1 := G.prefixError_le_of_blockAvg_bound hK1 hn1 hL1 (by linarith) hσn_blocks ht
      have h2CK : 2 * C / (K : ℝ) ≤ ε / 2 := by
        calc 2 * C / (K : ℝ) = 2 * (C / (K : ℝ)) := by ring
          _ ≤ 2 * (ε / 4) := by linarith only [hC_div_K]
          _ = ε / 2 := by ring
      have h2KCn : 2 * (K : ℝ) * C / (n : ℝ) ≤ ε / 32 := by
        have hle1 : 2 * (K : ℝ) * C / (n : ℝ) ≤ 8 * (K : ℝ) * C / (n : ℝ) := by
          have hnn : 0 ≤ (K : ℝ) * C / (n : ℝ) := by positivity
          have hr2 : 2 * (K : ℝ) * C / (n : ℝ) = 2 * ((K : ℝ) * C / (n : ℝ)) := by ring
          have hr8 : 8 * (K : ℝ) * C / (n : ℝ) = 8 * ((K : ℝ) * C / (n : ℝ)) := by ring
          linarith only [hnn, hr2, hr8]
        have hle2 : ε / (16 * (K : ℝ)) ≤ ε / 32 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [hε, hKge2]
        linarith only [hle1, h8KCn, hle2]
      dsimp only [η, C] at h1 h2CK h2KCn ⊢
      linarith
    exact ⟨σ_n, hσn_opt, hpref, G.supPrefixError_le_of_forall hpref⟩

-- Theorem 1 (Framework R-Op / Method B): Exact resolution of FRL-132
theorem theorem1_ROp {S Strat1 Strat2 Ω : Type*}
    [Nonempty S] [Nonempty Strat1] [Nonempty Strat2] [MeasurableSpace Ω]
    (G : RepeatedGame S Strat1 Strat2 Ω) (R : ROpStructure G)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ (n : ℕ), n₀ ≤ n → ∀ s : S,
        ∃ (σ_n : Strat1) (τ_n : Strat2),
          G.IsEpsOpt1 n s ε σ_n ∧ G.IsEpsOpt2 n s ε τ_n ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1, G.prefixError n s σ_n τ_n t ≤ (33 / 32 : ℝ) * ε) ∧
          G.supPrefixError n s σ_n τ_n ≤ (33 / 32 : ℝ) * ε ∧
          G.supPrefixError n s σ_n τ_n ≤ 3 * ε := by
  obtain ⟨δ, n₀, hδ_pos, hδ_lt, hn0_1, hmain⟩ :=
    steady_payoff_master G (hasBlockGuarantee_of_ROp R) hε
  refine ⟨n₀, hn0_1, fun n hn s => ?_⟩
  have hn1 : 1 ≤ n := le_trans hn0_1 hn
  obtain ⟨τ_n, hτ_opt⟩ := (G.hasValue n hn1 s).2 δ hδ_pos
  obtain ⟨σ_n, hσ_opt, hpref, hsup⟩ := hmain n hn s τ_n hτ_opt
  have hτ_eps : G.IsEpsOpt2 n s ε τ_n := fun σ => (hτ_opt σ).trans (by linarith)
  exact ⟨σ_n, τ_n, hσ_opt, hτ_eps, hpref, hsup, hsup.trans (by linarith)⟩

-- Theorem 1 (Framework R-Stoc / Method A): Exact resolution of FRL-132
theorem theorem1_RStoc {S Strat1 Strat2 Ω MixIdx : Type*}
    [Nonempty Strat1] [Nonempty Strat2]
    [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace MixIdx]
    (G : RepeatedGame S Strat1 Strat2 Ω) (RS : RStocStructure G MixIdx)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ (n : ℕ), n₀ ≤ n → ∀ s : S,
        ∃ (σ_n : Strat1) (τ_n : Strat2),
          G.IsEpsOpt1 n s ε σ_n ∧ G.IsEpsOpt2 n s ε τ_n ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1, G.prefixError n s σ_n τ_n t ≤ (33 / 32 : ℝ) * ε) ∧
          G.supPrefixError n s σ_n τ_n ≤ (33 / 32 : ℝ) * ε ∧
          G.supPrefixError n s σ_n τ_n ≤ 3 * ε := by
  obtain ⟨δ, n₀, hδ_pos, hδ_lt, hn0_1, hmain⟩ :=
    steady_payoff_master G (hasBlockGuarantee_of_RStoc RS) hε
  refine ⟨n₀, hn0_1, fun n hn s => ?_⟩
  have hn1 : 1 ≤ n := le_trans hn0_1 hn
  obtain ⟨τ_n, hτ_opt⟩ := (G.hasValue n hn1 s).2 δ hδ_pos
  obtain ⟨σ_n, hσ_opt, hpref, hsup⟩ := hmain n hn s τ_n hτ_opt
  have hτ_eps : G.IsEpsOpt2 n s ε τ_n := fun σ => (hτ_opt σ).trans (by linarith)
  exact ⟨σ_n, τ_n, hσ_opt, hτ_eps, hpref, hsup, hsup.trans (by linarith)⟩

-- Corollary 1 (Decoupled prefix tolerance ρ > 0 and arbitrary δ-optimal opponent τ_n)
theorem corollary1_of_blockGuarantee {S Strat1 Strat2 Ω : Type*}
    [Nonempty Strat1] [Nonempty Strat2] [MeasurableSpace Ω]
    (G : RepeatedGame S Strat1 Strat2 Ω) (hBG : HasBlockGuarantee G)
    {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ (δ : ℝ) (n₀ : ℕ), 0 < δ ∧ 1 ≤ n₀ ∧
      ∀ (n : ℕ), n₀ ≤ n → ∀ (s : S) (τ_n : Strat2), G.IsEpsOpt2 n s δ τ_n →
        ∃ σ_n : Strat1, G.IsEpsOpt1 n s ε σ_n ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1, G.prefixError n s σ_n τ_n t ≤ ρ) ∧
          G.supPrefixError n s σ_n τ_n ≤ ρ := by
  let εStar : ℝ := min ε ((32 / 33 : ℝ) * ρ)
  have hεStar : 0 < εStar := lt_min hε (by positivity)
  have hεStar_le_ε : εStar ≤ ε := min_le_left _ _
  have hεStar_le_ρ : (33 / 32 : ℝ) * εStar ≤ ρ := by
    have h1 : εStar ≤ (32 / 33 : ℝ) * ρ := min_le_right _ _
    linarith
  obtain ⟨δ, n₀, hδ_pos, _hδ_lt, hn0_1, hmain⟩ := steady_payoff_master G hBG hεStar
  refine ⟨δ, n₀, hδ_pos, hn0_1, fun n hn s τ_n hτ_opt => ?_⟩
  obtain ⟨σ_n, hσ_opt, hpref, hsup⟩ := hmain n hn s τ_n hτ_opt
  have hσ_eps : G.IsEpsOpt1 n s ε σ_n := fun τ => (by linarith : G.val n s - ε ≤ G.val n s - εStar).trans (hσ_opt τ)
  exact ⟨σ_n, hσ_eps, fun t ht => (hpref t ht).trans hεStar_le_ρ, hsup.trans hεStar_le_ρ⟩

theorem corollary1_ROp {S Strat1 Strat2 Ω : Type*}
    [Nonempty S] [Nonempty Strat1] [Nonempty Strat2] [MeasurableSpace Ω]
    (G : RepeatedGame S Strat1 Strat2 Ω) (R : ROpStructure G)
    {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ (δ : ℝ) (n₀ : ℕ), 0 < δ ∧ 1 ≤ n₀ ∧
      ∀ (n : ℕ), n₀ ≤ n → ∀ (s : S) (τ_n : Strat2), G.IsEpsOpt2 n s δ τ_n →
        ∃ σ_n : Strat1, G.IsEpsOpt1 n s ε σ_n ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1, G.prefixError n s σ_n τ_n t ≤ ρ) ∧
          G.supPrefixError n s σ_n τ_n ≤ ρ :=
  corollary1_of_blockGuarantee G (hasBlockGuarantee_of_ROp R) hε hρ

theorem corollary1_RStoc {S Strat1 Strat2 Ω MixIdx : Type*}
    [Nonempty Strat1] [Nonempty Strat2]
    [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace MixIdx]
    (G : RepeatedGame S Strat1 Strat2 Ω) (RS : RStocStructure G MixIdx)
    {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ (δ : ℝ) (n₀ : ℕ), 0 < δ ∧ 1 ≤ n₀ ∧
      ∀ (n : ℕ), n₀ ≤ n → ∀ (s : S) (τ_n : Strat2), G.IsEpsOpt2 n s δ τ_n →
        ∃ σ_n : Strat1, G.IsEpsOpt1 n s ε σ_n ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1, G.prefixError n s σ_n τ_n t ≤ ρ) ∧
          G.supPrefixError n s σ_n τ_n ≤ ρ :=
  corollary1_of_blockGuarantee G (hasBlockGuarantee_of_RStoc RS) hε hρ

end MainTheorems

section BehavioralRealization

open scoped BigOperators ENNReal
open Finset Set MeasureTheory ProbabilityTheory

-- Section 7: Proposition 7 (Behavioral realization of finite mixtures under perfect recall)

section PlayLaws

variable {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
variable {H1 H2 : ℕ → Type*} [∀ m, MeasurableSpace (H1 m)] [∀ m, MeasurableSpace (H2 m)]
variable {I J : Type*} [MeasurableSpace I] [MeasurableSpace J]

-- One-step play transition law given behavioral kernels σ_m and τ_m
noncomputable def stepMeasure
    (Q : ∀ m, Kernel (Ω m × I × J) (Ω (m + 1)))
    (π1 : ∀ m, Ω m → H1 m) (π2 : ∀ m, Ω m → H2 m)
    (σ : ∀ m, Kernel (H1 m) I) (τ : ∀ m, Kernel (H2 m) J)
    (m : ℕ) (ω : Ω m) : Measure (Ω (m + 1)) :=
  (σ m (π1 m ω)).bind (fun a => (τ m (π2 m ω)).bind (fun b => Q m (ω, a, b)))

private lemma measurable_inner_bind
    (Q : ∀ m, Kernel (Ω m × I × J) (Ω (m + 1)))
    (π2 : ∀ m, Ω m → H2 m) (hπ2 : ∀ m, Measurable (π2 m))
    (τ : ∀ m, Kernel (H2 m) J) [∀ m, IsMarkovKernel (τ m)] (m : ℕ) :
    Measurable (fun p : Ω m × I => (τ m (π2 m p.1)).bind (fun b => Q m (p.1, p.2, b))) := by
  refine Measure.measurable_of_measurable_coe _ (fun E hE => ?_)
  have hQ_meas : ∀ p : Ω m × I, Measurable (fun b : J => Q m (p.1, p.2, b)) := fun p =>
    (Kernel.measurable (Q m)).comp
      ((measurable_const : Measurable (fun _ : J => p.1)).prodMk
        ((measurable_const : Measurable (fun _ : J => p.2)).prodMk measurable_id))
  let κτ : Kernel (Ω m × I) J :=
    (τ m).comap (fun p : Ω m × I => π2 m p.1) ((hπ2 m).comp measurable_fst)
  haveI : IsSFiniteKernel κτ := inferInstance
  have hrew : (fun p : Ω m × I => ((τ m (π2 m p.1)).bind (fun b => Q m (p.1, p.2, b))) E) =
      fun p : Ω m × I => ∫⁻ b, Q m (p.1, p.2, b) E ∂(κτ p) := by
    ext p
    rw [Measure.bind_apply hE (hQ_meas p).aemeasurable]
    rfl
  rw [hrew]
  have hf : Measurable (Function.uncurry (fun (p : Ω m × I) (b : J) => Q m (p.1, p.2, b) E)) := by
    have h1 : Measurable (fun q : Ω m × I × J => Q m q E) := Kernel.measurable_coe (Q m) hE
    exact h1.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  exact hf.lintegral_kernel_prod_right

private lemma measurable_inner_bind_at
    (Q : ∀ m, Kernel (Ω m × I × J) (Ω (m + 1)))
    (π2 : ∀ m, Ω m → H2 m)
    (τ : ∀ m, Kernel (H2 m) J) [∀ m, IsMarkovKernel (τ m)] (m : ℕ) (ω : Ω m) :
    Measurable (fun a : I => (τ m (π2 m ω)).bind (fun b => Q m (ω, a, b))) := by
  refine Measure.measurable_of_measurable_coe _ (fun E hE => ?_)
  have hQ_meas : ∀ a : I, Measurable (fun b : J => Q m (ω, a, b)) := fun a =>
    (Kernel.measurable (Q m)).comp (measurable_prodMk_left.comp measurable_prodMk_left)
  let κτ : Kernel I J := Kernel.const I (τ m (π2 m ω))
  haveI : IsMarkovKernel κτ := ⟨fun _ => IsMarkovKernel.isProbabilityMeasure (κ := τ m) (π2 m ω)⟩
  have hrew : (fun a : I => ((τ m (π2 m ω)).bind (fun b => Q m (ω, a, b))) E) =
      fun a : I => ∫⁻ b, Q m (ω, a, b) E ∂(κτ a) := by
    ext a
    rw [Measure.bind_apply hE (hQ_meas a).aemeasurable]
    rfl
  rw [hrew]
  have hf : Measurable (Function.uncurry (fun (a : I) (b : J) => Q m (ω, a, b) E)) :=
    (Kernel.measurable_coe (Q m) hE).comp measurable_prodMk_left
  exact hf.lintegral_kernel_prod_right

lemma measurable_stepMeasure
    (Q : ∀ m, Kernel (Ω m × I × J) (Ω (m + 1)))
    (π1 : ∀ m, Ω m → H1 m) (hπ1 : ∀ m, Measurable (π1 m))
    (π2 : ∀ m, Ω m → H2 m) (hπ2 : ∀ m, Measurable (π2 m))
    (σ : ∀ m, Kernel (H1 m) I) [∀ m, IsMarkovKernel (σ m)]
    (τ : ∀ m, Kernel (H2 m) J) [∀ m, IsMarkovKernel (τ m)]
    (m : ℕ) :
    Measurable (stepMeasure Q π1 π2 σ τ m) := by
  refine Measure.measurable_of_measurable_coe _ (fun E hE => ?_)
  have hinner_meas := measurable_inner_bind Q π2 hπ2 τ m
  have hinner_ω : ∀ ω : Ω m, Measurable (fun a : I => (τ m (π2 m ω)).bind (fun b => Q m (ω, a, b))) :=
    fun ω => measurable_inner_bind_at Q π2 τ m ω
  let κσ : Kernel (Ω m) I := (σ m).comap (π1 m) (hπ1 m)
  haveI : IsSFiniteKernel κσ := inferInstance
  have hrew : (fun ω : Ω m => stepMeasure Q π1 π2 σ τ m ω E) =
      fun ω : Ω m => ∫⁻ a, ((τ m (π2 m ω)).bind (fun b => Q m (ω, a, b))) E ∂(κσ ω) := by
    ext ω
    unfold stepMeasure
    rw [Measure.bind_apply hE (hinner_ω ω).aemeasurable]
    rfl
  rw [hrew]
  have hf : Measurable (Function.uncurry (fun (ω : Ω m) (a : I) =>
      ((τ m (π2 m ω)).bind (fun b => Q m (ω, a, b))) E)) :=
    (Measure.measurable_coe hE).comp hinner_meas
  exact hf.lintegral_kernel_prod_right

-- Recursive full-play law at stage m
noncomputable def playLaw
    (ν0 : Measure (Ω 0))
    (Q : ∀ m, Kernel (Ω m × I × J) (Ω (m + 1)))
    (π1 : ∀ m, Ω m → H1 m) (π2 : ∀ m, Ω m → H2 m)
    (σ : ∀ m, Kernel (H1 m) I) (τ : ∀ m, Kernel (H2 m) J) :
    (m : ℕ) → Measure (Ω m)
  | 0 => ν0
  | m + 1 => (playLaw ν0 Q π1 π2 σ τ m).bind (stepMeasure Q π1 π2 σ τ m)

lemma stepMeasure_univ
    (Q : ∀ m, Kernel (Ω m × I × J) (Ω (m + 1))) [∀ m, IsMarkovKernel (Q m)]
    (π1 : ∀ m, Ω m → H1 m) (π2 : ∀ m, Ω m → H2 m)
    (σ : ∀ m, Kernel (H1 m) I) [∀ m, IsMarkovKernel (σ m)]
    (τ : ∀ m, Kernel (H2 m) J) [∀ m, IsMarkovKernel (τ m)]
    (m : ℕ) (ω : Ω m) :
    stepMeasure Q π1 π2 σ τ m ω Set.univ = 1 := by
  have hinner_meas : Measurable (fun a : I => (τ m (π2 m ω)).bind (fun b => Q m (ω, a, b))) :=
    measurable_inner_bind_at Q π2 τ m ω
  have hQ_meas : ∀ a : I, Measurable (fun b : J => Q m (ω, a, b)) := fun a =>
    (Kernel.measurable (Q m)).comp (measurable_prodMk_left.comp measurable_prodMk_left)
  unfold stepMeasure
  rw [Measure.bind_apply MeasurableSet.univ hinner_meas.aemeasurable]
  have hinner1 : ∀ a : I, ((τ m (π2 m ω)).bind (fun b => Q m (ω, a, b))) Set.univ = 1 := by
    intro a
    rw [Measure.bind_apply MeasurableSet.univ (hQ_meas a).aemeasurable]
    have hQ1 : ∀ b : J, Q m (ω, a, b) Set.univ = 1 := fun b =>
      (IsMarkovKernel.isProbabilityMeasure (κ := Q m) (ω, a, b)).measure_univ
    simp_rw [hQ1]
    rw [lintegral_const, (IsMarkovKernel.isProbabilityMeasure (κ := τ m) (π2 m ω)).measure_univ,
      one_mul]
  simp_rw [hinner1]
  rw [lintegral_const, (IsMarkovKernel.isProbabilityMeasure (κ := σ m) (π1 m ω)).measure_univ,
    one_mul]

lemma playLaw_isProbabilityMeasure
    (ν0 : Measure (Ω 0)) [IsProbabilityMeasure ν0]
    (Q : ∀ m, Kernel (Ω m × I × J) (Ω (m + 1))) [∀ m, IsMarkovKernel (Q m)]
    (π1 : ∀ m, Ω m → H1 m) (hπ1 : ∀ m, Measurable (π1 m))
    (π2 : ∀ m, Ω m → H2 m) (hπ2 : ∀ m, Measurable (π2 m))
    (σ : ∀ m, Kernel (H1 m) I) [∀ m, IsMarkovKernel (σ m)]
    (τ : ∀ m, Kernel (H2 m) J) [∀ m, IsMarkovKernel (τ m)]
    (m : ℕ) :
    IsProbabilityMeasure (playLaw ν0 Q π1 π2 σ τ m) := by
  induction m with
  | zero => exact ‹IsProbabilityMeasure ν0›
  | succ m ih =>
    constructor
    unfold playLaw
    rw [Measure.bind_apply MeasurableSet.univ
      (measurable_stepMeasure Q π1 hπ1 π2 hπ2 σ τ m).aemeasurable]
    simp_rw [stepMeasure_univ Q π1 π2 σ τ m]
    simp only [lintegral_const, measure_univ, one_mul]

-- Single-stage mixture kernel and weighted kernel constructors
private noncomputable def mixActionKernel {α : Type*} [MeasurableSpace α]
    {d : ℕ} (p : α → Fin d → ℝ) (hp_meas : ∀ i, Measurable (fun x => p x i))
    (μ : Fin d → Kernel α I) : Kernel α I :=
  Kernel.mk (fun x => ∑ i : Fin d, ENNReal.ofReal (p x i) • μ i x)
    (Measure.measurable_of_measurable_coe _ (fun A hA => by
      have hrew : (fun x => (∑ i : Fin d, ENNReal.ofReal (p x i) • μ i x) A) =
          fun x => ∑ i : Fin d, ENNReal.ofReal (p x i) * μ i x A := by
        ext x
        simp only [Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
      rw [hrew]
      exact Finset.measurable_sum _ (fun i _ =>
        (ENNReal.measurable_ofReal.comp (hp_meas i)).mul (Kernel.measurable_coe (μ i) hA))))

private lemma mixActionKernel_markov {α : Type*} [MeasurableSpace α]
    {d : ℕ} (p : α → Fin d → ℝ) (hp_meas : ∀ i, Measurable (fun x => p x i))
    (hp_nn : ∀ x i, 0 ≤ p x i) (hp_sum : ∀ x, ∑ i : Fin d, p x i = 1)
    (μ : Fin d → Kernel α I) [∀ i, IsMarkovKernel (μ i)] :
    IsMarkovKernel (mixActionKernel p hp_meas μ) := by
  refine ⟨fun x => ⟨?_⟩⟩
  show (∑ i : Fin d, ENNReal.ofReal (p x i) • μ i x) Set.univ = 1
  simp only [Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp_nn x i), hp_sum x, ENNReal.ofReal_one]

private noncomputable def weightedActionKernel {α : Type*} [MeasurableSpace α]
    (w : α → ℝ) (hw_meas : Measurable w) (μ : Kernel α I) : Kernel α I :=
  Kernel.mk (fun x => ENNReal.ofReal (w x) • μ x)
    (Measure.measurable_of_measurable_coe _ (fun A hA => by
      have hrew : (fun x => (ENNReal.ofReal (w x) • μ x) A) =
          fun x => ENNReal.ofReal (w x) * μ x A := by
        ext x; simp only [Measure.smul_apply, smul_eq_mul]
      rw [hrew]
      exact (ENNReal.measurable_ofReal.comp hw_meas).mul (Kernel.measurable_coe μ hA)))

private structure StagePosterior {α : Type*} [MeasurableSpace α] (d : ℕ) where
  p : α → Fin d → ℝ
  p_meas : ∀ i, Measurable (fun x => p x i)
  p_nn : ∀ x i, 0 ≤ p x i
  p_sum : ∀ x, ∑ i : Fin d, p x i = 1

end PlayLaws

section Prop7Density

variable {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
variable {H1 H2 : ℕ → Type*} [∀ m, MeasurableSpace (H1 m)] [∀ m, MeasurableSpace (H2 m)]
variable {I J : Type*} [MeasurableSpace I] [MeasurableSpace.CountablyGenerated I] [MeasurableSpace J]

private noncomputable def stageDensity {α : Type*} [MeasurableSpace α]
    {d : ℕ} (sp : StagePosterior (α := α) d) (μ : Fin d → Kernel α I) (i : Fin d) :
    α → I → ℝ :=
  let ν := mixActionKernel sp.p sp.p_meas μ
  let κ : Kernel α (I × Unit) :=
    (weightedActionKernel (fun x => sp.p x i) (sp.p_meas i) (μ i)).map (fun a => (a, ()))
  fun x a => κ.density ν x a Set.univ

private lemma stageDensity_props {α : Type*} [MeasurableSpace α]
    {d : ℕ} (sp : StagePosterior (α := α) d)
    (μ : Fin d → Kernel α I) [∀ i, IsMarkovKernel (μ i)] :
    let ν := mixActionKernel sp.p sp.p_meas μ
    (∀ i, Measurable (fun q : α × I => stageDensity sp μ i q.1 q.2)) ∧
    (∀ i x a, 0 ≤ stageDensity sp μ i x a) ∧
    (∀ i x, (ν x).withDensity (fun a => ENNReal.ofReal (stageDensity sp μ i x a)) =
      ENNReal.ofReal (sp.p x i) • μ i x) ∧
    (∀ x, ∀ᵐ a ∂(ν x), ∑ i : Fin d, stageDensity sp μ i x a = 1) := by
  intro ν
  have hν_markov : IsMarkovKernel ν := mixActionKernel_markov sp.p sp.p_meas sp.p_nn sp.p_sum μ
  haveI : IsMarkovKernel ν := hν_markov
  have hκν : ∀ i,
      ((weightedActionKernel (fun x => sp.p x i) (sp.p_meas i) (μ i)).map (fun a => (a, ()))).fst ≤
        ν := by
    intro i
    rw [Kernel.fst_map_id_prod _ measurable_const]
    intro x
    rw [Measure.le_iff']
    intro A
    show (ENNReal.ofReal (sp.p x i) • μ i x) A ≤
      (∑ j : Fin d, ENNReal.ofReal (sp.p x j) • μ j x) A
    simp only [Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
    exact Finset.single_le_sum (f := fun j : Fin d => ENNReal.ofReal (sp.p x j) * μ j x A)
      (fun _ _ => zero_le _) (Finset.mem_univ i)
  have hmeas : ∀ i, Measurable (fun q : α × I => stageDensity sp μ i q.1 q.2) := fun i =>
    Kernel.measurable_density _ _ MeasurableSet.univ
  have hnn : ∀ i x a, 0 ≤ stageDensity sp μ i x a := fun i x a =>
    Kernel.density_nonneg (hκν i) x a Set.univ
  have hwd : ∀ i x,
      (ν x).withDensity (fun a => ENNReal.ofReal (stageDensity sp μ i x a)) =
        ENNReal.ofReal (sp.p x i) • μ i x := by
    intro i x
    refine Measure.ext (fun A hA => ?_)
    rw [withDensity_apply _ hA]
    let κ : Kernel α (I × Unit) :=
      (weightedActionKernel (fun x => sp.p x i) (sp.p_meas i) (μ i)).map (fun a => (a, ()))
    have hset := Kernel.setIntegral_density (hκν i) x MeasurableSet.univ hA
    have hint_on : IntegrableOn (fun a => stageDensity sp μ i x a) A (ν x) :=
      (Kernel.integrable_density (hκν i) x MeasurableSet.univ).integrableOn
    have hnn_ae : 0 ≤ᶠ[ae ((ν x).restrict A)] (fun a => stageDensity sp μ i x a) :=
      ae_of_all _ (fun a => hnn i x a)
    have hlint := ofReal_integral_eq_lintegral_ofReal hint_on hnn_ae
    rw [← hlint]
    change ENNReal.ofReal (∫ a in A, κ.density ν x a Set.univ ∂ν x) = _
    rw [hset]
    have hpair_meas : Measurable (fun a : I => (a, ())) := measurable_id.prodMk measurable_const
    have hκ_eq : κ x (A ×ˢ Set.univ) = (ENNReal.ofReal (sp.p x i) • μ i x) A := by
      dsimp only [κ]
      rw [Kernel.map_apply _ hpair_meas,
        Measure.map_apply hpair_meas (hA.prod MeasurableSet.univ)]
      have hpre : (fun a : I => (a, ())) ⁻¹' (A ×ˢ Set.univ) = A := by ext a; simp
      rw [hpre]
      rfl
    rw [measureReal_def, hκ_eq, ENNReal.ofReal_toReal]
    simp only [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hae_sum : ∀ x, ∀ᵐ a ∂(ν x), ∑ i : Fin d, stageDensity sp μ i x a = 1 := by
    intro x
    haveI : IsProbabilityMeasure (ν x) := hν_markov.isProbabilityMeasure x
    have hq_meas : ∀ i : Fin d, Measurable (fun a : I => ENNReal.ofReal (stageDensity sp μ i x a)) := by
      intro i
      have h1 : Measurable (fun a : I => stageDensity sp μ i x a) :=
        Kernel.measurable_density_right _ _ MeasurableSet.univ x
      exact h1.ennreal_ofReal
    have hlint_eq : ∀ A : Set I, MeasurableSet A → ν x A < ⊤ →
        ∫⁻ a in A, (∑ i : Fin d, ENNReal.ofReal (stageDensity sp μ i x a)) ∂(ν x) =
        ∫⁻ _a in A, (1 : ℝ≥0∞) ∂(ν x) := by
      intro A hA _
      rw [lintegral_finset_sum (f := fun i a => ENNReal.ofReal (stageDensity sp μ i x a))
        _ (fun i _ => hq_meas i)]
      have hsum_i : ∑ i : Fin d, ∫⁻ a in A, ENNReal.ofReal (stageDensity sp μ i x a) ∂(ν x) =
          ∑ i : Fin d, (ENNReal.ofReal (sp.p x i) • μ i x) A := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← withDensity_apply _ hA, hwd i x]
      rw [hsum_i]
      have hνA : ∑ i : Fin d, (ENNReal.ofReal (sp.p x i) • μ i x) A = ν x A := by
        show ∑ i : Fin d, (ENNReal.ofReal (sp.p x i) • μ i x) A =
          (∑ i : Fin d, ENNReal.ofReal (sp.p x i) • μ i x) A
        simp only [Measure.coe_finset_sum, Finset.sum_apply]
      rw [hνA]
      simp only [setLIntegral_const, one_mul]
    have hae_enn : (fun a => ∑ i : Fin d, ENNReal.ofReal (stageDensity sp μ i x a)) =ᵐ[ν x]
        (fun _ => (1 : ℝ≥0∞)) :=
      ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
        (Finset.measurable_sum _ (fun i _ => hq_meas i)) measurable_const hlint_eq
    filter_upwards [hae_enn] with a ha
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hnn i x a)] at ha
    have h1 : ENNReal.ofReal (∑ i : Fin d, stageDensity sp μ i x a) = ENNReal.ofReal 1 := by
      simpa only [ENNReal.ofReal_one] using ha
    exact (ENNReal.ofReal_eq_ofReal_iff
      (Finset.sum_nonneg (fun i _ => hnn i x a)) zero_le_one).mp h1
  exact ⟨hmeas, hnn, hwd, hae_sum⟩

-- Recursive construction of the posterior family p_m : H1 m -> Delta(Fin d)
private noncomputable def buildPosterior
    {d : ℕ} (lam : Fin d → ℝ) (hlam_nn : ∀ i, 0 ≤ lam i) (hlam_sum : ∑ i : Fin d, lam i = 1)
    (σ : Fin d → (∀ m, Kernel (H1 m) I)) [∀ i m, IsMarkovKernel (σ i m)]
    (φ : ∀ m, H1 (m + 1) → H1 m × I) (hφ : ∀ m, Measurable (φ m)) :
    (m : ℕ) → StagePosterior (α := H1 m) d
  | 0 =>
    { p := fun _ i => lam i
      p_meas := fun _ => measurable_const
      p_nn := fun _ i => hlam_nn i
      p_sum := fun _ => hlam_sum }
  | m + 1 =>
    let prev := buildPosterior lam hlam_nn hlam_sum σ φ hφ m
    let q := stageDensity prev (fun i => σ i m)
    let props := stageDensity_props prev (fun i => σ i m)
    let good : Set (H1 m × I) := { z | ∑ j : Fin d, q j z.1 z.2 = 1 }
    have hgood_meas : MeasurableSet good := by
      have hsum_meas : Measurable (fun z : H1 m × I => ∑ j : Fin d, q j z.1 z.2) :=
        Finset.measurable_sum _ (fun j _ => props.1 j)
      exact hsum_meas (measurableSet_singleton 1)
    let p_next : H1 (m + 1) → Fin d → ℝ := fun h' i =>
      if φ m h' ∈ good then q i (φ m h').1 (φ m h').2 else lam i
    { p := p_next
      p_meas := fun i =>
        Measurable.ite (hφ m hgood_meas) ((props.1 i).comp (hφ m)) measurable_const
      p_nn := fun h' i => by
        dsimp only [p_next]
        split_ifs
        · exact props.2.1 i _ _
        · exact hlam_nn i
      p_sum := fun h' => by
        dsimp only [p_next]
        split_ifs with hg
        · exact hg
        · exact hlam_sum }

private lemma buildPosterior_zero_p
    {d : ℕ} (lam : Fin d → ℝ) (hlam_nn : ∀ i, 0 ≤ lam i) (hlam_sum : ∑ i : Fin d, lam i = 1)
    (σ : Fin d → (∀ m, Kernel (H1 m) I)) [∀ i m, IsMarkovKernel (σ i m)]
    (φ : ∀ m, H1 (m + 1) → H1 m × I) (hφ : ∀ m, Measurable (φ m))
    (h1 : H1 0) (i : Fin d) :
    (buildPosterior lam hlam_nn hlam_sum σ φ hφ 0).p h1 i = lam i := rfl

private lemma buildPosterior_succ_p
    {d : ℕ} (lam : Fin d → ℝ) (hlam_nn : ∀ i, 0 ≤ lam i) (hlam_sum : ∑ i : Fin d, lam i = 1)
    (σ : Fin d → (∀ m, Kernel (H1 m) I)) [∀ i m, IsMarkovKernel (σ i m)]
    (φ : ∀ m, H1 (m + 1) → H1 m × I) (hφ : ∀ m, Measurable (φ m))
    (m : ℕ) (h' : H1 (m + 1)) (i : Fin d) :
    (buildPosterior lam hlam_nn hlam_sum σ φ hφ (m + 1)).p h' i =
      let prev := buildPosterior lam hlam_nn hlam_sum σ φ hφ m
      let q := stageDensity prev (fun k => σ k m)
      if ∑ j : Fin d, q j (φ m h').1 (φ m h').2 = 1 then q i (φ m h').1 (φ m h').2 else lam i :=
  rfl

-- Behavioral strategy realizing the finite mixture
noncomputable def mixtureBehavioralStrategy
    {d : ℕ} (lam : Fin d → ℝ) (hlam_nn : ∀ i, 0 ≤ lam i) (hlam_sum : ∑ i : Fin d, lam i = 1)
    (σ : Fin d → (∀ m, Kernel (H1 m) I)) [∀ i m, IsMarkovKernel (σ i m)]
    (φ : ∀ m, H1 (m + 1) → H1 m × I) (hφ : ∀ m, Measurable (φ m))
    (m : ℕ) : Kernel (H1 m) I :=
  let sp := buildPosterior lam hlam_nn hlam_sum σ φ hφ m
  mixActionKernel sp.p sp.p_meas (fun i => σ i m)

lemma mixtureBehavioralStrategy_markov
    {d : ℕ} (lam : Fin d → ℝ) (hlam_nn : ∀ i, 0 ≤ lam i) (hlam_sum : ∑ i : Fin d, lam i = 1)
    (σ : Fin d → (∀ m, Kernel (H1 m) I)) [∀ i m, IsMarkovKernel (σ i m)]
    (φ : ∀ m, H1 (m + 1) → H1 m × I) (hφ : ∀ m, Measurable (φ m))
    (m : ℕ) :
    IsMarkovKernel (mixtureBehavioralStrategy lam hlam_nn hlam_sum σ φ hφ m) :=
  let sp := buildPosterior lam hlam_nn hlam_sum σ φ hφ m
  mixActionKernel_markov sp.p sp.p_meas sp.p_nn sp.p_sum (fun i => σ i m)

-- Core Proposition 7 Inductive Invariant (Eq. 7)
private lemma fullPlay_posterior_invariant
    (ν0 : Measure (Ω 0))
    (Q : ∀ m, Kernel (Ω m × I × J) (Ω (m + 1)))
    (π1 : ∀ m, Ω m → H1 m) (hπ1 : ∀ m, Measurable (π1 m))
    (π2 : ∀ m, Ω m → H2 m) (hπ2 : ∀ m, Measurable (π2 m))
    (φ : ∀ m, H1 (m + 1) → H1 m × I) (hφ : ∀ m, Measurable (φ m))
    (hrecall : ∀ m (ω : Ω m) (a : I) (b : J),
      ∀ᵐ ω' ∂(Q m (ω, a, b)), φ m (π1 (m + 1) ω') = (π1 m ω, a))
    {d : ℕ} (lam : Fin d → ℝ) (hlam_nn : ∀ i, 0 ≤ lam i) (hlam_sum : ∑ i : Fin d, lam i = 1)
    (σ : Fin d → (∀ m, Kernel (H1 m) I)) [∀ i m, IsMarkovKernel (σ i m)]
    (τ : ∀ m, Kernel (H2 m) J) [∀ m, IsMarkovKernel (τ m)]
    (m : ℕ) (i : Fin d) :
    ENNReal.ofReal (lam i) • playLaw ν0 Q π1 π2 (σ i) τ m =
      (playLaw ν0 Q π1 π2 (mixtureBehavioralStrategy lam hlam_nn hlam_sum σ φ hφ) τ m).withDensity
        (fun ω => ENNReal.ofReal ((buildPosterior lam hlam_nn hlam_sum σ φ hφ m).p (π1 m ω) i)) := by
  haveI hst_markov : ∀ k, IsMarkovKernel (mixtureBehavioralStrategy lam hlam_nn hlam_sum σ φ hφ k) :=
    mixtureBehavioralStrategy_markov lam hlam_nn hlam_sum σ φ hφ
  induction m with
  | zero =>
    refine Measure.ext (fun E hE => ?_)
    rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ hE]
    simp_rw [buildPosterior_zero_p]
    change ENNReal.ofReal (lam i) * ν0 E = ∫⁻ _ω in E, ENNReal.ofReal (lam i) ∂ν0
    rw [setLIntegral_const]
  | succ m ih =>
    set sp := buildPosterior lam hlam_nn hlam_sum σ φ hφ m with hsp_def
    set sp_next := buildPosterior lam hlam_nn hlam_sum σ φ hφ (m + 1) with hsp_next_def
    set σ_tilde := mixtureBehavioralStrategy lam hlam_nn hlam_sum σ φ hφ with hst_def
    have hprops := stageDensity_props sp (fun k => σ k m)
    have hQ_meas : ∀ (ω : Ω m) (a : I), Measurable (fun b : J => Q m (ω, a, b)) := fun ω a =>
      (Kernel.measurable (Q m)).comp (measurable_prodMk_left.comp measurable_prodMk_left)
    have hinner_meas : ∀ ω : Ω m, Measurable (fun a : I =>
        (τ m (π2 m ω)).bind (fun b => Q m (ω, a, b))) := fun ω =>
      measurable_inner_bind_at Q π2 τ m ω
    refine Measure.ext (fun E hE => ?_)
    rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ hE]
    have hlhs : ENNReal.ofReal (lam i) * playLaw ν0 Q π1 π2 (σ i) τ (m + 1) E =
        ∫⁻ ω, ENNReal.ofReal (sp.p (π1 m ω) i) * stepMeasure Q π1 π2 (σ i) τ m ω E
          ∂(playLaw ν0 Q π1 π2 σ_tilde τ m) := by
      have hstep_meas_i := measurable_stepMeasure Q π1 hπ1 π2 hπ2 (σ i) τ m
      change ENNReal.ofReal (lam i) *
        ((playLaw ν0 Q π1 π2 (σ i) τ m).bind (stepMeasure Q π1 π2 (σ i) τ m)) E = _
      rw [Measure.bind_apply hE hstep_meas_i.aemeasurable, ← smul_eq_mul, ← lintegral_smul_measure, ih]
      have hstep_coe : Measurable (fun ω => stepMeasure Q π1 π2 (σ i) τ m ω E) :=
        (Measure.measurable_coe hE).comp hstep_meas_i
      have hp_meas : Measurable (fun ω => ENNReal.ofReal (sp.p (π1 m ω) i)) :=
        ENNReal.measurable_ofReal.comp ((sp.p_meas i).comp (hπ1 m))
      rw [lintegral_withDensity_eq_lintegral_mul _ hp_meas hstep_coe]
      rfl
    have hpoint : ∀ ω : Ω m,
        ENNReal.ofReal (sp.p (π1 m ω) i) * stepMeasure Q π1 π2 (σ i) τ m ω E =
        ∫⁻ ω', E.indicator (fun z => ENNReal.ofReal (sp_next.p (π1 (m + 1) z) i)) ω'
          ∂(stepMeasure Q π1 π2 σ_tilde τ m ω) := by
      intro ω
      let g : I → ℝ≥0∞ := fun a => ((τ m (π2 m ω)).bind (fun b => Q m (ω, a, b))) E
      have hg_meas : Measurable g := (Measure.measurable_coe hE).comp (hinner_meas ω)
      have h1 : ENNReal.ofReal (sp.p (π1 m ω) i) * stepMeasure Q π1 π2 (σ i) τ m ω E =
          ∫⁻ a, ENNReal.ofReal (stageDensity sp (fun k => σ k m) i (π1 m ω) a) * g a
            ∂(σ_tilde m (π1 m ω)) := by
        unfold stepMeasure
        rw [Measure.bind_apply hE (hinner_meas ω).aemeasurable, ← smul_eq_mul, ← lintegral_smul_measure]
        have hwd_i : (σ_tilde m (π1 m ω)).withDensity
            (fun a => ENNReal.ofReal (stageDensity sp (fun k => σ k m) i (π1 m ω) a)) =
            ENNReal.ofReal (sp.p (π1 m ω) i) • σ i m (π1 m ω) := hprops.2.2.1 i (π1 m ω)
        rw [← hwd_i]
        have hq_meas : Measurable (fun a =>
            ENNReal.ofReal (stageDensity sp (fun k => σ k m) i (π1 m ω) a)) :=
          (Kernel.measurable_density_right _ _ MeasurableSet.univ (π1 m ω)).ennreal_ofReal
        rw [lintegral_withDensity_eq_lintegral_mul _ hq_meas hg_meas]
        rfl
      rw [h1]
      have hind_meas : Measurable (E.indicator
          (fun z => ENNReal.ofReal (sp_next.p (π1 (m + 1) z) i))) :=
        (ENNReal.measurable_ofReal.comp ((sp_next.p_meas i).comp (hπ1 (m + 1)))).indicator hE
      have hrhs_unfold :
          ∫⁻ ω', E.indicator (fun z => ENNReal.ofReal (sp_next.p (π1 (m + 1) z) i)) ω'
            ∂(stepMeasure Q π1 π2 σ_tilde τ m ω) =
          ∫⁻ a, (∫⁻ b, (∫⁻ ω', E.indicator (fun z => ENNReal.ofReal (sp_next.p (π1 (m + 1) z) i)) ω'
            ∂(Q m (ω, a, b))) ∂(τ m (π2 m ω))) ∂(σ_tilde m (π1 m ω)) := by
        unfold stepMeasure
        rw [Measure.lintegral_bind (hinner_meas ω).aemeasurable hind_meas.aemeasurable]
        refine lintegral_congr (fun a => ?_)
        rw [Measure.lintegral_bind (hQ_meas ω a).aemeasurable hind_meas.aemeasurable]
      rw [hrhs_unfold]
      refine lintegral_congr_ae ?_
      filter_upwards [hprops.2.2.2 (π1 m ω)] with a ha_sum
      dsimp only [g]
      rw [Measure.bind_apply hE (hQ_meas ω a).aemeasurable]
      have hQb_meas : Measurable (fun b : J => Q m (ω, a, b) E) :=
        (Kernel.measurable_coe (Q m) hE).comp (measurable_prodMk_left.comp measurable_prodMk_left)
      rw [← lintegral_const_mul _ hQb_meas]
      refine lintegral_congr (fun b => ?_)
      have hconst_ind : ENNReal.ofReal (stageDensity sp (fun k => σ k m) i (π1 m ω) a) *
            Q m (ω, a, b) E =
          ∫⁻ ω', E.indicator (fun _ =>
            ENNReal.ofReal (stageDensity sp (fun k => σ k m) i (π1 m ω) a)) ω'
            ∂(Q m (ω, a, b)) := by
        rw [lintegral_indicator hE, setLIntegral_const]
      rw [hconst_ind]
      refine lintegral_congr_ae ?_
      filter_upwards [hrecall m ω a b] with ω' hω'
      by_cases hmem : ω' ∈ E
      · simp only [Set.indicator_of_mem hmem]
        rw [hsp_next_def, buildPosterior_succ_p]
        dsimp only
        rw [← hsp_def, hω']
        simp only [ha_sum, ↓reduceIte]
      · simp only [Set.indicator_of_notMem hmem]
    rw [hlhs]
    simp_rw [hpoint]
    have hind_meas : Measurable (E.indicator
        (fun z => ENNReal.ofReal (sp_next.p (π1 (m + 1) z) i))) :=
      (ENNReal.measurable_ofReal.comp ((sp_next.p_meas i).comp (hπ1 (m + 1)))).indicator hE
    rw [← Measure.lintegral_bind
      (measurable_stepMeasure Q π1 hπ1 π2 hπ2 σ_tilde τ m).aemeasurable hind_meas.aemeasurable]
    rw [lintegral_indicator hE]
    rfl

-- Proposition 7 (Main statement): Behavioral realization of finite mixtures under perfect recall
theorem behavioral_realization_finite_mixture
    (ν0 : Measure (Ω 0))
    (Q : ∀ m, Kernel (Ω m × I × J) (Ω (m + 1)))
    (π1 : ∀ m, Ω m → H1 m) (hπ1 : ∀ m, Measurable (π1 m))
    (π2 : ∀ m, Ω m → H2 m) (hπ2 : ∀ m, Measurable (π2 m))
    (φ : ∀ m, H1 (m + 1) → H1 m × I) (hφ : ∀ m, Measurable (φ m))
    (hrecall : ∀ m (ω : Ω m) (a : I) (b : J),
      ∀ᵐ ω' ∂(Q m (ω, a, b)), φ m (π1 (m + 1) ω') = (π1 m ω, a))
    {d : ℕ} (lam : Fin d → ℝ) (hlam_nn : ∀ i, 0 ≤ lam i) (hlam_sum : ∑ i : Fin d, lam i = 1)
    (σ : Fin d → (∀ m, Kernel (H1 m) I)) [∀ i m, IsMarkovKernel (σ i m)] :
    ∃ (σ_tilde : ∀ m, Kernel (H1 m) I),
      (∀ m, IsMarkovKernel (σ_tilde m)) ∧
      (∀ (τ : ∀ m, Kernel (H2 m) J) [∀ m, IsMarkovKernel (τ m)] (m : ℕ),
        playLaw ν0 Q π1 π2 σ_tilde τ m =
          ∑ i : Fin d, ENNReal.ofReal (lam i) • playLaw ν0 Q π1 π2 (σ i) τ m) := by
  let σ_tilde := mixtureBehavioralStrategy lam hlam_nn hlam_sum σ φ hφ
  refine ⟨σ_tilde, mixtureBehavioralStrategy_markov lam hlam_nn hlam_sum σ φ hφ, ?_⟩
  intro τ _ m
  let sp := buildPosterior lam hlam_nn hlam_sum σ φ hφ m
  refine Measure.ext (fun E hE => ?_)
  simp only [Measure.coe_finset_sum, Finset.sum_apply]
  have hsum_wd : ∑ i : Fin d, (ENNReal.ofReal (lam i) • playLaw ν0 Q π1 π2 (σ i) τ m) E =
      ∑ i : Fin d, ∫⁻ ω in E, ENNReal.ofReal (sp.p (π1 m ω) i)
        ∂(playLaw ν0 Q π1 π2 σ_tilde τ m) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [fullPlay_posterior_invariant ν0 Q π1 hπ1 π2 hπ2 φ hφ hrecall lam hlam_nn hlam_sum σ τ m i,
      withDensity_apply _ hE]
  rw [hsum_wd, ← lintegral_finset_sum (f := fun i ω => ENNReal.ofReal (sp.p (π1 m ω) i))
    _ (fun i _ => ENNReal.measurable_ofReal.comp ((sp.p_meas i).comp (hπ1 m)))]
  have h1 : ∀ ω : Ω m, ∑ i : Fin d, ENNReal.ofReal (sp.p (π1 m ω) i) = 1 := by
    intro ω
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sp.p_nn (π1 m ω) i),
      sp.p_sum (π1 m ω), ENNReal.ofReal_one]
  simp_rw [h1]
  simp only [setLIntegral_const, one_mul]

-- Corollary of Proposition 7: Event probabilities (including mixed opponent τ) and expected payoffs
theorem behavioral_realization_expectation_and_mixed
    (ν0 : Measure (Ω 0)) [IsProbabilityMeasure ν0]
    (Q : ∀ m, Kernel (Ω m × I × J) (Ω (m + 1))) [∀ m, IsMarkovKernel (Q m)]
    (π1 : ∀ m, Ω m → H1 m) (hπ1 : ∀ m, Measurable (π1 m))
    (π2 : ∀ m, Ω m → H2 m) (hπ2 : ∀ m, Measurable (π2 m))
    (φ : ∀ m, H1 (m + 1) → H1 m × I) (hφ : ∀ m, Measurable (φ m))
    (hrecall : ∀ m (ω : Ω m) (a : I) (b : J),
      ∀ᵐ ω' ∂(Q m (ω, a, b)), φ m (π1 (m + 1) ω') = (π1 m ω, a))
    {d : ℕ} (lam : Fin d → ℝ) (hlam_nn : ∀ i, 0 ≤ lam i) (hlam_sum : ∑ i : Fin d, lam i = 1)
    (σ : Fin d → (∀ m, Kernel (H1 m) I)) [∀ i m, IsMarkovKernel (σ i m)] :
    ∃ (σ_tilde : ∀ m, Kernel (H1 m) I),
      (∀ m, IsMarkovKernel (σ_tilde m)) ∧
      (∀ (τ : ∀ m, Kernel (H2 m) J) [∀ m, IsMarkovKernel (τ m)] (m : ℕ)
        (E : Set (Ω m)),
        playLaw ν0 Q π1 π2 σ_tilde τ m E =
          ∑ i : Fin d, ENNReal.ofReal (lam i) * playLaw ν0 Q π1 π2 (σ i) τ m E) ∧
      (∀ (τ : ∀ m, Kernel (H2 m) J) [∀ m, IsMarkovKernel (τ m)] (m : ℕ)
        (f : Ω m → ℝ) (C : ℝ), Measurable f → (∀ ω, |f ω| ≤ C) →
        ∫ ω, f ω ∂(playLaw ν0 Q π1 π2 σ_tilde τ m) =
          ∑ i : Fin d, lam i * ∫ ω, f ω ∂(playLaw ν0 Q π1 π2 (σ i) τ m)) ∧
      (∀ {Ξ : Type*} [MeasurableSpace Ξ] (μMix : Measure Ξ)
        (τFam : Ξ → (∀ m, Kernel (H2 m) J)) [∀ ξ m, IsMarkovKernel (τFam ξ m)]
        (m : ℕ) (E : Set (Ω m)),
        (∀ i : Fin d, Measurable (fun ξ => playLaw ν0 Q π1 π2 (σ i) (τFam ξ) m E)) →
        ∫⁻ ξ, playLaw ν0 Q π1 π2 σ_tilde (τFam ξ) m E ∂μMix =
          ∑ i : Fin d, ENNReal.ofReal (lam i) *
            ∫⁻ ξ, playLaw ν0 Q π1 π2 (σ i) (τFam ξ) m E ∂μMix) := by
  obtain ⟨σ_tilde, hmark, hlaw⟩ :=
    behavioral_realization_finite_mixture ν0 Q π1 hπ1 π2 hπ2 φ hφ hrecall lam hlam_nn hlam_sum σ
  refine ⟨σ_tilde, hmark, ?_, ?_, ?_⟩
  · intro τ _ m E
    rw [hlaw τ m]
    simp only [Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  · intro τ _ m f C hf hfbdd
    rw [hlaw τ m]
    have hint : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        Integrable f (ENNReal.ofReal (lam i) • playLaw ν0 Q π1 π2 (σ i) τ m) := by
      intro i _
      haveI := playLaw_isProbabilityMeasure ν0 Q π1 hπ1 π2 hπ2 (σ i) τ m
      have hi : Integrable f (playLaw ν0 Q π1 π2 (σ i) τ m) :=
        Integrable.of_bound hf.aestronglyMeasurable C
          (ae_of_all _ (fun ω => by simpa only [Real.norm_eq_abs] using hfbdd ω))
      exact hi.smul_measure ENNReal.ofReal_ne_top
    rw [integral_finset_sum_measure hint]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hlam_nn i), smul_eq_mul]
  · intro Ξ _ μMix τFam _ m E hmeas_i
    have hpt : ∀ ξ : Ξ, playLaw ν0 Q π1 π2 σ_tilde (τFam ξ) m E =
        ∑ i : Fin d, ENNReal.ofReal (lam i) * playLaw ν0 Q π1 π2 (σ i) (τFam ξ) m E := by
      intro ξ
      rw [hlaw (τFam ξ) m]
      simp only [Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
    simp_rw [hpt]
    rw [lintegral_finset_sum (f := fun i ξ =>
      ENNReal.ofReal (lam i) * playLaw ν0 Q π1 π2 (σ i) (τFam ξ) m E)
      _ (fun i _ => (hmeas_i i).const_mul _)]
    refine Finset.sum_congr rfl (fun i _ => lintegral_const_mul _ (hmeas_i i))

end Prop7Density

end BehavioralRealization

-- Section 8: Public Certificate Specifications and Checked Declarations

namespace Certificate

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

def gameValueMinimaxEquivSpec : Prop :=
  ∀ {Strat1 Strat2 : Type} [Nonempty Strat1] [Nonempty Strat2]
    (payoff : Strat1 → Strat2 → ℝ) (V : ℝ),
    (∃ B : ℝ, ∀ σ τ, |payoff σ τ| ≤ B) →
    (HasGameValue payoff V ↔
      (⨆ σ : Strat1, ⨅ τ : Strat2, payoff σ τ) = V ∧
      (⨅ τ : Strat2, ⨆ σ : Strat1, payoff σ τ) = V)

theorem checkedGameValueMinimaxEquiv : gameValueMinimaxEquivSpec :=
  fun _ _ hB => hasGameValue_iff_iSup_iInf hB

def strictSeparatingHyperplaneSpec : Prop :=
  ∀ (K : ℕ) (P Q : Set (Fin K → ℝ)),
    P.Nonempty → Q.Nonempty → Disjoint P Q →
    IsCompact P → IsCompact Q → Convex ℝ P → Convex ℝ Q →
    ∃ u : Fin K → ℝ, l1Norm u = 1 ∧
      sSup ((fun a => dotProd u a) '' P) < sInf ((fun b => dotProd u b) '' Q)

theorem checkedStrictSeparatingHyperplane : strictSeparatingHyperplaneSpec :=
  fun _ _ _ hPne hQne hdisj hPcomp hQcomp hPconv hQconv =>
    strict_separating_hyperplane hPne hQne hdisj hPcomp hQcomp hPconv hQconv

def caratheodoryFinDimSpec : Prop :=
  ∀ (K : ℕ) (E : Set (Fin K → ℝ)) (a : Fin K → ℝ),
    a ∈ convexHull ℝ E →
    ∃ (d : ℕ), 1 ≤ d ∧ d ≤ K + 1 ∧
      ∃ (e : Fin d → (Fin K → ℝ)) (lam : Fin d → ℝ),
        (∀ i, e i ∈ E) ∧ (∀ i, 0 ≤ lam i) ∧
        (∑ i : Fin d, lam i = 1) ∧ (∑ i : Fin d, lam i • e i = a)

theorem checkedCaratheodoryFinDim : caratheodoryFinDimSpec :=
  fun _ _ _ ha => caratheodory_fin_dim ha

def dualLInfL1CriterionSpec : Prop :=
  ∀ (K : ℕ) (C η : ℝ) (E : Set (Fin K → ℝ)) (v : Fin K → ℝ),
    0 ≤ C → E.Nonempty → (∀ x ∈ E, ‖x‖ ≤ C) → 0 < η →
    (∀ u : Fin K → ℝ, l1Norm u = 1 → ∃ e ∈ E, -η ≤ dotProd u (e - v)) →
    ∃ a ∈ convexHull ℝ E, ‖a - v‖ < 2 * η

theorem checkedDualLInfL1Criterion : dualLInfL1CriterionSpec :=
  fun _ _ _ _ _ hC hEne hEbdd hη hdual =>
    dual_lInf_l1_criterion hC hEne hEbdd hη hdual

def blockWeightedValueBoundROpSpec : Prop :=
  ∀ {S Strat1 Strat2 Ω : Type}
    [Nonempty S] [Nonempty Strat1] [Nonempty Strat2] [MeasurableSpace Ω]
    (G : RepeatedGame S Strat1 Strat2 Ω) (R : ROpStructure G)
    (K L Nδ : ℕ) (δ : ℝ) (u : Fin K → ℝ),
    2 ≤ K → 0 < δ → 1 ≤ Nδ →
    (∀ (m : ℕ), Nδ ≤ m → ∀ x : S, |G.val m x - G.limitVal x| ≤ δ) →
    3 * Nδ + 3 ≤ L → l1Norm u = 1 →
    supNorm (fun s =>
      shapleyBackward R.Ψ (K * L) (blockStageWeights u L) (K * L) s -
        tailWeight (blockWeight u) 0 * G.limitVal s) ≤
      3 * G.bound / (L : ℝ) + 3 * (K : ℝ) * δ ∧
    ∀ s : S, ∃ σ : Strat1, ∀ τ : Strat2,
      tailWeight (blockWeight u) 0 * G.limitVal s -
        (3 * G.bound / (L : ℝ) + 5 * (K : ℝ) * δ) ≤
      ∑ j : Fin K, blockWeight u j * G.blockAvg L s σ τ j.1

theorem checkedBlockWeightedValueBoundROp : blockWeightedValueBoundROpSpec :=
  fun G R _ _ _ _ _ hK hδ hN1 hNδ hL hu =>
    ⟨block_weighted_value_bound_ROp G R hK hδ hN1 hNδ hL hu,
     fun s => block_weighted_guarantee_ROp G R hK hδ hN1 hNδ hL hu s⟩

def blockConcatenationBoundRStocSpec : Prop :=
  ∀ {S Strat1 Strat2 Ω MixIdx : Type}
    [Nonempty Strat1] [Nonempty Strat2]
    [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace MixIdx]
    (G : RepeatedGame S Strat1 Strat2 Ω) (_RS : RStocStructure G MixIdx)
    (K L Nδ : ℕ) (δ : ℝ) (u : Fin K → ℝ),
    2 ≤ K → 0 < δ → 1 ≤ Nδ →
    (∀ (m : ℕ), Nδ ≤ m → ∀ x : S, |G.val m x - G.limitVal x| ≤ δ) →
    3 * Nδ + 3 ≤ L → l1Norm u = 1 →
    ∃ σ_u : Strat1, ∀ (s : S) (τ : Strat2),
      tailWeight (blockWeight u) 0 * G.limitVal s -
        (3 * G.bound / (L : ℝ) + 5 * (K : ℝ) * δ) ≤
      ∑ j : Fin K, blockWeight u j * G.blockAvg L s σ_u τ j.1

theorem checkedBlockConcatenationBoundRStoc : blockConcatenationBoundRStocSpec :=
  fun G RS _ _ _ _ _ hK hδ hN1 hNδ hL hu =>
    block_concatenation_bound_RStoc G RS hK hδ hN1 hNδ hL hu

def theorem1ROpSpec : Prop :=
  ∀ {S Strat1 Strat2 Ω : Type}
    [Nonempty S] [Nonempty Strat1] [Nonempty Strat2] [MeasurableSpace Ω]
    (G : RepeatedGame S Strat1 Strat2 Ω) (_R : ROpStructure G)
    (ε : ℝ), 0 < ε →
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ (n : ℕ), n₀ ≤ n → ∀ s : S,
        ∃ (σ_n : Strat1) (τ_n : Strat2),
          G.IsEpsOpt1 n s ε σ_n ∧ G.IsEpsOpt2 n s ε τ_n ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1, G.prefixError n s σ_n τ_n t ≤ (33 / 32 : ℝ) * ε) ∧
          G.supPrefixError n s σ_n τ_n ≤ (33 / 32 : ℝ) * ε ∧
          G.supPrefixError n s σ_n τ_n ≤ 3 * ε

theorem checkedTheorem1ROp : theorem1ROpSpec :=
  fun G R _ hε => theorem1_ROp G R hε

def theorem1RStocSpec : Prop :=
  ∀ {S Strat1 Strat2 Ω MixIdx : Type}
    [Nonempty Strat1] [Nonempty Strat2]
    [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace MixIdx]
    (G : RepeatedGame S Strat1 Strat2 Ω) (_RS : RStocStructure G MixIdx)
    (ε : ℝ), 0 < ε →
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ (n : ℕ), n₀ ≤ n → ∀ s : S,
        ∃ (σ_n : Strat1) (τ_n : Strat2),
          G.IsEpsOpt1 n s ε σ_n ∧ G.IsEpsOpt2 n s ε τ_n ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1, G.prefixError n s σ_n τ_n t ≤ (33 / 32 : ℝ) * ε) ∧
          G.supPrefixError n s σ_n τ_n ≤ (33 / 32 : ℝ) * ε ∧
          G.supPrefixError n s σ_n τ_n ≤ 3 * ε

theorem checkedTheorem1RStoc : theorem1RStocSpec :=
  fun G RS _ hε => theorem1_RStoc G RS hε

def corollary1ROpSpec : Prop :=
  ∀ {S Strat1 Strat2 Ω : Type}
    [Nonempty S] [Nonempty Strat1] [Nonempty Strat2] [MeasurableSpace Ω]
    (G : RepeatedGame S Strat1 Strat2 Ω) (_R : ROpStructure G)
    (ε ρ : ℝ), 0 < ε → 0 < ρ →
    ∃ (δ : ℝ) (n₀ : ℕ), 0 < δ ∧ 1 ≤ n₀ ∧
      ∀ (n : ℕ), n₀ ≤ n → ∀ (s : S) (τ_n : Strat2), G.IsEpsOpt2 n s δ τ_n →
        ∃ σ_n : Strat1, G.IsEpsOpt1 n s ε σ_n ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1, G.prefixError n s σ_n τ_n t ≤ ρ) ∧
          G.supPrefixError n s σ_n τ_n ≤ ρ

theorem checkedCorollary1ROp : corollary1ROpSpec :=
  fun G R _ _ hε hρ => corollary1_ROp G R hε hρ

def corollary1RStocSpec : Prop :=
  ∀ {S Strat1 Strat2 Ω MixIdx : Type}
    [Nonempty Strat1] [Nonempty Strat2]
    [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace MixIdx]
    (G : RepeatedGame S Strat1 Strat2 Ω) (_RS : RStocStructure G MixIdx)
    (ε ρ : ℝ), 0 < ε → 0 < ρ →
    ∃ (δ : ℝ) (n₀ : ℕ), 0 < δ ∧ 1 ≤ n₀ ∧
      ∀ (n : ℕ), n₀ ≤ n → ∀ (s : S) (τ_n : Strat2), G.IsEpsOpt2 n s δ τ_n →
        ∃ σ_n : Strat1, G.IsEpsOpt1 n s ε σ_n ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1, G.prefixError n s σ_n τ_n t ≤ ρ) ∧
          G.supPrefixError n s σ_n τ_n ≤ ρ

theorem checkedCorollary1RStoc : corollary1RStocSpec :=
  fun G RS _ _ hε hρ => corollary1_RStoc G RS hε hρ

def behavioralRealizationProp7Spec : Prop :=
  ∀ {Ω : ℕ → Type} [∀ m, MeasurableSpace (Ω m)]
    {H1 H2 : ℕ → Type} [∀ m, MeasurableSpace (H1 m)] [∀ m, MeasurableSpace (H2 m)]
    {I J : Type} [MeasurableSpace I] [MeasurableSpace.CountablyGenerated I] [MeasurableSpace J]
    (ν0 : Measure (Ω 0)) [IsProbabilityMeasure ν0]
    (Q : ∀ m, Kernel (Ω m × I × J) (Ω (m + 1))) [∀ m, IsMarkovKernel (Q m)]
    (π1 : ∀ m, Ω m → H1 m) (_hπ1 : ∀ m, Measurable (π1 m))
    (π2 : ∀ m, Ω m → H2 m) (_hπ2 : ∀ m, Measurable (π2 m))
    (φ : ∀ m, H1 (m + 1) → H1 m × I) (_hφ : ∀ m, Measurable (φ m))
    (_hrecall : ∀ m (ω : Ω m) (a : I) (b : J),
      ∀ᵐ ω' ∂(Q m (ω, a, b)), φ m (π1 (m + 1) ω') = (π1 m ω, a))
    (d : ℕ) (lam : Fin d → ℝ), (∀ i, 0 ≤ lam i) → (∑ i : Fin d, lam i = 1) →
    ∀ (σ : Fin d → (∀ m, Kernel (H1 m) I)) [∀ i m, IsMarkovKernel (σ i m)],
    ∃ (σ_tilde : ∀ m, Kernel (H1 m) I),
      (∀ m, IsMarkovKernel (σ_tilde m)) ∧
      (∀ (τ : ∀ m, Kernel (H2 m) J) [∀ m, IsMarkovKernel (τ m)] (m : ℕ)
        (E : Set (Ω m)),
        playLaw ν0 Q π1 π2 σ_tilde τ m E =
          ∑ i : Fin d, ENNReal.ofReal (lam i) * playLaw ν0 Q π1 π2 (σ i) τ m E) ∧
      (∀ (τ : ∀ m, Kernel (H2 m) J) [∀ m, IsMarkovKernel (τ m)] (m : ℕ)
        (f : Ω m → ℝ) (C : ℝ), Measurable f → (∀ ω, |f ω| ≤ C) →
        ∫ ω, f ω ∂(playLaw ν0 Q π1 π2 σ_tilde τ m) =
          ∑ i : Fin d, lam i * ∫ ω, f ω ∂(playLaw ν0 Q π1 π2 (σ i) τ m)) ∧
      (∀ {Ξ : Type} [MeasurableSpace Ξ] (μMix : Measure Ξ)
        (τFam : Ξ → (∀ m, Kernel (H2 m) J)) [∀ ξ m, IsMarkovKernel (τFam ξ m)]
        (m : ℕ) (E : Set (Ω m)),
        (∀ i : Fin d, Measurable (fun ξ => playLaw ν0 Q π1 π2 (σ i) (τFam ξ) m E)) →
        ∫⁻ ξ, playLaw ν0 Q π1 π2 σ_tilde (τFam ξ) m E ∂μMix =
          ∑ i : Fin d, ENNReal.ofReal (lam i) *
            ∫⁻ ξ, playLaw ν0 Q π1 π2 (σ i) (τFam ξ) m E ∂μMix)

theorem checkedBehavioralRealizationProp7 : behavioralRealizationProp7Spec := by
  intro _ _ _ _ _ _ _ _ _ _ _ ν0 _ Q _ π1 hπ1 π2 hπ2 φ hφ hrecall _ lam hlam_nn hlam_sum σ _
  exact behavioral_realization_expectation_and_mixed
    ν0 Q π1 hπ1 π2 hπ2 φ hφ hrecall lam hlam_nn hlam_sum σ

end Certificate

end FrontierRL.SteadyPayoff132

-- Public target comparisons and axiom reports.
example : FrontierRL.SteadyPayoff132.Certificate.gameValueMinimaxEquivSpec := FrontierRL.SteadyPayoff132.Certificate.checkedGameValueMinimaxEquiv
#print axioms FrontierRL.SteadyPayoff132.Certificate.checkedGameValueMinimaxEquiv
example : FrontierRL.SteadyPayoff132.Certificate.strictSeparatingHyperplaneSpec := FrontierRL.SteadyPayoff132.Certificate.checkedStrictSeparatingHyperplane
#print axioms FrontierRL.SteadyPayoff132.Certificate.checkedStrictSeparatingHyperplane
example : FrontierRL.SteadyPayoff132.Certificate.caratheodoryFinDimSpec := FrontierRL.SteadyPayoff132.Certificate.checkedCaratheodoryFinDim
#print axioms FrontierRL.SteadyPayoff132.Certificate.checkedCaratheodoryFinDim
example : FrontierRL.SteadyPayoff132.Certificate.dualLInfL1CriterionSpec := FrontierRL.SteadyPayoff132.Certificate.checkedDualLInfL1Criterion
#print axioms FrontierRL.SteadyPayoff132.Certificate.checkedDualLInfL1Criterion
example : FrontierRL.SteadyPayoff132.Certificate.blockWeightedValueBoundROpSpec := FrontierRL.SteadyPayoff132.Certificate.checkedBlockWeightedValueBoundROp
#print axioms FrontierRL.SteadyPayoff132.Certificate.checkedBlockWeightedValueBoundROp
example : FrontierRL.SteadyPayoff132.Certificate.blockConcatenationBoundRStocSpec := FrontierRL.SteadyPayoff132.Certificate.checkedBlockConcatenationBoundRStoc
#print axioms FrontierRL.SteadyPayoff132.Certificate.checkedBlockConcatenationBoundRStoc
example : FrontierRL.SteadyPayoff132.Certificate.theorem1ROpSpec := FrontierRL.SteadyPayoff132.Certificate.checkedTheorem1ROp
#print axioms FrontierRL.SteadyPayoff132.Certificate.checkedTheorem1ROp
example : FrontierRL.SteadyPayoff132.Certificate.theorem1RStocSpec := FrontierRL.SteadyPayoff132.Certificate.checkedTheorem1RStoc
#print axioms FrontierRL.SteadyPayoff132.Certificate.checkedTheorem1RStoc
example : FrontierRL.SteadyPayoff132.Certificate.corollary1ROpSpec := FrontierRL.SteadyPayoff132.Certificate.checkedCorollary1ROp
#print axioms FrontierRL.SteadyPayoff132.Certificate.checkedCorollary1ROp
example : FrontierRL.SteadyPayoff132.Certificate.corollary1RStocSpec := FrontierRL.SteadyPayoff132.Certificate.checkedCorollary1RStoc
#print axioms FrontierRL.SteadyPayoff132.Certificate.checkedCorollary1RStoc
example : FrontierRL.SteadyPayoff132.Certificate.behavioralRealizationProp7Spec := FrontierRL.SteadyPayoff132.Certificate.checkedBehavioralRealizationProp7
#print axioms FrontierRL.SteadyPayoff132.Certificate.checkedBehavioralRealizationProp7

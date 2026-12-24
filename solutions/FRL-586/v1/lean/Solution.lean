-- Standalone Lean 4.24.0 + Mathlib formalization for FRL-586:
-- "Can peer scores make learning raters settle on a common relabeling of three signals?"
-- Explicit k = 5 surjectivity-gated Correlated Agreement mechanism with alternating
-- super-exponential epochs L_e = 2^(e^2), Ionescu-Tulcea trajectory measure, and
-- almost-sure convergence to a common bijection for every full-support covariance-sign law.
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

set_option autoImplicit false

namespace FrontierRL
namespace PeerPrediction586

open Finset Function MeasureTheory Preorder ProbabilityTheory
open scoped ENNReal BigOperators

-- ============================================================================
-- Section 1: Finite Signal Space, Maps, Bijections, and Combinatorics
-- ============================================================================

abbrev Sig := Fin 3
abbrev Map3 := Sig → Sig

noncomputable instance : DecidablePred (fun f : Map3 => Function.Bijective f) :=
  Classical.decPred _

noncomputable def bijFinset : Finset Map3 :=
  Finset.univ.filter (fun f : Map3 => Function.Bijective f)

noncomputable def nonBijFinset : Finset Map3 :=
  Finset.univ.filter (fun f : Map3 => ¬ Function.Bijective f)

lemma mem_bijFinset {f : Map3} : f ∈ bijFinset ↔ Function.Bijective f := by
  simp [bijFinset]

lemma mem_nonBijFinset {f : Map3} : f ∈ nonBijFinset ↔ ¬ Function.Bijective f := by
  simp [nonBijFinset]

lemma card_sig : Fintype.card Sig = 3 := by simp

lemma card_map3 : Fintype.card Map3 = 27 := by
  simp

lemma card_bijFinset : bijFinset.card = 6 := by
  have hbij : bijFinset.card = Fintype.card (Equiv.Perm Sig) := by
    refine Finset.card_bij (fun f hf => Equiv.ofBijective f (mem_bijFinset.1 hf)) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro f₁ _ f₂ _ h
      funext x
      have := Equiv.congr_fun h x
      simpa using this
    · intro e _
      exact ⟨e, mem_bijFinset.2 e.bijective, by ext x; rfl⟩
  rw [hbij, Fintype.card_perm, card_sig]
  decide

lemma card_nonBijFinset : nonBijFinset.card = 21 := by
  have hdisj : Disjoint bijFinset nonBijFinset := by
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    exact (mem_nonBijFinset.1 hf2) (mem_bijFinset.1 hf1)
  have hunion : bijFinset ∪ nonBijFinset = Finset.univ := by
    ext f
    simp [bijFinset, nonBijFinset, em]
  have hsum : bijFinset.card + nonBijFinset.card = 27 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, card_map3]
  rw [card_bijFinset] at hsum
  omega

lemma bijFinset_nonempty : bijFinset.Nonempty :=
  ⟨id, mem_bijFinset.2 Function.bijective_id⟩

lemma card_erase_map3 (f₀ : Map3) : (Finset.univ.erase f₀).card = 26 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ f₀), Finset.card_univ, card_map3]

noncomputable def mapIdx : Map3 ≃ Fin 27 :=
  (Fintype.equivFin Map3).trans (finCongr card_map3)

noncomputable def bijPairs : Finset (Map3 × Map3) :=
  (bijFinset ×ˢ bijFinset).filter (fun p => mapIdx p.1 < mapIdx p.2)

lemma mem_bijPairs {p : Map3 × Map3} :
    p ∈ bijPairs ↔ Function.Bijective p.1 ∧ Function.Bijective p.2 ∧ mapIdx p.1 < mapIdx p.2 := by
  simp [bijPairs, mem_bijFinset, and_assoc]

lemma card_bijPairs : bijPairs.card = 15 := by
  let S := bijFinset ×ˢ bijFinset
  let A := S.filter (fun p => mapIdx p.1 < mapIdx p.2)
  let B := S.filter (fun p => mapIdx p.2 < mapIdx p.1)
  let C := S.filter (fun p => mapIdx p.1 = mapIdx p.2)
  have hAB : A.card = B.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [A, B, S, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      simp only [A, B, S, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨(p.2, p.1), ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩
  have hC : C.card = 6 := by
    have : C.card = bijFinset.card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        simp only [C, S, Finset.mem_filter, Finset.mem_product] at hp
        exact hp.1.1
      · intro p₁ hp₁ p₂ hp₂ h1
        simp only [C, S, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
        have heq1 : p₁.1 = p₁.2 := mapIdx.injective hp₁.2
        have heq2 : p₂.1 = p₂.2 := mapIdx.injective hp₂.2
        exact Prod.ext h1 (heq1.symm.trans (h1.trans heq2))
      · intro f hf
        exact ⟨(f, f), by simp [C, S, hf], rfl⟩
    rw [this, card_bijFinset]
  have hdAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [A, B, Finset.mem_filter] at h1 h2
    exact lt_asymm h1.2 h2.2
  have hdABC : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [A, B, C, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with h1 | h1
    · exact ne_of_lt h1.2 h2.2
    · exact ne_of_gt h1.2 h2.2
  have hunion : A ∪ B ∪ C = S := by
    ext p
    simp only [A, B, C, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((h | h) | h) <;> exact h.1
    · intro hp
      rcases lt_trichotomy (mapIdx p.1) (mapIdx p.2) with h | h | h
      · exact Or.inl (Or.inl ⟨hp, h⟩)
      · exact Or.inr ⟨hp, h⟩
      · exact Or.inl (Or.inr ⟨hp, h⟩)
  have hS : S.card = 36 := by
    simp [S, Finset.card_product, card_bijFinset]
  have htot : A.card + B.card + C.card = 36 := by
    rw [← Finset.card_union_of_disjoint hdAB, ← Finset.card_union_of_disjoint hdABC, hunion, hS]
  change A.card = 15
  omega

lemma mem_bijPairs_or_swap {σ₁ σ₂ : Map3} (h1 : Function.Bijective σ₁)
    (h2 : Function.Bijective σ₂) (hne : σ₁ ≠ σ₂) :
    (σ₁, σ₂) ∈ bijPairs ∨ (σ₂, σ₁) ∈ bijPairs := by
  have hne' : mapIdx σ₁ ≠ mapIdx σ₂ := fun h => hne (mapIdx.injective h)
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · exact Or.inl (mem_bijPairs.2 ⟨h1, h2, hlt⟩)
  · exact Or.inr (mem_bijPairs.2 ⟨h2, h1, hgt⟩)

lemma surj_triple_iff (f : Map3) (x₁ x₂ x₃ : Sig) :
    ({f x₁, f x₂, f x₃} : Finset Sig) = Finset.univ ↔
      Function.Bijective f ∧ ({x₁, x₂, x₃} : Finset Sig) = Finset.univ := by
  have himg : ({f x₁, f x₂, f x₃} : Finset Sig) = ({x₁, x₂, x₃} : Finset Sig).image f := by
    simp [Finset.image_insert]
  constructor
  · intro h
    have hsurj : Function.Surjective f := by
      intro y
      have hy : y ∈ ({x₁, x₂, x₃} : Finset Sig).image f := by
        rw [← himg, h]; exact Finset.mem_univ y
      rcases Finset.mem_image.1 hy with ⟨x, _, rfl⟩
      exact ⟨x, rfl⟩
    have hbij : Function.Bijective f :=
      (Finite.injective_iff_surjective.2 hsurj) |> fun hinj => ⟨hinj, hsurj⟩
    refine ⟨hbij, ?_⟩
    apply Finset.eq_univ_of_card
    have hcard : (({x₁, x₂, x₃} : Finset Sig).image f).card = 3 := by
      rw [← himg, h, Finset.card_univ, card_sig]
    rw [Finset.card_image_of_injective _ hbij.1] at hcard
    rw [card_sig]
    exact hcard
  · rintro ⟨hbij, hx⟩
    rw [himg, hx]
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact hbij.2 y

-- ============================================================================
-- Section 2: Signal Laws and Constants
-- ============================================================================

structure CovSignLaw where
  prob : Sig × Sig → ℝ
  pos : ∀ p : Sig × Sig, 0 < prob p
  sum_one : ∑ p : Sig × Sig, prob p = 1
  cov_diag_pos : ∀ i : Sig,
    0 < prob (i, i) - (∑ j : Sig, prob (i, j)) * (∑ k : Sig, prob (k, i))
  cov_off_neg : ∀ i j : Sig, i ≠ j →
    prob (i, j) - (∑ k : Sig, prob (i, k)) * (∑ k : Sig, prob (k, j)) < 0

structure AdmittedLaw extends CovSignLaw where
  diag_dom : ∀ i j k : Sig, j ≠ k → prob (j, k) < prob (i, i)

def margX (P : CovSignLaw) (i : Sig) : ℝ := ∑ j : Sig, P.prob (i, j)
def margY (P : CovSignLaw) (j : Sig) : ℝ := ∑ i : Sig, P.prob (i, j)
def covMat (P : CovSignLaw) (i j : Sig) : ℝ := P.prob (i, j) - margX P i * margY P j

def caPayoff (P : CovSignLaw) (f g : Map3) : ℝ :=
  ∑ i : Sig, ∑ j : Sig, covMat P i j * (if f i = g j then (1 : ℝ) else 0)

noncomputable def pMin (P : CovSignLaw) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty P.prob

def cX (P : CovSignLaw) : ℝ := 6 * margX P 0 * margX P 1 * margX P 2
def cY (P : CovSignLaw) : ℝ := 6 * margY P 0 * margY P 1 * margY P 2
noncomputable def cMin (P : CovSignLaw) : ℝ := min (cX P) (cY P)
noncomputable def q0 (P : CovSignLaw) : ℝ := (1 / 2 : ℝ) * cMin P * (pMin P) ^ 2

noncomputable def nonIdBij : Finset Map3 := bijFinset.erase id

lemma nonIdBij_nonempty : nonIdBij.Nonempty := by
  let swap01 : Map3 := fun i => if i = 0 then 1 else if i = 1 then 0 else 2
  have hbij : Function.Bijective swap01 := by
    have hinj : Function.Injective swap01 := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp [swap01] at hab ⊢
    exact ⟨hinj, Finite.injective_iff_surjective.1 hinj⟩
  have hne : swap01 ≠ id := by
    intro h
    have := congrFun h 0
    simp [swap01] at this
  exact ⟨swap01, Finset.mem_erase.2 ⟨hne, mem_bijFinset.2 hbij⟩⟩

noncomputable def gamma0 (P : CovSignLaw) : ℝ :=
  nonIdBij.inf' nonIdBij_nonempty
    (fun τ => ∑ i : Sig, (covMat P i i - covMat P i (τ i)))

noncomputable def eps0 (P : CovSignLaw) : ℝ :=
  gamma0 P / (2 * (gamma0 P + 2))

noncomputable def delta0 (P : CovSignLaw) : ℝ :=
  cMin P * gamma0 P / 16

-- ============================================================================
-- Section 3: General Mechanism, Trajectory Space, and Ionescu-Tulcea Measure
-- ============================================================================

structure Mechanism (k : ℕ) where
  hk : 1 ≤ k
  score : (t : ℕ) → 1 ≤ t → (Fin (min k t) → Sig × Sig) → ℝ × ℝ
  range_mem : ∀ (t : ℕ) (ht : 1 ≤ t) (w : Fin (min k t) → Sig × Sig),
    (score t ht w).1 ∈ Set.Icc (-1 : ℝ) 1 ∧ (score t ht w).2 ∈ Set.Icc (-1 : ℝ) 1

abbrev StepOutcome := (Sig × Sig) × (Map3 × Map3)

def RoundSpace : ℕ → Type
  | 0 => PUnit
  | _ + 1 => StepOutcome

instance (n : ℕ) : DecidableEq (RoundSpace n) := by
  cases n <;> dsimp [RoundSpace] <;> infer_instance

instance (n : ℕ) : Fintype (RoundSpace n) := by
  cases n <;> dsimp [RoundSpace] <;> infer_instance

instance (n : ℕ) : MeasurableSpace (RoundSpace n) := ⊤

instance (n : ℕ) : DiscreteMeasurableSpace (RoundSpace n) := ⟨fun _ => trivial⟩

abbrev Prefix (n : ℕ) := (i : Finset.Iic n) → RoundSpace i.1
abbrev Trajectory := (n : ℕ) → RoundSpace n

instance (n : ℕ) : DiscreteMeasurableSpace (Prefix n) := by
  refine ⟨fun s => ?_⟩
  have heq : s = ⋃ h ∈ s, ({h} : Set (Prefix n)) := (Set.biUnion_of_singleton s).symm
  rw [heq]
  refine MeasurableSet.biUnion (Set.toFinite s).countable fun h _ => ?_
  have hsing : ({h} : Set (Prefix n)) = Set.univ.pi (fun i => {h i}) := by
    ext x
    simp [funext_iff]
  rw [hsing]
  exact MeasurableSet.univ_pi fun i => MeasurableSet.of_discrete

def initPrefix0 : Prefix 0 := fun i =>
  match h : i.1 with
  | 0 => PUnit.unit
  | k + 1 => False.elim (by have := Finset.mem_Iic.1 i.2; omega)

lemma prefix0_eq_init (h : Prefix 0) : h = initPrefix0 := by
  ext ⟨i, hi⟩
  have hi0 : i = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Iic.1 hi)
  subst hi0
  cases h ⟨0, hi⟩
  rfl

@[simp] lemma frestrictLe₂_self {n : ℕ} (h : Prefix n) : frestrictLe₂ le_rfl h = h := rfl

def snocPrefix {n : ℕ} (h : Prefix n) (step : RoundSpace (n + 1)) : Prefix (n + 1) :=
  IicProdIoc n (n + 1) (h, MeasurableEquiv.piSingleton n step)

lemma frestrictLe₂_snocPrefix {n : ℕ} (h : Prefix n) (step : RoundSpace (n + 1)) :
    frestrictLe₂ n.le_succ (snocPrefix h step) = h := by
  have := congrFun (frestrictLe₂_comp_IicProdIoc (X := RoundSpace) n.le_succ)
    (h, MeasurableEquiv.piSingleton n step)
  simpa [snocPrefix] using this

lemma snocPrefix_last {n : ℕ} (h : Prefix n) (step : RoundSpace (n + 1)) :
    snocPrefix h step ⟨n + 1, Finset.mem_Iic.2 le_rfl⟩ = step := by
  simp [snocPrefix, IicProdIoc, MeasurableEquiv.piSingleton]

lemma snocPrefix_eta {n : ℕ} (z : Prefix (n + 1)) :
    snocPrefix (frestrictLe₂ n.le_succ z) (z ⟨n + 1, Finset.mem_Iic.2 le_rfl⟩) = z := by
  funext ⟨i, hi⟩
  simp only [snocPrefix, IicProdIoc]
  split_ifs with hle
  · rfl
  · have hi' : i = n + 1 := by
      have h1 : i ≤ n + 1 := Finset.mem_Iic.1 hi
      omega
    subst hi'
    simp [MeasurableEquiv.piSingleton]

def prefixSuccEquiv (n : ℕ) : Prefix n × RoundSpace (n + 1) ≃ Prefix (n + 1) where
  toFun p := snocPrefix p.1 p.2
  invFun z := (frestrictLe₂ n.le_succ z, z ⟨n + 1, Finset.mem_Iic.2 le_rfl⟩)
  left_inv p := Prod.ext (frestrictLe₂_snocPrefix p.1 p.2) (snocPrefix_last p.1 p.2)
  right_inv z := snocPrefix_eta z

def prefStep {t : ℕ} (h : Prefix t) (s : ℕ) (hs1 : 1 ≤ s) (hst : s ≤ t) : StepOutcome :=
  match s, hs1, hst with
  | s' + 1, _, hst => h ⟨s' + 1, Finset.mem_Iic.2 hst⟩

lemma prefStep_frestrictLe₂ {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (h : Prefix t₂)
    (s : ℕ) (hs1 : 1 ≤ s) (hs1' : s ≤ t₁) :
    prefStep (frestrictLe₂ hle h) s hs1 hs1' = prefStep h s hs1 (hs1'.trans hle) := by
  cases s with
  | zero => omega
  | succ s' => rfl

lemma prefStep_snoc_lt {n : ℕ} (h : Prefix n) (step : RoundSpace (n + 1))
    (s : ℕ) (hs1 : 1 ≤ s) (hsn : s ≤ n) :
    prefStep (snocPrefix h step) s hs1 (hsn.trans n.le_succ) = prefStep h s hs1 hsn := by
  rw [← prefStep_frestrictLe₂ n.le_succ (snocPrefix h step) s hs1 hsn, frestrictLe₂_snocPrefix]

lemma prefStep_snoc_last {n : ℕ} (h : Prefix n) (step : StepOutcome) :
    prefStep (snocPrefix h step) (n + 1) (Nat.succ_pos n) le_rfl = step := by
  simpa [prefStep] using snocPrefix_last h step

def prefX {t : ℕ} (h : Prefix t) (s : ℕ) (hs1 : 1 ≤ s) (hst : s ≤ t) : Sig :=
  (prefStep h s hs1 hst).1.1

def prefY {t : ℕ} (h : Prefix t) (s : ℕ) (hs1 : 1 ≤ s) (hst : s ≤ t) : Sig :=
  (prefStep h s hs1 hst).1.2

def prefF {t : ℕ} (h : Prefix t) (s : ℕ) (hs1 : 1 ≤ s) (hst : s ≤ t) : Map3 :=
  (prefStep h s hs1 hst).2.1

def prefG {t : ℕ} (h : Prefix t) (s : ℕ) (hs1 : 1 ≤ s) (hst : s ≤ t) : Map3 :=
  (prefStep h s hs1 hst).2.2

def prefRep1 {t : ℕ} (h : Prefix t) (s : ℕ) (hs1 : 1 ≤ s) (hst : s ≤ t) : Sig :=
  prefF h s hs1 hst (prefX h s hs1 hst)

def prefRep2 {t : ℕ} (h : Prefix t) (s : ℕ) (hs1 : 1 ≤ s) (hst : s ≤ t) : Sig :=
  prefG h s hs1 hst (prefY h s hs1 hst)

def signalX (ω : Trajectory) : ℕ → Sig
  | 0 => 0
  | t + 1 => (ω (t + 1)).1.1

def signalY (ω : Trajectory) : ℕ → Sig
  | 0 => 0
  | t + 1 => (ω (t + 1)).1.2

def rater1Map (ω : Trajectory) : ℕ → Map3
  | 0 => id
  | t + 1 => (ω (t + 1)).2.1

def rater2Map (ω : Trajectory) : ℕ → Map3
  | 0 => id
  | t + 1 => (ω (t + 1)).2.2

lemma prefStep_frestrictLe (ω : Trajectory) (t s : ℕ) (hs1 : 1 ≤ s) (hst : s ≤ t) :
    prefStep (frestrictLe t ω) s hs1 hst =
      ((signalX ω s, signalY ω s), (rater1Map ω s, rater2Map ω s)) := by
  cases s with
  | zero => omega
  | succ s' =>
    rfl

-- Counterfactual scoring windows and round/cumulative scores.

def winIdx (k s : ℕ) (a : Fin (min k s)) : ℕ :=
  s - min k s + 1 + a.1

lemma winIdx_ge_one (k s : ℕ) (a : Fin (min k s)) : 1 ≤ winIdx k s a := by
  unfold winIdx; omega

lemma winIdx_le (k s : ℕ) (a : Fin (min k s)) : winIdx k s a ≤ s := by
  unfold winIdx
  have h1 : min k s ≤ s := min_le_right k s
  have h2 : a.1 < min k s := a.2
  omega

def cfWindow1 (k : ℕ) {t : ℕ} (h : Prefix t) (s : ℕ) (hst : s ≤ t) (f : Map3) :
    Fin (min k s) → Sig × Sig :=
  fun a =>
    let idx := winIdx k s a
    let h1 : 1 ≤ idx := winIdx_ge_one k s a
    let h2 : idx ≤ t := (winIdx_le k s a).trans hst
    (f (prefX h idx h1 h2), prefRep2 h idx h1 h2)

def cfWindow2 (k : ℕ) {t : ℕ} (h : Prefix t) (s : ℕ) (hst : s ≤ t) (g : Map3) :
    Fin (min k s) → Sig × Sig :=
  fun a =>
    let idx := winIdx k s a
    let h1 : 1 ≤ idx := winIdx_ge_one k s a
    let h2 : idx ≤ t := (winIdx_le k s a).trans hst
    (prefRep1 h idx h1 h2, g (prefY h idx h1 h2))

def roundScore1 {k : ℕ} (M : Mechanism k) {t : ℕ} (h : Prefix t) (s : ℕ)
    (hs1 : 1 ≤ s) (hst : s ≤ t) (f : Map3) : ℝ :=
  (M.score s hs1 (cfWindow1 k h s hst f)).1

def roundScore2 {k : ℕ} (M : Mechanism k) {t : ℕ} (h : Prefix t) (s : ℕ)
    (hs1 : 1 ≤ s) (hst : s ≤ t) (g : Map3) : ℝ :=
  (M.score s hs1 (cfWindow2 k h s hst g)).2

lemma roundScore1_frestrictLe₂ {k : ℕ} (M : Mechanism k) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    (h : Prefix t₂) (s : ℕ) (hs1 : 1 ≤ s) (hs1' : s ≤ t₁) (f : Map3) :
    roundScore1 M (frestrictLe₂ hle h) s hs1 hs1' f =
      roundScore1 M h s hs1 (hs1'.trans hle) f := by
  unfold roundScore1 cfWindow1 prefX prefRep2 prefG prefY
  congr 2
  funext a
  simp only [prefStep_frestrictLe₂]

lemma roundScore2_frestrictLe₂ {k : ℕ} (M : Mechanism k) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    (h : Prefix t₂) (s : ℕ) (hs1 : 1 ≤ s) (hs1' : s ≤ t₁) (g : Map3) :
    roundScore2 M (frestrictLe₂ hle h) s hs1 hs1' g =
      roundScore2 M h s hs1 (hs1'.trans hle) g := by
  unfold roundScore2 cfWindow2 prefY prefRep1 prefF prefX
  congr 2
  funext a
  simp only [prefStep_frestrictLe₂]

def cumScore1 {k : ℕ} (M : Mechanism k) (t : ℕ) (h : Prefix t) (f : Map3) : ℝ :=
  ∑ s ∈ Finset.Icc 1 t,
    if hs : 1 ≤ s ∧ s ≤ t then roundScore1 M h s hs.1 hs.2 f else 0

def cumScore2 {k : ℕ} (M : Mechanism k) (t : ℕ) (h : Prefix t) (g : Map3) : ℝ :=
  ∑ s ∈ Finset.Icc 1 t,
    if hs : 1 ≤ s ∧ s ≤ t then roundScore2 M h s hs.1 hs.2 g else 0

lemma cumScore1_zero {k : ℕ} (M : Mechanism k) (h : Prefix 0) (f : Map3) :
    cumScore1 M 0 h f = 0 := by
  simp [cumScore1]

lemma cumScore2_zero {k : ℕ} (M : Mechanism k) (h : Prefix 0) (g : Map3) :
    cumScore2 M 0 h g = 0 := by
  simp [cumScore2]

lemma cumScore1_succ {k : ℕ} (M : Mechanism k) (t : ℕ) (h : Prefix (t + 1)) (f : Map3) :
    cumScore1 M (t + 1) h f =
      cumScore1 M t (frestrictLe₂ t.le_succ h) f +
        roundScore1 M h (t + 1) (Nat.succ_pos t) le_rfl f := by
  unfold cumScore1
  have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
    ext s
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : t + 1 ∉ Finset.Icc 1 t := by
    simp only [Finset.mem_Icc]; omega
  rw [hIcc, Finset.sum_insert hnotmem, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun s hs => ?_
    have hs' := Finset.mem_Icc.1 hs
    rw [dif_pos ⟨hs'.1, hs'.2.trans t.le_succ⟩, dif_pos hs']
    exact (roundScore1_frestrictLe₂ M t.le_succ h s hs'.1 hs'.2 f).symm
  · rw [dif_pos ⟨Nat.succ_pos t, le_rfl⟩]

lemma cumScore2_succ {k : ℕ} (M : Mechanism k) (t : ℕ) (h : Prefix (t + 1)) (g : Map3) :
    cumScore2 M (t + 1) h g =
      cumScore2 M t (frestrictLe₂ t.le_succ h) g +
        roundScore2 M h (t + 1) (Nat.succ_pos t) le_rfl g := by
  unfold cumScore2
  have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
    ext s
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : t + 1 ∉ Finset.Icc 1 t := by
    simp only [Finset.mem_Icc]; omega
  rw [hIcc, Finset.sum_insert hnotmem, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun s hs => ?_
    have hs' := Finset.mem_Icc.1 hs
    rw [dif_pos ⟨hs'.1, hs'.2.trans t.le_succ⟩, dif_pos hs']
    exact (roundScore2_frestrictLe₂ M t.le_succ h s hs'.1 hs'.2 g).symm
  · rw [dif_pos ⟨Nat.succ_pos t, le_rfl⟩]

-- Unit-rate Hedge distribution.

noncomputable def hedgeProb (S : Map3 → ℝ) (f : Map3) : ℝ :=
  Real.exp (S f) / ∑ f' : Map3, Real.exp (S f')

lemma sum_exp_pos (S : Map3 → ℝ) : 0 < ∑ f' : Map3, Real.exp (S f') :=
  Finset.sum_pos (fun f' _ => Real.exp_pos (S f')) Finset.univ_nonempty

lemma hedgeProb_pos (S : Map3 → ℝ) (f : Map3) : 0 < hedgeProb S f :=
  div_pos (Real.exp_pos _) (sum_exp_pos S)

lemma hedgeProb_nonneg (S : Map3 → ℝ) (f : Map3) : 0 ≤ hedgeProb S f :=
  le_of_lt (hedgeProb_pos S f)

lemma sum_hedgeProb (S : Map3 → ℝ) : ∑ f : Map3, hedgeProb S f = 1 := by
  unfold hedgeProb
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (sum_exp_pos S))

-- One-step transition kernel and Ionescu-Tulcea process measure.

noncomputable def stepMass {k : ℕ} (M : Mechanism k) (P : CovSignLaw) (n : ℕ)
    (h : Prefix n) (step : RoundSpace (n + 1)) : ℝ :=
  P.prob step.1 * hedgeProb (cumScore1 M n h) step.2.1 * hedgeProb (cumScore2 M n h) step.2.2

lemma stepMass_pos {k : ℕ} (M : Mechanism k) (P : CovSignLaw) (n : ℕ)
    (h : Prefix n) (step : RoundSpace (n + 1)) : 0 < stepMass M P n h step :=
  mul_pos (mul_pos (P.pos _) (hedgeProb_pos _ _)) (hedgeProb_pos _ _)

lemma stepMass_nonneg {k : ℕ} (M : Mechanism k) (P : CovSignLaw) (n : ℕ)
    (h : Prefix n) (step : RoundSpace (n + 1)) : 0 ≤ stepMass M P n h step :=
  le_of_lt (stepMass_pos M P n h step)

lemma sum_stepMass {k : ℕ} (M : Mechanism k) (P : CovSignLaw) (n : ℕ) (h : Prefix n) :
    ∑ step : RoundSpace (n + 1), stepMass M P n h step = 1 := by
  change ∑ step : (Sig × Sig) × (Map3 × Map3),
    P.prob step.1 * hedgeProb (cumScore1 M n h) step.2.1 *
      hedgeProb (cumScore2 M n h) step.2.2 = 1
  rw [Fintype.sum_prod_type]
  calc
    ∑ xy : Sig × Sig, ∑ fg : Map3 × Map3,
        P.prob xy * hedgeProb (cumScore1 M n h) fg.1 * hedgeProb (cumScore2 M n h) fg.2
      = ∑ xy : Sig × Sig, ∑ f : Map3, ∑ g : Map3,
          P.prob xy * hedgeProb (cumScore1 M n h) f * hedgeProb (cumScore2 M n h) g := by
        refine Finset.sum_congr rfl fun xy _ => Fintype.sum_prod_type _
    _ = ∑ xy : Sig × Sig, ∑ f : Map3,
          (P.prob xy * hedgeProb (cumScore1 M n h) f) * ∑ g : Map3, hedgeProb (cumScore2 M n h) g := by
        refine Finset.sum_congr rfl fun xy _ => Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ xy : Sig × Sig, ∑ f : Map3, P.prob xy * hedgeProb (cumScore1 M n h) f := by
        simp [sum_hedgeProb]
    _ = ∑ xy : Sig × Sig, P.prob xy * ∑ f : Map3, hedgeProb (cumScore1 M n h) f := by
        refine Finset.sum_congr rfl fun xy _ => by rw [Finset.mul_sum]
    _ = ∑ xy : Sig × Sig, P.prob xy := by simp [sum_hedgeProb]
    _ = 1 := P.sum_one

noncomputable def stepMeasure {k : ℕ} (M : Mechanism k) (P : CovSignLaw) (n : ℕ)
    (h : Prefix n) : Measure (RoundSpace (n + 1)) :=
  Measure.sum (fun step : RoundSpace (n + 1) =>
    ENNReal.ofReal (stepMass M P n h step) • Measure.dirac step)

noncomputable def stepKernel {k : ℕ} (M : Mechanism k) (P : CovSignLaw) (n : ℕ) :
    Kernel (Prefix n) (RoundSpace (n + 1)) where
  toFun := stepMeasure M P n
  measurable' := Measurable.of_discrete

lemma lintegral_stepMeasure {k : ℕ} (M : Mechanism k) (P : CovSignLaw) (n : ℕ)
    (h : Prefix n) (f : RoundSpace (n + 1) → ℝ≥0∞) :
    ∫⁻ step, f step ∂(stepKernel M P n h) =
      ∑ step : RoundSpace (n + 1), ENNReal.ofReal (stepMass M P n h step) * f step := by
  change ∫⁻ step, f step ∂(Measure.sum (fun a : RoundSpace (n + 1) =>
    ENNReal.ofReal (stepMass M P n h a) • Measure.dirac a)) = _
  rw [MeasureTheory.lintegral_sum_measure, tsum_fintype]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MeasureTheory.lintegral_smul_measure, MeasureTheory.lintegral_dirac' _ Measurable.of_discrete]
  rfl

instance stepKernel_isMarkov {k : ℕ} (M : Mechanism k) (P : CovSignLaw) (n : ℕ) :
    IsMarkovKernel (stepKernel M P n) := by
  refine ⟨fun h => ⟨?_⟩⟩
  have h1 := lintegral_stepMeasure M P n h (fun _ => 1)
  simp only [MeasureTheory.lintegral_one, mul_one] at h1
  rw [h1, ← ENNReal.ofReal_sum_of_nonneg (fun a _ => stepMass_nonneg M P n h a),
    sum_stepMass, ENNReal.ofReal_one]

noncomputable def processMeasure {k : ℕ} (M : Mechanism k) (P : CovSignLaw) : Measure Trajectory :=
  ProbabilityTheory.Kernel.traj (stepKernel M P) 0 initPrefix0

instance processMeasure_isProb {k : ℕ} (M : Mechanism k) (P : CovSignLaw) :
    IsProbabilityMeasure (processMeasure M P) := by
  unfold processMeasure
  infer_instance

-- Exact finite-horizon prefix probability mass function and bridge to Ionescu-Tulcea.

noncomputable def prefixProb {k : ℕ} (M : Mechanism k) (P : CovSignLaw) :
    (n : ℕ) → Prefix n → ℝ
  | 0, _ => 1
  | n + 1, z =>
      prefixProb M P n (frestrictLe₂ n.le_succ z) *
        stepMass M P n (frestrictLe₂ n.le_succ z) (z ⟨n + 1, Finset.mem_Iic.2 le_rfl⟩)

lemma prefixProb_snoc {k : ℕ} (M : Mechanism k) (P : CovSignLaw) (n : ℕ)
    (h : Prefix n) (step : RoundSpace (n + 1)) :
    prefixProb M P (n + 1) (snocPrefix h step) =
      prefixProb M P n h * stepMass M P n h step := by
  simp [prefixProb, frestrictLe₂_snocPrefix, snocPrefix_last]

lemma prefixProb_pos {k : ℕ} (M : Mechanism k) (P : CovSignLaw) :
    ∀ (n : ℕ) (h : Prefix n), 0 < prefixProb M P n h
  | 0, _ => by simp [prefixProb]
  | n + 1, z => mul_pos (prefixProb_pos M P n _) (stepMass_pos M P n _ _)

lemma prefixProb_nonneg {k : ℕ} (M : Mechanism k) (P : CovSignLaw) (n : ℕ) (h : Prefix n) :
    0 ≤ prefixProb M P n h :=
  le_of_lt (prefixProb_pos M P n h)

lemma sum_prefixProb_succ {k : ℕ} (M : Mechanism k) (P : CovSignLaw) (n : ℕ)
    (f : Prefix (n + 1) → ℝ) :
    ∑ z : Prefix (n + 1), prefixProb M P (n + 1) z * f z =
      ∑ h : Prefix n, prefixProb M P n h *
        ∑ step : RoundSpace (n + 1), stepMass M P n h step * f (snocPrefix h step) := by
  rw [← (prefixSuccEquiv n).sum_comp]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun step _ => ?_
  change prefixProb M P (n + 1) (snocPrefix h step) * f (snocPrefix h step) = _
  rw [prefixProb_snoc, mul_assoc]

lemma sum_prefixProb_eq_one {k : ℕ} (M : Mechanism k) (P : CovSignLaw) :
    ∀ n : ℕ, ∑ h : Prefix n, prefixProb M P n h = 1
  | 0 => by
    have huniq : (Finset.univ : Finset (Prefix 0)) = {initPrefix0} := by
      ext h
      simp [prefix0_eq_init h]
    rw [huniq, Finset.sum_singleton]
    rfl
  | n + 1 => by
    have h1 := sum_prefixProb_succ M P n (fun _ => (1 : ℝ))
    simp only [mul_one, sum_stepMass] at h1
    rw [h1, sum_prefixProb_eq_one M P n]

lemma lintegral_partialTraj_eq_sum {k : ℕ} (M : Mechanism k) (P : CovSignLaw) :
    ∀ (n : ℕ) (f : Prefix n → ℝ≥0∞),
      ∫⁻ z, f z ∂(ProbabilityTheory.Kernel.partialTraj (stepKernel M P) 0 n initPrefix0) =
        ∑ z : Prefix n, ENNReal.ofReal (prefixProb M P n z) * f z
  | 0, f => by
    rw [ProbabilityTheory.Kernel.partialTraj_self]
    simp only [ProbabilityTheory.Kernel.id_apply, MeasureTheory.lintegral_dirac' _ Measurable.of_discrete]
    have huniq : (Finset.univ : Finset (Prefix 0)) = {initPrefix0} := by
      ext h; simp [prefix0_eq_init h]
    rw [huniq, Finset.sum_singleton]
    simp [prefixProb]
  | n + 1, f => by
    rw [ProbabilityTheory.Kernel.partialTraj_succ_of_le (zero_le n)]
    rw [ProbabilityTheory.Kernel.map_apply _ measurable_IicProdIoc]
    rw [MeasureTheory.lintegral_map Measurable.of_discrete measurable_IicProdIoc]
    change ∫⁻ a, (f ∘ IicProdIoc n (n + 1)) a ∂((Kernel.id ×ₖ
      ((stepKernel M P n).map (MeasurableEquiv.piSingleton n))) ∘ₖ
      ProbabilityTheory.Kernel.partialTraj (stepKernel M P) 0 n) initPrefix0 = _
    rw [ProbabilityTheory.Kernel.lintegral_comp _ _ _ (Measurable.of_discrete.comp measurable_IicProdIoc)]
    simp only [Function.comp_apply]
    have hinner : ∀ h : Prefix n,
        ∫⁻ x, f (IicProdIoc n (n + 1) x) ∂((Kernel.id ×ₖ
            ((stepKernel M P n).map (MeasurableEquiv.piSingleton n))) h) =
          ∑ step : RoundSpace (n + 1),
            ENNReal.ofReal (stepMass M P n h step) * f (snocPrefix h step) := by
      intro h
      change ∫⁻ x, (f ∘ IicProdIoc n (n + 1)) x ∂((Kernel.id ×ₖ
        ((stepKernel M P n).map (MeasurableEquiv.piSingleton n))) h) = _
      rw [ProbabilityTheory.Kernel.lintegral_id_prod (Measurable.of_discrete.comp measurable_IicProdIoc)]
      simp only [Function.comp_apply]
      rw [ProbabilityTheory.Kernel.map_apply _ (MeasurableEquiv.piSingleton n).measurable]
      rw [MeasureTheory.lintegral_map Measurable.of_discrete (MeasurableEquiv.piSingleton n).measurable]
      exact lintegral_stepMeasure M P n h (fun step => f (snocPrefix h step))
    simp_rw [hinner]
    rw [lintegral_partialTraj_eq_sum M P n]
    rw [← (prefixSuccEquiv n).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun step _ => ?_
    change ENNReal.ofReal (prefixProb M P n h) *
        (ENNReal.ofReal (stepMass M P n h step) * f (snocPrefix h step)) =
      ENNReal.ofReal (prefixProb M P (n + 1) (snocPrefix h step)) * f (snocPrefix h step)
    rw [prefixProb_snoc, ENNReal.ofReal_mul (prefixProb_nonneg M P n h), mul_assoc]

theorem processMeasure_cylinder {k : ℕ} (M : Mechanism k) (P : CovSignLaw) (n : ℕ)
    (S : Finset (Prefix n)) :
    processMeasure M P (frestrictLe n ⁻¹' (S : Set (Prefix n))) =
      ENNReal.ofReal (∑ h ∈ S, prefixProb M P n h) := by
  have hmap : (processMeasure M P).map (frestrictLe n) =
      ProbabilityTheory.Kernel.partialTraj (stepKernel M P) 0 n initPrefix0 :=
    ProbabilityTheory.Kernel.traj_map_frestrictLe_apply 0 n initPrefix0
  have hmeas : MeasurableSet (S : Set (Prefix n)) := MeasurableSet.of_discrete
  rw [← Measure.map_apply (measurable_frestrictLe n) hmeas, hmap]
  rw [← MeasureTheory.lintegral_indicator_one hmeas, lintegral_partialTraj_eq_sum]
  rw [ENNReal.ofReal_sum_of_nonneg (fun h _ => prefixProb_nonneg M P n h)]
  have hind : ∀ z : Prefix n,
      ENNReal.ofReal (prefixProb M P n z) * (S : Set (Prefix n)).indicator 1 z =
        if z ∈ S then ENNReal.ofReal (prefixProb M P n z) else 0 := by
    intro z
    by_cases hz : z ∈ S
    · simp [hz]
    · simp [hz]
  simp_rw [hind, ← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun h => h ∈ S) = S := by
    ext h; simp
  rw [hfilt]

lemma processMeasure_cylinder_compl {k : ℕ} (M : Mechanism k) (P : CovSignLaw) (n : ℕ)
    (S : Finset (Prefix n)) :
    processMeasure M P ((frestrictLe n ⁻¹' (S : Set (Prefix n)))ᶜ) =
      ENNReal.ofReal (∑ h ∈ Sᶜ, prefixProb M P n h) := by
  have hcompl : (frestrictLe n ⁻¹' (S : Set (Prefix n)))ᶜ =
      frestrictLe n ⁻¹' ((Sᶜ : Finset (Prefix n)) : Set (Prefix n)) := by
    ext ω; simp
  rw [hcompl, processMeasure_cylinder]

lemma processMeasure_cylinder_le {k : ℕ} (M : Mechanism k) (P : CovSignLaw) (n : ℕ)
    (S : Finset (Prefix n)) (B : ℝ)
    (hB : ∑ h ∈ S, prefixProb M P n h ≤ B) :
    processMeasure M P (frestrictLe n ⁻¹' (S : Set (Prefix n))) ≤ ENNReal.ofReal B := by
  rw [processMeasure_cylinder]
  exact ENNReal.ofReal_le_ofReal hB

lemma processMeasure_cond_step {k : ℕ} (M : Mechanism k) (P : CovSignLaw) (n : ℕ)
    (h : Prefix n) (step : RoundSpace (n + 1)) :
    processMeasure M P (frestrictLe (n + 1) ⁻¹' {snocPrefix h step}) =
      processMeasure M P (frestrictLe n ⁻¹' {h}) *
        ENNReal.ofReal (P.prob step.1 * hedgeProb (cumScore1 M n h) step.2.1 *
          hedgeProb (cumScore2 M n h) step.2.2) := by
  have h1 := processMeasure_cylinder M P (n + 1) {snocPrefix h step}
  have h2 := processMeasure_cylinder M P n {h}
  simp only [Finset.coe_singleton, Finset.sum_singleton] at h1 h2
  rw [h1, h2, prefixProb_snoc, ENNReal.ofReal_mul (prefixProb_nonneg M P n h)]
  rfl

-- Exact prefix marginalization over restrictions.

lemma sum_prefixProb_restrict {k : ℕ} (M : Mechanism k) (P : CovSignLaw) :
    ∀ {n m : ℕ} (hnm : n ≤ m) (α : Prefix n),
      ∑ z ∈ Finset.univ.filter (fun z : Prefix m => frestrictLe₂ hnm z = α),
        prefixProb M P m z = prefixProb M P n α := by
  intro n m hnm
  induction m, hnm using Nat.le_induction with
  | base =>
    intro α
    have hfilt : Finset.univ.filter (fun z : Prefix n => frestrictLe₂ le_rfl z = α) = {α} := by
      ext z
      simp [frestrictLe₂_self]
    rw [hfilt, Finset.sum_singleton]
  | succ m hnm ih =>
    intro α
    have hstep := sum_prefixProb_succ M P m
      (fun z => if frestrictLe₂ (hnm.trans m.le_succ) z = α then (1 : ℝ) else 0)
    have hLHS : ∑ z ∈ Finset.univ.filter
        (fun z : Prefix (m + 1) => frestrictLe₂ (hnm.trans m.le_succ) z = α),
        prefixProb M P (m + 1) z =
        ∑ z : Prefix (m + 1), prefixProb M P (m + 1) z *
          (if frestrictLe₂ (hnm.trans m.le_succ) z = α then (1 : ℝ) else 0) := by
      simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    rw [hLHS, hstep]
    have hinner : ∀ h : Prefix m,
        ∑ step : RoundSpace (m + 1), stepMass M P m h step *
          (if frestrictLe₂ (hnm.trans m.le_succ) (snocPrefix h step) = α then (1 : ℝ) else 0) =
          if frestrictLe₂ hnm h = α then 1 else 0 := by
      intro h
      have hrest : ∀ step : RoundSpace (m + 1),
          frestrictLe₂ (hnm.trans m.le_succ) (snocPrefix h step) = frestrictLe₂ hnm h := by
        intro step
        rw [← frestrictLe₂_comp_frestrictLe₂ hnm m.le_succ]
        simp [frestrictLe₂_snocPrefix]
      simp_rw [hrest]
      split_ifs
      · simp [sum_stepMass]
      · simp
    simp_rw [hinner, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    exact ih α

-- Target event C: eventual stabilization to a common relabeling.

def commonRelabelingEvent : Set Trajectory :=
  {ω | ∃ T : ℕ, 1 ≤ T ∧ ∃ π : Map3, Function.Bijective π ∧
    ∀ t : ℕ, T ≤ t → rater1Map ω t = π ∧ rater2Map ω t = π}

lemma commonRelabelingEvent_measurable : MeasurableSet commonRelabelingEvent := by
  have heq : commonRelabelingEvent =
      ⋃ T : ℕ, ⋃ (_ : 1 ≤ T), ⋃ π ∈ (bijFinset : Set Map3),
        ⋂ t : ℕ, ⋂ (_ : T ≤ t),
          ({ω : Trajectory | rater1Map ω t = π} ∩ {ω : Trajectory | rater2Map ω t = π}) := by
    ext ω
    simp [commonRelabelingEvent, mem_bijFinset]
  rw [heq]
  refine MeasurableSet.iUnion fun T => MeasurableSet.iUnion fun _ => ?_
  refine MeasurableSet.biUnion bijFinset.countable_toSet fun π _ => ?_
  refine MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ => ?_
  refine MeasurableSet.inter ?_ ?_
  · cases t with
    | zero =>
      by_cases h : (id : Map3) = π
      · simp [rater1Map, h]
      · simp [rater1Map, h]
    | succ t' =>
      have heq1 : {ω : Trajectory | rater1Map ω (t' + 1) = π} =
          (fun ω : Trajectory => ω (t' + 1)) ⁻¹' {s : RoundSpace (t' + 1) | s.2.1 = π} := rfl
      rw [heq1]
      exact (measurable_pi_apply (t' + 1)) MeasurableSet.of_discrete
  · cases t with
    | zero =>
      by_cases h : (id : Map3) = π
      · simp [rater2Map, h]
      · simp [rater2Map, h]
    | succ t' =>
      have heq2 : {ω : Trajectory | rater2Map ω (t' + 1) = π} =
          (fun ω : Trajectory => ω (t' + 1)) ⁻¹' {s : RoundSpace (t' + 1) | s.2.2 = π} := rfl
      rw [heq2]
      exact (measurable_pi_apply (t' + 1)) MeasurableSet.of_discrete

-- ============================================================================
-- Section 4: Explicit k = 5 Mechanism and Epoch Schedule
-- ============================================================================

def epochLen (e : ℕ) : ℕ := 2 ^ (e ^ 2)

def epochStart (e : ℕ) : ℕ := ∑ j ∈ Finset.Ico 1 e, epochLen j

lemma epochLen_pos (e : ℕ) : 0 < epochLen e := by
  unfold epochLen; positivity

lemma epochStart_zero : epochStart 0 = 0 := by simp [epochStart]
lemma epochStart_one : epochStart 1 = 0 := by simp [epochStart]

lemma epochStart_succ {e : ℕ} (he : 1 ≤ e) :
    epochStart (e + 1) = epochStart e + epochLen e := by
  unfold epochStart
  rw [Finset.sum_Ico_succ_top he]

lemma epochStart_mono : Monotone epochStart := by
  intro a b hab
  unfold epochStart
  exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right hab)

lemma epochStart_lt_succ {e : ℕ} (he : 1 ≤ e) : epochStart e < epochStart (e + 1) := by
  rw [epochStart_succ he]
  exact Nat.lt_add_of_pos_right (epochLen_pos e)

lemma id_le_epochLen (e : ℕ) : e ≤ epochLen e := by
  unfold epochLen
  have h1 : e ≤ e ^ 2 := Nat.le_self_pow (by decide) e
  have h2 : e ^ 2 < 2 ^ (e ^ 2) := Nat.lt_two_pow_self
  omega

lemma le_epochStart_succ {m : ℕ} (hm : 1 ≤ m) : m ≤ epochStart (m + 1) := by
  rw [epochStart_succ hm]
  exact (id_le_epochLen m).trans (Nat.le_add_left _ _)

def epochBlocks (e : ℕ) : Finset ℕ := Finset.Ioc (epochStart e) (epochStart (e + 1))
def epochRounds (e : ℕ) : Finset ℕ := Finset.Ioc (5 * epochStart e) (5 * epochStart (e + 1))

lemma card_epochBlocks {e : ℕ} (he : 1 ≤ e) : (epochBlocks e).card = epochLen e := by
  unfold epochBlocks
  rw [Nat.card_Ioc, epochStart_succ he, Nat.add_sub_cancel_left]

lemma card_epochRounds {e : ℕ} (he : 1 ≤ e) : (epochRounds e).card = 5 * epochLen e := by
  unfold epochRounds
  rw [Nat.card_Ioc, epochStart_succ he]
  omega

-- Unique epoch containing block m (for m >= 1).

lemma exists_blockEpoch (m : ℕ) (hm : 1 ≤ m) :
    ∃ e : ℕ, 1 ≤ e ∧ epochStart e < m ∧ m ≤ epochStart (e + 1) := by
  let S := (Finset.range (m + 1)).filter (fun e => 1 ≤ e ∧ epochStart e < m)
  have h1mem : 1 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, le_rfl, by rw [epochStart_one]; omega⟩
  have hne : S.Nonempty := ⟨1, h1mem⟩
  let e := S.max' hne
  have hemem : e ∈ S := Finset.max'_mem S hne
  simp only [S, Finset.mem_filter, Finset.mem_range] at hemem
  refine ⟨e, hemem.2.1, hemem.2.2, ?_⟩
  by_contra hlt
  push_neg at hlt
  have he1_le : e + 1 ≤ m := by
    by_contra hgt
    push_neg at hgt
    have he_eq : e = m := by omega
    rw [he_eq] at hlt
    exact not_lt_of_ge (le_epochStart_succ hm) hlt
  have hmem' : e + 1 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by omega, hlt⟩
  have hle : e + 1 ≤ e := Finset.le_max' S (e + 1) hmem'
  omega

noncomputable def blockEpoch (m : ℕ) : ℕ :=
  if hm : 1 ≤ m then Classical.choose (exists_blockEpoch m hm) else 0

lemma blockEpoch_spec {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ blockEpoch m ∧ epochStart (blockEpoch m) < m ∧ m ≤ epochStart (blockEpoch m + 1) := by
  simp only [blockEpoch, dif_pos hm]
  exact Classical.choose_spec (exists_blockEpoch m hm)

lemma blockEpoch_eq_of_mem {m e : ℕ} (_ : 1 ≤ e) (h1 : epochStart e < m)
    (h2 : m ≤ epochStart (e + 1)) : blockEpoch m = e := by
  have hm : 1 ≤ m := by omega
  obtain ⟨he', h1', h2'⟩ := blockEpoch_spec hm
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : blockEpoch m + 1 ≤ e := hlt
    have := epochStart_mono hle
    omega
  · have hle : e + 1 ≤ blockEpoch m := hgt
    have := epochStart_mono hle
    omega

-- Rater parity and unified accessors.

inductive Rater where
  | r1
  | r2
  deriving DecidableEq

def Rater.other : Rater → Rater
  | .r1 => .r2
  | .r2 => .r1

@[simp] lemma Rater.other_other (r : Rater) : r.other.other = r := by
  cases r <;> rfl

def activeRater (e : ℕ) : Rater := if Odd e then .r1 else .r2
def frozenRater (e : ℕ) : Rater := (activeRater e).other

lemma activeRater_succ (e : ℕ) : activeRater (e + 1) = frozenRater e := by
  unfold frozenRater activeRater
  by_cases h : Odd e
  · have h' : ¬ Odd (e + 1) := by
      rw [Nat.odd_iff] at h ⊢; omega
    simp [h, h', Rater.other]
  · have h' : Odd (e + 1) := by
      rw [Nat.odd_iff] at h ⊢; omega
    simp [h, h', Rater.other]

lemma frozenRater_succ (e : ℕ) : frozenRater (e + 1) = activeRater e := by
  unfold frozenRater
  rw [activeRater_succ]
  unfold frozenRater
  exact Rater.other_other (activeRater e)

def roundScoreR {k : ℕ} (M : Mechanism k) (r : Rater) {t : ℕ} (h : Prefix t) (s : ℕ)
    (hs1 : 1 ≤ s) (hst : s ≤ t) (f : Map3) : ℝ :=
  match r with
  | .r1 => roundScore1 M h s hs1 hst f
  | .r2 => roundScore2 M h s hs1 hst f

def cumScoreR {k : ℕ} (M : Mechanism k) (r : Rater) (t : ℕ) (h : Prefix t) (f : Map3) : ℝ :=
  match r with
  | .r1 => cumScore1 M t h f
  | .r2 => cumScore2 M t h f

lemma cumScoreR_zero {k : ℕ} (M : Mechanism k) (r : Rater) (h : Prefix 0) (f : Map3) :
    cumScoreR M r 0 h f = 0 := by
  cases r <;> simp [cumScoreR, cumScore1_zero, cumScore2_zero]

lemma cumScoreR_succ {k : ℕ} (M : Mechanism k) (r : Rater) (t : ℕ) (h : Prefix (t + 1)) (f : Map3) :
    cumScoreR M r (t + 1) h f =
      cumScoreR M r t (frestrictLe₂ t.le_succ h) f +
        roundScoreR M r h (t + 1) (Nat.succ_pos t) le_rfl f := by
  cases r
  · exact cumScore1_succ M t h f
  · exact cumScore2_succ M t h f

-- Surjectivity-gated CA base maps Psi^(1), Psi^(2) and mechanism peerMech.

def surjInd (a b c : Sig) : ℝ :=
  if ({a, b, c} : Finset Sig) = Finset.univ then 1 else 0

noncomputable def psi1 (w : Fin 5 → Sig × Sig) : ℝ :=
  (1 / 2 : ℝ) * surjInd (w 0).1 (w 1).1 (w 2).1 *
    (1 + (1 / 2 : ℝ) * ((if (w 3).1 = (w 3).2 then (1 : ℝ) else 0) -
      (if (w 4).1 = (w 3).2 then (1 : ℝ) else 0)))

noncomputable def psi2 (w : Fin 5 → Sig × Sig) : ℝ :=
  (1 / 2 : ℝ) * surjInd (w 0).2 (w 1).2 (w 2).2 *
    (1 + (1 / 2 : ℝ) * ((if (w 3).2 = (w 3).1 then (1 : ℝ) else 0) -
      (if (w 4).2 = (w 3).1 then (1 : ℝ) else 0)))

lemma psi1_values (w : Fin 5 → Sig × Sig) :
    psi1 w ∈ ({0, (1 / 4 : ℝ), (1 / 2 : ℝ), (3 / 4 : ℝ)} : Set ℝ) := by
  unfold psi1 surjInd
  split_ifs <;> norm_num

lemma psi2_values (w : Fin 5 → Sig × Sig) :
    psi2 w ∈ ({0, (1 / 4 : ℝ), (1 / 2 : ℝ), (3 / 4 : ℝ)} : Set ℝ) := by
  unfold psi2 surjInd
  split_ifs <;> norm_num

lemma psi1_mem_Icc (w : Fin 5 → Sig × Sig) : psi1 w ∈ Set.Icc (0 : ℝ) (3 / 4) := by
  rcases psi1_values w with h | h | h | h <;> rw [h] <;> constructor <;> norm_num

lemma psi2_mem_Icc (w : Fin 5 → Sig × Sig) : psi2 w ∈ Set.Icc (0 : ℝ) (3 / 4) := by
  rcases psi2_values w with h | h | h | h <;> rw [h] <;> constructor <;> norm_num

noncomputable def peerMechScore (t : ℕ) (ht : 1 ≤ t) (w : Fin (min 5 t) → Sig × Sig) : ℝ × ℝ :=
  if h5 : 5 ∣ t then
    have hmin : min 5 t = 5 := by
      rcases h5 with ⟨m, rfl⟩
      have hm : 1 ≤ m := by omega
      exact min_eq_left (by omega)
    let w5 : Fin 5 → Sig × Sig := fun a => w (Fin.cast hmin.symm a)
    if activeRater (blockEpoch (t / 5)) = .r1 then (psi1 w5, 0) else (0, psi2 w5)
  else
    (0, 0)

noncomputable def peerMech : Mechanism 5 where
  hk := by decide
  score := peerMechScore
  range_mem := by
    intro t ht w
    unfold peerMechScore
    split_ifs with h5 hr
    · have hmin : min 5 t = 5 := by
        rcases h5 with ⟨m, rfl⟩; omega
      have h := psi1_mem_Icc (fun a => w (Fin.cast hmin.symm a))
      exact ⟨⟨by linarith [h.1], by linarith [h.2]⟩, ⟨by norm_num, by norm_num⟩⟩
    · have hmin : min 5 t = 5 := by
        rcases h5 with ⟨m, rfl⟩; omega
      have h := psi2_mem_Icc (fun a => w (Fin.cast hmin.symm a))
      exact ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith [h.1], by linarith [h.2]⟩⟩
    · exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

-- ============================================================================
-- Section 5: Block Score Decomposition and Pathwise Properties
-- ============================================================================

def Z1 {t : ℕ} (h : Prefix t) (m : ℕ) (hm1 : 1 ≤ m) (hmt : 5 * m ≤ t) : ℝ :=
  surjInd
    (prefX h (5 * m - 4) (by omega) (by omega))
    (prefX h (5 * m - 3) (by omega) (by omega))
    (prefX h (5 * m - 2) (by omega) (by omega))

def Z2 {t : ℕ} (h : Prefix t) (m : ℕ) (hm1 : 1 ≤ m) (hmt : 5 * m ≤ t) : ℝ :=
  surjInd
    (prefY h (5 * m - 4) (by omega) (by omega))
    (prefY h (5 * m - 3) (by omega) (by omega))
    (prefY h (5 * m - 2) (by omega) (by omega))

def ZR (r : Rater) {t : ℕ} (h : Prefix t) (m : ℕ) (hm1 : 1 ≤ m) (hmt : 5 * m ≤ t) : ℝ :=
  match r with
  | .r1 => Z1 h m hm1 hmt
  | .r2 => Z2 h m hm1 hmt

def CA1 {t : ℕ} (h : Prefix t) (m : ℕ) (hm1 : 1 ≤ m) (hmt : 5 * m ≤ t) (f : Map3) : ℝ :=
  (if f (prefX h (5 * m - 1) (by omega) (by omega)) =
        prefRep2 h (5 * m - 1) (by omega) (by omega) then (1 : ℝ) else 0) -
  (if f (prefX h (5 * m) (by omega) (by omega)) =
        prefRep2 h (5 * m - 1) (by omega) (by omega) then (1 : ℝ) else 0)

def CA2 {t : ℕ} (h : Prefix t) (m : ℕ) (hm1 : 1 ≤ m) (hmt : 5 * m ≤ t) (g : Map3) : ℝ :=
  (if g (prefY h (5 * m - 1) (by omega) (by omega)) =
        prefRep1 h (5 * m - 1) (by omega) (by omega) then (1 : ℝ) else 0) -
  (if g (prefY h (5 * m) (by omega) (by omega)) =
        prefRep1 h (5 * m - 1) (by omega) (by omega) then (1 : ℝ) else 0)

def CAR (r : Rater) {t : ℕ} (h : Prefix t) (m : ℕ) (hm1 : 1 ≤ m) (hmt : 5 * m ≤ t) (f : Map3) : ℝ :=
  match r with
  | .r1 => CA1 h m hm1 hmt f
  | .r2 => CA2 h m hm1 hmt f

noncomputable def WR (r : Rater) {t : ℕ} (h : Prefix t) (m : ℕ)
    (hm1 : 1 ≤ m) (hmt : 5 * m ≤ t) (f : Map3) : ℝ :=
  if Function.Bijective f then
    (1 / 2 : ℝ) * ZR r h m hm1 hmt * (1 + (1 / 2 : ℝ) * CAR r h m hm1 hmt f)
  else 0

lemma roundScoreR_peerMech_not_dvd (r : Rater) {t : ℕ} (h : Prefix t) (s : ℕ)
    (hs1 : 1 ≤ s) (hst : s ≤ t) (hndvd : ¬ 5 ∣ s) (f : Map3) :
    roundScoreR peerMech r h s hs1 hst f = 0 := by
  cases r <;> simp [roundScoreR, roundScore1, roundScore2, peerMech, peerMechScore, hndvd]

lemma roundScoreR_peerMech_block (r : Rater) {t : ℕ} (h : Prefix t) (m : ℕ)
    (hm1 : 1 ≤ m) (hmt : 5 * m ≤ t) (f : Map3) :
    roundScoreR peerMech r h (5 * m) (by omega) hmt f =
      if activeRater (blockEpoch m) = r then WR r h m hm1 hmt f else 0 := by
  have h5 : 5 ∣ 5 * m := ⟨m, rfl⟩
  have hdiv : 5 * m / 5 = m := Nat.mul_div_right m (by decide)
  have hmin : min 5 (5 * m) = 5 := min_eq_left (by omega)
  have hwin : ∀ (a : Fin 5), winIdx 5 (5 * m) (Fin.cast hmin.symm a) = 5 * m - 4 + a.1 := by
    intro a
    change 5 * m - min 5 (5 * m) + 1 + a.1 = 5 * m - 4 + a.1
    rw [hmin]
    omega
  have hstep_eq : ∀ (a : Fin 5) (k : ℕ) (hk : 5 * m - 4 + a.1 = k) (h1 : 1 ≤ k) (h2 : k ≤ t),
      prefStep h (winIdx 5 (5 * m) (Fin.cast hmin.symm a))
        (winIdx_ge_one 5 (5 * m) _) ((winIdx_le 5 (5 * m) _).trans hmt) =
      prefStep h k h1 h2 := by
    intro a k hk h1 h2
    have hidx : winIdx 5 (5 * m) (Fin.cast hmin.symm a) = k := (hwin a).trans hk
    congr 1
  cases r
  · simp only [roundScoreR, roundScore1, peerMech, peerMechScore, dif_pos h5, hdiv]
    split_ifs with hact
    · dsimp only
      unfold psi1 WR ZR Z1 CAR CA1 cfWindow1 surjInd
      have h0 := hstep_eq 0 (5 * m - 4) (by omega) (by omega) (by omega)
      have h1 := hstep_eq 1 (5 * m - 3) (by omega) (by omega) (by omega)
      have h2 := hstep_eq 2 (5 * m - 2) (by omega) (by omega) (by omega)
      have h3 := hstep_eq 3 (5 * m - 1) (by omega) (by omega) (by omega)
      have h4 := hstep_eq 4 (5 * m) (by omega) (by omega) (by omega)
      simp only [prefRep2, prefG, prefX, prefY, h0, h1, h2, h3, h4]
      by_cases hbij : Function.Bijective f
      · simp only [surj_triple_iff, hbij, true_and, if_true]
      · simp only [surj_triple_iff, hbij, false_and, if_false, mul_zero, zero_mul]
    · rfl
  · simp only [roundScoreR, roundScore2, peerMech, peerMechScore, dif_pos h5, hdiv]
    by_cases hact : activeRater (blockEpoch m) = .r1
    · simp [hact]
    · have heq : activeRater (blockEpoch m) = .r2 := by
        cases h' : activeRater (blockEpoch m)
        · exact absurd h' hact
        · rfl
      simp only [heq, reduceCtorEq, ↓reduceIte]
      unfold psi2 WR ZR Z2 CAR CA2 cfWindow2 surjInd
      have h0 := hstep_eq 0 (5 * m - 4) (by omega) (by omega) (by omega)
      have h1 := hstep_eq 1 (5 * m - 3) (by omega) (by omega) (by omega)
      have h2 := hstep_eq 2 (5 * m - 2) (by omega) (by omega) (by omega)
      have h3 := hstep_eq 3 (5 * m - 1) (by omega) (by omega) (by omega)
      have h4 := hstep_eq 4 (5 * m) (by omega) (by omega) (by omega)
      simp only [prefRep1, prefF, prefY, prefX, h0, h1, h2, h3, h4]
      by_cases hbij : Function.Bijective f
      · simp only [surj_triple_iff, hbij, true_and, if_true]
      · simp only [surj_triple_iff, hbij, false_and, if_false, mul_zero, zero_mul]

lemma WR_frestrictLe₂ (r : Rater) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (h : Prefix t₂)
    (m : ℕ) (hm1 : 1 ≤ m) (hm1' : 5 * m ≤ t₁) (f : Map3) :
    WR r (frestrictLe₂ hle h) m hm1 hm1' f = WR r h m hm1 (hm1'.trans hle) f := by
  cases r <;>
    simp only [WR, ZR, Z1, Z2, CAR, CA1, CA2, prefRep1, prefRep2, prefF, prefG, prefX, prefY,
      prefStep_frestrictLe₂]

lemma ZR_frestrictLe₂ (r : Rater) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (h : Prefix t₂)
    (m : ℕ) (hm1 : 1 ≤ m) (hm1' : 5 * m ≤ t₁) :
    ZR r (frestrictLe₂ hle h) m hm1 hm1' = ZR r h m hm1 (hm1'.trans hle) := by
  cases r <;> simp only [ZR, Z1, Z2, prefX, prefY, prefStep_frestrictLe₂]

-- Lemma 3(1): Exact frozen-rater score constancy across the full closed epoch interval
-- [5 * N_e, 5 * N_{e+1}], plus block-internal constancy and block-sum telescoping.

lemma cumScoreR_peerMech_between_blocks (r : Rater) (m k : ℕ) (hk : k ≤ 4)
    (h : Prefix (5 * m + k)) (f : Map3) :
    cumScoreR peerMech r (5 * m + k) h f =
      cumScoreR peerMech r (5 * m) (frestrictLe₂ (by omega) h) f := by
  induction k with
  | zero =>
    exact rfl
  | succ k' ih =>
    change cumScoreR peerMech r ((5 * m + k') + 1) h f = _
    rw [cumScoreR_succ peerMech r (5 * m + k') h f]
    have hndvd : ¬ 5 ∣ (5 * m + k' + 1) := by omega
    rw [roundScoreR_peerMech_not_dvd r h (5 * m + k' + 1) (by omega) le_rfl hndvd f, add_zero]
    rw [ih (by omega) (frestrictLe₂ (by omega) h)]
    have hcomp : frestrictLe₂ (by omega : 5 * m ≤ 5 * m + k')
        (frestrictLe₂ (by omega : 5 * m + k' ≤ 5 * m + k' + 1) h) =
        frestrictLe₂ (by omega : 5 * m ≤ 5 * m + (k' + 1)) h := by
      ext i; rfl
    rw [hcomp]

lemma cumScoreR_peerMech_block_step (r : Rater) (m : ℕ) (h : Prefix (5 * (m + 1))) (f : Map3) :
    cumScoreR peerMech r (5 * (m + 1)) h f =
      cumScoreR peerMech r (5 * m) (frestrictLe₂ (by omega) h) f +
        if activeRater (blockEpoch (m + 1)) = r then
          WR r h (m + 1) (Nat.succ_pos m) le_rfl f
        else 0 := by
  change cumScoreR peerMech r ((5 * m + 4) + 1) h f = _
  rw [cumScoreR_succ peerMech r (5 * m + 4) h f]
  have hmid := cumScoreR_peerMech_between_blocks r m 4 le_rfl (frestrictLe₂ (by omega) h) f
  have hcomp : frestrictLe₂ (by omega : 5 * m ≤ 5 * m + 4)
      (frestrictLe₂ (by omega : 5 * m + 4 ≤ 5 * (m + 1)) h) =
      frestrictLe₂ (by omega : 5 * m ≤ 5 * (m + 1)) h := by
    ext i; rfl
  rw [hmid, hcomp]
  congr 1
  simpa using roundScoreR_peerMech_block r h (m + 1) (Nat.succ_pos m) le_rfl f

lemma frozen_cumScore_const {e : ℕ} (he : 1 ≤ e) {s : ℕ}
    (hs1 : 5 * epochStart e ≤ s) (hs2 : s ≤ 5 * epochStart (e + 1))
    (h : Prefix s) (f : Map3) :
    cumScoreR peerMech (frozenRater e) s h f =
      cumScoreR peerMech (frozenRater e) (5 * epochStart e) (frestrictLe₂ hs1 h) f := by
  induction s, hs1 using Nat.le_induction with
  | base =>
    rfl
  | succ s' hs1' ih =>
    rw [cumScoreR_succ]
    have hround : roundScoreR peerMech (frozenRater e) h (s' + 1) (Nat.succ_pos s') le_rfl f = 0 := by
      by_cases h5 : 5 ∣ (s' + 1)
      · rcases h5 with ⟨m, hm⟩
        have hm1 : epochStart e < m := by omega
        have hm2 : m ≤ epochStart (e + 1) := by omega
        have hbe : blockEpoch m = e := blockEpoch_eq_of_mem he hm1 hm2
        have hne : activeRater (blockEpoch m) ≠ frozenRater e := by
          rw [hbe]
          unfold frozenRater
          cases activeRater e <;> decide
        have hb := roundScoreR_peerMech_block (frozenRater e) h m (by omega) (by omega) f
        rw [if_neg hne] at hb
        simpa [hm] using hb
      · exact roundScoreR_peerMech_not_dvd (frozenRater e) h (s' + 1) (Nat.succ_pos s') le_rfl h5 f
    rw [hround, add_zero, ih (by omega) (frestrictLe₂ s'.le_succ h)]
    have hcomp : frestrictLe₂ hs1' (frestrictLe₂ s'.le_succ h) =
        frestrictLe₂ (hs1'.trans s'.le_succ) h := by
      ext i; rfl
    rw [hcomp]

lemma active_cumScore_epoch_blocks {e ℓ : ℕ} (he : 1 ≤ e) (hℓ : ℓ ≤ epochLen e)
    (h : Prefix (5 * (epochStart e + ℓ))) (f : Map3) :
    cumScoreR peerMech (activeRater e) (5 * (epochStart e + ℓ)) h f =
      cumScoreR peerMech (activeRater e) (5 * epochStart e) (frestrictLe₂ (by omega) h) f +
        ∑ j : Fin ℓ,
          WR (activeRater e) h (epochStart e + j.1 + 1) (by omega) (by omega) f := by
  induction ℓ with
  | zero =>
    simp [frestrictLe₂_self]
  | succ ℓ' ih =>
    have hstep := cumScoreR_peerMech_block_step (activeRater e) (epochStart e + ℓ') h f
    have hbe : blockEpoch (epochStart e + ℓ' + 1) = e := by
      apply blockEpoch_eq_of_mem he
      · omega
      · rw [epochStart_succ he]; omega
    rw [hbe, if_pos rfl] at hstep
    change cumScoreR peerMech (activeRater e) (5 * (epochStart e + ℓ' + 1)) h f = _
    rw [hstep, ih (by omega) (frestrictLe₂ (by omega) h), Fin.sum_univ_castSucc, add_assoc]
    have hcomp : frestrictLe₂ (by omega : 5 * epochStart e ≤ 5 * (epochStart e + ℓ'))
        (frestrictLe₂ (by omega : 5 * (epochStart e + ℓ') ≤ 5 * (epochStart e + (ℓ' + 1))) h) =
        frestrictLe₂ (by omega : 5 * epochStart e ≤ 5 * (epochStart e + (ℓ' + 1))) h := by
      ext i; rfl
    rw [hcomp]
    rfl

lemma cumScoreR_peerMech_total_blocks (r : Rater) (N : ℕ) (h : Prefix (5 * N)) (f : Map3) :
    cumScoreR peerMech r (5 * N) h f =
      ∑ m : Fin N,
        if activeRater (blockEpoch (m.1 + 1)) = r then
          WR r h (m.1 + 1) (Nat.succ_pos m.1) (by omega) f
        else 0 := by
  induction N with
  | zero =>
    simp [cumScoreR_zero]
  | succ N' ih =>
    rw [cumScoreR_peerMech_block_step r N' h f, ih (frestrictLe₂ (by omega) h),
      Fin.sum_univ_castSucc]
    rfl

end PeerPrediction586
end FrontierRL

namespace FrontierRL
namespace PeerPrediction586

open Finset Function
open scoped BigOperators

-- ============================================================================
-- Section 6: Elementary Log Bounds
-- ============================================================================

lemma exp_one_ge_nine_fourths : (9 / 4 : ℝ) ≤ Real.exp 1 := by
  have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
    have := Real.add_one_le_exp (1 / 2 : ℝ)
    linarith
  have hsq : (9 / 4 : ℝ) ≤ (Real.exp (1 / 2)) ^ 2 := by nlinarith
  have hexp : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]
    norm_num
  linarith

lemma log_two_lt_one : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  linarith [exp_one_ge_nine_fourths]

lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h1 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
    have := Real.add_one_le_exp (-(1 / 4 : ℝ))
    linarith
  have hsq : (9 / 16 : ℝ) ≤ (Real.exp (-(1 / 4 : ℝ))) ^ 2 := by nlinarith
  have hexp : (Real.exp (-(1 / 4 : ℝ))) ^ 2 = Real.exp (-(1 / 2 : ℝ)) := by
    rw [sq, ← Real.exp_add]
    norm_num
  have hinv : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by linarith
  have hmul : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.exp_add]; norm_num
  have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  nlinarith

lemma log_seven_lt_three : Real.log 7 < 3 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 := exp_one_ge_nine_fourths
  have h3 : (9 / 4 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := by
    have hnn : (0 : ℝ) ≤ 9 / 4 := by norm_num
    nlinarith [sq_nonneg (Real.exp 1 - 9 / 4)]
  have hexp : (Real.exp 1) ^ 3 = Real.exp 3 := by
    rw [← Real.exp_nat_mul]; norm_num
  linarith [h3, hexp]

-- ============================================================================
-- Section 7: Lemma 1 (Constants, CA Payoff, and Pathwise Block Score Properties)
-- ============================================================================

lemma pMin_le_prob (P : CovSignLaw) (p : Sig × Sig) : pMin P ≤ P.prob p :=
  Finset.inf'_le P.prob (Finset.mem_univ p)

lemma pMin_pos (P : CovSignLaw) : 0 < pMin P := by
  unfold pMin
  rw [Finset.lt_inf'_iff]
  intro p _
  exact P.pos p

lemma pMin_le_one_ninth (P : CovSignLaw) : pMin P ≤ 1 / 9 := by
  have hsum : ∑ p : Sig × Sig, pMin P ≤ ∑ p : Sig × Sig, P.prob p :=
    Finset.sum_le_sum fun p _ => pMin_le_prob P p
  rw [P.sum_one, Finset.sum_const, Finset.card_univ] at hsum
  have hcard : Fintype.card (Sig × Sig) = 9 := by simp
  rw [hcard, nsmul_eq_mul] at hsum
  norm_num at hsum
  linarith

lemma margX_pos (P : CovSignLaw) (i : Sig) : 0 < margX P i :=
  Finset.sum_pos (fun j _ => P.pos (i, j)) Finset.univ_nonempty

lemma margY_pos (P : CovSignLaw) (j : Sig) : 0 < margY P j :=
  Finset.sum_pos (fun i _ => P.pos (i, j)) Finset.univ_nonempty

lemma sum_margX (P : CovSignLaw) : ∑ i : Sig, margX P i = 1 := by
  unfold margX
  rw [← Fintype.sum_prod_type]
  exact P.sum_one

lemma sum_margY (P : CovSignLaw) : ∑ j : Sig, margY P j = 1 := by
  unfold margY
  rw [Finset.sum_comm, ← Fintype.sum_prod_type]
  exact P.sum_one

lemma margX_le_one (P : CovSignLaw) (i : Sig) : margX P i ≤ 1 := by
  rw [← sum_margX P]
  exact Finset.single_le_sum (fun k _ => le_of_lt (margX_pos P k)) (Finset.mem_univ i)

lemma margY_le_one (P : CovSignLaw) (j : Sig) : margY P j ≤ 1 := by
  rw [← sum_margY P]
  exact Finset.single_le_sum (fun k _ => le_of_lt (margY_pos P k)) (Finset.mem_univ j)

lemma margX_ge_pMin (P : CovSignLaw) (i : Sig) : pMin P ≤ margX P i := by
  have h1 : P.prob (i, 0) ≤ margX P i :=
    Finset.single_le_sum (fun j _ => le_of_lt (P.pos (i, j))) (Finset.mem_univ 0)
  exact (pMin_le_prob P (i, 0)).trans h1

lemma margY_ge_pMin (P : CovSignLaw) (j : Sig) : pMin P ≤ margY P j := by
  have h1 : P.prob (0, j) ≤ margY P j :=
    Finset.single_le_sum (fun i _ => le_of_lt (P.pos (i, j))) (Finset.mem_univ 0)
  exact (pMin_le_prob P (0, j)).trans h1

private lemma amgm_three {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a + b + c = 1) : 27 * a * b * c ≤ 1 := by
  have hident : (a + b + c) ^ 3 - 27 * a * b * c =
      (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 2 +
        3 * (a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2) := by ring
  have hnn1 : 0 ≤ (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 2 := by positivity
  have hnn2 : 0 ≤ 3 * (a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2) := by positivity
  rw [hsum] at hident hnn1
  linarith

lemma cX_pos (P : CovSignLaw) : 0 < cX P := by
  unfold cX
  have h0 := margX_pos P 0
  have h1 := margX_pos P 1
  have h2 := margX_pos P 2
  positivity

lemma cY_pos (P : CovSignLaw) : 0 < cY P := by
  unfold cY
  have h0 := margY_pos P 0
  have h1 := margY_pos P 1
  have h2 := margY_pos P 2
  positivity

lemma cX_le_two_ninths (P : CovSignLaw) : cX P ≤ 2 / 9 := by
  have hsum : margX P 0 + margX P 1 + margX P 2 = 1 := by
    simpa [Fin.sum_univ_three] using sum_margX P
  have h := amgm_three (le_of_lt (margX_pos P 0)) (le_of_lt (margX_pos P 1))
    (le_of_lt (margX_pos P 2)) hsum
  unfold cX
  linarith

lemma cY_le_two_ninths (P : CovSignLaw) : cY P ≤ 2 / 9 := by
  have hsum : margY P 0 + margY P 1 + margY P 2 = 1 := by
    simpa [Fin.sum_univ_three] using sum_margY P
  have h := amgm_three (le_of_lt (margY_pos P 0)) (le_of_lt (margY_pos P 1))
    (le_of_lt (margY_pos P 2)) hsum
  unfold cY
  linarith

lemma cMin_pos (P : CovSignLaw) : 0 < cMin P :=
  lt_min (cX_pos P) (cY_pos P)

lemma cMin_le_two_ninths (P : CovSignLaw) : cMin P ≤ 2 / 9 :=
  (min_le_left _ _).trans (cX_le_two_ninths P)

lemma q0_pos (P : CovSignLaw) : 0 < q0 P := by
  unfold q0
  have hc := cMin_pos P
  have hp := pMin_pos P
  positivity

lemma q0_le_inv729 (P : CovSignLaw) : q0 P ≤ 1 / 729 := by
  unfold q0
  have hc1 := cMin_pos P
  have hc2 := cMin_le_two_ninths P
  have hp1 := pMin_pos P
  have hp2 := pMin_le_one_ninth P
  have hsq : (pMin P) ^ 2 ≤ (1 / 9 : ℝ) ^ 2 := by nlinarith
  nlinarith

lemma q0_lt_half (P : CovSignLaw) : q0 P < 1 / 2 := by
  linarith [q0_le_inv729 P]

lemma covMat_diag_pos (P : CovSignLaw) (i : Sig) : 0 < covMat P i i :=
  P.cov_diag_pos i

lemma covMat_off_neg (P : CovSignLaw) {i j : Sig} (hne : i ≠ j) : covMat P i j < 0 :=
  P.cov_off_neg i j hne

lemma gamma0_pos (P : CovSignLaw) : 0 < gamma0 P := by
  unfold gamma0
  rw [Finset.lt_inf'_iff]
  intro τ hτ
  have hne : τ ≠ id := (Finset.mem_erase.1 hτ).1
  have hex : ∃ i₀ : Sig, τ i₀ ≠ i₀ := by
    by_contra hall
    push_neg at hall
    exact hne (funext hall)
  rcases hex with ⟨i₀, hi₀⟩
  have hnonneg : ∀ i : Sig, 0 ≤ covMat P i i - covMat P i (τ i) := by
    intro i
    by_cases h : τ i = i
    · simp [h]
    · have h1 := covMat_diag_pos P i
      have h2 := covMat_off_neg P (Ne.symm h)
      linarith
  have hpos0 : 0 < covMat P i₀ i₀ - covMat P i₀ (τ i₀) := by
    have h1 := covMat_diag_pos P i₀
    have h2 := covMat_off_neg P (Ne.symm hi₀)
    linarith
  calc
    0 < covMat P i₀ i₀ - covMat P i₀ (τ i₀) := hpos0
    _ ≤ ∑ i : Sig, (covMat P i i - covMat P i (τ i)) :=
      Finset.single_le_sum (fun i _ => hnonneg i) (Finset.mem_univ i₀)

lemma gamma0_lt_two (P : CovSignLaw) : gamma0 P < 2 := by
  obtain ⟨τ, hτ⟩ := nonIdBij_nonempty
  have hle : gamma0 P ≤ ∑ i : Sig, (covMat P i i - covMat P i (τ i)) :=
    Finset.inf'_le _ hτ
  have hterm : ∀ i : Sig,
      covMat P i i - covMat P i (τ i) < P.prob (i, i) + margX P i := by
    intro i
    unfold covMat
    have h1 : 0 < margX P i * margY P i := mul_pos (margX_pos P i) (margY_pos P i)
    have h2 : 0 < P.prob (i, τ i) := P.pos (i, τ i)
    have h3 : margX P i * margY P (τ i) ≤ margX P i := by
      nlinarith [margX_pos P i, margY_le_one P (τ i)]
    linarith
  have hsum_lt : ∑ i : Sig, (covMat P i i - covMat P i (τ i)) <
      ∑ i : Sig, (P.prob (i, i) + margX P i) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hterm i)
  have hdiag_le : ∑ i : Sig, P.prob (i, i) ≤ 1 := by
    rw [← sum_margX P]
    refine Finset.sum_le_sum fun i _ => ?_
    exact Finset.single_le_sum (fun j _ => le_of_lt (P.pos (i, j))) (Finset.mem_univ i)
  rw [Finset.sum_add_distrib, sum_margX P] at hsum_lt
  linarith

lemma eps0_pos (P : CovSignLaw) : 0 < eps0 P := by
  unfold eps0
  have hg := gamma0_pos P
  positivity

lemma eps0_lt_quarter (P : CovSignLaw) : eps0 P < 1 / 4 := by
  unfold eps0
  have hg1 := gamma0_pos P
  have hg2 := gamma0_lt_two P
  rw [div_lt_iff₀ (by linarith)]
  linarith

lemma delta0_pos (P : CovSignLaw) : 0 < delta0 P := by
  unfold delta0
  have hc := cMin_pos P
  have hg := gamma0_pos P
  positivity

lemma delta0_lt_cMin_div_eight (P : CovSignLaw) : delta0 P < cMin P / 8 := by
  unfold delta0
  have hc := cMin_pos P
  have hg := gamma0_lt_two P
  nlinarith

lemma delta0_le_inv36 (P : CovSignLaw) : delta0 P ≤ 1 / 36 := by
  have h1 := delta0_lt_cMin_div_eight P
  have h2 := cMin_le_two_ninths P
  linarith

-- Lemma 1(2): CA Payoff bounds and strict bijection gaps (both directions).

lemma caPayoff_abs_le_one (P : CovSignLaw) (f g : Map3) : |caPayoff P f g| ≤ 1 := by
  unfold caPayoff covMat
  have hsplit :
      (∑ i : Sig, ∑ j : Sig, (P.prob (i, j) - margX P i * margY P j) *
        (if f i = g j then (1 : ℝ) else 0)) =
      (∑ i : Sig, ∑ j : Sig, P.prob (i, j) * (if f i = g j then (1 : ℝ) else 0)) -
      (∑ i : Sig, ∑ j : Sig, margX P i * margY P j * (if f i = g j then (1 : ℝ) else 0)) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
  rw [hsplit]
  have hA0 : 0 ≤ ∑ i : Sig, ∑ j : Sig, P.prob (i, j) * (if f i = g j then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
      split_ifs <;> linarith [P.pos (i, j)]
  have hA1 : ∑ i : Sig, ∑ j : Sig, P.prob (i, j) * (if f i = g j then (1 : ℝ) else 0) ≤ 1 := by
    calc
      ∑ i : Sig, ∑ j : Sig, P.prob (i, j) * (if f i = g j then (1 : ℝ) else 0)
        ≤ ∑ i : Sig, ∑ j : Sig, P.prob (i, j) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          split_ifs <;> linarith [P.pos (i, j)]
      _ = 1 := by rw [← Fintype.sum_prod_type]; exact P.sum_one
  have hB0 : 0 ≤ ∑ i : Sig, ∑ j : Sig,
      margX P i * margY P j * (if f i = g j then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
      have hxy := mul_pos (margX_pos P i) (margY_pos P j)
      split_ifs <;> linarith
  have hB1 : ∑ i : Sig, ∑ j : Sig,
      margX P i * margY P j * (if f i = g j then (1 : ℝ) else 0) ≤ 1 := by
    calc
      ∑ i : Sig, ∑ j : Sig, margX P i * margY P j * (if f i = g j then (1 : ℝ) else 0)
        ≤ ∑ i : Sig, ∑ j : Sig, margX P i * margY P j := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          have hxy := mul_pos (margX_pos P i) (margY_pos P j)
          split_ifs <;> linarith
      _ = (∑ i : Sig, margX P i) * (∑ j : Sig, margY P j) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
      _ = 1 := by rw [sum_margX, sum_margY, mul_one]
  rw [abs_le]
  constructor <;> linarith

lemma caPayoff_bij_eq (P : CovSignLaw) (π₁ : Map3) {π₂ : Map3}
    (h2 : Function.Bijective π₂) :
    caPayoff P π₁ π₂ = ∑ i : Sig, covMat P i ((Equiv.ofBijective π₂ h2).symm (π₁ i)) := by
  unfold caPayoff
  refine Finset.sum_congr rfl fun i _ => ?_
  let e2 := Equiv.ofBijective π₂ h2
  have hiff : ∀ j : Sig, (π₁ i = π₂ j) ↔ j = e2.symm (π₁ i) := by
    intro j
    constructor
    · intro h
      have := congrArg e2.symm h
      simpa [e2] using this.symm
    · intro h
      rw [h]
      exact (e2.apply_symm_apply (π₁ i)).symm
  simp only [hiff, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rfl

lemma caPayoff_gap_left (P : CovSignLaw) {πs π : Map3}
    (hs : Function.Bijective πs) (hπ : Function.Bijective π) (hne : π ≠ πs) :
    gamma0 P ≤ caPayoff P πs πs - caPayoff P π πs := by
  rw [caPayoff_bij_eq P πs hs, caPayoff_bij_eq P π hs]
  let es := Equiv.ofBijective πs hs
  let τ : Map3 := fun i => es.symm (π i)
  have hdiag : ∀ i : Sig, (Equiv.ofBijective πs hs).symm (πs i) = i :=
    fun i => (Equiv.ofBijective πs hs).symm_apply_apply i
  simp_rw [hdiag]
  rw [← Finset.sum_sub_distrib]
  have hτbij : Function.Bijective τ := es.symm.bijective.comp hπ
  have hτne : τ ≠ id := by
    intro heq
    apply hne
    funext i
    have hi : es.symm (π i) = i := congrFun heq i
    calc π i = es (es.symm (π i)) := (es.apply_symm_apply (π i)).symm
      _ = es i := congrArg es hi
      _ = πs i := rfl
  have hmem : τ ∈ nonIdBij := Finset.mem_erase.2 ⟨hτne, mem_bijFinset.2 hτbij⟩
  exact Finset.inf'_le _ hmem

lemma caPayoff_gap_right (P : CovSignLaw) {πs π : Map3}
    (hs : Function.Bijective πs) (hπ : Function.Bijective π) (hne : π ≠ πs) :
    gamma0 P ≤ caPayoff P πs πs - caPayoff P πs π := by
  rw [caPayoff_bij_eq P πs hs, caPayoff_bij_eq P πs hπ]
  let es := Equiv.ofBijective πs hs
  let eπ := Equiv.ofBijective π hπ
  let τ : Map3 := fun i => eπ.symm (πs i)
  have hdiag : ∀ i : Sig, (Equiv.ofBijective πs hs).symm (πs i) = i :=
    fun i => (Equiv.ofBijective πs hs).symm_apply_apply i
  simp_rw [hdiag]
  rw [← Finset.sum_sub_distrib]
  have hτbij : Function.Bijective τ := eπ.symm.bijective.comp hs
  have hτne : τ ≠ id := by
    intro heq
    apply hne
    funext i
    have hi : eπ.symm (πs i) = i := congrFun heq i
    calc π i = eπ i := rfl
      _ = eπ (eπ.symm (πs i)) := congrArg eπ hi.symm
      _ = πs i := eπ.apply_symm_apply (πs i)
  have hmem : τ ∈ nonIdBij := Finset.mem_erase.2 ⟨hτne, mem_bijFinset.2 hτbij⟩
  exact Finset.inf'_le _ hmem

-- Lemma 1(3): Pathwise block score bounds and exact cancellation.

lemma ZR_values (r : Rater) {t : ℕ} (h : Prefix t) (m : ℕ) (hm1 : 1 ≤ m) (hmt : 5 * m ≤ t) :
    ZR r h m hm1 hmt = 0 ∨ ZR r h m hm1 hmt = 1 := by
  cases r <;> unfold ZR Z1 Z2 surjInd <;> split_ifs <;> simp

lemma CAR_values (r : Rater) {t : ℕ} (h : Prefix t) (m : ℕ) (hm1 : 1 ≤ m)
    (hmt : 5 * m ≤ t) (f : Map3) :
    CAR r h m hm1 hmt f = -1 ∨ CAR r h m hm1 hmt f = 0 ∨ CAR r h m hm1 hmt f = 1 := by
  cases r <;> unfold CAR CA1 CA2 <;> split_ifs <;> norm_num

lemma WR_values (r : Rater) {t : ℕ} (h : Prefix t) (m : ℕ) (hm1 : 1 ≤ m)
    (hmt : 5 * m ≤ t) (f : Map3) :
    WR r h m hm1 hmt f ∈ ({0, (1 / 4 : ℝ), (1 / 2 : ℝ), (3 / 4 : ℝ)} : Set ℝ) := by
  unfold WR
  split_ifs
  · rcases ZR_values r h m hm1 hmt with hZ | hZ <;>
    rcases CAR_values r h m hm1 hmt f with hC | hC | hC <;>
    rw [hZ, hC] <;> norm_num
  · simp

lemma WR_mem_Icc (r : Rater) {t : ℕ} (h : Prefix t) (m : ℕ) (hm1 : 1 ≤ m)
    (hmt : 5 * m ≤ t) (f : Map3) :
    WR r h m hm1 hmt f ∈ Set.Icc (0 : ℝ) (3 / 4) := by
  rcases WR_values r h m hm1 hmt f with hv | hv | hv | hv <;> rw [hv] <;> constructor <;> norm_num

lemma WR_eq_zero_of_not_bij (r : Rater) {t : ℕ} (h : Prefix t) (m : ℕ) (hm1 : 1 ≤ m)
    (hmt : 5 * m ≤ t) {f : Map3} (hf : ¬ Function.Bijective f) :
    WR r h m hm1 hmt f = 0 := by
  unfold WR
  rw [if_neg hf]

lemma WR_sub_nonbij_ge (r : Rater) {t : ℕ} (h : Prefix t) (m : ℕ) (hm1 : 1 ≤ m)
    (hmt : 5 * m ≤ t) {π f : Map3} (hπ : Function.Bijective π) (hf : ¬ Function.Bijective f) :
    (1 / 4 : ℝ) * ZR r h m hm1 hmt ≤ WR r h m hm1 hmt π - WR r h m hm1 hmt f := by
  rw [WR_eq_zero_of_not_bij r h m hm1 hmt hf, sub_zero]
  simp only [WR, hπ, ↓reduceIte]
  rcases ZR_values r h m hm1 hmt with hZ | hZ <;>
  rcases CAR_values r h m hm1 hmt π with hC | hC | hC <;>
  rw [hZ, hC] <;> norm_num

lemma WR_sub_bij_eq (r : Rater) {t : ℕ} (h : Prefix t) (m : ℕ) (hm1 : 1 ≤ m)
    (hmt : 5 * m ≤ t) {π f : Map3} (hπ : Function.Bijective π) (hf : Function.Bijective f) :
    WR r h m hm1 hmt π - WR r h m hm1 hmt f =
      (1 / 4 : ℝ) * ZR r h m hm1 hmt * (CAR r h m hm1 hmt π - CAR r h m hm1 hmt f) := by
  simp only [WR, hπ, hf, ↓reduceIte]
  ring

lemma WR_sub_bij_values (r : Rater) {t : ℕ} (h : Prefix t) (m : ℕ) (hm1 : 1 ≤ m)
    (hmt : 5 * m ≤ t) {π f : Map3} (hπ : Function.Bijective π) (hf : Function.Bijective f) :
    WR r h m hm1 hmt π - WR r h m hm1 hmt f ∈
      ({-(1 / 2 : ℝ), -(1 / 4 : ℝ), 0, (1 / 4 : ℝ), (1 / 2 : ℝ)} : Set ℝ) := by
  rw [WR_sub_bij_eq r h m hm1 hmt hπ hf]
  rcases ZR_values r h m hm1 hmt with hZ | hZ <;>
  rcases CAR_values r h m hm1 hmt π with hC1 | hC1 | hC1 <;>
  rcases CAR_values r h m hm1 hmt f with hC2 | hC2 | hC2 <;>
  rw [hZ, hC1, hC2] <;> norm_num

noncomputable def diffLo (f : Map3) : ℝ := if Function.Bijective f then -(1 / 2 : ℝ) else 0
noncomputable def diffHi (f : Map3) : ℝ := if Function.Bijective f then (1 / 2 : ℝ) else (3 / 4 : ℝ)

lemma diffHi_sub_diffLo_le_one (f : Map3) : diffHi f - diffLo f ≤ 1 := by
  unfold diffLo diffHi
  split_ifs <;> norm_num

lemma WR_sub_mem_diffIcc (r : Rater) {t : ℕ} (h : Prefix t) (m : ℕ) (hm1 : 1 ≤ m)
    (hmt : 5 * m ≤ t) {π : Map3} (hπ : Function.Bijective π) (f : Map3) :
    WR r h m hm1 hmt π - WR r h m hm1 hmt f ∈ Set.Icc (diffLo f) (diffHi f) := by
  by_cases hf : Function.Bijective f
  · simp only [diffLo, diffHi, hf, ↓reduceIte]
    rcases WR_sub_bij_values r h m hm1 hmt hπ hf with hv | hv | hv | hv | hv <;>
      rw [hv] <;> constructor <;> norm_num
  · simp only [diffLo, diffHi, hf, ↓reduceIte]
    rw [WR_eq_zero_of_not_bij r h m hm1 hmt hf, sub_zero]
    exact WR_mem_Icc r h m hm1 hmt π

-- ============================================================================
-- Section 8: Lemma 2 (Hedge Concentration Under Score Gaps)
-- ============================================================================

lemma hedge_bijection_mass (S : Map3 → ℝ)
    (hgap : ∀ a ∈ bijFinset, ∀ b ∈ nonBijFinset, Real.log 7 ≤ S a - S b) :
    (2 / 3 : ℝ) ≤ ∑ a ∈ bijFinset, hedgeProb S a := by
  obtain ⟨a₀, ha₀, hmin⟩ := bijFinset.exists_min_image S bijFinset_nonempty
  let sMin := S a₀
  have hbij_ge : 6 * Real.exp sMin ≤ ∑ a ∈ bijFinset, Real.exp (S a) := by
    calc
      6 * Real.exp sMin = ∑ _a ∈ bijFinset, Real.exp sMin := by
        rw [Finset.sum_const, card_bijFinset, nsmul_eq_mul]; norm_num
      _ ≤ ∑ a ∈ bijFinset, Real.exp (S a) :=
        Finset.sum_le_sum fun a ha => Real.exp_le_exp.2 (hmin a ha)
  have hnonbij_le : ∑ b ∈ nonBijFinset, Real.exp (S b) ≤ 3 * Real.exp sMin := by
    have hterm : ∀ b ∈ nonBijFinset, Real.exp (S b) ≤ (1 / 7 : ℝ) * Real.exp sMin := by
      intro b hb
      have hg := hgap a₀ ha₀ b hb
      have hSb : S b ≤ sMin - Real.log 7 := by linarith
      calc
        Real.exp (S b) ≤ Real.exp (sMin - Real.log 7) := Real.exp_le_exp.2 hSb
        _ = Real.exp sMin / Real.exp (Real.log 7) := Real.exp_sub _ _
        _ = Real.exp sMin / 7 := by rw [Real.exp_log (by norm_num)]
        _ = (1 / 7 : ℝ) * Real.exp sMin := by ring
    calc
      ∑ b ∈ nonBijFinset, Real.exp (S b)
        ≤ ∑ _b ∈ nonBijFinset, (1 / 7 : ℝ) * Real.exp sMin := Finset.sum_le_sum hterm
      _ = 3 * Real.exp sMin := by
        rw [Finset.sum_const, card_nonBijFinset, nsmul_eq_mul]; norm_num; ring
  have hdisj : Disjoint bijFinset nonBijFinset := by
    rw [Finset.disjoint_left]
    intro f h1 h2
    exact (mem_nonBijFinset.1 h2) (mem_bijFinset.1 h1)
  have hunion : bijFinset ∪ nonBijFinset = Finset.univ := by
    ext f; simp [bijFinset, nonBijFinset, em]
  have htot : ∑ f : Map3, Real.exp (S f) =
      (∑ a ∈ bijFinset, Real.exp (S a)) + ∑ b ∈ nonBijFinset, Real.exp (S b) := by
    rw [← hunion, Finset.sum_union hdisj]
  unfold hedgeProb
  rw [← Finset.sum_div, le_div_iff₀ (sum_exp_pos S), htot]
  have hexp_pos : 0 < Real.exp sMin := Real.exp_pos sMin
  linarith

lemma hedge_leader_concentration (S : Map3 → ℝ) (πs : Map3) (M : ℝ)
    (hgap : ∀ h : Map3, h ≠ πs → M ≤ S πs - S h) :
    1 - hedgeProb S πs ≤ 26 * Real.exp (-M) := by
  have hpos : 0 < ∑ f' : Map3, Real.exp (S f') := sum_exp_pos S
  have hsplit : ∑ f' : Map3, Real.exp (S f') =
      Real.exp (S πs) + ∑ h ∈ Finset.univ.erase πs, Real.exp (S h) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ πs)]
  have h1 : 1 - hedgeProb S πs =
      (∑ h ∈ Finset.univ.erase πs, Real.exp (S h)) / ∑ f' : Map3, Real.exp (S f') := by
    unfold hedgeProb
    field_simp [ne_of_gt hpos]
    linarith [hsplit]
  rw [h1]
  have hden : Real.exp (S πs) ≤ ∑ f' : Map3, Real.exp (S f') :=
    Finset.single_le_sum (fun f' _ => le_of_lt (Real.exp_pos _)) (Finset.mem_univ πs)
  have hnum_nonneg : 0 ≤ ∑ h ∈ Finset.univ.erase πs, Real.exp (S h) :=
    Finset.sum_nonneg fun h _ => le_of_lt (Real.exp_pos _)
  have hdiv : (∑ h ∈ Finset.univ.erase πs, Real.exp (S h)) / ∑ f' : Map3, Real.exp (S f') ≤
      (∑ h ∈ Finset.univ.erase πs, Real.exp (S h)) / Real.exp (S πs) :=
    div_le_div_of_nonneg_left hnum_nonneg (Real.exp_pos _) hden
  calc
    (∑ h ∈ Finset.univ.erase πs, Real.exp (S h)) / ∑ f' : Map3, Real.exp (S f')
      ≤ (∑ h ∈ Finset.univ.erase πs, Real.exp (S h)) / Real.exp (S πs) := hdiv
    _ = ∑ h ∈ Finset.univ.erase πs, Real.exp (S h - S πs) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun h _ => (Real.exp_sub _ _).symm
    _ ≤ ∑ _h ∈ Finset.univ.erase πs, Real.exp (-M) := by
      refine Finset.sum_le_sum fun h hh => ?_
      have hne : h ≠ πs := (Finset.mem_erase.1 hh).1
      have hg := hgap h hne
      exact Real.exp_le_exp.2 (by linarith)
    _ = 26 * Real.exp (-M) := by
      rw [Finset.sum_const, card_erase_map3 πs, nsmul_eq_mul]; norm_num

-- ============================================================================
-- Section 9: Lemma 4 (Finite-Product Hoeffding's Inequality)
-- ============================================================================

def prodPMF {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (n : ℕ) (x : Fin n → Ω) : ℝ :=
  ∏ i : Fin n, μ (x i)

lemma prodPMF_nonneg {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    (n : ℕ) (x : Fin n → Ω) : 0 ≤ prodPMF μ n x :=
  Finset.prod_nonneg fun i _ => hμ (x i)

lemma expect_prod_eq_prod_expect {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (n : ℕ)
    (g : Fin n → Ω → ℝ) :
    ∑ x : Fin n → Ω, prodPMF μ n x * ∏ i : Fin n, g i (x i) =
      ∏ i : Fin n, ∑ ω : Ω, μ ω * g i ω := by
  unfold prodPMF
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i ω => μ ω * g i ω)).symm

lemma sum_prodPMF_eq_one {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hsum : ∑ ω : Ω, μ ω = 1)
    (n : ℕ) : ∑ x : Fin n → Ω, prodPMF μ n x = 1 := by
  have h := expect_prod_eq_prod_expect μ n (fun _ _ => (1 : ℝ))
  simp [hsum] at h
  exact h

private lemma hoeffding_scalar {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    1 - p + p * Real.exp t ≤ Real.exp (t * p + t ^ 2 / 8) := by
  rcases eq_or_lt_of_le hp0 with rfl | hp0'
  · simp only [sub_zero, zero_mul, add_zero, mul_zero, zero_add]
    exact Real.one_le_exp (by positivity)
  rcases eq_or_lt_of_le hp1 with rfl | hp1'
  · simp only [sub_self, zero_add, one_mul, mul_one]
    exact Real.exp_le_exp.2 (by linarith [sq_nonneg t])
  have hden_pos : ∀ s : ℝ, 0 < 1 - p + p * Real.exp s := fun s => by
    have he := Real.exp_pos s
    nlinarith
  let φ : ℝ → ℝ := fun s => Real.log (1 - p + p * Real.exp s) - s * p - s ^ 2 / 8
  let φ' : ℝ → ℝ := fun s => (p * Real.exp s) / (1 - p + p * Real.exp s) - p - s / 4
  let φ'' : ℝ → ℝ := fun s =>
    (p * (1 - p) * Real.exp s) / (1 - p + p * Real.exp s) ^ 2 - 1 / 4
  have hderiv1 : ∀ s : ℝ, HasDerivAt φ (φ' s) s := by
    intro s
    have hd_num : HasDerivAt (fun x => p * Real.exp x) (p * Real.exp s) s := by
      simpa using (Real.hasDerivAt_exp s).const_mul p
    have hd_inner : HasDerivAt (fun x => 1 - p + p * Real.exp x) (p * Real.exp s) s := by
      have h := (hasDerivAt_const s (1 - p)).add hd_num
      rw [zero_add] at h
      exact h
    have hd_log : HasDerivAt (fun x => Real.log (1 - p + p * Real.exp x))
        ((p * Real.exp s) / (1 - p + p * Real.exp s)) s :=
      hd_inner.log (ne_of_gt (hden_pos s))
    have hd_lin : HasDerivAt (fun x => x * p) p s := by
      simpa using (hasDerivAt_id s).mul_const p
    have hd_sq : HasDerivAt (fun x => x ^ 2 / 8) (s / 4) s := by
      have := ((hasDerivAt_pow 2 s).div_const (8 : ℝ))
      convert this using 1
      ring
    exact (hd_log.sub hd_lin).sub hd_sq
  have hderiv2 : ∀ s : ℝ, HasDerivAt φ' (φ'' s) s := by
    intro s
    have hd_num : HasDerivAt (fun x => p * Real.exp x) (p * Real.exp s) s := by
      simpa using (Real.hasDerivAt_exp s).const_mul p
    have hd_den : HasDerivAt (fun x => 1 - p + p * Real.exp x) (p * Real.exp s) s := by
      have h := (hasDerivAt_const s (1 - p)).add hd_num
      rw [zero_add] at h
      exact h
    have hd_quot := hd_num.div hd_den (ne_of_gt (hden_pos s))
    have hd_sub := (hd_quot.sub (hasDerivAt_const s p)).sub ((hasDerivAt_id s).div_const 4)
    convert hd_sub using 1
    simp only [φ'']
    have hne := ne_of_gt (hden_pos s)
    field_simp [hne]
    ring
  have hφ''_le : ∀ s : ℝ, φ'' s ≤ 0 := by
    intro s
    simp only [φ'']
    have hd2 : 0 < (1 - p + p * Real.exp s) ^ 2 := sq_pos_of_pos (hden_pos s)
    rw [sub_nonpos, div_le_iff₀ hd2]
    nlinarith [sq_nonneg ((1 - p) - p * Real.exp s)]
  have hφ'_anti : Antitone φ' :=
    antitone_of_deriv_nonpos (fun s => (hderiv2 s).differentiableAt)
      (fun s => by rw [(hderiv2 s).deriv]; exact hφ''_le s)
  have hφ'_zero : φ' 0 = 0 := by
    simp [φ']
  have hφ_zero : φ 0 = 0 := by
    simp [φ]
  have hφ_le : φ t ≤ 0 := by
    rcases le_total 0 t with ht | ht
    · have hanti : AntitoneOn φ (Set.Ici 0) :=
        antitoneOn_of_deriv_nonpos (convex_Ici 0)
          (fun s _ => (hderiv1 s).continuousAt.continuousWithinAt)
          (fun s _ => (hderiv1 s).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            rw [(hderiv1 s).deriv]
            have h0s : (0 : ℝ) ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
            calc φ' s ≤ φ' 0 := hφ'_anti h0s
              _ = 0 := hφ'_zero)
      calc φ t ≤ φ 0 := hanti Set.left_mem_Ici ht ht
        _ = 0 := hφ_zero
    · have hmono : MonotoneOn φ (Set.Iic 0) :=
        monotoneOn_of_deriv_nonneg (convex_Iic 0)
          (fun s _ => (hderiv1 s).continuousAt.continuousWithinAt)
          (fun s _ => (hderiv1 s).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            rw [(hderiv1 s).deriv]
            have hs0 : s ≤ 0 := le_of_lt (by simpa [interior_Iic] using hs)
            calc (0 : ℝ) = φ' 0 := hφ'_zero.symm
              _ ≤ φ' s := hφ'_anti hs0)
      calc φ t ≤ φ 0 := hmono ht Set.right_mem_Iic ht
        _ = 0 := hφ_zero
  have hlog : Real.log (1 - p + p * Real.exp t) ≤ t * p + t ^ 2 / 8 := by
    simp only [φ] at hφ_le; linarith
  calc
    1 - p + p * Real.exp t = Real.exp (Real.log (1 - p + p * Real.exp t)) :=
      (Real.exp_log (hden_pos t)).symm
    _ ≤ Real.exp (t * p + t ^ 2 / 8) := Real.exp_le_exp.2 hlog

private lemma hoeffding_mgf_unit {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ}
    (hμ0 : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω : Ω, μ ω = 1)
    (W : Ω → ℝ) (hW : ∀ ω, W ω ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    ∑ ω : Ω, μ ω * Real.exp (t * (W ω - ∑ ω' : Ω, μ ω' * W ω')) ≤ Real.exp (t ^ 2 / 8) := by
  let p := ∑ ω : Ω, μ ω * W ω
  have hp0 : 0 ≤ p := Finset.sum_nonneg fun ω _ => mul_nonneg (hμ0 ω) (hW ω).1
  have hp1 : p ≤ 1 := by
    calc p ≤ ∑ ω : Ω, μ ω * 1 :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hW ω).2 (hμ0 ω)
      _ = 1 := by simp [hμ1]
  have hconv : ∀ ω : Ω, Real.exp (t * W ω) ≤ (1 - W ω) + W ω * Real.exp t := by
    intro ω
    have hw := hW ω
    have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
      (by linarith [hw.2] : 0 ≤ 1 - W ω) hw.1 (by ring : (1 - W ω) + W ω = 1)
    rw [mul_comm t (W ω)]
    simpa [smul_eq_mul, Real.exp_zero] using hc
  have hsum_le : ∑ ω : Ω, μ ω * Real.exp (t * W ω) ≤ 1 - p + p * Real.exp t := by
    calc
      ∑ ω : Ω, μ ω * Real.exp (t * W ω)
        ≤ ∑ ω : Ω, μ ω * ((1 - W ω) + W ω * Real.exp t) :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hconv ω) (hμ0 ω)
      _ = (∑ ω : Ω, μ ω) - (∑ ω : Ω, μ ω * W ω) + (∑ ω : Ω, μ ω * W ω) * Real.exp t := by
          simp_rw [mul_add, mul_sub, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← mul_assoc, ← Finset.sum_mul]
      _ = 1 - p + p * Real.exp t := by rw [hμ1]
  have hsc := hoeffding_scalar hp0 hp1 t
  calc
    ∑ ω : Ω, μ ω * Real.exp (t * (W ω - p))
      = Real.exp (-(t * p)) * ∑ ω : Ω, μ ω * Real.exp (t * W ω) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [mul_sub, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
        ring
    _ ≤ Real.exp (-(t * p)) * Real.exp (t * p + t ^ 2 / 8) :=
        mul_le_mul_of_nonneg_left (hsum_le.trans hsc) (le_of_lt (Real.exp_pos _))
    _ = Real.exp (t ^ 2 / 8) := by
        rw [← Real.exp_add]; congr 1; ring

theorem hoeffding_fin_prod {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ}
    (hμ0 : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω : Ω, μ ω = 1)
    {n : ℕ} (hn : 1 ≤ n) (V : Ω → ℝ) {a b : ℝ}
    (hV : ∀ ω, V ω ∈ Set.Icc a b) (hlen : b - a ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    ∑ x ∈ Finset.univ.filter
        (fun x : Fin n → Ω => ∑ i : Fin n, (V (x i) - ∑ ω : Ω, μ ω * V ω) ≤ -t),
      prodPMF μ n x ≤ Real.exp (-2 * t ^ 2 / (n : ℝ)) := by
  let E_V := ∑ ω : Ω, μ ω * V ω
  let W : Ω → ℝ := fun ω => V ω - a
  have hW : ∀ ω, W ω ∈ Set.Icc (0 : ℝ) 1 := fun ω =>
    ⟨by linarith [(hV ω).1], by linarith [(hV ω).2, hlen]⟩
  have hEW : ∑ ω : Ω, μ ω * W ω = E_V - a := by
    simp only [W, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ1, one_mul, E_V]
  have hshift : ∀ ω : Ω, V ω - E_V = W ω - ∑ ω' : Ω, μ ω' * W ω' := by
    intro ω; rw [hEW]; simp only [W]; ring
  let lam : ℝ := 4 * t / (n : ℝ)
  have hlam : 0 ≤ lam := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  let S := Finset.univ.filter (fun x : Fin n → Ω => ∑ i : Fin n, (V (x i) - E_V) ≤ -t)
  have hmarkov : ∑ x ∈ S, prodPMF μ n x ≤
      ∑ x : Fin n → Ω, prodPMF μ n x *
        Real.exp (-lam * (∑ i : Fin n, (V (x i) - E_V) + t)) := by
    calc
      ∑ x ∈ S, prodPMF μ n x
        ≤ ∑ x ∈ S, prodPMF μ n x * Real.exp (-lam * (∑ i : Fin n, (V (x i) - E_V) + t)) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hle : ∑ i : Fin n, (V (x i) - E_V) ≤ -t := (Finset.mem_filter.1 hx).2
          have harg : 0 ≤ -lam * (∑ i : Fin n, (V (x i) - E_V) + t) := by nlinarith
          have hexp : 1 ≤ Real.exp (-lam * (∑ i : Fin n, (V (x i) - E_V) + t)) :=
            Real.one_le_exp harg
          nlinarith [prodPMF_nonneg hμ0 n x]
      _ ≤ ∑ x : Fin n → Ω,
          prodPMF μ n x * Real.exp (-lam * (∑ i : Fin n, (V (x i) - E_V) + t)) :=
          Finset.sum_le_univ_sum_of_nonneg fun x =>
            mul_nonneg (prodPMF_nonneg hμ0 n x) (le_of_lt (Real.exp_pos _))
  have hfact : ∑ x : Fin n → Ω,
      prodPMF μ n x * Real.exp (-lam * (∑ i : Fin n, (V (x i) - E_V) + t)) =
      Real.exp (-lam * t) * ∏ _i : Fin n,
        ∑ ω : Ω, μ ω * Real.exp (-lam * (V ω - E_V)) := by
    rw [← expect_prod_eq_prod_expect μ n (fun _ ω => Real.exp (-lam * (V ω - E_V))),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Real.exp_sum, ← Finset.mul_sum, mul_add, Real.exp_add]
    ring
  have hmgf : ∑ ω : Ω, μ ω * Real.exp (-lam * (V ω - E_V)) ≤ Real.exp (lam ^ 2 / 8) := by
    simp_rw [hshift]
    have h := hoeffding_mgf_unit hμ0 hμ1 W hW (-lam)
    simpa [neg_sq] using h
  have hprod_le : ∏ _i : Fin n, ∑ ω : Ω, μ ω * Real.exp (-lam * (V ω - E_V)) ≤
      Real.exp ((n : ℝ) * (lam ^ 2 / 8)) := by
    calc
      ∏ _i : Fin n, ∑ ω : Ω, μ ω * Real.exp (-lam * (V ω - E_V))
        ≤ ∏ _i : Fin n, Real.exp (lam ^ 2 / 8) := by
          refine Finset.prod_le_prod (fun _ _ => ?_) (fun _ _ => hmgf)
          exact Finset.sum_nonneg fun ω _ => mul_nonneg (hμ0 ω) (le_of_lt (Real.exp_pos _))
      _ = (Real.exp (lam ^ 2 / 8)) ^ n := by simp
      _ = Real.exp ((n : ℝ) * (lam ^ 2 / 8)) := (Real.exp_nat_mul _ n).symm
  calc
    ∑ x ∈ S, prodPMF μ n x
      ≤ Real.exp (-lam * t) * ∏ _i : Fin n, ∑ ω : Ω, μ ω * Real.exp (-lam * (V ω - E_V)) := by
        rw [← hfact]; exact hmarkov
    _ ≤ Real.exp (-lam * t) * Real.exp ((n : ℝ) * (lam ^ 2 / 8)) :=
        mul_le_mul_of_nonneg_left hprod_le (le_of_lt (Real.exp_pos _))
    _ = Real.exp (-lam * t + (n : ℝ) * (lam ^ 2 / 8)) := (Real.exp_add _ _).symm
    _ = Real.exp (-2 * t ^ 2 / (n : ℝ)) := by
        congr 1
        simp only [lam]
        field_simp [ne_of_gt hn_pos]
        ring

lemma hoeffding_fin_prod_of_mean_ge {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ}
    (hμ0 : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω : Ω, μ ω = 1)
    {n : ℕ} (hn : 1 ≤ n) (V : Ω → ℝ) {a b m₀ t : ℝ}
    (hV : ∀ ω, V ω ∈ Set.Icc a b) (hlen : b - a ≤ 1)
    (hmean : m₀ ≤ ∑ ω : Ω, μ ω * V ω) (ht : 0 ≤ t) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin n → Ω => ∑ i : Fin n, V (x i) ≤ (n : ℝ) * m₀ - t),
      prodPMF μ n x ≤ Real.exp (-2 * t ^ 2 / (n : ℝ)) := by
  have hsub : Finset.univ.filter (fun x : Fin n → Ω => ∑ i : Fin n, V (x i) ≤ (n : ℝ) * m₀ - t) ⊆
      Finset.univ.filter
        (fun x : Fin n → Ω => ∑ i : Fin n, (V (x i) - ∑ ω : Ω, μ ω * V ω) ≤ -t) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => prodPMF_nonneg hμ0 n x)).trans
    (hoeffding_fin_prod hμ0 hμ1 hn V hV hlen ht)

lemma hoeffding_fin_prod_lt_of_mean_ge {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ}
    (hμ0 : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω : Ω, μ ω = 1)
    {n : ℕ} (hn : 1 ≤ n) (V : Ω → ℝ) {a b m₀ t : ℝ}
    (hV : ∀ ω, V ω ∈ Set.Icc a b) (hlen : b - a ≤ 1)
    (hmean : m₀ ≤ ∑ ω : Ω, μ ω * V ω) (ht : 0 ≤ t) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin n → Ω => ∑ i : Fin n, V (x i) < (n : ℝ) * m₀ - t),
      prodPMF μ n x ≤ Real.exp (-2 * t ^ 2 / (n : ℝ)) := by
  have hsub : Finset.univ.filter (fun x : Fin n → Ω => ∑ i : Fin n, V (x i) < (n : ℝ) * m₀ - t) ⊆
      Finset.univ.filter (fun x : Fin n → Ω => ∑ i : Fin n, V (x i) ≤ (n : ℝ) * m₀ - t) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact le_of_lt hx
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => prodPMF_nonneg hμ0 n x)).trans
    (hoeffding_fin_prod_of_mean_ge hμ0 hμ1 hn V hV hlen hmean ht)

-- ============================================================================
-- Section 10: Lemma 5 (Central Binomial Bound)
-- ============================================================================

private lemma central_binom_even_sq (n : ℕ) :
    ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n) ^ 2 ≤ 1 / (2 * (n : ℝ) + 1) := by
  induction n with
  | zero =>
    norm_num
  | succ k ih =>
    have hrec : (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) * (k + 1) =
        2 * (2 * k + 1) * (Nat.choose (2 * k) k : ℝ) := by
      have hnat : Nat.choose (2 * (k + 1)) (k + 1) * (k + 1) =
          2 * (2 * k + 1) * Nat.choose (2 * k) k := by
        have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [h1]
        have h2 := Nat.succ_mul_choose_eq (2 * k + 1) k
        have h3 := Nat.succ_mul_choose_eq (2 * k) k
        have h4 : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
          have := Nat.choose_symm (by omega : k ≤ 2 * k + 1)
          have heq : 2 * k + 1 - k = k + 1 := by omega
          rw [heq] at this
          exact this
        -- Direct identity from factorial or Pascal:
        -- (2k+2) * C(2k+1, k) = C(2k+2, k+1) * (k+1)
        -- (2k+1) * C(2k, k) = C(2k+1, k+1) * (k+1)? No, use h2 directly:
        -- (2k+2) * C(2k+1, k) = C(2k+2, k+1) * (k+1), and C(2k+1, k) = C(2k, k) + C(2k, k-1)...
        -- Even simpler: (k+1) * C(2k+1, k+1) = (2k+1) * C(2k, k)? Wait:
        -- h3: (2k+1) * C(2k, k) = C(2k+1, k+1) * (k+1)! Wait: succ_mul_choose_eq n k says
        -- (n + 1) * C(n, k) = C(n + 1, k + 1) * (k + 1)!
        -- So h3: (2k + 1) * C(2k, k) = C(2k + 1, k + 1) * (k + 1)
        -- And h2: (2k + 2) * C(2k + 1, k) = C(2k + 2, k + 1) * (k + 1)
        -- With h4: C(2k+1, k) = C(2k+1, k+1), so
        -- C(2k+2, k+1) * (k+1) * (k+1) = (2k+2) * C(2k+1, k+1) * (k+1) = 2 * (k+1) * (2k+1) * C(2k, k)!
        have hstep : Nat.choose (2 * k + 2) (k + 1) * (k + 1) * (k + 1) =
            (2 * (2 * k + 1) * Nat.choose (2 * k) k) * (k + 1) := by
          calc
            Nat.choose (2 * k + 2) (k + 1) * (k + 1) * (k + 1)
              = ((2 * k + 1 + 1) * Nat.choose (2 * k + 1) k) * (k + 1) := by rw [← h2]
            _ = (2 * (k + 1)) * (Nat.choose (2 * k + 1) (k + 1) * (k + 1)) := by
                rw [h4]; ring
            _ = (2 * (k + 1)) * ((2 * k + 1) * Nat.choose (2 * k) k) := by rw [← h3]
            _ = (2 * (2 * k + 1) * Nat.choose (2 * k) k) * (k + 1) := by ring
        exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) hstep
      exact_mod_cast hnat
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hratio : (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) / (4 : ℝ) ^ (k + 1) =
        ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) *
          ((Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k) := by
      have h4 : (4 : ℝ) ^ (k + 1) = 4 * (4 : ℝ) ^ k := by ring
      rw [h4]
      field_simp [ne_of_gt hk1]
      linarith [hrec]
    rw [hratio, mul_pow]
    have hsq_le : ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) ^ 2 ≤
        (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 3) := by
      have hd1 : (0 : ℝ) < (2 * (k : ℝ) + 2) ^ 2 := by positivity
      have hd2 : (0 : ℝ) < 2 * (k : ℝ) + 3 := by positivity
      rw [div_pow, div_le_div_iff₀ hd1 hd2]
      nlinarith
    have hnn : 0 ≤ ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) ^ 2 := sq_nonneg _
    calc
      ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) ^ 2 *
          ((Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k) ^ 2
        ≤ ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) ^ 2 * (1 / (2 * (k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left ih hnn
      _ ≤ ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 3)) * (1 / (2 * (k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hsq_le (by positivity)
      _ = 1 / (2 * ((k + 1 : ℕ) : ℝ) + 1) := by
          push_cast
          have hpos : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hpos]
          ring

theorem central_binom_bound (m b : ℕ) (hm : 1 ≤ m) :
    (Nat.choose m b : ℝ) / (2 : ℝ) ^ m ≤ 1 / Real.sqrt (m : ℝ) := by
  have hmid : (Nat.choose m b : ℝ) ≤ (Nat.choose m (m / 2) : ℝ) := by
    exact_mod_cast Nat.choose_le_middle b m
  have hdiv_le : (Nat.choose m b : ℝ) / (2 : ℝ) ^ m ≤
      (Nat.choose m (m / 2) : ℝ) / (2 : ℝ) ^ m :=
    div_le_div_of_nonneg_right hmid (by positivity)
  refine hdiv_le.trans ?_
  rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
  · have hn : 1 ≤ n := by omega
    have hdiv2 : (2 * n) / 2 = n := Nat.mul_div_right n (by decide)
    rw [hdiv2]
    have h4 : (2 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n := by
      rw [pow_mul]; norm_num
    rw [h4]
    have hsq := central_binom_even_sq n
    have hlt : 1 / (2 * (n : ℝ) + 1) ≤ 1 / (2 * (n : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hsq' : ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n) ^ 2 ≤ 1 / ((2 * n : ℕ) : ℝ) := by
      push_cast; exact hsq.trans hlt
    have hsqrt := Real.sqrt_le_sqrt hsq'
    rw [Real.sqrt_sq (by positivity), Real.sqrt_div (by norm_num), Real.sqrt_one] at hsqrt
    exact hsqrt
  · have hdiv2 : (2 * n + 1) / 2 = n := by omega
    rw [hdiv2]
    have hrel : (Nat.choose (2 * n + 1) n : ℝ) / (2 : ℝ) ^ (2 * n + 1) ≤
        (Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n := by
      have hnat : Nat.choose (2 * n + 1) n * (n + 1) = (2 * n + 1) * Nat.choose (2 * n) n := by
        have hsymm : Nat.choose (2 * n + 1) (n + 1) = Nat.choose (2 * n + 1) n := by
          have := Nat.choose_symm (by omega : n ≤ 2 * n + 1)
          have heq : 2 * n + 1 - n = n + 1 := by omega
          rw [heq] at this
          exact this
        rw [← hsymm]
        exact (Nat.succ_mul_choose_eq (2 * n) n).symm
      have hreal : (Nat.choose (2 * n + 1) n : ℝ) * ((n : ℝ) + 1) =
          (2 * (n : ℝ) + 1) * (Nat.choose (2 * n) n : ℝ) := by exact_mod_cast hnat
      have h2pow : (2 : ℝ) ^ (2 * n + 1) = 2 * (4 : ℝ) ^ n := by
        rw [pow_succ, pow_mul]; norm_num; ring
      rw [h2pow]
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h4pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
      have heq : (Nat.choose (2 * n + 1) n : ℝ) / (2 * (4 : ℝ) ^ n) =
          ((2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1))) *
            ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n) := by
        field_simp [ne_of_gt hn1, ne_of_gt h4pos]
        linarith [hreal]
      rw [heq]
      have hfrac : (2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      nlinarith [div_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.choose (2 * n) n)) (le_of_lt h4pos)]
    have hsq := central_binom_even_sq n
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by positivity), Real.sqrt_div (by norm_num), Real.sqrt_one] at hsqrt
    refine hrel.trans ?_
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hsqrt

-- ============================================================================
-- Section 11: Lemma 6 (Elementary 5-Point Lattice Anti-Concentration)
-- ============================================================================

private lemma finset_card_le_of_diam_le (S : Finset ℕ) {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ b₁ ∈ S, ∀ b₂ ∈ S, |(b₁ : ℝ) - (b₂ : ℝ)| ≤ D) :
    (S.card : ℝ) ≤ D + 1 := by
  by_cases hne : S.Nonempty
  · let lo := S.min' hne
    let hi := S.max' hne
    have hlo : lo ∈ S := Finset.min'_mem S hne
    have hhi : hi ∈ S := Finset.max'_mem S hne
    have hle : lo ≤ hi := Finset.min'_le S hi hhi
    have hsub : S ⊆ Finset.Icc lo hi := fun b hb =>
      Finset.mem_Icc.2 ⟨Finset.min'_le S b hb, Finset.le_max' S b hb⟩
    have hcard : S.card ≤ hi - lo + 1 := by
      have h1 : S.card ≤ (Finset.Icc lo hi).card := Finset.card_le_card hsub
      have h2 : (Finset.Icc lo hi).card = hi + 1 - lo := Nat.card_Icc lo hi
      omega
    have hdiff : (hi : ℝ) - (lo : ℝ) ≤ D := by
      have h1 := hdiam hi hhi lo hlo
      rw [abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 hle))] at h1
      exact h1
    have hcast : ((hi - lo + 1 : ℕ) : ℝ) = (hi : ℝ) - (lo : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hle, Nat.cast_one]
    have hcard' : (S.card : ℝ) ≤ ((hi - lo + 1 : ℕ) : ℝ) := Nat.cast_le.2 hcard
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
    simp only [Finset.card_empty, Nat.cast_zero]
    linarith

private lemma prodPMF_pushforward {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (μ : α → ℝ) (f : α → β) (L : ℕ) (P : (Fin L → β) → Prop) [DecidablePred P] :
    ∑ x ∈ Finset.univ.filter (fun x : Fin L → α => P (fun i => f (x i))), prodPMF μ L x =
      ∑ y ∈ Finset.univ.filter P,
        prodPMF (fun b : β => ∑ a ∈ Finset.univ.filter (fun a => f a = b), μ a) L y := by
  have hfiber : ∀ y : Fin L → β,
      ∑ x ∈ Finset.univ.filter (fun x : Fin L → α => (fun i => f (x i)) = y), prodPMF μ L x =
        prodPMF (fun b : β => ∑ a ∈ Finset.univ.filter (fun a => f a = b), μ a) L y := by
    intro y
    unfold prodPMF
    rw [Finset.sum_filter]
    have h1 : ∑ x : Fin L → α,
        (if (fun i => f (x i)) = y then ∏ i : Fin L, μ (x i) else 0) =
        ∑ x : Fin L → α, ∏ i : Fin L, (if f (x i) = y i then μ (x i) else 0) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hxy : (fun i => f (x i)) = y
      · rw [if_pos hxy]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hi : f (x i) = y i := congrFun hxy i
        rw [if_pos hi]
      · rw [if_neg hxy]
        have hex : ∃ i : Fin L, f (x i) ≠ y i := by
          by_contra hall; push_neg at hall; exact hxy (funext hall)
        rcases hex with ⟨i₀, hi₀⟩
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (if_neg hi₀)
    rw [h1]
    have h2 : ∀ i : Fin L,
        ∑ a ∈ Finset.univ.filter (fun a => f a = y i), μ a =
          ∑ a : α, if f a = y i then μ a else 0 := fun i => Finset.sum_filter _ _
    simp_rw [h2]
    exact (Fintype.prod_sum (fun i a => if f a = y i then μ a else 0)).symm
  let g : (Fin L → α) → (Fin L → β) := fun x i => f (x i)
  have hmaps : ∀ x ∈ Finset.univ.filter (fun x : Fin L → α => P (g x)),
      g x ∈ Finset.univ.filter P := fun x hx =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hfilt : (Finset.univ.filter (fun x : Fin L → α => P (g x))).filter (fun x => g x = y) =
      Finset.univ.filter (fun x : Fin L → α => g x = y) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ (Finset.mem_filter.1 hy).2, h⟩⟩
  rw [hfilt]
  exact hfiber y

private lemma rademacher_card_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ℕ) :
    (Finset.univ.filter (fun e : ι → Bool =>
      (Finset.univ.filter (fun i : ι => e i = true)).card = b)).card =
      Nat.choose (Fintype.card ι) b := by
  have hbij : (Finset.univ.filter (fun e : ι → Bool =>
      (Finset.univ.filter (fun i : ι => e i = true)).card = b)).card =
      (Finset.powersetCard b (Finset.univ : Finset ι)).card := by
    refine Finset.card_bij (fun e _ => Finset.univ.filter (fun i => e i = true)) ?_ ?_ ?_
    · intro e he
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, (Finset.mem_filter.1 he).2⟩
    · intro e₁ _ e₂ _ h
      dsimp only at h
      funext i
      have hi : i ∈ Finset.univ.filter (fun j => e₁ j = true) ↔
          i ∈ Finset.univ.filter (fun j => e₂ j = true) := by rw [h]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      cases he1 : e₁ i <;> cases he2 : e₂ i <;> simp_all
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      refine ⟨fun i => decide (i ∈ s), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
        have hfs : Finset.univ.filter (fun i => i ∈ s) = s := by ext i; simp
        rw [hfs]
        exact hs.2
      · ext i; simp
  rw [hbij, Finset.card_powersetCard, Finset.card_univ]

private lemma rademacher_anticonc {L : ℕ} (c : Fin L → Bool) (R K : ℝ) (hK : 0 ≤ K)
    (hm : 1 ≤ (Finset.univ.filter (fun i : Fin L => c i = true)).card) :
    ∑ _e ∈ Finset.univ.filter (fun e : Fin L → Bool =>
        |R + ∑ i : Fin L, (if c i = true then (if e i = true then (2 : ℝ) else -2) else 0)| ≤ 4 * K),
      (1 / 2 : ℝ) ^ L ≤
      (2 * K + 1) / Real.sqrt ((Finset.univ.filter (fun i : Fin L => c i = true)).card : ℝ) := by
  let A : Finset (Fin L) := Finset.univ.filter (fun i => c i = true)
  let m : ℕ := A.card
  change _ ≤ (2 * K + 1) / Real.sqrt (m : ℝ)
  have hsum_eq : ∀ e : Fin L → Bool,
      ∑ i : Fin L, (if c i = true then (if e i = true then (2 : ℝ) else -2) else 0) =
        4 * ((A.filter (fun i => e i = true)).card : ℝ) - 2 * (m : ℝ) := by
    intro e
    rw [← Finset.sum_filter]
    have hsplit : ∑ i ∈ A, (if e i = true then (2 : ℝ) else -2) =
        ∑ i ∈ A, ((if e i = true then (4 : ℝ) else 0) - 2) := by
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul]
    ring
  -- Split e : Fin L → Bool into e_A : {i // i ∈ A} → Bool and e_B : {i // i ∉ A} → Bool.
  let splitEquiv : (Fin L → Bool) ≃ (({i // i ∈ A} → Bool) × ({i // i ∉ A} → Bool)) :=
    { toFun := fun e => (fun i => e i.1, fun i => e i.1)
      invFun := fun p i => if hi : i ∈ A then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
      left_inv := fun e => funext fun i => by by_cases hi : i ∈ A <;> simp [hi]
      right_inv := fun p => Prod.ext (funext fun ⟨i, hi⟩ => by simp [hi])
        (funext fun ⟨i, hi⟩ => by simp [hi]) }
  have hcard_split : ∀ e : Fin L → Bool,
      (A.filter (fun i => e i = true)).card =
        (Finset.univ.filter (fun i : {i // i ∈ A} => e i.1 = true)).card := by
    intro e
    refine Finset.card_bij (fun i hi => ⟨i, (Finset.mem_filter.1 hi).1⟩) ?_ ?_ ?_
    · intro i hi; simp [(Finset.mem_filter.1 hi).2]
    · intro i₁ _ i₂ _ h; exact congrArg Subtype.val h
    · intro ⟨i, hi⟩ hmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact ⟨i, Finset.mem_filter.2 ⟨hi, hmem⟩, rfl⟩
  let goodB : Finset ℕ := (Finset.range (m + 1)).filter
    (fun b => |(R - 2 * (m : ℝ)) + 4 * (b : ℝ)| ≤ 4 * K)
  have hgoodB_card : (goodB.card : ℝ) ≤ 2 * K + 1 := by
    refine finset_card_le_of_diam_le goodB (by linarith) fun b₁ hb₁ b₂ hb₂ => ?_
    have h1 := (Finset.mem_filter.1 hb₁).2
    have h2 := (Finset.mem_filter.1 hb₂).2
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  have hcardA : Fintype.card {i // i ∈ A} = m := Fintype.card_coe A
  have hcardB : Fintype.card {i // i ∉ A} = L - m := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, hcardA]
  have hm_le_L : m ≤ L := by
    calc m = A.card := rfl
      _ ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_le_univ A
      _ = L := by simp
  have hpowL : (1 / 2 : ℝ) ^ L = (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ (L - m) := by
    rw [← pow_add, Nat.add_sub_of_le hm_le_L]
  have hLHS_eq : ∑ e ∈ Finset.univ.filter (fun e : Fin L → Bool =>
        |R + ∑ i : Fin L, (if c i = true then (if e i = true then (2 : ℝ) else -2) else 0)| ≤ 4 * K),
      (1 / 2 : ℝ) ^ L =
      ∑ b ∈ goodB, (Nat.choose m b : ℝ) / (2 : ℝ) ^ m := by
    simp_rw [hsum_eq, hcard_split]
    have hcond : ∀ e : Fin L → Bool,
        (|R + (4 * ((Finset.univ.filter (fun i : {i // i ∈ A} => e i.1 = true)).card : ℝ) - 2 * (m : ℝ))| ≤ 4 * K) ↔
        (Finset.univ.filter (fun i : {i // i ∈ A} => e i.1 = true)).card ∈ goodB := by
      intro e
      have hle_m : (Finset.univ.filter (fun i : {i // i ∈ A} => e i.1 = true)).card ≤ m := by
        calc _ ≤ (Finset.univ : Finset {i // i ∈ A}).card := Finset.card_le_univ _
          _ = m := hcardA
      simp only [goodB, Finset.mem_filter, Finset.mem_range]
      have hring : R + (4 * ((Finset.univ.filter (fun i : {i // i ∈ A} => e i.1 = true)).card : ℝ) - 2 * (m : ℝ)) =
          (R - 2 * (m : ℝ)) + 4 * ((Finset.univ.filter (fun i : {i // i ∈ A} => e i.1 = true)).card : ℝ) := by ring
      rw [hring]
      exact ⟨fun h => ⟨Nat.lt_succ_of_le hle_m, h⟩, fun h => h.2⟩
    simp_rw [Finset.sum_filter, hcond]
    rw [← splitEquiv.symm.sum_comp, Fintype.sum_prod_type]
    have hinner : ∀ eA : {i // i ∈ A} → Bool,
        ∑ eB : {i // i ∉ A} → Bool,
          (if (Finset.univ.filter (fun i : {i // i ∈ A} =>
            splitEquiv.symm (eA, eB) i.1 = true)).card ∈ goodB then (1 / 2 : ℝ) ^ L else 0) =
          if (Finset.univ.filter (fun i : {i // i ∈ A} => eA i = true)).card ∈ goodB
          then (1 / 2 : ℝ) ^ m else 0 := by
      intro eA
      have hsimp : ∀ eB : {i // i ∉ A} → Bool, ∀ i : {i // i ∈ A},
          splitEquiv.symm (eA, eB) i.1 = eA i := fun eB ⟨i, hi⟩ => by
        simp [splitEquiv, hi]
      simp_rw [hsimp]
      split_ifs
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, hcardB,
          nsmul_eq_mul, hpowL, Nat.cast_pow, Nat.cast_ofNat]
        have hcancel : (2 : ℝ) ^ (L - m) * (1 / 2 : ℝ) ^ (L - m) = 1 := by
          rw [← mul_pow]; norm_num
        calc
          (2 : ℝ) ^ (L - m) * ((1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ (L - m))
            = (1 / 2 : ℝ) ^ m * ((2 : ℝ) ^ (L - m) * (1 / 2 : ℝ) ^ (L - m)) := by ring
          _ = (1 / 2 : ℝ) ^ m := by rw [hcancel, mul_one]
      · simp
    calc
      ∑ eA : {i // i ∈ A} → Bool, ∑ eB : {i // i ∉ A} → Bool,
          (if (Finset.univ.filter (fun i : {i // i ∈ A} =>
            splitEquiv.symm (eA, eB) i.1 = true)).card ∈ goodB then (1 / 2 : ℝ) ^ L else 0)
        = ∑ eA : {i // i ∈ A} → Bool,
            if (Finset.univ.filter (fun i : {i // i ∈ A} => eA i = true)).card ∈ goodB
            then (1 / 2 : ℝ) ^ m else 0 := Finset.sum_congr rfl fun eA _ => hinner eA
      _ = ∑ eA ∈ Finset.univ.filter (fun eA : {i // i ∈ A} → Bool =>
            (Finset.univ.filter (fun i : {i // i ∈ A} => eA i = true)).card ∈ goodB),
            (1 / 2 : ℝ) ^ m := (Finset.sum_filter _ _).symm
      _ = ∑ b ∈ goodB, ∑ eA ∈ (Finset.univ.filter (fun eA : {i // i ∈ A} → Bool =>
            (Finset.univ.filter (fun i : {i // i ∈ A} => eA i = true)).card ∈ goodB)).filter
            (fun eA => (Finset.univ.filter (fun i : {i // i ∈ A} => eA i = true)).card = b),
            (1 / 2 : ℝ) ^ m := by
          symm
          exact Finset.sum_fiberwise_of_maps_to
            (g := fun eA : {i // i ∈ A} → Bool =>
              (Finset.univ.filter (fun i : {i // i ∈ A} => eA i = true)).card)
            (fun eA heA => (Finset.mem_filter.1 heA).2) _
      _ = ∑ b ∈ goodB, (Nat.choose m b : ℝ) / (2 : ℝ) ^ m := by
          refine Finset.sum_congr rfl fun b hb => ?_
          have hfilt : (Finset.univ.filter (fun eA : {i // i ∈ A} → Bool =>
              (Finset.univ.filter (fun i : {i // i ∈ A} => eA i = true)).card ∈ goodB)).filter
              (fun eA => (Finset.univ.filter (fun i : {i // i ∈ A} => eA i = true)).card = b) =
              Finset.univ.filter (fun eA : {i // i ∈ A} → Bool =>
              (Finset.univ.filter (fun i : {i // i ∈ A} => eA i = true)).card = b) := by
            ext eA; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => h.2, fun h => ⟨h ▸ hb, h⟩⟩
          rw [hfilt, Finset.sum_const, rademacher_card_sum, hcardA, nsmul_eq_mul, one_div_pow,
            div_eq_mul_inv]
          ring
  rw [hLHS_eq]
  calc
    ∑ b ∈ goodB, (Nat.choose m b : ℝ) / (2 : ℝ) ^ m
      ≤ ∑ _b ∈ goodB, 1 / Real.sqrt (m : ℝ) :=
        Finset.sum_le_sum fun b _ => central_binom_bound m b hm
    _ = (goodB.card : ℝ) / Real.sqrt (m : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ (2 * K + 1) / Real.sqrt (m : ℝ) :=
        div_le_div_of_nonneg_right hgoodB_card (Real.sqrt_nonneg _)

theorem lattice_anticonc {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ}
    (hμ0 : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω : Ω, μ ω = 1)
    (D : Ω → ℝ)
    (hD_vals : ∀ ω, D ω ∈ ({-(1 / 2 : ℝ), -(1 / 4 : ℝ), 0, (1 / 4 : ℝ), (1 / 2 : ℝ)} : Set ℝ))
    {q : ℝ} (hq0 : 0 < q) (hqhalf : q < 1 / 2)
    (hpos : q ≤ ∑ ω ∈ Finset.univ.filter (fun ω => D ω = 1 / 2), μ ω)
    (hneg : q ≤ ∑ ω ∈ Finset.univ.filter (fun ω => D ω = -(1 / 2)), μ ω)
    (L : ℕ) (a K : ℝ) (hK : 0 ≤ K) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin L → Ω => |a + ∑ i : Fin L, D (x i)| ≤ K),
      prodPMF μ L x ≤
      (2 * K + 1) / Real.sqrt (q * (L : ℝ)) + Real.exp (-2 * q ^ 2 * (L : ℝ)) := by
  by_cases hqL : q * (L : ℝ) < 1
  · have hsum_le1 :
        ∑ x ∈ Finset.univ.filter (fun x : Fin L → Ω => |a + ∑ i : Fin L, D (x i)| ≤ K),
          prodPMF μ L x ≤ 1 := by
      calc _ ≤ ∑ x : Fin L → Ω, prodPMF μ L x :=
            Finset.sum_le_univ_sum_of_nonneg (fun x => prodPMF_nonneg hμ0 L x)
        _ = 1 := sum_prodPMF_eq_one hμ1 L
    by_cases hL0 : L = 0
    · subst hL0
      simp only [Nat.cast_zero, mul_zero, Real.sqrt_zero, div_zero, zero_add, Real.exp_zero]
      exact hsum_le1
    · have hqL_pos : 0 < q * (L : ℝ) := mul_pos hq0 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hL0))
      have hsqrt_le : Real.sqrt (q * (L : ℝ)) ≤ 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (le_of_lt hqL)
      have hdiv_ge : 1 ≤ (2 * K + 1) / Real.sqrt (q * (L : ℝ)) := by
        rw [le_div_iff₀ (Real.sqrt_pos.2 hqL_pos)]
        linarith
      linarith [Real.exp_pos (-2 * q ^ 2 * (L : ℝ))]
  push_neg at hqL
  have hL_pos : 1 ≤ L := by
    by_contra h0
    have hL0 : L = 0 := by omega
    subst hL0
    norm_num at hqL
  -- Map D : Ω → ℝ into Fin 5 representing {-2, -1, 0, 1, 2} (namely 4 * D).
  let codeOfD : Ω → Fin 5 := fun ω =>
    if D ω = -(1 / 2) then 0
    else if D ω = -(1 / 4) then 1
    else if D ω = 0 then 2
    else if D ω = 1 / 4 then 3
    else 4
  let valOfCode : Fin 5 → ℝ := fun k => (k.1 : ℝ) - 2
  have hD_cases : ∀ ω : Ω, D ω = -(1 / 2) ∨ D ω = -(1 / 4) ∨ D ω = 0 ∨ D ω = 1 / 4 ∨ D ω = 1 / 2 := by
    intro ω
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hD_vals ω
  have hcode_val : ∀ ω : Ω, valOfCode (codeOfD ω) = 4 * D ω := by
    intro ω
    rcases hD_cases ω with h | h | h | h | h <;>
      simp [codeOfD, valOfCode, h] <;> norm_num
  let pCode : Fin 5 → ℝ := fun k => ∑ ω ∈ Finset.univ.filter (fun ω => codeOfD ω = k), μ ω
  have hpCode_nonneg : ∀ k : Fin 5, 0 ≤ pCode k := fun k =>
    Finset.sum_nonneg fun ω _ => hμ0 ω
  have hpCode_sum : ∑ k : Fin 5, pCode k = 1 := by
    unfold pCode
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) μ]
    exact hμ1
  have hp4 : q ≤ pCode 4 := by
    have hfilt : Finset.univ.filter (fun ω => codeOfD ω = 4) =
        Finset.univ.filter (fun ω => D ω = 1 / 2) := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hD_cases ω with h | h | h | h | h <;> simp [codeOfD, h] <;> norm_num; decide
    simpa [pCode, hfilt] using hpos
  have hp0 : q ≤ pCode 0 := by
    have hfilt : Finset.univ.filter (fun ω => codeOfD ω = 0) =
        Finset.univ.filter (fun ω => D ω = -(1 / 2)) := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hD_cases ω with h | h | h | h | h <;> simp [codeOfD, h] <;> norm_num <;> decide
    simpa [pCode, hfilt] using hneg
  -- Residual distribution nuRes on Fin 5.
  have h1m2q : 0 < 1 - 2 * q := by linarith
  let nuRes : Fin 5 → ℝ := fun k =>
    if k = 4 then (pCode 4 - q) / (1 - 2 * q)
    else if k = 0 then (pCode 0 - q) / (1 - 2 * q)
    else pCode k / (1 - 2 * q)
  have hnuRes_nonneg : ∀ k : Fin 5, 0 ≤ nuRes k := by
    intro k
    fin_cases k <;> simp only [nuRes, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte]
    · exact div_nonneg (by linarith) (le_of_lt h1m2q)
    · exact div_nonneg (hpCode_nonneg 1) (le_of_lt h1m2q)
    · exact div_nonneg (hpCode_nonneg 2) (le_of_lt h1m2q)
    · exact div_nonneg (hpCode_nonneg 3) (le_of_lt h1m2q)
    · exact div_nonneg (by linarith) (le_of_lt h1m2q)
  have hnuRes_sum : ∑ k : Fin 5, nuRes k = 1 := by
    have h5 : pCode 0 + pCode 1 + pCode 2 + pCode 3 + pCode 4 = 1 := by
      simpa [Fin.sum_univ_five] using hpCode_sum
    rw [Fin.sum_univ_five]
    simp only [nuRes, Fin.reduceEq, ↓reduceIte]
    rw [← add_div, ← add_div, ← add_div, ← add_div]
    rw [div_eq_one_iff_eq (ne_of_gt h1m2q)]
    linarith
  -- Coupled triple space (C, eps, yTilde) : Bool × Bool × Fin 5.
  let bern : Bool → ℝ := fun c => if c = true then 2 * q else 1 - 2 * q
  have hbern_nonneg : ∀ c : Bool, 0 ≤ bern c := fun c => by cases c <;> simp [bern] <;> linarith
  have hbern_sum : ∑ c : Bool, bern c = 1 := by simp [bern]
  let nuTriple : Bool × Bool × Fin 5 → ℝ := fun t => bern t.1 * (1 / 2 : ℝ) * nuRes t.2.2
  let codeOfTriple : Bool × Bool × Fin 5 → Fin 5 := fun t =>
    if t.1 = true then (if t.2.1 = true then 4 else 0) else t.2.2
  have hmatch : ∀ k : Fin 5,
      ∑ t ∈ Finset.univ.filter (fun t : Bool × Bool × Fin 5 => codeOfTriple t = k), nuTriple t =
        pCode k := by
    intro k
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Fintype.sum_bool]
    have htrue : ∑ e : Bool, ∑ y : Fin 5,
        (if codeOfTriple (true, e, y) = k then nuTriple (true, e, y) else 0) =
        q * (if (4 : Fin 5) = k then 1 else 0) + q * (if (0 : Fin 5) = k then 1 else 0) := by
      have hfac : ∀ e : Bool,
          ∑ y : Fin 5, (if codeOfTriple (true, e, y) = k then nuTriple (true, e, y) else 0) =
            (if (if e = true then (4 : Fin 5) else 0) = k then q else 0) := by
        intro e
        simp only [codeOfTriple, nuTriple, bern, ↓reduceIte]
        by_cases hek : (if e = true then (4 : Fin 5) else 0) = k
        · simp only [hek, ↓reduceIte]
          rw [← Finset.mul_sum, hnuRes_sum]
          ring
        · simp [hek]
      simp_rw [hfac, Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      split_ifs <;> ring
    have hfalse : ∑ e : Bool, ∑ y : Fin 5,
        (if codeOfTriple (false, e, y) = k then nuTriple (false, e, y) else 0) =
        (1 - 2 * q) * nuRes k := by
      have hfac : ∀ e : Bool,
          ∑ y : Fin 5, (if codeOfTriple (false, e, y) = k then nuTriple (false, e, y) else 0) =
            (1 - 2 * q) * (1 / 2 : ℝ) * nuRes k := by
        intro e
        simp only [codeOfTriple, nuTriple, bern, Bool.false_eq_true, ↓reduceIte, Finset.sum_ite_eq',
          Finset.mem_univ]
      simp_rw [hfac, Fintype.sum_bool]
      ring
    rw [htrue, hfalse]
    by_cases hk4 : k = 4
    · subst hk4
      simp only [nuRes, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, add_zero]
      rw [mul_div_cancel₀ _ (ne_of_gt h1m2q)]
      ring
    · by_cases hk0 : k = 0
      · subst hk0
        simp only [nuRes, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, zero_add]
        rw [mul_div_cancel₀ _ (ne_of_gt h1m2q)]
        ring
      · have h4ne : (4 : Fin 5) ≠ k := Ne.symm hk4
        have h0ne : (0 : Fin 5) ≠ k := Ne.symm hk0
        simp only [nuRes, hk4, hk0, h4ne, h0ne, ↓reduceIte, mul_zero, add_zero, zero_add]
        exact mul_div_cancel₀ _ (ne_of_gt h1m2q)
  -- Transfer the event from Fin L → Ω to Fin L → Fin 5, then to Fin L → Triple.
  let Q : (Fin L → Fin 5) → Prop := fun y => |4 * a + ∑ i : Fin L, valOfCode (y i)| ≤ 4 * K
  have hQ_equiv : ∀ x : Fin L → Ω,
      (|a + ∑ i : Fin L, D (x i)| ≤ K) ↔ Q (fun i => codeOfD (x i)) := by
    intro x
    simp only [Q, hcode_val]
    have h1 : 4 * a + ∑ i : Fin L, 4 * D (x i) = 4 * (a + ∑ i : Fin L, D (x i)) := by
      rw [← Finset.mul_sum]; ring
    rw [h1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    constructor <;> intro h <;> linarith
  have hstep1 :
      ∑ x ∈ Finset.univ.filter (fun x : Fin L → Ω => |a + ∑ i : Fin L, D (x i)| ≤ K),
        prodPMF μ L x =
      ∑ t ∈ Finset.univ.filter (fun t : Fin L → Bool × Bool × Fin 5 =>
          Q (fun i => codeOfTriple (t i))), prodPMF nuTriple L t := by
    have hfilt1 : Finset.univ.filter (fun x : Fin L → Ω => |a + ∑ i : Fin L, D (x i)| ≤ K) =
        Finset.univ.filter (fun x : Fin L → Ω => Q (fun i => codeOfD (x i))) := by
      ext x; simp [hQ_equiv]
    rw [hfilt1, prodPMF_pushforward μ codeOfD L Q]
    rw [prodPMF_pushforward nuTriple codeOfTriple L Q]
    congr 1
    funext y
    unfold prodPMF
    exact Finset.prod_congr rfl fun i _ => (hmatch (y i)).symm
  rw [hstep1]
  -- Split Fin L → Bool × Bool × Fin 5 into (c, yTilde, e).
  let tripleEquiv : (Fin L → Bool × Bool × Fin 5) ≃
      ((Fin L → Bool) × (Fin L → Fin 5)) × (Fin L → Bool) :=
    { toFun := fun t => ((fun i => (t i).1, fun i => (t i).2.2), fun i => (t i).2.1)
      invFun := fun p i => (p.1.1 i, p.2 i, p.1.2 i)
      left_inv := fun t => funext fun i => rfl
      right_inv := fun p => rfl }
  have hprod_split : ∀ (c : Fin L → Bool) (yT : Fin L → Fin 5) (e : Fin L → Bool),
      prodPMF nuTriple L (tripleEquiv.symm ((c, yT), e)) =
        prodPMF bern L c * prodPMF nuRes L yT * (1 / 2 : ℝ) ^ L := by
    intro c yT e
    unfold prodPMF
    simp only [tripleEquiv, Equiv.coe_fn_symm_mk, nuTriple]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    ring
  have hQ_split : ∀ (c : Fin L → Bool) (yT : Fin L → Fin 5) (e : Fin L → Bool),
      Q (fun i => codeOfTriple (tripleEquiv.symm ((c, yT), e) i)) ↔
        |(4 * a + ∑ i : Fin L, (if c i = true then 0 else valOfCode (yT i))) +
          ∑ i : Fin L, (if c i = true then (if e i = true then (2 : ℝ) else -2) else 0)| ≤ 4 * K := by
    intro c yT e
    simp only [Q, tripleEquiv, Equiv.coe_fn_symm_mk]
    have hsum : ∑ i : Fin L, valOfCode (codeOfTriple (c i, e i, yT i)) =
        (∑ i : Fin L, if c i = true then 0 else valOfCode (yT i)) +
        (∑ i : Fin L, if c i = true then (if e i = true then (2 : ℝ) else -2) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases hc : c i
      · simp [codeOfTriple]
      · cases he : e i
        · simp [codeOfTriple, valOfCode]
        · simp [codeOfTriple, valOfCode]; norm_num
    rw [hsum, add_assoc]
  rw [Finset.sum_filter, ← tripleEquiv.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [hprod_split, hQ_split]
  have hinner_bound : ∀ (c : Fin L → Bool) (yT : Fin L → Fin 5),
      ∑ e : Fin L → Bool,
        (if |(4 * a + ∑ i : Fin L, (if c i = true then 0 else valOfCode (yT i))) +
            ∑ i : Fin L, (if c i = true then (if e i = true then (2 : ℝ) else -2) else 0)| ≤ 4 * K
         then prodPMF bern L c * prodPMF nuRes L yT * (1 / 2 : ℝ) ^ L else 0) ≤
        prodPMF bern L c * prodPMF nuRes L yT *
          (if q * (L : ℝ) ≤ ((Finset.univ.filter (fun i : Fin L => c i = true)).card : ℝ)
           then (2 * K + 1) / Real.sqrt (q * (L : ℝ)) else 1) := by
    intro c yT
    have hfactor : ∀ e : Fin L → Bool,
        (if |(4 * a + ∑ i : Fin L, (if c i = true then 0 else valOfCode (yT i))) +
            ∑ i : Fin L, (if c i = true then (if e i = true then (2 : ℝ) else -2) else 0)| ≤ 4 * K
         then prodPMF bern L c * prodPMF nuRes L yT * (1 / 2 : ℝ) ^ L else 0) =
        (prodPMF bern L c * prodPMF nuRes L yT) *
          (if |(4 * a + ∑ i : Fin L, (if c i = true then 0 else valOfCode (yT i))) +
              ∑ i : Fin L, (if c i = true then (if e i = true then (2 : ℝ) else -2) else 0)| ≤ 4 * K
           then (1 / 2 : ℝ) ^ L else 0) := fun e => by split_ifs <;> ring
    simp_rw [hfactor]
    rw [← Finset.mul_sum, ← Finset.sum_filter]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (prodPMF_nonneg hbern_nonneg L c)
      (prodPMF_nonneg hnuRes_nonneg L yT))
    by_cases hm_ge : q * (L : ℝ) ≤ ((Finset.univ.filter (fun i : Fin L => c i = true)).card : ℝ)
    · rw [if_pos hm_ge]
      have hm1 : 1 ≤ (Finset.univ.filter (fun i : Fin L => c i = true)).card := by
        have h1 : (1 : ℝ) ≤ ((Finset.univ.filter (fun i : Fin L => c i = true)).card : ℝ) :=
          hqL.trans hm_ge
        exact_mod_cast h1
      have hrad := rademacher_anticonc c
        (4 * a + ∑ i : Fin L, (if c i = true then 0 else valOfCode (yT i))) K hK hm1
      refine hrad.trans ?_
      exact div_le_div_of_nonneg_left (by linarith) (Real.sqrt_pos.2 (by linarith))
        (Real.sqrt_le_sqrt hm_ge)
    · rw [if_neg hm_ge]
      calc
        ∑ e ∈ Finset.univ.filter _, (1 / 2 : ℝ) ^ L
          ≤ ∑ _e : Fin L → Bool, (1 / 2 : ℝ) ^ L :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => by positivity)
        _ = 1 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
            norm_num
  have houter_le :
      ∑ c : Fin L → Bool, ∑ yT : Fin L → Fin 5,
        prodPMF bern L c * prodPMF nuRes L yT *
          (if q * (L : ℝ) ≤ ((Finset.univ.filter (fun i : Fin L => c i = true)).card : ℝ)
           then (2 * K + 1) / Real.sqrt (q * (L : ℝ)) else 1) ≤
      (2 * K + 1) / Real.sqrt (q * (L : ℝ)) + Real.exp (-2 * q ^ 2 * (L : ℝ)) := by
    have hyT_sum : ∀ c : Fin L → Bool,
        ∑ yT : Fin L → Fin 5, prodPMF bern L c * prodPMF nuRes L yT *
          (if q * (L : ℝ) ≤ ((Finset.univ.filter (fun i : Fin L => c i = true)).card : ℝ)
           then (2 * K + 1) / Real.sqrt (q * (L : ℝ)) else 1) =
        prodPMF bern L c *
          (if q * (L : ℝ) ≤ ((Finset.univ.filter (fun i : Fin L => c i = true)).card : ℝ)
           then (2 * K + 1) / Real.sqrt (q * (L : ℝ)) else 1) := by
      intro c
      let valC : ℝ := if q * (L : ℝ) ≤ ((Finset.univ.filter (fun i : Fin L => c i = true)).card : ℝ)
        then (2 * K + 1) / Real.sqrt (q * (L : ℝ)) else 1
      change ∑ yT : Fin L → Fin 5, prodPMF bern L c * prodPMF nuRes L yT * valC =
        prodPMF bern L c * valC
      calc
        ∑ yT : Fin L → Fin 5, prodPMF bern L c * prodPMF nuRes L yT * valC
          = (prodPMF bern L c * valC) * ∑ yT : Fin L → Fin 5, prodPMF nuRes L yT := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun yT _ => by ring
        _ = prodPMF bern L c * valC := by rw [sum_prodPMF_eq_one hnuRes_sum L, mul_one]
    simp_rw [hyT_sum]
    have hsplit_c : ∀ c : Fin L → Bool,
        prodPMF bern L c *
          (if q * (L : ℝ) ≤ ((Finset.univ.filter (fun i : Fin L => c i = true)).card : ℝ)
           then (2 * K + 1) / Real.sqrt (q * (L : ℝ)) else 1) ≤
        prodPMF bern L c * ((2 * K + 1) / Real.sqrt (q * (L : ℝ))) +
          (if ((Finset.univ.filter (fun i : Fin L => c i = true)).card : ℝ) < q * (L : ℝ)
           then prodPMF bern L c else 0) := by
      intro c
      have hnn := prodPMF_nonneg hbern_nonneg L c
      have hrad_nn : 0 ≤ (2 * K + 1) / Real.sqrt (q * (L : ℝ)) := by positivity
      by_cases hge : q * (L : ℝ) ≤ ((Finset.univ.filter (fun i : Fin L => c i = true)).card : ℝ)
      · have hnotlt : ¬ (((Finset.univ.filter (fun i : Fin L => c i = true)).card : ℝ) < q * (L : ℝ)) :=
          not_lt_of_ge hge
        simp [hge, hnotlt]
      · have hlt : ((Finset.univ.filter (fun i : Fin L => c i = true)).card : ℝ) < q * (L : ℝ) :=
          lt_of_not_ge hge
        simp only [hge, hlt, ↓reduceIte, mul_one]
        nlinarith
    have hhoeff :
        ∑ c ∈ Finset.univ.filter (fun c : Fin L → Bool =>
            ((Finset.univ.filter (fun i : Fin L => c i = true)).card : ℝ) < q * (L : ℝ)),
          prodPMF bern L c ≤ Real.exp (-2 * q ^ 2 * (L : ℝ)) := by
      let V : Bool → ℝ := fun b => if b = true then 1 else 0
      have hV_Icc : ∀ b : Bool, V b ∈ Set.Icc (0 : ℝ) 1 := fun b => by
        cases b <;> simp [V]
      have hV_mean : ∑ b : Bool, bern b * V b = 2 * q := by
        simp [bern, V]
      have hV_sum : ∀ c : Fin L → Bool,
          ∑ i : Fin L, V (c i) = ((Finset.univ.filter (fun i : Fin L => c i = true)).card : ℝ) := by
        intro c
        simp [V, Finset.sum_boole]
      have hfilt_eq : Finset.univ.filter (fun c : Fin L → Bool =>
            ((Finset.univ.filter (fun i : Fin L => c i = true)).card : ℝ) < q * (L : ℝ)) =
          Finset.univ.filter (fun c : Fin L → Bool =>
            ∑ i : Fin L, V (c i) < (L : ℝ) * (2 * q) - q * (L : ℝ)) := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hV_sum]
        have heq : (L : ℝ) * (2 * q) - q * (L : ℝ) = q * (L : ℝ) := by ring
        rw [heq]
      rw [hfilt_eq]
      have hh := hoeffding_fin_prod_lt_of_mean_ge hbern_nonneg hbern_sum hL_pos V hV_Icc
        (by norm_num) (le_of_eq hV_mean.symm) (by positivity : 0 ≤ q * (L : ℝ))
      refine hh.trans (le_of_eq (congrArg Real.exp ?_))
      have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      field_simp [hLne]
    calc
      ∑ c : Fin L → Bool, prodPMF bern L c * _
        ≤ ∑ c : Fin L → Bool,
            (prodPMF bern L c * ((2 * K + 1) / Real.sqrt (q * (L : ℝ))) +
              (if ((Finset.univ.filter (fun i : Fin L => c i = true)).card : ℝ) < q * (L : ℝ)
               then prodPMF bern L c else 0)) :=
          Finset.sum_le_sum fun c _ => hsplit_c c
      _ = (∑ c : Fin L → Bool, prodPMF bern L c) * ((2 * K + 1) / Real.sqrt (q * (L : ℝ))) +
          ∑ c ∈ Finset.univ.filter (fun c : Fin L → Bool =>
              ((Finset.univ.filter (fun i : Fin L => c i = true)).card : ℝ) < q * (L : ℝ)),
            prodPMF bern L c := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_filter]
      _ = (2 * K + 1) / Real.sqrt (q * (L : ℝ)) +
          ∑ c ∈ Finset.univ.filter (fun c : Fin L → Bool =>
              ((Finset.univ.filter (fun i : Fin L => c i = true)).card : ℝ) < q * (L : ℝ)),
            prodPMF bern L c := by
          rw [sum_prodPMF_eq_one hbern_sum L, one_mul]
      _ ≤ (2 * K + 1) / Real.sqrt (q * (L : ℝ)) + Real.exp (-2 * q ^ 2 * (L : ℝ)) :=
          add_le_add_left hhoeff _
  calc
    ∑ c : Fin L → Bool, ∑ yT : Fin L → Fin 5, ∑ e : Fin L → Bool, _
      ≤ ∑ c : Fin L → Bool, ∑ yT : Fin L → Fin 5,
          prodPMF bern L c * prodPMF nuRes L yT *
            (if q * (L : ℝ) ≤ ((Finset.univ.filter (fun i : Fin L => c i = true)).card : ℝ)
             then (2 * K + 1) / Real.sqrt (q * (L : ℝ)) else 1) :=
        Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun yT _ => hinner_bound c yT
    _ ≤ (2 * K + 1) / Real.sqrt (q * (L : ℝ)) + Real.exp (-2 * q ^ 2 * (L : ℝ)) := houter_le

end PeerPrediction586
end FrontierRL

namespace FrontierRL
namespace PeerPrediction586

open Finset Function MeasureTheory Preorder ProbabilityTheory
open scoped ENNReal BigOperators

-- ============================================================================
-- Section 12: Block Observations and Product Block Law
-- ============================================================================

abbrev BlockObs := Map3 × (Fin 5 → Sig × Sig)

def blockPMF (P : CovSignLaw) (p : Map3 → ℝ) (ξ : BlockObs) : ℝ :=
  p ξ.1 * ∏ a : Fin 5, P.prob (ξ.2 a)

lemma blockPMF_nonneg (P : CovSignLaw) {p : Map3 → ℝ} (hp : ∀ f, 0 ≤ p f) (ξ : BlockObs) :
    0 ≤ blockPMF P p ξ :=
  mul_nonneg (hp ξ.1) (Finset.prod_nonneg fun a _ => le_of_lt (P.pos (ξ.2 a)))

lemma sum_blockPMF_eq_one (P : CovSignLaw) {p : Map3 → ℝ} (hp1 : ∑ f : Map3, p f = 1) :
    ∑ ξ : BlockObs, blockPMF P p ξ = 1 := by
  unfold blockPMF
  rw [Fintype.sum_prod_type]
  have h5 : ∑ s : Fin 5 → Sig × Sig, ∏ a : Fin 5, P.prob (s a) = 1 := by
    rw [← Fintype.prod_sum]
    simp [P.sum_one]
  calc
    ∑ f : Map3, ∑ s : Fin 5 → Sig × Sig, p f * ∏ a : Fin 5, P.prob (s a)
      = ∑ f : Map3, p f * ∑ s : Fin 5 → Sig × Sig, ∏ a : Fin 5, P.prob (s a) :=
        Finset.sum_congr rfl fun f _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ f : Map3, p f := by simp [h5]
    _ = 1 := hp1

def obsZ (r : Rater) (ξ : BlockObs) : ℝ :=
  match r with
  | .r1 => surjInd (ξ.2 0).1 (ξ.2 1).1 (ξ.2 2).1
  | .r2 => surjInd (ξ.2 0).2 (ξ.2 1).2 (ξ.2 2).2

def obsCA (r : Rater) (f : Map3) (ξ : BlockObs) : ℝ :=
  match r with
  | .r1 =>
    (if f (ξ.2 3).1 = ξ.1 (ξ.2 3).2 then (1 : ℝ) else 0) -
    (if f (ξ.2 4).1 = ξ.1 (ξ.2 3).2 then (1 : ℝ) else 0)
  | .r2 =>
    (if f (ξ.2 3).2 = ξ.1 (ξ.2 3).1 then (1 : ℝ) else 0) -
    (if f (ξ.2 4).2 = ξ.1 (ξ.2 3).1 then (1 : ℝ) else 0)

noncomputable def obsW (r : Rater) (f : Map3) (ξ : BlockObs) : ℝ :=
  if Function.Bijective f then
    (1 / 2 : ℝ) * obsZ r ξ * (1 + (1 / 2 : ℝ) * obsCA r f ξ)
  else 0

lemma obsZ_values (r : Rater) (ξ : BlockObs) : obsZ r ξ = 0 ∨ obsZ r ξ = 1 := by
  cases r <;> unfold obsZ surjInd <;> split_ifs <;> simp

lemma obsZ_mem_Icc (r : Rater) (ξ : BlockObs) : obsZ r ξ ∈ Set.Icc (0 : ℝ) 1 := by
  rcases obsZ_values r ξ with h | h <;> rw [h] <;> constructor <;> norm_num

lemma obsCA_values (r : Rater) (f : Map3) (ξ : BlockObs) :
    obsCA r f ξ = -1 ∨ obsCA r f ξ = 0 ∨ obsCA r f ξ = 1 := by
  cases r <;> unfold obsCA <;> split_ifs <;> norm_num

lemma obsW_mem_Icc (r : Rater) (f : Map3) (ξ : BlockObs) :
    obsW r f ξ ∈ Set.Icc (0 : ℝ) (3 / 4) := by
  unfold obsW
  split_ifs
  · rcases obsZ_values r ξ with hZ | hZ <;>
    rcases obsCA_values r f ξ with hC | hC | hC <;>
    rw [hZ, hC] <;> constructor <;> norm_num
  · constructor <;> norm_num

lemma obsW_eq_zero_of_not_bij (r : Rater) {f : Map3} (hf : ¬ Function.Bijective f)
    (ξ : BlockObs) : obsW r f ξ = 0 := by
  unfold obsW
  rw [if_neg hf]

lemma obsW_sub_nonbij_ge (r : Rater) {π f : Map3} (hπ : Function.Bijective π)
    (hf : ¬ Function.Bijective f) (ξ : BlockObs) :
    (1 / 4 : ℝ) * obsZ r ξ ≤ obsW r π ξ - obsW r f ξ := by
  rw [obsW_eq_zero_of_not_bij r hf ξ, sub_zero]
  unfold obsW
  rw [if_pos hπ]
  rcases obsZ_values r ξ with hZ | hZ <;>
  rcases obsCA_values r π ξ with hC | hC | hC <;>
  rw [hZ, hC] <;> norm_num

lemma obsW_sub_bij_eq (r : Rater) {π f : Map3} (hπ : Function.Bijective π)
    (hf : Function.Bijective f) (ξ : BlockObs) :
    obsW r π ξ - obsW r f ξ = (1 / 4 : ℝ) * obsZ r ξ * (obsCA r π ξ - obsCA r f ξ) := by
  unfold obsW
  rw [if_pos hπ, if_pos hf]
  ring

lemma obsW_sub_bij_values (r : Rater) {π f : Map3} (hπ : Function.Bijective π)
    (hf : Function.Bijective f) (ξ : BlockObs) :
    obsW r π ξ - obsW r f ξ ∈
      ({-(1 / 2 : ℝ), -(1 / 4 : ℝ), 0, (1 / 4 : ℝ), (1 / 2 : ℝ)} : Set ℝ) := by
  rw [obsW_sub_bij_eq r hπ hf ξ]
  rcases obsZ_values r ξ with hZ | hZ <;>
  rcases obsCA_values r π ξ with hC1 | hC1 | hC1 <;>
  rcases obsCA_values r f ξ with hC2 | hC2 | hC2 <;>
  rw [hZ, hC1, hC2] <;> norm_num

lemma obsW_sub_mem_diffIcc (r : Rater) {π : Map3} (hπ : Function.Bijective π)
    (f : Map3) (ξ : BlockObs) :
    obsW r π ξ - obsW r f ξ ∈ Set.Icc (diffLo f) (diffHi f) := by
  by_cases hf : Function.Bijective f
  · simp only [diffLo, diffHi, hf, ↓reduceIte]
    rcases obsW_sub_bij_values r hπ hf ξ with hv | hv | hv | hv | hv <;>
      rw [hv] <;> constructor <;> norm_num
  · simp only [diffLo, diffHi, hf, ↓reduceIte]
    rw [obsW_eq_zero_of_not_bij r hf ξ, sub_zero]
    exact obsW_mem_Icc r π ξ

-- Extracting BlockObs from a Prefix.

def extractBlockObs (r : Rater) {t : ℕ} (h : Prefix t) (m : ℕ)
    (hm1 : 1 ≤ m) (hmt : 5 * m ≤ t) : BlockObs :=
  (match r with
   | .r1 => prefG h (5 * m - 1) (by omega) (by omega)
   | .r2 => prefF h (5 * m - 1) (by omega) (by omega),
   fun a : Fin 5 => (prefStep h (5 * m - 4 + a.1) (by omega) (by omega)).1)

lemma obsZ_extractBlockObs (r : Rater) {t : ℕ} (h : Prefix t) (m : ℕ)
    (hm1 : 1 ≤ m) (hmt : 5 * m ≤ t) :
    obsZ r (extractBlockObs r h m hm1 hmt) = ZR r h m hm1 hmt := by
  have hs0 : prefStep h (5 * m - 4 + (0 : Fin 5).1) (by omega) (by omega) =
      prefStep h (5 * m - 4) (by omega) (by omega) := by congr 1
  have hs1 : prefStep h (5 * m - 4 + (1 : Fin 5).1) (by omega) (by omega) =
      prefStep h (5 * m - 3) (by omega) (by omega) := by congr 1; omega
  have hs2 : prefStep h (5 * m - 4 + (2 : Fin 5).1) (by omega) (by omega) =
      prefStep h (5 * m - 2) (by omega) (by omega) := by congr 1; omega
  cases r
  · unfold obsZ extractBlockObs ZR Z1 prefX
    simp only [hs0, hs1, hs2]
  · unfold obsZ extractBlockObs ZR Z2 prefY
    simp only [hs0, hs1, hs2]

lemma obsCA_extractBlockObs (r : Rater) {t : ℕ} (h : Prefix t) (m : ℕ)
    (hm1 : 1 ≤ m) (hmt : 5 * m ≤ t) (f : Map3) :
    obsCA r f (extractBlockObs r h m hm1 hmt) = CAR r h m hm1 hmt f := by
  cases r
  · unfold obsCA extractBlockObs CAR CA1 prefX prefRep2 prefG prefY
    have h3 : 5 * m - 4 + 3 = 5 * m - 1 := by omega
    have h4 : 5 * m - 4 + 4 = 5 * m := by omega
    have hs3 : prefStep h (5 * m - 4 + (3 : Fin 5).1) (by omega) (by omega) =
        prefStep h (5 * m - 1) (by omega) (by omega) := by congr 1
    have hs4 : prefStep h (5 * m - 4 + (4 : Fin 5).1) (by omega) (by omega) =
        prefStep h (5 * m) (by omega) hmt := by congr 1
    simp only [hs3, hs4]
  · unfold obsCA extractBlockObs CAR CA2 prefY prefRep1 prefF prefX
    have h3 : 5 * m - 4 + 3 = 5 * m - 1 := by omega
    have h4 : 5 * m - 4 + 4 = 5 * m := by omega
    have hs3 : prefStep h (5 * m - 4 + (3 : Fin 5).1) (by omega) (by omega) =
        prefStep h (5 * m - 1) (by omega) (by omega) := by congr 1
    have hs4 : prefStep h (5 * m - 4 + (4 : Fin 5).1) (by omega) (by omega) =
        prefStep h (5 * m) (by omega) hmt := by congr 1
    simp only [hs3, hs4]

lemma obsW_extractBlockObs (r : Rater) {t : ℕ} (h : Prefix t) (m : ℕ)
    (hm1 : 1 ≤ m) (hmt : 5 * m ≤ t) (f : Map3) :
    obsW r f (extractBlockObs r h m hm1 hmt) = WR r h m hm1 hmt f := by
  unfold obsW WR
  rw [obsZ_extractBlockObs, obsCA_extractBlockObs]

lemma extractBlockObs_frestrictLe₂ (r : Rater) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (h : Prefix t₂)
    (m : ℕ) (hm1 : 1 ≤ m) (hm1' : 5 * m ≤ t₁) :
    extractBlockObs r (frestrictLe₂ hle h) m hm1 hm1' =
      extractBlockObs r h m hm1 (hm1'.trans hle) := by
  cases r
  · apply Prod.ext
    · exact congrArg (fun s => s.2.2) (prefStep_frestrictLe₂ hle h (5 * m - 1) (by omega) (by omega))
    · funext a
      exact congrArg Prod.fst (prefStep_frestrictLe₂ hle h (5 * m - 4 + a.1) (by omega) (by omega))
  · apply Prod.ext
    · exact congrArg (fun s => s.2.1) (prefStep_frestrictLe₂ hle h (5 * m - 1) (by omega) (by omega))
    · funext a
      exact congrArg Prod.fst (prefStep_frestrictLe₂ hle h (5 * m - 4 + a.1) (by omega) (by omega))

-- Frozen Hedge distribution at start of epoch e.

noncomputable def frozenDist (e : ℕ) (α : Prefix (5 * epochStart e)) : Map3 → ℝ :=
  hedgeProb (cumScoreR peerMech (frozenRater e) (5 * epochStart e) α)

lemma frozenDist_pos (e : ℕ) (α : Prefix (5 * epochStart e)) (f : Map3) :
    0 < frozenDist e α f :=
  hedgeProb_pos _ f

lemma frozenDist_nonneg (e : ℕ) (α : Prefix (5 * epochStart e)) (f : Map3) :
    0 ≤ frozenDist e α f :=
  hedgeProb_nonneg _ f

lemma sum_frozenDist (e : ℕ) (α : Prefix (5 * epochStart e)) :
    ∑ f : Map3, frozenDist e α f = 1 :=
  sum_hedgeProb _

-- ============================================================================
-- Section 13: Lemma 3(2) — Finite-Atom Conditional I.I.D. Factorization
-- ============================================================================

private lemma sum_stepMass_fst {k : ℕ} (M : Mechanism k) (P : CovSignLaw) (n : ℕ)
    (h : Prefix n) (g : Sig × Sig → ℝ) :
    ∑ step : RoundSpace (n + 1), stepMass M P n h step * g step.1 =
      ∑ xy : Sig × Sig, P.prob xy * g xy := by
  change ∑ step : (Sig × Sig) × (Map3 × Map3),
    (P.prob step.1 * hedgeProb (cumScore1 M n h) step.2.1 *
      hedgeProb (cumScore2 M n h) step.2.2) * g step.1 = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun xy _ => ?_
  rw [Fintype.sum_prod_type]
  calc
    ∑ f : Map3, ∑ g2 : Map3,
        P.prob xy * hedgeProb (cumScore1 M n h) f * hedgeProb (cumScore2 M n h) g2 * g xy
      = ∑ f : Map3, (P.prob xy * hedgeProb (cumScore1 M n h) f * g xy) *
          ∑ g2 : Map3, hedgeProb (cumScore2 M n h) g2 := by
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g2 _ => by ring
    _ = ∑ f : Map3, P.prob xy * hedgeProb (cumScore1 M n h) f * g xy := by
        simp [sum_hedgeProb]
    _ = (P.prob xy * g xy) * ∑ f : Map3, hedgeProb (cumScore1 M n h) f := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => by ring
    _ = P.prob xy * g xy := by rw [sum_hedgeProb, mul_one]

private lemma sum_stepMass_fst_other {k : ℕ} (M : Mechanism k) (P : CovSignLaw) (n : ℕ)
    (h : Prefix n) (r : Rater) (g : Sig × Sig → Map3 → ℝ) :
    ∑ step : RoundSpace (n + 1), stepMass M P n h step *
      g step.1 (match r with | .r1 => step.2.2 | .r2 => step.2.1) =
      ∑ xy : Sig × Sig, ∑ H : Map3,
        P.prob xy * hedgeProb (cumScoreR M r.other n h) H * g xy H := by
  cases r
  · change ∑ step : (Sig × Sig) × (Map3 × Map3),
      (P.prob step.1 * hedgeProb (cumScore1 M n h) step.2.1 *
        hedgeProb (cumScore2 M n h) step.2.2) * g step.1 step.2.2 =
      ∑ xy : Sig × Sig, ∑ H : Map3, P.prob xy * hedgeProb (cumScore2 M n h) H * g xy H
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun xy _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun H _ => ?_
    calc
      ∑ f : Map3, P.prob xy * hedgeProb (cumScore1 M n h) f * hedgeProb (cumScore2 M n h) H * g xy H
        = (P.prob xy * hedgeProb (cumScore2 M n h) H * g xy H) *
            ∑ f : Map3, hedgeProb (cumScore1 M n h) f := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun f _ => by ring
      _ = P.prob xy * hedgeProb (cumScore2 M n h) H * g xy H := by rw [sum_hedgeProb, mul_one]
  · change ∑ step : (Sig × Sig) × (Map3 × Map3),
      (P.prob step.1 * hedgeProb (cumScore1 M n h) step.2.1 *
        hedgeProb (cumScore2 M n h) step.2.2) * g step.1 step.2.1 =
      ∑ xy : Sig × Sig, ∑ H : Map3, P.prob xy * hedgeProb (cumScore1 M n h) H * g xy H
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun xy _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun H _ => ?_
    calc
      ∑ g2 : Map3, P.prob xy * hedgeProb (cumScore1 M n h) H * hedgeProb (cumScore2 M n h) g2 * g xy H
        = (P.prob xy * hedgeProb (cumScore1 M n h) H * g xy H) *
            ∑ g2 : Map3, hedgeProb (cumScore2 M n h) g2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g2 _ => by ring
      _ = P.prob xy * hedgeProb (cumScore1 M n h) H * g xy H := by rw [sum_hedgeProb, mul_one]

private def mkFin5 {α : Type*} (a0 a1 a2 a3 a4 : α) : Fin 5 → α
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2
  | ⟨3, _⟩ => a3
  | ⟨4, _⟩ => a4

private def fin5Equiv (α : Type*) :
    (α × α × α × α × α) ≃ (Fin 5 → α) where
  toFun p := mkFin5 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
  invFun f := (f 0, f 1, f 2, f 3, f 4)
  left_inv _ := rfl
  right_inv f := funext fun i => by fin_cases i <;> rfl

lemma block_step_expectation (P : CovSignLaw) {e m : ℕ} (he : 1 ≤ e)
    (hm1 : epochStart e ≤ m) (hm2 : m + 1 ≤ epochStart (e + 1))
    (α : Prefix (5 * epochStart e)) (β : Prefix (5 * m))
    (hβα : frestrictLe₂ (by omega) β = α)
    (Φ : BlockObs → ℝ) :
    ∑ z ∈ Finset.univ.filter (fun z : Prefix (5 * (m + 1)) => frestrictLe₂ (by omega) z = β),
      prefixProb peerMech P (5 * (m + 1)) z *
        Φ (extractBlockObs (activeRater e) z (m + 1) (Nat.succ_pos m) le_rfl) =
    prefixProb peerMech P (5 * m) β *
      ∑ ξ : BlockObs, blockPMF P (frozenDist e α) ξ * Φ ξ := by
  have hLHS : ∑ z ∈ Finset.univ.filter
      (fun z : Prefix (5 * (m + 1)) => frestrictLe₂ (by omega) z = β),
      prefixProb peerMech P (5 * (m + 1)) z *
        Φ (extractBlockObs (activeRater e) z (m + 1) (Nat.succ_pos m) le_rfl) =
      ∑ z : Prefix (5 * (m + 1)), prefixProb peerMech P (5 * (m + 1)) z *
        (if frestrictLe₂ (by omega) z = β then
          Φ (extractBlockObs (activeRater e) z (m + 1) (Nat.succ_pos m) le_rfl) else 0) := by
    simp_rw [mul_ite, mul_zero, ← Finset.sum_filter]
  rw [hLHS]
  -- Peel all 5 steps using sum_prefixProb_succ.
  change ∑ z : Prefix (((((5 * m + 1) + 1) + 1) + 1) + 1),
    prefixProb peerMech P (((((5 * m + 1) + 1) + 1) + 1) + 1) z *
      (if frestrictLe₂ (by omega) z = β then
        Φ (extractBlockObs (activeRater e) z (m + 1) (Nat.succ_pos m) le_rfl) else 0) = _
  rw [sum_prefixProb_succ peerMech P ((((5 * m + 1) + 1) + 1) + 1)]
  rw [sum_prefixProb_succ peerMech P (((5 * m + 1) + 1) + 1)]
  rw [sum_prefixProb_succ peerMech P ((5 * m + 1) + 1)]
  rw [sum_prefixProb_succ peerMech P (5 * m + 1)]
  rw [sum_prefixProb_succ peerMech P (5 * m)]
  -- Check that the restriction of the 5-fold snoc back to 5 * m is literally h₀!
  have hrest5 : ∀ (h0 : Prefix (5 * m)) (s0 s1 s2 s3 s4 : StepOutcome),
      frestrictLe₂ (by omega : 5 * m ≤ 5 * (m + 1))
        (snocPrefix (snocPrefix (snocPrefix (snocPrefix (snocPrefix h0 s0) s1) s2) s3) s4) = h0 := by
    intro h0 s0 s1 s2 s3 s4
    ext ⟨i, hi⟩
    have hi_le : i ≤ 5 * m := Finset.mem_Iic.1 hi
    simp [snocPrefix, IicProdIoc, frestrictLe₂, hi_le,
      show i ≤ 5 * m + 1 by omega, show i ≤ 5 * m + 2 by omega,
      show i ≤ 5 * m + 3 by omega, show i ≤ 5 * m + 4 by omega]
  have hextract5 : ∀ (h0 : Prefix (5 * m)) (s0 s1 s2 s3 s4 : StepOutcome),
      extractBlockObs (activeRater e)
        (snocPrefix (snocPrefix (snocPrefix (snocPrefix (snocPrefix h0 s0) s1) s2) s3) s4)
        (m + 1) (Nat.succ_pos m) le_rfl =
      ((match activeRater e with | .r1 => s3.2.2 | .r2 => s3.2.1),
        mkFin5 s0.1 s1.1 s2.1 s3.1 s4.1) := by
    intro h0 s0 s1 s2 s3 s4
    let z1 := snocPrefix h0 s0
    let z2 := snocPrefix z1 s1
    let z3 := snocPrefix z2 s2
    let z4 := snocPrefix z3 s3
    let z5 := snocPrefix z4 s4
    have hp0 : prefStep z5 (5 * (m + 1) - 4) (by omega) (by omega) = s0 := by
      have h1 := prefStep_snoc_lt z4 s4 (5 * m + 1) (by omega) (by omega)
      have h2 := prefStep_snoc_lt z3 s3 (5 * m + 1) (by omega) (by omega)
      have h3 := prefStep_snoc_lt z2 s2 (5 * m + 1) (by omega) (by omega)
      have h4 := prefStep_snoc_lt z1 s1 (5 * m + 1) (by omega) (by omega)
      have h5 := prefStep_snoc_last h0 s0
      exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
    have hp1 : prefStep z5 (5 * (m + 1) - 3) (by omega) (by omega) = s1 := by
      have h1 := prefStep_snoc_lt z4 s4 (5 * m + 2) (by omega) (by omega)
      have h2 := prefStep_snoc_lt z3 s3 (5 * m + 2) (by omega) (by omega)
      have h3 := prefStep_snoc_lt z2 s2 (5 * m + 2) (by omega) (by omega)
      have h4 := prefStep_snoc_last z1 s1
      exact h1.trans (h2.trans (h3.trans h4))
    have hp2 : prefStep z5 (5 * (m + 1) - 2) (by omega) (by omega) = s2 := by
      have h1 := prefStep_snoc_lt z4 s4 (5 * m + 3) (by omega) (by omega)
      have h2 := prefStep_snoc_lt z3 s3 (5 * m + 3) (by omega) (by omega)
      have h3 := prefStep_snoc_last z2 s2
      exact h1.trans (h2.trans h3)
    have hp3 : prefStep z5 (5 * (m + 1) - 1) (by omega) (by omega) = s3 := by
      have h1 := prefStep_snoc_lt z4 s4 (5 * m + 4) (by omega) (by omega)
      have h2 := prefStep_snoc_last z3 s3
      exact h1.trans h2
    have hp4 : prefStep z5 (5 * (m + 1)) (by omega) le_rfl = s4 :=
      prefStep_snoc_last z4 s4
    apply Prod.ext
    · cases hact : activeRater e
      · exact congrArg (fun s => s.2.2) hp3
      · exact congrArg (fun s => s.2.1) hp3
    · funext a
      fin_cases a
      · simpa [extractBlockObs, mkFin5] using congrArg Prod.fst hp0
      · simpa [extractBlockObs, mkFin5] using congrArg Prod.fst hp1
      · simpa [extractBlockObs, mkFin5] using congrArg Prod.fst hp2
      · simpa [extractBlockObs, mkFin5] using congrArg Prod.fst hp3
      · simpa [extractBlockObs, mkFin5] using congrArg Prod.fst hp4
  simp_rw [hrest5, hextract5]
  -- Now evaluate the outer sum over h0 : Prefix (5 * m): only h0 = β survives!
  have houter : ∀ h0 : Prefix (5 * m),
      (∑ s0 : RoundSpace (5 * m + 1), stepMass peerMech P (5 * m) h0 s0 *
        ∑ s1 : RoundSpace (5 * m + 1 + 1), stepMass peerMech P (5 * m + 1) (snocPrefix h0 s0) s1 *
          ∑ s2 : RoundSpace (5 * m + 1 + 1 + 1),
            stepMass peerMech P (5 * m + 1 + 1) (snocPrefix (snocPrefix h0 s0) s1) s2 *
            ∑ s3 : RoundSpace (5 * m + 1 + 1 + 1 + 1),
              stepMass peerMech P (5 * m + 1 + 1 + 1)
                (snocPrefix (snocPrefix (snocPrefix h0 s0) s1) s2) s3 *
              ∑ s4 : RoundSpace (5 * m + 1 + 1 + 1 + 1 + 1),
                stepMass peerMech P (5 * m + 1 + 1 + 1 + 1)
                  (snocPrefix (snocPrefix (snocPrefix (snocPrefix h0 s0) s1) s2) s3) s4 *
                (if h0 = β then Φ ((match activeRater e with | .r1 => s3.2.2 | .r2 => s3.2.1),
                  mkFin5 s0.1 s1.1 s2.1 s3.1 s4.1) else 0)) =
      if h0 = β then ∑ ξ : BlockObs, blockPMF P (frozenDist e α) ξ * Φ ξ else 0 := by
    intro h0
    by_cases h0eq : h0 = β
    · subst h0
      simp only [↓reduceIte]
      -- Step 5 (s4): sum_stepMass_fst
      have h4_eq : ∀ (s0 s1 s2 s3 : StepOutcome),
          ∑ s4 : RoundSpace (5 * m + 1 + 1 + 1 + 1 + 1),
            stepMass peerMech P (5 * m + 1 + 1 + 1 + 1)
              (snocPrefix (snocPrefix (snocPrefix (snocPrefix β s0) s1) s2) s3) s4 *
            Φ ((match activeRater e with | .r1 => s3.2.2 | .r2 => s3.2.1),
              mkFin5 s0.1 s1.1 s2.1 s3.1 s4.1) =
          ∑ xy4 : Sig × Sig, P.prob xy4 *
            Φ ((match activeRater e with | .r1 => s3.2.2 | .r2 => s3.2.1),
              mkFin5 s0.1 s1.1 s2.1 s3.1 xy4) := fun s0 s1 s2 s3 =>
        sum_stepMass_fst peerMech P _ _
          (fun xy4 => Φ ((match activeRater e with | .r1 => s3.2.2 | .r2 => s3.2.1),
            mkFin5 s0.1 s1.1 s2.1 s3.1 xy4))
      simp_rw [h4_eq]
      -- Step 4 (s3): sum_stepMass_fst_other + frozen_cumScore_const!
      have h3_eq : ∀ (s0 s1 s2 : StepOutcome),
          ∑ s3 : RoundSpace (5 * m + 1 + 1 + 1 + 1),
            stepMass peerMech P (5 * m + 1 + 1 + 1)
              (snocPrefix (snocPrefix (snocPrefix β s0) s1) s2) s3 *
            (∑ xy4 : Sig × Sig, P.prob xy4 *
              Φ ((match activeRater e with | .r1 => s3.2.2 | .r2 => s3.2.1),
                mkFin5 s0.1 s1.1 s2.1 s3.1 xy4)) =
          ∑ xy3 : Sig × Sig, ∑ H : Map3,
            P.prob xy3 * frozenDist e α H *
              ∑ xy4 : Sig × Sig, P.prob xy4 * Φ (H, mkFin5 s0.1 s1.1 s2.1 xy3 xy4) := by
        intro s0 s1 s2
        rw [sum_stepMass_fst_other peerMech P (5 * m + 1 + 1 + 1)
          (snocPrefix (snocPrefix (snocPrefix β s0) s1) s2) (activeRater e)
          (fun xy3 H => ∑ xy4 : Sig × Sig, P.prob xy4 * Φ (H, mkFin5 s0.1 s1.1 s2.1 xy3 xy4))]
        have hfrz : cumScoreR peerMech (activeRater e).other (5 * m + 1 + 1 + 1)
            (snocPrefix (snocPrefix (snocPrefix β s0) s1) s2) =
            cumScoreR peerMech (frozenRater e) (5 * epochStart e) α := by
          funext f
          have hf := frozen_cumScore_const he (s := 5 * m + 1 + 1 + 1) (by omega) (by omega)
            (snocPrefix (snocPrefix (snocPrefix β s0) s1) s2) f
          have hrest3 : frestrictLe₂ (by omega : 5 * epochStart e ≤ 5 * m + 1 + 1 + 1)
              (snocPrefix (snocPrefix (snocPrefix β s0) s1) s2) = α := by
            rw [← hβα]
            ext ⟨i, hi⟩
            have hi_le : i ≤ 5 * epochStart e := Finset.mem_Iic.1 hi
            simp [snocPrefix, IicProdIoc, frestrictLe₂,
              show i ≤ 5 * m by omega, show i ≤ 5 * m + 1 by omega, show i ≤ 5 * m + 2 by omega]
          rw [hrest3] at hf
          exact hf
        simp_rw [hfrz]
        rfl
      simp_rw [h3_eq]
      -- Step 3 (s2): sum_stepMass_fst
      have h2_eq : ∀ (s0 s1 : StepOutcome),
          ∑ s2 : RoundSpace (5 * m + 1 + 1 + 1),
            stepMass peerMech P (5 * m + 1 + 1) (snocPrefix (snocPrefix β s0) s1) s2 *
            (∑ xy3 : Sig × Sig, ∑ H : Map3,
              P.prob xy3 * frozenDist e α H *
                ∑ xy4 : Sig × Sig, P.prob xy4 * Φ (H, mkFin5 s0.1 s1.1 s2.1 xy3 xy4)) =
          ∑ xy2 : Sig × Sig, P.prob xy2 *
            (∑ xy3 : Sig × Sig, ∑ H : Map3,
              P.prob xy3 * frozenDist e α H *
                ∑ xy4 : Sig × Sig, P.prob xy4 * Φ (H, mkFin5 s0.1 s1.1 xy2 xy3 xy4)) := fun s0 s1 =>
        sum_stepMass_fst peerMech P (5 * m + 1 + 1) (snocPrefix (snocPrefix β s0) s1)
          (fun xy2 => ∑ xy3 : Sig × Sig, ∑ H : Map3,
            P.prob xy3 * frozenDist e α H *
              ∑ xy4 : Sig × Sig, P.prob xy4 * Φ (H, mkFin5 s0.1 s1.1 xy2 xy3 xy4))
      simp_rw [h2_eq]
      -- Step 2 (s1): sum_stepMass_fst
      have h1_eq : ∀ (s0 : StepOutcome),
          ∑ s1 : RoundSpace (5 * m + 1 + 1),
            stepMass peerMech P (5 * m + 1) (snocPrefix β s0) s1 *
            (∑ xy2 : Sig × Sig, P.prob xy2 *
              ∑ xy3 : Sig × Sig, ∑ H : Map3,
                P.prob xy3 * frozenDist e α H *
                  ∑ xy4 : Sig × Sig, P.prob xy4 * Φ (H, mkFin5 s0.1 s1.1 xy2 xy3 xy4)) =
          ∑ xy1 : Sig × Sig, P.prob xy1 *
            (∑ xy2 : Sig × Sig, P.prob xy2 *
              ∑ xy3 : Sig × Sig, ∑ H : Map3,
                P.prob xy3 * frozenDist e α H *
                  ∑ xy4 : Sig × Sig, P.prob xy4 * Φ (H, mkFin5 s0.1 xy1 xy2 xy3 xy4)) := fun s0 =>
        sum_stepMass_fst peerMech P (5 * m + 1) (snocPrefix β s0)
          (fun xy1 => ∑ xy2 : Sig × Sig, P.prob xy2 *
            ∑ xy3 : Sig × Sig, ∑ H : Map3,
              P.prob xy3 * frozenDist e α H *
                ∑ xy4 : Sig × Sig, P.prob xy4 * Φ (H, mkFin5 s0.1 xy1 xy2 xy3 xy4))
      simp_rw [h1_eq]
      -- Step 1 (s0): sum_stepMass_fst
      rw [sum_stepMass_fst peerMech P (5 * m) β
        (fun xy0 => ∑ xy1 : Sig × Sig, P.prob xy1 *
          ∑ xy2 : Sig × Sig, P.prob xy2 *
            ∑ xy3 : Sig × Sig, ∑ H : Map3,
              P.prob xy3 * frozenDist e α H *
                ∑ xy4 : Sig × Sig, P.prob xy4 * Φ (H, mkFin5 xy0 xy1 xy2 xy3 xy4))]
      -- Re-index RHS BlockObs = Map3 × (Fin 5 → Sig × Sig) via fin5Equiv.
      symm
      rw [Fintype.sum_prod_type]
      have hreidx : ∀ H : Map3,
          ∑ s : Fin 5 → Sig × Sig, blockPMF P (frozenDist e α) (H, s) * Φ (H, s) =
          ∑ xy0 : Sig × Sig, ∑ xy1 : Sig × Sig, ∑ xy2 : Sig × Sig,
            ∑ xy3 : Sig × Sig, ∑ xy4 : Sig × Sig,
              frozenDist e α H * (P.prob xy0 * P.prob xy1 * P.prob xy2 * P.prob xy3 * P.prob xy4) *
                Φ (H, mkFin5 xy0 xy1 xy2 xy3 xy4) := by
        intro H
        rw [← (fin5Equiv (Sig × Sig)).sum_comp]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun xy0 _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun xy1 _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun xy2 _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun xy3 _ => ?_
        refine Finset.sum_congr rfl fun xy4 _ => ?_
        simp only [blockPMF, fin5Equiv, Equiv.coe_fn_mk, Fin.prod_univ_five, mkFin5]
      simp_rw [hreidx]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun xy0 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun xy1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun xy2 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun xy3 _ => ?_
      refine Finset.sum_congr rfl fun H _ => ?_
      refine Finset.sum_congr rfl fun xy4 _ => by ring
    · simp [h0eq]
  simp_rw [houter]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

def epochObs (e ℓ : ℕ)
    (h : Prefix (5 * (epochStart e + ℓ))) : Fin ℓ → BlockObs :=
  fun i => extractBlockObs (activeRater e) h (epochStart e + i.1 + 1) (by omega) (by omega)

theorem epoch_cond_iid_expectation (P : CovSignLaw) {e : ℕ} (he : 1 ≤ e) :
    ∀ (ℓ : ℕ) (_hℓ : ℓ ≤ epochLen e) (α : Prefix (5 * epochStart e))
      (Ψ : (Fin ℓ → BlockObs) → ℝ),
      ∑ z ∈ Finset.univ.filter
          (fun z : Prefix (5 * (epochStart e + ℓ)) => frestrictLe₂ (by omega) z = α),
        prefixProb peerMech P (5 * (epochStart e + ℓ)) z * Ψ (epochObs e ℓ z) =
      prefixProb peerMech P (5 * epochStart e) α *
        ∑ ξ : Fin ℓ → BlockObs, prodPMF (blockPMF P (frozenDist e α)) ℓ ξ * Ψ ξ
  | 0, _, α, Ψ => by
    have hfilt : Finset.univ.filter
        (fun z : Prefix (5 * (epochStart e + 0)) => frestrictLe₂ (by omega) z = α) = {α} := by
      ext z; simp [frestrictLe₂_self]
    rw [hfilt, Finset.sum_singleton]
    have huniq : (Finset.univ : Finset (Fin 0 → BlockObs)) = {Fin.elim0} := by
      ext ξ; simp [funext_iff]
    rw [huniq, Finset.sum_singleton]
    have heq : epochObs e 0 α = Fin.elim0 := funext fun i => Fin.elim0 i
    rw [heq]
    simp [prodPMF]
  | ℓ + 1, hℓ, α, Ψ => by
    let restrictMid : Prefix (5 * (epochStart e + (ℓ + 1))) → Prefix (5 * (epochStart e + ℓ)) :=
      frestrictLe₂ (by omega)
    let S_top := Finset.univ.filter
      (fun z : Prefix (5 * (epochStart e + (ℓ + 1))) => frestrictLe₂ (by omega) z = α)
    let S_mid := Finset.univ.filter
      (fun β : Prefix (5 * (epochStart e + ℓ)) => frestrictLe₂ (by omega) β = α)
    have hmaps : ∀ z ∈ S_top, restrictMid z ∈ S_mid := by
      intro z hz
      simp only [S_top, S_mid, restrictMid, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      rw [← hz]
      ext i; rfl
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfiber : ∀ β ∈ S_mid,
        ∑ z ∈ S_top.filter (fun z => restrictMid z = β),
          prefixProb peerMech P (5 * (epochStart e + (ℓ + 1))) z *
            Ψ (epochObs e (ℓ + 1) z) =
        prefixProb peerMech P (5 * (epochStart e + ℓ)) β *
          ∑ ξLast : BlockObs, blockPMF P (frozenDist e α) ξLast *
            Ψ (Fin.snoc (epochObs e ℓ β) ξLast) := by
      intro β hβ
      have hβα : frestrictLe₂ (by omega) β = α := (Finset.mem_filter.1 hβ).2
      have hfilt_eq : S_top.filter (fun z => restrictMid z = β) =
          Finset.univ.filter (fun z : Prefix (5 * (epochStart e + (ℓ + 1))) =>
            frestrictLe₂ (by omega) z = β) := by
        ext z
        simp only [S_top, restrictMid, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h; exact h.2
        · intro h
          refine ⟨?_, h⟩
          rw [← hβα, ← h]
          ext i; rfl
      rw [hfilt_eq]
      have hobs_eq : ∀ z ∈ Finset.univ.filter
          (fun z : Prefix (5 * (epochStart e + (ℓ + 1))) => frestrictLe₂ (by omega) z = β),
          epochObs e (ℓ + 1) z =
            Fin.snoc (epochObs e ℓ β)
              (extractBlockObs (activeRater e) z (epochStart e + ℓ + 1) (by omega) le_rfl) := by
        intro z hz
        have hzβ : frestrictLe₂ (by omega) z = β := (Finset.mem_filter.1 hz).2
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp only [Fin.snoc_last, epochObs, Fin.val_last]
        · intro j
          simp only [Fin.snoc_castSucc, epochObs, Fin.coe_castSucc]
          rw [← hzβ]
          exact (extractBlockObs_frestrictLe₂ (activeRater e) (by omega) z
            (epochStart e + j.1 + 1) (by omega) (by omega)).symm
      calc
        ∑ z ∈ Finset.univ.filter
            (fun z : Prefix (5 * (epochStart e + (ℓ + 1))) => frestrictLe₂ (by omega) z = β),
          prefixProb peerMech P (5 * (epochStart e + (ℓ + 1))) z * Ψ (epochObs e (ℓ + 1) z)
          = ∑ z ∈ Finset.univ.filter
              (fun z : Prefix (5 * (epochStart e + (ℓ + 1))) => frestrictLe₂ (by omega) z = β),
            prefixProb peerMech P (5 * (epochStart e + (ℓ + 1))) z *
              Ψ (Fin.snoc (epochObs e ℓ β)
                (extractBlockObs (activeRater e) z (epochStart e + ℓ + 1) (by omega) le_rfl)) :=
            Finset.sum_congr rfl fun z hz => by rw [hobs_eq z hz]
        _ = prefixProb peerMech P (5 * (epochStart e + ℓ)) β *
              ∑ ξLast : BlockObs, blockPMF P (frozenDist e α) ξLast *
                Ψ (Fin.snoc (epochObs e ℓ β) ξLast) := by
            exact block_step_expectation P he (m := epochStart e + ℓ) (by omega)
              (by rw [epochStart_succ he]; omega) α β hβα
              (fun ξLast => Ψ (Fin.snoc (epochObs e ℓ β) ξLast))
    rw [Finset.sum_congr rfl hfiber]
    rw [epoch_cond_iid_expectation P he ℓ (by omega) α
      (fun ξInit => ∑ ξLast : BlockObs, blockPMF P (frozenDist e α) ξLast *
        Ψ (Fin.snoc ξInit ξLast))]
    congr 1
    -- Equivalence (Fin ℓ → BlockObs) × BlockObs ≃ (Fin (ℓ + 1) → BlockObs) via Fin.snoc.
    let snocEquiv : ((Fin ℓ → BlockObs) × BlockObs) ≃ (Fin (ℓ + 1) → BlockObs) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun ξ => (Fin.init ξ, ξ (Fin.last ℓ))
        left_inv := fun p => Prod.ext (funext fun i => by simp [Fin.init]) (by simp)
        right_inv := fun ξ => funext fun i => by
          refine Fin.lastCases ?_ ?_ i
          · simp
          · intro j; simp [Fin.init] }
    symm
    rw [← snocEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ξInit _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξLast _ => ?_
    change prodPMF (blockPMF P (frozenDist e α)) (ℓ + 1) (Fin.snoc ξInit ξLast) *
        Ψ (Fin.snoc ξInit ξLast) = _
    unfold prodPMF
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    ring

-- Exact conditional i.i.d. factorization under processMeasure (Lemma 3(2) verbatim).

theorem processMeasure_epoch_cond_iid (P : CovSignLaw) {e : ℕ} (he : 1 ≤ e)
    (α : Prefix (5 * epochStart e)) (ξ : Fin (epochLen e) → BlockObs) :
    processMeasure peerMech P
      (frestrictLe (5 * epochStart (e + 1)) ⁻¹'
        ((Finset.univ.filter (fun z : Prefix (5 * epochStart (e + 1)) =>
          frestrictLe₂ (by rw [epochStart_succ he]; omega) z = α ∧
          epochObs e (epochLen e) (by rw [← epochStart_succ he]; exact z) = ξ) :
            Finset (Prefix (5 * epochStart (e + 1)))) : Set (Prefix (5 * epochStart (e + 1))))) =
    processMeasure peerMech P (frestrictLe (5 * epochStart e) ⁻¹' {α}) *
      ENNReal.ofReal (prodPMF (blockPMF P (frozenDist e α)) (epochLen e) ξ) := by
  have h5eq : 5 * epochStart (e + 1) = 5 * (epochStart e + epochLen e) := by
    rw [epochStart_succ he]
  have h1 := processMeasure_cylinder peerMech P (5 * epochStart e) {α}
  simp only [Finset.coe_singleton, Finset.sum_singleton] at h1
  rw [h1, processMeasure_cylinder]
  rw [← ENNReal.ofReal_mul (prefixProb_nonneg peerMech P (5 * epochStart e) α)]
  congr 1
  generalize_proofs hle hcast
  -- Transport along epochStart (e + 1) = epochStart e + epochLen e.
  have hstep := epoch_cond_iid_expectation P he (epochLen e) le_rfl α
    (fun ξ' => if ξ' = ξ then (1 : ℝ) else 0)
  have hRHS : ∑ ξ' : Fin (epochLen e) → BlockObs,
      prodPMF (blockPMF P (frozenDist e α)) (epochLen e) ξ' * (if ξ' = ξ then (1 : ℝ) else 0) =
      prodPMF (blockPMF P (frozenDist e α)) (epochLen e) ξ := by
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hRHS] at hstep
  rw [← hstep]
  have hLHS_rew : ∑ z ∈ Finset.univ.filter
      (fun z : Prefix (5 * (epochStart e + epochLen e)) => frestrictLe₂ (by omega) z = α),
      prefixProb peerMech P (5 * (epochStart e + epochLen e)) z *
        (if epochObs e (epochLen e) z = ξ then (1 : ℝ) else 0) =
      ∑ z ∈ Finset.univ.filter
        (fun z : Prefix (5 * (epochStart e + epochLen e)) =>
          frestrictLe₂ (by omega) z = α ∧ epochObs e (epochLen e) z = ξ),
        prefixProb peerMech P (5 * (epochStart e + epochLen e)) z := by
    simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter, Finset.filter_filter]
  rw [hLHS_rew]
  -- Now substitute epochStart (e + 1) = epochStart e + epochLen e cleanly.
  clear h1 hstep hRHS hLHS_rew h5eq
  generalize heq : epochStart (e + 1) = M at *
  have hM : M = epochStart e + epochLen e := by rw [← heq, epochStart_succ he]
  subst hM
  rfl

-- Reusable atom-averaging upper bound over finite-horizon epoch cylinders.

lemma epoch_event_prob_le (P : CovSignLaw) {e ℓ : ℕ} (he : 1 ≤ e) (hℓ : ℓ ≤ epochLen e)
    (A : Finset (Prefix (5 * epochStart e)))
    (Q : Prefix (5 * epochStart e) → (Fin ℓ → BlockObs) → Prop)
    [∀ α, DecidablePred (Q α)]
    (B : ℝ) (hB0 : 0 ≤ B)
    (hbound : ∀ α ∈ A,
      ∑ ξ ∈ Finset.univ.filter (Q α), prodPMF (blockPMF P (frozenDist e α)) ℓ ξ ≤ B) :
    ∑ z ∈ Finset.univ.filter (fun z : Prefix (5 * (epochStart e + ℓ)) =>
        frestrictLe₂ (by omega) z ∈ A ∧ Q (frestrictLe₂ (by omega) z) (epochObs e ℓ z)),
      prefixProb peerMech P (5 * (epochStart e + ℓ)) z ≤ B := by
  let rest : Prefix (5 * (epochStart e + ℓ)) → Prefix (5 * epochStart e) := frestrictLe₂ (by omega)
  let S := Finset.univ.filter (fun z : Prefix (5 * (epochStart e + ℓ)) =>
    rest z ∈ A ∧ Q (rest z) (epochObs e ℓ z))
  have hmaps : ∀ z ∈ S, rest z ∈ A := fun z hz => (Finset.mem_filter.1 hz).2.1
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ α ∈ A,
      ∑ z ∈ S.filter (fun z => rest z = α), prefixProb peerMech P (5 * (epochStart e + ℓ)) z =
      prefixProb peerMech P (5 * epochStart e) α *
        ∑ ξ ∈ Finset.univ.filter (Q α), prodPMF (blockPMF P (frozenDist e α)) ℓ ξ := by
    intro α hα
    have hfilt : S.filter (fun z => rest z = α) =
        (Finset.univ.filter (fun z : Prefix (5 * (epochStart e + ℓ)) => rest z = α)).filter
          (fun z => Q α (epochObs e ℓ z)) := by
      ext z
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨_, hQ⟩, hr⟩
        exact ⟨hr, hr ▸ hQ⟩
      · rintro ⟨hr, hQ⟩
        exact ⟨⟨hr.symm ▸ hα, hr.symm ▸ hQ⟩, hr⟩
    rw [hfilt]
    have h1 := epoch_cond_iid_expectation P he ℓ hℓ α (fun ξ => if Q α ξ then (1 : ℝ) else 0)
    simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter] at h1
    exact h1
  rw [Finset.sum_congr rfl hfiber]
  calc
    ∑ α ∈ A, prefixProb peerMech P (5 * epochStart e) α *
        ∑ ξ ∈ Finset.univ.filter (Q α), prodPMF (blockPMF P (frozenDist e α)) ℓ ξ
      ≤ ∑ α ∈ A, prefixProb peerMech P (5 * epochStart e) α * B :=
        Finset.sum_le_sum fun α hα =>
          mul_le_mul_of_nonneg_left (hbound α hα) (prefixProb_nonneg peerMech P _ α)
    _ = (∑ α ∈ A, prefixProb peerMech P (5 * epochStart e) α) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ α : Prefix (5 * epochStart e), prefixProb peerMech P (5 * epochStart e) α) * B :=
        mul_le_mul_of_nonneg_right
          (Finset.sum_le_univ_sum_of_nonneg (fun α => prefixProb_nonneg peerMech P _ α)) hB0
    _ = B := by rw [sum_prefixProb_eq_one, one_mul]

-- ============================================================================
-- Section 14: Lemma 3(3) — Block Moment Bounds Under blockPMF
-- ============================================================================

private lemma sum_surjInd_three (q : Sig → ℝ) :
    ∑ a : Sig, ∑ b : Sig, ∑ c : Sig, q a * q b * q c * surjInd a b c =
      6 * q 0 * q 1 * q 2 := by
  simp only [Fin.sum_univ_three, surjInd]
  have h_true : ∀ a b c : Sig, ({a, b, c} : Finset Sig) = Finset.univ →
      (if ({a, b, c} : Finset Sig) = Finset.univ then (1 : ℝ) else 0) = 1 :=
    fun _ _ _ h => if_pos h
  have h_false : ∀ a b c : Sig, ({a, b, c} : Finset Sig) ≠ Finset.univ →
      (if ({a, b, c} : Finset Sig) = Finset.univ then (1 : ℝ) else 0) = 0 :=
    fun _ _ _ h => if_neg h
  -- Evaluate all 27 triples cleanly.
  have h012 : ({(0 : Sig), 1, 2} : Finset Sig) = Finset.univ := by decide
  have h021 : ({(0 : Sig), 2, 1} : Finset Sig) = Finset.univ := by decide
  have h102 : ({(1 : Sig), 0, 2} : Finset Sig) = Finset.univ := by decide
  have h120 : ({(1 : Sig), 2, 0} : Finset Sig) = Finset.univ := by decide
  have h201 : ({(2 : Sig), 0, 1} : Finset Sig) = Finset.univ := by decide
  have h210 : ({(2 : Sig), 1, 0} : Finset Sig) = Finset.univ := by decide
  have hn000 : ({(0 : Sig), 0, 0} : Finset Sig) ≠ Finset.univ := by decide
  have hn001 : ({(0 : Sig), 0, 1} : Finset Sig) ≠ Finset.univ := by decide
  have hn002 : ({(0 : Sig), 0, 2} : Finset Sig) ≠ Finset.univ := by decide
  have hn010 : ({(0 : Sig), 1, 0} : Finset Sig) ≠ Finset.univ := by decide
  have hn011 : ({(0 : Sig), 1, 1} : Finset Sig) ≠ Finset.univ := by decide
  have hn020 : ({(0 : Sig), 2, 0} : Finset Sig) ≠ Finset.univ := by decide
  have hn022 : ({(0 : Sig), 2, 2} : Finset Sig) ≠ Finset.univ := by decide
  have hn100 : ({(1 : Sig), 0, 0} : Finset Sig) ≠ Finset.univ := by decide
  have hn101 : ({(1 : Sig), 0, 1} : Finset Sig) ≠ Finset.univ := by decide
  have hn110 : ({(1 : Sig), 1, 0} : Finset Sig) ≠ Finset.univ := by decide
  have hn111 : ({(1 : Sig), 1, 1} : Finset Sig) ≠ Finset.univ := by decide
  have hn112 : ({(1 : Sig), 1, 2} : Finset Sig) ≠ Finset.univ := by decide
  have hn121 : ({(1 : Sig), 2, 1} : Finset Sig) ≠ Finset.univ := by decide
  have hn122 : ({(1 : Sig), 2, 2} : Finset Sig) ≠ Finset.univ := by decide
  have hn200 : ({(2 : Sig), 0, 0} : Finset Sig) ≠ Finset.univ := by decide
  have hn202 : ({(2 : Sig), 0, 2} : Finset Sig) ≠ Finset.univ := by decide
  have hn211 : ({(2 : Sig), 1, 1} : Finset Sig) ≠ Finset.univ := by decide
  have hn212 : ({(2 : Sig), 1, 2} : Finset Sig) ≠ Finset.univ := by decide
  have hn220 : ({(2 : Sig), 2, 0} : Finset Sig) ≠ Finset.univ := by decide
  have hn221 : ({(2 : Sig), 2, 1} : Finset Sig) ≠ Finset.univ := by decide
  have hn222 : ({(2 : Sig), 2, 2} : Finset Sig) ≠ Finset.univ := by decide
  simp only [h012, h021, h102, h120, h201, h210,
    hn000, hn001, hn002, hn010, hn011, hn020, hn022,
    hn100, hn101, hn110, hn111, hn112, hn121, hn122,
    hn200, hn202, hn211, hn212, hn220, hn221, hn222, ↓reduceIte]
  ring

-- Helper factoring expectation over BlockObs when integrand splits into (0,1,2) and (H, 3, 4).
private lemma blockPMF_factor_012_34 (P : CovSignLaw) (p : Map3 → ℝ)
    (g012 : (Sig × Sig) → (Sig × Sig) → (Sig × Sig) → ℝ)
    (g34 : Map3 → (Sig × Sig) → (Sig × Sig) → ℝ) :
    ∑ ξ : BlockObs, blockPMF P p ξ *
      (g012 (ξ.2 0) (ξ.2 1) (ξ.2 2) * g34 ξ.1 (ξ.2 3) (ξ.2 4)) =
    (∑ s0 : Sig × Sig, ∑ s1 : Sig × Sig, ∑ s2 : Sig × Sig,
      P.prob s0 * P.prob s1 * P.prob s2 * g012 s0 s1 s2) *
    (∑ H : Map3, ∑ s3 : Sig × Sig, ∑ s4 : Sig × Sig,
      p H * P.prob s3 * P.prob s4 * g34 H s3 s4) := by
  rw [Fintype.sum_prod_type]
  have h5 : ∀ H : Map3,
      ∑ s : Fin 5 → Sig × Sig, blockPMF P p (H, s) *
        (g012 (s 0) (s 1) (s 2) * g34 H (s 3) (s 4)) =
      (∑ s0 : Sig × Sig, ∑ s1 : Sig × Sig, ∑ s2 : Sig × Sig,
        P.prob s0 * P.prob s1 * P.prob s2 * g012 s0 s1 s2) *
      (∑ s3 : Sig × Sig, ∑ s4 : Sig × Sig,
        p H * P.prob s3 * P.prob s4 * g34 H s3 s4) := by
    intro H
    rw [← (fin5Equiv (Sig × Sig)).sum_comp, Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s0 _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s1 _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s2 _ => ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s3 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s4 _ => ?_
    simp only [blockPMF, fin5Equiv, Equiv.coe_fn_mk, Fin.prod_univ_five, mkFin5]
    ring
  simp_rw [h5, ← Finset.mul_sum]

private lemma sum_surj_r1 (P : CovSignLaw) :
    ∑ s0 : Sig × Sig, ∑ s1 : Sig × Sig, ∑ s2 : Sig × Sig,
      P.prob s0 * P.prob s1 * P.prob s2 * surjInd s0.1 s1.1 s2.1 = cX P := by
  simp_rw [Fintype.sum_prod_type]
  calc
    ∑ x0 : Sig, ∑ y0 : Sig, ∑ x1 : Sig, ∑ y1 : Sig, ∑ x2 : Sig, ∑ y2 : Sig,
        P.prob (x0, y0) * P.prob (x1, y1) * P.prob (x2, y2) * surjInd x0 x1 x2
      = ∑ x0 : Sig, ∑ x1 : Sig, ∑ x2 : Sig,
          margX P x0 * margX P x1 * margX P x2 * surjInd x0 x1 x2 := by
        refine Finset.sum_congr rfl fun x0 _ => ?_
        calc
          ∑ y0 : Sig, ∑ x1 : Sig, ∑ y1 : Sig, ∑ x2 : Sig, ∑ y2 : Sig,
              P.prob (x0, y0) * P.prob (x1, y1) * P.prob (x2, y2) * surjInd x0 x1 x2
            = ∑ y0 : Sig, P.prob (x0, y0) *
                ∑ x1 : Sig, ∑ y1 : Sig, ∑ x2 : Sig, ∑ y2 : Sig,
                  P.prob (x1, y1) * P.prob (x2, y2) * surjInd x0 x1 x2 := by
              refine Finset.sum_congr rfl fun y0 _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x1 _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y1 _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x2 _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y2 _ => by ring
          _ = margX P x0 * ∑ x1 : Sig, ∑ y1 : Sig, ∑ x2 : Sig, ∑ y2 : Sig,
                P.prob (x1, y1) * P.prob (x2, y2) * surjInd x0 x1 x2 := by
              rw [← Finset.sum_mul]; rfl
          _ = ∑ x1 : Sig, margX P x0 * ∑ y1 : Sig, ∑ x2 : Sig, ∑ y2 : Sig,
                P.prob (x1, y1) * P.prob (x2, y2) * surjInd x0 x1 x2 := by
              rw [Finset.mul_sum]
          _ = ∑ x1 : Sig, ∑ x2 : Sig, margX P x0 * margX P x1 * margX P x2 * surjInd x0 x1 x2 := by
              refine Finset.sum_congr rfl fun x1 _ => ?_
              have hinner : ∑ y1 : Sig, ∑ x2 : Sig, ∑ y2 : Sig,
                  P.prob (x1, y1) * P.prob (x2, y2) * surjInd x0 x1 x2 =
                  margX P x1 * ∑ x2 : Sig, margX P x2 * surjInd x0 x1 x2 := by
                calc
                  ∑ y1 : Sig, ∑ x2 : Sig, ∑ y2 : Sig,
                      P.prob (x1, y1) * P.prob (x2, y2) * surjInd x0 x1 x2
                    = ∑ y1 : Sig, P.prob (x1, y1) *
                        ∑ x2 : Sig, (∑ y2 : Sig, P.prob (x2, y2)) * surjInd x0 x1 x2 := by
                      refine Finset.sum_congr rfl fun y1 _ => ?_
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun x2 _ => ?_
                      rw [Finset.sum_mul, Finset.mul_sum]
                      refine Finset.sum_congr rfl fun y2 _ => by ring
                  _ = margX P x1 * ∑ x2 : Sig, margX P x2 * surjInd x0 x1 x2 := by
                      rw [← Finset.sum_mul]; rfl
              rw [hinner, ← mul_assoc, Finset.mul_sum]
              refine Finset.sum_congr rfl fun x2 _ => by ring
    _ = cX P := sum_surjInd_three (margX P)

private lemma sum_surj_r2 (P : CovSignLaw) :
    ∑ s0 : Sig × Sig, ∑ s1 : Sig × Sig, ∑ s2 : Sig × Sig,
      P.prob s0 * P.prob s1 * P.prob s2 * surjInd s0.2 s1.2 s2.2 = cY P := by
  simp_rw [Fintype.sum_prod_type]
  calc
    ∑ x0 : Sig, ∑ y0 : Sig, ∑ x1 : Sig, ∑ y1 : Sig, ∑ x2 : Sig, ∑ y2 : Sig,
        P.prob (x0, y0) * P.prob (x1, y1) * P.prob (x2, y2) * surjInd y0 y1 y2
      = ∑ y0 : Sig, ∑ y1 : Sig, ∑ y2 : Sig,
          margY P y0 * margY P y1 * margY P y2 * surjInd y0 y1 y2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y0 _ => ?_
        calc
          ∑ x0 : Sig, ∑ x1 : Sig, ∑ y1 : Sig, ∑ x2 : Sig, ∑ y2 : Sig,
              P.prob (x0, y0) * P.prob (x1, y1) * P.prob (x2, y2) * surjInd y0 y1 y2
            = ∑ x0 : Sig, P.prob (x0, y0) *
                ∑ x1 : Sig, ∑ y1 : Sig, ∑ x2 : Sig, ∑ y2 : Sig,
                  P.prob (x1, y1) * P.prob (x2, y2) * surjInd y0 y1 y2 := by
              refine Finset.sum_congr rfl fun x0 _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x1 _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y1 _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x2 _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y2 _ => by ring
          _ = margY P y0 * ∑ x1 : Sig, ∑ y1 : Sig, ∑ x2 : Sig, ∑ y2 : Sig,
                P.prob (x1, y1) * P.prob (x2, y2) * surjInd y0 y1 y2 := by
              rw [← Finset.sum_mul]; rfl
          _ = margY P y0 * ∑ y1 : Sig, ∑ x1 : Sig, ∑ x2 : Sig, ∑ y2 : Sig,
                P.prob (x1, y1) * P.prob (x2, y2) * surjInd y0 y1 y2 := by
              rw [Finset.sum_comm]
          _ = ∑ y1 : Sig, margY P y0 * ∑ x1 : Sig, ∑ x2 : Sig, ∑ y2 : Sig,
                P.prob (x1, y1) * P.prob (x2, y2) * surjInd y0 y1 y2 := by
              rw [Finset.mul_sum]
          _ = ∑ y1 : Sig, ∑ y2 : Sig, margY P y0 * margY P y1 * margY P y2 * surjInd y0 y1 y2 := by
              refine Finset.sum_congr rfl fun y1 _ => ?_
              have hinner : ∑ x1 : Sig, ∑ x2 : Sig, ∑ y2 : Sig,
                  P.prob (x1, y1) * P.prob (x2, y2) * surjInd y0 y1 y2 =
                  margY P y1 * ∑ y2 : Sig, margY P y2 * surjInd y0 y1 y2 := by
                calc
                  ∑ x1 : Sig, ∑ x2 : Sig, ∑ y2 : Sig,
                      P.prob (x1, y1) * P.prob (x2, y2) * surjInd y0 y1 y2
                    = ∑ x1 : Sig, P.prob (x1, y1) *
                        ∑ y2 : Sig, (∑ x2 : Sig, P.prob (x2, y2)) * surjInd y0 y1 y2 := by
                      refine Finset.sum_congr rfl fun x1 _ => ?_
                      rw [Finset.sum_comm, Finset.mul_sum]
                      refine Finset.sum_congr rfl fun y2 _ => ?_
                      rw [Finset.sum_mul, Finset.mul_sum]
                      refine Finset.sum_congr rfl fun x2 _ => by ring
                  _ = margY P y1 * ∑ y2 : Sig, margY P y2 * surjInd y0 y1 y2 := by
                      rw [← Finset.sum_mul]; rfl
              rw [hinner, ← mul_assoc, Finset.mul_sum]
              refine Finset.sum_congr rfl fun y2 _ => by ring
    _ = cY P := sum_surjInd_three (margY P)

-- Lemma 3(3)(a): Surjectivity rate.

lemma block_surj_expect (P : CovSignLaw) (r : Rater) {p : Map3 → ℝ}
    (hp1 : ∑ f : Map3, p f = 1) :
    ∑ ξ : BlockObs, blockPMF P p ξ * obsZ r ξ = match r with | .r1 => cX P | .r2 => cY P := by
  have h1 : ∑ H : Map3, ∑ s3 : Sig × Sig, ∑ s4 : Sig × Sig,
      p H * P.prob s3 * P.prob s4 * (1 : ℝ) = 1 := by
    simp only [mul_one]
    calc
      ∑ H : Map3, ∑ s3 : Sig × Sig, ∑ s4 : Sig × Sig, p H * P.prob s3 * P.prob s4
        = ∑ H : Map3, ∑ s3 : Sig × Sig, (p H * P.prob s3) * ∑ s4 : Sig × Sig, P.prob s4 :=
          Finset.sum_congr rfl fun H _ => Finset.sum_congr rfl fun s3 _ =>
            (Finset.mul_sum _ _ _).symm
      _ = ∑ H : Map3, ∑ s3 : Sig × Sig, p H * P.prob s3 := by simp [P.sum_one]
      _ = ∑ H : Map3, p H * ∑ s3 : Sig × Sig, P.prob s3 :=
          Finset.sum_congr rfl fun H _ => (Finset.mul_sum _ _ _).symm
      _ = 1 := by simp [P.sum_one, hp1]
  cases r
  · have hf := blockPMF_factor_012_34 P p
      (fun s0 s1 s2 => surjInd s0.1 s1.1 s2.1) (fun _ _ _ => (1 : ℝ))
    simp only [mul_one] at hf
    change ∑ ξ : BlockObs, blockPMF P p ξ * surjInd (ξ.2 0).1 (ξ.2 1).1 (ξ.2 2).1 = cX P
    calc
      ∑ ξ : BlockObs, blockPMF P p ξ * surjInd (ξ.2 0).1 (ξ.2 1).1 (ξ.2 2).1
        = (∑ s0 : Sig × Sig, ∑ s1 : Sig × Sig, ∑ s2 : Sig × Sig,
            P.prob s0 * P.prob s1 * P.prob s2 * surjInd s0.1 s1.1 s2.1) *
          (∑ H : Map3, ∑ s3 : Sig × Sig, ∑ s4 : Sig × Sig, p H * P.prob s3 * P.prob s4 * 1) := by
          simpa using hf
      _ = cX P := by rw [sum_surj_r1, h1, mul_one]
  · have hf := blockPMF_factor_012_34 P p
      (fun s0 s1 s2 => surjInd s0.2 s1.2 s2.2) (fun _ _ _ => (1 : ℝ))
    simp only [mul_one] at hf
    change ∑ ξ : BlockObs, blockPMF P p ξ * surjInd (ξ.2 0).2 (ξ.2 1).2 (ξ.2 2).2 = cY P
    calc
      ∑ ξ : BlockObs, blockPMF P p ξ * surjInd (ξ.2 0).2 (ξ.2 1).2 (ξ.2 2).2
        = (∑ s0 : Sig × Sig, ∑ s1 : Sig × Sig, ∑ s2 : Sig × Sig,
            P.prob s0 * P.prob s1 * P.prob s2 * surjInd s0.2 s1.2 s2.2) *
          (∑ H : Map3, ∑ s3 : Sig × Sig, ∑ s4 : Sig × Sig, p H * P.prob s3 * P.prob s4 * 1) := by
          simpa using hf
      _ = cY P := by rw [sum_surj_r2, h1, mul_one]

lemma block_surj_expect_ge (P : CovSignLaw) (r : Rater) {p : Map3 → ℝ}
    (hp1 : ∑ f : Map3, p f = 1) :
    cMin P ≤ ∑ ξ : BlockObs, blockPMF P p ξ * obsZ r ξ := by
  rw [block_surj_expect P r hp1]
  cases r
  · exact min_le_left _ _
  · exact min_le_right _ _

-- Lemma 3(3)(b): Pairwise lattice mass on +1/2 and -1/2.

lemma block_diff_mass_pos (P : CovSignLaw) (r : Rater) {p : Map3 → ℝ}
    (hp0 : ∀ f, 0 ≤ p f) (hbij_mass : (1 / 2 : ℝ) ≤ ∑ f ∈ bijFinset, p f)
    {σ₁ σ₂ : Map3} (h1 : Function.Bijective σ₁) (h2 : Function.Bijective σ₂) (hne : σ₁ ≠ σ₂) :
    q0 P ≤ ∑ ξ ∈ Finset.univ.filter (fun ξ : BlockObs => obsW r σ₁ ξ - obsW r σ₂ ξ = 1 / 2),
      blockPMF P p ξ := by
  let e1 := Equiv.ofBijective σ₁ h1
  let e2 := Equiv.ofBijective σ₂ h2
  have hex : ∃ sStar : Sig, e1.symm sStar ≠ e2.symm sStar := by
    by_contra hall
    push_neg at hall
    apply hne
    funext x
    have h1x : e1.symm (σ₁ x) = e2.symm (σ₁ x) := hall (σ₁ x)
    have h2x : x = e2.symm (σ₁ x) := by simpa [e1] using h1x
    have h3x : σ₂ x = σ₁ x := by
      calc σ₂ x = e2 x := rfl
        _ = e2 (e2.symm (σ₁ x)) := congrArg e2 h2x
        _ = σ₁ x := e2.apply_symm_apply (σ₁ x)
    exact h3x.symm
  rcases hex with ⟨sStar, hsStar⟩
  let u1 : Sig := e1.symm sStar
  let u2 : Sig := e2.symm sStar
  have hσ1_u1 : σ₁ u1 = sStar := e1.apply_symm_apply sStar
  have hσ2_u2 : σ₂ u2 = sStar := e2.apply_symm_apply sStar
  have hσ1_u2 : σ₁ u2 ≠ sStar := by
    intro h
    apply hsStar
    have := h1.1 (hσ1_u1.trans h.symm)
    exact this
  have hσ2_u1 : σ₂ u1 ≠ sStar := by
    intro h
    apply hsStar
    have := h2.1 (h.trans hσ2_u2.symm)
    exact this
  cases r
  · -- r = .r1
    let good34 : Map3 → (Sig × Sig) → (Sig × Sig) → ℝ := fun H s3 s4 =>
      if Function.Bijective H ∧ H s3.2 = sStar ∧ s3.1 = u1 ∧ s4.1 = u2 then 1 else 0
    have hle_ind : ∀ ξ : BlockObs,
        obsZ .r1 ξ * good34 ξ.1 (ξ.2 3) (ξ.2 4) ≤
          if obsW .r1 σ₁ ξ - obsW .r1 σ₂ ξ = 1 / 2 then 1 else 0 := by
      intro ξ
      unfold good34
      by_cases hcond : Function.Bijective ξ.1 ∧ ξ.1 (ξ.2 3).2 = sStar ∧
          (ξ.2 3).1 = u1 ∧ (ξ.2 4).1 = u2
      · rcases hcond with ⟨hH, hHs, hx3, hx4⟩
        rw [if_pos ⟨hH, hHs, hx3, hx4⟩, mul_one]
        rcases obsZ_values .r1 ξ with hZ | hZ
        · rw [hZ]; split_ifs <;> norm_num
        · rw [hZ]
          have hdiff : obsW .r1 σ₁ ξ - obsW .r1 σ₂ ξ = 1 / 2 := by
            rw [obsW_sub_bij_eq .r1 h1 h2 ξ, hZ]
            dsimp only [obsCA]
            rw [hHs, hx3, hx4, hσ1_u1, hσ2_u2, if_pos rfl, if_neg hσ1_u2,
              if_neg hσ2_u1]
            norm_num
          rw [if_pos hdiff]
      · rw [if_neg hcond, mul_zero]
        split_ifs <;> norm_num
    have hlower :
        (∑ s0 : Sig × Sig, ∑ s1 : Sig × Sig, ∑ s2 : Sig × Sig,
          P.prob s0 * P.prob s1 * P.prob s2 * surjInd s0.1 s1.1 s2.1) *
        (∑ H : Map3, ∑ s3 : Sig × Sig, ∑ s4 : Sig × Sig,
          p H * P.prob s3 * P.prob s4 * good34 H s3 s4) ≤
        ∑ ξ ∈ Finset.univ.filter (fun ξ : BlockObs => obsW .r1 σ₁ ξ - obsW .r1 σ₂ ξ = 1 / 2),
          blockPMF P p ξ := by
      rw [← blockPMF_factor_012_34 P p (fun s0 s1 s2 => surjInd s0.1 s1.1 s2.1) good34]
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun ξ _ => ?_
      have hnn := blockPMF_nonneg P hp0 ξ
      have := mul_le_mul_of_nonneg_left (hle_ind ξ) hnn
      simpa [mul_ite, mul_one, mul_zero] using this
    have hpart34 : (1 / 2 : ℝ) * pMin P * pMin P ≤
        ∑ H : Map3, ∑ s3 : Sig × Sig, ∑ s4 : Sig × Sig,
          p H * P.prob s3 * P.prob s4 * good34 H s3 s4 := by
      have hterm : ∀ H ∈ bijFinset,
          p H * pMin P * pMin P ≤
            ∑ s3 : Sig × Sig, ∑ s4 : Sig × Sig,
              p H * P.prob s3 * P.prob s4 * good34 H s3 s4 := by
        intro H hH
        have hHbij := mem_bijFinset.1 hH
        let eH := Equiv.ofBijective H hHbij
        let y3 : Sig := eH.symm sStar
        have hHy3 : H y3 = sStar := eH.apply_symm_apply sStar
        have hsingle : p H * P.prob (u1, y3) * P.prob (u2, 0) * good34 H (u1, y3) (u2, 0) ≤
            ∑ s3 : Sig × Sig, ∑ s4 : Sig × Sig,
              p H * P.prob s3 * P.prob s4 * good34 H s3 s4 := by
          have hnn : ∀ s3 s4 : Sig × Sig, 0 ≤ p H * P.prob s3 * P.prob s4 * good34 H s3 s4 := by
            intro s3 s4
            have hg : 0 ≤ good34 H s3 s4 := by unfold good34; split_ifs <;> norm_num
            exact mul_nonneg (mul_nonneg (mul_nonneg (hp0 H) (le_of_lt (P.pos s3)))
              (le_of_lt (P.pos s4))) hg
          have h1s := Finset.single_le_sum (f := fun s4 : Sig × Sig =>
            p H * P.prob (u1, y3) * P.prob s4 * good34 H (u1, y3) s4)
            (fun s4 _ => hnn (u1, y3) s4) (Finset.mem_univ (u2, 0))
          have h2s := Finset.single_le_sum (f := fun s3 : Sig × Sig =>
            ∑ s4 : Sig × Sig, p H * P.prob s3 * P.prob s4 * good34 H s3 s4)
            (fun s3 _ => Finset.sum_nonneg fun s4 _ => hnn s3 s4) (Finset.mem_univ (u1, y3))
          exact h1s.trans h2s
        have hgood1 : good34 H (u1, y3) (u2, 0) = 1 := by
          dsimp only [good34]
          rw [if_pos ⟨hHbij, hHy3, rfl, rfl⟩]
        rw [hgood1, mul_one] at hsingle
        have hp1 : pMin P ≤ P.prob (u1, y3) := pMin_le_prob P (u1, y3)
        have hp2 : pMin P ≤ P.prob (u2, 0) := pMin_le_prob P (u2, 0)
        have hp0' := hp0 H
        have hpm := le_of_lt (pMin_pos P)
        nlinarith [mul_le_mul_of_nonneg_left hp1 hp0',
          mul_le_mul_of_nonneg_left hp2 (mul_nonneg hp0' (le_of_lt (P.pos (u1, y3))))]
      calc
        (1 / 2 : ℝ) * pMin P * pMin P
          ≤ (∑ H ∈ bijFinset, p H) * pMin P * pMin P := by
            have hsq : 0 ≤ pMin P * pMin P := mul_nonneg (le_of_lt (pMin_pos P)) (le_of_lt (pMin_pos P))
            nlinarith
        _ = ∑ H ∈ bijFinset, p H * pMin P * pMin P := by
            rw [Finset.sum_mul, Finset.sum_mul]
        _ ≤ ∑ H ∈ bijFinset, ∑ s3 : Sig × Sig, ∑ s4 : Sig × Sig,
              p H * P.prob s3 * P.prob s4 * good34 H s3 s4 :=
            Finset.sum_le_sum hterm
        _ ≤ ∑ H : Map3, ∑ s3 : Sig × Sig, ∑ s4 : Sig × Sig,
              p H * P.prob s3 * P.prob s4 * good34 H s3 s4 := by
            refine Finset.sum_le_univ_sum_of_nonneg fun H =>
              Finset.sum_nonneg fun s3 _ => Finset.sum_nonneg fun s4 _ => ?_
            have hg : 0 ≤ good34 H s3 s4 := by unfold good34; split_ifs <;> norm_num
            exact mul_nonneg (mul_nonneg (mul_nonneg (hp0 H) (le_of_lt (P.pos s3)))
              (le_of_lt (P.pos s4))) hg
    rw [sum_surj_r1] at hlower
    have hcge : cMin P ≤ cX P := min_le_left _ _
    have hqeq : q0 P = cMin P * ((1 / 2 : ℝ) * pMin P * pMin P) := by unfold q0; ring
    rw [hqeq]
    have hnn34 : 0 ≤ (1 / 2 : ℝ) * pMin P * pMin P := by
      have := pMin_pos P; positivity
    exact (mul_le_mul hcge hpart34 hnn34 (le_of_lt (cX_pos P))).trans hlower
  · -- r = .r2
    let good34 : Map3 → (Sig × Sig) → (Sig × Sig) → ℝ := fun H s3 s4 =>
      if Function.Bijective H ∧ H s3.1 = sStar ∧ s3.2 = u1 ∧ s4.2 = u2 then 1 else 0
    have hle_ind : ∀ ξ : BlockObs,
        obsZ .r2 ξ * good34 ξ.1 (ξ.2 3) (ξ.2 4) ≤
          if obsW .r2 σ₁ ξ - obsW .r2 σ₂ ξ = 1 / 2 then 1 else 0 := by
      intro ξ
      unfold good34
      by_cases hcond : Function.Bijective ξ.1 ∧ ξ.1 (ξ.2 3).1 = sStar ∧
          (ξ.2 3).2 = u1 ∧ (ξ.2 4).2 = u2
      · rcases hcond with ⟨hH, hHs, hy3, hy4⟩
        rw [if_pos ⟨hH, hHs, hy3, hy4⟩, mul_one]
        rcases obsZ_values .r2 ξ with hZ | hZ
        · rw [hZ]; split_ifs <;> norm_num
        · rw [hZ]
          have hdiff : obsW .r2 σ₁ ξ - obsW .r2 σ₂ ξ = 1 / 2 := by
            rw [obsW_sub_bij_eq .r2 h1 h2 ξ, hZ]
            dsimp only [obsCA]
            rw [hHs, hy3, hy4, hσ1_u1, hσ2_u2, if_pos rfl, if_neg hσ1_u2,
              if_neg hσ2_u1]
            norm_num
          rw [if_pos hdiff]
      · rw [if_neg hcond, mul_zero]
        split_ifs <;> norm_num
    have hlower :
        (∑ s0 : Sig × Sig, ∑ s1 : Sig × Sig, ∑ s2 : Sig × Sig,
          P.prob s0 * P.prob s1 * P.prob s2 * surjInd s0.2 s1.2 s2.2) *
        (∑ H : Map3, ∑ s3 : Sig × Sig, ∑ s4 : Sig × Sig,
          p H * P.prob s3 * P.prob s4 * good34 H s3 s4) ≤
        ∑ ξ ∈ Finset.univ.filter (fun ξ : BlockObs => obsW .r2 σ₁ ξ - obsW .r2 σ₂ ξ = 1 / 2),
          blockPMF P p ξ := by
      rw [← blockPMF_factor_012_34 P p (fun s0 s1 s2 => surjInd s0.2 s1.2 s2.2) good34]
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun ξ _ => ?_
      have hnn := blockPMF_nonneg P hp0 ξ
      have := mul_le_mul_of_nonneg_left (hle_ind ξ) hnn
      simpa [mul_ite, mul_one, mul_zero] using this
    have hpart34 : (1 / 2 : ℝ) * pMin P * pMin P ≤
        ∑ H : Map3, ∑ s3 : Sig × Sig, ∑ s4 : Sig × Sig,
          p H * P.prob s3 * P.prob s4 * good34 H s3 s4 := by
      have hterm : ∀ H ∈ bijFinset,
          p H * pMin P * pMin P ≤
            ∑ s3 : Sig × Sig, ∑ s4 : Sig × Sig,
              p H * P.prob s3 * P.prob s4 * good34 H s3 s4 := by
        intro H hH
        have hHbij := mem_bijFinset.1 hH
        let eH := Equiv.ofBijective H hHbij
        let x3 : Sig := eH.symm sStar
        have hHx3 : H x3 = sStar := eH.apply_symm_apply sStar
        have hsingle : p H * P.prob (x3, u1) * P.prob (0, u2) * good34 H (x3, u1) (0, u2) ≤
            ∑ s3 : Sig × Sig, ∑ s4 : Sig × Sig,
              p H * P.prob s3 * P.prob s4 * good34 H s3 s4 := by
          have hnn : ∀ s3 s4 : Sig × Sig, 0 ≤ p H * P.prob s3 * P.prob s4 * good34 H s3 s4 := by
            intro s3 s4
            have hg : 0 ≤ good34 H s3 s4 := by unfold good34; split_ifs <;> norm_num
            exact mul_nonneg (mul_nonneg (mul_nonneg (hp0 H) (le_of_lt (P.pos s3)))
              (le_of_lt (P.pos s4))) hg
          have h1s := Finset.single_le_sum (f := fun s4 : Sig × Sig =>
            p H * P.prob (x3, u1) * P.prob s4 * good34 H (x3, u1) s4)
            (fun s4 _ => hnn (x3, u1) s4) (Finset.mem_univ (0, u2))
          have h2s := Finset.single_le_sum (f := fun s3 : Sig × Sig =>
            ∑ s4 : Sig × Sig, p H * P.prob s3 * P.prob s4 * good34 H s3 s4)
            (fun s3 _ => Finset.sum_nonneg fun s4 _ => hnn s3 s4) (Finset.mem_univ (x3, u1))
          exact h1s.trans h2s
        have hgood1 : good34 H (x3, u1) (0, u2) = 1 := by
          dsimp only [good34]
          rw [if_pos ⟨hHbij, hHx3, rfl, rfl⟩]
        rw [hgood1, mul_one] at hsingle
        have hp1 : pMin P ≤ P.prob (x3, u1) := pMin_le_prob P (x3, u1)
        have hp2 : pMin P ≤ P.prob (0, u2) := pMin_le_prob P (0, u2)
        have hp0' := hp0 H
        have hpm := le_of_lt (pMin_pos P)
        nlinarith [mul_le_mul_of_nonneg_left hp1 hp0',
          mul_le_mul_of_nonneg_left hp2 (mul_nonneg hp0' (le_of_lt (P.pos (x3, u1))))]
      calc
        (1 / 2 : ℝ) * pMin P * pMin P
          ≤ (∑ H ∈ bijFinset, p H) * pMin P * pMin P := by
            have hsq : 0 ≤ pMin P * pMin P := mul_nonneg (le_of_lt (pMin_pos P)) (le_of_lt (pMin_pos P))
            nlinarith
        _ = ∑ H ∈ bijFinset, p H * pMin P * pMin P := by
            rw [Finset.sum_mul, Finset.sum_mul]
        _ ≤ ∑ H ∈ bijFinset, ∑ s3 : Sig × Sig, ∑ s4 : Sig × Sig,
              p H * P.prob s3 * P.prob s4 * good34 H s3 s4 :=
            Finset.sum_le_sum hterm
        _ ≤ ∑ H : Map3, ∑ s3 : Sig × Sig, ∑ s4 : Sig × Sig,
              p H * P.prob s3 * P.prob s4 * good34 H s3 s4 := by
            refine Finset.sum_le_univ_sum_of_nonneg fun H =>
              Finset.sum_nonneg fun s3 _ => Finset.sum_nonneg fun s4 _ => ?_
            have hg : 0 ≤ good34 H s3 s4 := by unfold good34; split_ifs <;> norm_num
            exact mul_nonneg (mul_nonneg (mul_nonneg (hp0 H) (le_of_lt (P.pos s3)))
              (le_of_lt (P.pos s4))) hg
    rw [sum_surj_r2] at hlower
    have hcge : cMin P ≤ cY P := min_le_right _ _
    have hqeq : q0 P = cMin P * ((1 / 2 : ℝ) * pMin P * pMin P) := by unfold q0; ring
    rw [hqeq]
    have hnn34 : 0 ≤ (1 / 2 : ℝ) * pMin P * pMin P := by
      have := pMin_pos P; positivity
    exact (mul_le_mul hcge hpart34 hnn34 (le_of_lt (cY_pos P))).trans hlower

lemma block_diff_mass_neg (P : CovSignLaw) (r : Rater) {p : Map3 → ℝ}
    (hp0 : ∀ f, 0 ≤ p f) (hbij_mass : (1 / 2 : ℝ) ≤ ∑ f ∈ bijFinset, p f)
    {σ₁ σ₂ : Map3} (h1 : Function.Bijective σ₁) (h2 : Function.Bijective σ₂) (hne : σ₁ ≠ σ₂) :
    q0 P ≤ ∑ ξ ∈ Finset.univ.filter (fun ξ : BlockObs => obsW r σ₁ ξ - obsW r σ₂ ξ = -(1 / 2)),
      blockPMF P p ξ := by
  have hswap := block_diff_mass_pos P r hp0 hbij_mass h2 h1 (Ne.symm hne)
  have hfilt : Finset.univ.filter (fun ξ : BlockObs => obsW r σ₂ ξ - obsW r σ₁ ξ = 1 / 2) =
      Finset.univ.filter (fun ξ : BlockObs => obsW r σ₁ ξ - obsW r σ₂ ξ = -(1 / 2)) := by
    ext ξ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> intro h <;> linarith
  rwa [hfilt] at hswap

-- Lemma 3(3)(c): Lock-in drift >= 2 * delta0.

private lemma sum_ca_r1 (P : CovSignLaw) (f g : Map3) :
    ∑ s3 : Sig × Sig, ∑ s4 : Sig × Sig,
      P.prob s3 * P.prob s4 *
        ((if f s3.1 = g s3.2 then (1 : ℝ) else 0) - (if f s4.1 = g s3.2 then (1 : ℝ) else 0)) =
      caPayoff P f g := by
  have hsplit :
      ∑ s3 : Sig × Sig, ∑ s4 : Sig × Sig,
        P.prob s3 * P.prob s4 *
          ((if f s3.1 = g s3.2 then (1 : ℝ) else 0) - (if f s4.1 = g s3.2 then (1 : ℝ) else 0)) =
      (∑ s3 : Sig × Sig, ∑ s4 : Sig × Sig,
        P.prob s3 * P.prob s4 * (if f s3.1 = g s3.2 then (1 : ℝ) else 0)) -
      (∑ s3 : Sig × Sig, ∑ s4 : Sig × Sig,
        P.prob s3 * P.prob s4 * (if f s4.1 = g s3.2 then (1 : ℝ) else 0)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [hsplit]
  have hA : ∑ s3 : Sig × Sig, ∑ s4 : Sig × Sig,
      P.prob s3 * P.prob s4 * (if f s3.1 = g s3.2 then (1 : ℝ) else 0) =
      ∑ i : Sig, ∑ j : Sig, P.prob (i, j) * (if f i = g j then (1 : ℝ) else 0) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    calc
      ∑ s4 : Sig × Sig, P.prob (i, j) * P.prob s4 * (if f i = g j then (1 : ℝ) else 0)
        = (P.prob (i, j) * (if f i = g j then (1 : ℝ) else 0)) * ∑ s4 : Sig × Sig, P.prob s4 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s4 _ => by ring
      _ = P.prob (i, j) * (if f i = g j then (1 : ℝ) else 0) := by rw [P.sum_one, mul_one]
  have hB : ∑ s3 : Sig × Sig, ∑ s4 : Sig × Sig,
      P.prob s3 * P.prob s4 * (if f s4.1 = g s3.2 then (1 : ℝ) else 0) =
      ∑ i : Sig, ∑ j : Sig, margX P i * margY P j * (if f i = g j then (1 : ℝ) else 0) := by
    simp_rw [Fintype.sum_prod_type]
    calc
      ∑ x3 : Sig, ∑ y3 : Sig, ∑ x4 : Sig, ∑ y4 : Sig,
          P.prob (x3, y3) * P.prob (x4, y4) * (if f x4 = g y3 then (1 : ℝ) else 0)
        = ∑ y3 : Sig, ∑ x3 : Sig, ∑ x4 : Sig, ∑ y4 : Sig,
            P.prob (x3, y3) * P.prob (x4, y4) * (if f x4 = g y3 then (1 : ℝ) else 0) :=
          Finset.sum_comm
      _ = ∑ y3 : Sig, ∑ x4 : Sig, margX P x4 * margY P y3 * (if f x4 = g y3 then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun y3 _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x4 _ => ?_
          calc
            ∑ x3 : Sig, ∑ y4 : Sig,
                P.prob (x3, y3) * P.prob (x4, y4) * (if f x4 = g y3 then (1 : ℝ) else 0)
              = (∑ x3 : Sig, P.prob (x3, y3)) *
                ((∑ y4 : Sig, P.prob (x4, y4)) * (if f x4 = g y3 then (1 : ℝ) else 0)) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun x3 _ => ?_
                rw [Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun y4 _ => by ring
            _ = margX P x4 * margY P y3 * (if f x4 = g y3 then (1 : ℝ) else 0) := by
                unfold margX margY; ring
      _ = ∑ i : Sig, ∑ j : Sig, margX P i * margY P j * (if f i = g j then (1 : ℝ) else 0) :=
          Finset.sum_comm
  rw [hA, hB]
  unfold caPayoff covMat
  simp_rw [sub_mul, Finset.sum_sub_distrib]

private lemma sum_ca_r2 (P : CovSignLaw) (f g : Map3) :
    ∑ s3 : Sig × Sig, ∑ s4 : Sig × Sig,
      P.prob s3 * P.prob s4 *
        ((if g s3.2 = f s3.1 then (1 : ℝ) else 0) - (if g s4.2 = f s3.1 then (1 : ℝ) else 0)) =
      caPayoff P f g := by
  have hsplit :
      ∑ s3 : Sig × Sig, ∑ s4 : Sig × Sig,
        P.prob s3 * P.prob s4 *
          ((if g s3.2 = f s3.1 then (1 : ℝ) else 0) - (if g s4.2 = f s3.1 then (1 : ℝ) else 0)) =
      (∑ s3 : Sig × Sig, ∑ s4 : Sig × Sig,
        P.prob s3 * P.prob s4 * (if f s3.1 = g s3.2 then (1 : ℝ) else 0)) -
      (∑ s3 : Sig × Sig, ∑ s4 : Sig × Sig,
        P.prob s3 * P.prob s4 * (if f s3.1 = g s4.2 then (1 : ℝ) else 0)) := by
    simp_rw [eq_comm (a := g _), mul_sub, Finset.sum_sub_distrib]
  rw [hsplit]
  have hA : ∑ s3 : Sig × Sig, ∑ s4 : Sig × Sig,
      P.prob s3 * P.prob s4 * (if f s3.1 = g s3.2 then (1 : ℝ) else 0) =
      ∑ i : Sig, ∑ j : Sig, P.prob (i, j) * (if f i = g j then (1 : ℝ) else 0) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    calc
      ∑ s4 : Sig × Sig, P.prob (i, j) * P.prob s4 * (if f i = g j then (1 : ℝ) else 0)
        = (P.prob (i, j) * (if f i = g j then (1 : ℝ) else 0)) * ∑ s4 : Sig × Sig, P.prob s4 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s4 _ => by ring
      _ = P.prob (i, j) * (if f i = g j then (1 : ℝ) else 0) := by rw [P.sum_one, mul_one]
  have hB : ∑ s3 : Sig × Sig, ∑ s4 : Sig × Sig,
      P.prob s3 * P.prob s4 * (if f s3.1 = g s4.2 then (1 : ℝ) else 0) =
      ∑ i : Sig, ∑ j : Sig, margX P i * margY P j * (if f i = g j then (1 : ℝ) else 0) := by
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x3 _ => ?_
    calc
      ∑ y3 : Sig, ∑ x4 : Sig, ∑ y4 : Sig,
          P.prob (x3, y3) * P.prob (x4, y4) * (if f x3 = g y4 then (1 : ℝ) else 0)
        = ∑ y3 : Sig, ∑ y4 : Sig, ∑ x4 : Sig,
            P.prob (x3, y3) * P.prob (x4, y4) * (if f x3 = g y4 then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun y3 _ => Finset.sum_comm
      _ = ∑ y4 : Sig, ∑ y3 : Sig, ∑ x4 : Sig,
            P.prob (x3, y3) * P.prob (x4, y4) * (if f x3 = g y4 then (1 : ℝ) else 0) :=
          Finset.sum_comm
      _ = ∑ y4 : Sig, margX P x3 * margY P y4 * (if f x3 = g y4 then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun y4 _ => ?_
          calc
            ∑ y3 : Sig, ∑ x4 : Sig,
                P.prob (x3, y3) * P.prob (x4, y4) * (if f x3 = g y4 then (1 : ℝ) else 0)
              = (∑ y3 : Sig, P.prob (x3, y3)) *
                ((∑ x4 : Sig, P.prob (x4, y4)) * (if f x3 = g y4 then (1 : ℝ) else 0)) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun y3 _ => ?_
                rw [Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun x4 _ => by ring
            _ = margX P x3 * margY P y4 * (if f x3 = g y4 then (1 : ℝ) else 0) := by
                unfold margX margY; ring
  rw [hA, hB]
  unfold caPayoff covMat
  simp_rw [sub_mul, Finset.sum_sub_distrib]

theorem block_lockin_drift (P : CovSignLaw) (r : Rater) {p : Map3 → ℝ}
    (hp0 : ∀ f, 0 ≤ p f) (hp1 : ∑ f : Map3, p f = 1)
    {πs : Map3} (hπs : Function.Bijective πs) (hp_pi : 1 - eps0 P ≤ p πs)
    {h : Map3} (hne : h ≠ πs) :
    2 * delta0 P ≤ ∑ ξ : BlockObs, blockPMF P p ξ * (obsW r πs ξ - obsW r h ξ) := by
  by_cases hbij : Function.Bijective h
  · -- Both πs and h are bijections.
    have hrew : ∀ ξ : BlockObs,
        obsW r πs ξ - obsW r h ξ =
          obsZ r ξ * ((1 / 4 : ℝ) * (obsCA r πs ξ - obsCA r h ξ)) := by
      intro ξ
      rw [obsW_sub_bij_eq r hπs hbij ξ]
      ring
    simp_rw [hrew]
    -- Helper bounding the mixture over H : Map3 given gap >= gamma0 at H = πs and >= -2 elsewhere.
    have hmix_bound : ∀ d : Map3 → ℝ,
        gamma0 P ≤ d πs → (∀ H : Map3, -2 ≤ d H) →
        gamma0 P / 2 ≤ ∑ H : Map3, p H * d H := by
      intro d hd_pi hd_all
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ πs)]
      have hrest : -2 * (1 - p πs) ≤ ∑ H ∈ Finset.univ.erase πs, p H * d H := by
        have hsum_erase : ∑ H ∈ Finset.univ.erase πs, p H = 1 - p πs := by
          have := Finset.add_sum_erase Finset.univ p (Finset.mem_univ πs)
          linarith
        calc
          -2 * (1 - p πs) = ∑ H ∈ Finset.univ.erase πs, p H * (-2 : ℝ) := by
            rw [← Finset.sum_mul, hsum_erase]; ring
          _ ≤ ∑ H ∈ Finset.univ.erase πs, p H * d H :=
            Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left (hd_all H) (hp0 H)
      have hp_pi_ge : p πs * gamma0 P ≥ (1 - eps0 P) * gamma0 P :=
        mul_le_mul_of_nonneg_right hp_pi (le_of_lt (gamma0_pos P))
      have hpi_term : p πs * gamma0 P ≤ p πs * d πs :=
        mul_le_mul_of_nonneg_left hd_pi (hp0 πs)
      have heps_eq : (1 - eps0 P) * gamma0 P - 2 * eps0 P = gamma0 P / 2 := by
        unfold eps0
        have hden : gamma0 P + 2 ≠ 0 := by linarith [gamma0_pos P]
        field_simp [hden]
        ring
      linarith
    cases r
    · have hfac := blockPMF_factor_012_34 P p
        (fun s0 s1 s2 => surjInd s0.1 s1.1 s2.1)
        (fun H s3 s4 => (1 / 4 : ℝ) *
          (((if πs s3.1 = H s3.2 then (1 : ℝ) else 0) - (if πs s4.1 = H s3.2 then (1 : ℝ) else 0)) -
           ((if h s3.1 = H s3.2 then (1 : ℝ) else 0) - (if h s4.1 = H s3.2 then (1 : ℝ) else 0))))
      have hLHS : ∑ ξ : BlockObs,
          blockPMF P p ξ * (obsZ .r1 ξ * ((1 / 4 : ℝ) * (obsCA .r1 πs ξ - obsCA .r1 h ξ))) =
          cX P * ((1 / 4 : ℝ) * ∑ H : Map3, p H * (caPayoff P πs H - caPayoff P h H)) := by
        dsimp only [obsZ, obsCA]
        rw [hfac, sum_surj_r1]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun H _ => ?_
        have hca_diff :
            ∑ s3 : Sig × Sig, ∑ s4 : Sig × Sig,
              p H * P.prob s3 * P.prob s4 *
                ((1 / 4 : ℝ) *
                  (((if πs s3.1 = H s3.2 then (1 : ℝ) else 0) - (if πs s4.1 = H s3.2 then (1 : ℝ) else 0)) -
                   ((if h s3.1 = H s3.2 then (1 : ℝ) else 0) - (if h s4.1 = H s3.2 then (1 : ℝ) else 0)))) =
            (1 / 4 : ℝ) * p H * (caPayoff P πs H - caPayoff P h H) := by
          have h1 := sum_ca_r1 P πs H
          have h2 := sum_ca_r1 P h H
          have hpull :
              ∑ s3 : Sig × Sig, ∑ s4 : Sig × Sig,
                p H * P.prob s3 * P.prob s4 *
                  ((1 / 4 : ℝ) *
                    (((if πs s3.1 = H s3.2 then (1 : ℝ) else 0) - (if πs s4.1 = H s3.2 then (1 : ℝ) else 0)) -
                     ((if h s3.1 = H s3.2 then (1 : ℝ) else 0) - (if h s4.1 = H s3.2 then (1 : ℝ) else 0)))) =
              ((1 / 4 : ℝ) * p H) *
                ((∑ s3 : Sig × Sig, ∑ s4 : Sig × Sig, P.prob s3 * P.prob s4 *
                    ((if πs s3.1 = H s3.2 then (1 : ℝ) else 0) - (if πs s4.1 = H s3.2 then (1 : ℝ) else 0))) -
                 (∑ s3 : Sig × Sig, ∑ s4 : Sig × Sig, P.prob s3 * P.prob s4 *
                    ((if h s3.1 = H s3.2 then (1 : ℝ) else 0) - (if h s4.1 = H s3.2 then (1 : ℝ) else 0)))) := by
            simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s3 _ => ?_
            refine Finset.sum_congr rfl fun s4 _ => by ring
          rw [hpull, h1, h2]
        rw [hca_diff]; ring
      rw [hLHS]
      have hmix := hmix_bound (fun H => caPayoff P πs H - caPayoff P h H)
        (caPayoff_gap_left P hπs hbij hne)
        (fun H => by
          have h1 := (abs_le.1 (caPayoff_abs_le_one P πs H)).1
          have h2 := (abs_le.1 (caPayoff_abs_le_one P h H)).2
          linarith)
      have hcge : cMin P ≤ cX P := min_le_left _ _
      have hg_pos := gamma0_pos P
      have hc_pos := cMin_pos P
      unfold delta0
      nlinarith
    · have hfac := blockPMF_factor_012_34 P p
        (fun s0 s1 s2 => surjInd s0.2 s1.2 s2.2)
        (fun H s3 s4 => (1 / 4 : ℝ) *
          (((if πs s3.2 = H s3.1 then (1 : ℝ) else 0) - (if πs s4.2 = H s3.1 then (1 : ℝ) else 0)) -
           ((if h s3.2 = H s3.1 then (1 : ℝ) else 0) - (if h s4.2 = H s3.1 then (1 : ℝ) else 0))))
      have hLHS : ∑ ξ : BlockObs,
          blockPMF P p ξ * (obsZ .r2 ξ * ((1 / 4 : ℝ) * (obsCA .r2 πs ξ - obsCA .r2 h ξ))) =
          cY P * ((1 / 4 : ℝ) * ∑ H : Map3, p H * (caPayoff P H πs - caPayoff P H h)) := by
        dsimp only [obsZ, obsCA]
        rw [hfac, sum_surj_r2]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun H _ => ?_
        have hca_diff :
            ∑ s3 : Sig × Sig, ∑ s4 : Sig × Sig,
              p H * P.prob s3 * P.prob s4 *
                ((1 / 4 : ℝ) *
                  (((if πs s3.2 = H s3.1 then (1 : ℝ) else 0) - (if πs s4.2 = H s3.1 then (1 : ℝ) else 0)) -
                   ((if h s3.2 = H s3.1 then (1 : ℝ) else 0) - (if h s4.2 = H s3.1 then (1 : ℝ) else 0)))) =
            (1 / 4 : ℝ) * p H * (caPayoff P H πs - caPayoff P H h) := by
          have h1 := sum_ca_r2 P H πs
          have h2 := sum_ca_r2 P H h
          have hpull :
              ∑ s3 : Sig × Sig, ∑ s4 : Sig × Sig,
                p H * P.prob s3 * P.prob s4 *
                  ((1 / 4 : ℝ) *
                    (((if πs s3.2 = H s3.1 then (1 : ℝ) else 0) - (if πs s4.2 = H s3.1 then (1 : ℝ) else 0)) -
                     ((if h s3.2 = H s3.1 then (1 : ℝ) else 0) - (if h s4.2 = H s3.1 then (1 : ℝ) else 0)))) =
              ((1 / 4 : ℝ) * p H) *
                ((∑ s3 : Sig × Sig, ∑ s4 : Sig × Sig, P.prob s3 * P.prob s4 *
                    ((if πs s3.2 = H s3.1 then (1 : ℝ) else 0) - (if πs s4.2 = H s3.1 then (1 : ℝ) else 0))) -
                 (∑ s3 : Sig × Sig, ∑ s4 : Sig × Sig, P.prob s3 * P.prob s4 *
                    ((if h s3.2 = H s3.1 then (1 : ℝ) else 0) - (if h s4.2 = H s3.1 then (1 : ℝ) else 0)))) := by
            simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s3 _ => ?_
            refine Finset.sum_congr rfl fun s4 _ => by ring
          rw [hpull, h1, h2]
        rw [hca_diff]; ring
      rw [hLHS]
      have hmix := hmix_bound (fun H => caPayoff P H πs - caPayoff P H h)
        (caPayoff_gap_right P hπs hbij hne)
        (fun H => by
          have h1 := (abs_le.1 (caPayoff_abs_le_one P H πs)).1
          have h2 := (abs_le.1 (caPayoff_abs_le_one P H h)).2
          linarith)
      have hcge : cMin P ≤ cY P := min_le_right _ _
      have hg_pos := gamma0_pos P
      have hc_pos := cMin_pos P
      unfold delta0
      nlinarith
  · -- h is not a bijection: pathwise dominance >= (1/4) * obsZ.
    have hstep : (1 / 4 : ℝ) * ∑ ξ : BlockObs, blockPMF P p ξ * obsZ r ξ ≤
        ∑ ξ : BlockObs, blockPMF P p ξ * (obsW r πs ξ - obsW r h ξ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ξ _ => ?_
      have h1 := obsW_sub_nonbij_ge r hπs hbij ξ
      have hnn := blockPMF_nonneg P hp0 ξ
      nlinarith
    have hsurj := block_surj_expect_ge P r hp1
    have hdel := delta0_lt_cMin_div_eight P
    linarith

end PeerPrediction586
end FrontierRL

namespace FrontierRL
namespace PeerPrediction586

open Finset Function MeasureTheory Preorder ProbabilityTheory
open scoped ENNReal BigOperators

-- ============================================================================
-- Section 15: Fourth-Root Helper and Lemma 7 (Growth Bounds & Thresholds)
-- ============================================================================

noncomputable def qrt (x : ℝ) : ℝ := Real.sqrt (Real.sqrt x)

lemma qrt_nonneg (x : ℝ) : 0 ≤ qrt x := Real.sqrt_nonneg _

lemma qrt_pos {x : ℝ} (hx : 0 < x) : 0 < qrt x :=
  Real.sqrt_pos.2 (Real.sqrt_pos.2 hx)

lemma qrt_sq (x : ℝ) : (qrt x) ^ 2 = Real.sqrt x :=
  Real.sq_sqrt (Real.sqrt_nonneg x)

lemma qrt_pow_four {x : ℝ} (hx : 0 ≤ x) : (qrt x) ^ 4 = x := by
  have h1 : (qrt x) ^ 4 = ((qrt x) ^ 2) ^ 2 := by ring
  rw [h1, qrt_sq x, Real.sq_sqrt hx]

lemma qrt_eq_rpow {x : ℝ} (hx : 0 ≤ x) : qrt x = x ^ ((1 : ℝ) / 4) := by
  unfold qrt
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  norm_num

lemma le_qrt_of_pow_four_le {a x : ℝ} (ha : 0 ≤ a) (h : a ^ 4 ≤ x) :
    a ≤ qrt x := by
  have hsq : (a ^ 2) ^ 2 ≤ x := by nlinarith [show (a ^ 2) ^ 2 = a ^ 4 by ring]
  have h1 : a ^ 2 ≤ Real.sqrt x := by
    rw [← Real.sqrt_sq (sq_nonneg a)]
    exact Real.sqrt_le_sqrt hsq
  rw [← Real.sqrt_sq ha]
  exact Real.sqrt_le_sqrt h1

lemma one_le_qrt {x : ℝ} (hx : 1 ≤ x) : 1 ≤ qrt x := by
  apply le_qrt_of_pow_four_le (by norm_num)
  norm_num
  exact hx

lemma qrt_mul_sqrt_eq {x : ℝ} (hx : 0 ≤ x) : qrt x * (qrt x * Real.sqrt x) = x := by
  have h1 : qrt x * qrt x = Real.sqrt x := by
    rw [← sq]; exact qrt_sq x
  calc
    qrt x * (qrt x * Real.sqrt x) = (qrt x * qrt x) * Real.sqrt x := by ring
    _ = Real.sqrt x * Real.sqrt x := by rw [h1]
    _ = x := Real.mul_self_sqrt hx

-- Lemma 7(1): N_e < 2 * L_{e - 1} for all e >= 2.

lemma epochStart_lt_two_mul_prev : ∀ {e : ℕ}, 2 ≤ e → epochStart e < 2 * epochLen (e - 1)
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by
    have h2 : epochStart 2 = epochLen 1 := by
      rw [epochStart_succ (by decide), epochStart_one, zero_add]
    change epochStart 2 < 2 * epochLen 1
    rw [h2]
    have := epochLen_pos 1
    omega
  | e + 3, _ => by
    have ih := epochStart_lt_two_mul_prev (e := e + 2) (by omega)
    rw [epochStart_succ (by omega)]
    have hpow : 2 * epochLen (e + 1) ≤ epochLen (e + 2) := by
      unfold epochLen
      have h1 : 2 * 2 ^ ((e + 1) ^ 2) = 2 ^ ((e + 1) ^ 2 + 1) := by ring
      rw [h1]
      exact Nat.pow_le_pow_right (by decide) (by nlinarith)
    have heq : e + 3 - 1 = e + 2 := by omega
    rw [heq]
    have heq' : e + 2 - 1 = e + 1 := by omega
    rw [heq'] at ih
    omega

-- Lemma 7(2): 256 * (e + 2)^8 <= 2^(e^2), hence (e + 2)^2 * log 2 < (1/4) * L_e^{1/4} for e >= 6.

lemma nat_growth_part2 : ∀ {e : ℕ}, 6 ≤ e → 256 * (e + 2) ^ 8 ≤ epochLen e := by
  intro e he
  induction e, he using Nat.le_induction with
  | base =>
    unfold epochLen
    decide
  | succ k hk ih =>
    unfold epochLen at ih ⊢
    have h1 : k + 1 + 2 ≤ 2 * (k + 2) := by omega
    have h2 : (k + 1 + 2) ^ 8 ≤ 256 * (k + 2) ^ 8 := by
      calc (k + 1 + 2) ^ 8 ≤ (2 * (k + 2)) ^ 8 := Nat.pow_le_pow_left h1 8
        _ = 256 * (k + 2) ^ 8 := by ring
    have h3 : (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
    have h4 : 256 ≤ 2 ^ (2 * k + 1) := by
      calc 256 = 2 ^ 8 := by decide
        _ ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    calc
      256 * (k + 1 + 2) ^ 8
        ≤ 256 * (256 * (k + 2) ^ 8) := Nat.mul_le_mul_left 256 h2
      _ ≤ 256 * 2 ^ (k ^ 2) := Nat.mul_le_mul_left 256 ih
      _ ≤ 2 ^ (2 * k + 1) * 2 ^ (k ^ 2) := Nat.mul_le_mul_right _ h4
      _ = 2 ^ ((k + 1) ^ 2) := by rw [h3, ← pow_add, add_comm]

lemma lemma7_part2 {e : ℕ} (he : 6 ≤ e) :
    ((e + 2 : ℝ) ^ 2) * Real.log 2 < (1 / 4 : ℝ) * qrt (epochLen e : ℝ) := by
  have hnat : (256 * (e + 2) ^ 8 : ℝ) ≤ (epochLen e : ℝ) := by
    exact_mod_cast nat_growth_part2 he
  have hpow4 : (4 * ((e + 2 : ℝ) ^ 2)) ^ 4 ≤ (epochLen e : ℝ) := by
    have : (4 * ((e + 2 : ℝ) ^ 2)) ^ 4 = 256 * (e + 2 : ℝ) ^ 8 := by ring
    linarith
  have hqrt : 4 * ((e + 2 : ℝ) ^ 2) ≤ qrt (epochLen e : ℝ) :=
    le_qrt_of_pow_four_le (by positivity) hpow4
  have hpos : (0 : ℝ) < ((e + 2 : ℝ) ^ 2) := by positivity
  have hlog := log_two_lt_one
  nlinarith

-- Lemma 7(3): L_{j - 2} >= j^2 * 2^j for all j >= 6.

lemma nat_sq_le_two_pow : ∀ {j : ℕ}, 4 ≤ j → j ^ 2 ≤ 2 ^ j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h1 : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
    calc (k + 1) ^ 2 ≤ 2 * k ^ 2 := h1
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by ring

lemma lemma7_part3 {j : ℕ} (hj : 6 ≤ j) : j ^ 2 * 2 ^ j ≤ epochLen (j - 2) := by
  unfold epochLen
  have hexp : 2 * j ≤ (j - 2) ^ 2 := by
    have h1 : j = (j - 2) + 2 := by omega
    have h2 : 4 ≤ j - 2 := by omega
    nlinarith
  calc
    j ^ 2 * 2 ^ j ≤ 2 ^ j * 2 ^ j := Nat.mul_le_mul_right _ (nat_sq_le_two_pow (by omega))
    _ = 2 ^ (2 * j) := by rw [← pow_add, two_mul]
    _ ≤ 2 ^ ((j - 2) ^ 2) := Nat.pow_le_pow_right (by decide) hexp

-- Lemma 7(4): Infinite tail bound for sum_{n >= m0} exp(-a * L_n).

lemma nat_succ_le_two_pow (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega

lemma epochLen_shift_ge {m₀ : ℕ} (hm₀ : 1 ≤ m₀) (k : ℕ) :
    (k + 1) * epochLen m₀ ≤ epochLen (m₀ + k) := by
  unfold epochLen
  have hexp : m₀ ^ 2 + k ≤ (m₀ + k) ^ 2 := by nlinarith
  calc
    (k + 1) * 2 ^ (m₀ ^ 2)
      ≤ 2 ^ k * 2 ^ (m₀ ^ 2) := Nat.mul_le_mul_right _ (nat_succ_le_two_pow k)
    _ = 2 ^ (m₀ ^ 2 + k) := by rw [pow_add, mul_comm]
    _ ≤ 2 ^ ((m₀ + k) ^ 2) := Nat.pow_le_pow_right (by decide) hexp

lemma lemma7_part4 {m₀ : ℕ} (hm₀ : 1 ≤ m₀) {a : ℝ} (ha : 0 < a)
    (hlog : Real.log 2 ≤ a * (epochLen m₀ : ℝ)) :
    Summable (fun k : ℕ => Real.exp (-a * (epochLen (m₀ + k) : ℝ))) ∧
    ∑' k : ℕ, Real.exp (-a * (epochLen (m₀ + k) : ℝ)) ≤
      2 * Real.exp (-a * (epochLen m₀ : ℝ)) := by
  let r : ℝ := Real.exp (-a * (epochLen m₀ : ℝ))
  have hr0 : 0 ≤ r := le_of_lt (Real.exp_pos _)
  have hr_half : r ≤ 1 / 2 := by
    have h1 : Real.exp (Real.log 2) ≤ Real.exp (a * (epochLen m₀ : ℝ)) := Real.exp_le_exp.2 hlog
    rw [Real.exp_log (by norm_num)] at h1
    have hmul : r * Real.exp (a * (epochLen m₀ : ℝ)) = 1 := by
      simp only [r, ← Real.exp_add]; ring_nf; simp
    have hpos : 0 < Real.exp (a * (epochLen m₀ : ℝ)) := Real.exp_pos _
    nlinarith
  have hr_lt1 : r < 1 := by linarith
  have hterm : ∀ k : ℕ, Real.exp (-a * (epochLen (m₀ + k) : ℝ)) ≤ r * r ^ k := by
    intro k
    have hge : ((k + 1 : ℕ) : ℝ) * (epochLen m₀ : ℝ) ≤ (epochLen (m₀ + k) : ℝ) := by
      exact_mod_cast epochLen_shift_ge hm₀ k
    have hrk : r * r ^ k = Real.exp (-a * (((k + 1 : ℕ) : ℝ) * (epochLen m₀ : ℝ))) := by
      rw [← pow_succ', ← Real.exp_nat_mul]
      congr 1; ring
    rw [hrk]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hsum_geom : Summable (fun k : ℕ => r * r ^ k) :=
    (summable_geometric_of_lt_one hr0 hr_lt1).mul_left r
  have hsum : Summable (fun k : ℕ => Real.exp (-a * (epochLen (m₀ + k) : ℝ))) :=
    Summable.of_nonneg_of_le (fun k => le_of_lt (Real.exp_pos _)) hterm hsum_geom
  refine ⟨hsum, ?_⟩
  have htsum_le := hsum.tsum_le_tsum hterm hsum_geom
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr_lt1] at htsum_le
  have h1mr : (1 / 2 : ℝ) ≤ 1 - r := by linarith
  have hinv : (1 - r)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  calc
    ∑' k : ℕ, Real.exp (-a * (epochLen (m₀ + k) : ℝ))
      ≤ r * (1 - r)⁻¹ := htsum_le
    _ ≤ r * 2 := mul_le_mul_of_nonneg_left hinv hr0
    _ = 2 * r := mul_comm r 2

-- Finite geometric sum bound used in Step 4(2): sum_{l=1}^L exp(-x * l) <= 1 / x for x > 0.

lemma sum_exp_neg_le_inv {x : ℝ} (hx : 0 < x) (L : ℕ) :
    ∑ ℓ ∈ Finset.Icc 1 L, Real.exp (-x * (ℓ : ℝ)) ≤ 1 / x := by
  let r : ℝ := Real.exp (-x)
  have hr0 : 0 < r := Real.exp_pos _
  have h1px : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hrmul : r * Real.exp x = 1 := by
    simp only [r, ← Real.exp_add]; simp
  have hr_lt1 : r < 1 := by nlinarith
  have h1mr : 0 < 1 - r := by linarith
  have hsum_eq : ∑ ℓ ∈ Finset.Icc 1 L, Real.exp (-x * (ℓ : ℝ)) =
      ∑ k ∈ Finset.range L, r * r ^ k := by
    refine Finset.sum_bij (fun ℓ _ => ℓ - 1) ?_ ?_ ?_ ?_
    · intro ℓ hℓ
      have := Finset.mem_Icc.1 hℓ
      exact Finset.mem_range.2 (by dsimp only; omega)
    · intro ℓ₁ h1 ℓ₂ h2 heq
      have := Finset.mem_Icc.1 h1
      have := Finset.mem_Icc.1 h2
      dsimp only at heq
      omega
    · intro k hk
      have := Finset.mem_range.1 hk
      exact ⟨k + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by dsimp only; omega⟩
    · intro ℓ hℓ
      have h1 := (Finset.mem_Icc.1 hℓ).1
      dsimp only
      rw [← pow_succ', show ℓ - 1 + 1 = ℓ by omega, ← Real.exp_nat_mul]
      congr 1; ring
  rw [hsum_eq, ← Finset.mul_sum, geom_sum_eq (ne_of_lt hr_lt1)]
  have hrL0 : 0 ≤ r ^ L := pow_nonneg (le_of_lt hr0) L
  have hnum : (r ^ L - 1) / (r - 1) = (1 - r ^ L) / (1 - r) := by
    field_simp [ne_of_lt (sub_neg.2 hr_lt1), ne_of_gt h1mr]
    ring
  rw [hnum]
  have h1 : r * ((1 - r ^ L) / (1 - r)) ≤ r / (1 - r) := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right h1mr]
    nlinarith
  have h2 : r / (1 - r) ≤ 1 / x := by
    rw [div_le_div_iff₀ h1mr hx, one_mul]
    have h3 : r * x ≤ 1 - r ↔ r * (1 + x) ≤ 1 := by constructor <;> intro h <;> linarith
    rw [h3]
    nlinarith
  exact h1.trans h2

-- Lemma 7(5): Explicit threshold E^*(P) and consequences (T1)-(T7).

noncomputable def E_star (P : CovSignLaw) : ℕ :=
  max 6 (max (Nat.ceil (24 / delta0 P) + 3) (Nat.ceil (Real.log (26 / eps0 P))))

lemma E_star_ge_six (P : CovSignLaw) : 6 ≤ E_star P := le_max_left _ _

lemma E_star_C1 (P : CovSignLaw) {e : ℕ} (he : E_star P ≤ e) :
    24 / delta0 P ≤ (2 : ℝ) ^ (e - 3) := by
  have h1 : Nat.ceil (24 / delta0 P) + 3 ≤ e :=
    (le_max_left _ _).trans ((le_max_right _ _).trans he)
  have h2 : (Nat.ceil (24 / delta0 P) : ℝ) ≤ ((e - 3 : ℕ) : ℝ) := by
    exact_mod_cast (show Nat.ceil (24 / delta0 P) ≤ e - 3 by omega)
  have h3 : 24 / delta0 P ≤ (Nat.ceil (24 / delta0 P) : ℝ) := Nat.le_ceil _
  have h4 : ((e - 3 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (e - 3) := by
    have : e - 3 ≤ 2 ^ (e - 3) := le_of_lt Nat.lt_two_pow_self
    exact_mod_cast this
  linarith

lemma E_star_C2 (P : CovSignLaw) {e : ℕ} (he : E_star P ≤ e) :
    Real.log (26 / eps0 P) ≤ qrt (epochLen e : ℝ) := by
  have he6 : 6 ≤ e := (E_star_ge_six P).trans he
  have h1 : Nat.ceil (Real.log (26 / eps0 P)) ≤ e :=
    (le_max_right _ _).trans ((le_max_right _ _).trans he)
  have h2 : Real.log (26 / eps0 P) ≤ (e : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have h3 : (e : ℝ) ≤ (2 : ℝ) ^ e := by
    exact_mod_cast (le_of_lt (Nat.lt_two_pow_self (n := e)))
  have h4 : ((2 : ℝ) ^ e) ^ 4 ≤ (epochLen e : ℝ) := by
    unfold epochLen
    have hnat : (2 ^ e) ^ 4 ≤ 2 ^ (e ^ 2) := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by nlinarith)
    exact_mod_cast hnat
  have h5 : (2 : ℝ) ^ e ≤ qrt (epochLen e : ℝ) :=
    le_qrt_of_pow_four_le (by positivity) h4
  linarith

noncomputable def marginThresh (P : CovSignLaw) (e₀ j : ℕ) : ℝ :=
  if j = e₀ + 2 then qrt (epochLen e₀ : ℝ) else delta0 P * (epochLen (j - 2) : ℝ)

lemma marginThresh_pos (P : CovSignLaw) (e₀ j : ℕ) : 0 < marginThresh P e₀ j := by
  unfold marginThresh
  split_ifs
  · exact qrt_pos (Nat.cast_pos.2 (epochLen_pos e₀))
  · exact mul_pos (delta0_pos P) (Nat.cast_pos.2 (epochLen_pos _))

-- (T1)
lemma lemma7_T1a (P : CovSignLaw) {e : ℕ} (he : E_star P ≤ e) :
    (3 / 2 : ℝ) * (epochLen (e - 2) : ℝ) ≤ (cMin P / 16) * (epochLen (e - 1) : ℝ) := by
  have he6 : 6 ≤ e := (E_star_ge_six P).trans he
  have hc1 := E_star_C1 P he
  have hpow : (2 : ℝ) ^ (e - 3) * (epochLen (e - 2) : ℝ) ≤ (epochLen (e - 1) : ℝ) := by
    unfold epochLen
    have hnat : 2 ^ (e - 3) * 2 ^ ((e - 2) ^ 2) ≤ 2 ^ ((e - 1) ^ 2) := by
      rw [← pow_add]
      have hexp : e - 3 + (e - 2) ^ 2 ≤ (e - 1) ^ 2 := by
        have hsub1 : e - 1 = (e - 3) + 2 := by omega
        have hsub2 : e - 2 = (e - 3) + 1 := by omega
        rw [hsub1, hsub2]; nlinarith
      exact Nat.pow_le_pow_right (by decide) hexp
    exact_mod_cast hnat
  have hd_pos := delta0_pos P
  have hd_lt := delta0_lt_cMin_div_eight P
  have h24 : 24 / cMin P ≤ (2 : ℝ) ^ (e - 3) := by
    have h1 : 24 / cMin P ≤ 24 / delta0 P :=
      div_le_div_of_nonneg_left (by norm_num) hd_pos (by linarith)
    exact h1.trans hc1
  have hc_pos := cMin_pos P
  have hmul : 24 ≤ cMin P * (2 : ℝ) ^ (e - 3) := by
    rwa [div_le_iff₀ hc_pos, mul_comm] at h24
  have hLpos : (0 : ℝ) < (epochLen (e - 2) : ℝ) := Nat.cast_pos.2 (epochLen_pos _)
  nlinarith

lemma lemma7_T1b (P : CovSignLaw) {e : ℕ} (he : E_star P ≤ e) :
    (3 / 2 : ℝ) * (epochLen (e - 1) : ℝ) ≤ (cMin P / 16) * (epochLen e : ℝ) := by
  have he6 : 6 ≤ e := (E_star_ge_six P).trans he
  have hc1 := E_star_C1 P he
  have hpow : (2 : ℝ) ^ (e - 3) * (epochLen (e - 1) : ℝ) ≤ (epochLen e : ℝ) := by
    unfold epochLen
    have hnat : 2 ^ (e - 3) * 2 ^ ((e - 1) ^ 2) ≤ 2 ^ (e ^ 2) := by
      rw [← pow_add]
      have hexp : e - 3 + (e - 1) ^ 2 ≤ e ^ 2 := by
        have hsub : e = (e - 3) + 3 := by omega
        have hsub1 : e - 1 = (e - 3) + 2 := by omega
        rw [hsub1]; nlinarith
      exact Nat.pow_le_pow_right (by decide) hexp
    exact_mod_cast hnat
  have hd_pos := delta0_pos P
  have hd_lt := delta0_lt_cMin_div_eight P
  have hc_pos := cMin_pos P
  have h24 : 24 / cMin P ≤ (2 : ℝ) ^ (e - 3) :=
    (div_le_div_of_nonneg_left (by norm_num) hd_pos (by linarith)).trans hc1
  have hmul : 24 ≤ cMin P * (2 : ℝ) ^ (e - 3) := by
    rwa [div_le_iff₀ hc_pos, mul_comm] at h24
  have hLpos : (0 : ℝ) < (epochLen (e - 1) : ℝ) := Nat.cast_pos.2 (epochLen_pos _)
  nlinarith

-- (T2)
lemma lemma7_T2 (P : CovSignLaw) {e : ℕ} (he : E_star P ≤ e) :
    Real.log 7 ≤ (cMin P / 16) * (epochLen (e - 1) : ℝ) := by
  have he6 : 6 ≤ e := (E_star_ge_six P).trans he
  have hc1 := E_star_C1 P he
  have hpow : 16 * (2 : ℝ) ^ (e - 3) ≤ (epochLen (e - 1) : ℝ) := by
    unfold epochLen
    have hnat : 16 * 2 ^ (e - 3) ≤ 2 ^ ((e - 1) ^ 2) := by
      have h16 : 16 * 2 ^ (e - 3) = 2 ^ (e - 3 + 4) := by
        rw [pow_add]; ring
      rw [h16]
      have hexp : e - 3 + 4 ≤ (e - 1) ^ 2 := by
        have hsub1 : e - 1 = (e - 3) + 2 := by omega
        rw [hsub1]; nlinarith
      exact Nat.pow_le_pow_right (by decide) hexp
    exact_mod_cast hnat
  have hd_pos := delta0_pos P
  have hd_lt := delta0_lt_cMin_div_eight P
  have hc_pos := cMin_pos P
  have h24 : 24 ≤ cMin P * (2 : ℝ) ^ (e - 3) := by
    have h1 : 24 / cMin P ≤ (2 : ℝ) ^ (e - 3) :=
      (div_le_div_of_nonneg_left (by norm_num) hd_pos (by linarith)).trans hc1
    rwa [div_le_iff₀ hc_pos, mul_comm] at h1
  have hlog7 := log_seven_lt_three
  nlinarith

-- (T3)
lemma lemma7_T3 (P : CovSignLaw) {e : ℕ} (he : E_star P ≤ e) :
    qrt (epochLen e : ℝ) < (cMin P / 16) * (epochLen e : ℝ) := by
  have he6 : 6 ≤ e := (E_star_ge_six P).trans he
  have hc1 := E_star_C1 P he
  have hpow : ((2 : ℝ) ^ (e - 3)) ^ 4 ≤ (epochLen e : ℝ) ^ 3 := by
    unfold epochLen
    have hnat : (2 ^ (e - 3)) ^ 4 ≤ (2 ^ (e ^ 2)) ^ 3 := by
      rw [← pow_mul, ← pow_mul]
      have hsub : e - 3 ≤ e := by omega
      exact Nat.pow_le_pow_right (by decide) (by nlinarith)
    exact_mod_cast hnat
  have hL0 : (0 : ℝ) ≤ (epochLen e : ℝ) := Nat.cast_nonneg _
  have hqrt_pow : (qrt (epochLen e : ℝ) * (2 : ℝ) ^ (e - 3)) ^ 4 ≤ (epochLen e : ℝ) ^ 4 := by
    rw [mul_pow, qrt_pow_four hL0]
    nlinarith
  have hmul_le : qrt (epochLen e : ℝ) * (2 : ℝ) ^ (e - 3) ≤ (epochLen e : ℝ) := by
    by_contra hlt
    push_neg at hlt
    have h1 : (epochLen e : ℝ) ^ 4 < (qrt (epochLen e : ℝ) * (2 : ℝ) ^ (e - 3)) ^ 4 :=
      pow_lt_pow_left₀ hlt hL0 (by decide)
    linarith
  have hd_pos := delta0_pos P
  have hd_lt := delta0_lt_cMin_div_eight P
  have hc_pos := cMin_pos P
  have h24 : 24 ≤ cMin P * (2 : ℝ) ^ (e - 3) := by
    have h1 : 24 / cMin P ≤ (2 : ℝ) ^ (e - 3) :=
      (div_le_div_of_nonneg_left (by norm_num) hd_pos (by linarith)).trans hc1
    rwa [div_le_iff₀ hc_pos, mul_comm] at h1
  have hqrt_pos : 0 < qrt (epochLen e : ℝ) := qrt_pos (Nat.cast_pos.2 (epochLen_pos e))
  nlinarith

-- (T4)
lemma lemma7_T4 (P : CovSignLaw) {e : ℕ} (he : E_star P ≤ e) :
    26 * Real.exp (-qrt (epochLen e : ℝ)) ≤ eps0 P := by
  have hc2 := E_star_C2 P he
  have heps := eps0_pos P
  have h1 : Real.exp (Real.log (26 / eps0 P)) ≤ Real.exp (qrt (epochLen e : ℝ)) :=
    Real.exp_le_exp.2 hc2
  rw [Real.exp_log (div_pos (by norm_num) heps)] at h1
  have hmul : Real.exp (-qrt (epochLen e : ℝ)) * Real.exp (qrt (epochLen e : ℝ)) = 1 := by
    rw [← Real.exp_add]; simp
  have hexp_pos : 0 < Real.exp (qrt (epochLen e : ℝ)) := Real.exp_pos _
  have h2 : 26 ≤ eps0 P * Real.exp (qrt (epochLen e : ℝ)) := by
    rw [div_le_iff₀ heps] at h1
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h2 (le_of_lt (Real.exp_pos (-qrt (epochLen e : ℝ))))]

-- (T5)
lemma lemma7_T5a (P : CovSignLaw) {e : ℕ} (he : E_star P ≤ e) :
    (3 / 2 : ℝ) * (epochLen e : ℝ) ≤ (1 / 2 : ℝ) * delta0 P * (epochLen (e + 1) : ℝ) := by
  have he6 : 6 ≤ e := (E_star_ge_six P).trans he
  have hc1 := E_star_C1 P he
  have hd_pos := delta0_pos P
  have h24 : 24 ≤ delta0 P * (2 : ℝ) ^ (e - 3) := by
    rwa [div_le_iff₀ hd_pos, mul_comm] at hc1
  have hpow : (2 : ℝ) ^ (e - 3) * (epochLen e : ℝ) ≤ (epochLen (e + 1) : ℝ) := by
    unfold epochLen
    have hnat : 2 ^ (e - 3) * 2 ^ (e ^ 2) ≤ 2 ^ ((e + 1) ^ 2) := by
      rw [← pow_add]
      have hsub : e - 3 ≤ e := by omega
      exact Nat.pow_le_pow_right (by decide) (by nlinarith)
    exact_mod_cast hnat
  have hLpos : (0 : ℝ) < (epochLen e : ℝ) := Nat.cast_pos.2 (epochLen_pos e)
  nlinarith

lemma lemma7_T5b (P : CovSignLaw) {e j : ℕ} (he : E_star P ≤ e) (hj : e + 2 ≤ j) :
    Real.log (26 / eps0 P) ≤ delta0 P * (epochLen (j - 1) : ℝ) ∧
    marginThresh P e j ≤ delta0 P * (epochLen (j - 1) : ℝ) := by
  have hT5a := lemma7_T5a P he
  have hL1 : (1 : ℝ) ≤ (epochLen e : ℝ) := by exact_mod_cast (epochLen_pos e)
  have hqrt_le_L : qrt (epochLen e : ℝ) ≤ (epochLen e : ℝ) := by
    have hL0 : (0 : ℝ) ≤ (epochLen e : ℝ) := by linarith
    have hpow : (qrt (epochLen e : ℝ)) ^ 4 ≤ (epochLen e : ℝ) ^ 4 := by
      rw [qrt_pow_four hL0]
      have : (epochLen e : ℝ) ^ 4 = (epochLen e : ℝ) * (epochLen e : ℝ) ^ 3 := by ring
      have h3 : (1 : ℝ) ≤ (epochLen e : ℝ) ^ 3 := one_le_pow₀ hL1
      nlinarith
    by_contra hlt
    push_neg at hlt
    linarith [pow_lt_pow_left₀ hlt hL0 (by decide : 4 ≠ 0)]
  have hlog_le : Real.log (26 / eps0 P) ≤ delta0 P * (epochLen (e + 1) : ℝ) := by
    have hc2 := E_star_C2 P he
    linarith
  have hmono : (epochLen (e + 1) : ℝ) ≤ (epochLen (j - 1) : ℝ) := by
    unfold epochLen
    exact_mod_cast Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left (by omega) 2)
  have hd_pos := delta0_pos P
  refine ⟨by nlinarith, ?_⟩
  unfold marginThresh
  split_ifs with hje
  · subst hje
    have : e + 2 - 1 = e + 1 := by omega
    rw [this]
    linarith
  · have hmono2 : (epochLen (j - 2) : ℝ) ≤ (epochLen (j - 1) : ℝ) := by
      unfold epochLen
      exact_mod_cast Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left (by omega) 2)
    nlinarith

-- (T6)
lemma lemma7_T6 (P : CovSignLaw) {e j : ℕ} (he : E_star P ≤ e) (hj : e + 3 ≤ j) :
    ((j : ℝ) ^ 2) * Real.log 2 ≤ (delta0 P / 4) * (epochLen (j - 2) : ℝ) := by
  have he6 : 6 ≤ e := (E_star_ge_six P).trans he
  have hc1 := E_star_C1 P he
  have hd_pos := delta0_pos P
  have h24 : 24 ≤ delta0 P * (2 : ℝ) ^ (e - 3) := by
    rwa [div_le_iff₀ hd_pos, mul_comm] at hc1
  have h2e : (2 : ℝ) ^ e = 8 * (2 : ℝ) ^ (e - 3) := by
    have hnat : 2 ^ e = 8 * 2 ^ (e - 3) := by
      have : e = (e - 3) + 3 := by omega
      conv_lhs => rw [this, pow_add]
      ring
    exact_mod_cast hnat
  have h2j : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ j := by
    exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega)
  have hp3 : ((j : ℝ) ^ 2) * (2 : ℝ) ^ j ≤ (epochLen (j - 2) : ℝ) := by
    exact_mod_cast lemma7_part3 (by omega)
  have hlog := log_two_lt_one
  have hj2_nn : (0 : ℝ) ≤ (j : ℝ) ^ 2 := sq_nonneg _
  have h192e : 192 ≤ delta0 P * (2 : ℝ) ^ e := by rw [h2e]; linarith
  have h192j : 192 ≤ delta0 P * (2 : ℝ) ^ j := by nlinarith
  have h192L : 192 * (j : ℝ) ^ 2 ≤ delta0 P * (epochLen (j - 2) : ℝ) := by
    calc 192 * (j : ℝ) ^ 2 ≤ (delta0 P * (2 : ℝ) ^ j) * (j : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right h192j hj2_nn
      _ = delta0 P * ((j : ℝ) ^ 2 * (2 : ℝ) ^ j) := by ring
      _ ≤ delta0 P * (epochLen (j - 2) : ℝ) := mul_le_mul_of_nonneg_left hp3 (le_of_lt hd_pos)
  nlinarith

-- (T7)
lemma lemma7_T7 (P : CovSignLaw) {e : ℕ} (he : E_star P ≤ e) :
    Real.log 2 ≤ 2 * (delta0 P) ^ 2 * (epochLen (e + 1) : ℝ) ∧
    Real.log 2 ≤ 4 * (delta0 P) ^ 2 * (epochLen (e + 1) : ℝ) ∧
    Real.log 2 ≤ 2 * (delta0 P) ^ 2 * (epochLen (e + 3) : ℝ) ∧
    Real.log 2 ≤ (delta0 P / 4) * (epochLen (e + 1) : ℝ) := by
  have he6 : 6 ≤ e := (E_star_ge_six P).trans he
  have hc1 := E_star_C1 P he
  have hd_pos := delta0_pos P
  have hd_le := delta0_le_inv36 P
  have h24 : 24 ≤ delta0 P * (2 : ℝ) ^ (e - 3) := by
    rwa [div_le_iff₀ hd_pos, mul_comm] at hc1
  have h2e_pow : (2 : ℝ) ^ (2 * e) * (2 : ℝ) ^ (e ^ 2) ≤ (epochLen (e + 1) : ℝ) := by
    unfold epochLen
    have hnat : 2 ^ (2 * e) * 2 ^ (e ^ 2) ≤ 2 ^ ((e + 1) ^ 2) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by nlinarith)
    exact_mod_cast hnat
  have h2e : (2 : ℝ) ^ e = 8 * (2 : ℝ) ^ (e - 3) := by
    have hnat : 2 ^ e = 8 * 2 ^ (e - 3) := by
      have : e = (e - 3) + 3 := by omega
      conv_lhs => rw [this, pow_add]
      ring
    exact_mod_cast hnat
  have hsq : (192 : ℝ) ^ 2 ≤ (delta0 P) ^ 2 * (2 : ℝ) ^ (2 * e) := by
    have h1 : 192 ≤ delta0 P * (2 : ℝ) ^ e := by rw [h2e]; linarith
    have h2 : (192 : ℝ) ^ 2 ≤ (delta0 P * (2 : ℝ) ^ e) ^ 2 := by nlinarith
    have h3 : ((2 : ℝ) ^ e) ^ 2 = (2 : ℝ) ^ (2 * e) := by rw [← pow_mul]; ring_nf
    nlinarith
  have h2e2 : (1 : ℝ) ≤ (2 : ℝ) ^ (e ^ 2) := one_le_pow₀ (by norm_num)
  have hmain : Real.log 2 ≤ 2 * (delta0 P) ^ 2 * (epochLen (e + 1) : ℝ) := by
    have hlog := log_two_lt_one
    have h1 : (192 : ℝ) ^ 2 * (2 : ℝ) ^ (e ^ 2) ≤ (delta0 P) ^ 2 * (epochLen (e + 1) : ℝ) := by
      calc (192 : ℝ) ^ 2 * (2 : ℝ) ^ (e ^ 2)
          ≤ ((delta0 P) ^ 2 * (2 : ℝ) ^ (2 * e)) * (2 : ℝ) ^ (e ^ 2) :=
            mul_le_mul_of_nonneg_right hsq (by positivity)
        _ = (delta0 P) ^ 2 * ((2 : ℝ) ^ (2 * e) * (2 : ℝ) ^ (e ^ 2)) := by ring
        _ ≤ (delta0 P) ^ 2 * (epochLen (e + 1) : ℝ) :=
            mul_le_mul_of_nonneg_left h2e_pow (sq_nonneg _)
    nlinarith
  have hL3 : (epochLen (e + 1) : ℝ) ≤ (epochLen (e + 3) : ℝ) := by
    unfold epochLen
    exact_mod_cast Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left (by omega) 2)
  refine ⟨hmain, by nlinarith, by nlinarith [sq_nonneg (delta0 P)], ?_⟩
  have hL1pos : (0 : ℝ) < (epochLen (e + 1) : ℝ) := Nat.cast_pos.2 (epochLen_pos _)
  have h2d : 2 * (delta0 P) ^ 2 ≤ delta0 P / 4 := by nlinarith
  nlinarith

-- ============================================================================
-- Section 16: Prior-History Bound (*) and Full-Epoch Wrapper
-- ============================================================================

lemma prior_history_bound {e : ℕ} (he : 2 ≤ e) (r : Rater)
    (h : Prefix (5 * epochStart e)) (f g : Map3) :
    -(3 / 2 : ℝ) * (epochLen (e - 1) : ℝ) <
      cumScoreR peerMech r (5 * epochStart e) h f -
      cumScoreR peerMech r (5 * epochStart e) h g := by
  rw [cumScoreR_peerMech_total_blocks, cumScoreR_peerMech_total_blocks]
  have hf_ge0 : 0 ≤ ∑ m : Fin (epochStart e),
      if activeRater (blockEpoch (m.1 + 1)) = r then
        WR r h (m.1 + 1) (Nat.succ_pos m.1) (by omega) f else 0 :=
    Finset.sum_nonneg fun m _ => by
      split_ifs
      · exact (WR_mem_Icc r h (m.1 + 1) (Nat.succ_pos m.1) (by omega) f).1
      · exact le_rfl
  have hg_le : ∑ m : Fin (epochStart e),
      (if activeRater (blockEpoch (m.1 + 1)) = r then
        WR r h (m.1 + 1) (Nat.succ_pos m.1) (by omega) g else 0) ≤
      (3 / 4 : ℝ) * (epochStart e : ℝ) := by
    calc
      ∑ m : Fin (epochStart e), _
        ≤ ∑ _m : Fin (epochStart e), (3 / 4 : ℝ) := Finset.sum_le_sum fun m _ => by
          split_ifs
          · exact (WR_mem_Icc r h (m.1 + 1) (Nat.succ_pos m.1) (by omega) g).2
          · norm_num
      _ = (3 / 4 : ℝ) * (epochStart e : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hlt : (epochStart e : ℝ) < 2 * (epochLen (e - 1) : ℝ) := by
    exact_mod_cast epochStart_lt_two_mul_prev he
  linarith

-- Elementary finite union bounds for nonnegative real sums.

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α]
    (s t : Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s ∪ t, f a ≤ (∑ a ∈ s, f a) + ∑ a ∈ t, f a := by
  have h1 := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ a ∈ s ∩ t, f a := Finset.sum_nonneg fun a _ => hf a
  linarith

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    exact (sum_union_le_of_nonneg _ _ f hf).trans (add_le_add_left ih _)

-- Clean full-epoch wrappers avoiding dependent epochStart (e + 1) casts.

private lemma active_cumScore_full_epoch_aux {e M : ℕ} (he : 1 ≤ e)
    (hM : M = epochStart e + epochLen e) (z : Prefix (5 * M)) (f : Map3) :
    cumScoreR peerMech (activeRater e) (5 * M) z f =
      cumScoreR peerMech (activeRater e) (5 * epochStart e) (frestrictLe₂ (by omega) z) f +
      ∑ j : Fin (epochLen e),
        WR (activeRater e) z (epochStart e + j.1 + 1) (by omega) (by omega) f := by
  subst hM
  exact active_cumScore_epoch_blocks he le_rfl z f

lemma active_cumScore_full_epoch {e : ℕ} (he : 1 ≤ e)
    (z : Prefix (5 * epochStart (e + 1))) (f : Map3) :
    cumScoreR peerMech (activeRater e) (5 * epochStart (e + 1)) z f =
      cumScoreR peerMech (activeRater e) (5 * epochStart e)
        (frestrictLe₂ (by rw [epochStart_succ he]; omega) z) f +
      ∑ j : Fin (epochLen e),
        WR (activeRater e) z (epochStart e + j.1 + 1) (by omega)
          (by rw [epochStart_succ he]; omega) f :=
  active_cumScore_full_epoch_aux he (epochStart_succ he) z f

def fullEpochObs (e : ℕ) (he : 1 ≤ e) (z : Prefix (5 * epochStart (e + 1))) :
    Fin (epochLen e) → BlockObs :=
  fun i => extractBlockObs (activeRater e) z (epochStart e + i.1 + 1) (by omega)
    (by rw [epochStart_succ he]; omega)

private lemma epoch_full_event_prob_le_aux (P : CovSignLaw) {e M : ℕ} (he : 1 ≤ e)
    (hM : M = epochStart e + epochLen e)
    (A : Finset (Prefix (5 * epochStart e)))
    (Q : Prefix (5 * epochStart e) → (Fin (epochLen e) → BlockObs) → Prop)
    [∀ α, DecidablePred (Q α)]
    (B : ℝ) (hB0 : 0 ≤ B)
    (hbound : ∀ α ∈ A,
      ∑ ξ ∈ Finset.univ.filter (Q α), prodPMF (blockPMF P (frozenDist e α)) (epochLen e) ξ ≤ B) :
    ∑ z ∈ Finset.univ.filter (fun z : Prefix (5 * M) =>
        frestrictLe₂ (by omega) z ∈ A ∧
        Q (frestrictLe₂ (by omega) z)
          (fun i : Fin (epochLen e) =>
            extractBlockObs (activeRater e) z (epochStart e + i.1 + 1) (by omega) (by omega))),
      prefixProb peerMech P (5 * M) z ≤ B := by
  subst hM
  exact epoch_event_prob_le P he (ℓ := epochLen e) le_rfl A Q B hB0 hbound

lemma epoch_full_event_prob_le (P : CovSignLaw) {e : ℕ} (he : 1 ≤ e)
    (A : Finset (Prefix (5 * epochStart e)))
    (Q : Prefix (5 * epochStart e) → (Fin (epochLen e) → BlockObs) → Prop)
    [∀ α, DecidablePred (Q α)]
    (B : ℝ) (hB0 : 0 ≤ B)
    (hbound : ∀ α ∈ A,
      ∑ ξ ∈ Finset.univ.filter (Q α), prodPMF (blockPMF P (frozenDist e α)) (epochLen e) ξ ≤ B) :
    ∑ z ∈ Finset.univ.filter (fun z : Prefix (5 * epochStart (e + 1)) =>
        frestrictLe₂ (by rw [epochStart_succ he]; omega) z ∈ A ∧
        Q (frestrictLe₂ (by rw [epochStart_succ he]; omega) z) (fullEpochObs e he z)),
      prefixProb peerMech P (5 * epochStart (e + 1)) z ≤ B :=
  epoch_full_event_prob_le_aux P he (epochStart_succ he) A Q B hB0 hbound

-- Helper: lifting a prefix finset at horizon N to a trajectory set.

def cyl {N : ℕ} (S : Finset (Prefix N)) : Set Trajectory :=
  frestrictLe N ⁻¹' (S : Set (Prefix N))

lemma mem_cyl {N : ℕ} {S : Finset (Prefix N)} {ω : Trajectory} :
    ω ∈ cyl S ↔ frestrictLe N ω ∈ S := by
  simp [cyl]

lemma frestrictLe₂_frestrictLe {m n : ℕ} (hmn : m ≤ n) (ω : Trajectory) :
    frestrictLe₂ hmn (frestrictLe n ω) = frestrictLe m ω := by
  ext i; rfl

-- ============================================================================
-- Section 17: Section 5, Steps 1, 2, and 3
-- ============================================================================

-- Step 1: Epoch e0 - 1 (bijection suppression for rater r_{e0 - 1}).

noncomputable def A1_pref (P : CovSignLaw) (e₀ : ℕ) (he₀ : 2 ≤ e₀) :
    Finset (Prefix (5 * epochStart e₀)) :=
  Finset.univ.filter (fun h =>
    (cMin P / 2) * (epochLen (e₀ - 1) : ℝ) ≤
      ∑ j : Fin (epochLen (e₀ - 1)),
        ZR (activeRater (e₀ - 1)) h (epochStart (e₀ - 1) + j.1 + 1) (by omega) (by
          have h1 : epochStart e₀ = epochStart (e₀ - 1) + epochLen (e₀ - 1) := by
            have h2 : e₀ = (e₀ - 1) + 1 := by omega
            conv_lhs => rw [h2]
            exact epochStart_succ (by omega)
          omega))

noncomputable def evA1 (P : CovSignLaw) (e₀ : ℕ) (he₀ : 2 ≤ e₀) : Set Trajectory :=
  cyl (A1_pref P e₀ he₀)

lemma step1_fail_bound (P : CovSignLaw) {e₀ : ℕ} (he₀ : E_star P ≤ e₀) :
    processMeasure peerMech P (evA1 P e₀ (by have := E_star_ge_six P; omega))ᶜ ≤
      ENNReal.ofReal (Real.exp (-(cMin P ^ 2 / 2) * (epochLen (e₀ - 1) : ℝ))) := by
  have he6 : 6 ≤ e₀ := (E_star_ge_six P).trans he₀
  have h2 : 2 ≤ e₀ := by omega
  let e1 := e₀ - 1
  have he1 : 1 ≤ e1 := by omega
  have heq : e1 + 1 = e₀ := by omega
  unfold evA1 cyl
  rw [processMeasure_cylinder_compl]
  apply ENNReal.ofReal_le_ofReal
  let Q : Prefix (5 * epochStart e1) → (Fin (epochLen e1) → BlockObs) → Prop :=
    fun _ ξ => ∑ j : Fin (epochLen e1), obsZ (activeRater e1) (ξ j) <
      (cMin P / 2) * (epochLen e1 : ℝ)
  have hbound : ∀ α ∈ (Finset.univ : Finset (Prefix (5 * epochStart e1))),
      ∑ ξ ∈ Finset.univ.filter (Q α),
        prodPMF (blockPMF P (frozenDist e1 α)) (epochLen e1) ξ ≤
        Real.exp (-(cMin P ^ 2 / 2) * (epochLen e1 : ℝ)) := by
    intro α _
    have hμ0 := fun ξ => blockPMF_nonneg P (frozenDist_nonneg e1 α) ξ
    have hμ1 := sum_blockPMF_eq_one P (sum_frozenDist e1 α)
    have hmean := block_surj_expect_ge P (activeRater e1) (sum_frozenDist e1 α)
    have hfilt : Finset.univ.filter (Q α) =
        Finset.univ.filter (fun ξ : Fin (epochLen e1) → BlockObs =>
          ∑ j : Fin (epochLen e1), obsZ (activeRater e1) (ξ j) <
            (epochLen e1 : ℝ) * cMin P - (cMin P / 2) * (epochLen e1 : ℝ)) := by
      ext ξ
      simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]
      have : (epochLen e1 : ℝ) * cMin P - (cMin P / 2) * (epochLen e1 : ℝ) =
          (cMin P / 2) * (epochLen e1 : ℝ) := by ring
      rw [this]
    rw [hfilt]
    have hh := hoeffding_fin_prod_lt_of_mean_ge hμ0 hμ1 (epochLen_pos e1)
      (obsZ (activeRater e1)) (obsZ_mem_Icc (activeRater e1)) (by norm_num)
      hmean (t := (cMin P / 2) * (epochLen e1 : ℝ)) (by have := cMin_pos P; positivity)
    refine hh.trans (le_of_eq (congrArg Real.exp ?_))
    have hLne : (epochLen e1 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ne_of_gt (epochLen_pos e1))
    field_simp [hLne]
  have hfull := epoch_full_event_prob_le_aux P he1 (M := epochStart e₀)
    (by rw [← heq]; exact epochStart_succ he1) Finset.univ Q
    (Real.exp (-(cMin P ^ 2 / 2) * (epochLen e1 : ℝ))) (le_of_lt (Real.exp_pos _)) hbound
  refine (le_of_eq ?_).trans hfull
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext z
  simp only [A1_pref, Q, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
  have hZeq : ∀ j : Fin (epochLen e1),
      obsZ (activeRater e1)
        (extractBlockObs (activeRater e1) z (epochStart e1 + j.1 + 1) (by omega)
          (by have : epochStart e₀ = epochStart e1 + epochLen e1 := by
                rw [← heq]; exact epochStart_succ he1
              omega)) =
      ZR (activeRater e1) z (epochStart e1 + j.1 + 1) (by omega)
        (by have : epochStart e₀ = epochStart e1 + epochLen e1 := by
              rw [← heq]; exact epochStart_succ he1
            omega) :=
    fun j => obsZ_extractBlockObs (activeRater e1) z _ _ _
  simp_rw [hZeq]
  rfl

lemma step1_bijection_mass (P : CovSignLaw) {e₀ : ℕ} (he₀ : E_star P ≤ e₀)
    (α : Prefix (5 * epochStart e₀))
    (hα : α ∈ A1_pref P e₀ (by have := E_star_ge_six P; omega)) :
    (2 / 3 : ℝ) ≤ ∑ f ∈ bijFinset, frozenDist e₀ α f := by
  have he6 : 6 ≤ e₀ := (E_star_ge_six P).trans he₀
  let e1 := e₀ - 1
  have heq : e1 + 1 = e₀ := by omega
  have hfrz : frozenRater e₀ = activeRater e1 := by
    rw [← heq, frozenRater_succ]
  unfold frozenDist
  rw [hfrz]
  apply hedge_bijection_mass
  intro π hπ b hb
  have hπbij := mem_bijFinset.1 hπ
  have hbnbij := mem_nonBijFinset.1 hb
  have hA1 : (cMin P / 2) * (epochLen e1 : ℝ) ≤
      ∑ j : Fin (epochLen e1),
        ZR (activeRater e1) α (epochStart e1 + j.1 + 1) (by omega)
          (by have : epochStart e₀ = epochStart e1 + epochLen e1 := by
                rw [← heq]; exact epochStart_succ (by omega)
              omega) := (Finset.mem_filter.1 hα).2
  -- Expand cumScore at 5 * N_{e0} from 5 * N_{e0 - 1} using active_cumScore_epoch_blocks.
  have hN_eq : epochStart e₀ = epochStart e1 + epochLen e1 := by
    rw [← heq]; exact epochStart_succ (by omega)
  have hdiff_eq :
      cumScoreR peerMech (activeRater e1) (5 * epochStart e₀) α π -
      cumScoreR peerMech (activeRater e1) (5 * epochStart e₀) α b =
      (cumScoreR peerMech (activeRater e1) (5 * epochStart e1) (frestrictLe₂ (by omega) α) π -
       cumScoreR peerMech (activeRater e1) (5 * epochStart e1) (frestrictLe₂ (by omega) α) b) +
      ∑ j : Fin (epochLen e1),
        (WR (activeRater e1) α (epochStart e1 + j.1 + 1) (by omega) (by omega) π -
         WR (activeRater e1) α (epochStart e1 + j.1 + 1) (by omega) (by omega) b) := by
    have hsplit : ∀ f : Map3,
        cumScoreR peerMech (activeRater e1) (5 * epochStart e₀) α f =
          cumScoreR peerMech (activeRater e1) (5 * epochStart e1) (frestrictLe₂ (by omega) α) f +
          ∑ j : Fin (epochLen e1),
            WR (activeRater e1) α (epochStart e1 + j.1 + 1) (by omega) (by omega) f :=
      fun f => active_cumScore_full_epoch_aux (e := e1) (M := epochStart e₀) (by omega) hN_eq α f
    rw [hsplit π, hsplit b, Finset.sum_sub_distrib]
    ring
  rw [hdiff_eq]
  have hprior := prior_history_bound (e := e1) (by omega) (activeRater e1)
    (frestrictLe₂ (by omega) α) π b
  have hblock_ge : (1 / 4 : ℝ) * ∑ j : Fin (epochLen e1),
      ZR (activeRater e1) α (epochStart e1 + j.1 + 1) (by omega) (by omega) ≤
      ∑ j : Fin (epochLen e1),
        (WR (activeRater e1) α (epochStart e1 + j.1 + 1) (by omega) (by omega) π -
         WR (activeRater e1) α (epochStart e1 + j.1 + 1) (by omega) (by omega) b) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ =>
      WR_sub_nonbij_ge (activeRater e1) α _ (by omega) (by omega) hπbij hbnbij
  have hT1a := lemma7_T1a P he₀
  have hT2 := lemma7_T2 P he₀
  have he2 : e1 - 1 = e₀ - 2 := by omega
  rw [he2] at hprior
  linarith

-- Step 2: Epoch e0 (anti-concentration symmetry breaking).

noncomputable def A2a_pref (P : CovSignLaw) (e₀ : ℕ) (he₀ : 1 ≤ e₀) :
    Finset (Prefix (5 * epochStart (e₀ + 1))) :=
  Finset.univ.filter (fun h =>
    (cMin P / 2) * (epochLen e₀ : ℝ) ≤
      ∑ j : Fin (epochLen e₀),
        ZR (activeRater e₀) h (epochStart e₀ + j.1 + 1) (by omega)
          (by rw [epochStart_succ he₀]; omega))

noncomputable def A2b_pref (e₀ : ℕ) : Finset (Prefix (5 * epochStart (e₀ + 1))) :=
  Finset.univ.filter (fun h =>
    ∀ p ∈ bijPairs,
      qrt (epochLen e₀ : ℝ) <
        |cumScoreR peerMech (activeRater e₀) (5 * epochStart (e₀ + 1)) h p.1 -
         cumScoreR peerMech (activeRater e₀) (5 * epochStart (e₀ + 1)) h p.2|)

noncomputable def evA2a (P : CovSignLaw) (e₀ : ℕ) (he₀ : 1 ≤ e₀) : Set Trajectory :=
  cyl (A2a_pref P e₀ he₀)

noncomputable def evA2b (e₀ : ℕ) : Set Trajectory :=
  cyl (A2b_pref e₀)

lemma step2a_fail_bound (P : CovSignLaw) {e₀ : ℕ} (he₀ : E_star P ≤ e₀) :
    processMeasure peerMech P (evA1 P e₀ (by have := E_star_ge_six P; omega) ∩
        (evA2a P e₀ (by have := E_star_ge_six P; omega))ᶜ) ≤
      ENNReal.ofReal (Real.exp (-(cMin P ^ 2 / 2) * (epochLen e₀ : ℝ))) := by
  have he6 : 6 ≤ e₀ := (E_star_ge_six P).trans he₀
  have h1 : 1 ≤ e₀ := by omega
  have h2 : 2 ≤ e₀ := by omega
  let S : Finset (Prefix (5 * epochStart (e₀ + 1))) :=
    Finset.univ.filter (fun z =>
      frestrictLe₂ (by rw [epochStart_succ h1]; omega) z ∈ A1_pref P e₀ h2 ∧
      z ∉ A2a_pref P e₀ h1)
  have hset : evA1 P e₀ h2 ∩ (evA2a P e₀ h1)ᶜ = cyl S := by
    ext ω
    simp [evA1, evA2a, S, cyl, frestrictLe₂_frestrictLe]
  rw [hset]
  apply processMeasure_cylinder_le
  let Q : Prefix (5 * epochStart e₀) → (Fin (epochLen e₀) → BlockObs) → Prop :=
    fun _ ξ => ∑ j : Fin (epochLen e₀), obsZ (activeRater e₀) (ξ j) <
      (cMin P / 2) * (epochLen e₀ : ℝ)
  have hbound : ∀ α ∈ A1_pref P e₀ h2,
      ∑ ξ ∈ Finset.univ.filter (Q α),
        prodPMF (blockPMF P (frozenDist e₀ α)) (epochLen e₀) ξ ≤
        Real.exp (-(cMin P ^ 2 / 2) * (epochLen e₀ : ℝ)) := by
    intro α _
    have hμ0 := fun ξ => blockPMF_nonneg P (frozenDist_nonneg e₀ α) ξ
    have hμ1 := sum_blockPMF_eq_one P (sum_frozenDist e₀ α)
    have hmean := block_surj_expect_ge P (activeRater e₀) (sum_frozenDist e₀ α)
    have hfilt : Finset.univ.filter (Q α) =
        Finset.univ.filter (fun ξ : Fin (epochLen e₀) → BlockObs =>
          ∑ j : Fin (epochLen e₀), obsZ (activeRater e₀) (ξ j) <
            (epochLen e₀ : ℝ) * cMin P - (cMin P / 2) * (epochLen e₀ : ℝ)) := by
      ext ξ
      simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]
      have : (epochLen e₀ : ℝ) * cMin P - (cMin P / 2) * (epochLen e₀ : ℝ) =
          (cMin P / 2) * (epochLen e₀ : ℝ) := by ring
      rw [this]
    rw [hfilt]
    have hh := hoeffding_fin_prod_lt_of_mean_ge hμ0 hμ1 (epochLen_pos e₀)
      (obsZ (activeRater e₀)) (obsZ_mem_Icc (activeRater e₀)) (by norm_num)
      hmean (t := (cMin P / 2) * (epochLen e₀ : ℝ)) (by have := cMin_pos P; positivity)
    refine hh.trans (le_of_eq (congrArg Real.exp ?_))
    have hLne : (epochLen e₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ne_of_gt (epochLen_pos e₀))
    field_simp [hLne]
  have hfull := epoch_full_event_prob_le P h1 (A1_pref P e₀ h2) Q
    (Real.exp (-(cMin P ^ 2 / 2) * (epochLen e₀ : ℝ))) (le_of_lt (Real.exp_pos _)) hbound
  refine (le_of_eq ?_).trans hfull
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext z
  simp only [S, A2a_pref, Q, fullEpochObs, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
  have hZeq : ∀ j : Fin (epochLen e₀),
      obsZ (activeRater e₀)
        (extractBlockObs (activeRater e₀) z (epochStart e₀ + j.1 + 1) (by omega)
          (by rw [epochStart_succ h1]; omega)) =
      ZR (activeRater e₀) z (epochStart e₀ + j.1 + 1) (by omega)
        (by rw [epochStart_succ h1]; omega) :=
    fun j => obsZ_extractBlockObs (activeRater e₀) z _ _ _
  simp_rw [hZeq]

lemma step2b_fail_bound (P : CovSignLaw) {e₀ : ℕ} (he₀ : E_star P ≤ e₀) :
    processMeasure peerMech P (evA1 P e₀ (by have := E_star_ge_six P; omega) ∩
        (evA2b e₀)ᶜ) ≤
      ENNReal.ofReal (15 * (3 / (Real.sqrt (q0 P) * qrt (epochLen e₀ : ℝ)) +
        Real.exp (-2 * (q0 P) ^ 2 * (epochLen e₀ : ℝ)))) := by
  have he6 : 6 ≤ e₀ := (E_star_ge_six P).trans he₀
  have h1 : 1 ≤ e₀ := by omega
  have h2 : 2 ≤ e₀ := by omega
  let S : Finset (Prefix (5 * epochStart (e₀ + 1))) :=
    Finset.univ.filter (fun z =>
      frestrictLe₂ (by rw [epochStart_succ h1]; omega) z ∈ A1_pref P e₀ h2 ∧
      z ∉ A2b_pref e₀)
  have hset : evA1 P e₀ h2 ∩ (evA2b e₀)ᶜ = cyl S := by
    ext ω
    simp [evA1, evA2b, S, cyl, frestrictLe₂_frestrictLe]
  rw [hset]
  apply processMeasure_cylinder_le
  -- Union bound over all 15 pairs p ∈ bijPairs.
  let Sp : Map3 × Map3 → Finset (Prefix (5 * epochStart (e₀ + 1))) := fun p =>
    Finset.univ.filter (fun z =>
      frestrictLe₂ (by rw [epochStart_succ h1]; omega) z ∈ A1_pref P e₀ h2 ∧
      |cumScoreR peerMech (activeRater e₀) (5 * epochStart (e₀ + 1)) z p.1 -
       cumScoreR peerMech (activeRater e₀) (5 * epochStart (e₀ + 1)) z p.2| ≤
        qrt (epochLen e₀ : ℝ))
  have hsub : S ⊆ bijPairs.biUnion Sp := by
    intro z hz
    simp only [S, A2b_pref, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_lt] at hz
    rcases hz with ⟨hA1, p, hp, hle⟩
    exact Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_filter.2 ⟨Finset.mem_univ z, hA1, hle⟩⟩
  have hpair_bound : ∀ p ∈ bijPairs,
      ∑ z ∈ Sp p, prefixProb peerMech P (5 * epochStart (e₀ + 1)) z ≤
        3 / (Real.sqrt (q0 P) * qrt (epochLen e₀ : ℝ)) +
          Real.exp (-2 * (q0 P) ^ 2 * (epochLen e₀ : ℝ)) := by
    intro p hp
    rcases mem_bijPairs.1 hp with ⟨hp1, hp2, hlt_idx⟩
    have hpne : p.1 ≠ p.2 := fun heq => ne_of_lt hlt_idx (congrArg mapIdx heq)
    let Qp : Prefix (5 * epochStart e₀) → (Fin (epochLen e₀) → BlockObs) → Prop :=
      fun α ξ =>
        |(cumScoreR peerMech (activeRater e₀) (5 * epochStart e₀) α p.1 -
          cumScoreR peerMech (activeRater e₀) (5 * epochStart e₀) α p.2) +
         ∑ j : Fin (epochLen e₀),
           (obsW (activeRater e₀) p.1 (ξ j) - obsW (activeRater e₀) p.2 (ξ j))| ≤
        qrt (epochLen e₀ : ℝ)
    have hbound : ∀ α ∈ A1_pref P e₀ h2,
        ∑ ξ ∈ Finset.univ.filter (Qp α),
          prodPMF (blockPMF P (frozenDist e₀ α)) (epochLen e₀) ξ ≤
          3 / (Real.sqrt (q0 P) * qrt (epochLen e₀ : ℝ)) +
            Real.exp (-2 * (q0 P) ^ 2 * (epochLen e₀ : ℝ)) := by
      intro α hα
      have hμ0 := fun ξ => blockPMF_nonneg P (frozenDist_nonneg e₀ α) ξ
      have hμ1 := sum_blockPMF_eq_one P (sum_frozenDist e₀ α)
      have hmass23 := step1_bijection_mass P he₀ α hα
      have hmass : (1 / 2 : ℝ) ≤ ∑ f ∈ bijFinset, frozenDist e₀ α f := by linarith
      have hpos := block_diff_mass_pos P (activeRater e₀) (frozenDist_nonneg e₀ α) hmass
        hp1 hp2 hpne
      have hneg := block_diff_mass_neg P (activeRater e₀) (frozenDist_nonneg e₀ α) hmass
        hp1 hp2 hpne
      have hlat := lattice_anticonc hμ0 hμ1
        (fun ξ => obsW (activeRater e₀) p.1 ξ - obsW (activeRater e₀) p.2 ξ)
        (fun ξ => obsW_sub_bij_values (activeRater e₀) hp1 hp2 ξ)
        (q0_pos P) (q0_lt_half P) hpos hneg (epochLen e₀)
        (cumScoreR peerMech (activeRater e₀) (5 * epochStart e₀) α p.1 -
         cumScoreR peerMech (activeRater e₀) (5 * epochStart e₀) α p.2)
        (qrt (epochLen e₀ : ℝ)) (qrt_nonneg _)
      refine hlat.trans ?_
      have hL1 : (1 : ℝ) ≤ (epochLen e₀ : ℝ) := by exact_mod_cast (epochLen_pos e₀)
      have hqrt1 : 1 ≤ qrt (epochLen e₀ : ℝ) := one_le_qrt hL1
      have hnum : 2 * qrt (epochLen e₀ : ℝ) + 1 ≤ 3 * qrt (epochLen e₀ : ℝ) := by linarith
      have hsqrt_split : Real.sqrt (q0 P * (epochLen e₀ : ℝ)) =
          Real.sqrt (q0 P) * (qrt (epochLen e₀ : ℝ) * qrt (epochLen e₀ : ℝ)) := by
        rw [Real.sqrt_mul (le_of_lt (q0_pos P)), ← sq, qrt_sq]
      have hqrt_pos : 0 < qrt (epochLen e₀ : ℝ) := qrt_pos (Nat.cast_pos.2 (epochLen_pos e₀))
      have hsq0_pos : 0 < Real.sqrt (q0 P) := Real.sqrt_pos.2 (q0_pos P)
      have hdiv_le : (2 * qrt (epochLen e₀ : ℝ) + 1) / Real.sqrt (q0 P * (epochLen e₀ : ℝ)) ≤
          3 / (Real.sqrt (q0 P) * qrt (epochLen e₀ : ℝ)) := by
        rw [hsqrt_split]
        have heq : (3 * qrt (epochLen e₀ : ℝ)) /
            (Real.sqrt (q0 P) * (qrt (epochLen e₀ : ℝ) * qrt (epochLen e₀ : ℝ))) =
            3 / (Real.sqrt (q0 P) * qrt (epochLen e₀ : ℝ)) := by
          field_simp [ne_of_gt hqrt_pos, ne_of_gt hsq0_pos]
        rw [← heq]
        exact div_le_div_of_nonneg_right hnum (by positivity)
      linarith
    have hB0 : 0 ≤ 3 / (Real.sqrt (q0 P) * qrt (epochLen e₀ : ℝ)) +
        Real.exp (-2 * (q0 P) ^ 2 * (epochLen e₀ : ℝ)) := by
      have h1' : 0 < qrt (epochLen e₀ : ℝ) := qrt_pos (Nat.cast_pos.2 (epochLen_pos e₀))
      have h2' : 0 < Real.sqrt (q0 P) := Real.sqrt_pos.2 (q0_pos P)
      have h3' : 0 < Real.exp (-2 * (q0 P) ^ 2 * (epochLen e₀ : ℝ)) := Real.exp_pos _
      positivity
    have hfull := epoch_full_event_prob_le P h1 (A1_pref P e₀ h2) Qp _ hB0 hbound
    refine (le_of_eq ?_).trans hfull
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext z
    simp only [Sp, Qp, fullEpochObs, Finset.mem_filter, Finset.mem_univ, true_and]
    -- Show cumScore difference at 5 * N_{e0 + 1} equals prior diff + sum of obsW diffs.
    have hdiff_eq :
        cumScoreR peerMech (activeRater e₀) (5 * epochStart (e₀ + 1)) z p.1 -
        cumScoreR peerMech (activeRater e₀) (5 * epochStart (e₀ + 1)) z p.2 =
        (cumScoreR peerMech (activeRater e₀) (5 * epochStart e₀)
          (frestrictLe₂ (by rw [epochStart_succ h1]; omega) z) p.1 -
         cumScoreR peerMech (activeRater e₀) (5 * epochStart e₀)
          (frestrictLe₂ (by rw [epochStart_succ h1]; omega) z) p.2) +
        ∑ j : Fin (epochLen e₀),
          (obsW (activeRater e₀) p.1
            (extractBlockObs (activeRater e₀) z (epochStart e₀ + j.1 + 1) (by omega)
              (by rw [epochStart_succ h1]; omega)) -
           obsW (activeRater e₀) p.2
            (extractBlockObs (activeRater e₀) z (epochStart e₀ + j.1 + 1) (by omega)
              (by rw [epochStart_succ h1]; omega))) := by
      simp_rw [obsW_extractBlockObs]
      rw [active_cumScore_full_epoch h1 z p.1, active_cumScore_full_epoch h1 z p.2,
        Finset.sum_sub_distrib]
      ring
    rw [hdiff_eq]
  calc
    ∑ z ∈ S, prefixProb peerMech P (5 * epochStart (e₀ + 1)) z
      ≤ ∑ z ∈ bijPairs.biUnion Sp, prefixProb peerMech P (5 * epochStart (e₀ + 1)) z :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => prefixProb_nonneg peerMech P _ z)
    _ ≤ ∑ p ∈ bijPairs, ∑ z ∈ Sp p, prefixProb peerMech P (5 * epochStart (e₀ + 1)) z :=
        sum_biUnion_le_of_nonneg bijPairs Sp
          (fun z => prefixProb peerMech P (5 * epochStart (e₀ + 1)) z)
          (fun z => prefixProb_nonneg peerMech P _ z)
    _ ≤ ∑ _p ∈ bijPairs, (3 / (Real.sqrt (q0 P) * qrt (epochLen e₀ : ℝ)) +
          Real.exp (-2 * (q0 P) ^ 2 * (epochLen e₀ : ℝ))) :=
        Finset.sum_le_sum hpair_bound
    _ = 15 * (3 / (Real.sqrt (q0 P) * qrt (epochLen e₀ : ℝ)) +
          Real.exp (-2 * (q0 P) ^ 2 * (epochLen e₀ : ℝ))) := by
        rw [Finset.sum_const, card_bijPairs, nsmul_eq_mul]; norm_num

-- Random winning permutation piStar defined on Prefix (5 * epochStart (e0 + 1)).

noncomputable def piStar (e₀ : ℕ) (α : Prefix (5 * epochStart (e₀ + 1))) : Map3 :=
  Classical.choose (bijFinset.exists_max_image
    (cumScoreR peerMech (activeRater e₀) (5 * epochStart (e₀ + 1)) α) bijFinset_nonempty)

lemma piStar_mem_bij (e₀ : ℕ) (α : Prefix (5 * epochStart (e₀ + 1))) :
    piStar e₀ α ∈ bijFinset :=
  (Classical.choose_spec (bijFinset.exists_max_image
    (cumScoreR peerMech (activeRater e₀) (5 * epochStart (e₀ + 1)) α) bijFinset_nonempty)).1

lemma piStar_bijective (e₀ : ℕ) (α : Prefix (5 * epochStart (e₀ + 1))) :
    Function.Bijective (piStar e₀ α) :=
  mem_bijFinset.1 (piStar_mem_bij e₀ α)

lemma piStar_is_max (e₀ : ℕ) (α : Prefix (5 * epochStart (e₀ + 1)))
    {σ : Map3} (hσ : Function.Bijective σ) :
    cumScoreR peerMech (activeRater e₀) (5 * epochStart (e₀ + 1)) α σ ≤
      cumScoreR peerMech (activeRater e₀) (5 * epochStart (e₀ + 1)) α (piStar e₀ α) :=
  (Classical.choose_spec (bijFinset.exists_max_image
    (cumScoreR peerMech (activeRater e₀) (5 * epochStart (e₀ + 1)) α) bijFinset_nonempty)).2
    σ (mem_bijFinset.2 hσ)

lemma step2_leader_gap (P : CovSignLaw) {e₀ : ℕ} (he₀ : E_star P ≤ e₀)
    (α : Prefix (5 * epochStart (e₀ + 1)))
    (h2a : α ∈ A2a_pref P e₀ (by have := E_star_ge_six P; omega))
    (h2b : α ∈ A2b_pref e₀) :
    ∀ h : Map3, h ≠ piStar e₀ α →
      qrt (epochLen e₀ : ℝ) <
        cumScoreR peerMech (activeRater e₀) (5 * epochStart (e₀ + 1)) α (piStar e₀ α) -
        cumScoreR peerMech (activeRater e₀) (5 * epochStart (e₀ + 1)) α h := by
  have he6 : 6 ≤ e₀ := (E_star_ge_six P).trans he₀
  have h1 : 1 ≤ e₀ := by omega
  intro h hne
  by_cases hbij : Function.Bijective h
  · have hmax := piStar_is_max e₀ α hbij
    have habs_pos : |cumScoreR peerMech (activeRater e₀) (5 * epochStart (e₀ + 1)) α (piStar e₀ α) -
        cumScoreR peerMech (activeRater e₀) (5 * epochStart (e₀ + 1)) α h| =
        cumScoreR peerMech (activeRater e₀) (5 * epochStart (e₀ + 1)) α (piStar e₀ α) -
        cumScoreR peerMech (activeRater e₀) (5 * epochStart (e₀ + 1)) α h :=
      abs_of_nonneg (sub_nonneg.2 hmax)
    rw [← habs_pos]
    rcases mem_bijPairs_or_swap (piStar_bijective e₀ α) hbij (Ne.symm hne) with hmem | hmem
    · exact (Finset.mem_filter.1 h2b).2 (piStar e₀ α, h) hmem
    · rw [abs_sub_comm]
      exact (Finset.mem_filter.1 h2b).2 (h, piStar e₀ α) hmem
  · have hA2a : (cMin P / 2) * (epochLen e₀ : ℝ) ≤
        ∑ j : Fin (epochLen e₀),
          ZR (activeRater e₀) α (epochStart e₀ + j.1 + 1) (by omega)
            (by rw [epochStart_succ h1]; omega) := (Finset.mem_filter.1 h2a).2
    have hdiff_eq :
        cumScoreR peerMech (activeRater e₀) (5 * epochStart (e₀ + 1)) α (piStar e₀ α) -
        cumScoreR peerMech (activeRater e₀) (5 * epochStart (e₀ + 1)) α h =
        (cumScoreR peerMech (activeRater e₀) (5 * epochStart e₀)
          (frestrictLe₂ (by rw [epochStart_succ h1]; omega) α) (piStar e₀ α) -
         cumScoreR peerMech (activeRater e₀) (5 * epochStart e₀)
          (frestrictLe₂ (by rw [epochStart_succ h1]; omega) α) h) +
        ∑ j : Fin (epochLen e₀),
          (WR (activeRater e₀) α (epochStart e₀ + j.1 + 1) (by omega)
            (by rw [epochStart_succ h1]; omega) (piStar e₀ α) -
           WR (activeRater e₀) α (epochStart e₀ + j.1 + 1) (by omega)
            (by rw [epochStart_succ h1]; omega) h) := by
      rw [active_cumScore_full_epoch h1 α (piStar e₀ α), active_cumScore_full_epoch h1 α h,
        Finset.sum_sub_distrib]
      ring
    rw [hdiff_eq]
    have hprior := prior_history_bound (e := e₀) (by omega) (activeRater e₀)
      (frestrictLe₂ (by rw [epochStart_succ h1]; omega) α) (piStar e₀ α) h
    have hblock_ge : (1 / 4 : ℝ) * ∑ j : Fin (epochLen e₀),
        ZR (activeRater e₀) α (epochStart e₀ + j.1 + 1) (by omega)
          (by rw [epochStart_succ h1]; omega) ≤
        ∑ j : Fin (epochLen e₀),
          (WR (activeRater e₀) α (epochStart e₀ + j.1 + 1) (by omega)
            (by rw [epochStart_succ h1]; omega) (piStar e₀ α) -
           WR (activeRater e₀) α (epochStart e₀ + j.1 + 1) (by omega)
            (by rw [epochStart_succ h1]; omega) h) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ =>
        WR_sub_nonbij_ge (activeRater e₀) α _ (by omega) (by rw [epochStart_succ h1]; omega)
          (piStar_bijective e₀ α) hbij
    have hT1b := lemma7_T1b P he₀
    have hT3 := lemma7_T3 P he₀
    linarith

lemma step2_frozen_mass (P : CovSignLaw) {e₀ : ℕ} (he₀ : E_star P ≤ e₀)
    (α : Prefix (5 * epochStart (e₀ + 1)))
    (h2a : α ∈ A2a_pref P e₀ (by have := E_star_ge_six P; omega))
    (h2b : α ∈ A2b_pref e₀) :
    1 - eps0 P ≤ frozenDist (e₀ + 1) α (piStar e₀ α) := by
  unfold frozenDist
  rw [frozenRater_succ]
  have hconc := hedge_leader_concentration
    (cumScoreR peerMech (activeRater e₀) (5 * epochStart (e₀ + 1)) α)
    (piStar e₀ α) (qrt (epochLen e₀ : ℝ))
    (fun h hne => le_of_lt (step2_leader_gap P he₀ α h2a h2b h hne))
  have hT4 := lemma7_T4 P he₀
  linarith

-- Step 3: Epoch e0 + 1 (first lock-in of rater r_{e0 + 1} onto piStar).

noncomputable def A3_pref (P : CovSignLaw) (e₀ : ℕ) :
    Finset (Prefix (5 * epochStart (e₀ + 2))) :=
  Finset.univ.filter (fun z =>
    let α := frestrictLe₂ (by rw [epochStart_succ (by omega : 1 ≤ e₀ + 1)]; omega) z
    let πs := piStar e₀ α
    ∀ h : Map3, h ≠ πs →
      (3 / 2 : ℝ) * delta0 P * (epochLen (e₀ + 1) : ℝ) ≤
        ∑ j : Fin (epochLen (e₀ + 1)),
          (WR (activeRater (e₀ + 1)) z (epochStart (e₀ + 1) + j.1 + 1) (by omega)
            (by rw [epochStart_succ (by omega : 1 ≤ e₀ + 1)]; omega) πs -
           WR (activeRater (e₀ + 1)) z (epochStart (e₀ + 1) + j.1 + 1) (by omega)
            (by rw [epochStart_succ (by omega : 1 ≤ e₀ + 1)]; omega) h))

noncomputable def evA3 (P : CovSignLaw) (e₀ : ℕ) : Set Trajectory :=
  cyl (A3_pref P e₀)

lemma step3_fail_bound (P : CovSignLaw) {e₀ : ℕ} (he₀ : E_star P ≤ e₀) :
    processMeasure peerMech P
      (evA1 P e₀ (by have := E_star_ge_six P; omega) ∩
       evA2a P e₀ (by have := E_star_ge_six P; omega) ∩
       evA2b e₀ ∩ (evA3 P e₀)ᶜ) ≤
      ENNReal.ofReal (26 * Real.exp (-(1 / 2 : ℝ) * (delta0 P) ^ 2 * (epochLen (e₀ + 1) : ℝ))) := by
  have he6 : 6 ≤ e₀ := (E_star_ge_six P).trans he₀
  have h1 : 1 ≤ e₀ := by omega
  have h2 : 2 ≤ e₀ := by omega
  have h1' : 1 ≤ e₀ + 1 := by omega
  let A_prev : Finset (Prefix (5 * epochStart (e₀ + 1))) :=
    Finset.univ.filter (fun α =>
      frestrictLe₂ (by rw [epochStart_succ h1]; omega) α ∈ A1_pref P e₀ h2 ∧
      α ∈ A2a_pref P e₀ h1 ∧ α ∈ A2b_pref e₀)
  let S : Finset (Prefix (5 * epochStart (e₀ + 2))) :=
    Finset.univ.filter (fun z =>
      frestrictLe₂ (by rw [epochStart_succ h1']; omega) z ∈ A_prev ∧ z ∉ A3_pref P e₀)
  have hset : evA1 P e₀ h2 ∩ evA2a P e₀ h1 ∩ evA2b e₀ ∩ (evA3 P e₀)ᶜ = cyl S := by
    ext ω
    simp only [evA1, evA2a, evA2b, evA3, A_prev, S, cyl, Set.mem_inter_iff, Set.mem_compl_iff,
      Set.mem_preimage, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      frestrictLe₂_frestrictLe]
    tauto
  rw [hset]
  apply processMeasure_cylinder_le
  let Q : Prefix (5 * epochStart (e₀ + 1)) → (Fin (epochLen (e₀ + 1)) → BlockObs) → Prop :=
    fun α ξ => ∃ h : Map3, h ≠ piStar e₀ α ∧
      ∑ j : Fin (epochLen (e₀ + 1)),
        (obsW (activeRater (e₀ + 1)) (piStar e₀ α) (ξ j) -
         obsW (activeRater (e₀ + 1)) h (ξ j)) <
        (3 / 2 : ℝ) * delta0 P * (epochLen (e₀ + 1) : ℝ)
  have hbound : ∀ α ∈ A_prev,
      ∑ ξ ∈ Finset.univ.filter (Q α),
        prodPMF (blockPMF P (frozenDist (e₀ + 1) α)) (epochLen (e₀ + 1)) ξ ≤
        26 * Real.exp (-(1 / 2 : ℝ) * (delta0 P) ^ 2 * (epochLen (e₀ + 1) : ℝ)) := by
    intro α hα
    have hα_mem := (Finset.mem_filter.1 hα).2
    have hfrz := step2_frozen_mass P he₀ α hα_mem.2.1 hα_mem.2.2
    have hμ0 := fun ξ => blockPMF_nonneg P (frozenDist_nonneg (e₀ + 1) α) ξ
    have hμ1 := sum_blockPMF_eq_one P (sum_frozenDist (e₀ + 1) α)
    let Sh : Map3 → Finset (Fin (epochLen (e₀ + 1)) → BlockObs) := fun h =>
      Finset.univ.filter (fun ξ =>
        ∑ j : Fin (epochLen (e₀ + 1)),
          (obsW (activeRater (e₀ + 1)) (piStar e₀ α) (ξ j) -
           obsW (activeRater (e₀ + 1)) h (ξ j)) <
          (3 / 2 : ℝ) * delta0 P * (epochLen (e₀ + 1) : ℝ))
    have hsub : Finset.univ.filter (Q α) ⊆ (Finset.univ.erase (piStar e₀ α)).biUnion Sh := by
      intro ξ hξ
      rcases (Finset.mem_filter.1 hξ).2 with ⟨h, hne, hlt⟩
      exact Finset.mem_biUnion.2 ⟨h, Finset.mem_erase.2 ⟨hne, Finset.mem_univ h⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ ξ, hlt⟩⟩
    have hterm : ∀ h ∈ Finset.univ.erase (piStar e₀ α),
        ∑ ξ ∈ Sh h, prodPMF (blockPMF P (frozenDist (e₀ + 1) α)) (epochLen (e₀ + 1)) ξ ≤
          Real.exp (-(1 / 2 : ℝ) * (delta0 P) ^ 2 * (epochLen (e₀ + 1) : ℝ)) := by
      intro h hh
      have hne : h ≠ piStar e₀ α := (Finset.mem_erase.1 hh).1
      have hdrift := block_lockin_drift P (activeRater (e₀ + 1))
        (frozenDist_nonneg (e₀ + 1) α) (sum_frozenDist (e₀ + 1) α)
        (piStar_bijective e₀ α) hfrz hne
      have hfilt : Sh h = Finset.univ.filter (fun ξ : Fin (epochLen (e₀ + 1)) → BlockObs =>
          ∑ j : Fin (epochLen (e₀ + 1)),
            (obsW (activeRater (e₀ + 1)) (piStar e₀ α) (ξ j) -
             obsW (activeRater (e₀ + 1)) h (ξ j)) <
            (epochLen (e₀ + 1) : ℝ) * (2 * delta0 P) -
              ((1 / 2 : ℝ) * delta0 P * (epochLen (e₀ + 1) : ℝ))) := by
        ext ξ
        simp only [Sh, Finset.mem_filter, Finset.mem_univ, true_and]
        have : (epochLen (e₀ + 1) : ℝ) * (2 * delta0 P) -
            (1 / 2 : ℝ) * delta0 P * (epochLen (e₀ + 1) : ℝ) =
            (3 / 2 : ℝ) * delta0 P * (epochLen (e₀ + 1) : ℝ) := by ring
        rw [this]
      rw [hfilt]
      have hh' := hoeffding_fin_prod_lt_of_mean_ge hμ0 hμ1 (epochLen_pos (e₀ + 1))
        (fun ξ => obsW (activeRater (e₀ + 1)) (piStar e₀ α) ξ - obsW (activeRater (e₀ + 1)) h ξ)
        (obsW_sub_mem_diffIcc (activeRater (e₀ + 1)) (piStar_bijective e₀ α) h)
        (diffHi_sub_diffLo_le_one h) hdrift
        (t := (1 / 2 : ℝ) * delta0 P * (epochLen (e₀ + 1) : ℝ))
        (by have := delta0_pos P; positivity)
      refine hh'.trans (le_of_eq (congrArg Real.exp ?_))
      have hLne : (epochLen (e₀ + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ne_of_gt (epochLen_pos _))
      field_simp [hLne]
    calc
      ∑ ξ ∈ Finset.univ.filter (Q α), prodPMF (blockPMF P (frozenDist (e₀ + 1) α)) (epochLen (e₀ + 1)) ξ
        ≤ ∑ ξ ∈ (Finset.univ.erase (piStar e₀ α)).biUnion Sh,
            prodPMF (blockPMF P (frozenDist (e₀ + 1) α)) (epochLen (e₀ + 1)) ξ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ξ _ _ => prodPMF_nonneg hμ0 _ ξ)
      _ ≤ ∑ h ∈ Finset.univ.erase (piStar e₀ α),
            ∑ ξ ∈ Sh h, prodPMF (blockPMF P (frozenDist (e₀ + 1) α)) (epochLen (e₀ + 1)) ξ :=
          sum_biUnion_le_of_nonneg _ Sh _ (fun ξ => prodPMF_nonneg hμ0 _ ξ)
      _ ≤ ∑ _h ∈ Finset.univ.erase (piStar e₀ α),
            Real.exp (-(1 / 2 : ℝ) * (delta0 P) ^ 2 * (epochLen (e₀ + 1) : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = 26 * Real.exp (-(1 / 2 : ℝ) * (delta0 P) ^ 2 * (epochLen (e₀ + 1) : ℝ)) := by
          rw [Finset.sum_const, card_erase_map3, nsmul_eq_mul]; norm_num
  have hfull := epoch_full_event_prob_le P h1' A_prev Q
    (26 * Real.exp (-(1 / 2 : ℝ) * (delta0 P) ^ 2 * (epochLen (e₀ + 1) : ℝ)))
    (by positivity) hbound
  refine (le_of_eq ?_).trans hfull
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext z
  simp only [S, A3_pref, Q, fullEpochObs, Finset.mem_filter, Finset.mem_univ, true_and,
    not_forall, not_le, exists_prop]
  have hWeq : ∀ (f : Map3) (j : Fin (epochLen (e₀ + 1))),
      obsW (activeRater (e₀ + 1)) f
        (extractBlockObs (activeRater (e₀ + 1)) z (epochStart (e₀ + 1) + j.1 + 1) (by omega)
          (by rw [epochStart_succ h1']; omega)) =
      WR (activeRater (e₀ + 1)) z (epochStart (e₀ + 1) + j.1 + 1) (by omega)
        (by rw [epochStart_succ h1']; omega) f :=
    fun f j => obsW_extractBlockObs (activeRater (e₀ + 1)) z _ _ _ f
  simp_rw [hWeq]

-- ============================================================================
-- Section 18: Section 5, Step 4 — Inductive Lock-In and Realized Stabilization
-- ============================================================================

noncomputable def Gstart_pref (P : CovSignLaw) (e₀ j : ℕ) (he₀ : 2 ≤ e₀) (hj : e₀ + 2 ≤ j) :
    Finset (Prefix (5 * epochStart j)) :=
  have hN1 : 5 * epochStart e₀ ≤ 5 * epochStart j :=
    Nat.mul_le_mul_left 5 (epochStart_mono (by omega))
  have hN2 : 5 * epochStart (e₀ + 1) ≤ 5 * epochStart j :=
    Nat.mul_le_mul_left 5 (epochStart_mono (by omega))
  have hN3 : 5 * epochStart (e₀ + 2) ≤ 5 * epochStart j :=
    Nat.mul_le_mul_left 5 (epochStart_mono hj)
  Finset.univ.filter (fun α =>
    frestrictLe₂ hN1 α ∈ A1_pref P e₀ he₀ ∧
    frestrictLe₂ hN2 α ∈ A2a_pref P e₀ (by omega) ∧
    frestrictLe₂ hN2 α ∈ A2b_pref e₀ ∧
    frestrictLe₂ hN3 α ∈ A3_pref P e₀ ∧
    let πs := piStar e₀ (frestrictLe₂ hN2 α)
    (∀ h : Map3, h ≠ πs →
      delta0 P * (epochLen (j - 1) : ℝ) ≤
        cumScoreR peerMech (frozenRater j) (5 * epochStart j) α πs -
        cumScoreR peerMech (frozenRater j) (5 * epochStart j) α h) ∧
    (∀ h : Map3, h ≠ πs →
      marginThresh P e₀ j ≤
        cumScoreR peerMech (activeRater j) (5 * epochStart j) α πs -
        cumScoreR peerMech (activeRater j) (5 * epochStart j) α h))

noncomputable def evGstart (P : CovSignLaw) (e₀ j : ℕ) (he₀ : 2 ≤ e₀) (hj : e₀ + 2 ≤ j) :
    Set Trajectory :=
  cyl (Gstart_pref P e₀ j he₀ hj)

lemma step3_entry (P : CovSignLaw) {e₀ : ℕ} (he₀ : E_star P ≤ e₀) :
    evA1 P e₀ (by have := E_star_ge_six P; omega) ∩
    evA2a P e₀ (by have := E_star_ge_six P; omega) ∩
    evA2b e₀ ∩ evA3 P e₀ ⊆
    evGstart P e₀ (e₀ + 2) (by have := E_star_ge_six P; omega) le_rfl := by
  have he6 : 6 ≤ e₀ := (E_star_ge_six P).trans he₀
  have h1 : 1 ≤ e₀ := by omega
  have h2 : 2 ≤ e₀ := by omega
  have h1' : 1 ≤ e₀ + 1 := by omega
  intro ω hω
  rcases hω with ⟨⟨⟨hA1, hA2a⟩, hA2b⟩, hA3⟩
  simp only [evA1, evA2a, evA2b, evA3, evGstart, mem_cyl] at hA1 hA2a hA2b hA3 ⊢
  simp only [Gstart_pref, Finset.mem_filter, Finset.mem_univ, true_and, frestrictLe₂_frestrictLe]
  refine ⟨hA1, hA2a, hA2b, hA3, ?_, ?_⟩
  · -- Frozen rater of epoch e0 + 2 is activeRater (e0 + 1), which just locked in during epoch e0 + 1!
    intro h hne
    have hfrz : frozenRater (e₀ + 2) = activeRater (e₀ + 1) := frozenRater_succ (e₀ + 1)
    rw [hfrz]
    have hA3' := (Finset.mem_filter.1 hA3).2
    have hsum_ge := hA3' h (by simpa [frestrictLe₂_frestrictLe] using hne)
    simp only [frestrictLe₂_frestrictLe] at hsum_ge
    let z := frestrictLe (5 * epochStart (e₀ + 2)) ω
    have hdiff_eq :
        cumScoreR peerMech (activeRater (e₀ + 1)) (5 * epochStart (e₀ + 2)) z
          (piStar e₀ (frestrictLe (5 * epochStart (e₀ + 1)) ω)) -
        cumScoreR peerMech (activeRater (e₀ + 1)) (5 * epochStart (e₀ + 2)) z h =
        (cumScoreR peerMech (activeRater (e₀ + 1)) (5 * epochStart (e₀ + 1))
          (frestrictLe₂ (by rw [epochStart_succ h1']; omega) z)
          (piStar e₀ (frestrictLe (5 * epochStart (e₀ + 1)) ω)) -
         cumScoreR peerMech (activeRater (e₀ + 1)) (5 * epochStart (e₀ + 1))
          (frestrictLe₂ (by rw [epochStart_succ h1']; omega) z) h) +
        ∑ j : Fin (epochLen (e₀ + 1)),
          (WR (activeRater (e₀ + 1)) z (epochStart (e₀ + 1) + j.1 + 1) (by omega)
            (by rw [epochStart_succ h1']; omega)
            (piStar e₀ (frestrictLe (5 * epochStart (e₀ + 1)) ω)) -
           WR (activeRater (e₀ + 1)) z (epochStart (e₀ + 1) + j.1 + 1) (by omega)
            (by rw [epochStart_succ h1']; omega) h) := by
      rw [active_cumScore_full_epoch h1' z _, active_cumScore_full_epoch h1' z h,
        Finset.sum_sub_distrib]
      ring
    change delta0 P * (epochLen (e₀ + 2 - 1) : ℝ) ≤
      cumScoreR peerMech (activeRater (e₀ + 1)) (5 * epochStart (e₀ + 2)) z
        (piStar e₀ (frestrictLe (5 * epochStart (e₀ + 1)) ω)) -
      cumScoreR peerMech (activeRater (e₀ + 1)) (5 * epochStart (e₀ + 2)) z h
    rw [hdiff_eq]
    have hprior := prior_history_bound (e := e₀ + 1) (by omega) (activeRater (e₀ + 1))
      (frestrictLe₂ (by rw [epochStart_succ h1']; omega) z)
      (piStar e₀ (frestrictLe (5 * epochStart (e₀ + 1)) ω)) h
    have hT5a := lemma7_T5a P he₀
    have heq1 : e₀ + 1 - 1 = e₀ := by omega
    have heq2 : e₀ + 2 - 1 = e₀ + 1 := by omega
    rw [heq1] at hprior
    rw [heq2]
    linarith
  · -- Active rater of epoch e0 + 2 was frozen during epoch e0 + 1, keeping its gap > qrt L_{e0}.
    intro h hne
    have hact_eq : activeRater (e₀ + 2) = frozenRater (e₀ + 1) := activeRater_succ (e₀ + 1)
    have hfrz_eq : frozenRater (e₀ + 1) = activeRater e₀ := frozenRater_succ e₀
    have hconst : ∀ f : Map3,
        cumScoreR peerMech (activeRater (e₀ + 2)) (5 * epochStart (e₀ + 2))
          (frestrictLe (5 * epochStart (e₀ + 2)) ω) f =
        cumScoreR peerMech (activeRater e₀) (5 * epochStart (e₀ + 1))
          (frestrictLe (5 * epochStart (e₀ + 1)) ω) f := by
      intro f
      rw [hact_eq]
      have hc := frozen_cumScore_const (e := e₀ + 1) h1'
        (s := 5 * epochStart (e₀ + 2))
        (Nat.mul_le_mul_left 5 (epochStart_mono (by omega))) le_rfl
        (frestrictLe (5 * epochStart (e₀ + 2)) ω) f
      rw [hc, frestrictLe₂_frestrictLe, hfrz_eq]
    rw [hconst _, hconst h]
    have hgap := step2_leader_gap P he₀ (frestrictLe (5 * epochStart (e₀ + 1)) ω) hA2a hA2b h hne
    simp only [marginThresh, ↓reduceIte]
    exact le_of_lt hgap

-- Partial-sum score maintenance event B_j^score and realized-play event B_j^play.

noncomputable def Bscore_pref (P : CovSignLaw) (e₀ j : ℕ) (hj : e₀ + 2 ≤ j) :
    Finset (Prefix (5 * epochStart (j + 1))) := by
  classical
  have hN2 : 5 * epochStart (e₀ + 1) ≤ 5 * epochStart (j + 1) :=
    Nat.mul_le_mul_left 5 (epochStart_mono (by omega))
  have hj1 : 1 ≤ j := by omega
  exact Finset.univ.filter (fun z =>
    let πs := piStar e₀ (frestrictLe₂ hN2 z)
    ∀ h : Map3, h ≠ πs →
      (∀ ℓ : ℕ, 1 ≤ ℓ → (hℓ : ℓ ≤ epochLen j) →
        -(1 / 2 : ℝ) * marginThresh P e₀ j ≤
          ∑ k : Fin ℓ,
            (WR (activeRater j) z (epochStart j + k.1 + 1) (by omega)
              (by rw [epochStart_succ hj1]; omega) πs -
             WR (activeRater j) z (epochStart j + k.1 + 1) (by omega)
              (by rw [epochStart_succ hj1]; omega) h)) ∧
      delta0 P * (epochLen j : ℝ) ≤
        ∑ k : Fin (epochLen j),
          (WR (activeRater j) z (epochStart j + k.1 + 1) (by omega)
            (by rw [epochStart_succ hj1]; omega) πs -
           WR (activeRater j) z (epochStart j + k.1 + 1) (by omega)
            (by rw [epochStart_succ hj1]; omega) h))

noncomputable def Bplay_pref (e₀ j : ℕ) (hj : e₀ + 2 ≤ j) :
    Finset (Prefix (5 * epochStart (j + 1))) := by
  classical
  have hN2 : 5 * epochStart (e₀ + 1) ≤ 5 * epochStart (j + 1) :=
    Nat.mul_le_mul_left 5 (epochStart_mono (by omega))
  exact Finset.univ.filter (fun z =>
    let πs := piStar e₀ (frestrictLe₂ hN2 z)
    ∀ t : ℕ, (ht1 : 5 * epochStart j < t) → (ht2 : t ≤ 5 * epochStart (j + 1)) →
      prefF z t (by omega) ht2 = πs ∧ prefG z t (by omega) ht2 = πs)

noncomputable def evBscore (P : CovSignLaw) (e₀ j : ℕ) (hj : e₀ + 2 ≤ j) : Set Trajectory :=
  cyl (Bscore_pref P e₀ j hj)

noncomputable def evBplay (e₀ j : ℕ) (hj : e₀ + 2 ≤ j) : Set Trajectory :=
  cyl (Bplay_pref e₀ j hj)

-- Step 4(1): Inductive preservation G_start(j) ∩ B_j^score ⊆ G_start(j + 1).

lemma step4_inductive_preservation (P : CovSignLaw) {e₀ j : ℕ}
    (he₀ : 2 ≤ e₀) (hj : e₀ + 2 ≤ j) :
    evGstart P e₀ j he₀ hj ∩ evBscore P e₀ j hj ⊆
      evGstart P e₀ (j + 1) he₀ (by omega) := by
  classical
  have hj1 : 1 ≤ j := by omega
  intro ω ⟨hG, hB⟩
  simp only [evGstart, evBscore, mem_cyl] at hG hB ⊢
  simp only [Gstart_pref, Finset.mem_filter, Finset.mem_univ, true_and, frestrictLe₂_frestrictLe] at hG ⊢
  rcases hG with ⟨hA1, hA2a, hA2b, hA3, hfrz_gap, hact_gap⟩
  have hB' := (Finset.mem_filter.1 hB).2
  simp only [frestrictLe₂_frestrictLe] at hB'
  refine ⟨hA1, hA2a, hA2b, hA3, ?_, ?_⟩
  · -- Frozen rater in epoch j + 1 is activeRater j, whose margin grew by >= delta0 * L_j!
    intro h hne
    rw [frozenRater_succ]
    let z := frestrictLe (5 * epochStart (j + 1)) ω
    have hdiff_eq :
        cumScoreR peerMech (activeRater j) (5 * epochStart (j + 1)) z
          (piStar e₀ (frestrictLe (5 * epochStart (e₀ + 1)) ω)) -
        cumScoreR peerMech (activeRater j) (5 * epochStart (j + 1)) z h =
        (cumScoreR peerMech (activeRater j) (5 * epochStart j)
          (frestrictLe (5 * epochStart j) ω)
          (piStar e₀ (frestrictLe (5 * epochStart (e₀ + 1)) ω)) -
         cumScoreR peerMech (activeRater j) (5 * epochStart j)
          (frestrictLe (5 * epochStart j) ω) h) +
        ∑ k : Fin (epochLen j),
          (WR (activeRater j) z (epochStart j + k.1 + 1) (by omega)
            (by rw [epochStart_succ hj1]; omega)
            (piStar e₀ (frestrictLe (5 * epochStart (e₀ + 1)) ω)) -
           WR (activeRater j) z (epochStart j + k.1 + 1) (by omega)
            (by rw [epochStart_succ hj1]; omega) h) := by
      rw [active_cumScore_full_epoch hj1 z _, active_cumScore_full_epoch hj1 z h,
        frestrictLe₂_frestrictLe, Finset.sum_sub_distrib]
      ring
    change delta0 P * (epochLen (j + 1 - 1) : ℝ) ≤
      cumScoreR peerMech (activeRater j) (5 * epochStart (j + 1)) z
        (piStar e₀ (frestrictLe (5 * epochStart (e₀ + 1)) ω)) -
      cumScoreR peerMech (activeRater j) (5 * epochStart (j + 1)) z h
    rw [hdiff_eq]
    have h1 := hact_gap h hne
    have h2 := (hB' h hne).2
    have hMpos := marginThresh_pos P e₀ j
    have heqj : j + 1 - 1 = j := by omega
    rw [heqj]
    linarith
  · -- Active rater in epoch j + 1 was frozen during epoch j, preserving gap >= delta0 * L_{j-1} = M_{j+1}.
    intro h hne
    have hconst : ∀ f : Map3,
        cumScoreR peerMech (activeRater (j + 1)) (5 * epochStart (j + 1))
          (frestrictLe (5 * epochStart (j + 1)) ω) f =
        cumScoreR peerMech (frozenRater j) (5 * epochStart j)
          (frestrictLe (5 * epochStart j) ω) f := by
      intro f
      rw [activeRater_succ]
      have hc := frozen_cumScore_const (e := j) hj1
        (s := 5 * epochStart (j + 1))
        (Nat.mul_le_mul_left 5 (epochStart_mono (by omega))) le_rfl
        (frestrictLe (5 * epochStart (j + 1)) ω) f
      rw [hc, frestrictLe₂_frestrictLe]
    rw [hconst _, hconst h]
    have hne_eq : j + 1 ≠ e₀ + 2 := by omega
    have hM : marginThresh P e₀ (j + 1) = delta0 P * (epochLen (j - 1) : ℝ) := by
      unfold marginThresh
      rw [if_neg hne_eq]
      have : j + 1 - 2 = j - 1 := by omega
      rw [this]
    rw [hM]
    exact hfrz_gap h hne

-- Generic prefix marginalization for product PMFs (kept polymorphic in n for fast elaboration).

private lemma prodPMF_prefix_marginal {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ}
    (hμ1 : ∑ ω : Ω, μ ω = 1) {n ℓ : ℕ} (hℓ : ℓ ≤ n)
    (R : (Fin ℓ → Ω) → Prop) [DecidablePred R] :
    ∑ ξ ∈ Finset.univ.filter (fun ξ : Fin n → Ω =>
        R (fun k : Fin ℓ => ξ ⟨k.1, by omega⟩)),
      prodPMF μ n ξ =
    ∑ η ∈ Finset.univ.filter R, prodPMF μ ℓ η := by
  let splitPref : (Fin n → Ω) ≃ (Fin ℓ → Ω) × (Fin (n - ℓ) → Ω) :=
    { toFun := fun ξ => (fun k => ξ ⟨k.1, by omega⟩, fun k => ξ ⟨ℓ + k.1, by omega⟩)
      invFun := fun p i => if hi : i.1 < ℓ then p.1 ⟨i.1, hi⟩ else p.2 ⟨i.1 - ℓ, by omega⟩
      left_inv := fun ξ => funext fun i => by
        by_cases hi : i.1 < ℓ
        · simp [hi]
        · simp only [hi, ↓reduceDIte]
          have heqi : (⟨ℓ + (i.1 - ℓ), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
          rw [heqi]
      right_inv := fun p => Prod.ext
        (funext fun k => by simp [k.2])
        (funext fun k => by
          have hnot : ¬ (ℓ + k.1 < ℓ) := by omega
          simp only [hnot, ↓reduceDIte]
          have heqk : (⟨ℓ + k.1 - ℓ, by omega⟩ : Fin (n - ℓ)) = k := Fin.ext (by dsimp; omega)
          rw [heqk]) }
  have hprod_split : ∀ (η₁ : Fin ℓ → Ω) (η₂ : Fin (n - ℓ) → Ω),
      prodPMF μ n (splitPref.symm (η₁, η₂)) =
        prodPMF μ ℓ η₁ * prodPMF μ (n - ℓ) η₂ := by
    intro η₁ η₂
    unfold prodPMF
    have hadd : ℓ + (n - ℓ) = n := Nat.add_sub_of_le hℓ
    rw [← (finCongr hadd).prod_comp, Fin.prod_univ_add]
    congr 1
    · refine Finset.prod_congr rfl fun k _ => ?_
      simp [splitPref, k.2]
    · refine Finset.prod_congr rfl fun k _ => ?_
      have hnot : ¬ (ℓ + k.1 < ℓ) := by omega
      have hval : (finCongr hadd (Fin.natAdd ℓ k)).1 = ℓ + k.1 := rfl
      change μ (if hi : (finCongr hadd (Fin.natAdd ℓ k)).1 < ℓ then
        η₁ ⟨_, hi⟩ else η₂ ⟨(finCongr hadd (Fin.natAdd ℓ k)).1 - ℓ, _⟩) = μ (η₂ k)
      simp only [hval, hnot, ↓reduceDIte]
      have heqk : (⟨ℓ + k.1 - ℓ, by omega⟩ : Fin (n - ℓ)) = k := Fin.ext (by dsimp; omega)
      rw [heqk]
  rw [Finset.sum_filter, ← splitPref.symm.sum_comp, Fintype.sum_prod_type]
  have hrew : ∀ (η₁ : Fin ℓ → Ω) (η₂ : Fin (n - ℓ) → Ω),
      (if R (fun k : Fin ℓ => splitPref.symm (η₁, η₂) ⟨k.1, by omega⟩) then
        prodPMF μ n (splitPref.symm (η₁, η₂)) else 0) =
      (if R η₁ then prodPMF μ ℓ η₁ else 0) * prodPMF μ (n - ℓ) η₂ := by
    intro η₁ η₂
    have h1 : (fun k : Fin ℓ => splitPref.symm (η₁, η₂) ⟨k.1, by omega⟩) = η₁ := by
      funext k; simp [splitPref, k.2]
    rw [h1, hprod_split]
    split_ifs <;> ring
  simp_rw [hrew, ← Finset.mul_sum, sum_prodPMF_eq_one hμ1 (n - ℓ), mul_one, ← Finset.sum_filter]

-- Step 4(2): Failure bound on Pr(G_start(j) ∩ (B_j^score)^c).

lemma step4_score_fail_bound (P : CovSignLaw) {e₀ j : ℕ}
    (he₀ : E_star P ≤ e₀) (hj : e₀ + 2 ≤ j) :
    processMeasure peerMech P
      (evGstart P e₀ j (by have := E_star_ge_six P; omega) hj ∩ (evBscore P e₀ j hj)ᶜ) ≤
      ENNReal.ofReal (26 * (1 / (8 * (delta0 P) ^ 2) *
        Real.exp (-4 * delta0 P * marginThresh P e₀ j) +
        Real.exp (-2 * (delta0 P) ^ 2 * (epochLen j : ℝ)))) := by
  have he6 : 6 ≤ e₀ := (E_star_ge_six P).trans he₀
  have h2 : 2 ≤ e₀ := by omega
  have hj1 : 1 ≤ j := by omega
  have hN2j : 5 * epochStart (e₀ + 1) ≤ 5 * epochStart j :=
    Nat.mul_le_mul_left 5 (epochStart_mono (by omega))
  let S : Finset (Prefix (5 * epochStart (j + 1))) :=
    Finset.univ.filter (fun z =>
      frestrictLe₂ (by rw [epochStart_succ hj1]; omega) z ∈ Gstart_pref P e₀ j h2 hj ∧
      z ∉ Bscore_pref P e₀ j hj)
  have hset : evGstart P e₀ j h2 hj ∩ (evBscore P e₀ j hj)ᶜ = cyl S := by
    ext ω
    simp [evGstart, evBscore, S, cyl, frestrictLe₂_frestrictLe]
  rw [hset]
  apply processMeasure_cylinder_le
  let Q : Prefix (5 * epochStart j) → (Fin (epochLen j) → BlockObs) → Prop :=
    fun α ξ =>
      let πs := piStar e₀ (frestrictLe₂ hN2j α)
      ∃ h : Map3, h ≠ πs ∧
        ((∃ (ℓ : ℕ) (hℓ : ℓ ∈ Finset.Icc 1 (epochLen j)),
          ∑ k : Fin ℓ,
            (obsW (activeRater j) πs (ξ ⟨k.1, by have := (Finset.mem_Icc.1 hℓ).2; omega⟩) -
             obsW (activeRater j) h (ξ ⟨k.1, by have := (Finset.mem_Icc.1 hℓ).2; omega⟩)) <
            -(1 / 2 : ℝ) * marginThresh P e₀ j) ∨
         ∑ k : Fin (epochLen j),
           (obsW (activeRater j) πs (ξ k) - obsW (activeRater j) h (ξ k)) <
           delta0 P * (epochLen j : ℝ))
  have hbound : ∀ α ∈ Gstart_pref P e₀ j h2 hj,
      ∑ ξ ∈ Finset.univ.filter (Q α),
        prodPMF (blockPMF P (frozenDist j α)) (epochLen j) ξ ≤
        26 * (1 / (8 * (delta0 P) ^ 2) *
          Real.exp (-4 * delta0 P * marginThresh P e₀ j) +
          Real.exp (-2 * (delta0 P) ^ 2 * (epochLen j : ℝ))) := by
    intro α hα
    let πs := piStar e₀ (frestrictLe₂ hN2j α)
    have hπs_bij : Function.Bijective πs := piStar_bijective e₀ _
    have hfrz_gap := (Finset.mem_filter.1 hα).2.2.2.2.2.1
    have hT5b := (lemma7_T5b P he₀ hj).1
    have hfrz_mass : 1 - eps0 P ≤ frozenDist j α πs := by
      unfold frozenDist
      have hconc := hedge_leader_concentration
        (cumScoreR peerMech (frozenRater j) (5 * epochStart j) α)
        πs (delta0 P * (epochLen (j - 1) : ℝ)) hfrz_gap
      have heps := eps0_pos P
      have h1 : Real.exp (Real.log (26 / eps0 P)) ≤
          Real.exp (delta0 P * (epochLen (j - 1) : ℝ)) := Real.exp_le_exp.2 hT5b
      rw [Real.exp_log (div_pos (by norm_num) heps)] at h1
      have h2' : 26 * Real.exp (-(delta0 P * (epochLen (j - 1) : ℝ))) ≤ eps0 P := by
        have hmul : Real.exp (-(delta0 P * (epochLen (j - 1) : ℝ))) *
            Real.exp (delta0 P * (epochLen (j - 1) : ℝ)) = 1 := by
          rw [← Real.exp_add]; simp
        have h2'' : 26 ≤ eps0 P * Real.exp (delta0 P * (epochLen (j - 1) : ℝ)) := by
          rw [div_le_iff₀ heps] at h1
          linarith
        nlinarith [mul_le_mul_of_nonneg_left h2''
          (le_of_lt (Real.exp_pos (-(delta0 P * (epochLen (j - 1) : ℝ)))))]
      linarith
    have hμ0 := fun ξ => blockPMF_nonneg P (frozenDist_nonneg j α) ξ
    have hμ1 := sum_blockPMF_eq_one P (sum_frozenDist j α)
    let μ := blockPMF P (frozenDist j α)
    -- Now bound each competing map h ≠ πs via union bound over ℓ = 1..L_j plus final ℓ = L_j.
    let Sh : Map3 → Finset (Fin (epochLen j) → BlockObs) := fun h =>
      (Finset.Icc 1 (epochLen j)).biUnion (fun ℓ =>
        Finset.univ.filter (fun ξ =>
          if hℓ : ℓ ≤ epochLen j then
            ∑ k : Fin ℓ, (obsW (activeRater j) πs (ξ ⟨k.1, by omega⟩) -
              obsW (activeRater j) h (ξ ⟨k.1, by omega⟩)) < -(1 / 2 : ℝ) * marginThresh P e₀ j
          else False)) ∪
      Finset.univ.filter (fun ξ =>
        ∑ k : Fin (epochLen j), (obsW (activeRater j) πs (ξ k) - obsW (activeRater j) h (ξ k)) <
          delta0 P * (epochLen j : ℝ))
    have hsubQ : Finset.univ.filter (Q α) ⊆ (Finset.univ.erase πs).biUnion Sh := by
      intro ξ hξ
      rcases (Finset.mem_filter.1 hξ).2 with ⟨h, hne, h1 | h2'⟩
      · rcases h1 with ⟨ℓ, hℓ, hlt⟩
        have hℓ2 := (Finset.mem_Icc.1 hℓ).2
        refine Finset.mem_biUnion.2 ⟨h, Finset.mem_erase.2 ⟨hne, Finset.mem_univ h⟩, ?_⟩
        refine Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨ℓ, hℓ, ?_⟩)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, dif_pos hℓ2]
        exact hlt
      · refine Finset.mem_biUnion.2 ⟨h, Finset.mem_erase.2 ⟨hne, Finset.mem_univ h⟩, ?_⟩
        exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ ξ, h2'⟩)
    have hterm_h : ∀ h ∈ Finset.univ.erase πs,
        ∑ ξ ∈ Sh h, prodPMF μ (epochLen j) ξ ≤
          1 / (8 * (delta0 P) ^ 2) * Real.exp (-4 * delta0 P * marginThresh P e₀ j) +
          Real.exp (-2 * (delta0 P) ^ 2 * (epochLen j : ℝ)) := by
      intro h hh
      have hne : h ≠ πs := (Finset.mem_erase.1 hh).1
      have hdrift := block_lockin_drift P (activeRater j)
        (frozenDist_nonneg j α) (sum_frozenDist j α) hπs_bij hfrz_mass hne
      let V : BlockObs → ℝ := fun ξ => obsW (activeRater j) πs ξ - obsW (activeRater j) h ξ
      have hV_Icc : ∀ ξ, V ξ ∈ Set.Icc (diffLo h) (diffHi h) :=
        obsW_sub_mem_diffIcc (activeRater j) hπs_bij h
      -- Bound each intermediate ℓ ∈ [1, L_j].
      have hmid_le : ∀ ℓ ∈ Finset.Icc 1 (epochLen j),
          ∑ ξ ∈ Finset.univ.filter (fun ξ : Fin (epochLen j) → BlockObs =>
              if hℓ : ℓ ≤ epochLen j then
                ∑ k : Fin ℓ, V (ξ ⟨k.1, by omega⟩) < -(1 / 2 : ℝ) * marginThresh P e₀ j
              else False),
            prodPMF μ (epochLen j) ξ ≤
            Real.exp (-4 * delta0 P * marginThresh P e₀ j) *
              Real.exp (-(8 * (delta0 P) ^ 2) * (ℓ : ℝ)) := by
        intro ℓ hℓ
        have hℓ1 := (Finset.mem_Icc.1 hℓ).1
        have hℓ2 := (Finset.mem_Icc.1 hℓ).2
        have hfilt_eq : Finset.univ.filter (fun ξ : Fin (epochLen j) → BlockObs =>
              if hℓ : ℓ ≤ epochLen j then
                ∑ k : Fin ℓ, V (ξ ⟨k.1, by omega⟩) < -(1 / 2 : ℝ) * marginThresh P e₀ j
              else False) =
            Finset.univ.filter (fun ξ : Fin (epochLen j) → BlockObs =>
              ∑ k : Fin ℓ, V (ξ ⟨k.1, by omega⟩) < -(1 / 2 : ℝ) * marginThresh P e₀ j) := by
          ext ξ; simp [hℓ2]
        rw [hfilt_eq, prodPMF_prefix_marginal hμ1 hℓ2
          (fun η => ∑ k : Fin ℓ, V (η k) < -(1 / 2 : ℝ) * marginThresh P e₀ j)]
        have ht_nn : 0 ≤ (1 / 2 : ℝ) * marginThresh P e₀ j + 2 * delta0 P * (ℓ : ℝ) := by
          have := marginThresh_pos P e₀ j
          have := delta0_pos P
          positivity
        have hfilt2 : Finset.univ.filter (fun η : Fin ℓ → BlockObs =>
              ∑ k : Fin ℓ, V (η k) < -(1 / 2 : ℝ) * marginThresh P e₀ j) =
            Finset.univ.filter (fun η : Fin ℓ → BlockObs =>
              ∑ k : Fin ℓ, V (η k) < (ℓ : ℝ) * (2 * delta0 P) -
                ((1 / 2 : ℝ) * marginThresh P e₀ j + 2 * delta0 P * (ℓ : ℝ))) := by
          ext η; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have : (ℓ : ℝ) * (2 * delta0 P) -
              ((1 / 2 : ℝ) * marginThresh P e₀ j + 2 * delta0 P * (ℓ : ℝ)) =
              -(1 / 2 : ℝ) * marginThresh P e₀ j := by ring
          rw [this]
        rw [hfilt2]
        have hh' := hoeffding_fin_prod_lt_of_mean_ge hμ0 hμ1 hℓ1 V hV_Icc
          (diffHi_sub_diffLo_le_one h) hdrift
          (t := (1 / 2 : ℝ) * marginThresh P e₀ j + 2 * delta0 P * (ℓ : ℝ)) ht_nn
        refine hh'.trans ?_
        rw [← Real.exp_add]
        apply Real.exp_le_exp.2
        have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.2 (by omega)
        have hM2_nn : 0 ≤ (marginThresh P e₀ j) ^ 2 / (2 * (ℓ : ℝ)) := by positivity
        have halg : -2 * ((1 / 2 : ℝ) * marginThresh P e₀ j + 2 * delta0 P * (ℓ : ℝ)) ^ 2 / (ℓ : ℝ) =
            -((marginThresh P e₀ j) ^ 2 / (2 * (ℓ : ℝ))) +
              (-4 * delta0 P * marginThresh P e₀ j + -(8 * (delta0 P) ^ 2) * (ℓ : ℝ)) := by
          field_simp [ne_of_gt hℓpos]
          ring
        linarith
      -- Bound final sum ℓ = L_j.
      have hfinal_le :
          ∑ ξ ∈ Finset.univ.filter (fun ξ : Fin (epochLen j) → BlockObs =>
              ∑ k : Fin (epochLen j), V (ξ k) < delta0 P * (epochLen j : ℝ)),
            prodPMF μ (epochLen j) ξ ≤
            Real.exp (-2 * (delta0 P) ^ 2 * (epochLen j : ℝ)) := by
        have hfilt2 : Finset.univ.filter (fun ξ : Fin (epochLen j) → BlockObs =>
              ∑ k : Fin (epochLen j), V (ξ k) < delta0 P * (epochLen j : ℝ)) =
            Finset.univ.filter (fun ξ : Fin (epochLen j) → BlockObs =>
              ∑ k : Fin (epochLen j), V (ξ k) <
                (epochLen j : ℝ) * (2 * delta0 P) - delta0 P * (epochLen j : ℝ)) := by
          ext ξ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have : (epochLen j : ℝ) * (2 * delta0 P) - delta0 P * (epochLen j : ℝ) =
              delta0 P * (epochLen j : ℝ) := by ring
          rw [this]
        rw [hfilt2]
        have hh' := hoeffding_fin_prod_lt_of_mean_ge hμ0 hμ1 (epochLen_pos j) V hV_Icc
          (diffHi_sub_diffLo_le_one h) hdrift
          (t := delta0 P * (epochLen j : ℝ)) (by have := delta0_pos P; positivity)
        refine hh'.trans (le_of_eq (congrArg Real.exp ?_))
        have hLne : (epochLen j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ne_of_gt (epochLen_pos j))
        field_simp [hLne]
      have hunion_le : ∑ ξ ∈ Sh h, prodPMF μ (epochLen j) ξ ≤
          (∑ ℓ ∈ Finset.Icc 1 (epochLen j),
            ∑ ξ ∈ Finset.univ.filter (fun ξ : Fin (epochLen j) → BlockObs =>
              if hℓ : ℓ ≤ epochLen j then
                ∑ k : Fin ℓ, V (ξ ⟨k.1, by omega⟩) < -(1 / 2 : ℝ) * marginThresh P e₀ j
              else False), prodPMF μ (epochLen j) ξ) +
          ∑ ξ ∈ Finset.univ.filter (fun ξ : Fin (epochLen j) → BlockObs =>
              ∑ k : Fin (epochLen j), V (ξ k) < delta0 P * (epochLen j : ℝ)),
            prodPMF μ (epochLen j) ξ := by
        calc
          ∑ ξ ∈ Sh h, prodPMF μ (epochLen j) ξ
            ≤ (∑ ξ ∈ (Finset.Icc 1 (epochLen j)).biUnion _, prodPMF μ (epochLen j) ξ) +
              (∑ ξ ∈ Finset.univ.filter _, prodPMF μ (epochLen j) ξ) :=
              sum_union_le_of_nonneg _ _ _ (fun ξ => prodPMF_nonneg hμ0 _ ξ)
          _ ≤ _ := add_le_add_right
              (sum_biUnion_le_of_nonneg _ _ _ (fun ξ => prodPMF_nonneg hμ0 _ ξ)) _
      have hgeom : ∑ ℓ ∈ Finset.Icc 1 (epochLen j),
          Real.exp (-4 * delta0 P * marginThresh P e₀ j) *
            Real.exp (-(8 * (delta0 P) ^ 2) * (ℓ : ℝ)) ≤
          1 / (8 * (delta0 P) ^ 2) * Real.exp (-4 * delta0 P * marginThresh P e₀ j) := by
        rw [← Finset.mul_sum]
        have hs := sum_exp_neg_le_inv (x := 8 * (delta0 P) ^ 2)
          (by have := delta0_pos P; positivity) (epochLen j)
        have hexp_nn : 0 ≤ Real.exp (-4 * delta0 P * marginThresh P e₀ j) := le_of_lt (Real.exp_pos _)
        have := mul_le_mul_of_nonneg_left hs hexp_nn
        linarith [show Real.exp (-4 * delta0 P * marginThresh P e₀ j) * (1 / (8 * (delta0 P) ^ 2)) =
          1 / (8 * (delta0 P) ^ 2) * Real.exp (-4 * delta0 P * marginThresh P e₀ j) by ring]
      exact hunion_le.trans (add_le_add ((Finset.sum_le_sum hmid_le).trans hgeom) hfinal_le)
    calc
      ∑ ξ ∈ Finset.univ.filter (Q α), prodPMF μ (epochLen j) ξ
        ≤ ∑ ξ ∈ (Finset.univ.erase πs).biUnion Sh, prodPMF μ (epochLen j) ξ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubQ (fun ξ _ _ => prodPMF_nonneg hμ0 _ ξ)
      _ ≤ ∑ h ∈ Finset.univ.erase πs, ∑ ξ ∈ Sh h, prodPMF μ (epochLen j) ξ :=
          sum_biUnion_le_of_nonneg _ Sh _ (fun ξ => prodPMF_nonneg hμ0 _ ξ)
      _ ≤ ∑ _h ∈ Finset.univ.erase πs,
            (1 / (8 * (delta0 P) ^ 2) * Real.exp (-4 * delta0 P * marginThresh P e₀ j) +
             Real.exp (-2 * (delta0 P) ^ 2 * (epochLen j : ℝ))) :=
          Finset.sum_le_sum hterm_h
      _ = 26 * (1 / (8 * (delta0 P) ^ 2) * Real.exp (-4 * delta0 P * marginThresh P e₀ j) +
            Real.exp (-2 * (delta0 P) ^ 2 * (epochLen j : ℝ))) := by
          rw [Finset.sum_const, card_erase_map3, nsmul_eq_mul]; norm_num
  have hB0 : 0 ≤ 26 * (1 / (8 * (delta0 P) ^ 2) *
      Real.exp (-4 * delta0 P * marginThresh P e₀ j) +
      Real.exp (-2 * (delta0 P) ^ 2 * (epochLen j : ℝ))) := by
    have := delta0_pos P
    have := Real.exp_pos (-4 * delta0 P * marginThresh P e₀ j)
    have := Real.exp_pos (-2 * (delta0 P) ^ 2 * (epochLen j : ℝ))
    positivity
  have hfull := epoch_full_event_prob_le P hj1 (Gstart_pref P e₀ j h2 hj) Q _ hB0 hbound
  refine (le_of_eq ?_).trans hfull
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext z
  simp only [S, Bscore_pref, Q, fullEpochObs, Finset.mem_filter, Finset.mem_univ, true_and]
  have hrest_eq : frestrictLe₂ hN2j (frestrictLe₂ (by rw [epochStart_succ hj1]; omega) z) =
      frestrictLe₂ (Nat.mul_le_mul_left 5 (epochStart_mono (by omega))) z := by
    ext i; rfl
  simp_rw [hrest_eq]
  have hWeq : ∀ (f : Map3) (k : ℕ) (hk : k < epochLen j),
      obsW (activeRater j) f
        (extractBlockObs (activeRater j) z (epochStart j + k + 1) (by omega)
          (by rw [epochStart_succ hj1]; omega)) =
      WR (activeRater j) z (epochStart j + k + 1) (by omega)
        (by rw [epochStart_succ hj1]; omega) f :=
    fun f k hk => obsW_extractBlockObs (activeRater j) z _ _ _ f
  let αz := frestrictLe₂ (Nat.mul_le_mul_left 5 (epochStart_mono (by omega : e₀ + 1 ≤ j + 1))) z
  constructor
  · rintro ⟨hG, hnotB⟩
    refine ⟨hG, ?_⟩
    push_neg at hnotB
    rcases hnotB with ⟨h, hne, hfail⟩
    refine ⟨h, hne, ?_⟩
    by_cases h1 : ∀ ℓ : ℕ, 1 ≤ ℓ → (hℓ : ℓ ≤ epochLen j) →
        -(1 / 2 : ℝ) * marginThresh P e₀ j ≤
          ∑ k : Fin ℓ, (WR (activeRater j) z (epochStart j + k.1 + 1) (by omega)
            (by rw [epochStart_succ hj1]; omega) (piStar e₀ αz) -
            WR (activeRater j) z (epochStart j + k.1 + 1) (by omega)
            (by rw [epochStart_succ hj1]; omega) h)
    · right
      have hlt := hfail h1
      have hsum : ∑ k : Fin (epochLen j),
          (obsW (activeRater j) (piStar e₀ αz)
            (extractBlockObs (activeRater j) z (epochStart j + k.1 + 1) (by omega)
              (by rw [epochStart_succ hj1]; omega)) -
           obsW (activeRater j) h
            (extractBlockObs (activeRater j) z (epochStart j + k.1 + 1) (by omega)
              (by rw [epochStart_succ hj1]; omega))) =
          ∑ k : Fin (epochLen j),
          (WR (activeRater j) z (epochStart j + k.1 + 1) (by omega)
            (by rw [epochStart_succ hj1]; omega) (piStar e₀ αz) -
           WR (activeRater j) z (epochStart j + k.1 + 1) (by omega)
            (by rw [epochStart_succ hj1]; omega) h) :=
        Finset.sum_congr rfl fun k _ => by
          rw [hWeq _ k.1 k.2, hWeq _ k.1 k.2]
      exact hsum ▸ hlt
    · left
      push_neg at h1
      rcases h1 with ⟨ℓ, hℓ1, hℓ2, hlt⟩
      refine ⟨ℓ, Finset.mem_Icc.2 ⟨hℓ1, hℓ2⟩, ?_⟩
      have hsum : ∑ k : Fin ℓ,
          (obsW (activeRater j) (piStar e₀ αz)
            (extractBlockObs (activeRater j) z (epochStart j + k.1 + 1) (by omega)
              (by rw [epochStart_succ hj1]; omega)) -
           obsW (activeRater j) h
            (extractBlockObs (activeRater j) z (epochStart j + k.1 + 1) (by omega)
              (by rw [epochStart_succ hj1]; omega))) =
          ∑ k : Fin ℓ,
          (WR (activeRater j) z (epochStart j + k.1 + 1) (by omega)
            (by rw [epochStart_succ hj1]; omega) (piStar e₀ αz) -
           WR (activeRater j) z (epochStart j + k.1 + 1) (by omega)
            (by rw [epochStart_succ hj1]; omega) h) :=
        Finset.sum_congr rfl fun k _ => by
          rw [hWeq _ k.1 (by omega), hWeq _ k.1 (by omega)]
      exact hsum ▸ hlt
  · rintro ⟨hG, h, hne, hcase⟩
    refine ⟨hG, ?_⟩
    intro hB
    have hBh := hB h hne
    rcases hcase with ⟨ℓ, hℓ, hlt⟩ | h2'
    · have hℓ1 := (Finset.mem_Icc.1 hℓ).1
      have hℓ2 := (Finset.mem_Icc.1 hℓ).2
      have hge := hBh.1 ℓ hℓ1 hℓ2
      have hsum : ∑ k : Fin ℓ,
          (obsW (activeRater j) (piStar e₀ αz)
            (extractBlockObs (activeRater j) z (epochStart j + k.1 + 1) (by omega)
              (by rw [epochStart_succ hj1]; omega)) -
           obsW (activeRater j) h
            (extractBlockObs (activeRater j) z (epochStart j + k.1 + 1) (by omega)
              (by rw [epochStart_succ hj1]; omega))) =
          ∑ k : Fin ℓ,
          (WR (activeRater j) z (epochStart j + k.1 + 1) (by omega)
            (by rw [epochStart_succ hj1]; omega) (piStar e₀ αz) -
           WR (activeRater j) z (epochStart j + k.1 + 1) (by omega)
            (by rw [epochStart_succ hj1]; omega) h) :=
        Finset.sum_congr rfl fun k _ => by
          rw [hWeq _ k.1 (by omega), hWeq _ k.1 (by omega)]
      linarith
    · have hge := hBh.2
      have hsum : ∑ k : Fin (epochLen j),
          (obsW (activeRater j) (piStar e₀ αz)
            (extractBlockObs (activeRater j) z (epochStart j + k.1 + 1) (by omega)
              (by rw [epochStart_succ hj1]; omega)) -
           obsW (activeRater j) h
            (extractBlockObs (activeRater j) z (epochStart j + k.1 + 1) (by omega)
              (by rw [epochStart_succ hj1]; omega))) =
          ∑ k : Fin (epochLen j),
          (WR (activeRater j) z (epochStart j + k.1 + 1) (by omega)
            (by rw [epochStart_succ hj1]; omega) (piStar e₀ αz) -
           WR (activeRater j) z (epochStart j + k.1 + 1) (by omega)
            (by rw [epochStart_succ hj1]; omega) h) :=
        Finset.sum_congr rfl fun k _ => by
          rw [hWeq _ k.1 k.2, hWeq _ k.1 k.2]
      linarith

-- Step 4(3): Failure bound on Pr(G_start(j) ∩ B_j^score ∩ (B_j^play)^c).

lemma step4_play_fail_bound (P : CovSignLaw) {e₀ j : ℕ}
    (he₀ : E_star P ≤ e₀) (hj : e₀ + 2 ≤ j) :
    processMeasure peerMech P
      (evGstart P e₀ j (by have := E_star_ge_six P; omega) hj ∩
       evBscore P e₀ j hj ∩ (evBplay e₀ j hj)ᶜ) ≤
      ENNReal.ofReal (260 * (epochLen j : ℝ) * Real.exp (-(1 / 2 : ℝ) * marginThresh P e₀ j)) := by
  classical
  have he6 : 6 ≤ e₀ := (E_star_ge_six P).trans he₀
  have h2 : 2 ≤ e₀ := by omega
  have hj1 : 1 ≤ j := by omega
  -- For each round t ∈ epochRounds j, define the H_{t-1}-measurable event E_{j, t}^gap.
  let Egap_pref : (t : ℕ) → 5 * epochStart j < t → t ≤ 5 * epochStart (j + 1) →
      Finset (Prefix (t - 1)) := fun t ht1 _ =>
    Finset.univ.filter (fun β =>
      frestrictLe₂ (by omega : 5 * epochStart j ≤ t - 1) β ∈ Gstart_pref P e₀ j h2 hj ∧
      let πs := piStar e₀ (frestrictLe₂
        (Nat.mul_le_mul_left 5 (epochStart_mono (by omega)) |>.trans (by omega : 5 * epochStart j ≤ t - 1)) β)
      ∀ h : Map3, h ≠ πs →
        (1 / 2 : ℝ) * marginThresh P e₀ j ≤
          cumScoreR peerMech (activeRater j) (t - 1) β πs -
          cumScoreR peerMech (activeRater j) (t - 1) β h)
  let badRound : (t : ℕ) → 5 * epochStart j < t → t ≤ 5 * epochStart (j + 1) →
      Finset (Prefix t) := fun t ht1 ht2 =>
    Finset.univ.filter (fun z =>
      frestrictLe₂ (by omega : t - 1 ≤ t) z ∈ Egap_pref t ht1 ht2 ∧
      let πs := piStar e₀ (frestrictLe₂
        (Nat.mul_le_mul_left 5 (epochStart_mono (by omega)) |>.trans (by omega : 5 * epochStart j ≤ t)) z)
      (prefF z t (by omega) le_rfl ≠ πs ∨ prefG z t (by omega) le_rfl ≠ πs))
  -- 1. Show G_start(j) ∩ B_j^score ∩ (B_j^play)^c ⊆ ⋃ t ∈ epochRounds j, cyl (badRound t).
  have hcover :
      evGstart P e₀ j h2 hj ∩ evBscore P e₀ j hj ∩ (evBplay e₀ j hj)ᶜ ⊆
      ⋃ t ∈ epochRounds j,
        if ht : 5 * epochStart j < t ∧ t ≤ 5 * epochStart (j + 1) then
          cyl (badRound t ht.1 ht.2)
        else ∅ := by
    intro ω ⟨⟨hG, hB⟩, hnotP⟩
    simp only [evGstart, evBscore, evBplay, Set.mem_compl_iff, mem_cyl] at hG hB hnotP
    simp only [Bplay_pref, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
      not_and_or, frestrictLe₂_frestrictLe] at hnotP
    rcases hnotP with ⟨t, ht1, ht2, hfail⟩
    refine Set.mem_biUnion (Finset.mem_Ioc.2 ⟨ht1, ht2⟩) ?_
    rw [dif_pos ⟨ht1, ht2⟩, mem_cyl]
    simp only [badRound, Egap_pref, Finset.mem_filter, Finset.mem_univ, true_and,
      frestrictLe₂_frestrictLe]
    refine ⟨⟨hG, ?_⟩, ?_⟩
    · -- Show activeRater j has margin >= (1/2) * M_j at round t - 1.
      intro h hne
      -- Decompose t - 1 = 5 * (epochStart j + m0) + rem with m0 < epochLen j, rem ≤ 4.
      let d := t - 1 - 5 * epochStart j
      let m0 := d / 5
      let rem := d % 5
      have hrem : rem ≤ 4 := by omega
      have htm1 : t - 1 = 5 * (epochStart j + m0) + rem := by omega
      have hm0_lt : m0 < epochLen j := by
        have hN := epochStart_succ hj1
        omega
      -- Use cumScoreR_peerMech_between_blocks to drop rem.
      have hconst_rem : ∀ f : Map3,
          cumScoreR peerMech (activeRater j) (t - 1) (frestrictLe (t - 1) ω) f =
          cumScoreR peerMech (activeRater j) (5 * (epochStart j + m0))
            (frestrictLe (5 * (epochStart j + m0)) ω) f := by
        intro f
        have hcb := cumScoreR_peerMech_between_blocks (activeRater j) (epochStart j + m0) rem hrem
          (frestrictLe (5 * (epochStart j + m0) + rem) ω) f
        rw [frestrictLe₂_frestrictLe] at hcb
        generalize heq : t - 1 = s at *
        subst htm1
        exact hcb
      rw [hconst_rem _, hconst_rem h]
      -- Expand from 5 * epochStart j to 5 * (epochStart j + m0).
      have hact := active_cumScore_epoch_blocks (e := j) (ℓ := m0) hj1 (by omega)
        (frestrictLe (5 * (epochStart j + m0)) ω)
      rw [hact _, hact h, frestrictLe₂_frestrictLe]
      have hGgap := (Finset.mem_filter.1 hG).2.2.2.2.2.2 h
        (by simpa [frestrictLe₂_frestrictLe] using hne)
      simp only [frestrictLe₂_frestrictLe] at hGgap
      by_cases hm0_zero : m0 = 0
      · have hsum0 : ∀ f : Map3,
            (∑ j_1 : Fin m0,
              WR (activeRater j) (frestrictLe (5 * (epochStart j + m0)) ω)
                (epochStart j + j_1.1 + 1) (by omega) (by omega) f) = 0 :=
          fun f => Finset.sum_eq_zero fun k _ => absurd k.2 (by omega)
        rw [hsum0 _, hsum0 h]
        have := marginThresh_pos P e₀ j
        linarith
      · have hm0_pos : 1 ≤ m0 := Nat.pos_of_ne_zero hm0_zero
        have hB' := (Finset.mem_filter.1 hB).2
        simp only [frestrictLe₂_frestrictLe] at hB'
        have hBm0 := (hB' h hne).1 m0 hm0_pos (by omega)
        have hW_eq : ∀ k : Fin m0,
            WR (activeRater j) (frestrictLe (5 * (epochStart j + m0)) ω) (epochStart j + k.1 + 1)
              (by omega) (by omega) =
            WR (activeRater j) (frestrictLe (5 * epochStart (j + 1)) ω) (epochStart j + k.1 + 1)
              (by omega) (by rw [epochStart_succ hj1]; omega) := by
          intro k
          funext f
          have h1 := WR_frestrictLe₂ (activeRater j)
            (by rw [epochStart_succ hj1]; omega : 5 * (epochStart j + m0) ≤ 5 * epochStart (j + 1))
            (frestrictLe (5 * epochStart (j + 1)) ω) (epochStart j + k.1 + 1) (by omega) (by omega) f
          rwa [frestrictLe₂_frestrictLe] at h1
        have hsum_eq :
            (∑ k : Fin m0, WR (activeRater j) (frestrictLe (5 * (epochStart j + m0)) ω)
              (epochStart j + k.1 + 1) (by omega) (by omega)
              (piStar e₀ (frestrictLe (5 * epochStart (e₀ + 1)) ω))) -
            (∑ k : Fin m0, WR (activeRater j) (frestrictLe (5 * (epochStart j + m0)) ω)
              (epochStart j + k.1 + 1) (by omega) (by omega) h) =
            ∑ k : Fin m0,
              (WR (activeRater j) (frestrictLe (5 * epochStart (j + 1)) ω)
                (epochStart j + k.1 + 1) (by omega) (by rw [epochStart_succ hj1]; omega)
                (piStar e₀ (frestrictLe (5 * epochStart (e₀ + 1)) ω)) -
               WR (activeRater j) (frestrictLe (5 * epochStart (j + 1)) ω)
                (epochStart j + k.1 + 1) (by omega) (by rw [epochStart_succ hj1]; omega) h) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hW_eq k]
        linarith
    · -- Match prefF / prefG at t between frestrictLe (5 * epochStart (j + 1)) ω and frestrictLe t ω.
      have hF : prefF (frestrictLe t ω) t (by omega) le_rfl =
          prefF (frestrictLe (5 * epochStart (j + 1)) ω) t (by omega) ht2 := by
        unfold prefF
        have := prefStep_frestrictLe₂ ht2 (frestrictLe (5 * epochStart (j + 1)) ω) t (by omega) le_rfl
        rw [frestrictLe₂_frestrictLe] at this
        exact congrArg (fun s => s.2.1) this
      have hG' : prefG (frestrictLe t ω) t (by omega) le_rfl =
          prefG (frestrictLe (5 * epochStart (j + 1)) ω) t (by omega) ht2 := by
        unfold prefG
        have := prefStep_frestrictLe₂ ht2 (frestrictLe (5 * epochStart (j + 1)) ω) t (by omega) le_rfl
        rw [frestrictLe₂_frestrictLe] at this
        exact congrArg (fun s => s.2.2) this
      rw [hF, hG']
      exact hfail
  -- 2. Bound each round t = t0 + 1 ∈ epochRounds j by 52 * exp(-(1/2) * M_j).
  have hround_succ : ∀ (t0 : ℕ) (ht1 : 5 * epochStart j < t0 + 1)
      (ht2 : t0 + 1 ≤ 5 * epochStart (j + 1)),
      ∑ z ∈ badRound (t0 + 1) ht1 ht2, prefixProb peerMech P (t0 + 1) z ≤
        52 * Real.exp (-(1 / 2 : ℝ) * marginThresh P e₀ j) := by
    intro t0 ht1 ht2
    have hstep_le : ∀ β ∈ Egap_pref (t0 + 1) ht1 ht2,
        let πs := piStar e₀ (frestrictLe₂
          ((Nat.mul_le_mul_left 5 (epochStart_mono (by omega))).trans
            (by omega : 5 * epochStart j ≤ t0)) β)
        ∑ step : RoundSpace (t0 + 1),
          stepMass peerMech P t0 β step *
            (if step.2.1 ≠ πs ∨ step.2.2 ≠ πs then (1 : ℝ) else 0) ≤
          52 * Real.exp (-(1 / 2 : ℝ) * marginThresh P e₀ j) := by
      intro β hβ
      dsimp only
      let πs := piStar e₀ (frestrictLe₂
        ((Nat.mul_le_mul_left 5 (epochStart_mono (by omega))).trans
          (by omega : 5 * epochStart j ≤ t0)) β)
      -- Both raters have gap >= (1/2) * M_j at β:
      have hGβ := (Finset.mem_filter.1 hβ).2.1
      have hact_gap := (Finset.mem_filter.1 hβ).2.2
      have hfrz_gap_start := (Finset.mem_filter.1 hGβ).2.2.2.2.2.1
      have hT5b := (lemma7_T5b P he₀ hj).2
      have hMpos := marginThresh_pos P e₀ j
      have hcomp : ∀ (ha : 5 * epochStart (e₀ + 1) ≤ 5 * epochStart j)
          (hb : 5 * epochStart j ≤ t0) (hc : 5 * epochStart (e₀ + 1) ≤ t0),
          frestrictLe₂ ha (frestrictLe₂ hb β) = frestrictLe₂ hc β := fun _ _ _ => rfl
      have hfrz_gap : ∀ h : Map3, h ≠ πs →
          (1 / 2 : ℝ) * marginThresh P e₀ j ≤
            cumScoreR peerMech (frozenRater j) t0 β πs -
            cumScoreR peerMech (frozenRater j) t0 β h := by
        intro h hne
        have hc1 := frozen_cumScore_const (e := j) hj1 (s := t0) (by omega) (by omega) β πs
        have hc2 := frozen_cumScore_const (e := j) hj1 (s := t0) (by omega) (by omega) β h
        rw [hc1, hc2]
        have hg := hfrz_gap_start h (by
          rw [hcomp _ _ ((Nat.mul_le_mul_left 5 (epochStart_mono (by omega))).trans
            (by omega : 5 * epochStart j ≤ t0))]
          exact hne)
        rw [hcomp _ _ ((Nat.mul_le_mul_left 5 (epochStart_mono (by omega))).trans
          (by omega : 5 * epochStart j ≤ t0))] at hg
        linarith
      -- Therefore BOTH cumScore1 and cumScore2 have gap >= (1/2) * M_j!
      have hgap1 : ∀ h : Map3, h ≠ πs →
          (1 / 2 : ℝ) * marginThresh P e₀ j ≤
            cumScore1 peerMech t0 β πs - cumScore1 peerMech t0 β h := by
        cases hact : activeRater j
        · simpa [cumScoreR, hact] using hact_gap
        · have hfrz : frozenRater j = .r1 := by simp [frozenRater, hact, Rater.other]
          simpa [cumScoreR, hfrz] using hfrz_gap
      have hgap2 : ∀ h : Map3, h ≠ πs →
          (1 / 2 : ℝ) * marginThresh P e₀ j ≤
            cumScore2 peerMech t0 β πs - cumScore2 peerMech t0 β h := by
        cases hact : activeRater j
        · have hfrz : frozenRater j = .r2 := by simp [frozenRater, hact, Rater.other]
          simpa [cumScoreR, hfrz] using hfrz_gap
        · simpa [cumScoreR, hact] using hact_gap
      have h1_bound : 1 - hedgeProb (cumScore1 peerMech t0 β) πs ≤
          26 * Real.exp (-(1 / 2 : ℝ) * marginThresh P e₀ j) := by
        simpa [neg_mul] using hedge_leader_concentration (cumScore1 peerMech t0 β) πs
          ((1 / 2 : ℝ) * marginThresh P e₀ j) hgap1
      have h2_bound : 1 - hedgeProb (cumScore2 peerMech t0 β) πs ≤
          26 * Real.exp (-(1 / 2 : ℝ) * marginThresh P e₀ j) := by
        simpa [neg_mul] using hedge_leader_concentration (cumScore2 peerMech t0 β) πs
          ((1 / 2 : ℝ) * marginThresh P e₀ j) hgap2
      have hind_le : ∀ step : StepOutcome,
          (if step.2.1 ≠ πs ∨ step.2.2 ≠ πs then (1 : ℝ) else 0) ≤
            (if step.2.1 ≠ πs then (1 : ℝ) else 0) + (if step.2.2 ≠ πs then (1 : ℝ) else 0) := by
        intro step; by_cases h1 : step.2.1 ≠ πs <;> by_cases h2 : step.2.2 ≠ πs <;> simp [h1, h2]
      have hsum1 : ∑ step : StepOutcome,
          (P.prob step.1 * hedgeProb (cumScore1 peerMech t0 β) step.2.1 *
            hedgeProb (cumScore2 peerMech t0 β) step.2.2) *
          (if step.2.1 ≠ πs then (1 : ℝ) else 0) =
          1 - hedgeProb (cumScore1 peerMech t0 β) πs := by
        rw [Fintype.sum_prod_type]
        have hinner : ∀ xy : Sig × Sig,
            ∑ fg : Map3 × Map3,
              (P.prob xy * hedgeProb (cumScore1 peerMech t0 β) fg.1 *
                hedgeProb (cumScore2 peerMech t0 β) fg.2) *
              (if fg.1 ≠ πs then (1 : ℝ) else 0) =
            P.prob xy * (1 - hedgeProb (cumScore1 peerMech t0 β) πs) := by
          intro xy
          rw [Fintype.sum_prod_type]
          calc
            ∑ f : Map3, ∑ g : Map3,
                P.prob xy * hedgeProb (cumScore1 peerMech t0 β) f *
                  hedgeProb (cumScore2 peerMech t0 β) g * (if f ≠ πs then (1 : ℝ) else 0)
              = ∑ f : Map3, (P.prob xy * hedgeProb (cumScore1 peerMech t0 β) f *
                  (if f ≠ πs then (1 : ℝ) else 0)) *
                  ∑ g : Map3, hedgeProb (cumScore2 peerMech t0 β) g := by
                refine Finset.sum_congr rfl fun f _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => by ring
            _ = P.prob xy * ∑ f : Map3,
                  (if f ≠ πs then hedgeProb (cumScore1 peerMech t0 β) f else 0) := by
                simp only [sum_hedgeProb, mul_one, Finset.mul_sum]
                refine Finset.sum_congr rfl fun f _ => by split_ifs <;> ring
            _ = P.prob xy * (1 - hedgeProb (cumScore1 peerMech t0 β) πs) := by
                congr 1
                have := Finset.add_sum_erase Finset.univ
                  (hedgeProb (cumScore1 peerMech t0 β)) (Finset.mem_univ πs)
                rw [sum_hedgeProb] at this
                have hfilt : ∑ f : Map3,
                    (if f ≠ πs then hedgeProb (cumScore1 peerMech t0 β) f else 0) =
                    ∑ f ∈ Finset.univ.erase πs, hedgeProb (cumScore1 peerMech t0 β) f := by
                  rw [← Finset.sum_filter]
                  congr 1; ext f; simp [Finset.mem_erase]
                rw [hfilt]; linarith
        simp_rw [hinner, ← Finset.sum_mul, P.sum_one, one_mul]
      have hsum2 : ∑ step : StepOutcome,
          (P.prob step.1 * hedgeProb (cumScore1 peerMech t0 β) step.2.1 *
            hedgeProb (cumScore2 peerMech t0 β) step.2.2) *
          (if step.2.2 ≠ πs then (1 : ℝ) else 0) =
          1 - hedgeProb (cumScore2 peerMech t0 β) πs := by
        rw [Fintype.sum_prod_type]
        have hinner : ∀ xy : Sig × Sig,
            ∑ fg : Map3 × Map3,
              (P.prob xy * hedgeProb (cumScore1 peerMech t0 β) fg.1 *
                hedgeProb (cumScore2 peerMech t0 β) fg.2) *
              (if fg.2 ≠ πs then (1 : ℝ) else 0) =
            P.prob xy * (1 - hedgeProb (cumScore2 peerMech t0 β) πs) := by
          intro xy
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          calc
            ∑ g : Map3, ∑ f : Map3,
                P.prob xy * hedgeProb (cumScore1 peerMech t0 β) f *
                  hedgeProb (cumScore2 peerMech t0 β) g * (if g ≠ πs then (1 : ℝ) else 0)
              = ∑ g : Map3, (P.prob xy * hedgeProb (cumScore2 peerMech t0 β) g *
                  (if g ≠ πs then (1 : ℝ) else 0)) *
                  ∑ f : Map3, hedgeProb (cumScore1 peerMech t0 β) f := by
                refine Finset.sum_congr rfl fun g _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ => by ring
            _ = P.prob xy * ∑ g : Map3,
                  (if g ≠ πs then hedgeProb (cumScore2 peerMech t0 β) g else 0) := by
                simp only [sum_hedgeProb, mul_one, Finset.mul_sum]
                refine Finset.sum_congr rfl fun g _ => by split_ifs <;> ring
            _ = P.prob xy * (1 - hedgeProb (cumScore2 peerMech t0 β) πs) := by
                congr 1
                have := Finset.add_sum_erase Finset.univ
                  (hedgeProb (cumScore2 peerMech t0 β)) (Finset.mem_univ πs)
                rw [sum_hedgeProb] at this
                have hfilt : ∑ g : Map3,
                    (if g ≠ πs then hedgeProb (cumScore2 peerMech t0 β) g else 0) =
                    ∑ g ∈ Finset.univ.erase πs, hedgeProb (cumScore2 peerMech t0 β) g := by
                  rw [← Finset.sum_filter]
                  congr 1; ext g; simp [Finset.mem_erase]
                rw [hfilt]; linarith
        simp_rw [hinner, ← Finset.sum_mul, P.sum_one, one_mul]
      calc
        ∑ step : RoundSpace (t0 + 1), stepMass peerMech P t0 β step *
            (if step.2.1 ≠ πs ∨ step.2.2 ≠ πs then (1 : ℝ) else 0)
          ≤ ∑ step : StepOutcome,
              (P.prob step.1 * hedgeProb (cumScore1 peerMech t0 β) step.2.1 *
                hedgeProb (cumScore2 peerMech t0 β) step.2.2) *
              ((if step.2.1 ≠ πs then (1 : ℝ) else 0) + (if step.2.2 ≠ πs then (1 : ℝ) else 0)) :=
            Finset.sum_le_sum fun step _ =>
              mul_le_mul_of_nonneg_left (hind_le step)
                (mul_nonneg (mul_nonneg (le_of_lt (P.pos _)) (hedgeProb_nonneg _ _))
                  (hedgeProb_nonneg _ _))
        _ = (1 - hedgeProb (cumScore1 peerMech t0 β) πs) +
            (1 - hedgeProb (cumScore2 peerMech t0 β) πs) := by
            simp_rw [mul_add, Finset.sum_add_distrib, hsum1, hsum2]
        _ ≤ 52 * Real.exp (-(1 / 2 : ℝ) * marginThresh P e₀ j) := by linarith
    have hsum_eq :
        ∑ z ∈ badRound (t0 + 1) ht1 ht2, prefixProb peerMech P (t0 + 1) z =
        ∑ β ∈ Egap_pref (t0 + 1) ht1 ht2, prefixProb peerMech P t0 β *
          ∑ step : RoundSpace (t0 + 1),
            stepMass peerMech P t0 β step *
              (if step.2.1 ≠ piStar e₀ (frestrictLe₂
                    ((Nat.mul_le_mul_left 5 (epochStart_mono (by omega))).trans
                      (by omega : 5 * epochStart j ≤ t0)) β) ∨
                  step.2.2 ≠ piStar e₀ (frestrictLe₂
                    ((Nat.mul_le_mul_left 5 (epochStart_mono (by omega))).trans
                      (by omega : 5 * epochStart j ≤ t0)) β)
               then (1 : ℝ) else 0) := by
      have hsucc := sum_prefixProb_succ peerMech P t0
        (fun z => if z ∈ badRound (t0 + 1) ht1 ht2 then (1 : ℝ) else 0)
      have hLHS : ∑ z ∈ badRound (t0 + 1) ht1 ht2, prefixProb peerMech P (t0 + 1) z =
          ∑ z : Prefix (t0 + 1), prefixProb peerMech P (t0 + 1) z *
            (if z ∈ badRound (t0 + 1) ht1 ht2 then (1 : ℝ) else 0) := by
        simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
        congr 1; ext z; simp
      rw [hLHS, hsucc]
      have hinner : ∀ β : Prefix t0,
          ∑ step : RoundSpace (t0 + 1), stepMass peerMech P t0 β step *
            (if snocPrefix β step ∈ badRound (t0 + 1) ht1 ht2 then (1 : ℝ) else 0) =
          if β ∈ Egap_pref (t0 + 1) ht1 ht2 then
            ∑ step : RoundSpace (t0 + 1), stepMass peerMech P t0 β step *
              (if step.2.1 ≠ piStar e₀ (frestrictLe₂
                    ((Nat.mul_le_mul_left 5 (epochStart_mono (by omega))).trans
                      (by omega : 5 * epochStart j ≤ t0)) β) ∨
                  step.2.2 ≠ piStar e₀ (frestrictLe₂
                    ((Nat.mul_le_mul_left 5 (epochStart_mono (by omega))).trans
                      (by omega : 5 * epochStart j ≤ t0)) β)
               then (1 : ℝ) else 0)
          else 0 := by
        intro β
        have hmem_snoc : ∀ step : StepOutcome,
            snocPrefix β step ∈ badRound (t0 + 1) ht1 ht2 ↔
              β ∈ Egap_pref (t0 + 1) ht1 ht2 ∧
              (step.2.1 ≠ piStar e₀ (frestrictLe₂
                  ((Nat.mul_le_mul_left 5 (epochStart_mono (by omega))).trans
                    (by omega : 5 * epochStart j ≤ t0)) β) ∨
               step.2.2 ≠ piStar e₀ (frestrictLe₂
                  ((Nat.mul_le_mul_left 5 (epochStart_mono (by omega))).trans
                    (by omega : 5 * epochStart j ≤ t0)) β)) := by
          intro step
          simp only [badRound, Finset.mem_filter, Finset.mem_univ, true_and, prefF, prefG]
          have h1 : frestrictLe₂ (by omega : t0 + 1 - 1 ≤ t0 + 1) (snocPrefix β step) = β :=
            frestrictLe₂_snocPrefix β step
          have h2' : prefStep (snocPrefix β step) (t0 + 1) (by omega) le_rfl = step :=
            prefStep_snoc_last β step
          have h3 : ∀ (ha : 5 * epochStart (e₀ + 1) ≤ t0 + 1)
              (hb : 5 * epochStart (e₀ + 1) ≤ t0),
              frestrictLe₂ ha (snocPrefix β step) = frestrictLe₂ hb β := by
            intro ha hb
            ext ⟨i, hi⟩
            have hi_le : i ≤ 5 * epochStart (e₀ + 1) := Finset.mem_Iic.1 hi
            simp [snocPrefix, IicProdIoc, frestrictLe₂, show i ≤ t0 by omega]
          rw [h1, h2', h3 _ ((Nat.mul_le_mul_left 5 (epochStart_mono (by omega))).trans
            (by omega : 5 * epochStart j ≤ t0))]
        by_cases hβ : β ∈ Egap_pref (t0 + 1) ht1 ht2
        · simp only [hβ, ↓reduceIte]
          refine Finset.sum_congr rfl fun step _ => by simp [hmem_snoc step, hβ]
        · simp only [hβ, ↓reduceIte]
          refine Finset.sum_eq_zero fun step _ => by simp [hmem_snoc step, hβ]
      simp_rw [hinner, mul_ite, mul_zero]
      rw [← Finset.sum_filter]
      congr 1; ext β; simp
    rw [hsum_eq]
    calc
      ∑ β ∈ Egap_pref (t0 + 1) ht1 ht2, prefixProb peerMech P t0 β * _
        ≤ ∑ β ∈ Egap_pref (t0 + 1) ht1 ht2, prefixProb peerMech P t0 β *
            (52 * Real.exp (-(1 / 2 : ℝ) * marginThresh P e₀ j)) :=
          Finset.sum_le_sum fun β hβ =>
            mul_le_mul_of_nonneg_left (hstep_le β hβ) (prefixProb_nonneg peerMech P _ _)
      _ = (∑ β ∈ Egap_pref (t0 + 1) ht1 ht2, prefixProb peerMech P t0 β) *
            (52 * Real.exp (-(1 / 2 : ℝ) * marginThresh P e₀ j)) := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (52 * Real.exp (-(1 / 2 : ℝ) * marginThresh P e₀ j)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h1 : ∑ β ∈ Egap_pref (t0 + 1) ht1 ht2, prefixProb peerMech P t0 β ≤
              ∑ β : Prefix t0, prefixProb peerMech P t0 β :=
            Finset.sum_le_univ_sum_of_nonneg (fun β => prefixProb_nonneg peerMech P _ β)
          rw [sum_prefixProb_eq_one] at h1
          exact h1
      _ = 52 * Real.exp (-(1 / 2 : ℝ) * marginThresh P e₀ j) := one_mul _
  have hround_bound : ∀ t ∈ epochRounds j,
      processMeasure peerMech P
        (if ht : 5 * epochStart j < t ∧ t ≤ 5 * epochStart (j + 1) then
          cyl (badRound t ht.1 ht.2) else ∅) ≤
        ENNReal.ofReal (52 * Real.exp (-(1 / 2 : ℝ) * marginThresh P e₀ j)) := by
    intro t ht
    have ht' := Finset.mem_Ioc.1 ht
    rw [dif_pos ht']
    apply processMeasure_cylinder_le
    cases t with
    | zero => omega
    | succ t0 => exact hround_succ t0 ht'.1 ht'.2
  -- 3. Combine via countable/finite union bound over t ∈ epochRounds j (card = 5 * L_j).
  calc
    processMeasure peerMech P
        (evGstart P e₀ j h2 hj ∩ evBscore P e₀ j hj ∩ (evBplay e₀ j hj)ᶜ)
      ≤ processMeasure peerMech P
          (⋃ t ∈ epochRounds j,
            if ht : 5 * epochStart j < t ∧ t ≤ 5 * epochStart (j + 1) then
              cyl (badRound t ht.1 ht.2) else ∅) := measure_mono hcover
    _ ≤ ∑ t ∈ epochRounds j,
          processMeasure peerMech P
            (if ht : 5 * epochStart j < t ∧ t ≤ 5 * epochStart (j + 1) then
              cyl (badRound t ht.1 ht.2) else ∅) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _t ∈ epochRounds j,
          ENNReal.ofReal (52 * Real.exp (-(1 / 2 : ℝ) * marginThresh P e₀ j)) :=
        Finset.sum_le_sum hround_bound
    _ = ENNReal.ofReal (260 * (epochLen j : ℝ) *
          Real.exp (-(1 / 2 : ℝ) * marginThresh P e₀ j)) := by
        rw [Finset.sum_const, card_epochRounds hj1, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        push_cast
        ring

end PeerPrediction586
end FrontierRL

namespace FrontierRL
namespace PeerPrediction586

open Finset Function MeasureTheory Preorder ProbabilityTheory Filter Topology
open scoped ENNReal BigOperators

-- ============================================================================
-- Section 17: Step 5 (Assembly of E_{e0}, Explicit Bound eta_{e0} -> 0, Main Theorem)
-- ============================================================================

noncomputable def goodEvent (P : CovSignLaw) (e₀ : ℕ) (he₀ : 2 ≤ e₀) : Set Trajectory :=
  evA1 P e₀ he₀ ∩ evA2a P e₀ (by omega) ∩ evA2b e₀ ∩ evA3 P e₀ ∩
    ⋂ k : ℕ, (evBscore P e₀ (e₀ + 2 + k) (by omega) ∩ evBplay e₀ (e₀ + 2 + k) (by omega))

lemma cyl_measurable {N : ℕ} (S : Finset (Prefix N)) : MeasurableSet (cyl S) :=
  (measurable_frestrictLe N) MeasurableSet.of_discrete

lemma goodEvent_measurable (P : CovSignLaw) (e₀ : ℕ) (he₀ : 2 ≤ e₀) :
    MeasurableSet (goodEvent P e₀ he₀) := by
  unfold goodEvent evA1 evA2a evA2b evA3 evBscore evBplay
  refine ((((cyl_measurable _).inter (cyl_measurable _)).inter (cyl_measurable _)).inter
    (cyl_measurable _)).inter ?_
  exact MeasurableSet.iInter fun k => (cyl_measurable _).inter (cyl_measurable _)

-- Every round t > 5 * N_{e0 + 2} belongs to T_{e0 + 2 + k} for some k : ℕ.

lemma exists_epoch_of_gt (e₀ : ℕ) {t : ℕ} (ht : 5 * epochStart (e₀ + 2) < t) :
    ∃ k : ℕ, 5 * epochStart (e₀ + 2 + k) < t ∧ t ≤ 5 * epochStart (e₀ + 2 + k + 1) := by
  classical
  have hex : ∃ k : ℕ, t ≤ 5 * epochStart (e₀ + 2 + k + 1) := by
    refine ⟨t, ?_⟩
    have h1 : e₀ + 2 + t ≤ epochStart (e₀ + 2 + t + 1) := le_epochStart_succ (by omega)
    omega
  cases hk : Nat.find hex with
  | zero =>
    refine ⟨0, ?_, ?_⟩
    · simpa using ht
    · simpa [hk] using Nat.find_spec hex
  | succ k' =>
    refine ⟨k' + 1, ?_, ?_⟩
    · have hnot : ¬ (t ≤ 5 * epochStart (e₀ + 2 + k' + 1)) :=
        Nat.find_min hex (by omega : k' < Nat.find hex)
      have heq : e₀ + 2 + (k' + 1) = e₀ + 2 + k' + 1 := by omega
      rw [heq]
      omega
    · simpa [hk] using Nat.find_spec hex

-- Inclusion E_{e0} ⊆ C.

lemma goodEvent_subset_commonRelabeling (P : CovSignLaw) {e₀ : ℕ} (he₀ : 2 ≤ e₀) :
    goodEvent P e₀ he₀ ⊆ commonRelabelingEvent := by
  classical
  intro ω hω
  have hplay : ∀ k : ℕ, ω ∈ evBplay e₀ (e₀ + 2 + k) (by omega) :=
    fun k => (Set.mem_iInter.1 hω.2 k).2
  refine ⟨5 * epochStart (e₀ + 2) + 1, by omega,
    piStar e₀ (frestrictLe (5 * epochStart (e₀ + 1)) ω),
    piStar_bijective e₀ _, ?_⟩
  intro t ht
  rcases exists_epoch_of_gt e₀ (by omega : 5 * epochStart (e₀ + 2) < t) with ⟨k, hk1, hk2⟩
  have hpk := hplay k
  simp only [evBplay, mem_cyl] at hpk
  have hpk' := (Finset.mem_filter.1 hpk).2
  simp only [frestrictLe₂_frestrictLe] at hpk'
  have ⟨hF, hG⟩ := hpk' t hk1 hk2
  have hF_eq : prefF (frestrictLe (5 * epochStart (e₀ + 2 + k + 1)) ω) t (by omega) hk2 =
      rater1Map ω t := by
    simp [prefF, prefStep_frestrictLe]
  have hG_eq : prefG (frestrictLe (5 * epochStart (e₀ + 2 + k + 1)) ω) t (by omega) hk2 =
      rater2Map ω t := by
    simp [prefG, prefStep_frestrictLe]
  exact ⟨hF_eq ▸ hF, hG_eq ▸ hG⟩

-- Telescoping complement inclusion.

lemma goodEvent_compl_subset (P : CovSignLaw) {e₀ : ℕ} (he₀ : E_star P ≤ e₀) :
    (goodEvent P e₀ (by have := E_star_ge_six P; omega))ᶜ ⊆
      (evA1 P e₀ (by have := E_star_ge_six P; omega))ᶜ ∪
      (evA1 P e₀ (by have := E_star_ge_six P; omega) ∩
        (evA2a P e₀ (by have := E_star_ge_six P; omega))ᶜ) ∪
      (evA1 P e₀ (by have := E_star_ge_six P; omega) ∩ (evA2b e₀)ᶜ) ∪
      (evA1 P e₀ (by have := E_star_ge_six P; omega) ∩
        evA2a P e₀ (by have := E_star_ge_six P; omega) ∩ evA2b e₀ ∩ (evA3 P e₀)ᶜ) ∪
      (⋃ k : ℕ, evGstart P e₀ (e₀ + 2 + k) (by have := E_star_ge_six P; omega) (by omega) ∩
        (evBscore P e₀ (e₀ + 2 + k) (by omega))ᶜ) ∪
      (⋃ k : ℕ, evGstart P e₀ (e₀ + 2 + k) (by have := E_star_ge_six P; omega) (by omega) ∩
        evBscore P e₀ (e₀ + 2 + k) (by omega) ∩ (evBplay e₀ (e₀ + 2 + k) (by omega))ᶜ) := by
  have he6 : 6 ≤ e₀ := (E_star_ge_six P).trans he₀
  intro ω hnotE
  by_contra hnotR
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iUnion,
    not_or, not_and, not_not, not_exists] at hnotR
  rcases hnotR with ⟨⟨⟨⟨⟨hA1, hA2a_imp⟩, hA2b_imp⟩, hA3_imp⟩, hscore_imp⟩, hplay_imp⟩
  have hA2a : ω ∈ evA2a P e₀ (by omega) := hA2a_imp hA1
  have hA2b : ω ∈ evA2b e₀ := hA2b_imp hA1
  have hA3 : ω ∈ evA3 P e₀ := hA3_imp ⟨⟨hA1, hA2a⟩, hA2b⟩
  have hG0 : ω ∈ evGstart P e₀ (e₀ + 2) (by omega) le_rfl :=
    step3_entry P he₀ ⟨⟨⟨hA1, hA2a⟩, hA2b⟩, hA3⟩
  have hind : ∀ k : ℕ,
      ω ∈ evGstart P e₀ (e₀ + 2 + k) (by omega) (by omega) ∧
      ω ∈ evBscore P e₀ (e₀ + 2 + k) (by omega) ∧
      ω ∈ evBplay e₀ (e₀ + 2 + k) (by omega) := by
    intro k
    induction k with
    | zero =>
      have hB0 : ω ∈ evBscore P e₀ (e₀ + 2 + 0) (by omega) := hscore_imp 0 hG0
      have hP0 : ω ∈ evBplay e₀ (e₀ + 2 + 0) (by omega) := hplay_imp 0 ⟨hG0, hB0⟩
      exact ⟨hG0, hB0, hP0⟩
    | succ k ih =>
      have hGk1 : ω ∈ evGstart P e₀ (e₀ + 2 + (k + 1)) (by omega) (by omega) :=
        step4_inductive_preservation P (j := e₀ + 2 + k) (by omega) (by omega) ⟨ih.1, ih.2.1⟩
      have hBk1 : ω ∈ evBscore P e₀ (e₀ + 2 + (k + 1)) (by omega) := hscore_imp (k + 1) hGk1
      have hPk1 : ω ∈ evBplay e₀ (e₀ + 2 + (k + 1)) (by omega) := hplay_imp (k + 1) ⟨hGk1, hBk1⟩
      exact ⟨hGk1, hBk1, hPk1⟩
  have hmem : ω ∈ goodEvent P e₀ (by omega) :=
    ⟨⟨⟨⟨hA1, hA2a⟩, hA2b⟩, hA3⟩, Set.mem_iInter.2 fun k => ⟨(hind k).2.1, (hind k).2.2⟩⟩
  exact hnotE hmem

-- Explicit 10-term upper bound eta_{e0}.

noncomputable def etaBound (P : CovSignLaw) (e₀ : ℕ) : ℝ :=
  Real.exp (-((cMin P) ^ 2 / 2) * (epochLen (e₀ - 1) : ℝ)) +
  Real.exp (-((cMin P) ^ 2 / 2) * (epochLen e₀ : ℝ)) +
  15 * (3 / (Real.sqrt (q0 P) * qrt (epochLen e₀ : ℝ)) +
    Real.exp (-2 * (q0 P) ^ 2 * (epochLen e₀ : ℝ))) +
  26 * Real.exp (-(1 / 2 : ℝ) * (delta0 P) ^ 2 * (epochLen (e₀ + 1) : ℝ)) +
  26 * (1 / (8 * (delta0 P) ^ 2) * Real.exp (-4 * delta0 P * qrt (epochLen e₀ : ℝ)) +
    Real.exp (-2 * (delta0 P) ^ 2 * (epochLen (e₀ + 2) : ℝ))) +
  26 * (1 / (8 * (delta0 P) ^ 2) * (2 * Real.exp (-4 * (delta0 P) ^ 2 * (epochLen (e₀ + 1) : ℝ))) +
    2 * Real.exp (-2 * (delta0 P) ^ 2 * (epochLen (e₀ + 3) : ℝ))) +
  260 * Real.exp (-(1 / 4 : ℝ) * qrt (epochLen e₀ : ℝ)) +
  520 * Real.exp (-(delta0 P / 4) * (epochLen (e₀ + 1) : ℝ))

private lemma epochLen_eq_exp (j : ℕ) :
    (epochLen j : ℝ) = Real.exp (((j : ℝ) ^ 2) * Real.log 2) := by
  unfold epochLen
  rw [Nat.cast_pow, Nat.cast_ofNat]
  have h2 : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
  conv_lhs => rw [h2, ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma ennreal_tsum_le_zero_add (f : ℕ → ℝ≥0∞) :
    ∑' k : ℕ, f k ≤ f 0 + ∑' m : ℕ, f (m + 1) := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun n => ?_
  cases n with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ', add_comm]
    exact add_le_add_left (ENNReal.sum_le_tsum (Finset.range n)) (f 0)

-- Master failure bound Pr_P(E_{e0}^c) <= eta_{e0} for all e0 >= E*(P).

lemma goodEvent_compl_le (P : CovSignLaw) {e₀ : ℕ} (he₀ : E_star P ≤ e₀) :
    processMeasure peerMech P (goodEvent P e₀ (by have := E_star_ge_six P; omega))ᶜ ≤
      ENNReal.ofReal (etaBound P e₀) := by
  have he6 : 6 ≤ e₀ := (E_star_ge_six P).trans he₀
  have h2 : 2 ≤ e₀ := by omega
  have hd_pos := delta0_pos P
  have hq0_pos := q0_pos P
  -- Step 1-3 bounds
  have h1 := step1_fail_bound P he₀
  have h2a := step2a_fail_bound P he₀
  have h2b := step2b_fail_bound P he₀
  have h3 := step3_fail_bound P he₀
  -- Step 4 score infinite union bound
  have hscore_sum :
      processMeasure peerMech P
        (⋃ k : ℕ, evGstart P e₀ (e₀ + 2 + k) h2 (by omega) ∩
          (evBscore P e₀ (e₀ + 2 + k) (by omega))ᶜ) ≤
      ENNReal.ofReal
        (26 * (1 / (8 * (delta0 P) ^ 2) * Real.exp (-4 * delta0 P * qrt (epochLen e₀ : ℝ)) +
          Real.exp (-2 * (delta0 P) ^ 2 * (epochLen (e₀ + 2) : ℝ))) +
         26 * (1 / (8 * (delta0 P) ^ 2) *
          (2 * Real.exp (-4 * (delta0 P) ^ 2 * (epochLen (e₀ + 1) : ℝ))) +
          2 * Real.exp (-2 * (delta0 P) ^ 2 * (epochLen (e₀ + 3) : ℝ)))) := by
    let u : ℕ → ℝ≥0∞ := fun k =>
      processMeasure peerMech P
        (evGstart P e₀ (e₀ + 2 + k) h2 (by omega) ∩ (evBscore P e₀ (e₀ + 2 + k) (by omega))ᶜ)
    have hstep : ∀ k : ℕ, u k ≤
        ENNReal.ofReal (26 * (1 / (8 * (delta0 P) ^ 2) *
          Real.exp (-4 * delta0 P * marginThresh P e₀ (e₀ + 2 + k)) +
          Real.exp (-2 * (delta0 P) ^ 2 * (epochLen (e₀ + 2 + k) : ℝ)))) :=
      fun k => step4_score_fail_bound P he₀ (j := e₀ + 2 + k) (by omega)
    have hsplit : ∑' k : ℕ, u k ≤ u 0 + ∑' m : ℕ, u (m + 1) :=
      ennreal_tsum_le_zero_add u
    have hzero : u 0 ≤
        ENNReal.ofReal
          (26 * (1 / (8 * (delta0 P) ^ 2) * Real.exp (-4 * delta0 P * qrt (epochLen e₀ : ℝ)) +
            Real.exp (-2 * (delta0 P) ^ 2 * (epochLen (e₀ + 2) : ℝ)))) := by
      have hz := hstep 0
      simpa [marginThresh] using hz
    -- Tail m >= 0 corresponds to j = e0 + 3 + m, where M_j = delta0 * L_{e0 + 1 + m}.
    let f1 : ℕ → ℝ := fun m => Real.exp (-(4 * (delta0 P) ^ 2) * (epochLen (e₀ + 1 + m) : ℝ))
    let f2 : ℕ → ℝ := fun m => Real.exp (-(2 * (delta0 P) ^ 2) * (epochLen (e₀ + 3 + m) : ℝ))
    have hT7 := lemma7_T7 P he₀
    have ⟨hsum1, hle1⟩ := lemma7_part4 (m₀ := e₀ + 1) (by omega)
      (a := 4 * (delta0 P) ^ 2) (by positivity) hT7.2.1
    have ⟨hsum2, hle2⟩ := lemma7_part4 (m₀ := e₀ + 3) (by omega)
      (a := 2 * (delta0 P) ^ 2) (by positivity) hT7.2.2.1
    let g : ℕ → ℝ := fun m => 26 * (1 / (8 * (delta0 P) ^ 2) * f1 m + f2 m)
    have hg_nn : ∀ m : ℕ, 0 ≤ g m := fun m => by
      dsimp only [g, f1, f2]
      have := Real.exp_pos (-(4 * (delta0 P) ^ 2) * (epochLen (e₀ + 1 + m) : ℝ))
      have := Real.exp_pos (-(2 * (delta0 P) ^ 2) * (epochLen (e₀ + 3 + m) : ℝ))
      positivity
    have hg_sum : Summable g :=
      ((hsum1.mul_left (1 / (8 * (delta0 P) ^ 2))).add hsum2).mul_left 26
    have hg_tsum : ∑' m : ℕ, g m ≤
        26 * (1 / (8 * (delta0 P) ^ 2) *
          (2 * Real.exp (-4 * (delta0 P) ^ 2 * (epochLen (e₀ + 1) : ℝ))) +
          2 * Real.exp (-2 * (delta0 P) ^ 2 * (epochLen (e₀ + 3) : ℝ))) := by
      have heq_tsum : ∑' m : ℕ, g m =
          26 * (1 / (8 * (delta0 P) ^ 2) * (∑' m : ℕ, f1 m) + (∑' m : ℕ, f2 m)) := by
        dsimp only [g]
        rw [tsum_mul_left, Summable.tsum_add (hsum1.mul_left _) hsum2, tsum_mul_left]
      rw [heq_tsum]
      have hle1' : ∑' m : ℕ, f1 m ≤ 2 * Real.exp (-4 * (delta0 P) ^ 2 * (epochLen (e₀ + 1) : ℝ)) := by
        simpa [f1, neg_mul] using hle1
      have hle2' : ∑' m : ℕ, f2 m ≤ 2 * Real.exp (-2 * (delta0 P) ^ 2 * (epochLen (e₀ + 3) : ℝ)) := by
        simpa [f2, neg_mul] using hle2
      have hcoeff_nn : 0 ≤ 1 / (8 * (delta0 P) ^ 2) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hle1' hcoeff_nn]
    have htail : ∑' m : ℕ, u (m + 1) ≤
        ENNReal.ofReal
          (26 * (1 / (8 * (delta0 P) ^ 2) *
            (2 * Real.exp (-4 * (delta0 P) ^ 2 * (epochLen (e₀ + 1) : ℝ))) +
            2 * Real.exp (-2 * (delta0 P) ^ 2 * (epochLen (e₀ + 3) : ℝ)))) := by
      have hterm : ∀ m : ℕ, u (m + 1) ≤ ENNReal.ofReal (g m) := by
        intro m
        refine (hstep (m + 1)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
        have hne : e₀ + 2 + (m + 1) ≠ e₀ + 2 := by omega
        have hm1 : e₀ + 2 + (m + 1) - 2 = e₀ + 1 + m := by omega
        have hm3 : e₀ + 2 + (m + 1) = e₀ + 3 + m := by omega
        dsimp only [g, f1, f2]
        unfold marginThresh
        rw [if_neg hne, hm1, hm3]
        congr 1; congr 1
        · congr 1; congr 1; ring
        · congr 1; ring
      calc
        ∑' m : ℕ, u (m + 1)
          ≤ ∑' m : ℕ, ENNReal.ofReal (g m) := ENNReal.tsum_le_tsum hterm
        _ = ENNReal.ofReal (∑' m : ℕ, g m) := (ENNReal.ofReal_tsum_of_nonneg hg_nn hg_sum).symm
        _ ≤ ENNReal.ofReal _ := ENNReal.ofReal_le_ofReal hg_tsum
    calc
      processMeasure peerMech P
          (⋃ k : ℕ, evGstart P e₀ (e₀ + 2 + k) h2 (by omega) ∩
            (evBscore P e₀ (e₀ + 2 + k) (by omega))ᶜ)
        ≤ ∑' k : ℕ, u k := measure_iUnion_le _
      _ ≤ u 0 + ∑' m : ℕ, u (m + 1) := hsplit
      _ ≤ ENNReal.ofReal _ + ENNReal.ofReal _ := add_le_add hzero htail
      _ = ENNReal.ofReal (_ + _) := by
          rw [← ENNReal.ofReal_add]
          · have := Real.exp_pos (-4 * delta0 P * qrt (epochLen e₀ : ℝ))
            have := Real.exp_pos (-2 * (delta0 P) ^ 2 * (epochLen (e₀ + 2) : ℝ))
            positivity
          · have := Real.exp_pos (-4 * (delta0 P) ^ 2 * (epochLen (e₀ + 1) : ℝ))
            have := Real.exp_pos (-2 * (delta0 P) ^ 2 * (epochLen (e₀ + 3) : ℝ))
            positivity
  -- Step 4 play infinite union bound
  have hplay_sum :
      processMeasure peerMech P
        (⋃ k : ℕ, evGstart P e₀ (e₀ + 2 + k) h2 (by omega) ∩
          evBscore P e₀ (e₀ + 2 + k) (by omega) ∩ (evBplay e₀ (e₀ + 2 + k) (by omega))ᶜ) ≤
      ENNReal.ofReal
        (260 * Real.exp (-(1 / 4 : ℝ) * qrt (epochLen e₀ : ℝ)) +
         520 * Real.exp (-(delta0 P / 4) * (epochLen (e₀ + 1) : ℝ))) := by
    let v : ℕ → ℝ≥0∞ := fun k =>
      processMeasure peerMech P
        (evGstart P e₀ (e₀ + 2 + k) h2 (by omega) ∩
          evBscore P e₀ (e₀ + 2 + k) (by omega) ∩ (evBplay e₀ (e₀ + 2 + k) (by omega))ᶜ)
    have hstep : ∀ k : ℕ, v k ≤
        ENNReal.ofReal (260 * (epochLen (e₀ + 2 + k) : ℝ) *
          Real.exp (-(1 / 2 : ℝ) * marginThresh P e₀ (e₀ + 2 + k))) :=
      fun k => step4_play_fail_bound P he₀ (j := e₀ + 2 + k) (by omega)
    have hsplit : ∑' k : ℕ, v k ≤ v 0 + ∑' m : ℕ, v (m + 1) :=
      ennreal_tsum_le_zero_add v
    have hzero : v 0 ≤
        ENNReal.ofReal (260 * Real.exp (-(1 / 4 : ℝ) * qrt (epochLen e₀ : ℝ))) := by
      refine (hstep 0).trans (ENNReal.ofReal_le_ofReal ?_)
      simp only [add_zero, marginThresh, ↓reduceIte]
      rw [epochLen_eq_exp (e₀ + 2), mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
      have hp2 := lemma7_part2 he6
      have hcast : ((e₀ + 2 : ℕ) : ℝ) = (e₀ : ℝ) + 2 := by push_cast; ring
      rw [hcast]
      linarith
    let f : ℕ → ℝ := fun m => Real.exp (-(delta0 P / 4) * (epochLen (e₀ + 1 + m) : ℝ))
    have hT7 := lemma7_T7 P he₀
    have ⟨hsumf, hlef⟩ := lemma7_part4 (m₀ := e₀ + 1) (by omega)
      (a := delta0 P / 4) (by positivity) hT7.2.2.2
    let g : ℕ → ℝ := fun m => 260 * f m
    have hg_nn : ∀ m : ℕ, 0 ≤ g m := fun m => by
      dsimp only [g, f]; positivity
    have hg_sum : Summable g := hsumf.mul_left 260
    have hg_tsum : ∑' m : ℕ, g m ≤ 520 * Real.exp (-(delta0 P / 4) * (epochLen (e₀ + 1) : ℝ)) := by
      dsimp only [g]
      rw [tsum_mul_left]
      have hlef' : ∑' m : ℕ, f m ≤ 2 * Real.exp (-(delta0 P / 4) * (epochLen (e₀ + 1) : ℝ)) := hlef
      linarith
    have htail : ∑' m : ℕ, v (m + 1) ≤
        ENNReal.ofReal (520 * Real.exp (-(delta0 P / 4) * (epochLen (e₀ + 1) : ℝ))) := by
      have hterm : ∀ m : ℕ, v (m + 1) ≤ ENNReal.ofReal (g m) := by
        intro m
        refine (hstep (m + 1)).trans (ENNReal.ofReal_le_ofReal ?_)
        have hne : e₀ + 2 + (m + 1) ≠ e₀ + 2 := by omega
        have hm1 : e₀ + 2 + (m + 1) - 2 = e₀ + 1 + m := by omega
        dsimp only [g, f]
        unfold marginThresh
        rw [if_neg hne, hm1, epochLen_eq_exp (e₀ + 2 + (m + 1)), mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
        have hT6 := lemma7_T6 P he₀ (j := e₀ + 2 + (m + 1)) (by omega)
        rw [hm1] at hT6
        linarith
      calc
        ∑' m : ℕ, v (m + 1)
          ≤ ∑' m : ℕ, ENNReal.ofReal (g m) := ENNReal.tsum_le_tsum hterm
        _ = ENNReal.ofReal (∑' m : ℕ, g m) := (ENNReal.ofReal_tsum_of_nonneg hg_nn hg_sum).symm
        _ ≤ ENNReal.ofReal _ := ENNReal.ofReal_le_ofReal hg_tsum
    calc
      processMeasure peerMech P
          (⋃ k : ℕ, evGstart P e₀ (e₀ + 2 + k) h2 (by omega) ∩
            evBscore P e₀ (e₀ + 2 + k) (by omega) ∩ (evBplay e₀ (e₀ + 2 + k) (by omega))ᶜ)
        ≤ ∑' k : ℕ, v k := measure_iUnion_le _
      _ ≤ v 0 + ∑' m : ℕ, v (m + 1) := hsplit
      _ ≤ ENNReal.ofReal _ + ENNReal.ofReal _ := add_le_add hzero htail
      _ = ENNReal.ofReal (_ + _) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  -- Combine all 6 pieces via finite union bound
  have hsub := goodEvent_compl_subset P he₀
  have hu :
      processMeasure peerMech P (goodEvent P e₀ h2)ᶜ ≤
        processMeasure peerMech P (evA1 P e₀ h2)ᶜ +
        processMeasure peerMech P (evA1 P e₀ h2 ∩ (evA2a P e₀ (by omega))ᶜ) +
        processMeasure peerMech P (evA1 P e₀ h2 ∩ (evA2b e₀)ᶜ) +
        processMeasure peerMech P
          (evA1 P e₀ h2 ∩ evA2a P e₀ (by omega) ∩ evA2b e₀ ∩ (evA3 P e₀)ᶜ) +
        processMeasure peerMech P
          (⋃ k : ℕ, evGstart P e₀ (e₀ + 2 + k) h2 (by omega) ∩
            (evBscore P e₀ (e₀ + 2 + k) (by omega))ᶜ) +
        processMeasure peerMech P
          (⋃ k : ℕ, evGstart P e₀ (e₀ + 2 + k) h2 (by omega) ∩
            evBscore P e₀ (e₀ + 2 + k) (by omega) ∩ (evBplay e₀ (e₀ + 2 + k) (by omega))ᶜ) := by
    calc
      processMeasure peerMech P (goodEvent P e₀ h2)ᶜ
        ≤ processMeasure peerMech P _ := measure_mono hsub
      _ ≤ _ := by
          refine (measure_union_le _ _).trans (add_le_add_right ?_ _)
          refine (measure_union_le _ _).trans (add_le_add_right ?_ _)
          refine (measure_union_le _ _).trans (add_le_add_right ?_ _)
          refine (measure_union_le _ _).trans (add_le_add_right ?_ _)
          exact measure_union_le _ _
  have hnn1 : 0 ≤ Real.exp (-((cMin P) ^ 2 / 2) * (epochLen (e₀ - 1) : ℝ)) := by positivity
  have hnn2a : 0 ≤ Real.exp (-((cMin P) ^ 2 / 2) * (epochLen e₀ : ℝ)) := by positivity
  have hnn2b : 0 ≤ 15 * (3 / (Real.sqrt (q0 P) * qrt (epochLen e₀ : ℝ)) +
      Real.exp (-2 * (q0 P) ^ 2 * (epochLen e₀ : ℝ))) := by
    have := qrt_pos (Nat.cast_pos.2 (epochLen_pos e₀))
    positivity
  have hnn3 : 0 ≤ 26 * Real.exp (-(1 / 2 : ℝ) * (delta0 P) ^ 2 * (epochLen (e₀ + 1) : ℝ)) := by
    positivity
  have hnn4s : 0 ≤
      26 * (1 / (8 * (delta0 P) ^ 2) * Real.exp (-4 * delta0 P * qrt (epochLen e₀ : ℝ)) +
        Real.exp (-2 * (delta0 P) ^ 2 * (epochLen (e₀ + 2) : ℝ))) +
      26 * (1 / (8 * (delta0 P) ^ 2) *
        (2 * Real.exp (-4 * (delta0 P) ^ 2 * (epochLen (e₀ + 1) : ℝ))) +
        2 * Real.exp (-2 * (delta0 P) ^ 2 * (epochLen (e₀ + 3) : ℝ))) := by
    have := Real.exp_pos (-4 * delta0 P * qrt (epochLen e₀ : ℝ))
    have := Real.exp_pos (-2 * (delta0 P) ^ 2 * (epochLen (e₀ + 2) : ℝ))
    have := Real.exp_pos (-4 * (delta0 P) ^ 2 * (epochLen (e₀ + 1) : ℝ))
    have := Real.exp_pos (-2 * (delta0 P) ^ 2 * (epochLen (e₀ + 3) : ℝ))
    positivity
  have hnn4p : 0 ≤
      260 * Real.exp (-(1 / 4 : ℝ) * qrt (epochLen e₀ : ℝ)) +
      520 * Real.exp (-(delta0 P / 4) * (epochLen (e₀ + 1) : ℝ)) := by
    positivity
  refine hu.trans ?_
  calc
    _ ≤ ENNReal.ofReal _ + ENNReal.ofReal _ + ENNReal.ofReal _ + ENNReal.ofReal _ +
        ENNReal.ofReal _ + ENNReal.ofReal _ :=
      add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h1 h2a) h2b) h3) hscore_sum)
        hplay_sum
    _ = ENNReal.ofReal (etaBound P e₀) := by
      rw [← ENNReal.ofReal_add hnn1 hnn2a,
          ← ENNReal.ofReal_add (add_nonneg hnn1 hnn2a) hnn2b,
          ← ENNReal.ofReal_add (add_nonneg (add_nonneg hnn1 hnn2a) hnn2b) hnn3,
          ← ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg hnn1 hnn2a) hnn2b) hnn3) hnn4s,
          ← ENNReal.ofReal_add
            (add_nonneg (add_nonneg (add_nonneg (add_nonneg hnn1 hnn2a) hnn2b) hnn3) hnn4s) hnn4p]
      congr 1
      unfold etaBound
      ring

-- Convergence eta_{e0} -> 0 as e0 -> infinity.

private lemma tendsto_epochLen_atTop :
    Tendsto (fun n : ℕ => (epochLen n : ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun n => by exact_mod_cast id_le_epochLen n) tendsto_natCast_atTop_atTop

private lemma tendsto_qrt_comp {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun n => qrt (f n)) atTop atTop := by
  rw [tendsto_atTop] at hf ⊢
  intro b
  let B : ℝ := max 0 b
  rcases eventually_atTop.1 (hf (B ^ 4)) with ⟨N, hN⟩
  exact eventually_atTop.2 ⟨N, fun n hn =>
    (le_max_right 0 b).trans (le_qrt_of_pow_four_le (le_max_left 0 b) (hN n hn))⟩

private lemma tendsto_exp_neg_mul {f : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (hf : Tendsto f atTop atTop) :
    Tendsto (fun n => Real.exp (-a * f n)) atTop (nhds 0) :=
  Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.2 ha) hf)

private lemma tendsto_const_mul_zero {f : ℕ → ℝ} (c : ℝ) (hf : Tendsto f atTop (nhds 0)) :
    Tendsto (fun n => c * f n) atTop (nhds 0) := by
  have h := hf.const_mul c
  rwa [mul_zero] at h

private lemma tendsto_add_zero {f g : ℕ → ℝ} (hf : Tendsto f atTop (nhds 0))
    (hg : Tendsto g atTop (nhds 0)) :
    Tendsto (fun n => f n + g n) atTop (nhds 0) := by
  have h := hf.add hg
  rwa [add_zero] at h

lemma tendsto_etaBound_zero (P : CovSignLaw) :
    Tendsto (etaBound P) atTop (nhds 0) := by
  have hc_pos := cMin_pos P
  have hq_pos := q0_pos P
  have hd_pos := delta0_pos P
  have hL0 : Tendsto (fun n : ℕ => (epochLen n : ℝ)) atTop atTop := tendsto_epochLen_atTop
  have hLm1 : Tendsto (fun n : ℕ => (epochLen (n - 1) : ℝ)) atTop atTop :=
    hL0.comp (tendsto_sub_atTop_nat 1)
  have hLp1 : Tendsto (fun n : ℕ => (epochLen (n + 1) : ℝ)) atTop atTop :=
    hL0.comp (tendsto_add_atTop_nat 1)
  have hLp2 : Tendsto (fun n : ℕ => (epochLen (n + 2) : ℝ)) atTop atTop :=
    hL0.comp (tendsto_add_atTop_nat 2)
  have hLp3 : Tendsto (fun n : ℕ => (epochLen (n + 3) : ℝ)) atTop atTop :=
    hL0.comp (tendsto_add_atTop_nat 3)
  have hqrt : Tendsto (fun n : ℕ => qrt (epochLen n : ℝ)) atTop atTop :=
    tendsto_qrt_comp hL0
  have ht1 : Tendsto (fun n : ℕ => Real.exp (-((cMin P) ^ 2 / 2) * (epochLen (n - 1) : ℝ)))
      atTop (nhds 0) := tendsto_exp_neg_mul (by positivity) hLm1
  have ht2 : Tendsto (fun n : ℕ => Real.exp (-((cMin P) ^ 2 / 2) * (epochLen n : ℝ)))
      atTop (nhds 0) := tendsto_exp_neg_mul (by positivity) hL0
  have ht3a : Tendsto (fun n : ℕ => 3 / (Real.sqrt (q0 P) * qrt (epochLen n : ℝ)))
      atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.Tendsto.const_mul_atTop (Real.sqrt_pos.2 hq_pos) hqrt)
  have ht3b : Tendsto (fun n : ℕ => Real.exp (-2 * (q0 P) ^ 2 * (epochLen n : ℝ)))
      atTop (nhds 0) := by
    have h := tendsto_exp_neg_mul (a := 2 * (q0 P) ^ 2) (by positivity) hL0
    have heq : (fun n : ℕ => Real.exp (-(2 * (q0 P) ^ 2) * (epochLen n : ℝ))) =
        (fun n : ℕ => Real.exp (-2 * (q0 P) ^ 2 * (epochLen n : ℝ))) :=
      funext fun n => congrArg Real.exp (by ring)
    exact heq ▸ h
  have ht3 := tendsto_const_mul_zero 15 (tendsto_add_zero ht3a ht3b)
  have ht4 : Tendsto (fun n : ℕ =>
      26 * Real.exp (-(1 / 2 : ℝ) * (delta0 P) ^ 2 * (epochLen (n + 1) : ℝ))) atTop (nhds 0) := by
    have h := tendsto_exp_neg_mul (a := (1 / 2 : ℝ) * (delta0 P) ^ 2) (by positivity) hLp1
    have heq : (fun n : ℕ => Real.exp (-((1 / 2 : ℝ) * (delta0 P) ^ 2) * (epochLen (n + 1) : ℝ))) =
        (fun n : ℕ => Real.exp (-(1 / 2 : ℝ) * (delta0 P) ^ 2 * (epochLen (n + 1) : ℝ))) :=
      funext fun n => congrArg Real.exp (by ring)
    exact tendsto_const_mul_zero 26 (heq ▸ h)
  have ht5a : Tendsto (fun n : ℕ =>
      1 / (8 * (delta0 P) ^ 2) * Real.exp (-4 * delta0 P * qrt (epochLen n : ℝ)))
      atTop (nhds 0) := by
    have h := tendsto_exp_neg_mul (a := 4 * delta0 P) (by positivity) hqrt
    have heq : (fun n : ℕ => Real.exp (-(4 * delta0 P) * qrt (epochLen n : ℝ))) =
        (fun n : ℕ => Real.exp (-4 * delta0 P * qrt (epochLen n : ℝ))) :=
      funext fun n => congrArg Real.exp (by ring)
    exact tendsto_const_mul_zero (1 / (8 * (delta0 P) ^ 2)) (heq ▸ h)
  have ht5b : Tendsto (fun n : ℕ => Real.exp (-2 * (delta0 P) ^ 2 * (epochLen (n + 2) : ℝ)))
      atTop (nhds 0) := by
    have h := tendsto_exp_neg_mul (a := 2 * (delta0 P) ^ 2) (by positivity) hLp2
    have heq : (fun n : ℕ => Real.exp (-(2 * (delta0 P) ^ 2) * (epochLen (n + 2) : ℝ))) =
        (fun n : ℕ => Real.exp (-2 * (delta0 P) ^ 2 * (epochLen (n + 2) : ℝ))) :=
      funext fun n => congrArg Real.exp (by ring)
    exact heq ▸ h
  have ht5 := tendsto_const_mul_zero 26 (tendsto_add_zero ht5a ht5b)
  have ht6a : Tendsto (fun n : ℕ =>
      1 / (8 * (delta0 P) ^ 2) *
        (2 * Real.exp (-4 * (delta0 P) ^ 2 * (epochLen (n + 1) : ℝ)))) atTop (nhds 0) := by
    have h := tendsto_exp_neg_mul (a := 4 * (delta0 P) ^ 2) (by positivity) hLp1
    have heq : (fun n : ℕ => Real.exp (-(4 * (delta0 P) ^ 2) * (epochLen (n + 1) : ℝ))) =
        (fun n : ℕ => Real.exp (-4 * (delta0 P) ^ 2 * (epochLen (n + 1) : ℝ))) :=
      funext fun n => congrArg Real.exp (by ring)
    exact tendsto_const_mul_zero (1 / (8 * (delta0 P) ^ 2)) (tendsto_const_mul_zero 2 (heq ▸ h))
  have ht6b : Tendsto (fun n : ℕ =>
      2 * Real.exp (-2 * (delta0 P) ^ 2 * (epochLen (n + 3) : ℝ))) atTop (nhds 0) := by
    have h := tendsto_exp_neg_mul (a := 2 * (delta0 P) ^ 2) (by positivity) hLp3
    have heq : (fun n : ℕ => Real.exp (-(2 * (delta0 P) ^ 2) * (epochLen (n + 3) : ℝ))) =
        (fun n : ℕ => Real.exp (-2 * (delta0 P) ^ 2 * (epochLen (n + 3) : ℝ))) :=
      funext fun n => congrArg Real.exp (by ring)
    exact tendsto_const_mul_zero 2 (heq ▸ h)
  have ht6 := tendsto_const_mul_zero 26 (tendsto_add_zero ht6a ht6b)
  have ht7 := tendsto_const_mul_zero 260 (tendsto_exp_neg_mul (a := (1 / 4 : ℝ)) (by norm_num) hqrt)
  have ht8 := tendsto_const_mul_zero 520
    (tendsto_exp_neg_mul (a := delta0 P / 4) (by positivity) hLp1)
  exact tendsto_add_zero
    (tendsto_add_zero (tendsto_add_zero (tendsto_add_zero (tendsto_add_zero
      (tendsto_add_zero (tendsto_add_zero ht1 ht2) ht3) ht4) ht5) ht6) ht7) ht8

-- Main Theorem for every full-support covariance-sign law P.

theorem main_covSignLaw (P : CovSignLaw) :
    processMeasure peerMech P commonRelabelingEvent = 1 := by
  have hcompl_le : ∀ᶠ e₀ in atTop,
      processMeasure peerMech P commonRelabelingEventᶜ ≤ ENNReal.ofReal (etaBound P e₀) := by
    refine eventually_atTop.2 ⟨E_star P, fun e₀ he₀ => ?_⟩
    have h2 : 2 ≤ e₀ := by have := E_star_ge_six P; omega
    have hsub : commonRelabelingEventᶜ ⊆ (goodEvent P e₀ h2)ᶜ :=
      Set.compl_subset_compl.2 (goodEvent_subset_commonRelabeling P h2)
    exact (measure_mono hsub).trans (goodEvent_compl_le P he₀)
  have htend : Tendsto (fun e₀ => ENNReal.ofReal (etaBound P e₀)) atTop (nhds 0) := by
    have h := (ENNReal.continuous_ofReal.continuousAt.tendsto).comp (tendsto_etaBound_zero P)
    simpa [ENNReal.ofReal_zero] using h
  have hcompl_zero : processMeasure peerMech P commonRelabelingEventᶜ = 0 :=
    le_antisymm (ge_of_tendsto htend hcompl_le) (zero_le _)
  have htot := measure_add_measure_compl (μ := processMeasure peerMech P)
    commonRelabelingEvent_measurable
  rw [measure_univ, hcompl_zero, add_zero] at htot
  exact htot

-- Headline Theorem for FRL-586 (exact question.json specification).

theorem main_FRL586 :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ M : Mechanism k,
      ∀ P : AdmittedLaw,
        processMeasure M P.toCovSignLaw commonRelabelingEvent = 1 :=
  ⟨5, by decide, peerMech, fun P => main_covSignLaw P.toCovSignLaw⟩

end PeerPrediction586
end FrontierRL

namespace FrontierRL
namespace PeerPrediction586
namespace Certificate

open Finset Function MeasureTheory Preorder ProbabilityTheory Filter Topology
open scoped ENNReal BigOperators

-- Target 1: Lemma 1 (Constants, CA payoff bounds & strict gap, pathwise bijection dominance)

def pathwiseBijectionDominance : Prop :=
  (∀ P : CovSignLaw,
    0 < pMin P ∧ pMin P ≤ 1 / 9 ∧
    0 < cMin P ∧ cMin P ≤ 2 / 9 ∧
    0 < q0 P ∧ q0 P < 1 / 2 ∧
    0 < gamma0 P ∧ gamma0 P < 2 ∧
    0 < eps0 P ∧ eps0 P < 1 / 4 ∧
    0 < delta0 P ∧ delta0 P < cMin P / 8 ∧ delta0 P ≤ 1 / 36) ∧
  (∀ P : CovSignLaw, ∀ f g : Map3, |caPayoff P f g| ≤ 1) ∧
  (∀ P : CovSignLaw, ∀ πs π : Map3,
    Function.Bijective πs → Function.Bijective π → π ≠ πs →
    gamma0 P ≤ caPayoff P πs πs - caPayoff P π πs ∧
    gamma0 P ≤ caPayoff P πs πs - caPayoff P πs π) ∧
  (∀ (r : Rater) (t m : ℕ) (h : Prefix t) (hm1 : 1 ≤ m) (hmt : 5 * m ≤ t) (f : Map3),
    WR r h m hm1 hmt f ∈ ({0, (1 / 4 : ℝ), (1 / 2 : ℝ), (3 / 4 : ℝ)} : Set ℝ) ∧
    WR r h m hm1 hmt f ∈ Set.Icc (0 : ℝ) (3 / 4) ∧
    (¬ Function.Bijective f → WR r h m hm1 hmt f = 0)) ∧
  (∀ (r : Rater) (t m : ℕ) (h : Prefix t) (hm1 : 1 ≤ m) (hmt : 5 * m ≤ t) (π f : Map3),
    Function.Bijective π →
    (¬ Function.Bijective f →
      (1 / 4 : ℝ) * ZR r h m hm1 hmt ≤ WR r h m hm1 hmt π - WR r h m hm1 hmt f) ∧
    (Function.Bijective f →
      WR r h m hm1 hmt π - WR r h m hm1 hmt f =
        (1 / 4 : ℝ) * ZR r h m hm1 hmt * (CAR r h m hm1 hmt π - CAR r h m hm1 hmt f)) ∧
    WR r h m hm1 hmt π - WR r h m hm1 hmt f ∈ Set.Icc (diffLo f) (diffHi f) ∧
    diffHi f - diffLo f ≤ 1)

theorem checkedPathwiseBijectionDominance : pathwiseBijectionDominance := by
  refine ⟨?_, caPayoff_abs_le_one, ?_, ?_, ?_⟩
  · intro P
    exact ⟨pMin_pos P, pMin_le_one_ninth P, cMin_pos P, cMin_le_two_ninths P,
      q0_pos P, q0_lt_half P, gamma0_pos P, gamma0_lt_two P,
      eps0_pos P, eps0_lt_quarter P, delta0_pos P, delta0_lt_cMin_div_eight P, delta0_le_inv36 P⟩
  · intro P πs π hπs hπ hne
    exact ⟨caPayoff_gap_left P hπs hπ hne, caPayoff_gap_right P hπs hπ hne⟩
  · intro r t m h hm1 hmt f
    exact ⟨WR_values r h m hm1 hmt f, WR_mem_Icc r h m hm1 hmt f,
      fun hf => WR_eq_zero_of_not_bij r h m hm1 hmt hf⟩
  · intro r t m h hm1 hmt π f hπ
    exact ⟨fun hf => WR_sub_nonbij_ge r h m hm1 hmt hπ hf,
      fun hf => WR_sub_bij_eq r h m hm1 hmt hπ hf,
      WR_sub_mem_diffIcc r h m hm1 hmt hπ f,
      diffHi_sub_diffLo_le_one f⟩

-- Target 2: Lemmas 2 & 3 (Hedge concentration, frozen-rater invariance, exact conditional i.i.d.
-- block factorization under the Ionescu-Tulcea measure, and block moments)

def hedgeAndEpochFactorization : Prop :=
  (∀ S : Map3 → ℝ,
    (∀ a ∈ bijFinset, ∀ b ∈ nonBijFinset, Real.log 7 ≤ S a - S b) →
    (2 / 3 : ℝ) ≤ ∑ a ∈ bijFinset, hedgeProb S a) ∧
  (∀ (S : Map3 → ℝ) (πs : Map3) (M : ℝ),
    (∀ h : Map3, h ≠ πs → M ≤ S πs - S h) →
    1 - hedgeProb S πs ≤ 26 * Real.exp (-M)) ∧
  (∀ (e s : ℕ) (he : 1 ≤ e) (hs1 : 5 * epochStart e ≤ s) (hs2 : s ≤ 5 * epochStart (e + 1))
      (h : Prefix s) (f : Map3),
    cumScoreR peerMech (frozenRater e) s h f =
      cumScoreR peerMech (frozenRater e) (5 * epochStart e) (frestrictLe₂ hs1 h) f) ∧
  (∀ (P : CovSignLaw) (e : ℕ) (he : 1 ≤ e)
      (α : Prefix (5 * epochStart e)) (ξ : Fin (epochLen e) → BlockObs),
    processMeasure peerMech P
      (frestrictLe (5 * epochStart (e + 1)) ⁻¹'
        ((Finset.univ.filter (fun z : Prefix (5 * epochStart (e + 1)) =>
          frestrictLe₂ (by rw [epochStart_succ he]; omega) z = α ∧
          epochObs e (epochLen e) (by rw [← epochStart_succ he]; exact z) = ξ) :
            Finset (Prefix (5 * epochStart (e + 1)))) : Set (Prefix (5 * epochStart (e + 1))))) =
    processMeasure peerMech P (frestrictLe (5 * epochStart e) ⁻¹' {α}) *
      ENNReal.ofReal (prodPMF (blockPMF P (frozenDist e α)) (epochLen e) ξ)) ∧
  (∀ (P : CovSignLaw) (r : Rater) (p : Map3 → ℝ),
    (∀ f, 0 ≤ p f) → (∑ f : Map3, p f = 1) →
    cMin P ≤ ∑ ξ : BlockObs, blockPMF P p ξ * obsZ r ξ) ∧
  (∀ (P : CovSignLaw) (r : Rater) (p : Map3 → ℝ) (σ₁ σ₂ : Map3),
    (∀ f, 0 ≤ p f) → (1 / 2 : ℝ) ≤ ∑ f ∈ bijFinset, p f →
    Function.Bijective σ₁ → Function.Bijective σ₂ → σ₁ ≠ σ₂ →
    q0 P ≤ ∑ ξ ∈ Finset.univ.filter (fun ξ : BlockObs => obsW r σ₁ ξ - obsW r σ₂ ξ = 1 / 2),
      blockPMF P p ξ ∧
    q0 P ≤ ∑ ξ ∈ Finset.univ.filter (fun ξ : BlockObs => obsW r σ₁ ξ - obsW r σ₂ ξ = -(1 / 2)),
      blockPMF P p ξ) ∧
  (∀ (P : CovSignLaw) (r : Rater) (p : Map3 → ℝ) (πs h : Map3),
    (∀ f, 0 ≤ p f) → (∑ f : Map3, p f = 1) →
    Function.Bijective πs → 1 - eps0 P ≤ p πs → h ≠ πs →
    2 * delta0 P ≤ ∑ ξ : BlockObs, blockPMF P p ξ * (obsW r πs ξ - obsW r h ξ))

theorem checkedHedgeAndEpochFactorization : hedgeAndEpochFactorization := by
  refine ⟨hedge_bijection_mass, hedge_leader_concentration, ?_, ?_, ?_, ?_, ?_⟩
  · intro e s he hs1 hs2 h f
    exact frozen_cumScore_const he hs1 hs2 h f
  · intro P e he α ξ
    exact processMeasure_epoch_cond_iid P he α ξ
  · intro P r p _ hp1
    exact block_surj_expect_ge P r hp1
  · intro P r p σ₁ σ₂ hp0 hbij h1 h2 hne
    exact ⟨block_diff_mass_pos P r hp0 hbij h1 h2 hne,
      block_diff_mass_neg P r hp0 hbij h1 h2 hne⟩
  · intro P r p πs h hp0 hp1 hπs hp_pi hne
    exact block_lockin_drift P r hp0 hp1 hπs hp_pi hne

-- Target 3: Lemmas 4, 5, and 6 (Finite-product Hoeffding, central binomial bound, and
-- elementary 5-point lattice anti-concentration via Rademacher mixture coupling)

def hoeffdingAndLatticeAntiConcentration : Prop :=
  (∀ (Ω : Type) [Fintype Ω] (μ : Ω → ℝ) (n : ℕ) (V : Ω → ℝ) (a b t : ℝ),
    (∀ ω, 0 ≤ μ ω) → (∑ ω : Ω, μ ω = 1) → 1 ≤ n →
    (∀ ω, V ω ∈ Set.Icc a b) → b - a ≤ 1 → 0 ≤ t →
    ∑ x ∈ Finset.univ.filter
        (fun x : Fin n → Ω => ∑ i : Fin n, (V (x i) - ∑ ω : Ω, μ ω * V ω) ≤ -t),
      prodPMF μ n x ≤ Real.exp (-2 * t ^ 2 / (n : ℝ))) ∧
  (∀ m b : ℕ, 1 ≤ m → (Nat.choose m b : ℝ) / (2 : ℝ) ^ m ≤ 1 / Real.sqrt (m : ℝ)) ∧
  (∀ (Ω : Type) [Fintype Ω] (μ : Ω → ℝ) (D : Ω → ℝ) (q : ℝ) (L : ℕ) (a K : ℝ),
    (∀ ω, 0 ≤ μ ω) → (∑ ω : Ω, μ ω = 1) →
    (∀ ω, D ω ∈ ({-(1 / 2 : ℝ), -(1 / 4 : ℝ), 0, (1 / 4 : ℝ), (1 / 2 : ℝ)} : Set ℝ)) →
    0 < q → q < 1 / 2 →
    q ≤ ∑ ω ∈ Finset.univ.filter (fun ω => D ω = 1 / 2), μ ω →
    q ≤ ∑ ω ∈ Finset.univ.filter (fun ω => D ω = -(1 / 2)), μ ω →
    0 ≤ K →
    ∑ x ∈ Finset.univ.filter (fun x : Fin L → Ω => |a + ∑ i : Fin L, D (x i)| ≤ K),
      prodPMF μ L x ≤
      (2 * K + 1) / Real.sqrt (q * (L : ℝ)) + Real.exp (-2 * q ^ 2 * (L : ℝ)))

theorem checkedHoeffdingAndLatticeAntiConcentration : hoeffdingAndLatticeAntiConcentration := by
  refine ⟨?_, central_binom_bound, ?_⟩
  · intro Ω _ μ n V a b t hμ0 hμ1 hn hV hlen ht
    exact hoeffding_fin_prod hμ0 hμ1 hn V hV hlen ht
  · intro Ω _ μ D q L a K hμ0 hμ1 hD hq0 hqhalf hpos hneg hK
    exact lattice_anticonc hμ0 hμ1 D hD hq0 hqhalf hpos hneg L a K hK

-- Target 4: Lemma 7 (super-exponential epoch growth & thresholds) and Section 5 Steps 1-4
-- (bijection suppression, anti-concentration symmetry breaking, first lock-in, inductive
-- score maintenance and realized-play stabilization)

def growthBoundsAndInductiveLockIn : Prop :=
  (∀ e : ℕ, 2 ≤ e → epochStart e < 2 * epochLen (e - 1)) ∧
  (∀ e : ℕ, 6 ≤ e → ((e + 2 : ℝ) ^ 2) * Real.log 2 < (1 / 4 : ℝ) * qrt (epochLen e : ℝ)) ∧
  (∀ j : ℕ, 6 ≤ j → j ^ 2 * 2 ^ j ≤ epochLen (j - 2)) ∧
  (∀ (P : CovSignLaw) (e₀ : ℕ) (he₀ : E_star P ≤ e₀),
    processMeasure peerMech P (evA1 P e₀ (by have := E_star_ge_six P; omega))ᶜ ≤
      ENNReal.ofReal (Real.exp (-((cMin P) ^ 2 / 2) * (epochLen (e₀ - 1) : ℝ))) ∧
    processMeasure peerMech P
      (evA1 P e₀ (by have := E_star_ge_six P; omega) ∩
        (evA2a P e₀ (by have := E_star_ge_six P; omega))ᶜ) ≤
      ENNReal.ofReal (Real.exp (-((cMin P) ^ 2 / 2) * (epochLen e₀ : ℝ))) ∧
    processMeasure peerMech P
      (evA1 P e₀ (by have := E_star_ge_six P; omega) ∩ (evA2b e₀)ᶜ) ≤
      ENNReal.ofReal (15 * (3 / (Real.sqrt (q0 P) * qrt (epochLen e₀ : ℝ)) +
        Real.exp (-2 * (q0 P) ^ 2 * (epochLen e₀ : ℝ)))) ∧
    processMeasure peerMech P
      (evA1 P e₀ (by have := E_star_ge_six P; omega) ∩
        evA2a P e₀ (by have := E_star_ge_six P; omega) ∩ evA2b e₀ ∩ (evA3 P e₀)ᶜ) ≤
      ENNReal.ofReal (26 * Real.exp (-(1 / 2 : ℝ) * (delta0 P) ^ 2 * (epochLen (e₀ + 1) : ℝ))) ∧
    (evA1 P e₀ (by have := E_star_ge_six P; omega) ∩
      evA2a P e₀ (by have := E_star_ge_six P; omega) ∩ evA2b e₀ ∩ evA3 P e₀ ⊆
      evGstart P e₀ (e₀ + 2) (by have := E_star_ge_six P; omega) le_rfl) ∧
    (∀ (j : ℕ) (hj : e₀ + 2 ≤ j),
      (evGstart P e₀ j (by have := E_star_ge_six P; omega) hj ∩ evBscore P e₀ j hj ⊆
        evGstart P e₀ (j + 1) (by have := E_star_ge_six P; omega) (by omega)) ∧
      processMeasure peerMech P
        (evGstart P e₀ j (by have := E_star_ge_six P; omega) hj ∩ (evBscore P e₀ j hj)ᶜ) ≤
        ENNReal.ofReal (26 * (1 / (8 * (delta0 P) ^ 2) *
          Real.exp (-4 * delta0 P * marginThresh P e₀ j) +
          Real.exp (-2 * (delta0 P) ^ 2 * (epochLen j : ℝ)))) ∧
      processMeasure peerMech P
        (evGstart P e₀ j (by have := E_star_ge_six P; omega) hj ∩
          evBscore P e₀ j hj ∩ (evBplay e₀ j hj)ᶜ) ≤
        ENNReal.ofReal (260 * (epochLen j : ℝ) *
          Real.exp (-(1 / 2 : ℝ) * marginThresh P e₀ j))))

theorem checkedGrowthBoundsAndInductiveLockIn : growthBoundsAndInductiveLockIn := by
  refine ⟨fun _ h => epochStart_lt_two_mul_prev h,
    fun _ h => lemma7_part2 h,
    fun _ h => lemma7_part3 h, ?_⟩
  intro P e₀ he₀
  refine ⟨step1_fail_bound P he₀, step2a_fail_bound P he₀, step2b_fail_bound P he₀,
    step3_fail_bound P he₀, step3_entry P he₀, ?_⟩
  intro j hj
  exact ⟨step4_inductive_preservation P (by have := E_star_ge_six P; omega) hj,
    step4_score_fail_bound P he₀ hj,
    step4_play_fail_bound P he₀ hj⟩

-- Target 5: Section 5 Step 5 (Measurability, E_{e0} ⊆ C, explicit failure bound eta_{e0} -> 0,
-- and almost-sure common-relabeling convergence of peerMech for every CovSignLaw)

def explicitMechanismAlmostSureConvergence : Prop :=
  MeasurableSet commonRelabelingEvent ∧
  (∀ (P : CovSignLaw) (e₀ : ℕ) (he₀ : 2 ≤ e₀),
    MeasurableSet (goodEvent P e₀ he₀) ∧
    goodEvent P e₀ he₀ ⊆ commonRelabelingEvent) ∧
  (∀ (P : CovSignLaw) (e₀ : ℕ) (he₀ : E_star P ≤ e₀),
    processMeasure peerMech P (goodEvent P e₀ (by have := E_star_ge_six P; omega))ᶜ ≤
      ENNReal.ofReal (etaBound P e₀)) ∧
  (∀ P : CovSignLaw, Tendsto (etaBound P) atTop (nhds 0)) ∧
  (∀ P : CovSignLaw, processMeasure peerMech P commonRelabelingEvent = 1)

theorem checkedExplicitMechanismAlmostSureConvergence :
    explicitMechanismAlmostSureConvergence :=
  ⟨commonRelabelingEvent_measurable,
   fun P e₀ he₀ => ⟨goodEvent_measurable P e₀ he₀, goodEvent_subset_commonRelabeling P he₀⟩,
   fun P _ he₀ => goodEvent_compl_le P he₀,
   tendsto_etaBound_zero,
   main_covSignLaw⟩

-- Target 6: Exact headline resolution of FRL-586 matching question.json verbatim

def mainResolutionFRL586 : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ ∃ M : Mechanism k,
    ∀ P : AdmittedLaw,
      processMeasure M P.toCovSignLaw commonRelabelingEvent = 1

theorem checkedMainResolutionFRL586 : mainResolutionFRL586 :=
  main_FRL586

end Certificate
end PeerPrediction586
end FrontierRL

-- Public target comparisons and axiom reports.
example : FrontierRL.PeerPrediction586.Certificate.pathwiseBijectionDominance := FrontierRL.PeerPrediction586.Certificate.checkedPathwiseBijectionDominance
#print axioms FrontierRL.PeerPrediction586.Certificate.checkedPathwiseBijectionDominance
example : FrontierRL.PeerPrediction586.Certificate.hedgeAndEpochFactorization := FrontierRL.PeerPrediction586.Certificate.checkedHedgeAndEpochFactorization
#print axioms FrontierRL.PeerPrediction586.Certificate.checkedHedgeAndEpochFactorization
example : FrontierRL.PeerPrediction586.Certificate.hoeffdingAndLatticeAntiConcentration := FrontierRL.PeerPrediction586.Certificate.checkedHoeffdingAndLatticeAntiConcentration
#print axioms FrontierRL.PeerPrediction586.Certificate.checkedHoeffdingAndLatticeAntiConcentration
example : FrontierRL.PeerPrediction586.Certificate.growthBoundsAndInductiveLockIn := FrontierRL.PeerPrediction586.Certificate.checkedGrowthBoundsAndInductiveLockIn
#print axioms FrontierRL.PeerPrediction586.Certificate.checkedGrowthBoundsAndInductiveLockIn
example : FrontierRL.PeerPrediction586.Certificate.explicitMechanismAlmostSureConvergence := FrontierRL.PeerPrediction586.Certificate.checkedExplicitMechanismAlmostSureConvergence
#print axioms FrontierRL.PeerPrediction586.Certificate.checkedExplicitMechanismAlmostSureConvergence
example : FrontierRL.PeerPrediction586.Certificate.mainResolutionFRL586 := FrontierRL.PeerPrediction586.Certificate.checkedMainResolutionFRL586
#print axioms FrontierRL.PeerPrediction586.Certificate.checkedMainResolutionFRL586

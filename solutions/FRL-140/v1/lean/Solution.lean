import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace FrontierRL.LongComputation140

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

-- ============================================================================
-- Section 1: Transition Rules, Iterated Rollouts, and Combinatorial Dimensions
-- ============================================================================

-- Iterated k-step rollout of a deterministic transition rule pi : S x alpha -> S.
def rolloutAux {S α : Type*} (π : S × α → S) (s₀ : S) : ∀ (k : ℕ), (Fin k → α) → S
  | 0, _ => s₀
  | k + 1, w => π (rolloutAux π s₀ k (fun i => w i.castSucc), w (Fin.last k))

-- Length-T rollout predictor pi^(T) : S x alpha^T -> S.
def rollout {S α : Type*} (π : S × α → S) {T : ℕ} (x : S × (Fin T → α)) : S :=
  rolloutAux π x.1 T x.2

-- Induced class Pi^(T) of length-T rollout predictors.
def rolloutClass {S α : Type*} (rules : Set (S × α → S)) (T : ℕ) :
    Set (S × (Fin T → α) → S) :=
  (fun π => rollout π (T := T)) '' rules

lemma rollout_zero {S α : Type*} (π : S × α → S) (x : S × (Fin 0 → α)) :
    rollout π x = x.1 :=
  rfl

-- Natarajan shattering of a finite subset C of X by a function class F subset Y^X.
def NatarajanShatters {X Y : Type*} (F : Set (X → Y)) (C : Finset X) : Prop :=
  ∃ f₀ f₁ : X → Y, (∀ u ∈ C, f₀ u ≠ f₁ u) ∧
    ∀ B : Finset X, B ⊆ C → ∃ h ∈ F,
      (∀ u ∈ B, h u = f₁ u) ∧ (∀ u ∈ C, u ∉ B → h u = f₀ u)

-- Natarajan dimension in N union {infty}.
noncomputable def ndim {X Y : Type*} (F : Set (X → Y)) : ℕ∞ :=
  ⨆ (C : Finset X) (_ : NatarajanShatters F C), (C.card : ℕ∞)

-- VC shattering for binary-valued classes.
def VCShatters {X : Type*} (F : Set (X → Bool)) (C : Finset X) : Prop :=
  ∀ B : Finset X, B ⊆ C → ∃ h ∈ F,
    (∀ u ∈ B, h u = true) ∧ (∀ u ∈ C, u ∉ B → h u = false)

-- VC dimension in N union {infty}.
noncomputable def vcdim {X : Type*} (F : Set (X → Bool)) : ℕ∞ :=
  ⨆ (C : Finset X) (_ : VCShatters F C), (C.card : ℕ∞)

-- Complete binary Littlestone mistake tree of depth L shattered by F.
def LittlestoneShatters {X : Type*} (F : Set (X → Bool)) (L : ℕ) : Prop :=
  ∃ tree : ∀ r : Fin L, (Fin r.1 → Bool) → X,
    ∀ path : Fin L → Bool, ∃ h ∈ F,
      ∀ r : Fin L, h (tree r (fun i => path ⟨i.1, Nat.lt_trans i.2 r.2⟩)) = path r

-- Littlestone dimension in N union {infty}.
noncomputable def ldim {X : Type*} (F : Set (X → Bool)) : ℕ∞ :=
  ⨆ (L : ℕ) (_ : LittlestoneShatters F L), (L : ℕ∞)

lemma ndim_le_iff {X Y : Type*} {F : Set (X → Y)} {d : ℕ} :
    ndim F ≤ (d : ℕ∞) ↔ ∀ C : Finset X, NatarajanShatters F C → C.card ≤ d := by
  simp only [ndim, iSup_le_iff, Nat.cast_le]

lemma le_ndim_of_shatters {X Y : Type*} {F : Set (X → Y)} {C : Finset X}
    (hC : NatarajanShatters F C) : (C.card : ℕ∞) ≤ ndim F := by
  unfold ndim
  exact le_iSup₂_of_le C hC le_rfl

lemma vcdim_le_iff {X : Type*} {F : Set (X → Bool)} {d : ℕ} :
    vcdim F ≤ (d : ℕ∞) ↔ ∀ C : Finset X, VCShatters F C → C.card ≤ d := by
  simp only [vcdim, iSup_le_iff, Nat.cast_le]

lemma le_vcdim_of_shatters {X : Type*} {F : Set (X → Bool)} {C : Finset X}
    (hC : VCShatters F C) : (C.card : ℕ∞) ≤ vcdim F := by
  unfold vcdim
  exact le_iSup₂_of_le C hC le_rfl

lemma ldim_eq_top_of_forall {X : Type*} {F : Set (X → Bool)}
    (h : ∀ L : ℕ, LittlestoneShatters F L) : ldim F = ⊤ := by
  rw [eq_top_iff]
  refine le_of_forall_lt fun a ha => ?_
  lift a to ℕ using ne_top_of_lt ha
  calc
    (a : ℕ∞) < ((a + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self a
    _ ≤ ldim F := by
      unfold ldim
      exact le_iSup₂_of_le (a + 1) (h (a + 1)) le_rfl

lemma natarajanShatters_iff_vcShatters {X : Type*} (F : Set (X → Bool)) (C : Finset X) :
    NatarajanShatters F C ↔ VCShatters F C := by
  classical
  constructor
  · rintro ⟨f₀, f₁, hne, hshat⟩ B hBC
    let B' : Finset X :=
      (B.filter fun u => f₁ u = true) ∪ ((C \ B).filter fun u => f₀ u = true)
    have hB' : B' ⊆ C := by
      intro u hu
      rcases Finset.mem_union.mp hu with h1 | h2
      · exact hBC (Finset.mem_filter.mp h1).1
      · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).1
    obtain ⟨h, hhF, hh1, hh0⟩ := hshat B' hB'
    refine ⟨h, hhF, ?_, ?_⟩
    · intro u huB
      have huC : u ∈ C := hBC huB
      have hne_u := hne u huC
      by_cases hf1 : f₁ u = true
      · have huB' : u ∈ B' := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huB, hf1⟩)
        rw [hh1 u huB', hf1]
      · have huB' : u ∉ B' := by
          intro hmem
          rcases Finset.mem_union.mp hmem with h1 | h2
          · exact hf1 (Finset.mem_filter.mp h1).2
          · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 huB
        rw [hh0 u huC huB']
        cases h0 : f₀ u <;> cases h1 : f₁ u <;> simp_all
    · intro u huC huNB
      have huCB : u ∈ C \ B := Finset.mem_sdiff.mpr ⟨huC, huNB⟩
      have hne_u := hne u huC
      by_cases hf0 : f₀ u = true
      · have huB' : u ∈ B' := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huCB, hf0⟩)
        rw [hh1 u huB']
        cases h0 : f₀ u <;> cases h1 : f₁ u <;> simp_all
      · have huB' : u ∉ B' := by
          intro hmem
          rcases Finset.mem_union.mp hmem with h1 | h2
          · exact huNB (Finset.mem_filter.mp h1).1
          · exact hf0 (Finset.mem_filter.mp h2).2
        rw [hh0 u huC huB']
        cases h0 : f₀ u <;> simp_all
  · intro hvc
    refine ⟨fun _ => false, fun _ => true, fun _ _ => Bool.false_ne_true, hvc⟩

lemma ndim_eq_vcdim {X : Type*} (F : Set (X → Bool)) : ndim F = vcdim F := by
  unfold ndim vcdim
  congr 1
  ext C
  simp only [natarajanShatters_iff_vcShatters]

-- Direct proof for d = 0 valid on arbitrary (possibly infinite) domain X.
lemma subsingleton_of_ndim_eq_zero {X Y : Type*} {F : Set (X → Y)} (hd : ndim F ≤ 0) :
    F.Subsingleton := by
  intro h₁ hh₁ h₂ hh₂
  by_contra hne
  have hex : ∃ u : X, h₁ u ≠ h₂ u := by
    by_contra hall
    push_neg at hall
    exact hne (funext hall)
  obtain ⟨u, hu⟩ := hex
  have hshat : NatarajanShatters F {u} := by
    refine ⟨h₁, h₂, ?_, ?_⟩
    · intro v hv
      rw [Finset.mem_singleton.mp hv]
      exact hu
    · intro B hB
      by_cases huB : u ∈ B
      · refine ⟨h₂, hh₂, ?_, ?_⟩
        · intro v hv
          rw [Finset.mem_singleton.mp (hB hv)]
        · intro v hv hvNB
          have hv1 : v = u := Finset.mem_singleton.mp hv
          exact False.elim (hvNB (hv1 ▸ huB))
      · refine ⟨h₁, hh₁, ?_, ?_⟩
        · intro v hv
          have hv1 : v = u := Finset.mem_singleton.mp (hB hv)
          exact False.elim (huB (hv1 ▸ hv))
        · intro v hv _
          rw [Finset.mem_singleton.mp hv]
  have hle : ({u} : Finset X).card ≤ 0 := (ndim_le_iff.mp hd) {u} hshat
  simp at hle

-- ============================================================================
-- Section 2: Measurability of Rollouts and Error Functionals
-- ============================================================================

lemma measurable_rolloutAux {S α : Type*} [MeasurableSpace S] [MeasurableSpace α]
    {π : S × α → S} (hπ : Measurable π) :
    ∀ (k : ℕ), Measurable (fun p : S × (Fin k → α) => rolloutAux π p.1 k p.2)
  | 0 => measurable_fst
  | k + 1 => by
    have ih := measurable_rolloutAux hπ k
    have hpref : Measurable (fun p : S × (Fin (k + 1) → α) =>
        (p.1, fun i : Fin k => p.2 i.castSucc)) :=
      measurable_fst.prodMk (measurable_pi_lambda _ fun i =>
        (measurable_pi_apply i.castSucc).comp measurable_snd)
    have hlast : Measurable (fun p : S × (Fin (k + 1) → α) => p.2 (Fin.last k)) :=
      (measurable_pi_apply (Fin.last k)).comp measurable_snd
    exact hπ.comp ((ih.comp hpref).prodMk hlast)

lemma measurable_rollout {S α : Type*} [MeasurableSpace S] [MeasurableSpace α]
    {π : S × α → S} (hπ : Measurable π) (T : ℕ) :
    Measurable (fun x : S × (Fin T → α) => rollout π x) :=
  measurable_rolloutAux hπ T

-- Joint measurability for parametrized rule families F : Theta x S x alpha -> S.
lemma measurable_rolloutAux_param {Θ S α : Type*}
    [MeasurableSpace Θ] [MeasurableSpace S] [MeasurableSpace α]
    {F : Θ × S × α → S} (hF : Measurable F) :
    ∀ (k : ℕ), Measurable (fun p : Θ × S × (Fin k → α) =>
      rolloutAux (fun q => F (p.1, q)) p.2.1 k p.2.2)
  | 0 => measurable_fst.comp measurable_snd
  | k + 1 => by
    have ih := measurable_rolloutAux_param hF k
    have hpref : Measurable (fun p : Θ × S × (Fin (k + 1) → α) =>
        (p.1, (p.2.1, fun i : Fin k => p.2.2 i.castSucc))) :=
      measurable_fst.prodMk
        ((measurable_fst.comp measurable_snd).prodMk
          (measurable_pi_lambda _ fun i =>
            (measurable_pi_apply i.castSucc).comp (measurable_snd.comp measurable_snd)))
    have hlast : Measurable (fun p : Θ × S × (Fin (k + 1) → α) =>
        p.2.2 (Fin.last k)) :=
      (measurable_pi_apply (Fin.last k)).comp (measurable_snd.comp measurable_snd)
    exact hF.comp (measurable_fst.prodMk ((ih.comp hpref).prodMk hlast))

lemma measurable_rollout_param {Θ S α : Type*}
    [MeasurableSpace Θ] [MeasurableSpace S] [MeasurableSpace α]
    {F : Θ × S × α → S} (hF : Measurable F) (T : ℕ) :
    Measurable (fun p : Θ × S × (Fin T → α) =>
      rollout (fun q => F (p.1, q)) p.2) :=
  measurable_rolloutAux_param hF T

-- Disagreement set, binary error indicator, population error, and empirical error.
def errSet {S α : Type*} {T : ℕ} (h hStar : S × (Fin T → α) → S) :
    Set (S × (Fin T → α)) :=
  {x | h x ≠ hStar x}

def errInd {S α : Type*} [DecidableEq S] {T : ℕ} (π πStar : S × α → S)
    (x : S × (Fin T → α)) : ℝ :=
  if rollout π x ≠ rollout πStar x then 1 else 0

noncomputable def popErr {S α : Type*} [MeasurableSpace S] [MeasurableSpace α] {T : ℕ}
    (ρ : Measure (S × (Fin T → α))) (h hStar : S × (Fin T → α) → S) : ℝ :=
  (ρ (errSet h hStar)).toReal

noncomputable def empErr {S α : Type*} [DecidableEq S] {T m : ℕ}
    (π πStar : S × α → S) (D : Fin m → S × (Fin T → α)) : ℝ :=
  (1 / (m : ℝ)) * ∑ i : Fin m, errInd π πStar (D i)

-- Bad training sample event A and double-sample symmetrization event B (Lemma 4).
def badEventA {S α : Type*} [DecidableEq S] [MeasurableSpace S] [MeasurableSpace α]
    {T m : ℕ} (rules : Set (S × α → S)) (πStar : S × α → S)
    (ρ : Measure (S × (Fin T → α))) (ε : ℝ) :
    Set (Fin m → S × (Fin T → α)) :=
  {D | ∃ π ∈ rules, empErr π πStar D = 0 ∧ ε < popErr ρ (rollout π) (rollout πStar)}

def symmetrizationEventB {S α : Type*} [DecidableEq S] {T m : ℕ}
    (rules : Set (S × α → S)) (πStar : S × α → S) (ε : ℝ) :
    Set ((Fin m → S × (Fin T → α)) × (Fin m → S × (Fin T → α))) :=
  {p | ∃ π ∈ rules, empErr π πStar p.1 = 0 ∧ ε / 2 ≤ empErr π πStar p.2}

-- Explicit degree-3 uniform polynomial P and sample/query complexity m (Lemma 5).
noncomputable def polyBound (x₁ x₂ x₃ x₄ x₅ : ℝ) : ℝ :=
  1 + 6 * x₃ * (x₁ * (2 + x₁ + x₅ + 3 * x₂ + x₃) + 1 + x₄)

noncomputable def sampleCount (d cardS T : ℕ) (ε δ : ℝ) : ℕ :=
  if cardS ≤ 1 ∨ d = 0 then 0
  else Nat.ceil ((6 / ε) *
    ((d : ℝ) * Real.log (6 * (d : ℝ) * (T : ℝ) * ((cardS : ℝ) ^ 3) / ε) +
      Real.log (2 / δ)))

-- ============================================================================
-- Section 3: Basic Properties of Error Functionals and Degenerate Base Cases
-- ============================================================================

lemma errInd_nonneg {S α : Type*} [DecidableEq S] {T : ℕ} (π πStar : S × α → S)
    (x : S × (Fin T → α)) : 0 ≤ errInd π πStar x := by
  unfold errInd
  split_ifs <;> norm_num

lemma errInd_le_one {S α : Type*} [DecidableEq S] {T : ℕ} (π πStar : S × α → S)
    (x : S × (Fin T → α)) : errInd π πStar x ≤ 1 := by
  unfold errInd
  split_ifs <;> norm_num

lemma errInd_sq {S α : Type*} [DecidableEq S] {T : ℕ} (π πStar : S × α → S)
    (x : S × (Fin T → α)) : (errInd π πStar x) ^ 2 = errInd π πStar x := by
  unfold errInd
  split_ifs <;> norm_num

lemma empErr_eq_zero_iff {S α : Type*} [DecidableEq S] {T m : ℕ} (hm : 0 < m)
    (π πStar : S × α → S) (D : Fin m → S × (Fin T → α)) :
    empErr π πStar D = 0 ↔ ∀ i : Fin m, rollout π (D i) = rollout πStar (D i) := by
  unfold empErr
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hinv : (1 / (m : ℝ)) ≠ 0 := one_div_ne_zero (ne_of_gt hmR)
  rw [mul_eq_zero, or_iff_right hinv]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => errInd_nonneg π πStar (D i))]
  constructor
  · intro h i
    have hi := h i (Finset.mem_univ i)
    unfold errInd at hi
    by_contra hne
    simp [hne] at hi
  · intro h i _
    unfold errInd
    simp [h i]

lemma measurableSet_errSet {S α : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [Countable S] [MeasurableSpace α] {T : ℕ} {h hStar : S × (Fin T → α) → S}
    (hh : Measurable h) (hhStar : Measurable hStar) :
    MeasurableSet (errSet h hStar) := by
  have hdiag : MeasurableSet {p : S × S | p.1 = p.2} := by
    have : {p : S × S | p.1 = p.2} = ⋃ s : S, ({s} : Set S) ×ˢ ({s} : Set S) := by
      ext ⟨a, b⟩
      simp
    rw [this]
    exact MeasurableSet.iUnion fun s =>
      (MeasurableSet.of_discrete).prod (MeasurableSet.of_discrete)
  have heq : errSet h hStar = ((fun x => (h x, hStar x)) ⁻¹' {p : S × S | p.1 = p.2})ᶜ := by
    ext x
    simp [errSet]
  rw [heq]
  exact (hdiag.preimage (hh.prodMk hhStar)).compl

lemma measurable_errInd {S α : Type*} [DecidableEq S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [Countable S] [MeasurableSpace α] {T : ℕ}
    {π πStar : S × α → S} (hπ : Measurable π) (hπStar : Measurable πStar) :
    Measurable (errInd π πStar (T := T)) := by
  have hset : MeasurableSet (errSet (rollout π (T := T)) (rollout πStar (T := T))) :=
    measurableSet_errSet (measurable_rollout hπ T) (measurable_rollout hπStar T)
  have hfun : errInd π πStar (T := T) =
      (errSet (rollout π (T := T)) (rollout πStar (T := T))).indicator (fun _ => (1 : ℝ)) := by
    ext x
    simp [errInd, errSet, Set.indicator]
  rw [hfun]
  exact measurable_const.indicator hset

lemma measurable_empErr {S α : Type*} [DecidableEq S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [Countable S] [MeasurableSpace α] {T m : ℕ}
    {π πStar : S × α → S} (hπ : Measurable π) (hπStar : Measurable πStar) :
    Measurable (empErr π πStar (T := T) (m := m)) := by
  unfold empErr
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ =>
    (measurable_errInd hπ hπStar).comp (measurable_pi_apply i))

lemma integral_errInd_eq_popErr {S α : Type*} [DecidableEq S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [Countable S] [MeasurableSpace α] {T : ℕ}
    {π πStar : S × α → S} (hπ : Measurable π) (hπStar : Measurable πStar)
    (ρ : Measure (S × (Fin T → α))) :
    ∫ x, errInd π πStar x ∂ρ = popErr ρ (rollout π) (rollout πStar) := by
  have hset : MeasurableSet (errSet (rollout π (T := T)) (rollout πStar (T := T))) :=
    measurableSet_errSet (measurable_rollout hπ T) (measurable_rollout hπStar T)
  have hfun : errInd π πStar (T := T) =
      (errSet (rollout π (T := T)) (rollout πStar (T := T))).indicator (fun _ => (1 : ℝ)) := by
    ext x
    simp [errInd, errSet, Set.indicator]
  rw [hfun, integral_indicator_const _ hset]
  simp [popErr, Measure.real]

lemma popErr_self {S α : Type*} [MeasurableSpace S] [MeasurableSpace α] {T : ℕ}
    (ρ : Measure (S × (Fin T → α))) (h : S × (Fin T → α) → S) :
    popErr ρ h h = 0 := by
  unfold popErr errSet
  simp

lemma popErr_eq_zero_of_card_le_one {S α : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSpace α] {T : ℕ} (hS : Fintype.card S ≤ 1)
    (ρ : Measure (S × (Fin T → α))) (h hStar : S × (Fin T → α) → S) :
    popErr ρ h hStar = 0 := by
  have hsub : Subsingleton S := Fintype.card_le_one_iff_subsingleton.mp hS
  have heq : h = hStar := funext fun x => Subsingleton.elim (h x) (hStar x)
  rw [heq, popErr_self]

lemma popErr_rollout_zero {S α : Type*} [MeasurableSpace S] [MeasurableSpace α]
    (ρ : Measure (S × (Fin 0 → α))) (πStar : S × α → S) :
    popErr ρ (fun x : S × (Fin 0 → α) => x.1) (rollout πStar) = 0 := by
  have heq : (fun x : S × (Fin 0 → α) => x.1) = rollout πStar := funext fun _ => rfl
  rw [heq, popErr_self]

end FrontierRL.LongComputation140

namespace FrontierRL.LongComputation140

open Finset
open scoped ENNReal

-- ============================================================================
-- Section 4: Lemma 1 — Effective-Alphabet Restriction
-- ============================================================================

noncomputable def effectiveAlphabet {S α : Type*} {T n : ℕ}
    (Z : Fin n → S × (Fin T → α)) : Finset α := by
  classical
  exact Finset.univ.image fun p : Fin n × Fin T => (Z p.1).2 p.2

noncomputable def effectiveDomain {S α : Type*} [Fintype S] {T n : ℕ}
    (Z : Fin n → S × (Fin T → α)) : Finset (S × α) :=
  (Finset.univ : Finset S) ×ˢ effectiveAlphabet Z

def rolloutPatterns {S α : Type*} (rules : Set (S × α → S)) {T n : ℕ}
    (Z : Fin n → S × (Fin T → α)) : Set (Fin n → S) :=
  {v | ∃ π ∈ rules, ∀ j : Fin n, rollout π (Z j) = v j}

def restrictClass {X Y : Type*} (F : Set (X → Y)) (D : Finset X) :
    Set ({u : X // u ∈ D} → Y) :=
  {g | ∃ h ∈ F, ∀ u : {u : X // u ∈ D}, h u.1 = g u}

lemma mem_effectiveAlphabet {S α : Type*} {T n : ℕ}
    (Z : Fin n → S × (Fin T → α)) (j : Fin n) (t : Fin T) :
    (Z j).2 t ∈ effectiveAlphabet Z := by
  classical
  unfold effectiveAlphabet
  exact Finset.mem_image.mpr ⟨(j, t), Finset.mem_univ _, rfl⟩

lemma card_effectiveAlphabet_le {S α : Type*} {T n : ℕ}
    (Z : Fin n → S × (Fin T → α)) :
    (effectiveAlphabet Z).card ≤ n * T := by
  classical
  unfold effectiveAlphabet
  calc
    (Finset.univ.image fun p : Fin n × Fin T => (Z p.1).2 p.2).card
        ≤ (Finset.univ : Finset (Fin n × Fin T)).card := Finset.card_image_le
    _ = n * T := by simp [Fintype.card_prod]

lemma card_effectiveDomain_eq {S α : Type*} [Fintype S] {T n : ℕ}
    (Z : Fin n → S × (Fin T → α)) :
    (effectiveDomain Z).card = Fintype.card S * (effectiveAlphabet Z).card := by
  unfold effectiveDomain
  rw [Finset.card_product, Finset.card_univ]

lemma card_effectiveDomain_le {S α : Type*} [Fintype S] {T n : ℕ}
    (Z : Fin n → S × (Fin T → α)) :
    (effectiveDomain Z).card ≤ n * T * Fintype.card S := by
  rw [card_effectiveDomain_eq, mul_comm]
  exact Nat.mul_le_mul_right (Fintype.card S) (card_effectiveAlphabet_le Z)

-- Lemma 1(2): Restriction to any finite subdomain D does not increase Natarajan dimension.
lemma ndim_restrictClass_le {X Y : Type*} (F : Set (X → Y)) (D : Finset X) :
    ndim (restrictClass F D) ≤ ndim F := by
  classical
  unfold ndim
  refine iSup₂_le fun C hC => ?_
  rcases hC with ⟨f₀, f₁, hne, hshat⟩
  let C' : Finset X := C.image Subtype.val
  have hcard : C'.card = C.card := Finset.card_image_of_injective C Subtype.val_injective
  have hshat' : NatarajanShatters F C' := by
    have hnonempty : F.Nonempty := by
      obtain ⟨g, ⟨h, hh, _⟩, _⟩ := hshat ∅ (Finset.empty_subset C)
      exact ⟨h, hh⟩
    obtain ⟨h₀, _⟩ := hnonempty
    let g₀ : X → Y := fun x => if hx : x ∈ D then f₀ ⟨x, hx⟩ else h₀ x
    let g₁ : X → Y := fun x => if hx : x ∈ D then f₁ ⟨x, hx⟩ else h₀ x
    refine ⟨g₀, g₁, ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_image.mp hu with ⟨⟨x, hxD⟩, hxC, rfl⟩
      simp only [g₀, g₁, dif_pos hxD]
      exact hne ⟨x, hxD⟩ hxC
    · intro B hBC'
      let B₀ : Finset {u : X // u ∈ D} := C.filter fun u => u.1 ∈ B
      have hB₀ : B₀ ⊆ C := Finset.filter_subset _ C
      obtain ⟨g, ⟨h, hhF, hgh⟩, hg1, hg0⟩ := hshat B₀ hB₀
      refine ⟨h, hhF, ?_, ?_⟩
      · intro u huB
        rcases Finset.mem_image.mp (hBC' huB) with ⟨⟨x, hxD⟩, hxC, rfl⟩
        have hxB₀ : (⟨x, hxD⟩ : {u : X // u ∈ D}) ∈ B₀ :=
          Finset.mem_filter.mpr ⟨hxC, huB⟩
        simp only [g₁, dif_pos hxD]
        rw [hgh ⟨x, hxD⟩, hg1 ⟨x, hxD⟩ hxB₀]
      · intro u huC' huNB
        rcases Finset.mem_image.mp huC' with ⟨⟨x, hxD⟩, hxC, rfl⟩
        have hxNB₀ : (⟨x, hxD⟩ : {u : X // u ∈ D}) ∉ B₀ := fun hmem =>
          huNB (Finset.mem_filter.mp hmem).2
        simp only [g₀, dif_pos hxD]
        rw [hgh ⟨x, hxD⟩, hg0 ⟨x, hxD⟩ hxC hxNB₀]
  rw [← hcard]
  exact le_iSup₂_of_le C' hshat' le_rfl

-- Induction on k showing rollout depends only on symbols actually appearing in the word.
lemma rolloutAux_eq_of_eq_on_alphabet {S α : Type*} {π₁ π₂ : S × α → S}
    {A : Finset α} (heq : ∀ s : S, ∀ σ ∈ A, π₁ (s, σ) = π₂ (s, σ))
    (s₀ : S) :
    ∀ (k : ℕ) (w : Fin k → α), (∀ t : Fin k, w t ∈ A) →
      rolloutAux π₁ s₀ k w = rolloutAux π₂ s₀ k w
  | 0, _, _ => rfl
  | k + 1, w, hw => by
    simp only [rolloutAux]
    have ih := rolloutAux_eq_of_eq_on_alphabet heq s₀ k (fun i => w i.castSucc)
      (fun i => hw i.castSucc)
    rw [ih]
    exact heq _ _ (hw (Fin.last k))

-- Lemma 1(3): |Pi^(T)(Z)| <= |Pi|_{X_Z}|.
lemma ncard_rolloutPatterns_le_ncard_restrict {S α : Type*} [Fintype S] [Nonempty S]
    (rules : Set (S × α → S)) {T n : ℕ} (Z : Fin n → S × (Fin T → α)) :
    (rolloutPatterns rules Z).ncard ≤ (restrictClass rules (effectiveDomain Z)).ncard := by
  classical
  let sDef : S := Classical.arbitrary S
  let D := effectiveDomain Z
  let extend : ({u : S × α // u ∈ D} → S) → (S × α → S) :=
    fun g p => if hp : p ∈ D then g ⟨p, hp⟩ else sDef
  let Φ : ({u : S × α // u ∈ D} → S) → (Fin n → S) :=
    fun g j => rollout (extend g) (Z j)
  have hsub : rolloutPatterns rules Z ⊆ Φ '' restrictClass rules D := by
    rintro v ⟨π, hπ, hv⟩
    refine ⟨fun u => π u.1, ⟨π, hπ, fun _ => rfl⟩, ?_⟩
    funext j
    rw [← hv j]
    unfold Φ rollout
    apply rolloutAux_eq_of_eq_on_alphabet (A := effectiveAlphabet Z)
    · intro s σ hσ
      have hmem : (s, σ) ∈ D := Finset.mem_product.mpr ⟨Finset.mem_univ s, hσ⟩
      simp only [extend, dif_pos hmem]
    · intro t
      exact mem_effectiveAlphabet Z j t
  have hfin : (restrictClass rules D).Finite := Set.toFinite _
  calc
    (rolloutPatterns rules Z).ncard
        ≤ (Φ '' restrictClass rules D).ncard := Set.ncard_le_ncard hsub (hfin.image Φ)
    _ ≤ (restrictClass rules D).ncard := Set.ncard_image_le hfin

-- ============================================================================
-- Section 5: Lemma 2 — Natarajan's Lemma and Elementary Binomial Bound
-- ============================================================================

def natarajanBound (N K d : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (d + 1), N.choose i * (K.choose 2) ^ i

lemma natarajanBound_zero_left (K d : ℕ) : natarajanBound 0 K d = 1 := by
  unfold natarajanBound
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    have h0 : Nat.choose 0 i = 0 := Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi)
    simp [h0]
  · intro h0
    exact False.elim (h0 (Finset.mem_range.mpr (Nat.succ_pos d)))

lemma natarajanBound_zero_right (N K : ℕ) : natarajanBound N K 0 = 1 := by
  simp [natarajanBound]

lemma natarajanBound_pascal (N K d : ℕ) :
    natarajanBound N K (d + 1) + K.choose 2 * natarajanBound N K d =
      natarajanBound (N + 1) K (d + 1) := by
  unfold natarajanBound
  rw [Finset.mul_sum]
  rw [Finset.sum_range_succ' (fun i => N.choose i * (K.choose 2) ^ i) (d + 1)]
  rw [Finset.sum_range_succ' (fun i => (N + 1).choose i * (K.choose 2) ^ i) (d + 1)]
  simp only [Nat.choose_zero_right, pow_zero, mul_one]
  have hsum :
      (∑ i ∈ Finset.range (d + 1), N.choose (i + 1) * (K.choose 2) ^ (i + 1)) +
        ∑ i ∈ Finset.range (d + 1), K.choose 2 * (N.choose i * (K.choose 2) ^ i) =
      ∑ i ∈ Finset.range (d + 1), (N + 1).choose (i + 1) * (K.choose 2) ^ (i + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.choose_succ_succ, pow_succ]
    ring
  linarith

lemma sub_one_le_choose_two (m : ℕ) : m - 1 ≤ m.choose 2 := by
  rw [Nat.choose_two_right]
  cases m with
  | zero => simp
  | succ k =>
    cases k with
    | zero => simp
    | succ r =>
      simp only [Nat.add_sub_cancel]
      exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by nlinarith)

-- Core induction for Natarajan's Lemma on Finset (X -> Y).
lemma natarajan_finset_card_le :
    ∀ (N : ℕ) {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      (F : Finset (X → Y)) (d : ℕ),
      Fintype.card X = N → ndim (F : Set (X → Y)) ≤ (d : ℕ∞) →
      F.card ≤ natarajanBound N (Fintype.card Y) d
  | 0, X, Y, _, _, _, _, F, d, hN, _ => by
    have hempty : IsEmpty X := Fintype.card_eq_zero_iff.mp hN
    have hsub : Subsingleton (X → Y) := inferInstance
    rw [natarajanBound_zero_left]
    calc
      F.card ≤ Fintype.card (X → Y) := Finset.card_le_univ F
      _ = 1 := Fintype.card_unique
  | N + 1, X, Y, _, _, _, _, F, 0, _, hd => by
    rw [natarajanBound_zero_right]
    have hsub : (F : Set (X → Y)).Subsingleton := subsingleton_of_ndim_eq_zero hd
    by_contra hgt
    push_neg at hgt
    obtain ⟨h₁, hh₁, h₂, hh₂, hne⟩ := Finset.one_lt_card.mp hgt
    exact hne (hsub hh₁ hh₂)
  | N + 1, X, Y, _, _, _, _, F, d + 1, hN, hd => by
    have hpos : 0 < Fintype.card X := by omega
    obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp hpos
    let X' := {x : X // x ≠ x₀}
    have hcardX' : Fintype.card X' = N := by
      have h1 : Fintype.card X' = Fintype.card X - 1 := by
        simp [X', Fintype.card_subtype_compl]
      omega
    let res : (X → Y) → (X' → Y) := fun h x => h x.1
    let F' : Finset (X' → Y) := F.image res
    -- ndim F' <= d + 1
    have hdF' : ndim (F' : Set (X' → Y)) ≤ ((d + 1 : ℕ) : ℕ∞) := by
      rw [ndim_le_iff]
      intro C hC
      rcases hC with ⟨f₀, f₁, hne, hshat⟩
      let C' : Finset X := C.image Subtype.val
      have hC'card : C'.card = C.card := Finset.card_image_of_injective C Subtype.val_injective
      have hshat' : NatarajanShatters (F : Set (X → Y)) C' := by
        have hFne : F.Nonempty := by
          obtain ⟨g, hg, _⟩ := hshat ∅ (Finset.empty_subset C)
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hg) with ⟨h, hh, _⟩
          exact ⟨h, hh⟩
        obtain ⟨h₀, _⟩ := hFne
        let g₀ : X → Y := fun x => if hx : x ≠ x₀ then f₀ ⟨x, hx⟩ else h₀ x
        let g₁ : X → Y := fun x => if hx : x ≠ x₀ then f₁ ⟨x, hx⟩ else h₀ x
        refine ⟨g₀, g₁, ?_, ?_⟩
        · intro u hu
          rcases Finset.mem_image.mp hu with ⟨⟨x, hx⟩, hxC, rfl⟩
          simp only [g₀, g₁, dif_pos hx]
          exact hne ⟨x, hx⟩ hxC
        · intro B hBC'
          let B₀ : Finset X' := C.filter fun u => u.1 ∈ B
          obtain ⟨g, hgF', hg1, hg0⟩ := hshat B₀ (Finset.filter_subset _ C)
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hgF') with ⟨h, hhF, rfl⟩
          refine ⟨h, Finset.mem_coe.mpr hhF, ?_, ?_⟩
          · intro u huB
            rcases Finset.mem_image.mp (hBC' huB) with ⟨⟨x, hx⟩, hxC, rfl⟩
            simp only [g₁, dif_pos hx]
            exact hg1 ⟨x, hx⟩ (Finset.mem_filter.mpr ⟨hxC, huB⟩)
          · intro u huC' huNB
            rcases Finset.mem_image.mp huC' with ⟨⟨x, hx⟩, hxC, rfl⟩
            simp only [g₀, dif_pos hx]
            exact hg0 ⟨x, hx⟩ hxC (fun hm => huNB (Finset.mem_filter.mp hm).2)
      rw [← hC'card]
      exact (ndim_le_iff.mp hd) C' hshat'
    have hF'bound : F'.card ≤ natarajanBound N (Fintype.card Y) (d + 1) :=
      natarajan_finset_card_le N F' (d + 1) hcardX' hdF'
    -- Fiber of extensions of h' at x_0.
    let fiber : (X' → Y) → Finset Y :=
      fun h' => (F.filter fun h => res h = h').image (fun h => h x₀)
    have hfiber_card : ∀ h' ∈ F',
        (F.filter fun h => res h = h').card = (fiber h').card := by
      intro h' _
      symm
      apply Finset.card_image_of_injOn
      intro h₁ hh₁ h₂ hh₂ heq
      have hr₁ : res h₁ = h' := (Finset.mem_filter.mp hh₁).2
      have hr₂ : res h₂ = h' := (Finset.mem_filter.mp hh₂).2
      funext x
      by_cases hx : x = x₀
      · rw [hx]; exact heq
      · have := congr_fun (hr₁.trans hr₂.symm) ⟨x, hx⟩
        exact this
    have hfiber_pos : ∀ h' ∈ F', 1 ≤ (fiber h').card := by
      intro h' hh'
      rcases Finset.mem_image.mp hh' with ⟨h, hhF, rfl⟩
      rw [← hfiber_card (res h) hh']
      exact Finset.card_pos.mpr ⟨h, Finset.mem_filter.mpr ⟨hhF, rfl⟩⟩
    -- Pair classes F_p for each 2-element subset p of Y.
    let pairsY : Finset (Finset Y) := (Finset.univ : Finset Y).powersetCard 2
    let Fpair : Finset Y → Finset (X' → Y) :=
      fun p => F'.filter fun h' => p ⊆ fiber h'
    have hFpair_bound : ∀ p ∈ pairsY,
        (Fpair p).card ≤ natarajanBound N (Fintype.card Y) d := by
      intro p hp
      have hp2 : p.card = 2 := (Finset.mem_powersetCard.mp hp).2
      rcases Finset.card_eq_two.mp hp2 with ⟨a, b, hab, rfl⟩
      apply natarajan_finset_card_le N (Fpair {a, b}) d hcardX'
      rw [ndim_le_iff]
      intro C hC
      rcases hC with ⟨f₀, f₁, hne, hshat⟩
      let C' : Finset X := insert x₀ (C.image Subtype.val)
      have hx₀_not_mem : x₀ ∉ C.image Subtype.val := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨⟨x, hx⟩, _, hxeq⟩
        exact hx hxeq
      have hC'card : C'.card = C.card + 1 := by
        rw [Finset.card_insert_of_notMem hx₀_not_mem,
            Finset.card_image_of_injective C Subtype.val_injective]
      have hshat' : NatarajanShatters (F : Set (X → Y)) C' := by
        let g₀ : X → Y := fun x => if hx : x ≠ x₀ then f₀ ⟨x, hx⟩ else a
        let g₁ : X → Y := fun x => if hx : x ≠ x₀ then f₁ ⟨x, hx⟩ else b
        refine ⟨g₀, g₁, ?_, ?_⟩
        · intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · simp only [g₀, g₁, ne_eq, not_true_eq_false, ↓reduceDIte]
            exact hab
          · rcases Finset.mem_image.mp hu' with ⟨⟨x, hx⟩, hxC, rfl⟩
            simp only [g₀, g₁, dif_pos hx]
            exact hne ⟨x, hx⟩ hxC
        · intro B hBC'
          let B₀ : Finset X' := C.filter fun u => u.1 ∈ B
          obtain ⟨h', hh'p, hh'1, hh'0⟩ := hshat B₀ (Finset.filter_subset _ C)
          have hsub_fib : ({a, b} : Finset Y) ⊆ fiber h' :=
            (Finset.mem_filter.mp (Finset.mem_coe.mp hh'p)).2
          have ha_mem : a ∈ fiber h' := hsub_fib (Finset.mem_insert_self a {b})
          have hb_mem : b ∈ fiber h' :=
            hsub_fib (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
          rcases Finset.mem_image.mp ha_mem with ⟨ha, hhaF, hha0⟩
          rcases Finset.mem_image.mp hb_mem with ⟨hb, hhbF, hhb0⟩
          have hha_mem : ha ∈ F := (Finset.mem_filter.mp hhaF).1
          have hha_res : res ha = h' := (Finset.mem_filter.mp hhaF).2
          have hhb_mem : hb ∈ F := (Finset.mem_filter.mp hhbF).1
          have hhb_res : res hb = h' := (Finset.mem_filter.mp hhbF).2
          by_cases hx₀B : x₀ ∈ B
          · refine ⟨hb, Finset.mem_coe.mpr hhb_mem, ?_, ?_⟩
            · intro u huB
              rcases Finset.mem_insert.mp (hBC' huB) with rfl | hu'
              · simp only [g₁, ne_eq, not_true_eq_false, ↓reduceDIte]
                exact hhb0
              · rcases Finset.mem_image.mp hu' with ⟨⟨x, hx⟩, hxC, rfl⟩
                simp only [g₁, dif_pos hx]
                have hval : hb x = h' ⟨x, hx⟩ := congr_fun hhb_res ⟨x, hx⟩
                rw [hval]
                exact hh'1 ⟨x, hx⟩ (Finset.mem_filter.mpr ⟨hxC, huB⟩)
            · intro u huC' huNB
              rcases Finset.mem_insert.mp huC' with rfl | hu'
              · exact False.elim (huNB hx₀B)
              · rcases Finset.mem_image.mp hu' with ⟨⟨x, hx⟩, hxC, rfl⟩
                simp only [g₀, dif_pos hx]
                have hval : hb x = h' ⟨x, hx⟩ := congr_fun hhb_res ⟨x, hx⟩
                rw [hval]
                exact hh'0 ⟨x, hx⟩ hxC (fun hm => huNB (Finset.mem_filter.mp hm).2)
          · refine ⟨ha, Finset.mem_coe.mpr hha_mem, ?_, ?_⟩
            · intro u huB
              rcases Finset.mem_insert.mp (hBC' huB) with rfl | hu'
              · exact False.elim (hx₀B huB)
              · rcases Finset.mem_image.mp hu' with ⟨⟨x, hx⟩, hxC, rfl⟩
                simp only [g₁, dif_pos hx]
                have hval : ha x = h' ⟨x, hx⟩ := congr_fun hha_res ⟨x, hx⟩
                rw [hval]
                exact hh'1 ⟨x, hx⟩ (Finset.mem_filter.mpr ⟨hxC, huB⟩)
            · intro u huC' huNB
              rcases Finset.mem_insert.mp huC' with rfl | hu'
              · simp only [g₀, ne_eq, not_true_eq_false, ↓reduceDIte]
                exact hha0
              · rcases Finset.mem_image.mp hu' with ⟨⟨x, hx⟩, hxC, rfl⟩
                simp only [g₀, dif_pos hx]
                have hval : ha x = h' ⟨x, hx⟩ := congr_fun hha_res ⟨x, hx⟩
                rw [hval]
                exact hh'0 ⟨x, hx⟩ hxC (fun hm => huNB (Finset.mem_filter.mp hm).2)
      have hle : C'.card ≤ d + 1 := (ndim_le_iff.mp hd) C' hshat'
      omega
    -- Double counting: |F| = sum_{h' in F'} |fiber h'| <= |F'| + sum_{p in pairsY} |Fpair p|.
    have hF_eq : F.card = ∑ h' ∈ F', (fiber h').card := by
      have hpart : F.card = ∑ h' ∈ F', (F.filter fun h => res h = h').card := by
        rw [Finset.card_eq_sum_card_image res F]
      rw [hpart]
      exact Finset.sum_congr rfl fun h' hh' => hfiber_card h' hh'
    have hsum_step :
        ∑ h' ∈ F', (fiber h').card ≤
          F'.card + ∑ h' ∈ F', ((fiber h').card).choose 2 := by
      calc
        ∑ h' ∈ F', (fiber h').card
            = ∑ h' ∈ F', (1 + ((fiber h').card - 1)) := by
              refine Finset.sum_congr rfl fun h' hh' => ?_
              have hp := hfiber_pos h' hh'
              omega
        _ = F'.card + ∑ h' ∈ F', ((fiber h').card - 1) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ F'.card + ∑ h' ∈ F', ((fiber h').card).choose 2 := by
              exact Nat.add_le_add_left
                (Finset.sum_le_sum fun h' _ => sub_one_le_choose_two (fiber h').card) _
    have hdouble :
        ∑ h' ∈ F', ((fiber h').card).choose 2 = ∑ p ∈ pairsY, (Fpair p).card := by
      have hlhs : ∀ h' ∈ F',
          ((fiber h').card).choose 2 =
            ∑ p ∈ pairsY, if p ⊆ fiber h' then 1 else 0 := by
        intro h' _
        rw [← Finset.card_powersetCard 2 (fiber h')]
        have hfilt : pairsY.filter (fun p => p ⊆ fiber h') = (fiber h').powersetCard 2 := by
          ext p
          simp [pairsY, Finset.mem_powersetCard, and_comm]
        rw [← hfilt, Finset.card_filter]
      rw [Finset.sum_congr rfl hlhs, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.card_filter]
    have hpairs_bound :
        ∑ p ∈ pairsY, (Fpair p).card ≤
          (Fintype.card Y).choose 2 * natarajanBound N (Fintype.card Y) d := by
      calc
        ∑ p ∈ pairsY, (Fpair p).card
            ≤ ∑ _p ∈ pairsY, natarajanBound N (Fintype.card Y) d :=
              Finset.sum_le_sum hFpair_bound
        _ = pairsY.card * natarajanBound N (Fintype.card Y) d := by
              rw [Finset.sum_const, smul_eq_mul]
        _ = (Fintype.card Y).choose 2 * natarajanBound N (Fintype.card Y) d := by
              simp [pairsY, Finset.card_powersetCard]
    calc
      F.card = ∑ h' ∈ F', (fiber h').card := hF_eq
      _ ≤ F'.card + ∑ p ∈ pairsY, (Fpair p).card := by rw [← hdouble]; exact hsum_step
      _ ≤ natarajanBound N (Fintype.card Y) (d + 1) +
            (Fintype.card Y).choose 2 * natarajanBound N (Fintype.card Y) d :=
          Nat.add_le_add hF'bound hpairs_bound
      _ = natarajanBound (N + 1) (Fintype.card Y) (d + 1) :=
          natarajanBound_pascal N (Fintype.card Y) d

-- Lemma 2 (Set.ncard version for any finite X, Y).
lemma natarajan_ncard_le {X Y : Type*} [Fintype X] [Fintype Y]
    (F : Set (X → Y)) (d : ℕ) (hd : ndim F ≤ (d : ℕ∞)) :
    F.ncard ≤ natarajanBound (Fintype.card X) (Fintype.card Y) d := by
  classical
  have hfin : F.Finite := Set.toFinite F
  rw [Set.ncard_eq_toFinset_card F hfin]
  apply natarajan_finset_card_le (Fintype.card X) hfin.toFinset d rfl
  simpa [Set.Finite.coe_toFinset] using hd

-- Elementary binomial upper bound: B(N, K, d) <= (1 + N * C(K, 2))^d.
lemma choose_le_pow (N i : ℕ) : N.choose i ≤ N ^ i := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  exact le_trans (Nat.div_le_self _ _) (Nat.descFactorial_le_pow N i)

lemma natarajanBound_le_pow (N K d : ℕ) :
    natarajanBound N K d ≤ (1 + N * K.choose 2) ^ d := by
  unfold natarajanBound
  have hbinom : (1 + N * K.choose 2) ^ d =
      ∑ i ∈ Finset.range (d + 1), d.choose i * (N * K.choose 2) ^ i := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  rw [hbinom]
  refine Finset.sum_le_sum fun i hi => ?_
  have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 : N.choose i ≤ N ^ i := choose_le_pow N i
  have h2 : 1 ≤ d.choose i := Nat.choose_pos hid
  rw [mul_pow]
  calc
    N.choose i * (K.choose 2) ^ i
        ≤ N ^ i * (K.choose 2) ^ i := Nat.mul_le_mul_right _ h1
    _ = 1 * (N ^ i * (K.choose 2) ^ i) := (one_mul _).symm
    _ ≤ d.choose i * (N ^ i * (K.choose 2) ^ i) := Nat.mul_le_mul_right _ h2

lemma natarajanBound_mono_left {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (K d : ℕ) :
    natarajanBound N₁ K d ≤ natarajanBound N₂ K d := by
  unfold natarajanBound
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (Nat.choose_le_choose i hN)

-- ============================================================================
-- Section 6: Elementary Real Bounds on e and ln 2
-- ============================================================================

lemma exp_one_gt_two_point_five : (2.5 : ℝ) < Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num) 4
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma exp_one_lt_two_point_eight : Real.exp 1 < (2.8 : ℝ) := by
  have h := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 4) (by norm_num)
  simp [Finset.sum_range_succ, Nat.factorial] at h
  have h2 := (abs_le.mp h).2
  linarith

lemma two_div_three_lt_log_two : (2 : ℝ) / 3 < Real.log 2 := by
  have he : Real.exp 1 < 2.8 := exp_one_lt_two_point_eight
  have he2 : Real.exp 2 < 8 := by
    have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    rw [h1]
    have hp : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith
  have hlog : (2 : ℝ) < Real.log 8 := by
    have hlt := Real.log_lt_log (Real.exp_pos 2) he2
    simpa [Real.log_exp] using hlt
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    have hpow : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [hpow, Real.log_pow]
    norm_num
  linarith

lemma log_two_lt_one : Real.log 2 < 1 := by
  have he : (2 : ℝ) < Real.exp 1 := by linarith [exp_one_gt_two_point_five]
  have hlt := Real.log_lt_log (by norm_num) he
  simpa [Real.log_exp] using hlt

lemma log_six_lt_two : Real.log 6 < 2 := by
  have he : (2.5 : ℝ) < Real.exp 1 := exp_one_gt_two_point_five
  have he2 : (6 : ℝ) < Real.exp 2 := by
    have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    rw [h1]
    nlinarith
  have hlt := Real.log_lt_log (by norm_num) he2
  simpa [Real.log_exp] using hlt

lemma eight_div_exp_log_two_lt_six : (8 : ℝ) / (Real.exp 1 * Real.log 2) < 6 := by
  have he : (2.5 : ℝ) < Real.exp 1 := exp_one_gt_two_point_five
  have hl : (2 : ℝ) / 3 < Real.log 2 := two_div_three_lt_log_two
  have hpos : 0 < Real.exp 1 * Real.log 2 := by positivity
  rw [div_lt_iff₀ hpos]
  nlinarith

-- ============================================================================
-- Section 7: Corollary 3 — Growth Function and Natarajan Dimension of Pi^(T)
-- ============================================================================

lemma choose_two_cast_le (K : ℕ) : ((K.choose 2 : ℕ) : ℝ) ≤ (K : ℝ) ^ 2 / 2 := by
  rw [Nat.choose_two_right]
  have h2 : (2 : ℕ) ∣ K * (K - 1) := Nat.even_mul_pred_self K |>.two_dvd
  rw [Nat.cast_div h2 (by norm_num)]
  cases K with
  | zero => simp
  | succ r =>
    simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    nlinarith

-- Corollary 3(1): Growth function bound of Pi^(T).
lemma ncard_rolloutPatterns_le_half_pow {S α : Type*} [Fintype S]
    (rules : Set (S × α → S)) {d T n : ℕ}
    (hS : 2 ≤ Fintype.card S) (hd : ndim rules ≤ (d : ℕ∞))
    (Z : Fin n → S × (Fin T → α)) :
    ((rolloutPatterns rules Z).ncard : ℝ) ≤
      (1 + ((n : ℝ) * (T : ℝ) * (Fintype.card S : ℝ) ^ 3) / 2) ^ d := by
  haveI : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  let D := effectiveDomain Z
  have h1 : (rolloutPatterns rules Z).ncard ≤ (restrictClass rules D).ncard :=
    ncard_rolloutPatterns_le_ncard_restrict rules Z
  have hdD : ndim (restrictClass rules D) ≤ (d : ℕ∞) :=
    le_trans (ndim_restrictClass_le rules D) hd
  have h2 : (restrictClass rules D).ncard ≤
      natarajanBound (Fintype.card {u : S × α // u ∈ D}) (Fintype.card S) d :=
    natarajan_ncard_le (restrictClass rules D) d hdD
  have hcardD : Fintype.card {u : S × α // u ∈ D} = D.card := Fintype.card_coe D
  have h3 : natarajanBound D.card (Fintype.card S) d ≤
      (1 + D.card * (Fintype.card S).choose 2) ^ d :=
    natarajanBound_le_pow D.card (Fintype.card S) d
  have hnat : (rolloutPatterns rules Z).ncard ≤
      (1 + D.card * (Fintype.card S).choose 2) ^ d := by
    rw [hcardD] at h2
    exact le_trans h1 (le_trans h2 h3)
  have hDle : (D.card : ℝ) ≤ (n : ℝ) * (T : ℝ) * (Fintype.card S : ℝ) := by
    exact_mod_cast card_effectiveDomain_le Z
  have hK : (((Fintype.card S).choose 2 : ℕ) : ℝ) ≤ (Fintype.card S : ℝ) ^ 2 / 2 :=
    choose_two_cast_le (Fintype.card S)
  have hbase : (1 : ℝ) + (D.card : ℝ) * (((Fintype.card S).choose 2 : ℕ) : ℝ) ≤
      1 + ((n : ℝ) * (T : ℝ) * (Fintype.card S : ℝ) ^ 3) / 2 := by
    have hD0 : (0 : ℝ) ≤ D.card := Nat.cast_nonneg _
    have hK0 : (0 : ℝ) ≤ ((Fintype.card S).choose 2 : ℕ) := Nat.cast_nonneg _
    have hmul : (D.card : ℝ) * (((Fintype.card S).choose 2 : ℕ) : ℝ) ≤
        ((n : ℝ) * (T : ℝ) * (Fintype.card S : ℝ)) * ((Fintype.card S : ℝ) ^ 2 / 2) :=
      mul_le_mul hDle hK hK0 (by positivity)
    linarith
  have hbase_nn : (0 : ℝ) ≤ 1 + (D.card : ℝ) * (((Fintype.card S).choose 2 : ℕ) : ℝ) := by
    positivity
  have hcast : ((rolloutPatterns rules Z).ncard : ℝ) ≤
      (1 + (D.card : ℝ) * (((Fintype.card S).choose 2 : ℕ) : ℝ)) ^ d := by
    exact_mod_cast hnat
  exact le_trans hcast (pow_le_pow_left₀ hbase_nn hbase d)

lemma ncard_rolloutPatterns_le_pow {S α : Type*} [Fintype S]
    (rules : Set (S × α → S)) {d T n : ℕ}
    (hS : 2 ≤ Fintype.card S) (hT : 1 ≤ T) (hn : 1 ≤ n)
    (hd : ndim rules ≤ (d : ℕ∞)) (Z : Fin n → S × (Fin T → α)) :
    (rolloutPatterns rules Z).ncard ≤ (n * T * Fintype.card S ^ 3) ^ d := by
  have hreal := ncard_rolloutPatterns_le_half_pow rules hS hd Z
  have hS2 : (2 : ℝ) ≤ Fintype.card S := by exact_mod_cast hS
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hprod : (8 : ℝ) ≤ (n : ℝ) * (T : ℝ) * (Fintype.card S : ℝ) ^ 3 := by
    have hcube : (8 : ℝ) ≤ (Fintype.card S : ℝ) ^ 3 := by
      calc
        (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ (Fintype.card S : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hS2 3
    have hnt : (1 : ℝ) ≤ (n : ℝ) * (T : ℝ) := by nlinarith
    nlinarith
  have hstep : 1 + ((n : ℝ) * (T : ℝ) * (Fintype.card S : ℝ) ^ 3) / 2 ≤
      (n : ℝ) * (T : ℝ) * (Fintype.card S : ℝ) ^ 3 := by linarith
  have hnn : (0 : ℝ) ≤ 1 + ((n : ℝ) * (T : ℝ) * (Fintype.card S : ℝ) ^ 3) / 2 := by positivity
  have hreal2 : ((rolloutPatterns rules Z).ncard : ℝ) ≤
      ((n : ℝ) * (T : ℝ) * (Fintype.card S : ℝ) ^ 3) ^ d :=
    le_trans hreal (pow_le_pow_left₀ hnn hstep d)
  exact_mod_cast hreal2

-- Corollary 3(2): Natarajan dimension upper bound for Pi^(T).
lemma card_shattered_rolloutClass_le {S α : Type*} [Fintype S]
    (rules : Set (S × α → S)) {d T : ℕ}
    (hS : 2 ≤ Fintype.card S) (hd1 : 1 ≤ d) (hT : 1 ≤ T)
    (hd : ndim rules ≤ (d : ℕ∞))
    (C : Finset (S × (Fin T → α))) (hC : NatarajanShatters (rolloutClass rules T) C) :
    (C.card : ℝ) ≤ 2 * (d : ℝ) * Real.logb 2 (3 * (d : ℝ) * (T : ℝ) * (Fintype.card S : ℝ) ^ 3) := by
  classical
  have hS_pos : (2 : ℝ) ≤ Fintype.card S := by exact_mod_cast hS
  have hd_pos : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hT_pos : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hlog2_pos : 0 < Real.log 2 := by linarith [two_div_three_lt_log_two]
  by_cases hk0 : C.card = 0
  · rw [hk0, Nat.cast_zero]
    have harg : (1 : ℝ) ≤ 3 * (d : ℝ) * (T : ℝ) * (Fintype.card S : ℝ) ^ 3 := by
      have hcube : (8 : ℝ) ≤ (Fintype.card S : ℝ) ^ 3 := by
        calc
          (8 : ℝ) = 2 ^ 3 := by norm_num
          _ ≤ (Fintype.card S : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hS_pos 3
      have hdt : (1 : ℝ) ≤ (d : ℝ) * (T : ℝ) := by nlinarith
      nlinarith
    have hlb : 0 ≤ Real.logb 2 (3 * (d : ℝ) * (T : ℝ) * (Fintype.card S : ℝ) ^ 3) :=
      Real.logb_nonneg (by norm_num) harg
    positivity
  · have hk_pos : 1 ≤ C.card := Nat.pos_of_ne_zero hk0
    let k := C.card
    let e : Fin k ≃ {x // x ∈ C} := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
    let Z : Fin k → S × (Fin T → α) := fun j => (e j).1
    rcases hC with ⟨f₀, f₁, hne, hshat⟩
    -- Map each subset B of Fin k to a distinct pattern in rolloutPatterns rules Z.
    let pat : Finset (Fin k) → (Fin k → S) :=
      fun B j => if j ∈ B then f₁ (Z j) else f₀ (Z j)
    have hpat_mem : ∀ B : Finset (Fin k), pat B ∈ rolloutPatterns rules Z := by
      intro B
      let B' : Finset (S × (Fin T → α)) := B.image Z
      have hB'C : B' ⊆ C := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
        exact (e j).2
      obtain ⟨h, ⟨π, hπ, rfl⟩, hh1, hh0⟩ := hshat B' hB'C
      refine ⟨π, hπ, fun j => ?_⟩
      simp only [pat]
      by_cases hj : j ∈ B
      · simp only [if_pos hj]
        exact hh1 (Z j) (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
      · simp only [if_neg hj]
        have hZjNB' : Z j ∉ B' := by
          intro hm
          rcases Finset.mem_image.mp hm with ⟨j', hj', heq⟩
          have hjj' : j' = j := e.injective (Subtype.ext heq)
          exact hj (hjj' ▸ hj')
        exact hh0 (Z j) (e j).2 hZjNB'
    have hpat_inj : Function.Injective pat := by
      intro B₁ B₂ heq
      ext j
      have hj := congr_fun heq j
      simp only [pat] at hj
      have hne_j : f₀ (Z j) ≠ f₁ (Z j) := hne (Z j) (e j).2
      by_cases h1 : j ∈ B₁ <;> by_cases h2 : j ∈ B₂
      · simp [h1, h2]
      · simp [h1, h2] at hj; exact False.elim (hne_j hj.symm)
      · simp [h1, h2] at hj; exact False.elim (hne_j hj)
      · simp [h1, h2]
    have hpow_le : 2 ^ k ≤ (rolloutPatterns rules Z).ncard := by
      have hsub : Set.range pat ⊆ rolloutPatterns rules Z := by
        rintro _ ⟨B, rfl⟩; exact hpat_mem B
      have hfin : (rolloutPatterns rules Z).Finite := Set.toFinite _
      have h1 : (Set.range pat).ncard = Fintype.card (Finset (Fin k)) := by
        rw [Set.ncard_range_of_injective hpat_inj, Nat.card_eq_fintype_card]
      calc
        2 ^ k = Fintype.card (Finset (Fin k)) := by rw [Fintype.card_finset, Fintype.card_fin]
        _ = (Set.range pat).ncard := h1.symm
        _ ≤ (rolloutPatterns rules Z).ncard := Set.ncard_le_ncard hsub hfin
    have hupper : (rolloutPatterns rules Z).ncard ≤ (k * T * Fintype.card S ^ 3) ^ d :=
      ncard_rolloutPatterns_le_pow rules hS hT hk_pos hd Z
    have hineq : ((2 : ℝ) ^ k) ≤ ((k : ℝ) * (T : ℝ) * (Fintype.card S : ℝ) ^ 3) ^ d := by
      exact_mod_cast le_trans hpow_le hupper
    have hkR_pos : (0 : ℝ) < k := by exact_mod_cast hk_pos
    have hTS_pos : (0 : ℝ) < (T : ℝ) * (Fintype.card S : ℝ) ^ 3 := by positivity
    have hlog_ineq : (k : ℝ) * Real.log 2 ≤
        (d : ℝ) * (Real.log k + Real.log ((T : ℝ) * (Fintype.card S : ℝ) ^ 3)) := by
      have h1 := Real.log_le_log (by positivity) hineq
      rw [Real.log_pow, Real.log_pow, mul_assoc,
          Real.log_mul (ne_of_gt hkR_pos) (ne_of_gt hTS_pos)] at h1
      exact h1
    -- Apply ln u <= u - 1 to u = (k * ln 2) / (2 * d).
    let u : ℝ := (k : ℝ) * Real.log 2 / (2 * (d : ℝ))
    have hu_pos : 0 < u := by positivity
    have hlogu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
    have hlogk : Real.log k = Real.log u + Real.log (2 * (d : ℝ) / Real.log 2) := by
      have hmul : (k : ℝ) = u * (2 * (d : ℝ) / Real.log 2) := by
        simp only [u]
        field_simp
      rw [hmul, Real.log_mul (ne_of_gt hu_pos) (by positivity)]
    have hratio : 2 * (d : ℝ) / Real.log 2 < 3 * (d : ℝ) := by
      have hl : (2 : ℝ) / 3 < Real.log 2 := two_div_three_lt_log_two
      rw [div_lt_iff₀ hlog2_pos]
      nlinarith
    have hlog_ratio : Real.log (2 * (d : ℝ) / Real.log 2) < Real.log (3 * (d : ℝ)) :=
      Real.log_lt_log (by positivity) hratio
    have hlogk_lt : Real.log k < (k : ℝ) * Real.log 2 / (2 * (d : ℝ)) + Real.log (3 * (d : ℝ)) := by
      rw [hlogk]
      linarith
    have hd_mul : (d : ℝ) * Real.log k <
        (k : ℝ) * Real.log 2 / 2 + (d : ℝ) * Real.log (3 * (d : ℝ)) := by
      have h1 := mul_lt_mul_of_pos_left hlogk_lt (by positivity : (0 : ℝ) < d)
      have h2 : (d : ℝ) * ((k : ℝ) * Real.log 2 / (2 * (d : ℝ)) + Real.log (3 * (d : ℝ))) =
          (k : ℝ) * Real.log 2 / 2 + (d : ℝ) * Real.log (3 * (d : ℝ)) := by
        field_simp
      linarith
    have hcomb : (k : ℝ) * Real.log 2 / 2 ≤
        (d : ℝ) * Real.log (3 * (d : ℝ) * (T : ℝ) * (Fintype.card S : ℝ) ^ 3) := by
      have hlog_prod : Real.log (3 * (d : ℝ)) + Real.log ((T : ℝ) * (Fintype.card S : ℝ) ^ 3) =
          Real.log (3 * (d : ℝ) * (T : ℝ) * (Fintype.card S : ℝ) ^ 3) := by
        rw [← Real.log_mul (by positivity) (ne_of_gt hTS_pos)]
        ring_nf
      nlinarith
    rw [Real.logb, mul_div_assoc', le_div_iff₀ hlog2_pos]
    linarith

lemma ndim_rolloutClass_le {S α : Type*} [Fintype S]
    (rules : Set (S × α → S)) {d T : ℕ}
    (hS : 2 ≤ Fintype.card S) (hd1 : 1 ≤ d) (hT : 1 ≤ T)
    (hd : ndim rules ≤ (d : ℕ∞)) :
    ndim (rolloutClass rules T) ≤
      (Nat.floor (2 * (d : ℝ) * Real.logb 2 (3 * (d : ℝ) * (T : ℝ) * (Fintype.card S : ℝ) ^ 3)) : ℕ∞) := by
  rw [ndim_le_iff]
  intro C hC
  exact Nat.le_floor (card_shattered_rolloutClass_le rules hS hd1 hT hd C hC)

-- ============================================================================
-- Section 8: Lemma 5 — Explicit Sample/Query Count and Uniform Polynomial Bound
-- ============================================================================

lemma sampleCount_eq_ceil {d cardS T : ℕ} {ε δ : ℝ}
    (hd : 1 ≤ d) (hS : 2 ≤ cardS) :
    sampleCount d cardS T ε δ =
      Nat.ceil ((6 / ε) *
        ((d : ℝ) * Real.log (6 * (d : ℝ) * (T : ℝ) * ((cardS : ℝ) ^ 3) / ε) +
          Real.log (2 / δ))) := by
  unfold sampleCount
  have hcond : ¬ (cardS ≤ 1 ∨ d = 0) := by omega
  simp [hcond]

-- Lemma 5(1): m >= 8 / eps (and m >= 1).
lemma sampleCount_ge_eight_div_eps {d cardS T : ℕ} {ε δ : ℝ}
    (hd : 1 ≤ d) (hS : 2 ≤ cardS) (hT : 1 ≤ T)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    8 / ε ≤ (sampleCount d cardS T ε δ : ℝ) := by
  rw [sampleCount_eq_ceil hd hS]
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hSR : (2 : ℝ) ≤ cardS := by exact_mod_cast hS
  have hTR : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have he : Real.exp 1 < 2.8 := exp_one_lt_two_point_eight
  have he3 : Real.exp 3 < 48 := by
    have h1 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    rw [h1]
    have hp : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith [mul_lt_mul_of_pos_left he hp]
  have harg : (48 : ℝ) < 6 * (d : ℝ) * (T : ℝ) * ((cardS : ℝ) ^ 3) / ε := by
    rw [lt_div_iff₀ hε0]
    have hcube : (8 : ℝ) ≤ (cardS : ℝ) ^ 3 := by
      calc
        (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ (cardS : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hSR 3
    have hdt : (1 : ℝ) ≤ (d : ℝ) * (T : ℝ) := by nlinarith
    nlinarith
  have hlog1 : (3 : ℝ) < Real.log (6 * (d : ℝ) * (T : ℝ) * ((cardS : ℝ) ^ 3) / ε) := by
    have hlt := Real.log_lt_log (Real.exp_pos 3) (lt_trans he3 harg)
    simpa [Real.log_exp] using hlt
  have hlog2 : (0 : ℝ) < Real.log (2 / δ) := by
    apply Real.log_pos
    rw [one_lt_div hδ0]
    linarith
  have hinside : (3 : ℝ) <
      (d : ℝ) * Real.log (6 * (d : ℝ) * (T : ℝ) * ((cardS : ℝ) ^ 3) / ε) + Real.log (2 / δ) := by
    nlinarith
  have hceil : (6 / ε) *
      ((d : ℝ) * Real.log (6 * (d : ℝ) * (T : ℝ) * ((cardS : ℝ) ^ 3) / ε) + Real.log (2 / δ)) ≤
      (Nat.ceil ((6 / ε) *
        ((d : ℝ) * Real.log (6 * (d : ℝ) * (T : ℝ) * ((cardS : ℝ) ^ 3) / ε) +
          Real.log (2 / δ))) : ℝ) :=
    Nat.le_ceil _
  have hlow : 8 / ε < (6 / ε) *
      ((d : ℝ) * Real.log (6 * (d : ℝ) * (T : ℝ) * ((cardS : ℝ) ^ 3) / ε) + Real.log (2 / δ)) := by
    have h6 : 0 < 6 / ε := by positivity
    have : 8 / ε < (6 / ε) * 3 := by
      have : 8 / ε = (8 : ℝ) * ε⁻¹ := by ring
      have : (6 / ε) * 3 = (18 : ℝ) * ε⁻¹ := by ring
      nlinarith [inv_pos.mpr hε0]
    nlinarith
  linarith

lemma sampleCount_pos {d cardS T : ℕ} {ε δ : ℝ}
    (hd : 1 ≤ d) (hS : 2 ≤ cardS) (hT : 1 ≤ T)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 ≤ sampleCount d cardS T ε δ := by
  have h := sampleCount_ge_eight_div_eps hd hS hT hε0 hε1 hδ0 hδ1
  have h1 : (1 : ℝ) < 8 / ε := by
    rw [lt_div_iff₀ hε0]; linarith
  have hgt : (1 : ℝ) < (sampleCount d cardS T ε δ : ℝ) := lt_of_lt_of_le h1 h
  have : 1 < sampleCount d cardS T ε δ := by exact_mod_cast hgt
  omega

-- Lemma 5(2): 2 * (2 * m * T * |S|^3)^d * 2^(-eps * m / 2) < delta.
lemma symmetrization_rhs_lt_delta {d cardS T : ℕ} {ε δ : ℝ}
    (hd : 1 ≤ d) (hS : 2 ≤ cardS) (hT : 1 ≤ T)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let m := sampleCount d cardS T ε δ
    2 * ((2 * (m : ℝ) * (T : ℝ) * (cardS : ℝ) ^ 3) ^ d) *
      (2 : ℝ) ^ (-(ε * (m : ℝ) / 2)) < δ := by
  intro m
  have hm_pos : 1 ≤ m := sampleCount_pos hd hS hT hε0 hε1 hδ0 hδ1
  have hmR_pos : (0 : ℝ) < m := by exact_mod_cast hm_pos
  have hdR_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hSR_pos : (0 : ℝ) < cardS := by exact_mod_cast (show 0 < cardS by omega)
  have hTR_pos : (0 : ℝ) < T := by exact_mod_cast hT
  have hlog2_pos : 0 < Real.log 2 := by linarith [two_div_three_lt_log_two]
  have hm_ceil : (6 / ε) *
      ((d : ℝ) * Real.log (6 * (d : ℝ) * (T : ℝ) * ((cardS : ℝ) ^ 3) / ε) +
        Real.log (2 / δ)) ≤ (m : ℝ) := by
    change _ ≤ (sampleCount d cardS T ε δ : ℝ)
    rw [sampleCount_eq_ceil hd hS]
    exact Nat.le_ceil _
  -- Apply ln u <= u - 1 to u = (ln 2) * eps * m / (4 * d).
  let u : ℝ := Real.log 2 * ε * (m : ℝ) / (4 * (d : ℝ))
  have hu_pos : 0 < u := by positivity
  have hlogu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
  have hlogm : Real.log (m : ℝ) = Real.log u + Real.log (4 * (d : ℝ) / (Real.log 2 * ε)) := by
    have hmul : (m : ℝ) = u * (4 * (d : ℝ) / (Real.log 2 * ε)) := by
      simp only [u]; field_simp
    rw [hmul, Real.log_mul (ne_of_gt hu_pos) (by positivity)]
  have hlog_combined : Real.log (2 * (m : ℝ) * (T : ℝ) * (cardS : ℝ) ^ 3) ≤
      Real.log 2 * ε * (m : ℝ) / (4 * (d : ℝ)) +
        Real.log (8 * (d : ℝ) * (T : ℝ) * (cardS : ℝ) ^ 3 / (Real.exp 1 * Real.log 2 * ε)) := by
    have h1 : Real.log (2 * (m : ℝ) * (T : ℝ) * (cardS : ℝ) ^ 3) =
        Real.log (m : ℝ) + Real.log (2 * (T : ℝ) * (cardS : ℝ) ^ 3) := by
      have heq : 2 * (m : ℝ) * (T : ℝ) * (cardS : ℝ) ^ 3 =
          (m : ℝ) * (2 * (T : ℝ) * (cardS : ℝ) ^ 3) := by ring
      rw [heq, Real.log_mul (ne_of_gt hmR_pos) (by positivity)]
    have h2 : Real.log (4 * (d : ℝ) / (Real.log 2 * ε)) +
        Real.log (2 * (T : ℝ) * (cardS : ℝ) ^ 3) - 1 =
        Real.log (8 * (d : ℝ) * (T : ℝ) * (cardS : ℝ) ^ 3 / (Real.exp 1 * Real.log 2 * ε)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      rw [show (1 : ℝ) = Real.log (Real.exp 1) from (Real.log_exp 1).symm]
      rw [← Real.log_div (by positivity) (ne_of_gt (Real.exp_pos 1))]
      congr 1
      rw [Real.log_exp]
      field_simp
      ring
    rw [h1, hlogm]
    simp only [u] at hlogu
    linarith
  have hconst_lt :
      8 * (d : ℝ) * (T : ℝ) * (cardS : ℝ) ^ 3 / (Real.exp 1 * Real.log 2 * ε) <
        6 * (d : ℝ) * (T : ℝ) * (cardS : ℝ) ^ 3 / ε := by
    have h86 := eight_div_exp_log_two_lt_six
    have hfac : 0 < (d : ℝ) * (T : ℝ) * (cardS : ℝ) ^ 3 / ε := by positivity
    have hmul := mul_lt_mul_of_pos_right h86 hfac
    have hl : 8 / (Real.exp 1 * Real.log 2) * ((d : ℝ) * (T : ℝ) * (cardS : ℝ) ^ 3 / ε) =
        8 * (d : ℝ) * (T : ℝ) * (cardS : ℝ) ^ 3 / (Real.exp 1 * Real.log 2 * ε) := by
      field_simp
    have hr : 6 * ((d : ℝ) * (T : ℝ) * (cardS : ℝ) ^ 3 / ε) =
        6 * (d : ℝ) * (T : ℝ) * (cardS : ℝ) ^ 3 / ε := by ring
    linarith
  have hlog_const_lt :
      Real.log (8 * (d : ℝ) * (T : ℝ) * (cardS : ℝ) ^ 3 / (Real.exp 1 * Real.log 2 * ε)) <
        Real.log (6 * (d : ℝ) * (T : ℝ) * (cardS : ℝ) ^ 3 / ε) :=
    Real.log_lt_log (by positivity) hconst_lt
  have hstep1 :
      Real.log (2 / δ) + (d : ℝ) * Real.log (2 * (m : ℝ) * (T : ℝ) * (cardS : ℝ) ^ 3) <
        Real.log 2 * (ε * (m : ℝ) / 4) +
          Real.log (2 / δ) +
          (d : ℝ) * Real.log (6 * (d : ℝ) * (T : ℝ) * (cardS : ℝ) ^ 3 / ε) := by
    have hmul := mul_lt_mul_of_pos_left (lt_of_le_of_lt hlog_combined
      (add_lt_add_left hlog_const_lt _)) hdR_pos
    have heq : (d : ℝ) * (Real.log 2 * ε * (m : ℝ) / (4 * (d : ℝ)) +
        Real.log (6 * (d : ℝ) * (T : ℝ) * (cardS : ℝ) ^ 3 / ε)) =
        Real.log 2 * (ε * (m : ℝ) / 4) +
          (d : ℝ) * Real.log (6 * (d : ℝ) * (T : ℝ) * (cardS : ℝ) ^ 3 / ε) := by
      field_simp
    linarith
  have hstep2 :
      Real.log (2 / δ) + (d : ℝ) * Real.log (6 * (d : ℝ) * (T : ℝ) * (cardS : ℝ) ^ 3 / ε) ≤
        ε * (m : ℝ) / 6 := by
    have h1 := mul_le_mul_of_nonneg_left hm_ceil (le_of_lt hε0)
    have h2 : ε * ((6 / ε) *
        ((d : ℝ) * Real.log (6 * (d : ℝ) * (T : ℝ) * ((cardS : ℝ) ^ 3) / ε) +
          Real.log (2 / δ))) =
        6 * ((d : ℝ) * Real.log (6 * (d : ℝ) * (T : ℝ) * ((cardS : ℝ) ^ 3) / ε) +
          Real.log (2 / δ)) := by
      field_simp
    linarith
  have hstep3 : ε * (m : ℝ) / 6 < Real.log 2 * (ε * (m : ℝ) / 4) := by
    have hl : (2 : ℝ) / 3 < Real.log 2 := two_div_three_lt_log_two
    have hem : 0 < ε * (m : ℝ) := by positivity
    nlinarith
  have hlog_total :
      Real.log (2 / δ) + (d : ℝ) * Real.log (2 * (m : ℝ) * (T : ℝ) * (cardS : ℝ) ^ 3) <
        Real.log 2 * (ε * (m : ℝ) / 2) := by
    linarith
  have hexp_lt := Real.exp_lt_exp.mpr hlog_total
  have hlhs_eq :
      Real.exp (Real.log (2 / δ) + (d : ℝ) * Real.log (2 * (m : ℝ) * (T : ℝ) * (cardS : ℝ) ^ 3)) =
        (2 / δ) * ((2 * (m : ℝ) * (T : ℝ) * (cardS : ℝ) ^ 3) ^ d) := by
    rw [Real.exp_add, Real.exp_log (by positivity), ← Real.log_pow,
        Real.exp_log (by positivity)]
  have hrhs_eq : Real.exp (Real.log 2 * (ε * (m : ℝ) / 2)) = (2 : ℝ) ^ (ε * (m : ℝ) / 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hlhs_eq, hrhs_eq] at hexp_lt
  have hrpow_pos : (0 : ℝ) < (2 : ℝ) ^ (ε * (m : ℝ) / 2) := by positivity
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← div_eq_mul_inv, div_lt_iff₀ hrpow_pos]
  have hmul_δ := mul_lt_mul_of_pos_left hexp_lt hδ0
  have hsimp : δ * (2 / δ * (2 * (m : ℝ) * (T : ℝ) * (cardS : ℝ) ^ 3) ^ d) =
      2 * (2 * (m : ℝ) * (T : ℝ) * (cardS : ℝ) ^ 3) ^ d := by
    field_simp
  linarith

-- Lemma 5(3): Uniform degree-3 polynomial bound valid for both ln and log_2,
-- including the degenerate base cases |S| = 1 or d = 0.
lemma polyBound_nonneg {x₁ x₂ x₃ x₄ x₅ : ℝ}
    (h1 : 0 ≤ x₁) (h2 : 0 ≤ x₂) (h3 : 0 ≤ x₃) (h4 : 0 ≤ x₄) (h5 : 0 ≤ x₅) :
    0 ≤ polyBound x₁ x₂ x₃ x₄ x₅ := by
  unfold polyBound
  positivity

lemma polyBound_mono {x₁ x₂ x₃ x₄ x₅ y₁ y₂ y₃ y₄ y₅ : ℝ}
    (hx1 : 0 ≤ x₁) (hx2 : 0 ≤ x₂) (hx3 : 0 ≤ x₃) (hx4 : 0 ≤ x₄) (hx5 : 0 ≤ x₅)
    (h1 : x₁ ≤ y₁) (h2 : x₂ ≤ y₂) (h3 : x₃ ≤ y₃) (h4 : x₄ ≤ y₄) (h5 : x₅ ≤ y₅) :
    polyBound x₁ x₂ x₃ x₄ x₅ ≤ polyBound y₁ y₂ y₃ y₄ y₅ := by
  unfold polyBound
  have hy1 : 0 ≤ y₁ := le_trans hx1 h1
  have hy2 : 0 ≤ y₂ := le_trans hx2 h2
  have hy3 : 0 ≤ y₃ := le_trans hx3 h3
  have hy4 : 0 ≤ y₄ := le_trans hx4 h4
  have hy5 : 0 ≤ y₅ := le_trans hx5 h5
  have hinner : 2 + x₁ + x₅ + 3 * x₂ + x₃ ≤ 2 + y₁ + y₅ + 3 * y₂ + y₃ := by linarith
  have hmul1 : x₁ * (2 + x₁ + x₅ + 3 * x₂ + x₃) ≤ y₁ * (2 + y₁ + y₅ + 3 * y₂ + y₃) :=
    mul_le_mul h1 hinner (by linarith) hy1
  have hmid : x₁ * (2 + x₁ + x₅ + 3 * x₂ + x₃) + 1 + x₄ ≤
      y₁ * (2 + y₁ + y₅ + 3 * y₂ + y₃) + 1 + y₄ := by linarith
  have hmul2 : x₃ * (x₁ * (2 + x₁ + x₅ + 3 * x₂ + x₃) + 1 + x₄) ≤
      y₃ * (y₁ * (2 + y₁ + y₅ + 3 * y₂ + y₃) + 1 + y₄) :=
    mul_le_mul h3 hmid (by nlinarith) hy3
  linarith

lemma sampleCount_le_polyBound_log {d cardS T : ℕ} {ε δ : ℝ}
    (hS : 1 ≤ cardS) (hT : 1 ≤ T)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (sampleCount d cardS T ε δ : ℝ) ≤
      polyBound (d : ℝ) (Real.log (2 * (cardS : ℝ))) ε⁻¹
        (Real.log (1 / δ)) (Real.log (2 * (T : ℝ))) := by
  have hSR : (1 : ℝ) ≤ cardS := by exact_mod_cast hS
  have hTR : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hlogS_nn : 0 ≤ Real.log (2 * (cardS : ℝ)) := Real.log_nonneg (by linarith)
  have hlogT_nn : 0 ≤ Real.log (2 * (T : ℝ)) := Real.log_nonneg (by linarith)
  have hlogδ_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr (le_of_lt hδ1))
  by_cases hbase : cardS ≤ 1 ∨ d = 0
  · simp only [sampleCount, if_pos hbase, Nat.cast_zero]
    exact polyBound_nonneg (Nat.cast_nonneg d) hlogS_nn (inv_nonneg.mpr (le_of_lt hε0))
      hlogδ_nn hlogT_nn
  · push_neg at hbase
    have hS2 : 2 ≤ cardS := by omega
    have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hbase.2
    rw [sampleCount_eq_ceil hd1 hS2]
    have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    have hlog_expand :
        Real.log (6 * (d : ℝ) * (T : ℝ) * ((cardS : ℝ) ^ 3) / ε) =
          Real.log 6 + Real.log d + Real.log T + 3 * Real.log cardS + Real.log ε⁻¹ := by
      have hdiv : 6 * (d : ℝ) * (T : ℝ) * ((cardS : ℝ) ^ 3) / ε =
          6 * (d : ℝ) * (T : ℝ) * ((cardS : ℝ) ^ 3) * ε⁻¹ := by rw [div_eq_mul_inv]
      rw [hdiv,
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by norm_num) (by positivity),
          Real.log_pow]
      ring
    have hlog6 : Real.log 6 < 2 := log_six_lt_two
    have hlogd : Real.log (d : ℝ) ≤ (d : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < d)]
    have hlogT : Real.log (T : ℝ) ≤ Real.log (2 * (T : ℝ)) :=
      Real.log_le_log (by positivity) (by linarith)
    have hlogS : Real.log (cardS : ℝ) ≤ Real.log (2 * (cardS : ℝ)) :=
      Real.log_le_log (by positivity) (by linarith)
    have hlogε : Real.log ε⁻¹ ≤ ε⁻¹ := by
      linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr hε0)]
    have hlogδ : Real.log (2 / δ) ≤ 1 + Real.log (1 / δ) := by
      have h2 : 2 / δ = 2 * (1 / δ) := by ring
      rw [h2, Real.log_mul (by norm_num) (by positivity)]
      linarith [log_two_lt_one]
    have hterm1 : Real.log (6 * (d : ℝ) * (T : ℝ) * ((cardS : ℝ) ^ 3) / ε) ≤
        2 + (d : ℝ) + Real.log (2 * (T : ℝ)) + 3 * Real.log (2 * (cardS : ℝ)) + ε⁻¹ := by
      linarith
    have hterm_nn : 0 ≤ (6 / ε) *
        ((d : ℝ) * Real.log (6 * (d : ℝ) * (T : ℝ) * ((cardS : ℝ) ^ 3) / ε) +
          Real.log (2 / δ)) := by
      have harg1 : (1 : ℝ) ≤ 6 * (d : ℝ) * (T : ℝ) * ((cardS : ℝ) ^ 3) / ε := by
        rw [le_div_iff₀ hε0]
        have h1 : (1 : ℝ) ≤ (d : ℝ) * (T : ℝ) := by nlinarith
        have h2 : (1 : ℝ) ≤ (cardS : ℝ) ^ 3 := by
          calc
            (1 : ℝ) = 1 ^ 3 := by norm_num
            _ ≤ (cardS : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hSR 3
        nlinarith
      have hlog1_nn : 0 ≤ Real.log (6 * (d : ℝ) * (T : ℝ) * ((cardS : ℝ) ^ 3) / ε) :=
        Real.log_nonneg harg1
      have hlog2_nn : 0 ≤ Real.log (2 / δ) :=
        Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
      positivity
    have hceil_lt := Nat.ceil_lt_add_one hterm_nn
    have hmul : (6 / ε) *
        ((d : ℝ) * Real.log (6 * (d : ℝ) * (T : ℝ) * ((cardS : ℝ) ^ 3) / ε) +
          Real.log (2 / δ)) ≤
        6 * ε⁻¹ * ((d : ℝ) * (2 + (d : ℝ) + Real.log (2 * (T : ℝ)) +
          3 * Real.log (2 * (cardS : ℝ)) + ε⁻¹) + 1 + Real.log (1 / δ)) := by
      have h6eq : 6 / ε = 6 * ε⁻¹ := by rw [div_eq_mul_inv]
      rw [h6eq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hd_mul := mul_le_mul_of_nonneg_left hterm1 (Nat.cast_nonneg d)
      linarith
    unfold polyBound
    linarith

lemma log_le_logb_two {u : ℝ} (hu : 1 ≤ u) : Real.log u ≤ Real.logb 2 u := by
  rw [Real.logb]
  have hl0 : 0 < Real.log 2 := by linarith [two_div_three_lt_log_two]
  have hl1 : Real.log 2 < 1 := log_two_lt_one
  have hlu : 0 ≤ Real.log u := Real.log_nonneg hu
  rw [le_div_iff₀ hl0]
  nlinarith

lemma polyBound_log_le_logb_two {d cardS T : ℕ} {ε δ : ℝ}
    (hS : 1 ≤ cardS) (hT : 1 ≤ T) (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    polyBound (d : ℝ) (Real.log (2 * (cardS : ℝ))) ε⁻¹
        (Real.log (1 / δ)) (Real.log (2 * (T : ℝ))) ≤
      polyBound (d : ℝ) (Real.logb 2 (2 * (cardS : ℝ))) ε⁻¹
        (Real.logb 2 (1 / δ)) (Real.logb 2 (2 * (T : ℝ))) := by
  have hSR : (1 : ℝ) ≤ cardS := by exact_mod_cast hS
  have hTR : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have h1δ : (1 : ℝ) ≤ 1 / δ := (one_le_div hδ0).mpr (le_of_lt hδ1)
  exact polyBound_mono (Nat.cast_nonneg d) (Real.log_nonneg (by linarith))
    (inv_nonneg.mpr (le_of_lt hε0)) (Real.log_nonneg h1δ) (Real.log_nonneg (by linarith))
    le_rfl (log_le_logb_two (by linarith)) le_rfl (log_le_logb_two h1δ)
    (log_le_logb_two (by linarith))

end FrontierRL.LongComputation140

namespace FrontierRL.LongComputation140

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

-- ============================================================================
-- Section 9: Lemma 4 — Symmetrization for Realizable ERM
-- ============================================================================

-- Double-sample error patterns L(D, D') subset {0, 1}^(2m).
def errPatterns {S α : Type*} [DecidableEq S] (rules : Set (S × α → S))
    (πStar : S × α → S) {T m : ℕ}
    (p : (Fin m → S × (Fin T → α)) × (Fin m → S × (Fin T → α))) :
    Set ((Fin m → Bool) × (Fin m → Bool)) :=
  {v | ∃ π ∈ rules,
    (∀ i : Fin m, decide (rollout π (p.1 i) ≠ rollout πStar (p.1 i)) = v.1 i) ∧
    (∀ i : Fin m, decide (rollout π (p.2 i) ≠ rollout πStar (p.2 i)) = v.2 i)}

-- Concatenate (D, D') into a single 2m-tuple Z in X^(2m).
def concatDouble {X : Type*} {m : ℕ} (p : (Fin m → X) × (Fin m → X)) :
    Fin (2 * m) → X :=
  fun i => if h : i.1 < m then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - m, by omega⟩

lemma ncard_errPatterns_le_rolloutPatterns {S α : Type*} [Fintype S] [DecidableEq S]
    (rules : Set (S × α → S)) (πStar : S × α → S) {T m : ℕ}
    (p : (Fin m → S × (Fin T → α)) × (Fin m → S × (Fin T → α))) :
    (errPatterns rules πStar p).ncard ≤ (rolloutPatterns rules (concatDouble p)).ncard := by
  let ψ : (Fin (2 * m) → S) → (Fin m → Bool) × (Fin m → Bool) :=
    fun y =>
      (fun i : Fin m => decide (y ⟨i.1, by omega⟩ ≠ rollout πStar (p.1 i)),
       fun i : Fin m => decide (y ⟨m + i.1, by omega⟩ ≠ rollout πStar (p.2 i)))
  have hsub : errPatterns rules πStar p ⊆ ψ '' rolloutPatterns rules (concatDouble p) := by
    rintro ⟨v₁, v₂⟩ ⟨π, hπ, hv₁, hv₂⟩
    refine ⟨fun j => rollout π (concatDouble p j), ⟨π, hπ, fun _ => rfl⟩, ?_⟩
    apply Prod.ext
    · funext i
      simp only [ψ, concatDouble, i.2, ↓reduceDIte]
      exact hv₁ i
    · funext i
      have hnot : ¬ (m + i.1 < m) := by omega
      have hsub_idx : m + i.1 - m = i.1 := by omega
      simp only [ψ, concatDouble, hnot, ↓reduceDIte]
      have hfin : (⟨m + i.1 - m, by omega⟩ : Fin m) = i := Fin.ext hsub_idx
      rw [hfin]
      exact hv₂ i
  have hfin : (rolloutPatterns rules (concatDouble p)).Finite := Set.toFinite _
  calc
    (errPatterns rules πStar p).ncard
        ≤ (ψ '' rolloutPatterns rules (concatDouble p)).ncard :=
          Set.ncard_le_ncard hsub (hfin.image ψ)
    _ ≤ (rolloutPatterns rules (concatDouble p)).ncard := Set.ncard_image_le hfin

-- Step 1a: Chebyshev inequality for i.i.d. Bernoulli average under Measure.pi.
lemma pi_chebyshev_bernoulli {X : Type*} [MeasurableSpace X]
    (ρ : Measure X) [IsProbabilityMeasure ρ]
    {f : X → ℝ} (hf_meas : Measurable f) (hf01 : ∀ x, f x = 0 ∨ f x = 1)
    {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) (hm_ge : 8 / ε ≤ (m : ℝ))
    (hμ : ε < ∫ x, f x ∂ρ) :
    let ρm : Measure (Fin m → X) := Measure.pi fun _ : Fin m => ρ
    let E : Set (Fin m → X) := {D' | ε / 2 ≤ (1 / (m : ℝ)) * ∑ i : Fin m, f (D' i)}
    MeasurableSet E ∧ (1 / 2 : ℝ≥0∞) ≤ ρm E := by
  intro ρm E
  haveI : IsProbabilityMeasure ρm := inferInstance
  set μ : ℝ := ∫ x, f x ∂ρ
  have hf_nn : ∀ x, 0 ≤ f x := fun x => by rcases hf01 x with h | h <;> linarith
  have hf_le1 : ∀ x, f x ≤ 1 := fun x => by rcases hf01 x with h | h <;> linarith
  have hf_sq : ∀ x, (f x) ^ 2 = f x := fun x => by rcases hf01 x with h | h <;> simp [h]
  have hf_int : Integrable f ρ :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn x)]; exact hf_le1 x)
  have hμ_nn : 0 ≤ μ := integral_nonneg hf_nn
  have hμ_le1 : μ ≤ 1 := by
    calc
      μ = ∫ x, f x ∂ρ := rfl
      _ ≤ ∫ _x, (1 : ℝ) ∂ρ := integral_mono hf_int (integrable_const 1) hf_le1
      _ = 1 := by simp
  let g : X → ℝ := fun x => f x - μ
  have hg_meas : Measurable g := hf_meas.sub measurable_const
  have hg_bound : ∀ x, ‖g x‖ ≤ 1 := fun x => by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hf_nn x, hf_le1 x]
  have hg_int : Integrable g ρ :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall hg_bound)
  have hg_mean : ∫ x, g x ∂ρ = 0 := by
    change ∫ x, (f x - μ) ∂ρ = 0
    rw [integral_sub hf_int (integrable_const μ)]
    simp [μ]
  have hg_var : ∫ x, (g x) ^ 2 ∂ρ ≤ μ := by
    have hsq_eq : (fun x => (g x) ^ 2) = fun x => (1 - 2 * μ) * f x + μ ^ 2 := by
      funext x
      simp only [g]
      nlinarith [hf_sq x]
    rw [hsq_eq, integral_add (hf_int.const_mul _) (integrable_const _),
        integral_const_mul, integral_const]
    simp only [measureReal_univ_eq_one, one_smul]
    change (1 - 2 * μ) * μ + μ ^ 2 ≤ μ
    nlinarith
  -- Coordinate variables G i D' = g (D' i) are independent under ρm.
  let G : Fin m → (Fin m → X) → ℝ := fun i D' => g (D' i)
  have hG_meas : ∀ i, Measurable (G i) := fun i => hg_meas.comp (measurable_pi_apply i)
  have hG_int : ∀ i, Integrable (G i) ρm := fun i =>
    Integrable.of_bound (hG_meas i).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun D' => hg_bound (D' i))
  have hG_mul_int : ∀ i j, Integrable (fun D' => G i D' * G j D') ρm := fun i j =>
    Integrable.of_bound ((hG_meas i).mul (hG_meas j)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun D' => by
        rw [norm_mul]
        calc
          ‖G i D'‖ * ‖G j D'‖ ≤ 1 * 1 :=
            mul_le_mul (hg_bound (D' i)) (hg_bound (D' j)) (norm_nonneg _) (by norm_num)
          _ = 1 := by norm_num)
  have hG_mean : ∀ i, ∫ D', G i D' ∂ρm = 0 := by
    intro i
    have hmp : MeasurePreserving (Function.eval i) ρm ρ :=
      measurePreserving_eval (fun _ : Fin m => ρ) i
    change ∫ D', g (Function.eval i D') ∂ρm = 0
    have h1 : ∫ D', g (Function.eval i D') ∂ρm = ∫ x, g x ∂(ρm.map (Function.eval i)) :=
      (integral_map hmp.measurable.aemeasurable hg_meas.aestronglyMeasurable).symm
    rw [h1, hmp.map_eq]
    exact hg_mean
  have hG_diag : ∀ i, ∫ D', G i D' * G i D' ∂ρm ≤ μ := by
    intro i
    have hmp : MeasurePreserving (Function.eval i) ρm ρ :=
      measurePreserving_eval (fun _ : Fin m => ρ) i
    have hfun : (fun D' => G i D' * G i D') = fun D' => (g (Function.eval i D')) ^ 2 := by
      funext D'; simp [G, sq]
    rw [hfun]
    have h1 : ∫ D', (g (Function.eval i D')) ^ 2 ∂ρm =
        ∫ x, (g x) ^ 2 ∂(ρm.map (Function.eval i)) :=
      (integral_map hmp.measurable.aemeasurable
        (hg_meas.pow_const 2).aestronglyMeasurable).symm
    rw [h1, hmp.map_eq]
    exact hg_var
  have h_iindep : iIndepFun G ρm :=
    iIndepFun_pi (μ := fun _ : Fin m => ρ) (X := fun _ : Fin m => g)
      (fun _ => hg_meas.aemeasurable)
  have hG_off : ∀ i j : Fin m, i ≠ j → ∫ D', G i D' * G j D' ∂ρm = 0 := by
    intro i j hij
    have hind : IndepFun (G i) (G j) ρm := h_iindep.indepFun hij
    have hmul := hind.integral_mul_eq_mul_integral
      (hG_meas i).aestronglyMeasurable (hG_meas j).aestronglyMeasurable
    change ∫ D', (G i * G j) D' ∂ρm = 0
    rw [hmul, hG_mean i, zero_mul]
  -- Compute second moment of empirical mean.
  let avg : (Fin m → X) → ℝ := fun D' => (1 / (m : ℝ)) * ∑ i : Fin m, f (D' i)
  have havg_meas : Measurable avg :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ =>
      hf_meas.comp (measurable_pi_apply i))
  have hE_meas : MeasurableSet E := measurableSet_le measurable_const havg_meas
  have hmR_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hdiff_eq : ∀ D', avg D' - μ = (1 / (m : ℝ)) * ∑ i : Fin m, G i D' := by
    intro D'
    simp only [avg, G, g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hsum_sq_int : ∫ D', (∑ i : Fin m, G i D') ^ 2 ∂ρm ≤ (m : ℝ) * μ := by
    have hexp : (fun D' => (∑ i : Fin m, G i D') ^ 2) =
        fun D' => ∑ i : Fin m, ∑ j : Fin m, G i D' * G j D' := by
      funext D'
      rw [sq, Finset.sum_mul_sum]
    rw [hexp, integral_finset_sum _ (fun i _ =>
      integrable_finset_sum _ fun j _ => hG_mul_int i j)]
    have hinner : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        ∫ D', ∑ j : Fin m, G i D' * G j D' ∂ρm = ∫ D', G i D' * G i D' ∂ρm := by
      intro i _
      rw [integral_finset_sum _ (fun j _ => hG_mul_int i j)]
      rw [Finset.sum_eq_single i]
      · intro j _ hji
        exact hG_off i j hji.symm
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    rw [Finset.sum_congr rfl hinner]
    calc
      ∑ i : Fin m, ∫ D', G i D' * G i D' ∂ρm
          ≤ ∑ _i : Fin m, μ := Finset.sum_le_sum fun i _ => hG_diag i
      _ = (m : ℝ) * μ := by simp
  have hvar_avg : ∫ D', (avg D' - μ) ^ 2 ∂ρm ≤ μ / (m : ℝ) := by
    have hfun : (fun D' => (avg D' - μ) ^ 2) =
        fun D' => (1 / (m : ℝ) ^ 2) * (∑ i : Fin m, G i D') ^ 2 := by
      funext D'
      rw [hdiff_eq D', mul_pow, one_div, inv_pow, one_div]
    rw [hfun, integral_const_mul]
    calc
      (1 / (m : ℝ) ^ 2) * ∫ D', (∑ i : Fin m, G i D') ^ 2 ∂ρm
          ≤ (1 / (m : ℝ) ^ 2) * ((m : ℝ) * μ) :=
            mul_le_mul_of_nonneg_left hsum_sq_int (by positivity)
      _ = μ / (m : ℝ) := by field_simp
  -- Chebyshev bound on Eᶜ = {D' | avg D' < ε / 2}.
  have hsq_int : Integrable (fun D' => (avg D' - μ) ^ 2) ρm := by
    have hfun : (fun D' => (avg D' - μ) ^ 2) =
        fun D' => (1 / (m : ℝ) ^ 2) * ∑ i : Fin m, ∑ j : Fin m, G i D' * G j D' := by
      funext D'
      rw [hdiff_eq D', mul_pow, one_div, inv_pow, one_div]
      congr 1
      rw [sq, Finset.sum_mul_sum]
    rw [hfun]
    exact (integrable_finset_sum _ fun i _ =>
      integrable_finset_sum _ fun j _ => hG_mul_int i j).const_mul _
  have hpoint : ∀ D', Eᶜ.indicator (fun _ => (μ / 2) ^ 2) D' ≤ (avg D' - μ) ^ 2 := by
    intro D'
    by_cases hD' : D' ∈ Eᶜ
    · rw [Set.indicator_of_mem hD']
      have hlt : avg D' < ε / 2 := not_le.mp hD'
      have hgap : μ / 2 < μ - avg D' := by linarith
      have hμ2_nn : 0 ≤ μ / 2 := by linarith
      nlinarith
    · rw [Set.indicator_of_notMem hD']
      positivity
  have hind_int : Integrable (Eᶜ.indicator fun _ => (μ / 2) ^ 2) ρm :=
    (integrable_const _).indicator hE_meas.compl
  have hcheb : (ρm Eᶜ).toReal * (μ / 2) ^ 2 ≤ μ / (m : ℝ) := by
    have hmono := integral_mono hind_int hsq_int hpoint
    rw [integral_indicator_const _ hE_meas.compl] at hmono
    simp only [smul_eq_mul, Measure.real] at hmono
    exact le_trans hmono hvar_avg
  have hμ_pos : 0 < μ := lt_trans hε hμ
  have hEc_le : (ρm Eᶜ).toReal ≤ 1 / 2 := by
    have h1 : (ρm Eᶜ).toReal ≤ (μ / (m : ℝ)) / ((μ / 2) ^ 2) :=
      (le_div_iff₀ (by positivity)).mpr hcheb
    have h2 : (μ / (m : ℝ)) / ((μ / 2) ^ 2) = 4 / ((m : ℝ) * μ) := by
      field_simp
      ring
    have h3 : 4 / ((m : ℝ) * μ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hmε : 8 ≤ (m : ℝ) * ε := (div_le_iff₀ hε).mp hm_ge
      have hmμ : (m : ℝ) * ε < (m : ℝ) * μ := mul_lt_mul_of_pos_left hμ hmR_pos
      linarith
    linarith
  refine ⟨hE_meas, ?_⟩
  have hsum_meas : ρm E + ρm Eᶜ = 1 := by
    rw [measure_add_measure_compl hE_meas, measure_univ]
  have hsum_real : (ρm E).toReal + (ρm Eᶜ).toReal = 1 := by
    have h1 := congr_arg ENNReal.toReal hsum_meas
    rw [ENNReal.toReal_add (measure_ne_top ρm E) (measure_ne_top ρm Eᶜ),
        ENNReal.toReal_one] at h1
    exact h1
  have hE_real : (1 / 2 : ℝ) ≤ (ρm E).toReal := by linarith
  have hofReal : ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal (ρm E).toReal :=
    ENNReal.ofReal_le_ofReal hE_real
  rw [ENNReal.ofReal_toReal (measure_ne_top ρm E)] at hofReal
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rwa [hhalf] at hofReal

-- Step 1b: Ghost-sample reduction via B_1 <= B <= B_2 sandwiching in uncompleted product measure.
lemma symmetrization_step1 {S α : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace α]
    {T m : ℕ} (hm : 1 ≤ m)
    (rules : Set (S × α → S)) (hmeas : ∀ π ∈ rules, Measurable π)
    {πStar : S × α → S} (hπStar : πStar ∈ rules)
    (ρ : Measure (S × (Fin T → α))) [IsProbabilityMeasure ρ]
    {ε : ℝ} (hε : 0 < ε) (hm_ge : 8 / ε ≤ (m : ℝ))
    (hB : NullMeasurableSet (symmetrizationEventB rules πStar ε (T := T) (m := m))
      ((Measure.pi fun _ : Fin m => ρ).prod (Measure.pi fun _ : Fin m => ρ))) :
    let ρm : Measure (Fin m → S × (Fin T → α)) := Measure.pi fun _ : Fin m => ρ
    ∃ Aplus : Set (Fin m → S × (Fin T → α)),
      MeasurableSet Aplus ∧
      badEventA rules πStar ρ ε ⊆ Aplus ∧
      ρm Aplus ≤ 2 * (ρm.prod ρm) (symmetrizationEventB rules πStar ε (T := T) (m := m)) := by
  intro ρm
  haveI : IsProbabilityMeasure ρm := inferInstance
  haveI : IsProbabilityMeasure (ρm.prod ρm) := inferInstance
  set B := symmetrizationEventB rules πStar ε (T := T) (m := m)
  obtain ⟨B₁, hB₁_sub, hB₁_meas, hB₁_ae⟩ := hB.exists_measurable_subset_ae_eq
  set B₂ := toMeasurable (ρm.prod ρm) B
  have hB₂_sub : B ⊆ B₂ := subset_toMeasurable (ρm.prod ρm) B
  have hB₂_meas : MeasurableSet B₂ := measurableSet_toMeasurable (ρm.prod ρm) B
  have hB₁_eq : (ρm.prod ρm) B₁ = (ρm.prod ρm) B := measure_congr hB₁_ae
  have hB₂_eq : (ρm.prod ρm) B₂ = (ρm.prod ρm) B := measure_toMeasurable B
  have hdiff_zero : (ρm.prod ρm) (B₂ \ B₁) = 0 := by
    rw [measure_diff (hB₁_sub.trans hB₂_sub) hB₁_meas.nullMeasurableSet (measure_ne_top _ _),
        hB₂_eq, hB₁_eq, tsub_self]
  let gNull : (Fin m → S × (Fin T → α)) → ℝ≥0∞ :=
    fun D => ρm (Prod.mk D ⁻¹' (B₂ \ B₁))
  have hgNull_meas : Measurable gNull := measurable_measure_prodMk_left (hB₂_meas.diff hB₁_meas)
  have hgNull_lint : ∫⁻ D, gNull D ∂ρm = 0 := by
    rw [← Measure.prod_apply (hB₂_meas.diff hB₁_meas), hdiff_zero]
  have hgNull_ae : ∀ᵐ D ∂ρm, gNull D = 0 := (lintegral_eq_zero_iff hgNull_meas).mp hgNull_lint
  let N : Set (Fin m → S × (Fin T → α)) := {D | gNull D ≠ 0}
  have hN_meas : MeasurableSet N :=
    (measurableSet_singleton (0 : ℝ≥0∞)).preimage hgNull_meas |>.compl
  have hN_zero : ρm N = 0 := ae_iff.mp hgNull_ae
  let f₁ : (Fin m → S × (Fin T → α)) → ℝ≥0∞ :=
    fun D => ρm (Prod.mk D ⁻¹' B₁)
  have hf₁_meas : Measurable f₁ := measurable_measure_prodMk_left hB₁_meas
  have hf₁_lint : ∫⁻ D, f₁ D ∂ρm = (ρm.prod ρm) B := by
    rw [← Measure.prod_apply hB₁_meas, hB₁_eq]
  let S_half : Set (Fin m → S × (Fin T → α)) := {D | (1 / 2 : ℝ≥0∞) ≤ f₁ D}
  have hShalf_meas : MeasurableSet S_half := measurableSet_le measurable_const hf₁_meas
  refine ⟨N ∪ S_half, hN_meas.union hShalf_meas, ?_, ?_⟩
  · -- A subset N union S_half.
    intro D hDA
    by_cases hDN : D ∈ N
    · exact Or.inl hDN
    · right
      have hgD : ρm (Prod.mk D ⁻¹' (B₂ \ B₁)) = 0 := not_not.mp hDN
      rcases hDA with ⟨π, hπ, hLD0, hLρ⟩
      have hf_meas : Measurable (errInd π πStar (T := T)) :=
        measurable_errInd (hmeas π hπ) (hmeas πStar hπStar)
      have hf01 : ∀ x, errInd π πStar (T := T) x = 0 ∨ errInd π πStar (T := T) x = 1 := by
        intro x; unfold errInd; split_ifs <;> simp
      have hμ : ε < ∫ x, errInd π πStar (T := T) x ∂ρ := by
        rwa [integral_errInd_eq_popErr (hmeas π hπ) (hmeas πStar hπStar) ρ]
      have hcheb := pi_chebyshev_bernoulli ρ hf_meas hf01 hm hε hm_ge hμ
      let E_D : Set (Fin m → S × (Fin T → α)) :=
        {D' | ε / 2 ≤ (1 / (m : ℝ)) * ∑ i : Fin m, errInd π πStar (D' i)}
      have hED_ge : (1 / 2 : ℝ≥0∞) ≤ ρm E_D := hcheb.2
      have hED_sub : E_D ⊆ Prod.mk D ⁻¹' B := by
        intro D' hD'
        exact ⟨π, hπ, hLD0, hD'⟩
      have hED_sub2 : E_D ⊆ (Prod.mk D ⁻¹' B₁) ∪ (Prod.mk D ⁻¹' (B₂ \ B₁)) := by
        intro D' hD'
        have hmem2 : (D, D') ∈ B₂ := hB₂_sub (hED_sub hD')
        by_cases hmem1 : (D, D') ∈ B₁
        · exact Or.inl hmem1
        · exact Or.inr ⟨hmem2, hmem1⟩
      have hle : ρm E_D ≤ f₁ D := by
        calc
          ρm E_D ≤ ρm ((Prod.mk D ⁻¹' B₁) ∪ (Prod.mk D ⁻¹' (B₂ \ B₁))) := measure_mono hED_sub2
          _ ≤ ρm (Prod.mk D ⁻¹' B₁) + ρm (Prod.mk D ⁻¹' (B₂ \ B₁)) := measure_union_le _ _
          _ = f₁ D + 0 := by rw [hgD]
          _ = f₁ D := add_zero _
      exact le_trans hED_ge hle
  · -- Markov bound: ρm (N union S_half) <= 2 * (ρm.prod ρm) B.
    have hmarkov : (1 / 2 : ℝ≥0∞) * ρm S_half ≤ ∫⁻ D, f₁ D ∂ρm :=
      mul_meas_ge_le_lintegral₀ hf₁_meas.aemeasurable (1 / 2 : ℝ≥0∞)
    have hShalf_le : ρm S_half ≤ 2 * (ρm.prod ρm) B := by
      rw [hf₁_lint] at hmarkov
      have hmul := mul_le_mul_left' hmarkov (2 : ℝ≥0∞)
      have h2half : (2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) = 1 := by
        rw [one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
      rw [← mul_assoc, h2half, one_mul] at hmul
      exact hmul
    calc
      ρm (N ∪ S_half) ≤ ρm N + ρm S_half := measure_union_le N S_half
      _ = ρm S_half := by rw [hN_zero, zero_add]
      _ ≤ 2 * (ρm.prod ρm) B := hShalf_le

-- Step 2a: Measure-preserving pairing swap on (Fin m -> X) x (Fin m -> X).
def sumEquivProd (m : ℕ) (X : Type*) [MeasurableSpace X] :
    ((Fin m ⊕ Fin m) → X) ≃ᵐ (Fin m → X) × (Fin m → X) where
  toFun f := (fun i => f (Sum.inl i), fun i => f (Sum.inr i))
  invFun p := Sum.elim p.1 p.2
  left_inv f := by
    funext x
    cases x <;> rfl
  right_inv p := by
    cases p
    rfl
  measurable_toFun :=
    (measurable_pi_lambda _ fun i => measurable_pi_apply (Sum.inl i)).prodMk
      (measurable_pi_lambda _ fun i => measurable_pi_apply (Sum.inr i))
  measurable_invFun := by
    refine measurable_pi_lambda _ fun x => ?_
    cases x with
    | inl i => exact (measurable_pi_apply i).comp measurable_fst
    | inr i => exact (measurable_pi_apply i).comp measurable_snd

lemma measurePreserving_sumEquivProd_symm {X : Type*} [MeasurableSpace X]
    (ρ : Measure X) [IsProbabilityMeasure ρ] (m : ℕ) :
    MeasurePreserving (sumEquivProd m X).symm
      ((Measure.pi fun _ : Fin m => ρ).prod (Measure.pi fun _ : Fin m => ρ))
      (Measure.pi fun _ : Fin m ⊕ Fin m => ρ) := by
  refine ⟨(sumEquivProd m X).symm.measurable, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (sumEquivProd m X).symm.measurable (MeasurableSet.univ_pi hs)]
  have hpre : (sumEquivProd m X).symm ⁻¹' Set.univ.pi s =
      (Set.univ.pi (fun i : Fin m => s (Sum.inl i))) ×ˢ
        (Set.univ.pi (fun i : Fin m => s (Sum.inr i))) := by
    ext ⟨D, D'⟩
    simp [sumEquivProd, Set.mem_pi, Sum.forall]
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, Fintype.prod_sum_type]

def swapPerm {m : ℕ} (σ : Fin m → Bool) : Equiv.Perm (Fin m ⊕ Fin m) where
  toFun x := match x with
    | Sum.inl i => if σ i then Sum.inr i else Sum.inl i
    | Sum.inr i => if σ i then Sum.inl i else Sum.inr i
  invFun x := match x with
    | Sum.inl i => if σ i then Sum.inr i else Sum.inl i
    | Sum.inr i => if σ i then Sum.inl i else Sum.inr i
  left_inv x := by
    cases x with
    | inl i => cases h : σ i <;> simp [h]
    | inr i => cases h : σ i <;> simp [h]
  right_inv x := by
    cases x with
    | inl i => cases h : σ i <;> simp [h]
    | inr i => cases h : σ i <;> simp [h]

def swapMap {X : Type*} {m : ℕ} (σ : Fin m → Bool)
    (p : (Fin m → X) × (Fin m → X)) : (Fin m → X) × (Fin m → X) :=
  (fun i => if σ i then p.2 i else p.1 i, fun i => if σ i then p.1 i else p.2 i)

lemma swapMap_eq_conj {X : Type*} [MeasurableSpace X] {m : ℕ} (σ : Fin m → Bool) :
    swapMap (X := X) σ =
      (sumEquivProd m X) ∘
        (MeasurableEquiv.piCongrLeft (fun _ : Fin m ⊕ Fin m => X) (swapPerm σ)) ∘
        (sumEquivProd m X).symm := by
  funext ⟨D, D'⟩
  apply Prod.ext
  · funext i
    simp only [Function.comp_apply, swapMap, sumEquivProd, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft_apply_eq_cast, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
      MeasurableEquiv.symm_mk, cast_eq]
    cases h : σ i <;> simp [swapPerm, h]
  · funext i
    simp only [Function.comp_apply, swapMap, sumEquivProd, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft_apply_eq_cast, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
      MeasurableEquiv.symm_mk, cast_eq]
    cases h : σ i <;> simp [swapPerm, h]

lemma measurePreserving_swapMap {X : Type*} [MeasurableSpace X]
    (ρ : Measure X) [IsProbabilityMeasure ρ] {m : ℕ} (σ : Fin m → Bool) :
    let ρm : Measure (Fin m → X) := Measure.pi fun _ : Fin m => ρ
    MeasurePreserving (swapMap (X := X) σ) (ρm.prod ρm) (ρm.prod ρm) := by
  intro ρm
  rw [swapMap_eq_conj]
  have h1 := measurePreserving_sumEquivProd_symm ρ m
  have h2 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin m ⊕ Fin m => X) (swapPerm σ))
      (Measure.pi fun _ : Fin m ⊕ Fin m => ρ)
      (Measure.pi fun _ : Fin m ⊕ Fin m => ρ) :=
    measurePreserving_piCongrLeft (fun _ : Fin m ⊕ Fin m => ρ) (swapPerm σ)
  have h3 : MeasurePreserving (sumEquivProd m X)
      (Measure.pi fun _ : Fin m ⊕ Fin m => ρ) (ρm.prod ρm) :=
    h1.symm (sumEquivProd m X).symm
  exact h3.comp (h2.comp h1)

-- Step 2b: Combinatorial pairing-swap bound for each fixed pattern v in {0, 1}^(2m).
noncomputable def swapGoodSet {m : ℕ} (v : (Fin m → Bool) × (Fin m → Bool)) (ε : ℝ) :
    Finset (Fin m → Bool) :=
  Finset.univ.filter fun σ : Fin m → Bool =>
    (∀ i : Fin m, (if σ i then v.2 i else v.1 i) = false) ∧
    ε * (m : ℝ) / 2 ≤ ((Finset.univ.filter fun i : Fin m =>
      (if σ i then v.1 i else v.2 i) = true).card : ℝ)

lemma card_swapGoodSet_le {m : ℕ} (v : (Fin m → Bool) × (Fin m → Bool)) (ε : ℝ) :
    ((swapGoodSet v ε).card : ℝ) ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ (-(ε * (m : ℝ) / 2)) := by
  by_cases hboth : ∃ i : Fin m, v.1 i = true ∧ v.2 i = true
  · rcases hboth with ⟨i, h1, h2⟩
    have hemp : swapGoodSet v ε = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro σ hσ
      have hall := (Finset.mem_filter.mp hσ).2.1 i
      cases hσi : σ i <;> simp [hσi, h1, h2] at hall
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    positivity
  · push_neg at hboth
    let I₁ : Finset (Fin m) := Finset.univ.filter fun i : Fin m => v.1 i = true ∨ v.2 i = true
    by_cases hI₁ : (I₁.card : ℝ) < ε * (m : ℝ) / 2
    · have hemp : swapGoodSet v ε = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro σ hσ
        have hge := (Finset.mem_filter.mp hσ).2.2
        have hsub : (Finset.univ.filter fun i : Fin m =>
            (if σ i then v.1 i else v.2 i) = true) ⊆ I₁ := by
          intro i hi
          have hti := (Finset.mem_filter.mp hi).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
          cases hσi : σ i
          · simp [hσi] at hti; exact Or.inr hti
          · simp [hσi] at hti; exact Or.inl hti
        have hcle : ((Finset.univ.filter fun i : Fin m =>
            (if σ i then v.1 i else v.2 i) = true).card : ℝ) ≤ (I₁.card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        linarith
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      positivity
    · push_neg at hI₁
      -- Every σ in swapGoodSet v ε is uniquely determined on I₁ (namely σ i = v.1 i).
      have hforced : ∀ σ ∈ swapGoodSet v ε, ∀ i ∈ I₁, σ i = v.1 i := by
        intro σ hσ i hi
        have h0 := (Finset.mem_filter.mp hσ).2.1 i
        have hor := (Finset.mem_filter.mp hi).2
        rcases hor with hv1 | hv2
        · have hv2f : v.2 i = false := by
            have := hboth i hv1
            cases h2 : v.2 i <;> simp_all
          cases hσi : σ i
          · simp [hσi, hv1] at h0
          · exact hv1.symm
        · have hv1f : v.1 i = false := by
            by_cases h1 : v.1 i = true
            · exact False.elim (hboth i h1 hv2)
            · cases h1' : v.1 i <;> simp_all
          cases hσi : σ i
          · exact hv1f.symm
          · simp [hσi, hv2] at h0
      -- Injection from swapGoodSet v ε into ({i : Fin m // i ∉ I₁} → Bool).
      let proj : (Fin m → Bool) → ({i : Fin m // i ∉ I₁} → Bool) := fun σ i => σ i.1
      have hinj : Set.InjOn proj (swapGoodSet v ε : Set (Fin m → Bool)) := by
        intro σ₁ hσ₁ σ₂ hσ₂ heq
        funext i
        by_cases hi : i ∈ I₁
        · rw [hforced σ₁ hσ₁ i hi, hforced σ₂ hσ₂ i hi]
        · exact congr_fun heq ⟨i, hi⟩
      have hcard_nat : (swapGoodSet v ε).card ≤ 2 ^ (m - I₁.card) := by
        have h1 : (swapGoodSet v ε).card = ((swapGoodSet v ε).image proj).card :=
          (Finset.card_image_of_injOn hinj).symm
        have h2 : ((swapGoodSet v ε).image proj).card ≤ Fintype.card ({i : Fin m // i ∉ I₁} → Bool) :=
          Finset.card_le_univ _
        have h3 : Fintype.card ({i : Fin m // i ∉ I₁} → Bool) = 2 ^ (m - I₁.card) := by
          rw [Fintype.card_fun, Fintype.card_bool]
          have hsub : Fintype.card {i : Fin m // i ∉ I₁} = m - I₁.card := by
            rw [Fintype.card_subtype_compl, Fintype.card_fin]
            have : Fintype.card {i : Fin m // i ∈ I₁} = I₁.card := Fintype.card_coe I₁
            rw [this]
          rw [hsub]
        omega
      have hcard_real : ((swapGoodSet v ε).card : ℝ) ≤ (2 : ℝ) ^ (m - I₁.card) := by
        exact_mod_cast hcard_nat
      have hI₁_le_m : I₁.card ≤ m := by
        calc
          I₁.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
          _ = m := Fintype.card_fin m
      have hpow_eq : (2 : ℝ) ^ (m - I₁.card) = (2 : ℝ) ^ m * (2 : ℝ) ^ (-(I₁.card : ℝ)) := by
        have h1 : (2 : ℝ) ^ (m - I₁.card) = (2 : ℝ) ^ ((m : ℝ) - (I₁.card : ℝ)) := by
          rw [← Real.rpow_natCast (2 : ℝ) (m - I₁.card), Nat.cast_sub hI₁_le_m]
        rw [h1, sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
      have hmono : (2 : ℝ) ^ (-(I₁.card : ℝ)) ≤ (2 : ℝ) ^ (-(ε * (m : ℝ) / 2)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      calc
        ((swapGoodSet v ε).card : ℝ) ≤ (2 : ℝ) ^ (m - I₁.card) := hcard_real
        _ = (2 : ℝ) ^ m * (2 : ℝ) ^ (-(I₁.card : ℝ)) := hpow_eq
        _ ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ (-(ε * (m : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)

-- Step 2c: Pointwise pairing-swap average bound over {0, 1}^m.
lemma sum_indicator_swap_le {S α : Type*} [DecidableEq S]
    (rules : Set (S × α → S)) (πStar : S × α → S) {T m : ℕ} (hm : 1 ≤ m)
    {ε : ℝ} (p : (Fin m → S × (Fin T → α)) × (Fin m → S × (Fin T → α))) :
    let B := symmetrizationEventB rules πStar ε (T := T) (m := m)
    (∑ σ : Fin m → Bool, B.indicator (fun _ => (1 : ℝ≥0∞)) (swapMap σ p)) ≤
      ENNReal.ofReal (((errPatterns rules πStar p).ncard : ℝ) *
        ((2 : ℝ) ^ m * (2 : ℝ) ^ (-(ε * (m : ℝ) / 2)))) := by
  intro B
  classical
  have hfin : (errPatterns rules πStar p).Finite := Set.toFinite _
  let V : Finset ((Fin m → Bool) × (Fin m → Bool)) := hfin.toFinset
  have hV_card : V.card = (errPatterns rules πStar p).ncard :=
    (Set.ncard_eq_toFinset_card _ hfin).symm
  let S_B : Finset (Fin m → Bool) := Finset.univ.filter fun σ => swapMap σ p ∈ B
  have hlhs_eq :
      (∑ σ : Fin m → Bool, B.indicator (fun _ => (1 : ℝ≥0∞)) (swapMap σ p)) =
        (S_B.card : ℝ≥0∞) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases h : swapMap σ p ∈ B <;> simp [h]
  have hsub : S_B ⊆ V.biUnion (fun v => swapGoodSet v ε) := by
    intro σ hσ
    have hmemB : swapMap σ p ∈ B := (Finset.mem_filter.mp hσ).2
    rcases hmemB with ⟨π, hπ, hL1, hL2⟩
    let v : (Fin m → Bool) × (Fin m → Bool) :=
      (fun i => decide (rollout π (p.1 i) ≠ rollout πStar (p.1 i)),
       fun i => decide (rollout π (p.2 i) ≠ rollout πStar (p.2 i)))
    have hvV : v ∈ V := by
      rw [Set.Finite.mem_toFinset]
      exact ⟨π, hπ, fun _ => rfl, fun _ => rfl⟩
    refine Finset.mem_biUnion.mpr ⟨v, hvV, Finset.mem_filter.mpr ⟨Finset.mem_univ σ, ?_, ?_⟩⟩
    · intro i
      have hi := (empErr_eq_zero_iff (by omega) π πStar (swapMap σ p).1).mp hL1 i
      simp only [v, swapMap] at hi ⊢
      cases hσi : σ i <;> simp [hσi] at hi ⊢ <;> exact hi
    · have hmR_pos : (0 : ℝ) < m := by exact_mod_cast hm
      have hcount :
          ∑ i : Fin m, errInd π πStar ((swapMap σ p).2 i) =
            ((Finset.univ.filter fun i : Fin m =>
              (if σ i then v.1 i else v.2 i) = true).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [errInd, swapMap, v]
        by_cases hσi : σ i = true <;> simp [hσi]
      have hmul := mul_le_mul_of_nonneg_left hL2 (le_of_lt hmR_pos)
      unfold empErr at hmul
      rw [← mul_assoc, mul_one_div_cancel (ne_of_gt hmR_pos), one_mul, hcount] at hmul
      linarith
  have hcard_le : (S_B.card : ℝ) ≤
      (V.card : ℝ) * ((2 : ℝ) ^ m * (2 : ℝ) ^ (-(ε * (m : ℝ) / 2))) := by
    have hnat : S_B.card ≤ ∑ v ∈ V, (swapGoodSet v ε).card :=
      le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    have hreal : (S_B.card : ℝ) ≤ ∑ v ∈ V, ((swapGoodSet v ε).card : ℝ) := by
      exact_mod_cast hnat
    calc
      (S_B.card : ℝ) ≤ ∑ v ∈ V, ((swapGoodSet v ε).card : ℝ) := hreal
      _ ≤ ∑ _v ∈ V, ((2 : ℝ) ^ m * (2 : ℝ) ^ (-(ε * (m : ℝ) / 2))) :=
        Finset.sum_le_sum fun v _ => card_swapGoodSet_le v ε
      _ = (V.card : ℝ) * ((2 : ℝ) ^ m * (2 : ℝ) ^ (-(ε * (m : ℝ) / 2))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
  rw [hlhs_eq, ← hV_card, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal hcard_le

-- Step 2d: Full pairing-swap bound on (ρm.prod ρm) B.
lemma symmetrization_step2 {S α : Type*} [DecidableEq S]
    [MeasurableSpace S] [MeasurableSpace α]
    {T m : ℕ} (hm : 1 ≤ m)
    (rules : Set (S × α → S)) (πStar : S × α → S)
    (ρ : Measure (S × (Fin T → α))) [IsProbabilityMeasure ρ]
    {ε : ℝ} {M : ℕ}
    (hM : ∀ p : (Fin m → S × (Fin T → α)) × (Fin m → S × (Fin T → α)),
      (errPatterns rules πStar p).ncard ≤ M)
    (hB : NullMeasurableSet (symmetrizationEventB rules πStar ε (T := T) (m := m))
      ((Measure.pi fun _ : Fin m => ρ).prod (Measure.pi fun _ : Fin m => ρ))) :
    let ρm : Measure (Fin m → S × (Fin T → α)) := Measure.pi fun _ : Fin m => ρ
    ((ρm.prod ρm) (symmetrizationEventB rules πStar ε (T := T) (m := m))).toReal ≤
      (M : ℝ) * (2 : ℝ) ^ (-(ε * (m : ℝ) / 2)) := by
  intro ρm
  haveI : IsProbabilityMeasure ρm := inferInstance
  haveI : IsProbabilityMeasure (ρm.prod ρm) := inferInstance
  set B := symmetrizationEventB rules πStar ε (T := T) (m := m)
  obtain ⟨B₁, hB₁_sub, hB₁_meas, hB₁_ae⟩ := hB.exists_measurable_subset_ae_eq
  have hB₁_eq : (ρm.prod ρm) B₁ = (ρm.prod ρm) B := measure_congr hB₁_ae
  have hterm : ∀ σ : Fin m → Bool,
      (ρm.prod ρm) B₁ = ∫⁻ p, B₁.indicator (fun _ => (1 : ℝ≥0∞)) (swapMap σ p) ∂(ρm.prod ρm) := by
    intro σ
    have hmp := measurePreserving_swapMap ρ σ
    have hpre : (ρm.prod ρm) (swapMap σ ⁻¹' B₁) = (ρm.prod ρm) B₁ := hmp.measure_preimage hB₁_meas.nullMeasurableSet
    rw [← hpre, ← lintegral_indicator_one (hB₁_meas.preimage hmp.measurable)]
    rfl
  have hsum_eq :
      ((2 ^ m : ℕ) : ℝ≥0∞) * (ρm.prod ρm) B₁ =
        ∫⁻ p, (∑ σ : Fin m → Bool, B₁.indicator (fun _ => (1 : ℝ≥0∞)) (swapMap σ p))
          ∂(ρm.prod ρm) := by
    have hcard : (Finset.univ : Finset (Fin m → Bool)).card = 2 ^ m := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    calc
      ((2 ^ m : ℕ) : ℝ≥0∞) * (ρm.prod ρm) B₁
          = ∑ _σ : Fin m → Bool, (ρm.prod ρm) B₁ := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ = ∑ σ : Fin m → Bool,
            ∫⁻ p, B₁.indicator (fun _ => (1 : ℝ≥0∞)) (swapMap σ p) ∂(ρm.prod ρm) :=
          Finset.sum_congr rfl fun σ _ => hterm σ
      _ = ∫⁻ p, (∑ σ : Fin m → Bool, B₁.indicator (fun _ => (1 : ℝ≥0∞)) (swapMap σ p))
            ∂(ρm.prod ρm) := by
          symm
          refine lintegral_finset_sum _ fun σ _ => ?_
          have hmp := measurePreserving_swapMap ρ σ
          exact (measurable_const.indicator hB₁_meas).comp hmp.measurable
  set C : ℝ := (M : ℝ) * ((2 : ℝ) ^ m * (2 : ℝ) ^ (-(ε * (m : ℝ) / 2)))
  have hpoint : ∀ p,
      (∑ σ : Fin m → Bool, B₁.indicator (fun _ => (1 : ℝ≥0∞)) (swapMap σ p)) ≤
        ENNReal.ofReal C := by
    intro p
    have h1 : (∑ σ : Fin m → Bool, B₁.indicator (fun _ => (1 : ℝ≥0∞)) (swapMap σ p)) ≤
        ∑ σ : Fin m → Bool, B.indicator (fun _ => (1 : ℝ≥0∞)) (swapMap σ p) :=
      Finset.sum_le_sum fun σ _ => Set.indicator_le_indicator_of_subset hB₁_sub (fun _ => zero_le _) _
    have h2 := sum_indicator_swap_le rules πStar hm (ε := ε) p
    have h3 : (((errPatterns rules πStar p).ncard : ℝ) *
        ((2 : ℝ) ^ m * (2 : ℝ) ^ (-(ε * (m : ℝ) / 2)))) ≤ C := by
      have hMp : ((errPatterns rules πStar p).ncard : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM p
      exact mul_le_mul_of_nonneg_right hMp (by positivity)
    exact le_trans h1 (le_trans h2 (ENNReal.ofReal_le_ofReal h3))
  have hbound_enn : ((2 ^ m : ℕ) : ℝ≥0∞) * (ρm.prod ρm) B ≤ ENNReal.ofReal C := by
    rw [← hB₁_eq, hsum_eq]
    calc
      ∫⁻ p, (∑ σ : Fin m → Bool, B₁.indicator (fun _ => (1 : ℝ≥0∞)) (swapMap σ p))
            ∂(ρm.prod ρm)
          ≤ ∫⁻ _p, ENNReal.ofReal C ∂(ρm.prod ρm) := lintegral_mono hpoint
      _ = ENNReal.ofReal C := by simp
  have hbound_real : (2 : ℝ) ^ m * ((ρm.prod ρm) B).toReal ≤ C := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound_enn
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_ofNat,
        ENNReal.toReal_ofReal (by positivity)] at h1
    exact h1
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hC_eq : C = (2 : ℝ) ^ m * ((M : ℝ) * (2 : ℝ) ^ (-(ε * (m : ℝ) / 2))) := by
    simp only [C]; ring
  rw [hC_eq] at hbound_real
  exact le_of_mul_le_mul_left hbound_real h2m_pos

-- Lemma 4 (Combined): Full Realizable ERM Symmetrization Bound.
theorem lemma4_symmetrization_realizable_erm {S α : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace α]
    {T m : ℕ} (hm : 1 ≤ m)
    (rules : Set (S × α → S)) (hmeas : ∀ π ∈ rules, Measurable π)
    {πStar : S × α → S} (hπStar : πStar ∈ rules)
    (ρ : Measure (S × (Fin T → α))) [IsProbabilityMeasure ρ]
    {ε : ℝ} (hε : 0 < ε) (hm_ge : 8 / ε ≤ (m : ℝ))
    {M : ℕ}
    (hM : ∀ p : (Fin m → S × (Fin T → α)) × (Fin m → S × (Fin T → α)),
      (errPatterns rules πStar p).ncard ≤ M)
    (hB : NullMeasurableSet (symmetrizationEventB rules πStar ε (T := T) (m := m))
      ((Measure.pi fun _ : Fin m => ρ).prod (Measure.pi fun _ : Fin m => ρ))) :
    let ρm : Measure (Fin m → S × (Fin T → α)) := Measure.pi fun _ : Fin m => ρ
    ∃ Aplus : Set (Fin m → S × (Fin T → α)),
      MeasurableSet Aplus ∧
      badEventA rules πStar ρ ε ⊆ Aplus ∧
      (ρm Aplus).toReal ≤
        2 * ((ρm.prod ρm) (symmetrizationEventB rules πStar ε (T := T) (m := m))).toReal ∧
      2 * ((ρm.prod ρm) (symmetrizationEventB rules πStar ε (T := T) (m := m))).toReal ≤
        2 * (M : ℝ) * (2 : ℝ) ^ (-(ε * (m : ℝ) / 2)) := by
  intro ρm
  haveI : IsProbabilityMeasure ρm := inferInstance
  haveI : IsProbabilityMeasure (ρm.prod ρm) := inferInstance
  obtain ⟨Aplus, hA_meas, hA_sub, hA_le⟩ :=
    symmetrization_step1 hm rules hmeas hπStar ρ hε hm_ge hB
  have hstep2 := symmetrization_step2 hm rules πStar ρ hM hB
  have hA_real : (ρm Aplus).toReal ≤
      2 * ((ρm.prod ρm) (symmetrizationEventB rules πStar ε (T := T) (m := m))).toReal := by
    have hne : (2 : ℝ≥0∞) * (ρm.prod ρm) (symmetrizationEventB rules πStar ε (T := T) (m := m)) ≠ ⊤ :=
      ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)
    have h1 := ENNReal.toReal_mono hne hA_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h1
    exact h1
  refine ⟨Aplus, hA_meas, hA_sub, hA_real, ?_⟩
  linarith

-- ============================================================================
-- Section 10: Main Theorem — End-to-End ERM Solves FRL-140
-- ============================================================================

-- Degenerate base case: |S| = 1 or d = 0 (m = 0, deterministic zero error).
theorem main_theorem_base_cases {S α : Type*} [Fintype S] [Nonempty S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace α]
    {T d : ℕ} (hT : 1 ≤ T)
    (rules : Set (S × α → S)) (hd : ndim rules ≤ (d : ℕ∞))
    {πStar : S × α → S} (hπStar : πStar ∈ rules)
    (ρ : Measure (S × (Fin T → α)))
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hbase : Fintype.card S ≤ 1 ∨ d = 0) :
    let m := sampleCount d (Fintype.card S) T ε δ
    m = 0 ∧
    (∃ hHat : S × (Fin T → α) → S,
      popErr ρ hHat (rollout πStar) = 0 ∧
      popErr ρ hHat (rollout πStar) ≤ ε) ∧
    (m : ℝ) ≤ polyBound (d : ℝ) (Real.log (2 * (Fintype.card S : ℝ))) ε⁻¹
      (Real.log (1 / δ)) (Real.log (2 * (T : ℝ))) ∧
    (m : ℝ) ≤ polyBound (d : ℝ) (Real.logb 2 (2 * (Fintype.card S : ℝ))) ε⁻¹
      (Real.logb 2 (1 / δ)) (Real.logb 2 (2 * (T : ℝ))) := by
  intro m
  have hm0 : m = 0 := by simp [m, sampleCount, hbase]
  have hS1 : 1 ≤ Fintype.card S := Fintype.card_pos
  have hpoly_log := sampleCount_le_polyBound_log (d := d) hS1 hT hε0 hε1 hδ0 hδ1
  have hpoly_log2 := le_trans hpoly_log (polyBound_log_le_logb_two (d := d) hS1 hT hε0 hδ0 hδ1)
  refine ⟨hm0, ?_, hpoly_log, hpoly_log2⟩
  rcases hbase with hS_le1 | hd0
  · let sStar : S := Classical.arbitrary S
    refine ⟨fun _ => sStar, ?_, ?_⟩
    · exact popErr_eq_zero_of_card_le_one hS_le1 ρ _ _
    · rw [popErr_eq_zero_of_card_le_one hS_le1 ρ _ _]; exact le_of_lt hε0
  · subst hd0
    have hsub : rules.Subsingleton := subsingleton_of_ndim_eq_zero hd
    -- Every rule in rules equals πStar, so returning rollout of the unique element in rules gives 0 error.
    have hunique : ∀ π ∈ rules, π = πStar := fun π hπ => hsub hπ hπStar
    refine ⟨rollout πStar, popErr_self ρ _, ?_⟩
    rw [popErr_self]
    exact le_of_lt hε0

-- General case: |S| >= 2 and d >= 1 (proper, non-adaptive, end-to-end ERM).
theorem main_theorem_general_case {S α : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace α]
    {T d : ℕ} (hS : 2 ≤ Fintype.card S) (hd1 : 1 ≤ d) (hT : 1 ≤ T)
    (rules : Set (S × α → S)) (hmeas : ∀ π ∈ rules, Measurable π)
    (hd : ndim rules ≤ (d : ℕ∞))
    {πStar : S × α → S} (hπStar : πStar ∈ rules)
    (ρ : Measure (S × (Fin T → α))) [IsProbabilityMeasure ρ]
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hB : let m := sampleCount d (Fintype.card S) T ε δ
          NullMeasurableSet (symmetrizationEventB rules πStar ε (T := T) (m := m))
            ((Measure.pi fun _ : Fin m => ρ).prod (Measure.pi fun _ : Fin m => ρ))) :
    let m := sampleCount d (Fintype.card S) T ε δ
    let ρm : Measure (Fin m → S × (Fin T → α)) := Measure.pi fun _ : Fin m => ρ
    1 ≤ m ∧
    (∃ G : Set (Fin m → S × (Fin T → α)),
      MeasurableSet G ∧
      1 - δ < (ρm G).toReal ∧
      (∀ D ∈ G, ∀ πHat ∈ rules,
        (∀ i : Fin m, rollout πHat (D i) = rollout πStar (D i)) →
        popErr ρ (rollout πHat) (rollout πStar) ≤ ε)) ∧
    (∀ D : Fin m → S × (Fin T → α), ∃ πHat ∈ rules,
      ∀ i : Fin m, rollout πHat (D i) = rollout πStar (D i)) ∧
    (m : ℝ) ≤ polyBound (d : ℝ) (Real.log (2 * (Fintype.card S : ℝ))) ε⁻¹
      (Real.log (1 / δ)) (Real.log (2 * (T : ℝ))) ∧
    (m : ℝ) ≤ polyBound (d : ℝ) (Real.logb 2 (2 * (Fintype.card S : ℝ))) ε⁻¹
      (Real.logb 2 (1 / δ)) (Real.logb 2 (2 * (T : ℝ))) := by
  intro m ρm
  haveI : IsProbabilityMeasure ρm := inferInstance
  have hm_pos : 1 ≤ m := sampleCount_pos hd1 hS hT hε0 hε1 hδ0 hδ1
  have hm_ge : 8 / ε ≤ (m : ℝ) := sampleCount_ge_eight_div_eps hd1 hS hT hε0 hε1 hδ0 hδ1
  have hM : ∀ p : (Fin m → S × (Fin T → α)) × (Fin m → S × (Fin T → α)),
      (errPatterns rules πStar p).ncard ≤ (2 * m * T * Fintype.card S ^ 3) ^ d := by
    intro p
    calc
      (errPatterns rules πStar p).ncard
          ≤ (rolloutPatterns rules (concatDouble p)).ncard :=
            ncard_errPatterns_le_rolloutPatterns rules πStar p
      _ ≤ (2 * m * T * Fintype.card S ^ 3) ^ d :=
            ncard_rolloutPatterns_le_pow rules hS hT (by omega) hd (concatDouble p)
  obtain ⟨Aplus, hA_meas, hA_sub, hA_le1, hA_le2⟩ :=
    lemma4_symmetrization_realizable_erm hm_pos rules hmeas hπStar ρ hε0 hm_ge hM hB
  have hrhs_lt : 2 * ((2 * (m : ℝ) * (T : ℝ) * (Fintype.card S : ℝ) ^ 3) ^ d) *
      (2 : ℝ) ^ (-(ε * (m : ℝ) / 2)) < δ :=
    symmetrization_rhs_lt_delta hd1 hS hT hε0 hε1 hδ0 hδ1
  have hA_lt_δ : (ρm Aplus).toReal < δ := by
    have hcast : (((2 * m * T * Fintype.card S ^ 3) ^ d : ℕ) : ℝ) =
        (2 * (m : ℝ) * (T : ℝ) * (Fintype.card S : ℝ) ^ 3) ^ d := by
      push_cast; rfl
    rw [hcast] at hA_le2
    linarith
  have hS1 : 1 ≤ Fintype.card S := by omega
  have hpoly_log := sampleCount_le_polyBound_log (d := d) hS1 hT hε0 hε1 hδ0 hδ1
  have hpoly_log2 := le_trans hpoly_log (polyBound_log_le_logb_two (d := d) hS1 hT hε0 hδ0 hδ1)
  refine ⟨hm_pos, ⟨Aplusᶜ, hA_meas.compl, ?_, ?_⟩, ?_, hpoly_log, hpoly_log2⟩
  · have hsum_meas : ρm Aplus + ρm Aplusᶜ = 1 := by
      rw [measure_add_measure_compl hA_meas, measure_univ]
    have hsum_real : (ρm Aplus).toReal + (ρm Aplusᶜ).toReal = 1 := by
      have h1 := congr_arg ENNReal.toReal hsum_meas
      rw [ENNReal.toReal_add (measure_ne_top ρm Aplus) (measure_ne_top ρm Aplusᶜ),
          ENNReal.toReal_one] at h1
      exact h1
    linarith
  · intro D hDG πHat hπHat hcons
    by_contra hgt
    push_neg at hgt
    have hLD0 : empErr πHat πStar D = 0 :=
      (empErr_eq_zero_iff (by omega) πHat πStar D).mpr hcons
    have hDA : D ∈ badEventA rules πStar ρ ε := ⟨πHat, hπHat, hLD0, hgt⟩
    exact hDG (hA_sub hDA)
  · intro D
    exact ⟨πStar, hπStar, fun _ => rfl⟩

-- Zero-step remark (T = 0): returning s_0 achieves zero error deterministically with n_s = n_q = 0.
theorem main_theorem_zero_horizon {S α : Type*} [MeasurableSpace S] [MeasurableSpace α]
    (πStar : S × α → S) (ρ : Measure (S × (Fin 0 → α))) {ε : ℝ} (hε : 0 < ε) :
    popErr ρ (fun x : S × (Fin 0 → α) => x.1) (rollout πStar) = 0 ∧
    popErr ρ (fun x : S × (Fin 0 → α) => x.1) (rollout πStar) ≤ ε := by
  refine ⟨popErr_rollout_zero ρ πStar, ?_⟩
  rw [popErr_rollout_zero]
  exact le_of_lt hε

end FrontierRL.LongComputation140

namespace FrontierRL.LongComputation140

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

-- ============================================================================
-- Section 11: Measurable Projection Theorem (Cohn Prop. 8.4.4 / Choquet)
-- ============================================================================

-- Compact metrizable interval K = [0, 1] as a subtype of R.
abbrev UnitIcc : Type := Set.Icc (0 : ℝ) 1

-- Explicit continuous measurable embedding R -> [0, 1] via x |-> (1 + x / (1 + |x|)) / 2.
noncomputable def realToUnitIcc (x : ℝ) : UnitIcc :=
  ⟨(1 + x / (1 + |x|)) / 2, by
    have hden : (0 : ℝ) < 1 + |x| := by positivity
    have hlt1 : x / (1 + |x|) < 1 := by
      rw [div_lt_one hden]
      linarith [le_abs_self x]
    have hgt1 : -1 < x / (1 + |x|) := by
      rw [lt_div_iff₀ hden]
      linarith [neg_le_abs x]
    constructor <;> linarith⟩

noncomputable def unitIccToReal (y : UnitIcc) : ℝ :=
  (2 * y.1 - 1) / (1 - |2 * y.1 - 1|)

lemma realToUnitIcc_mem_open (x : ℝ) :
    0 < (realToUnitIcc x).1 ∧ (realToUnitIcc x).1 < 1 := by
  simp only [realToUnitIcc]
  have hden : (0 : ℝ) < 1 + |x| := by positivity
  have hlt1 : x / (1 + |x|) < 1 := (div_lt_one hden).mpr (by linarith [le_abs_self x])
  have hgt1 : -1 < x / (1 + |x|) := (lt_div_iff₀ hden).mpr (by linarith [neg_le_abs x])
  constructor <;> linarith

lemma unitIccToReal_left_inv (x : ℝ) : unitIccToReal (realToUnitIcc x) = x := by
  simp only [unitIccToReal, realToUnitIcc]
  have hden : (0 : ℝ) < 1 + |x| := by positivity
  have ht : 2 * ((1 + x / (1 + |x|)) / 2) - 1 = x / (1 + |x|) := by ring
  rw [ht, abs_div, abs_of_pos hden]
  have hsub : 1 - |x| / (1 + |x|) = 1 / (1 + |x|) := by
    field_simp
    ring
  rw [hsub]
  field_simp

lemma realToUnitIcc_right_inv {y : UnitIcc} (hy0 : 0 < y.1) (hy1 : y.1 < 1) :
    realToUnitIcc (unitIccToReal y) = y := by
  apply Subtype.ext
  simp only [realToUnitIcc, unitIccToReal]
  set t : ℝ := 2 * y.1 - 1
  have ht_abs : |t| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  have h1t : (0 : ℝ) < 1 - |t| := by linarith
  have habs_x : |t / (1 - |t|)| = |t| / (1 - |t|) := by
    rw [abs_div, abs_of_pos h1t]
  rw [habs_x]
  have hden : 1 + |t| / (1 - |t|) = 1 / (1 - |t|) := by
    field_simp
    ring
  rw [hden]
  have hdiv : t / (1 - |t|) / (1 / (1 - |t|)) = t := by
    field_simp
  rw [hdiv]
  simp only [t]
  ring

lemma measurableEmbedding_realToUnitIcc : MeasurableEmbedding realToUnitIcc := by
  have hinj : Function.Injective realToUnitIcc :=
    Function.LeftInverse.injective unitIccToReal_left_inv
  have hcont : Continuous realToUnitIcc := by
    refine Continuous.subtype_mk ?_ _
    refine (continuous_const.add (continuous_id.div (continuous_const.add continuous_abs)
      fun x => by positivity)).div_const 2
  have hinv_meas : Measurable unitIccToReal := by
    unfold unitIccToReal
    have h1 : Measurable (fun y : UnitIcc => 2 * y.1 - 1) :=
      (measurable_const.mul continuous_subtype_val.measurable).sub measurable_const
    exact h1.div (measurable_const.sub (continuous_abs.measurable.comp h1))
  refine ⟨hinj, hcont.measurable, ?_⟩
  intro s hs
  let openU : Set UnitIcc := {y | 0 < y.1 ∧ y.1 < 1}
  have hopenU : IsOpen openU :=
    (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  have himg : realToUnitIcc '' s = openU ∩ unitIccToReal ⁻¹' s := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨realToUnitIcc_mem_open x, ?_⟩
      change unitIccToReal (realToUnitIcc x) ∈ s
      rwa [unitIccToReal_left_inv]
    · rintro ⟨⟨hy0, hy1⟩, hys⟩
      refine ⟨unitIccToReal y, hys, realToUnitIcc_right_inv hy0 hy1⟩
  rw [himg]
  exact hopenU.measurableSet.inter (hs.preimage hinv_meas)

-- Compact paving on UnitIcc x Y: finite unions of F x G (F closed in [0,1], G measurable in Y).
def CompactPaving {Y : Type*} [MeasurableSpace Y] (A : Set (UnitIcc × Y)) : Prop :=
  ∃ (n : ℕ) (F : Fin n → Set UnitIcc) (G : Fin n → Set Y),
    (∀ i, IsClosed (F i)) ∧ (∀ i, MeasurableSet (G i)) ∧
    A = ⋃ i : Fin n, F i ×ˢ G i

lemma compactPaving_empty {Y : Type*} [MeasurableSpace Y] :
    CompactPaving (∅ : Set (UnitIcc × Y)) :=
  ⟨0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp⟩

lemma compactPaving_rect {Y : Type*} [MeasurableSpace Y]
    {F : Set UnitIcc} {G : Set Y} (hF : IsClosed F) (hG : MeasurableSet G) :
    CompactPaving (F ×ˢ G) :=
  ⟨1, fun _ => F, fun _ => G, fun _ => hF, fun _ => hG, by ext ⟨x, y⟩; simp⟩

lemma compactPaving_univ {Y : Type*} [MeasurableSpace Y] :
    CompactPaving (Set.univ : Set (UnitIcc × Y)) := by
  simpa [Set.univ_prod_univ] using compactPaving_rect (Y := Y) isClosed_univ MeasurableSet.univ

lemma compactPaving_union {Y : Type*} [MeasurableSpace Y]
    {A B : Set (UnitIcc × Y)} (hA : CompactPaving A) (hB : CompactPaving B) :
    CompactPaving (A ∪ B) := by
  rcases hA with ⟨n, F₁, G₁, hF₁, hG₁, rfl⟩
  rcases hB with ⟨m, F₂, G₂, hF₂, hG₂, rfl⟩
  refine ⟨n + m, Fin.addCases F₁ F₂, Fin.addCases G₁ G₂, ?_, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun a => by simpa [Fin.addCases_left] using hF₁ a)
      (fun b => by simpa [Fin.addCases_right] using hF₂ b) i
  · intro i
    refine Fin.addCases (fun a => by simpa [Fin.addCases_left] using hG₁ a)
      (fun b => by simpa [Fin.addCases_right] using hG₂ b) i
  · ext ⟨x, y⟩
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_prod]
    constructor
    · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
      · exact ⟨Fin.castAdd m i, by simpa [Fin.addCases_left] using hi⟩
      · exact ⟨Fin.natAdd n j, by simpa [Fin.addCases_right] using hj⟩
    · rintro ⟨k, hk⟩
      refine Fin.addCases (fun i hi => Or.inl ⟨i, by simpa [Fin.addCases_left] using hi⟩)
        (fun j hj => Or.inr ⟨j, by simpa [Fin.addCases_right] using hj⟩) k hk

lemma compactPaving_inter {Y : Type*} [MeasurableSpace Y]
    {A B : Set (UnitIcc × Y)} (hA : CompactPaving A) (hB : CompactPaving B) :
    CompactPaving (A ∩ B) := by
  rcases hA with ⟨n, F₁, G₁, hF₁, hG₁, rfl⟩
  rcases hB with ⟨m, F₂, G₂, hF₂, hG₂, rfl⟩
  let e : Fin (n * m) ≃ Fin n × Fin m := finProdFinEquiv.symm
  refine ⟨n * m, fun k => F₁ (e k).1 ∩ F₂ (e k).2, fun k => G₁ (e k).1 ∩ G₂ (e k).2,
    fun k => (hF₁ _).inter (hF₂ _), fun k => (hG₁ _).inter (hG₂ _), ?_⟩
  ext ⟨x, y⟩
  simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_prod]
  constructor
  · rintro ⟨⟨i, hxi, hyi⟩, ⟨j, hxj, hyj⟩⟩
    refine ⟨e.symm (i, j), ?_⟩
    simp [hxi, hxj, hyi, hyj]
  · rintro ⟨k, ⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    exact ⟨⟨(e k).1, hx1, hy1⟩, ⟨(e k).2, hx2, hy2⟩⟩

lemma compactPaving_finset_biUnion {ι Y : Type*} [MeasurableSpace Y]
    (s : Finset ι) (f : ι → Set (UnitIcc × Y)) (hf : ∀ i ∈ s, CompactPaving (f i)) :
    CompactPaving (⋃ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using compactPaving_empty (Y := Y)
  | insert a t ha ih =>
    have h1 : (⋃ i ∈ insert a t, f i) = f a ∪ ⋃ i ∈ t, f i := by
      ext x; simp
    rw [h1]
    exact compactPaving_union (hf a (Finset.mem_insert_self a t))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma compactPaving_finset_biInter {ι Y : Type*} [MeasurableSpace Y]
    (s : Finset ι) (f : ι → Set (UnitIcc × Y)) (hf : ∀ i ∈ s, CompactPaving (f i)) :
    CompactPaving (⋂ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using compactPaving_univ (Y := Y)
  | insert a t ha ih =>
    have h1 : (⋂ i ∈ insert a t, f i) = f a ∩ ⋂ i ∈ t, f i := by
      ext x; simp
    rw [h1]
    exact compactPaving_inter (hf a (Finset.mem_insert_self a t))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma compactPaving_measurableSet_snd {Y : Type*} [MeasurableSpace Y]
    {A : Set (UnitIcc × Y)} (hA : CompactPaving A) :
    MeasurableSet (Prod.snd '' A) := by
  classical
  rcases hA with ⟨n, F, G, _, hG, rfl⟩
  have heq : Prod.snd '' (⋃ i : Fin n, F i ×ˢ G i) =
      ⋃ i : Fin n, if (F i).Nonempty then G i else ∅ := by
    ext y
    simp only [Set.mem_image, Set.mem_iUnion, Set.mem_prod, Prod.exists]
    constructor
    · rintro ⟨x, y', ⟨i, hxi, hyi⟩, rfl⟩
      refine ⟨i, ?_⟩
      have hne : (F i).Nonempty := ⟨x, hxi⟩
      simp [hne, hyi]
    · rintro ⟨i, hi⟩
      by_cases hne : (F i).Nonempty
      · simp only [if_pos hne] at hi
        rcases hne with ⟨x, hx⟩
        exact ⟨x, y, ⟨i, hx, hi⟩, rfl⟩
      · simp [hne] at hi
  rw [heq]
  exact MeasurableSet.iUnion fun i => by
    by_cases hne : (F i).Nonempty
    · simp [hne, hG i]
    · simp [hne]

lemma compactPaving_isClosed_slice {Y : Type*} [MeasurableSpace Y]
    {A : Set (UnitIcc × Y)} (hA : CompactPaving A) (y : Y) :
    IsClosed {x : UnitIcc | (x, y) ∈ A} := by
  classical
  rcases hA with ⟨n, F, G, hF, _, rfl⟩
  have heq : {x : UnitIcc | (x, y) ∈ ⋃ i : Fin n, F i ×ˢ G i} =
      ⋃ i : Fin n, if y ∈ G i then F i else ∅ := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_prod]
    constructor
    · rintro ⟨i, hxi, hyi⟩
      exact ⟨i, by simp [hyi, hxi]⟩
    · rintro ⟨i, hi⟩
      by_cases hyi : y ∈ G i
      · simp only [if_pos hyi] at hi
        exact ⟨i, hi, hyi⟩
      · simp [hyi] at hi
  rw [heq]
  exact isClosed_iUnion_of_finite fun i => by
    by_cases hyi : y ∈ G i
    · simp [hyi, hF i]
    · simp [hyi]

-- Key compactness lemma: projection commutes with decreasing intersection of CompactPaving sets.
lemma compactPaving_snd_iInter {Y : Type*} [MeasurableSpace Y]
    {A : ℕ → Set (UnitIcc × Y)} (hA : ∀ n, CompactPaving (A n)) (hanti : Antitone A) :
    Prod.snd '' (⋂ n, A n) = ⋂ n, Prod.snd '' (A n) := by
  apply Set.Subset.antisymm (Set.image_iInter_subset A Prod.snd)
  intro y hy
  simp only [Set.mem_iInter, Set.mem_image, Prod.exists] at hy
  let C : ℕ → Set UnitIcc := fun n => {x | (x, y) ∈ A n}
  have hC_anti : ∀ n, C (n + 1) ⊆ C n := fun n x hx => hanti (Nat.le_succ n) hx
  have hC_ne : ∀ n, (C n).Nonempty := fun n => by
    rcases hy n with ⟨x, y', hxy, rfl⟩
    exact ⟨x, hxy⟩
  have hC_closed : ∀ n, IsClosed (C n) := fun n => compactPaving_isClosed_slice (hA n) y
  have hC_compact : IsCompact (C 0) := (hC_closed 0).isCompact
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    C hC_anti hC_ne hC_compact hC_closed
  refine ⟨(x, y), ?_, rfl⟩
  rw [Set.mem_iInter]
  intro n
  exact Set.mem_iInter.mp hx n

-- Suslin schemes over CompactPaving.
def IsSuslinPaving {Y : Type*} [MeasurableSpace Y] (E : Set (UnitIcc × Y)) : Prop :=
  ∃ A : ∀ n : ℕ, (Fin n → ℕ) → Set (UnitIcc × Y),
    (∀ n s, CompactPaving (A n s)) ∧
    E = ⋃ α : ℕ → ℕ, ⋂ n : ℕ, A n (fun i : Fin n => α i.1)

lemma isSuslinPaving_of_compactPaving {Y : Type*} [MeasurableSpace Y]
    {P : Set (UnitIcc × Y)} (hP : CompactPaving P) : IsSuslinPaving P := by
  refine ⟨fun _ _ => P, fun _ _ => hP, ?_⟩
  ext x
  simp

-- Regularize any Suslin scheme to be prefix-monotone: A (n + 1) s <= A n (s|_{0..n-1}).
lemma isSuslinPaving_regular {Y : Type*} [MeasurableSpace Y]
    {E : Set (UnitIcc × Y)} (hE : IsSuslinPaving E) :
    ∃ A : ∀ n : ℕ, (Fin n → ℕ) → Set (UnitIcc × Y),
      (∀ n s, CompactPaving (A n s)) ∧
      (∀ n (s : Fin (n + 1) → ℕ), A (n + 1) s ⊆ A n (fun i => s i.castSucc)) ∧
      E = ⋃ α : ℕ → ℕ, ⋂ n : ℕ, A n (fun i : Fin n => α i.1) := by
  rcases hE with ⟨A, hA, rfl⟩
  let A' : ∀ n : ℕ, (Fin n → ℕ) → Set (UnitIcc × Y) :=
    fun n s => ⋂ k ∈ (Finset.univ : Finset (Fin (n + 1))),
      A k.1 (fun i : Fin k.1 => s ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.lt_succ_iff.mp k.2)⟩)
  refine ⟨A', ?_, ?_, ?_⟩
  · intro n s
    exact compactPaving_finset_biInter Finset.univ _ fun k _ => hA k.1 _
  · intro n s x hx
    simp only [A', Set.mem_iInter, Finset.mem_univ, true_implies] at hx ⊢
    intro k
    exact hx k.castSucc
  · ext x
    simp only [A', Set.mem_iUnion, Set.mem_iInter, Finset.mem_univ, true_implies]
    constructor
    · rintro ⟨α, hα⟩
      refine ⟨α, fun n k => ?_⟩
      exact hα k.1
    · rintro ⟨α, hα⟩
      refine ⟨α, fun n => ?_⟩
      exact hα n (Fin.last n)

-- Closure of IsSuslinPaving under countable unions.
lemma isSuslinPaving_iUnion {Y : Type*} [MeasurableSpace Y]
    {E : ℕ → Set (UnitIcc × Y)} (hE : ∀ k, IsSuslinPaving (E k)) :
    IsSuslinPaving (⋃ k, E k) := by
  choose A hAp hAeq using hE
  let B : ∀ n : ℕ, (Fin n → ℕ) → Set (UnitIcc × Y)
    | 0, _ => Set.univ
    | n + 1, s => A (s 0) n (fun i => s i.succ)
  refine ⟨B, ?_, ?_⟩
  · intro n s
    cases n with
    | zero => exact compactPaving_univ
    | succ n => exact hAp (s 0) n _
  · ext x
    simp only [Set.mem_iUnion, Set.mem_iInter]
    constructor
    · rintro ⟨k, hk⟩
      rw [hAeq k] at hk
      simp only [Set.mem_iUnion, Set.mem_iInter] at hk
      rcases hk with ⟨β, hβ⟩
      let α : ℕ → ℕ := fun j => match j with | 0 => k | m + 1 => β m
      refine ⟨α, fun n => ?_⟩
      cases n with
      | zero => trivial
      | succ n => exact hβ n
    · rintro ⟨α, hα⟩
      refine ⟨α 0, ?_⟩
      rw [hAeq (α 0)]
      simp only [Set.mem_iUnion, Set.mem_iInter]
      refine ⟨fun j => α (j + 1), fun n => ?_⟩
      exact hα (n + 1)

-- Helper: Nat.pair k is strictly increasing in its second argument.
lemma nat_pair_lt_pair_right (k : ℕ) {i m : ℕ} (him : i < m) :
    Nat.pair k i < Nat.pair k m := by
  unfold Nat.pair
  by_cases h1 : k < i
  · have h2 : k < m := lt_trans h1 him
    simp only [if_pos h1, if_pos h2]
    nlinarith
  · by_cases h2 : k < m
    · simp only [if_neg h1, if_pos h2]
      nlinarith
    · simp only [if_neg h1, if_neg h2]
      omega

-- Closure of IsSuslinPaving under countable intersections.
lemma isSuslinPaving_iInter {Y : Type*} [MeasurableSpace Y]
    {E : ℕ → Set (UnitIcc × Y)} (hE : ∀ k, IsSuslinPaving (E k)) :
    IsSuslinPaving (⋂ k, E k) := by
  choose A hAp hAeq using hE
  let B : ∀ n : ℕ, (Fin n → ℕ) → Set (UnitIcc × Y)
    | 0, _ => Set.univ
    | n + 1, s =>
      let km := Nat.unpair n
      A km.1 km.2 (fun i : Fin km.2 =>
        s ⟨Nat.pair km.1 i.1, by
          have hlt : Nat.pair km.1 i.1 < Nat.pair km.1 km.2 :=
            nat_pair_lt_pair_right km.1 i.2
          rw [Nat.pair_unpair n] at hlt
          omega⟩)
  refine ⟨B, ?_, ?_⟩
  · intro n s
    cases n with
    | zero => exact compactPaving_univ
    | succ n => exact hAp (Nat.unpair n).1 (Nat.unpair n).2 _
  · ext x
    simp only [Set.mem_iInter, Set.mem_iUnion]
    constructor
    · intro hx
      have hhex : ∀ k, ∃ β : ℕ → ℕ, ∀ m, x ∈ A k m (fun i : Fin m => β i.1) := by
        intro k
        have hxk := hx k
        rw [hAeq k] at hxk
        simpa [Set.mem_iUnion, Set.mem_iInter] using hxk
      choose β hβ using hhex
      let α : ℕ → ℕ := fun t => β (Nat.unpair t).1 (Nat.unpair t).2
      refine ⟨α, fun n => ?_⟩
      cases n with
      | zero => trivial
      | succ n =>
        simp only [B, α]
        have hfun : (fun i : Fin (Nat.unpair n).2 =>
            β (Nat.unpair (Nat.pair (Nat.unpair n).1 i.1)).1
              (Nat.unpair (Nat.pair (Nat.unpair n).1 i.1)).2) =
            (fun i : Fin (Nat.unpair n).2 => β (Nat.unpair n).1 i.1) := by
          funext i
          rw [Nat.unpair_pair]
        rw [hfun]
        exact hβ (Nat.unpair n).1 (Nat.unpair n).2
    · rintro ⟨α, hα⟩ k
      rw [hAeq k]
      simp only [Set.mem_iUnion, Set.mem_iInter]
      refine ⟨fun j => α (Nat.pair k j), fun m => ?_⟩
      have hstep := hα (Nat.pair k m + 1)
      dsimp only [B] at hstep
      revert hstep
      rw [Nat.unpair_pair]
      intro hstep
      exact hstep

-- Every product-measurable set in UnitIcc x Y is Suslin over CompactPaving.
lemma measurableSet_isSuslinPaving {Y : Type*} [MeasurableSpace Y]
    {E : Set (UnitIcc × Y)} (hE : MeasurableSet E) : IsSuslinPaving E := by
  let mS : MeasurableSpace (UnitIcc × Y) :=
    { MeasurableSet' := fun A => IsSuslinPaving A ∧ IsSuslinPaving Aᶜ
      measurableSet_empty := ⟨isSuslinPaving_of_compactPaving compactPaving_empty, by
        simpa using isSuslinPaving_of_compactPaving (compactPaving_univ (Y := Y))⟩
      measurableSet_compl := fun _ h => ⟨h.2, by simpa using h.1⟩
      measurableSet_iUnion := fun f hf =>
        ⟨isSuslinPaving_iUnion fun n => (hf n).1, by
          rw [Set.compl_iUnion]
          exact isSuslinPaving_iInter fun n => (hf n).2⟩ }
  have hle : Prod.instMeasurableSpace ≤ mS := by
    change MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace UnitIcc) ⊔
      MeasurableSpace.comap Prod.snd (inferInstance : MeasurableSpace Y) ≤ mS
    refine sup_le ?_ ?_
    · rw [MeasurableSpace.comap_le_iff_le_map]
      rw [BorelSpace.measurable_eq (α := UnitIcc), borel_eq_generateFrom_isClosed]
      refine MeasurableSpace.generateFrom_le ?_
      intro F hF
      change IsSuslinPaving (Prod.fst ⁻¹' F) ∧ IsSuslinPaving (Prod.fst ⁻¹' F)ᶜ
      have hpre : Prod.fst ⁻¹' F = F ×ˢ (Set.univ : Set Y) := by ext ⟨x, y⟩; simp
      have hpreC : (Prod.fst ⁻¹' F)ᶜ = Fᶜ ×ˢ (Set.univ : Set Y) := by ext ⟨x, y⟩; simp
      rw [hpreC, hpre]
      refine ⟨isSuslinPaving_of_compactPaving (compactPaving_rect hF MeasurableSet.univ), ?_⟩
      by_cases hFne : F.Nonempty
      · let C : ℕ → Set UnitIcc := fun n => {x | 1 / ((n : ℝ) + 1) ≤ Metric.infDist x F}
        have hC_closed : ∀ n, IsClosed (C n) := fun n =>
          isClosed_le continuous_const (Metric.continuous_infDist_pt F)
        have hFc_eq : Fᶜ ×ˢ (Set.univ : Set Y) = ⋃ n : ℕ, C n ×ˢ (Set.univ : Set Y) := by
          ext ⟨x, y⟩
          simp only [Set.mem_prod, Set.mem_compl_iff, Set.mem_univ, and_true, Set.mem_iUnion, C,
            Set.mem_setOf_eq]
          constructor
          · intro hx
            have hpos : 0 < Metric.infDist x F := by
              by_contra hle0
              push_neg at hle0
              have h0 : Metric.infDist x F = 0 := le_antisymm hle0 Metric.infDist_nonneg
              exact hx ((hF.mem_iff_infDist_zero hFne).mpr h0)
            obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
            exact ⟨n, le_of_lt hn⟩
          · rintro ⟨n, hn⟩ hxF
            have h0 : Metric.infDist x F = 0 := Metric.infDist_zero_of_mem hxF
            have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            linarith
        rw [hFc_eq]
        exact isSuslinPaving_iUnion fun n =>
          isSuslinPaving_of_compactPaving (compactPaving_rect (hC_closed n) MeasurableSet.univ)
      · rw [Set.not_nonempty_iff_eq_empty.mp hFne, Set.compl_empty]
        exact isSuslinPaving_of_compactPaving (compactPaving_rect isClosed_univ MeasurableSet.univ)
    · rw [MeasurableSpace.comap_le_iff_le_map]
      intro G hG
      change IsSuslinPaving (Prod.snd ⁻¹' G) ∧ IsSuslinPaving (Prod.snd ⁻¹' G)ᶜ
      have hpre : Prod.snd ⁻¹' G = (Set.univ : Set UnitIcc) ×ˢ G := by ext ⟨x, y⟩; simp
      have hpreC : (Prod.snd ⁻¹' G)ᶜ = (Set.univ : Set UnitIcc) ×ˢ Gᶜ := by ext ⟨x, y⟩; simp
      rw [hpreC, hpre]
      exact ⟨isSuslinPaving_of_compactPaving (compactPaving_rect isClosed_univ hG),
        isSuslinPaving_of_compactPaving (compactPaving_rect isClosed_univ hG.compl)⟩
  exact (hle E hE).1

-- Choquet Capacitability Theorem for Suslin schemes over CompactPaving.
def boundedSuslin {Y : Type*} (A : ∀ n : ℕ, (Fin n → ℕ) → Set (UnitIcc × Y))
    {n : ℕ} (b : Fin n → ℕ) : Set (UnitIcc × Y) :=
  ⋃ (α : ℕ → ℕ) (_ : ∀ i : Fin n, α i.1 ≤ b i), ⋂ k : ℕ, A k (fun j : Fin k => α j.1)

lemma boundedSuslin_eq_iUnion_snoc {Y : Type*}
    (A : ∀ n : ℕ, (Fin n → ℕ) → Set (UnitIcc × Y)) {n : ℕ} (b : Fin n → ℕ) :
    boundedSuslin A b = ⋃ m : ℕ, boundedSuslin A (Fin.snoc b m) := by
  ext x
  simp only [boundedSuslin, Set.mem_iUnion, Set.mem_iInter]
  constructor
  · rintro ⟨α, hα, hx⟩
    refine ⟨α n, α, fun i => ?_, hx⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [Fin.snoc_last]
    · simp only [Fin.snoc_castSucc, Fin.coe_castSucc]
      exact hα j
  · rintro ⟨m, α, hα, hx⟩
    refine ⟨α, fun j => ?_, hx⟩
    have hj := hα j.castSucc
    simpa [Fin.snoc_castSucc] using hj

lemma boundedSuslin_snoc_mono {Y : Type*}
    (A : ∀ n : ℕ, (Fin n → ℕ) → Set (UnitIcc × Y)) {n : ℕ} (b : Fin n → ℕ) :
    Monotone (fun m : ℕ => boundedSuslin A (Fin.snoc b m)) := by
  intro m₁ m₂ hm x hx
  simp only [boundedSuslin, Set.mem_iUnion, Set.mem_iInter] at hx ⊢
  rcases hx with ⟨α, hα, hx⟩
  refine ⟨α, fun i => ?_, hx⟩
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have hlast := hα (Fin.last n)
    simp only [Fin.snoc_last, Fin.val_last] at hlast ⊢
    exact le_trans hlast hm
  · have hj := hα j.castSucc
    simpa [Fin.snoc_castSucc] using hj

-- Prefix monotonicity iterated from depth m down to depth k <= m.
lemma prefix_mono_le {Y : Type*} {A : ∀ n : ℕ, (Fin n → ℕ) → Set (UnitIcc × Y)}
    (hmono : ∀ n (s : Fin (n + 1) → ℕ), A (n + 1) s ⊆ A n (fun i => s i.castSucc)) :
    ∀ {k m : ℕ} (hkm : k ≤ m) (s : Fin m → ℕ),
      A m s ⊆ A k (fun i : Fin k => s ⟨i.1, Nat.lt_of_lt_of_le i.2 hkm⟩) := by
  intro k m hkm
  induction m with
  | zero =>
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkm
    subst hk0
    intro s x hx
    convert hx using 2
  | succ m ih =>
    intro s
    by_cases hkm' : k = m + 1
    · subst hkm'
      intro x hx
      convert hx using 2
    · have hle : k ≤ m := by omega
      have h1 := hmono m s
      have h2 := ih hle (fun i : Fin m => s i.castSucc)
      exact h1.trans h2

-- Koenig's lemma for finitely-bounded Suslin schemes.
lemma koenig_suslin_subset {Y : Type*}
    {A : ∀ n : ℕ, (Fin n → ℕ) → Set (UnitIcc × Y)}
    (hmono : ∀ n (s : Fin (n + 1) → ℕ), A (n + 1) s ⊆ A n (fun i => s i.castSucc))
    (bSeq : ℕ → ℕ) {x : UnitIcc × Y}
    (hx : ∀ n : ℕ, ∃ s : Fin n → ℕ, (∀ i : Fin n, s i ≤ bSeq i.1) ∧ x ∈ A n s) :
    x ∈ ⋃ α : ℕ → ℕ, ⋂ n : ℕ, A n (fun i : Fin n => α i.1) := by
  let Ext : ∀ n : ℕ, (Fin n → ℕ) → Prop :=
    fun n s => ∀ m : ℕ, ∀ hnm : n ≤ m,
      ∃ t : Fin m → ℕ, (∀ i : Fin m, t i ≤ bSeq i.1) ∧
        (∀ i : Fin n, t ⟨i.1, Nat.lt_of_lt_of_le i.2 hnm⟩ = s i) ∧ x ∈ A m t
  have hExt0 : Ext 0 Fin.elim0 := by
    intro m _
    obtain ⟨t, ht_le, hxt⟩ := hx m
    exact ⟨t, ht_le, fun i => Fin.elim0 i, hxt⟩
  have hExt_step : ∀ n (s : Fin n → ℕ), Ext n s →
      ∃ c : ℕ, c ≤ bSeq n ∧ Ext (n + 1) (Fin.snoc (α := fun _ => ℕ) s c) := by
    intro n s hs
    by_contra hno
    push_neg at hno
    have hbad : ∀ c : Fin (bSeq n + 1),
        ∃ m : ℕ, ∃ hnm : n + 1 ≤ m, ¬ ∃ t : Fin m → ℕ, (∀ i : Fin m, t i ≤ bSeq i.1) ∧
          (∀ i : Fin (n + 1), t ⟨i.1, Nat.lt_of_lt_of_le i.2 hnm⟩ =
            (Fin.snoc (α := fun _ => ℕ) s c.1) i) ∧ x ∈ A m t := by
      intro c
      have hnc := hno c.1 (Nat.lt_succ_iff.mp c.2)
      unfold Ext at hnc
      push_neg at hnc
      rcases hnc with ⟨m, hnm, hnot⟩
      refine ⟨m, hnm, ?_⟩
      rintro ⟨t, ht1, ht2, ht3⟩
      exact hnot t ht1 ht2 ht3
    choose m_of hm_ge hm_bad using hbad
    let M : ℕ := max (n + 1) (Finset.univ.sup m_of)
    have hMn : n ≤ M := le_trans (Nat.le_succ n) (le_max_left _ _)
    obtain ⟨t, ht_le, ht_ext, hxt⟩ := hs M hMn
    let cVal : ℕ := t ⟨n, by omega⟩
    have hc_le : cVal ≤ bSeq n := ht_le ⟨n, by omega⟩
    let cFin : Fin (bSeq n + 1) := ⟨cVal, Nat.lt_succ_of_le hc_le⟩
    have hm_le_M : m_of cFin ≤ M :=
      le_trans (Finset.le_sup (f := m_of) (Finset.mem_univ cFin)) (le_max_right _ _)
    let t' : Fin (m_of cFin) → ℕ :=
      fun i => t ⟨i.1, Nat.lt_of_lt_of_le i.2 hm_le_M⟩
    apply hm_bad cFin
    refine ⟨t', fun i => ht_le _, fun i => ?_, prefix_mono_le hmono hm_le_M t hxt⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last, t', cFin, cVal, Fin.val_last]
    · simp only [Fin.snoc_castSucc, t', Fin.coe_castSucc]
      exact ht_ext j
  -- Recursively construct the infinite branch alpha.
  let State : ℕ → Type := fun n => {s : Fin n → ℕ // Ext n s}
  let next : ∀ n, State n → State (n + 1) := fun n st =>
    let c := Classical.choose (hExt_step n st.1 st.2)
    have hc := Classical.choose_spec (hExt_step n st.1 st.2)
    ⟨Fin.snoc (α := fun _ => ℕ) st.1 c, hc.2⟩
  let seq : ∀ n, State n := Nat.rec ⟨Fin.elim0, hExt0⟩ next
  let α : ℕ → ℕ := fun i => (seq (i + 1)).1 (Fin.last i)
  have hseq_eq : ∀ n (i : Fin n), (seq n).1 i = α i.1 := by
    intro n
    induction n with
    | zero => intro i; exact Fin.elim0 i
    | succ n ih =>
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rfl
      · change (Fin.snoc (α := fun _ => ℕ) (seq n).1 _) j.castSucc = α j.1
        rw [Fin.snoc_castSucc]
        exact ih j
  simp only [Set.mem_iUnion, Set.mem_iInter]
  refine ⟨α, fun n => ?_⟩
  obtain ⟨t, _, ht_eq, hxt⟩ := (seq n).2 n le_rfl
  have hteq : t = fun i : Fin n => α i.1 := by
    funext i
    rw [ht_eq i, hseq_eq n i]
  rwa [← hteq]

-- Choquet inner approximation: for any r < mu(snd '' E), find measurable D_proj <= snd '' E with r <= mu(D_proj).
lemma choquet_inner_approx {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ]
    {E : Set (UnitIcc × Y)} (hE : IsSuslinPaving E)
    {r : ℝ≥0∞} (hr : r < μ (Prod.snd '' E)) :
    ∃ M : Set Y, MeasurableSet M ∧ M ⊆ Prod.snd '' E ∧ r ≤ μ M := by
  obtain ⟨A, hAp, hmono, hEeq⟩ := isSuslinPaving_regular hE
  let State : ℕ → Type :=
    fun n => {b : Fin n → ℕ // r < μ (Prod.snd '' boundedSuslin A b)}
  have h0 : r < μ (Prod.snd '' boundedSuslin A Fin.elim0) := by
    have heq : boundedSuslin A Fin.elim0 = E := by
      rw [hEeq]
      ext x
      simp [boundedSuslin]
    rwa [heq]
  have hstep : ∀ n (st : State n),
      ∃ m : ℕ, r < μ (Prod.snd '' boundedSuslin A (Fin.snoc st.1 m)) := by
    intro n st
    have hmon : Monotone (fun m : ℕ => Prod.snd '' boundedSuslin A (Fin.snoc st.1 m)) :=
      fun m₁ m₂ hm => Set.image_mono (boundedSuslin_snoc_mono A st.1 hm)
    have hunion : Prod.snd '' boundedSuslin A st.1 =
        ⋃ m : ℕ, Prod.snd '' boundedSuslin A (Fin.snoc st.1 m) := by
      rw [boundedSuslin_eq_iUnion_snoc, Set.image_iUnion]
    have hlt : r < ⨆ m : ℕ, μ (Prod.snd '' boundedSuslin A (Fin.snoc st.1 m)) := by
      rw [← hmon.measure_iUnion, ← hunion]
      exact st.2
    exact lt_iSup_iff.mp hlt
  let next : ∀ n, State n → State (n + 1) := fun n st =>
    let m := Classical.choose (hstep n st)
    ⟨Fin.snoc (α := fun _ => ℕ) st.1 m, Classical.choose_spec (hstep n st)⟩
  let seq : ∀ n, State n := Nat.rec ⟨Fin.elim0, h0⟩ next
  let bSeq : ℕ → ℕ := fun i => (seq (i + 1)).1 (Fin.last i)
  have hseq_eq : ∀ n (i : Fin n), (seq n).1 i = bSeq i.1 := by
    intro n
    induction n with
    | zero => intro i; exact Fin.elim0 i
    | succ n ih =>
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rfl
      · change (Fin.snoc (α := fun _ => ℕ) (seq n).1 _) j.castSucc = bSeq j.1
        rw [Fin.snoc_castSucc]
        exact ih j
  -- Define finite unions F n in CompactPaving.
  let F : ℕ → Set (UnitIcc × Y) :=
    fun n => ⋃ s ∈ (Finset.univ : Finset (∀ i : Fin n, Fin (bSeq i.1 + 1))),
      A n (fun i => (s i).1)
  have hF_paving : ∀ n, CompactPaving (F n) := fun n =>
    compactPaving_finset_biUnion Finset.univ _ fun s _ => hAp n _
  have hF_anti : Antitone F := by
    refine antitone_nat_of_succ_le fun n x hx => ?_
    simp only [F, Set.mem_iUnion, Finset.mem_univ, exists_true_left] at hx ⊢
    rcases hx with ⟨s, hxs⟩
    refine ⟨fun i : Fin n => s i.castSucc, ?_⟩
    exact hmono n (fun i => (s i).1) hxs
  have hF_ge : ∀ n, r ≤ μ (Prod.snd '' F n) := by
    intro n
    have hsub : boundedSuslin A (seq n).1 ⊆ F n := by
      intro x hx
      simp only [boundedSuslin, Set.mem_iUnion, Set.mem_iInter] at hx
      rcases hx with ⟨α, hα, hxα⟩
      simp only [F, Set.mem_iUnion, Finset.mem_univ, exists_true_left]
      refine ⟨fun i : Fin n => ⟨α i.1, Nat.lt_succ_of_le (by rw [← hseq_eq n i]; exact hα i)⟩, ?_⟩
      exact hxα n
    exact le_trans (le_of_lt (seq n).2) (measure_mono (Set.image_mono hsub))
  let D : Set (UnitIcc × Y) := ⋂ n, F n
  have hD_sub : D ⊆ E := by
    intro x hx
    rw [hEeq]
    apply koenig_suslin_subset hmono bSeq
    intro n
    have hxn := Set.mem_iInter.mp hx n
    simp only [F, Set.mem_iUnion, Finset.mem_univ, exists_true_left] at hxn
    rcases hxn with ⟨s, hxs⟩
    exact ⟨fun i => (s i).1, fun i => Nat.lt_succ_iff.mp (s i).2, hxs⟩
  have hproj_eq : Prod.snd '' D = ⋂ n, Prod.snd '' F n :=
    compactPaving_snd_iInter hF_paving hF_anti
  have hproj_meas : MeasurableSet (Prod.snd '' D) := by
    rw [hproj_eq]
    exact MeasurableSet.iInter fun n => compactPaving_measurableSet_snd (hF_paving n)
  have hproj_anti : Antitone (fun n => Prod.snd '' F n) :=
    fun n₁ n₂ hn => Set.image_mono (hF_anti hn)
  have hproj_mu : μ (Prod.snd '' D) = ⨅ n, μ (Prod.snd '' F n) := by
    rw [hproj_eq]
    exact hproj_anti.measure_iInter
      (fun n => (compactPaving_measurableSet_snd (hF_paving n)).nullMeasurableSet)
      ⟨0, measure_ne_top μ _⟩
  refine ⟨Prod.snd '' D, hproj_meas, Set.image_mono hD_sub, ?_⟩
  rw [hproj_mu]
  exact le_iInf hF_ge

-- Full Measurable Projection Theorem (Cohn Prop. 8.4.4):
-- Projection onto Y of any product-measurable subset of P x Y (P Polish) is null-measurable.
theorem measurable_projection_polish {P Y : Type*}
    [TopologicalSpace P] [PolishSpace P] [MeasurableSpace P] [BorelSpace P]
    [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    {E : Set (P × Y)} (hE : MeasurableSet E) :
    NullMeasurableSet (Prod.snd '' E) μ := by
  haveI : StandardBorelSpace P := inferInstance
  let eP : P → UnitIcc := realToUnitIcc ∘ embeddingReal P
  have heP : MeasurableEmbedding eP :=
    measurableEmbedding_realToUnitIcc.comp (measurableEmbedding_embeddingReal P)
  have hprod_emb : MeasurableEmbedding (Prod.map eP (id : Y → Y)) :=
    heP.prodMap MeasurableEmbedding.id
  let E' : Set (UnitIcc × Y) := Prod.map eP id '' E
  have hE'_meas : MeasurableSet E' := hprod_emb.measurableSet_image.mpr hE
  have hsnd_eq : Prod.snd '' E' = Prod.snd '' E := by
    ext y
    constructor
    · rintro ⟨_, ⟨⟨p, y'⟩, hpy', rfl⟩, rfl⟩
      exact ⟨(p, y'), hpy', rfl⟩
    · rintro ⟨⟨p, y'⟩, hpy', rfl⟩
      exact ⟨(eP p, y'), ⟨(p, y'), hpy', rfl⟩, rfl⟩
  rw [← hsnd_eq]
  have hSus : IsSuslinPaving E' := measurableSet_isSuslinPaving hE'_meas
  set v : ℝ≥0∞ := μ (Prod.snd '' E')
  have hv_ne_top : v ≠ ⊤ := measure_ne_top μ _
  by_cases hv0 : v = 0
  · exact NullMeasurableSet.of_null hv0
  · have hv_pos : 0 < v.toReal := ENNReal.toReal_pos hv0 hv_ne_top
    have happrox : ∀ k : ℕ, ∃ M : Set Y, MeasurableSet M ∧ M ⊆ Prod.snd '' E' ∧
        ENNReal.ofReal (v.toReal * (k : ℝ) / ((k : ℝ) + 1)) ≤ μ M := by
      intro k
      have hlt_real : v.toReal * (k : ℝ) / ((k : ℝ) + 1) < v.toReal := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
      have hlt_enn : ENNReal.ofReal (v.toReal * (k : ℝ) / ((k : ℝ) + 1)) < v :=
        calc
          ENNReal.ofReal (v.toReal * (k : ℝ) / ((k : ℝ) + 1))
              < ENNReal.ofReal v.toReal := (ENNReal.ofReal_lt_ofReal_iff hv_pos).mpr hlt_real
          _ = v := ENNReal.ofReal_toReal hv_ne_top
      exact choquet_inner_approx μ hSus hlt_enn
    choose M hM_meas hM_sub hM_ge using happrox
    let Munion : Set Y := ⋃ k : ℕ, M k
    have hMu_meas : MeasurableSet Munion := MeasurableSet.iUnion hM_meas
    have hMu_sub : Munion ⊆ Prod.snd '' E' := Set.iUnion_subset hM_sub
    have hMu_eq : μ Munion = v := by
      apply le_antisymm (measure_mono hMu_sub)
      change v ≤ μ Munion
      rw [← ENNReal.ofReal_toReal hv_ne_top, ← ENNReal.ofReal_toReal (measure_ne_top μ Munion)]
      refine ENNReal.ofReal_le_ofReal ?_
      by_contra hlt
      push_neg at hlt
      have hgap : 0 < v.toReal - (μ Munion).toReal := by linarith
      obtain ⟨k, hk⟩ := exists_nat_gt (v.toReal / (v.toReal - (μ Munion).toReal))
      have hk1 : v.toReal * (k : ℝ) / ((k : ℝ) + 1) ≤ (μ Munion).toReal := by
        have hle_k : ENNReal.ofReal (v.toReal * (k : ℝ) / ((k : ℝ) + 1)) ≤ μ Munion :=
          le_trans (hM_ge k) (measure_mono (Set.subset_iUnion M k))
        have htr := ENNReal.toReal_mono (measure_ne_top μ Munion) hle_k
        rwa [ENNReal.toReal_ofReal (by positivity)] at htr
      have hk_mul : v.toReal < (k : ℝ) * (v.toReal - (μ Munion).toReal) :=
        (div_lt_iff₀ hgap).mp hk
      have hk_mul2 : v.toReal * (k : ℝ) ≤ (μ Munion).toReal * ((k : ℝ) + 1) :=
        (div_le_iff₀ (by positivity)).mp hk1
      nlinarith
    have hdiff_zero : μ (toMeasurable μ (Prod.snd '' E') \ Munion) = 0 := by
      rw [measure_diff (hMu_sub.trans (subset_toMeasurable μ _))
        hMu_meas.nullMeasurableSet (measure_ne_top μ _),
        measure_toMeasurable, hMu_eq, tsub_self]
    have hae : Prod.snd '' E' =ᵐ[μ] Munion := by
      rw [Filter.EventuallyEq, ae_iff]
      have hsub : {y | ¬ ((Prod.snd '' E') y = Munion y)} ⊆
          toMeasurable μ (Prod.snd '' E') \ Munion := by
        intro y hy
        simp only [Set.mem_setOf_eq, eq_iff_iff] at hy
        have h1 : y ∈ Prod.snd '' E' := by
          by_contra hny
          have hnyM : y ∉ Munion := fun hm => hny (hMu_sub hm)
          exact hy (iff_of_false hny hnyM)
        have h2 : y ∉ Munion := fun hm => hy (iff_of_true h1 hm)
        exact ⟨subset_toMeasurable μ _ h1, h2⟩
      exact measure_mono_null hsub hdiff_zero
    exact hMu_meas.nullMeasurableSet.congr hae.symm

-- ============================================================================
-- Section 12: Lemma 6 — Sufficient Measurability Conditions
-- ============================================================================

-- Lemma 6(a): Countable Pi with measurable rules => B is strictly product-measurable.
theorem lemma6a_countable_rules {S α : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace α]
    {T m : ℕ} {rules : Set (S × α → S)} (hcount : rules.Countable)
    (hmeas : ∀ π ∈ rules, Measurable π) {πStar : S × α → S} (hπStar : πStar ∈ rules)
    (ρ : Measure (S × (Fin T → α))) (ε : ℝ) :
    let ρm : Measure (Fin m → S × (Fin T → α)) := Measure.pi fun _ : Fin m => ρ
    MeasurableSet (symmetrizationEventB rules πStar ε (T := T) (m := m)) ∧
    NullMeasurableSet (symmetrizationEventB rules πStar ε (T := T) (m := m)) (ρm.prod ρm) := by
  intro ρm
  have hB_eq : symmetrizationEventB rules πStar ε (T := T) (m := m) =
      ⋃ π ∈ rules, ({D | empErr π πStar D = 0} ×ˢ {D' | ε / 2 ≤ empErr π πStar D'}) := by
    ext ⟨D, D'⟩
    simp only [symmetrizationEventB, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_prod]
    tauto
  have hB_meas : MeasurableSet (symmetrizationEventB rules πStar ε (T := T) (m := m)) := by
    rw [hB_eq]
    refine MeasurableSet.biUnion hcount fun π hπ => ?_
    have hemp : Measurable (empErr π πStar (T := T) (m := m)) :=
      measurable_empErr (hmeas π hπ) (hmeas πStar hπStar)
    have h1 : MeasurableSet {D | empErr π πStar (T := T) (m := m) D = 0} :=
      (measurableSet_singleton (0 : ℝ)).preimage hemp
    have h2 : MeasurableSet {D' | ε / 2 ≤ empErr π πStar (T := T) (m := m) D'} :=
      measurableSet_le measurable_const hemp
    exact h1.prod h2
  exact ⟨hB_meas, hB_meas.nullMeasurableSet⟩

-- Lemma 6(b): Countable alphabet with discrete sigma-algebra => every rule is measurable and B is measurable.
theorem lemma6b_countable_alphabet {S α : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] [Countable α]
    {T m : ℕ} (rules : Set (S × α → S)) (πStar : S × α → S)
    (ρ : Measure (S × (Fin T → α))) (ε : ℝ) :
    let ρm : Measure (Fin m → S × (Fin T → α)) := Measure.pi fun _ : Fin m => ρ
    (∀ π ∈ rules, Measurable π) ∧
    MeasurableSet (symmetrizationEventB rules πStar ε (T := T) (m := m)) ∧
    NullMeasurableSet (symmetrizationEventB rules πStar ε (T := T) (m := m)) (ρm.prod ρm) := by
  intro ρm
  haveI : DiscreteMeasurableSpace (S × α) := inferInstance
  haveI : DiscreteMeasurableSpace (Fin T → α) := inferInstance
  haveI : DiscreteMeasurableSpace (S × (Fin T → α)) := inferInstance
  haveI : DiscreteMeasurableSpace (Fin m → S × (Fin T → α)) := inferInstance
  haveI : DiscreteMeasurableSpace
      ((Fin m → S × (Fin T → α)) × (Fin m → S × (Fin T → α))) := inferInstance
  refine ⟨fun _ _ => measurable_of_countable _, MeasurableSet.of_discrete,
    (MeasurableSet.of_discrete).nullMeasurableSet⟩

-- Lemma 6(c): Suslin-parametrized Pi => every rule is measurable, Polish pullback is product-measurable,
-- and B is NullMeasurableSet under rho^(2m) by the Measurable Projection Theorem.
theorem lemma6c_suslin_parametrized {P Θ S α : Type*}
    [TopologicalSpace P] [PolishSpace P] [MeasurableSpace P] [BorelSpace P]
    [TopologicalSpace Θ] [T2Space Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MeasurableSpace α]
    {φ : P → Θ} (hφ_cont : Continuous φ) (hφ_surj : Function.Surjective φ)
    {F : Θ × S × α → S} (hF_meas : Measurable F)
    {T m : ℕ} {rules : Set (S × α → S)}
    (hrules : rules = Set.range fun θ : Θ => fun q : S × α => F (θ, q))
    {πStar : S × α → S} (hπStar : πStar ∈ rules)
    (ρ : Measure (S × (Fin T → α))) [IsProbabilityMeasure ρ] (ε : ℝ) :
    let ρm : Measure (Fin m → S × (Fin T → α)) := Measure.pi fun _ : Fin m => ρ
    (∀ π ∈ rules, Measurable π) ∧
    (∃ Bhat : Set (P × ((Fin m → S × (Fin T → α)) × (Fin m → S × (Fin T → α)))),
      MeasurableSet Bhat ∧
      Prod.snd '' Bhat = symmetrizationEventB rules πStar ε (T := T) (m := m)) ∧
    NullMeasurableSet (symmetrizationEventB rules πStar ε (T := T) (m := m)) (ρm.prod ρm) := by
  intro ρm
  haveI : IsProbabilityMeasure ρm := inferInstance
  haveI : IsProbabilityMeasure (ρm.prod ρm) := inferInstance
  have hrules_meas : ∀ π ∈ rules, Measurable π := by
    intro π hπ
    rw [hrules] at hπ
    rcases hπ with ⟨θ, rfl⟩
    exact hF_meas.comp (measurable_const.prodMk measurable_id)
  have hπStar_meas : Measurable πStar := hrules_meas πStar hπStar
  -- Jointly measurable rollout map (θ, x) |-> F^(T)(θ, x).
  have hroll_param : Measurable (fun p : Θ × S × (Fin T → α) =>
      rollout (fun q => F (p.1, q)) p.2) :=
    measurable_rollout_param hF_meas T
  -- Jointly measurable disagreement indicator (θ, x) |-> 1[F^(T)(θ, x) != piStar^(T)(x)].
  let indParam : Θ × S × (Fin T → α) → ℝ :=
    fun p => errInd (fun q => F (p.1, q)) πStar p.2
  have hind_param : Measurable indParam := by
    have hdiag : MeasurableSet {p : S × S | p.1 = p.2} := by
      have : {p : S × S | p.1 = p.2} = ⋃ s : S, ({s} : Set S) ×ˢ ({s} : Set S) := by
        ext ⟨a, b⟩; simp
      rw [this]
      exact MeasurableSet.iUnion fun s =>
        MeasurableSet.of_discrete.prod MeasurableSet.of_discrete
    have hset : MeasurableSet {p : Θ × S × (Fin T → α) |
        rollout (fun q => F (p.1, q)) p.2 ≠ rollout πStar p.2} := by
      have heq : {p : Θ × S × (Fin T → α) |
          rollout (fun q => F (p.1, q)) p.2 ≠ rollout πStar p.2} =
          ((fun p : Θ × S × (Fin T → α) =>
            (rollout (fun q => F (p.1, q)) p.2, rollout πStar p.2)) ⁻¹'
            {q : S × S | q.1 = q.2})ᶜ := by
        ext p; simp
      rw [heq]
      exact (hdiag.preimage
        (hroll_param.prodMk ((measurable_rollout hπStar_meas T).comp measurable_snd))).compl
    have hfun : indParam =
        {p : Θ × S × (Fin T → α) |
          rollout (fun q => F (p.1, q)) p.2 ≠ rollout πStar p.2}.indicator (fun _ => (1 : ℝ)) := by
      ext p; simp [indParam, errInd, Set.indicator]
    rw [hfun]
    exact measurable_const.indicator hset
  -- Jointly measurable empirical errors on D and D'.
  let emp1 : Θ × ((Fin m → S × (Fin T → α)) × (Fin m → S × (Fin T → α))) → ℝ :=
    fun q => empErr (fun r => F (q.1, r)) πStar q.2.1
  let emp2 : Θ × ((Fin m → S × (Fin T → α)) × (Fin m → S × (Fin T → α))) → ℝ :=
    fun q => empErr (fun r => F (q.1, r)) πStar q.2.2
  have hemp1 : Measurable emp1 := by
    unfold emp1 empErr
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ =>
      hind_param.comp (measurable_fst.prodMk
        ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))))
  have hemp2 : Measurable emp2 := by
    unfold emp2 empErr
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ =>
      hind_param.comp (measurable_fst.prodMk
        ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))))
  let Btilde : Set (Θ × ((Fin m → S × (Fin T → α)) × (Fin m → S × (Fin T → α)))) :=
    {q | emp1 q = 0 ∧ ε / 2 ≤ emp2 q}
  have hBtilde : MeasurableSet Btilde :=
    ((measurableSet_singleton (0 : ℝ)).preimage hemp1).inter
      (measurableSet_le measurable_const hemp2)
  let Bhat : Set (P × ((Fin m → S × (Fin T → α)) × (Fin m → S × (Fin T → α)))) :=
    (Prod.map φ id) ⁻¹' Btilde
  have hBhat : MeasurableSet Bhat :=
    hBtilde.preimage (hφ_cont.measurable.prodMap measurable_id)
  have hproj : Prod.snd '' Bhat = symmetrizationEventB rules πStar ε (T := T) (m := m) := by
    ext ⟨D, D'⟩
    constructor
    · rintro ⟨⟨p, ⟨D₁, D₂⟩⟩, ⟨h1, h2⟩, hEq⟩
      cases hEq
      exact ⟨fun r => F (φ p, r), by rw [hrules]; exact ⟨φ p, rfl⟩, h1, h2⟩
    · rintro ⟨π, hπ, h1, h2⟩
      rw [hrules] at hπ
      rcases hπ with ⟨θ, rfl⟩
      obtain ⟨p, rfl⟩ := hφ_surj θ
      exact ⟨(p, (D, D')), ⟨h1, h2⟩, rfl⟩
  have hnull : NullMeasurableSet (symmetrizationEventB rules πStar ε (T := T) (m := m)) (ρm.prod ρm) := by
    rw [← hproj]
    exact measurable_projection_polish (ρm.prod ρm) hBhat
  exact ⟨hrules_meas, ⟨Bhat, hBhat, hproj⟩, hnull⟩

end FrontierRL.LongComputation140

namespace FrontierRL.LongComputation140

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

-- ============================================================================
-- Section 13: Proposition 7 — Threshold-Parity Automaton Sharpness
-- ============================================================================

noncomputable def thresholdParity (θ : ℝ) (p : Bool × ℝ) : Bool :=
  if p.2 < θ then !p.1 else p.1

def thresholdParityClass : Set (Bool × ℝ → Bool) :=
  Set.range thresholdParity

-- Joint measurability of (theta, s, sigma) |-> s xor 1[sigma < theta].
lemma measurable_thresholdParity_joint :
    Measurable (fun p : ℝ × Bool × ℝ => thresholdParity p.1 p.2) := by
  classical
  have hlt_open : IsOpen {p : ℝ × Bool × ℝ | p.2.2 < p.1} :=
    isOpen_lt (continuous_snd.comp continuous_snd) continuous_fst
  have hlt_meas : MeasurableSet {p : ℝ × Bool × ℝ | p.2.2 < p.1} := hlt_open.measurableSet
  have hs_false : MeasurableSet {p : ℝ × Bool × ℝ | p.2.1 = false} :=
    (measurableSet_singleton false).preimage (measurable_fst.comp measurable_snd)
  have hs_true : MeasurableSet {p : ℝ × Bool × ℝ | p.2.1 = true} :=
    (measurableSet_singleton true).preimage (measurable_fst.comp measurable_snd)
  have htrue : MeasurableSet {p : ℝ × Bool × ℝ | thresholdParity p.1 p.2 = true} := by
    have heq : {p : ℝ × Bool × ℝ | thresholdParity p.1 p.2 = true} =
        ({p : ℝ × Bool × ℝ | p.2.1 = false} ∩ {p : ℝ × Bool × ℝ | p.2.2 < p.1}) ∪
        ({p : ℝ × Bool × ℝ | p.2.1 = true} ∩ {p : ℝ × Bool × ℝ | p.2.2 < p.1}ᶜ) := by
      ext ⟨θ, s, σ⟩
      simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
        thresholdParity]
      cases s <;> by_cases h : σ < θ <;> simp [h]
    rw [heq]
    exact (hs_false.inter hlt_meas).union (hs_true.inter hlt_meas.compl)
  intro A _
  have hA : (fun p : ℝ × Bool × ℝ => thresholdParity p.1 p.2) ⁻¹' A =
      (if true ∈ A then {p : ℝ × Bool × ℝ | thresholdParity p.1 p.2 = true} else ∅) ∪
      (if false ∈ A then {p : ℝ × Bool × ℝ | thresholdParity p.1 p.2 = true}ᶜ else ∅) := by
    ext p
    cases h : thresholdParity p.1 p.2 <;> simp [h]
  rw [hA]
  refine MeasurableSet.union ?_ ?_
  · split_ifs
    · exact htrue
    · exact MeasurableSet.empty
  · split_ifs
    · exact htrue.compl
    · exact MeasurableSet.empty

-- Proposition 7(1a): thresholdParityClass satisfies Lemma 6(c) with Polish space R.
theorem thresholdParityClass_nullMeasurable_symmetrization {T m : ℕ}
    (θStar : ℝ) (ρ : Measure (Bool × (Fin T → ℝ))) [IsProbabilityMeasure ρ] (ε : ℝ) :
    let ρm : Measure (Fin m → Bool × (Fin T → ℝ)) := Measure.pi fun _ : Fin m => ρ
    (∀ π ∈ thresholdParityClass, Measurable π) ∧
    NullMeasurableSet
      (symmetrizationEventB thresholdParityClass (thresholdParity θStar) ε (T := T) (m := m))
      (ρm.prod ρm) := by
  intro ρm
  have h := lemma6c_suslin_parametrized (P := ℝ) (Θ := ℝ) (S := Bool) (α := ℝ) (m := m)
    continuous_id Function.surjective_id measurable_thresholdParity_joint
    (rules := thresholdParityClass) rfl (πStar := thresholdParity θStar) ⟨θStar, rfl⟩ ρ ε
  exact ⟨h.1, h.2.2⟩

-- Proposition 7(1b): VCdim(thresholdParityClass) = Ndim(thresholdParityClass) = 1.
theorem vcdim_thresholdParityClass_eq_one : vcdim thresholdParityClass = 1 := by
  classical
  apply le_antisymm
  · rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, vcdim_le_iff]
    intro C hC
    by_contra hgt
    push_neg at hgt
    obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := Finset.one_lt_card.mp hgt
    -- WLOG u₁.2 <= u₂.2.
    suffices hord : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → a.2 ≤ b.2 → False by
      rcases le_total u₁.2 u₂.2 with h12 | h21
      · exact hord u₁ hu₁ u₂ hu₂ hne h12
      · exact hord u₂ hu₂ u₁ hu₁ hne.symm h21
    intro a ha b hb hab hle
    -- Pick B subset C that assigns a |-> a.1 and b |-> !b.1.
    let B : Finset (Bool × ℝ) :=
      (if a.1 = true then {a} else ∅) ∪ (if b.1 = false then {b} else ∅)
    have hBC : B ⊆ C := by
      intro x hx
      simp only [B, Finset.mem_union] at hx
      rcases hx with h1 | h2
      · split_ifs at h1
        · rw [Finset.mem_singleton.mp h1]; exact ha
        · simp at h1
      · split_ifs at h2
        · rw [Finset.mem_singleton.mp h2]; exact hb
        · simp at h2
    obtain ⟨h, ⟨θ, rfl⟩, hh1, hh0⟩ := hC B hBC
    have haval : thresholdParity θ a = a.1 := by
      cases ha1 : a.1
      · have haNB : a ∉ B := by
          simp only [B, ha1, Bool.false_eq_true, ↓reduceIte, Finset.empty_union]
          split_ifs
          · simp [hab]
          · simp
        exact hh0 a ha haNB
      · have haB : a ∈ B := by
          simp only [B, ha1, ↓reduceIte, Finset.mem_union, Finset.mem_singleton, true_or]
        exact hh1 a haB
    have hbval : thresholdParity θ b = !b.1 := by
      cases hb1 : b.1
      · have hbB : b ∈ B := by
          simp only [B, hb1, ↓reduceIte, Finset.mem_union, Finset.mem_singleton, or_true]
        exact hh1 b hbB
      · have hbNB : b ∉ B := by
          simp only [B, hb1, Bool.true_eq_false, ↓reduceIte, Finset.union_empty]
          split_ifs
          · simp [hab.symm]
          · simp
        exact hh0 b hb hbNB
    have ha_nlt : ¬ (a.2 < θ) := by
      unfold thresholdParity at haval
      by_contra hlt
      rw [if_pos hlt] at haval
      cases h : a.1 <;> simp [h] at haval
    have hb_lt : b.2 < θ := by
      unfold thresholdParity at hbval
      by_contra hnlt
      rw [if_neg hnlt] at hbval
      cases h : b.1 <;> simp [h] at hbval
    linarith
  · have hshat : VCShatters thresholdParityClass {(false, (0 : ℝ))} := by
      intro B hB
      by_cases hmem : (false, (0 : ℝ)) ∈ B
      · refine ⟨thresholdParity 1, ⟨1, rfl⟩, ?_, ?_⟩
        · intro u hu
          rw [Finset.mem_singleton.mp (hB hu)]
          simp [thresholdParity]
        · intro u hu huNB
          rw [Finset.mem_singleton.mp hu] at huNB
          exact False.elim (huNB hmem)
      · refine ⟨thresholdParity (-1), ⟨-1, rfl⟩, ?_, ?_⟩
        · intro u hu
          rw [Finset.mem_singleton.mp (hB hu)] at hu
          exact False.elim (hmem hu)
        · intro u hu _
          rw [Finset.mem_singleton.mp hu]
          norm_num [thresholdParity]
    have hle := le_vcdim_of_shatters hshat
    simpa using hle

theorem ndim_thresholdParityClass_eq_one : ndim thresholdParityClass = 1 := by
  rw [ndim_eq_vcdim, vcdim_thresholdParityClass_eq_one]

-- Proposition 7(1c): Infinite Littlestone dimension via dyadic binary tree.
lemma geom_half_tail_sum (a : ℕ) :
    ∀ b : ℕ, a ≤ b →
      ∑ i ∈ Finset.Ico a b, ((1 / 2 : ℝ) ^ (i + 1)) = (1 / 2 : ℝ) ^ a - (1 / 2 : ℝ) ^ b := by
  intro b hab
  induction b with
  | zero =>
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha0
    simp
  | succ b ih =>
    by_cases heq : a = b + 1
    · subst heq; simp
    · have hle : a ≤ b := by omega
      rw [Finset.sum_Ico_succ_top hle, ih hle]
      rw [pow_succ]
      ring

theorem ldim_thresholdParityClass_eq_top : ldim thresholdParityClass = ⊤ := by
  apply ldim_eq_top_of_forall
  intro L
  let tree : ∀ r : Fin L, (Fin r.1 → Bool) → Bool × ℝ :=
    fun r pref =>
      (false, (∑ i : Fin r.1, if pref i then (1 / 2 : ℝ) ^ (i.1 + 1) else 0) +
        (1 / 2 : ℝ) ^ (r.1 + 1))
  refine ⟨tree, fun path => ?_⟩
  let θ : ℝ :=
    (∑ i : Fin L, if path i then (1 / 2 : ℝ) ^ (i.1 + 1) else 0) + (1 / 2 : ℝ) ^ (L + 1)
  refine ⟨thresholdParity θ, ⟨θ, rfl⟩, fun r => ?_⟩
  -- Rewrite sums over Fin L using range splitting: [0, r) union {r} union [r+1, L).
  let term : ℕ → ℝ := fun i =>
    if h : i < L then (if path ⟨i, h⟩ then (1 / 2 : ℝ) ^ (i + 1) else 0) else 0
  have hsumL :
      (∑ i : Fin L, if path i then (1 / 2 : ℝ) ^ (i.1 + 1) else 0) =
        ∑ i ∈ Finset.range L, term i := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [term, i.2]
  have hsumr :
      (∑ i : Fin r.1, if path ⟨i.1, Nat.lt_trans i.2 r.2⟩ then (1 / 2 : ℝ) ^ (i.1 + 1) else 0) =
        ∑ i ∈ Finset.range r.1, term i := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hiL : i.1 < L := Nat.lt_trans i.2 r.2
    simp [term, hiL]
  have hsplit :
      ∑ i ∈ Finset.range L, term i =
        (∑ i ∈ Finset.range r.1, term i) + term r.1 + ∑ i ∈ Finset.Ico (r.1 + 1) L, term i := by
    have h1 : ∑ i ∈ Finset.range L, term i =
        (∑ i ∈ Finset.range (r.1 + 1), term i) + ∑ i ∈ Finset.Ico (r.1 + 1) L, term i :=
      (Finset.sum_range_add_sum_Ico term r.2).symm
    rw [h1, Finset.sum_range_succ]
  set tail : ℝ := ∑ i ∈ Finset.Ico (r.1 + 1) L, term i
  have htail_nn : 0 ≤ tail := by
    refine Finset.sum_nonneg fun i _ => ?_
    simp only [term]
    split_ifs <;> positivity
  have htail_le : tail ≤ (1 / 2 : ℝ) ^ (r.1 + 1) - (1 / 2 : ℝ) ^ L := by
    rw [← geom_half_tail_sum (r.1 + 1) L r.2]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [term]
    split_ifs <;> first | exact le_rfl | positivity
  have hpowL_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (L + 1) := by positivity
  have hpowL_half : (1 / 2 : ℝ) ^ (L + 1) = (1 / 2 : ℝ) ^ L / 2 := by
    rw [pow_succ]; ring
  have hdiff :
      θ - (tree r (fun i => path ⟨i.1, Nat.lt_trans i.2 r.2⟩)).2 =
        term r.1 + tail + (1 / 2 : ℝ) ^ (L + 1) - (1 / 2 : ℝ) ^ (r.1 + 1) := by
    simp only [θ, tree, hsumL, hsumr, hsplit, tail]
    ring
  cases hpr : path r
  · have htermr : term r.1 = 0 := by simp [term, r.2, hpr]
    have hneg : θ - (tree r (fun i => path ⟨i.1, Nat.lt_trans i.2 r.2⟩)).2 < 0 := by
      rw [hdiff, htermr]
      linarith
    have hnlt : ¬ ((tree r (fun i => path ⟨i.1, Nat.lt_trans i.2 r.2⟩)).2 < θ) := by linarith
    unfold thresholdParity
    rw [if_neg hnlt]
  · have htermr : term r.1 = (1 / 2 : ℝ) ^ (r.1 + 1) := by simp [term, r.2, hpr]
    have hpos : 0 < θ - (tree r (fun i => path ⟨i.1, Nat.lt_trans i.2 r.2⟩)).2 := by
      rw [hdiff, htermr]
      linarith
    have hlt : (tree r (fun i => path ⟨i.1, Nat.lt_trans i.2 r.2⟩)).2 < θ := by linarith
    unfold thresholdParity
    rw [if_pos hlt]
    rfl

-- Proposition 7(2): VCdim(Pi^(T)) >= floor(log_2(T + 1)) for every T >= 1.

lemma rolloutAux_thresholdParity (θ : ℝ) (s₀ : Bool) :
    ∀ (k : ℕ) (w : Fin k → ℝ),
      rolloutAux (thresholdParity θ) s₀ k w =
        xor s₀ (decide ((Finset.univ.filter fun t : Fin k => w t < θ).card % 2 = 1)) := by
  intro k
  induction k with
  | zero =>
    intro w
    simp [rolloutAux]
  | succ k ih =>
    intro w
    simp only [rolloutAux]
    rw [ih (fun i => w i.castSucc)]
    -- Relate card of filter on Fin (k + 1) to filter on Fin k plus indicator of last coordinate.
    let Sprev : Finset (Fin k) := Finset.univ.filter fun i : Fin k => w i.castSucc < θ
    let Scurr : Finset (Fin (k + 1)) := Finset.univ.filter fun t : Fin (k + 1) => w t < θ
    have hcard : Scurr.card = Sprev.card + if w (Fin.last k) < θ then 1 else 0 := by
      have himg : Scurr = (Sprev.image Fin.castSucc) ∪
          (if w (Fin.last k) < θ then {Fin.last k} else ∅) := by
        ext t
        refine Fin.lastCases ?_ (fun i => ?_) t
        · simp only [Scurr, Sprev, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_union, Finset.mem_image]
          by_cases hlt : w (Fin.last k) < θ <;> simp [hlt]
        · simp only [Scurr, Sprev, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_union, Finset.mem_image]
          have hnot : i.castSucc ≠ Fin.last k := Fin.castSucc_ne_last i
          by_cases hlt : w (Fin.last k) < θ
          · simp only [if_pos hlt, Finset.mem_singleton, hnot, or_false]
            constructor
            · intro h; exact ⟨i, h, rfl⟩
            · rintro ⟨x, hx, heq⟩
              have hxi : x = i := Fin.castSucc_injective k heq
              rwa [← hxi]
          · simp only [if_neg hlt, Finset.notMem_empty, or_false]
            constructor
            · intro h; exact ⟨i, h, rfl⟩
            · rintro ⟨x, hx, heq⟩
              have hxi : x = i := Fin.castSucc_injective k heq
              rwa [← hxi]
      have hdisj : Disjoint (Sprev.image Fin.castSucc)
          (if w (Fin.last k) < θ then {Fin.last k} else ∅) := by
        split_ifs
        · rw [Finset.disjoint_singleton_right]
          intro hm
          rcases Finset.mem_image.mp hm with ⟨i, _, hi⟩
          exact Fin.castSucc_ne_last i hi
        · exact Finset.disjoint_empty_right _
      rw [himg, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective Sprev (Fin.castSucc_injective k)]
      split_ifs <;> simp
    change thresholdParity θ
        (xor s₀ (decide (Sprev.card % 2 = 1)), w (Fin.last k)) =
      xor s₀ (decide (Scurr.card % 2 = 1))
    rw [hcard]
    unfold thresholdParity
    by_cases hlt : w (Fin.last k) < θ
    · simp only [if_pos hlt]
      have hmod : decide ((Sprev.card + 1) % 2 = 1) = !(decide (Sprev.card % 2 = 1)) := by
        cases h : Sprev.card % 2 with
        | zero => simp [Nat.add_mod, h]
        | succ m =>
          have hm0 : m = 0 := by omega
          subst hm0
          simp [Nat.add_mod, h]
      rw [hmod]
      cases s₀ <;> cases decide (Sprev.card % 2 = 1) <;> rfl
    · simp only [if_neg hlt, add_zero]

-- Explicit sharpness word w^(j) of length T containing positive multiples (t+1)*2^j < 2^k,
-- padded with 2^k + 1.
def sharpnessWord (T k j : ℕ) (t : Fin T) : ℝ :=
  if t.1 < 2 ^ (k - j) - 1 then (((t.1 + 1) * 2 ^ j : ℕ) : ℝ)
  else ((2 ^ k + 1 : ℕ) : ℝ)

def sharpnessPoint (T k j : ℕ) : Bool × (Fin T → ℝ) :=
  (false, sharpnessWord T k j)

-- Binary digit encoding: sum_{i < k} f(i) * 2^i < 2^k and its j-th bit is f(j).
lemma binary_encode_lt_and_bit :
    ∀ (k : ℕ) (f : Fin k → Bool),
      let r := ∑ i : Fin k, if f i then 2 ^ i.1 else 0
      r < 2 ^ k ∧ ∀ j : Fin k, decide ((r / 2 ^ j.1) % 2 = 1) = f j := by
  intro k
  induction k with
  | zero =>
    intro f
    simp
  | succ k ih =>
    intro f
    let f' : Fin k → Bool := fun i => f i.succ
    obtain ⟨hlt', hbit'⟩ := ih f'
    let r' : ℕ := ∑ i : Fin k, if f' i then 2 ^ i.1 else 0
    have hr_eq : (∑ i : Fin (k + 1), if f i then 2 ^ i.1 else 0) =
        (if f 0 then 1 else 0) + 2 * r' := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, Fin.val_succ, f', r', Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    rw [hr_eq]
    constructor
    · rw [pow_succ']
      cases f 0 <;> simp <;> omega
    · intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp only [Fin.val_zero, pow_zero, Nat.div_one]
        cases h0 : f 0 <;> simp [Nat.add_mod]
      · simp only [Fin.val_succ, pow_succ']
        have hdiv : ((if f 0 then 1 else 0) + 2 * r') / (2 * 2 ^ i.1) = r' / 2 ^ i.1 := by
          rw [← Nat.div_div_eq_div_mul]
          have h2 : ((if f 0 then 1 else 0) + 2 * r') / 2 = r' := by
            cases f 0
            · simp
            · simp; omega
          rw [h2]
        rw [hdiv]
        exact hbit' i

lemma nat_log_two_eq_floor_logb_two {n : ℕ} (hn : 1 ≤ n) :
    Nat.log 2 n = Nat.floor (Real.logb 2 (n : ℝ)) := by
  symm
  rw [Nat.floor_eq_iff (Real.logb_nonneg (by norm_num) (by exact_mod_cast hn))]
  have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h1R : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by exact_mod_cast h1
  have h2R : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by exact_mod_cast h2
  have hlog2_pos : 0 < Real.log 2 := by linarith [two_div_three_lt_log_two]
  constructor
  · rw [Real.logb, le_div_iff₀ hlog2_pos]
    have hlog := Real.log_le_log (by positivity) h1R
    rwa [Real.log_pow] at hlog
  · rw [Real.logb, div_lt_iff₀ hlog2_pos]
    have hlog := Real.log_lt_log (by exact_mod_cast hn) h2R
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hlog
    exact hlog

-- Proposition 7(2): VCdim(Pi^(T)) >= floor(log_2(T + 1)) for every T >= 1.
theorem vcdim_rollout_thresholdParity_ge {T : ℕ} (hT : 1 ≤ T) :
    ((Nat.log 2 (T + 1) : ℕ) : ℕ∞) ≤ vcdim (rolloutClass thresholdParityClass T) ∧
    Nat.log 2 (T + 1) = Nat.floor (Real.logb 2 ((T : ℝ) + 1)) := by
  classical
  set k : ℕ := Nat.log 2 (T + 1)
  have hpow_le : 2 ^ k ≤ T + 1 := Nat.pow_log_le_self 2 (by omega)
  have h2k_sub_le : 2 ^ k - 1 ≤ T := by omega
  have hfloor : k = Nat.floor (Real.logb 2 ((T : ℝ) + 1)) := by
    have h := nat_log_two_eq_floor_logb_two (n := T + 1) (by omega)
    simpa [k, Nat.cast_add, Nat.cast_one] using h
  refine ⟨?_, hfloor⟩
  -- Build the k-element shattered set C = {sharpnessPoint T k j | j < k}.
  let pts : Fin k → Bool × (Fin T → ℝ) := fun j => sharpnessPoint T k j.1
  have hpts_inj : Function.Injective pts := by
    intro j₁ j₂ heq
    have hw := congr_fun (congr_arg Prod.snd heq) ⟨0, hT⟩
    have hj1 : 0 < 2 ^ (k - j₁.1) - 1 := by
      have hge1 : 1 ≤ k - j₁.1 := by omega
      have hpow : 2 ^ 1 ≤ 2 ^ (k - j₁.1) := Nat.pow_le_pow_right (by norm_num) hge1
      omega
    have hj2 : 0 < 2 ^ (k - j₂.1) - 1 := by
      have hge1 : 1 ≤ k - j₂.1 := by omega
      have hpow : 2 ^ 1 ≤ 2 ^ (k - j₂.1) := Nat.pow_le_pow_right (by norm_num) hge1
      omega
    simp only [pts, sharpnessPoint, sharpnessWord, if_pos hj1, if_pos hj2, zero_add, one_mul] at hw
    have hnat : 2 ^ j₁.1 = 2 ^ j₂.1 := by exact_mod_cast hw
    exact Fin.ext (Nat.pow_right_injective (by norm_num : 2 ≤ 2) hnat)
  let C : Finset (Bool × (Fin T → ℝ)) := Finset.univ.image pts
  have hC_card : C.card = k := by
    rw [Finset.card_image_of_injective Finset.univ hpts_inj, Finset.card_univ, Fintype.card_fin]
  have hC_shat : VCShatters (rolloutClass thresholdParityClass T) C := by
    intro B hBC
    let f : Fin k → Bool := fun j => decide (pts j ∈ B)
    obtain ⟨hr_lt, hr_bit⟩ := binary_encode_lt_and_bit k f
    set r : ℕ := ∑ i : Fin k, if f i then 2 ^ i.1 else 0
    let θ : ℝ := (r : ℝ) + 1 / 2
    have heval : ∀ j : Fin k, rollout (thresholdParity θ) (pts j) = f j := by
      intro j
      unfold rollout pts sharpnessPoint
      rw [rolloutAux_thresholdParity, Bool.false_xor]
      have hdiv_le : r / 2 ^ j.1 ≤ 2 ^ (k - j.1) - 1 := by
        have hpow_mul : 2 ^ k = 2 ^ (k - j.1) * 2 ^ j.1 := by
          rw [← pow_add, Nat.sub_add_cancel (le_of_lt j.2)]
        have hlt_div : r / 2 ^ j.1 < 2 ^ (k - j.1) := by
          rw [Nat.div_lt_iff_lt_mul (by positivity)]
          linarith
        omega
      have hdiv_le_T : r / 2 ^ j.1 ≤ T := by
        have hsub_le : 2 ^ (k - j.1) ≤ 2 ^ k :=
          Nat.pow_le_pow_right (by norm_num) (Nat.sub_le k j.1)
        omega
      have hfilt : (Finset.univ.filter fun t : Fin T => sharpnessWord T k j.1 t < θ) =
          Finset.univ.filter fun t : Fin T => t.1 < r / 2 ^ j.1 := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, sharpnessWord, θ]
        by_cases ht : t.1 < 2 ^ (k - j.1) - 1
        · simp only [if_pos ht]
          constructor
          · intro hlt
            have hle : (t.1 + 1) * 2 ^ j.1 ≤ r := by
              have hlt' : (((t.1 + 1) * 2 ^ j.1 : ℕ) : ℝ) < (r : ℝ) + 1 := by linarith
              have hnat_lt : (t.1 + 1) * 2 ^ j.1 < r + 1 := by exact_mod_cast hlt'
              omega
            have hle_div : t.1 + 1 ≤ r / 2 ^ j.1 :=
              (Nat.le_div_iff_mul_le (by positivity)).mpr hle
            omega
          · intro hlt
            have hle_div : t.1 + 1 ≤ r / 2 ^ j.1 := by omega
            have hle : (t.1 + 1) * 2 ^ j.1 ≤ r :=
              (Nat.le_div_iff_mul_le (by positivity)).mp hle_div
            have hleR : (((t.1 + 1) * 2 ^ j.1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hle
            linarith
        · simp only [if_neg ht]
          constructor
          · intro hlt
            have h1 : (r : ℝ) < (2 ^ k : ℕ) := by exact_mod_cast hr_lt
            have h2 : ((2 ^ k + 1 : ℕ) : ℝ) = ((2 ^ k : ℕ) : ℝ) + 1 := by push_cast; ring
            linarith
          · intro hlt
            omega
      have hcard_filt : (Finset.univ.filter fun t : Fin T => t.1 < r / 2 ^ j.1).card =
          r / 2 ^ j.1 := by
        let e : Fin (r / 2 ^ j.1) → Fin T := fun a => ⟨a.1, lt_of_lt_of_le a.2 hdiv_le_T⟩
        have he_inj : Function.Injective e :=
          fun a b h => Fin.ext (by simpa [e] using congr_arg Fin.val h)
        have himg : Finset.univ.image e =
            Finset.univ.filter fun t : Fin T => t.1 < r / 2 ^ j.1 := by
          ext t
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, e]
          constructor
          · rintro ⟨a, rfl⟩; exact a.2
          · intro ht; exact ⟨⟨t.1, ht⟩, rfl⟩
        rw [← himg, Finset.card_image_of_injective _ he_inj, Finset.card_univ, Fintype.card_fin]
      rw [hfilt, hcard_filt]
      exact hr_bit j
    refine ⟨rollout (thresholdParity θ), ⟨thresholdParity θ, ⟨θ, rfl⟩, rfl⟩, ?_, ?_⟩
    · intro u huB
      rcases Finset.mem_image.mp (hBC huB) with ⟨j, _, rfl⟩
      rw [heval j]
      simp [f, huB]
    · intro u huC huNB
      rcases Finset.mem_image.mp huC with ⟨j, _, rfl⟩
      rw [heval j]
      simp [f, huNB]
  have hle := le_vcdim_of_shatters hC_shat
  rwa [hC_card] at hle

end FrontierRL.LongComputation140

namespace FrontierRL.LongComputation140

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

-- Helper: exact supremum form of Lemma 4 (matching sup_{Z in X^(2m)} |L(Z)|).
lemma bddAbove_errPatterns_ncard {S α : Type*} [DecidableEq S]
    (rules : Set (S × α → S)) (πStar : S × α → S) (T m : ℕ) :
    BddAbove (Set.range fun p : (Fin m → S × (Fin T → α)) × (Fin m → S × (Fin T → α)) =>
      (errPatterns rules πStar p).ncard) := by
  refine ⟨Fintype.card ((Fin m → Bool) × (Fin m → Bool)), ?_⟩
  rintro _ ⟨p, rfl⟩
  calc
    (errPatterns rules πStar p).ncard
        ≤ (Set.univ : Set ((Fin m → Bool) × (Fin m → Bool))).ncard :=
          Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
    _ = Fintype.card ((Fin m → Bool) × (Fin m → Bool)) := by
          rw [Set.ncard_univ, Nat.card_eq_fintype_card]

theorem lemma4_symmetrization_iSup {S α : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace α]
    {T m : ℕ} (hm : 1 ≤ m)
    (rules : Set (S × α → S)) (hmeas : ∀ π ∈ rules, Measurable π)
    {πStar : S × α → S} (hπStar : πStar ∈ rules)
    (ρ : Measure (S × (Fin T → α))) [IsProbabilityMeasure ρ]
    {ε : ℝ} (hε : 0 < ε) (hm_ge : 8 / ε ≤ (m : ℝ))
    (hB : NullMeasurableSet (symmetrizationEventB rules πStar ε (T := T) (m := m))
      ((Measure.pi fun _ : Fin m => ρ).prod (Measure.pi fun _ : Fin m => ρ))) :
    let ρm : Measure (Fin m → S × (Fin T → α)) := Measure.pi fun _ : Fin m => ρ
    let supL : ℕ :=
      ⨆ p : (Fin m → S × (Fin T → α)) × (Fin m → S × (Fin T → α)),
        (errPatterns rules πStar p).ncard
    ∃ Aplus : Set (Fin m → S × (Fin T → α)),
      MeasurableSet Aplus ∧
      badEventA rules πStar ρ ε ⊆ Aplus ∧
      (ρm Aplus).toReal ≤
        2 * ((ρm.prod ρm) (symmetrizationEventB rules πStar ε (T := T) (m := m))).toReal ∧
      2 * ((ρm.prod ρm) (symmetrizationEventB rules πStar ε (T := T) (m := m))).toReal ≤
        2 * (supL : ℝ) * (2 : ℝ) ^ (-(ε * (m : ℝ) / 2)) := by
  intro ρm supL
  have hM : ∀ p : (Fin m → S × (Fin T → α)) × (Fin m → S × (Fin T → α)),
      (errPatterns rules πStar p).ncard ≤ supL :=
    fun p => le_ciSup (bddAbove_errPatterns_ncard rules πStar T m) p
  exact lemma4_symmetrization_realizable_erm hm rules hmeas hπStar ρ hε hm_ge hM hB

-- End-to-end Suslin-parametrized instantiation combining Lemma 6(c) and the Main Theorem.
theorem main_theorem_suslin_general {P Θ S α : Type*}
    [TopologicalSpace P] [PolishSpace P] [MeasurableSpace P] [BorelSpace P]
    [TopologicalSpace Θ] [T2Space Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MeasurableSpace α]
    {φ : P → Θ} (hφ_cont : Continuous φ) (hφ_surj : Function.Surjective φ)
    {F : Θ × S × α → S} (hF_meas : Measurable F)
    {T d : ℕ} (hS : 2 ≤ Fintype.card S) (hd1 : 1 ≤ d) (hT : 1 ≤ T)
    {rules : Set (S × α → S)}
    (hrules : rules = Set.range fun θ : Θ => fun q : S × α => F (θ, q))
    (hd : ndim rules ≤ (d : ℕ∞))
    {πStar : S × α → S} (hπStar : πStar ∈ rules)
    (ρ : Measure (S × (Fin T → α))) [IsProbabilityMeasure ρ]
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let m := sampleCount d (Fintype.card S) T ε δ
    let ρm : Measure (Fin m → S × (Fin T → α)) := Measure.pi fun _ : Fin m => ρ
    1 ≤ m ∧
    (∃ G : Set (Fin m → S × (Fin T → α)),
      MeasurableSet G ∧
      1 - δ < (ρm G).toReal ∧
      (∀ D ∈ G, ∀ πHat ∈ rules,
        (∀ i : Fin m, rollout πHat (D i) = rollout πStar (D i)) →
        popErr ρ (rollout πHat) (rollout πStar) ≤ ε)) ∧
    (∀ D : Fin m → S × (Fin T → α), ∃ πHat ∈ rules,
      ∀ i : Fin m, rollout πHat (D i) = rollout πStar (D i)) ∧
    (m : ℝ) ≤ polyBound (d : ℝ) (Real.log (2 * (Fintype.card S : ℝ))) ε⁻¹
      (Real.log (1 / δ)) (Real.log (2 * (T : ℝ))) ∧
    (m : ℝ) ≤ polyBound (d : ℝ) (Real.logb 2 (2 * (Fintype.card S : ℝ))) ε⁻¹
      (Real.logb 2 (1 / δ)) (Real.logb 2 (2 * (T : ℝ))) := by
  intro m ρm
  have h6c := lemma6c_suslin_parametrized (m := m) hφ_cont hφ_surj hF_meas hrules hπStar ρ ε
  exact main_theorem_general_case hS hd1 hT rules h6c.1 hd hπStar ρ hε0 hε1 hδ0 hδ1 h6c.2.2

namespace Certificate

noncomputable section

-- Target 1: Lemma 1 (Effective-Alphabet Restriction) and Lemma 2 (Natarajan's Lemma).
def effectiveAlphabetAndNatarajan.{u, v} : Prop :=
  (∀ {S : Type u} {α : Type v} [Fintype S] [Nonempty S] (rules : Set (S × α → S))
      {T n : ℕ} (Z : Fin n → S × (Fin T → α)),
      (effectiveAlphabet Z).card ≤ n * T ∧
      (effectiveDomain Z).card = Fintype.card S * (effectiveAlphabet Z).card ∧
      (effectiveDomain Z).card ≤ n * T * Fintype.card S ∧
      ndim (restrictClass rules (effectiveDomain Z)) ≤ ndim rules ∧
      (rolloutPatterns rules Z).ncard ≤ (restrictClass rules (effectiveDomain Z)).ncard) ∧
  (∀ {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
      (F : Set (X → Y)) (d : ℕ),
      ndim F ≤ (d : ℕ∞) →
      F.ncard ≤ natarajanBound (Fintype.card X) (Fintype.card Y) d ∧
      natarajanBound (Fintype.card X) (Fintype.card Y) d ≤
        (1 + Fintype.card X * (Fintype.card Y).choose 2) ^ d)

theorem checkedEffectiveAlphabetAndNatarajan.{u, v} :
    effectiveAlphabetAndNatarajan.{u, v} :=
  ⟨fun rules _ _ Z =>
      ⟨card_effectiveAlphabet_le Z,
       card_effectiveDomain_eq Z,
       card_effectiveDomain_le Z,
       ndim_restrictClass_le rules (effectiveDomain Z),
       ncard_rolloutPatterns_le_ncard_restrict rules Z⟩,
   fun F d hd =>
      ⟨natarajan_ncard_le F d hd,
       natarajanBound_le_pow (Fintype.card _) (Fintype.card _) d⟩⟩

-- Target 2: Corollary 3 (Rollout Growth Function and Natarajan Dimension).
def rolloutGrowthAndNdim.{u, v} : Prop :=
  (∀ {S : Type u} {α : Type v} [Fintype S] (rules : Set (S × α → S))
      {d T n : ℕ}, 2 ≤ Fintype.card S → 1 ≤ T → 1 ≤ n →
      ndim rules ≤ (d : ℕ∞) → ∀ Z : Fin n → S × (Fin T → α),
      ((rolloutPatterns rules Z).ncard : ℝ) ≤
        (1 + ((n : ℝ) * (T : ℝ) * (Fintype.card S : ℝ) ^ 3) / 2) ^ d ∧
      (rolloutPatterns rules Z).ncard ≤ (n * T * Fintype.card S ^ 3) ^ d) ∧
  (∀ {S : Type u} {α : Type v} [Fintype S] (rules : Set (S × α → S))
      {d T : ℕ}, 2 ≤ Fintype.card S → 1 ≤ d → 1 ≤ T →
      ndim rules ≤ (d : ℕ∞) →
      (∀ C : Finset (S × (Fin T → α)), NatarajanShatters (rolloutClass rules T) C →
        (C.card : ℝ) ≤
          2 * (d : ℝ) * Real.logb 2 (3 * (d : ℝ) * (T : ℝ) * (Fintype.card S : ℝ) ^ 3)) ∧
      ndim (rolloutClass rules T) ≤
        (Nat.floor (2 * (d : ℝ) * Real.logb 2
          (3 * (d : ℝ) * (T : ℝ) * (Fintype.card S : ℝ) ^ 3)) : ℕ∞))

theorem checkedRolloutGrowthAndNdim.{u, v} :
    rolloutGrowthAndNdim.{u, v} :=
  ⟨fun rules _ _ _ hS hT hn hd Z =>
      ⟨ncard_rolloutPatterns_le_half_pow rules hS hd Z,
       ncard_rolloutPatterns_le_pow rules hS hT hn hd Z⟩,
   fun rules _ _ hS hd1 hT hd =>
      ⟨fun C hC => card_shattered_rolloutClass_le rules hS hd1 hT hd C hC,
       ndim_rolloutClass_le rules hS hd1 hT hd⟩⟩

-- Target 3: Lemma 5 (Explicit Sample/Query Complexity and Uniform Degree-3 Polynomial).
def explicitSampleAndPolyBounds : Prop :=
  (∀ {d cardS T : ℕ} {ε δ : ℝ},
      1 ≤ d → 2 ≤ cardS → 1 ≤ T → 0 < ε → ε < 1 → 0 < δ → δ < 1 →
      let m := sampleCount d cardS T ε δ
      8 / ε ≤ (m : ℝ) ∧
      1 ≤ m ∧
      2 * ((2 * (m : ℝ) * (T : ℝ) * (cardS : ℝ) ^ 3) ^ d) *
        (2 : ℝ) ^ (-(ε * (m : ℝ) / 2)) < δ) ∧
  (∀ {d cardS T : ℕ} {ε δ : ℝ},
      1 ≤ cardS → 1 ≤ T → 0 < ε → ε < 1 → 0 < δ → δ < 1 →
      (sampleCount d cardS T ε δ : ℝ) ≤
        polyBound (d : ℝ) (Real.log (2 * (cardS : ℝ))) ε⁻¹
          (Real.log (1 / δ)) (Real.log (2 * (T : ℝ))) ∧
      polyBound (d : ℝ) (Real.log (2 * (cardS : ℝ))) ε⁻¹
          (Real.log (1 / δ)) (Real.log (2 * (T : ℝ))) ≤
        polyBound (d : ℝ) (Real.logb 2 (2 * (cardS : ℝ))) ε⁻¹
          (Real.logb 2 (1 / δ)) (Real.logb 2 (2 * (T : ℝ))))

theorem checkedExplicitSampleAndPolyBounds :
    explicitSampleAndPolyBounds :=
  ⟨fun hd hS hT hε0 hε1 hδ0 hδ1 =>
      ⟨sampleCount_ge_eight_div_eps hd hS hT hε0 hε1 hδ0 hδ1,
       sampleCount_pos hd hS hT hε0 hε1 hδ0 hδ1,
       symmetrization_rhs_lt_delta hd hS hT hε0 hε1 hδ0 hδ1⟩,
   fun hS hT hε0 hε1 hδ0 hδ1 =>
      ⟨sampleCount_le_polyBound_log hS hT hε0 hε1 hδ0 hδ1,
       polyBound_log_le_logb_two hS hT hε0 hδ0 hδ1⟩⟩

-- Target 4: Lemma 4 (Realizable ERM Symmetrization in Uncompleted Product Measure).
def realizableErmSymmetrization.{u, v} : Prop :=
  ∀ {S : Type u} {α : Type v} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace α]
    {T m : ℕ}, 1 ≤ m →
    ∀ (rules : Set (S × α → S)), (∀ π ∈ rules, Measurable π) →
    ∀ {πStar : S × α → S}, πStar ∈ rules →
    ∀ (ρ : Measure (S × (Fin T → α))) [IsProbabilityMeasure ρ] {ε : ℝ},
      0 < ε → 8 / ε ≤ (m : ℝ) →
      NullMeasurableSet (symmetrizationEventB rules πStar ε (T := T) (m := m))
        ((Measure.pi fun _ : Fin m => ρ).prod (Measure.pi fun _ : Fin m => ρ)) →
      let ρm : Measure (Fin m → S × (Fin T → α)) := Measure.pi fun _ : Fin m => ρ
      let supL : ℕ :=
        ⨆ p : (Fin m → S × (Fin T → α)) × (Fin m → S × (Fin T → α)),
          (errPatterns rules πStar p).ncard
      ∃ Aplus : Set (Fin m → S × (Fin T → α)),
        MeasurableSet Aplus ∧
        badEventA rules πStar ρ ε ⊆ Aplus ∧
        (ρm Aplus).toReal ≤
          2 * ((ρm.prod ρm) (symmetrizationEventB rules πStar ε (T := T) (m := m))).toReal ∧
        2 * ((ρm.prod ρm) (symmetrizationEventB rules πStar ε (T := T) (m := m))).toReal ≤
          2 * (supL : ℝ) * (2 : ℝ) ^ (-(ε * (m : ℝ) / 2))

theorem checkedRealizableErmSymmetrization.{u, v} :
    realizableErmSymmetrization.{u, v} :=
  fun hm rules hmeas _ hπStar ρ _ _ hε hm_ge hB =>
    lemma4_symmetrization_iSup hm rules hmeas hπStar ρ hε hm_ge hB

-- Target 5: Measurable Projection Theorem and Lemma 6 (Sufficient Measurability Conditions).
def measurableProjectionAndSufficientConditions.{u, v, w, z} : Prop :=
  (∀ {P : Type u} {Y : Type v}
      [TopologicalSpace P] [PolishSpace P] [MeasurableSpace P] [BorelSpace P]
      [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
      {E : Set (P × Y)}, MeasurableSet E → NullMeasurableSet (Prod.snd '' E) μ) ∧
  (∀ {S : Type w} {α : Type z} [Fintype S] [DecidableEq S]
      [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace α]
      {T m : ℕ} {rules : Set (S × α → S)},
      rules.Countable → (∀ π ∈ rules, Measurable π) →
      ∀ {πStar : S × α → S}, πStar ∈ rules →
      ∀ (ρ : Measure (S × (Fin T → α))) (ε : ℝ),
        let ρm : Measure (Fin m → S × (Fin T → α)) := Measure.pi fun _ : Fin m => ρ
        MeasurableSet (symmetrizationEventB rules πStar ε (T := T) (m := m)) ∧
        NullMeasurableSet (symmetrizationEventB rules πStar ε (T := T) (m := m)) (ρm.prod ρm)) ∧
  (∀ {S : Type w} {α : Type z} [Fintype S] [DecidableEq S]
      [MeasurableSpace S] [DiscreteMeasurableSpace S]
      [MeasurableSpace α] [DiscreteMeasurableSpace α] [Countable α]
      {T m : ℕ} (rules : Set (S × α → S)) (πStar : S × α → S)
      (ρ : Measure (S × (Fin T → α))) (ε : ℝ),
      let ρm : Measure (Fin m → S × (Fin T → α)) := Measure.pi fun _ : Fin m => ρ
      (∀ π ∈ rules, Measurable π) ∧
      MeasurableSet (symmetrizationEventB rules πStar ε (T := T) (m := m)) ∧
      NullMeasurableSet (symmetrizationEventB rules πStar ε (T := T) (m := m)) (ρm.prod ρm)) ∧
  (∀ {P : Type u} {Θ : Type v} {S : Type w} {α : Type z}
      [TopologicalSpace P] [PolishSpace P] [MeasurableSpace P] [BorelSpace P]
      [TopologicalSpace Θ] [T2Space Θ] [MeasurableSpace Θ] [BorelSpace Θ]
      [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
      [MeasurableSpace α]
      {φ : P → Θ}, Continuous φ → Function.Surjective φ →
      ∀ {F : Θ × S × α → S}, Measurable F →
      ∀ {T m : ℕ} {rules : Set (S × α → S)},
        rules = Set.range (fun θ : Θ => fun q : S × α => F (θ, q)) →
      ∀ {πStar : S × α → S}, πStar ∈ rules →
      ∀ (ρ : Measure (S × (Fin T → α))) [IsProbabilityMeasure ρ] (ε : ℝ),
        let ρm : Measure (Fin m → S × (Fin T → α)) := Measure.pi fun _ : Fin m => ρ
        (∀ π ∈ rules, Measurable π) ∧
        (∃ Bhat : Set (P × ((Fin m → S × (Fin T → α)) × (Fin m → S × (Fin T → α)))),
          MeasurableSet Bhat ∧
          Prod.snd '' Bhat = symmetrizationEventB rules πStar ε (T := T) (m := m)) ∧
        NullMeasurableSet (symmetrizationEventB rules πStar ε (T := T) (m := m)) (ρm.prod ρm))

theorem checkedMeasurableProjectionAndSufficientConditions.{u, v, w, z} :
    measurableProjectionAndSufficientConditions.{u, v, w, z} :=
  ⟨fun μ _ _ hE => measurable_projection_polish μ hE,
   fun hcount hmeas _ hπStar ρ ε => lemma6a_countable_rules hcount hmeas hπStar ρ ε,
   fun rules πStar ρ ε => lemma6b_countable_alphabet rules πStar ρ ε,
   fun hφc hφs _ hF _ _ _ hrules _ hπStar ρ _ ε =>
      lemma6c_suslin_parametrized hφc hφs hF hrules hπStar ρ ε⟩

-- Target 6: Proposition 7 (Threshold-Parity Automaton Sharpness and Ldim Separation).
def thresholdParitySharpness : Prop :=
  (∀ {T m : ℕ} (θStar : ℝ) (ρ : Measure (Bool × (Fin T → ℝ))) [IsProbabilityMeasure ρ] (ε : ℝ),
      let ρm : Measure (Fin m → Bool × (Fin T → ℝ)) := Measure.pi fun _ : Fin m => ρ
      (∀ π ∈ thresholdParityClass, Measurable π) ∧
      NullMeasurableSet
        (symmetrizationEventB thresholdParityClass (thresholdParity θStar) ε (T := T) (m := m))
        (ρm.prod ρm)) ∧
  ndim thresholdParityClass = 1 ∧
  vcdim thresholdParityClass = 1 ∧
  ldim thresholdParityClass = ⊤ ∧
  (∀ {T : ℕ}, 1 ≤ T →
      ((Nat.log 2 (T + 1) : ℕ) : ℕ∞) ≤ vcdim (rolloutClass thresholdParityClass T) ∧
      Nat.log 2 (T + 1) = Nat.floor (Real.logb 2 ((T : ℝ) + 1)))

theorem checkedThresholdParitySharpness :
    thresholdParitySharpness :=
  ⟨fun θStar ρ _ ε => thresholdParityClass_nullMeasurable_symmetrization θStar ρ ε,
   ndim_thresholdParityClass_eq_one,
   vcdim_thresholdParityClass_eq_one,
   ldim_thresholdParityClass_eq_top,
   fun hT => vcdim_rollout_thresholdParity_ge hT⟩

-- Target 7: Main Theorem (End-to-End ERM Solves FRL-140 — Base Cases, General Case, T = 0, Suslin).
def mainTheorem.{u, v, w, z} : Prop :=
  (∀ {S : Type w} {α : Type z} [Fintype S] [Nonempty S]
      [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace α]
      {T d : ℕ}, 1 ≤ T →
      ∀ (rules : Set (S × α → S)), ndim rules ≤ (d : ℕ∞) →
      ∀ {πStar : S × α → S}, πStar ∈ rules →
      ∀ (ρ : Measure (S × (Fin T → α))) {ε δ : ℝ},
        0 < ε → ε < 1 → 0 < δ → δ < 1 →
        (Fintype.card S ≤ 1 ∨ d = 0) →
        let m := sampleCount d (Fintype.card S) T ε δ
        m = 0 ∧
        (∃ hHat : S × (Fin T → α) → S,
          popErr ρ hHat (rollout πStar) = 0 ∧
          popErr ρ hHat (rollout πStar) ≤ ε) ∧
        (m : ℝ) ≤ polyBound (d : ℝ) (Real.log (2 * (Fintype.card S : ℝ))) ε⁻¹
          (Real.log (1 / δ)) (Real.log (2 * (T : ℝ))) ∧
        (m : ℝ) ≤ polyBound (d : ℝ) (Real.logb 2 (2 * (Fintype.card S : ℝ))) ε⁻¹
          (Real.logb 2 (1 / δ)) (Real.logb 2 (2 * (T : ℝ)))) ∧
  (∀ {S : Type w} {α : Type z} [Fintype S] [DecidableEq S]
      [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace α]
      {T d : ℕ}, 2 ≤ Fintype.card S → 1 ≤ d → 1 ≤ T →
      ∀ (rules : Set (S × α → S)), (∀ π ∈ rules, Measurable π) →
      ndim rules ≤ (d : ℕ∞) →
      ∀ {πStar : S × α → S}, πStar ∈ rules →
      ∀ (ρ : Measure (S × (Fin T → α))) [IsProbabilityMeasure ρ] {ε δ : ℝ},
        0 < ε → ε < 1 → 0 < δ → δ < 1 →
        (let m := sampleCount d (Fintype.card S) T ε δ
         NullMeasurableSet (symmetrizationEventB rules πStar ε (T := T) (m := m))
           ((Measure.pi fun _ : Fin m => ρ).prod (Measure.pi fun _ : Fin m => ρ))) →
        let m := sampleCount d (Fintype.card S) T ε δ
        let ρm : Measure (Fin m → S × (Fin T → α)) := Measure.pi fun _ : Fin m => ρ
        1 ≤ m ∧
        (∃ G : Set (Fin m → S × (Fin T → α)),
          MeasurableSet G ∧
          1 - δ < (ρm G).toReal ∧
          (∀ D ∈ G, ∀ πHat ∈ rules,
            (∀ i : Fin m, rollout πHat (D i) = rollout πStar (D i)) →
            popErr ρ (rollout πHat) (rollout πStar) ≤ ε)) ∧
        (∀ D : Fin m → S × (Fin T → α), ∃ πHat ∈ rules,
          ∀ i : Fin m, rollout πHat (D i) = rollout πStar (D i)) ∧
        (m : ℝ) ≤ polyBound (d : ℝ) (Real.log (2 * (Fintype.card S : ℝ))) ε⁻¹
          (Real.log (1 / δ)) (Real.log (2 * (T : ℝ))) ∧
        (m : ℝ) ≤ polyBound (d : ℝ) (Real.logb 2 (2 * (Fintype.card S : ℝ))) ε⁻¹
          (Real.logb 2 (1 / δ)) (Real.logb 2 (2 * (T : ℝ)))) ∧
  (∀ {P : Type u} {Θ : Type v} {S : Type w} {α : Type z}
      [TopologicalSpace P] [PolishSpace P] [MeasurableSpace P] [BorelSpace P]
      [TopologicalSpace Θ] [T2Space Θ] [MeasurableSpace Θ] [BorelSpace Θ]
      [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
      [MeasurableSpace α]
      {φ : P → Θ}, Continuous φ → Function.Surjective φ →
      ∀ {F : Θ × S × α → S}, Measurable F →
      ∀ {T d : ℕ}, 2 ≤ Fintype.card S → 1 ≤ d → 1 ≤ T →
      ∀ {rules : Set (S × α → S)},
        rules = Set.range (fun θ : Θ => fun q : S × α => F (θ, q)) →
      ndim rules ≤ (d : ℕ∞) →
      ∀ {πStar : S × α → S}, πStar ∈ rules →
      ∀ (ρ : Measure (S × (Fin T → α))) [IsProbabilityMeasure ρ] {ε δ : ℝ},
        0 < ε → ε < 1 → 0 < δ → δ < 1 →
        let m := sampleCount d (Fintype.card S) T ε δ
        let ρm : Measure (Fin m → S × (Fin T → α)) := Measure.pi fun _ : Fin m => ρ
        1 ≤ m ∧
        (∃ G : Set (Fin m → S × (Fin T → α)),
          MeasurableSet G ∧
          1 - δ < (ρm G).toReal ∧
          (∀ D ∈ G, ∀ πHat ∈ rules,
            (∀ i : Fin m, rollout πHat (D i) = rollout πStar (D i)) →
            popErr ρ (rollout πHat) (rollout πStar) ≤ ε)) ∧
        (∀ D : Fin m → S × (Fin T → α), ∃ πHat ∈ rules,
          ∀ i : Fin m, rollout πHat (D i) = rollout πStar (D i)) ∧
        (m : ℝ) ≤ polyBound (d : ℝ) (Real.log (2 * (Fintype.card S : ℝ))) ε⁻¹
          (Real.log (1 / δ)) (Real.log (2 * (T : ℝ))) ∧
        (m : ℝ) ≤ polyBound (d : ℝ) (Real.logb 2 (2 * (Fintype.card S : ℝ))) ε⁻¹
          (Real.logb 2 (1 / δ)) (Real.logb 2 (2 * (T : ℝ)))) ∧
  (∀ {S : Type w} {α : Type z} [MeasurableSpace S] [MeasurableSpace α]
      (πStar : S × α → S) (ρ : Measure (S × (Fin 0 → α))) {ε : ℝ},
      0 < ε →
      popErr ρ (fun x : S × (Fin 0 → α) => x.1) (rollout πStar) = 0 ∧
      popErr ρ (fun x : S × (Fin 0 → α) => x.1) (rollout πStar) ≤ ε)

theorem checkedMainTheorem.{u, v, w, z} :
    mainTheorem.{u, v, w, z} :=
  ⟨fun hT rules hd _ hπStar ρ _ _ hε0 hε1 hδ0 hδ1 hbase =>
      main_theorem_base_cases hT rules hd hπStar ρ hε0 hε1 hδ0 hδ1 hbase,
   fun hS hd1 hT rules hmeas hd _ hπStar ρ _ _ _ hε0 hε1 hδ0 hδ1 hB =>
      main_theorem_general_case hS hd1 hT rules hmeas hd hπStar ρ hε0 hε1 hδ0 hδ1 hB,
   fun hφc hφs _ hF _ _ hS hd1 hT _ hrules hd _ hπStar ρ _ _ _ hε0 hε1 hδ0 hδ1 =>
      main_theorem_suslin_general hφc hφs hF hS hd1 hT hrules hd hπStar ρ hε0 hε1 hδ0 hδ1,
   fun πStar ρ _ hε => main_theorem_zero_horizon πStar ρ hε⟩

end

end Certificate

end FrontierRL.LongComputation140

-- Public target comparisons and axiom reports.
example : FrontierRL.LongComputation140.Certificate.effectiveAlphabetAndNatarajan := FrontierRL.LongComputation140.Certificate.checkedEffectiveAlphabetAndNatarajan
#print axioms FrontierRL.LongComputation140.Certificate.checkedEffectiveAlphabetAndNatarajan
example : FrontierRL.LongComputation140.Certificate.rolloutGrowthAndNdim := FrontierRL.LongComputation140.Certificate.checkedRolloutGrowthAndNdim
#print axioms FrontierRL.LongComputation140.Certificate.checkedRolloutGrowthAndNdim
example : FrontierRL.LongComputation140.Certificate.explicitSampleAndPolyBounds := FrontierRL.LongComputation140.Certificate.checkedExplicitSampleAndPolyBounds
#print axioms FrontierRL.LongComputation140.Certificate.checkedExplicitSampleAndPolyBounds
example : FrontierRL.LongComputation140.Certificate.realizableErmSymmetrization := FrontierRL.LongComputation140.Certificate.checkedRealizableErmSymmetrization
#print axioms FrontierRL.LongComputation140.Certificate.checkedRealizableErmSymmetrization
example : FrontierRL.LongComputation140.Certificate.measurableProjectionAndSufficientConditions := FrontierRL.LongComputation140.Certificate.checkedMeasurableProjectionAndSufficientConditions
#print axioms FrontierRL.LongComputation140.Certificate.checkedMeasurableProjectionAndSufficientConditions
example : FrontierRL.LongComputation140.Certificate.thresholdParitySharpness := FrontierRL.LongComputation140.Certificate.checkedThresholdParitySharpness
#print axioms FrontierRL.LongComputation140.Certificate.checkedThresholdParitySharpness
example : FrontierRL.LongComputation140.Certificate.mainTheorem := FrontierRL.LongComputation140.Certificate.checkedMainTheorem
#print axioms FrontierRL.LongComputation140.Certificate.checkedMainTheorem

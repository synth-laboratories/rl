import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.MvPolynomial.Eval

set_option autoImplicit false

section Stage_Core

open scoped Classical BigOperators Topology

namespace FrontierRL.RewardRanking120

-- ============================================================================
-- Section 1: Core MDP setup, trajectories, paths, returns, and occupancies
-- ============================================================================

abbrev Edge (S A : Type*) := S × A × S
abbrev Reward (S A : Type*) := Edge S A → ℝ

@[simp] def edgeSrc {S A : Type*} (e : Edge S A) : S := e.1
@[simp] def edgeAct {S A : Type*} (e : Edge S A) : A := e.2.1
@[simp] def edgeTgt {S A : Type*} (e : Edge S A) : S := e.2.2

structure MDPModel (S A : Type*) [Fintype S] [Fintype A] where
  hA : Nonempty A
  S0 : Set S
  hS0 : S0.Nonempty
  E : Set (Edge S A)
  hTot : ∀ s : S, ∀ a : A, ∃ s' : S, (s, a, s') ∈ E
  γ : ℝ
  hγ0 : 0 < γ
  hγ1 : γ < 1

noncomputable def realSign (x : ℝ) : Int :=
  if 0 < x then 1 else if x < 0 then -1 else 0

def IsSuccIndep {S A : Type*} (R : Reward S A) : Prop :=
  ∀ s a s' s'', R (s, a, s') = R (s, a, s'')

def rInner {S A : Type*} [Fintype S] [Fintype A] (R μ : Reward S A) : ℝ :=
  ∑ e : Edge S A, R e * μ e

section PathCombinators

variable {S A : Type*}

def trajCons (e : Edge S A) (η : ℕ → Edge S A) : ℕ → Edge S A
  | 0 => e
  | n + 1 => η n

def trajTail (k : ℕ) (η : ℕ → Edge S A) : ℕ → Edge S A :=
  fun t => η (t + k)

def trajAppend : List (Edge S A) → (ℕ → Edge S A) → (ℕ → Edge S A)
  | [], η => η
  | e :: rest, η => trajCons e (trajAppend rest η)

def trajTake (k : ℕ) (η : ℕ → Edge S A) : List (Edge S A) :=
  List.ofFn (fun i : Fin k => η i)

def IsPathIn (E' : Set (Edge S A)) : S → S → List (Edge S A) → Prop
  | s, s', [] => s = s'
  | s, s', e :: rest => e ∈ E' ∧ e.1 = s ∧ IsPathIn E' e.2.2 s' rest

def ReachableIn (E' : Set (Edge S A)) (s s' : S) : Prop :=
  ∃ π, IsPathIn E' s s' π

lemma IsPathIn.mono {E₁ E₂ : Set (Edge S A)} (hsub : E₁ ⊆ E₂) :
    ∀ {s s' : S} {π : List (Edge S A)}, IsPathIn E₁ s s' π → IsPathIn E₂ s s' π
  | _, _, [], h => h
  | _, _, _ :: _, ⟨he, hs, hrest⟩ => ⟨hsub he, hs, IsPathIn.mono hsub hrest⟩

lemma IsPathIn.append {E' : Set (Edge S A)} :
    ∀ {s s₁ s₂ : S} {π₁ π₂ : List (Edge S A)},
      IsPathIn E' s s₁ π₁ → IsPathIn E' s₁ s₂ π₂ → IsPathIn E' s s₂ (π₁ ++ π₂)
  | _, _, _, [], _, h1, h2 => by simpa [IsPathIn] using h1.symm ▸ h2
  | _, _, _, _ :: _, _, ⟨he, hs, hrest⟩, h2 => ⟨he, hs, IsPathIn.append hrest h2⟩

lemma ReachableIn.refl (E' : Set (Edge S A)) (s : S) : ReachableIn E' s s :=
  ⟨[], rfl⟩

lemma ReachableIn.step {E' : Set (Edge S A)} {e : Edge S A} (he : e ∈ E') :
    ReachableIn E' e.1 e.2.2 :=
  ⟨[e], he, rfl, rfl⟩

lemma ReachableIn.trans {E' : Set (Edge S A)} {s₁ s₂ s₃ : S}
    (h1 : ReachableIn E' s₁ s₂) (h2 : ReachableIn E' s₂ s₃) : ReachableIn E' s₁ s₃ := by
  rcases h1 with ⟨π₁, hπ₁⟩
  rcases h2 with ⟨π₂, hπ₂⟩
  exact ⟨π₁ ++ π₂, hπ₁.append hπ₂⟩

lemma ReachableIn.mono {E₁ E₂ : Set (Edge S A)} (hsub : E₁ ⊆ E₂) {s s' : S}
    (h : ReachableIn E₁ s s') : ReachableIn E₂ s s' := by
  rcases h with ⟨π, hπ⟩
  exact ⟨π, hπ.mono hsub⟩

@[simp] lemma trajTail_zero (η : ℕ → Edge S A) : trajTail 0 η = η := by
  funext t; simp [trajTail]

lemma trajTail_add (k m : ℕ) (η : ℕ → Edge S A) :
    trajTail m (trajTail k η) = trajTail (k + m) η := by
  funext t
  dsimp [trajTail]
  congr 1
  omega

lemma trajCons_trajTail_one (η : ℕ → Edge S A) :
    trajCons (η 0) (trajTail 1 η) = η := by
  funext t
  cases t with
  | zero => rfl
  | succ n => simp [trajCons, trajTail]

lemma trajAppend_nil (η : ℕ → Edge S A) : trajAppend [] η = η := rfl

lemma trajAppend_cons (e : Edge S A) (rest : List (Edge S A)) (η : ℕ → Edge S A) :
    trajAppend (e :: rest) η = trajCons e (trajAppend rest η) := rfl

lemma trajAppend_append (π₁ π₂ : List (Edge S A)) (η : ℕ → Edge S A) :
    trajAppend (π₁ ++ π₂) η = trajAppend π₁ (trajAppend π₂ η) := by
  induction π₁ with
  | nil => rfl
  | cons e rest ih => simp [trajAppend, ih]

lemma trajTake_zero (η : ℕ → Edge S A) : trajTake 0 η = [] := by
  simp [trajTake]

lemma trajTake_succ (k : ℕ) (η : ℕ → Edge S A) :
    trajTake (k + 1) η = η 0 :: trajTake k (trajTail 1 η) := by
  simp [trajTake, List.ofFn_succ, trajTail]

@[simp] lemma trajTake_length (k : ℕ) (η : ℕ → Edge S A) :
    (trajTake k η).length = k := by
  simp [trajTake]

lemma trajAppend_trajTake_trajTail (k : ℕ) (η : ℕ → Edge S A) :
    trajAppend (trajTake k η) (trajTail k η) = η := by
  induction k generalizing η with
  | zero => simp [trajTake_zero, trajAppend_nil]
  | succ k ih =>
      rw [trajTake_succ, trajAppend_cons]
      have htail : trajTail (k + 1) η = trajTail k (trajTail 1 η) := by
        funext t
        dsimp [trajTail]
        rw [Nat.add_assoc]
      rw [htail, ih (trajTail 1 η), trajCons_trajTail_one]

lemma trajTake_isPathIn {E' : Set (Edge S A)} :
    ∀ (k : ℕ) {η : ℕ → Edge S A},
      (∀ t, η t ∈ E') → (∀ t, (η t).2.2 = (η (t + 1)).1) →
      IsPathIn E' (η 0).1 (η k).1 (trajTake k η)
  | 0, _, _, _ => by simp [trajTake_zero, IsPathIn]
  | k + 1, η, hE, hlink => by
      rw [trajTake_succ]
      refine ⟨hE 0, rfl, ?_⟩
      have hih := trajTake_isPathIn k (η := trajTail 1 η) (fun t => hE (t + 1))
        (fun t => by simpa [trajTail, Nat.add_right_comm] using hlink (t + 1))
      have h0 : (trajTail 1 η 0).1 = (η 0).2.2 := by simpa [trajTail] using (hlink 0).symm
      have hk : (trajTail 1 η k).1 = (η (k + 1)).1 := by simp [trajTail]
      rw [← h0, ← hk]
      exact hih

end PathCombinators

namespace MDPModel

variable {S A : Type*} [Fintype S] [Fintype A]

def IsTrajFrom (M : MDPModel S A) (s : S) (η : ℕ → Edge S A) : Prop :=
  (∀ t, η t ∈ M.E) ∧ (η 0).1 = s ∧ (∀ t, (η t).2.2 = (η (t + 1)).1)

def XiFrom (M : MDPModel S A) (s : S) : Set (ℕ → Edge S A) :=
  { η | M.IsTrajFrom s η }

def Xi (M : MDPModel S A) : Set (ℕ → Edge S A) :=
  ⋃ s0 ∈ M.S0, M.XiFrom s0

def Sfeas (M : MDPModel S A) : Set S :=
  { s | ∃ s0 ∈ M.S0, ReachableIn M.E s0 s }

def Efeas (M : MDPModel S A) : Set (Edge S A) :=
  { e ∈ M.E | e.1 ∈ M.Sfeas }

def EdgeIn (M : MDPModel S A) (C : Set S) : Set (Edge S A) :=
  { e ∈ M.Efeas | e.1 ∈ C ∧ e.2.2 ∈ C }

def IsSCC (M : MDPModel S A) (C : Set S) : Prop :=
  C ⊆ M.Sfeas ∧ C.Nonempty ∧
    (∀ u ∈ C, ∀ v ∈ C, ReachableIn M.Efeas u v) ∧
    (∀ u ∈ C, ∀ v ∈ M.Sfeas, ReachableIn M.Efeas u v → ReachableIn M.Efeas v u → v ∈ C)

def ReachFrom (M : MDPModel S A) (C : Set S) : Set S :=
  { s ∈ M.Sfeas | ∃ u ∈ C, ReachableIn M.Efeas u s }

def XiIn (M : MDPModel S A) (C : Set S) (u : S) : Set (ℕ → Edge S A) :=
  { η | (∀ t, η t ∈ M.EdgeIn C) ∧ (η 0).1 = u ∧ (∀ t, (η t).2.2 = (η (t + 1)).1) }

noncomputable def ret (M : MDPModel S A) (R : Reward S A) (η : ℕ → Edge S A) : ℝ :=
  ∑' t : ℕ, M.γ ^ t * R (η t)

def pathRet (M : MDPModel S A) (R : Reward S A) : List (Edge S A) → ℝ
  | [] => 0
  | e :: rest => R e + M.γ * M.pathRet R rest

def pathMap (M : MDPModel S A) (R : Reward S A) (π : List (Edge S A)) (x : ℝ) : ℝ :=
  M.pathRet R π + M.γ ^ π.length * x

noncomputable def occ (M : MDPModel S A) (η : ℕ → Edge S A) : Reward S A :=
  fun e => ∑' t : ℕ, if η t = e then M.γ ^ t else 0

def MSet (M : MDPModel S A) : Set (Reward S A) :=
  M.occ '' M.Xi

def DSet (M : MDPModel S A) : Set (Reward S A) :=
  { d | ∃ m1 ∈ M.MSet, ∃ m2 ∈ M.MSet, d = m1 - m2 }

def OrdEquiv (M : MDPModel S A) (R R' : Reward S A) : Prop :=
  ∀ ξ ∈ M.Xi, ∀ ζ ∈ M.Xi, M.ret R ξ ≤ M.ret R ζ ↔ M.ret R' ξ ≤ M.ret R' ζ

def EquivClass (M : MDPModel S A) (R : Reward S A) : Set (Reward S A) :=
  { R' | M.OrdEquiv R R' }

def V0 (M : MDPModel S A) : Set (Reward S A) :=
  { ΔR | ∀ d ∈ M.DSet, rInner ΔR d = 0 }

def IsPotentialShift (M : MDPModel S A) (ΔR : Reward S A) : Prop :=
  ∃ (Φ : S → ℝ) (k : ℝ), (∀ s0 ∈ M.S0, Φ s0 = k) ∧
    ∀ e ∈ M.Efeas, ΔR e = M.γ * Φ e.2.2 - Φ e.1

def CardinalOrbit (M : MDPModel S A) (R : Reward S A) : Set (Reward S A) :=
  { R' | ∃ c : ℝ, 0 < c ∧ ∃ ΔR ∈ M.V0, R' = c • R + ΔR }

def CardinallyRigid (M : MDPModel S A) (R : Reward S A) : Prop :=
  M.EquivClass R = M.CardinalOrbit R

def Ks (M : MDPModel S A) (R : Reward S A) (s : S) : Set ℝ :=
  M.ret R '' M.XiFrom s

def K (M : MDPModel S A) (R : Reward S A) : Set ℝ :=
  M.ret R '' M.Xi

def KC (M : MDPModel S A) (R : Reward S A) (C : Set S) (u : S) : Set ℝ :=
  M.ret R '' M.XiIn C u

def IsIntervalSCC (M : MDPModel S A) (R : Reward S A) (C : Set S) : Prop :=
  M.IsSCC C ∧ ∃ u0 ∈ C, ∃ a b : ℝ, a < b ∧ Set.Icc a b ⊆ M.KC R C u0

-- ============================================================================
-- Section 2: Feasibility, SCCs, and trajectory combinator closure
-- ============================================================================

lemma S0_subset_Sfeas (M : MDPModel S A) : M.S0 ⊆ M.Sfeas :=
  fun s hs => ⟨s, hs, ReachableIn.refl M.E s⟩

lemma Efeas_subset_E (M : MDPModel S A) : M.Efeas ⊆ M.E :=
  fun _ he => he.1

lemma Efeas_tgt_mem_Sfeas (M : MDPModel S A) {e : Edge S A} (he : e ∈ M.Efeas) :
    e.2.2 ∈ M.Sfeas := by
  rcases he.2 with ⟨s0, hs0, hreach⟩
  exact ⟨s0, hs0, hreach.trans (ReachableIn.step he.1)⟩

lemma isPathIn_E_to_Efeas (M : MDPModel S A) :
    ∀ {s s' : S} {π : List (Edge S A)},
      IsPathIn M.E s s' π → s ∈ M.Sfeas → IsPathIn M.Efeas s s' π ∧ s' ∈ M.Sfeas
  | _, _, [], h, hs => ⟨h, h ▸ hs⟩
  | _, _, e :: rest, ⟨he, hsrc, hrest⟩, hs => by
      have he' : e ∈ M.Efeas := ⟨he, hsrc.symm ▸ hs⟩
      have htgt : e.2.2 ∈ M.Sfeas := M.Efeas_tgt_mem_Sfeas he'
      have ih := M.isPathIn_E_to_Efeas hrest htgt
      exact ⟨⟨he', hsrc, ih.1⟩, ih.2⟩

lemma reachableIn_E_iff_Efeas (M : MDPModel S A) {s s' : S} (hs : s ∈ M.Sfeas) :
    ReachableIn M.E s s' ↔ ReachableIn M.Efeas s s' := by
  constructor
  · rintro ⟨π, hπ⟩
    exact ⟨π, (M.isPathIn_E_to_Efeas hπ hs).1⟩
  · exact ReachableIn.mono M.Efeas_subset_E

lemma scc_path_inside (M : MDPModel S A) {C : Set S} (hC : M.IsSCC C) :
    ∀ {u v : S} {π : List (Edge S A)},
      u ∈ C → v ∈ C → IsPathIn M.Efeas u v π → IsPathIn (M.EdgeIn C) u v π
  | _, _, [], _, _, h => h
  | u, v, e :: rest, hu, hv, ⟨he, hsrc, hrest⟩ => by
      have hreach_ut : ReachableIn M.Efeas u e.2.2 := by
        rw [← hsrc]
        exact ReachableIn.step he
      have hreach_tv : ReachableIn M.Efeas e.2.2 v := ⟨rest, hrest⟩
      have hreach_vu : ReachableIn M.Efeas v u := hC.2.2.1 v hv u hu
      have htgt_C : e.2.2 ∈ C :=
        hC.2.2.2 u hu e.2.2 (M.Efeas_tgt_mem_Sfeas he) hreach_ut (hreach_tv.trans hreach_vu)
      exact ⟨⟨he, hsrc.symm ▸ hu, htgt_C⟩, hsrc, M.scc_path_inside hC htgt_C hv hrest⟩

lemma scc_reachableIn_edgeIn (M : MDPModel S A) {C : Set S} (hC : M.IsSCC C)
    {u v : S} (hu : u ∈ C) (hv : v ∈ C) : ReachableIn (M.EdgeIn C) u v := by
  rcases hC.2.2.1 u hu v hv with ⟨π, hπ⟩
  exact ⟨π, M.scc_path_inside hC hu hv hπ⟩

lemma reachFrom_mem_of_edge (M : MDPModel S A) {C : Set S} {e : Edge S A}
    (he : e ∈ M.Efeas) (hs : e.1 ∈ M.ReachFrom C) : e.2.2 ∈ M.ReachFrom C := by
  rcases hs with ⟨_, u, hu, hreach⟩
  exact ⟨M.Efeas_tgt_mem_Sfeas he, u, hu, hreach.trans (ReachableIn.step he)⟩

noncomputable def defaultOut (M : MDPModel S A) (s : S) : Edge S A :=
  let a := Classical.choice M.hA
  (s, a, (M.hTot s a).choose)

lemma defaultOut_mem (M : MDPModel S A) (s : S) : M.defaultOut s ∈ M.E := by
  dsimp [defaultOut]
  exact (M.hTot s (Classical.choice M.hA)).choose_spec

@[simp] lemma defaultOut_src (M : MDPModel S A) (s : S) : (M.defaultOut s).1 = s := rfl

noncomputable def defaultTraj (M : MDPModel S A) (s : S) : ℕ → Edge S A
  | 0 => M.defaultOut s
  | n + 1 => M.defaultOut (M.defaultTraj s n).2.2

lemma defaultTraj_mem_XiFrom (M : MDPModel S A) (s : S) :
    M.defaultTraj s ∈ M.XiFrom s := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    cases t with
    | zero => exact M.defaultOut_mem s
    | succ n => exact M.defaultOut_mem _
  · simp [defaultTraj]
  · intro t
    simp [defaultTraj]

lemma XiFrom_nonempty (M : MDPModel S A) (s : S) : (M.XiFrom s).Nonempty :=
  ⟨M.defaultTraj s, M.defaultTraj_mem_XiFrom s⟩

lemma Xi_nonempty (M : MDPModel S A) : M.Xi.Nonempty := by
  rcases M.hS0 with ⟨s0, hs0⟩
  exact ⟨M.defaultTraj s0, Set.mem_biUnion hs0 (M.defaultTraj_mem_XiFrom s0)⟩

lemma trajCons_mem_XiFrom (M : MDPModel S A) {e : Edge S A} {η : ℕ → Edge S A}
    (he : e ∈ M.E) (hη : η ∈ M.XiFrom e.2.2) :
    trajCons e η ∈ M.XiFrom e.1 := by
  refine ⟨?_, rfl, ?_⟩
  · intro t
    cases t with
    | zero => exact he
    | succ n => exact hη.1 n
  · intro t
    cases t with
    | zero => exact hη.2.1.symm
    | succ n => exact hη.2.2 n

lemma trajTail_mem_XiFrom (M : MDPModel S A) {s : S} {η : ℕ → Edge S A}
    (hη : η ∈ M.XiFrom s) (k : ℕ) :
    trajTail k η ∈ M.XiFrom (η k).1 := by
  refine ⟨fun t => hη.1 (t + k), by simp [trajTail], fun t => ?_⟩
  simpa [trajTail, Nat.add_right_comm] using hη.2.2 (t + k)

lemma trajAppend_mem_XiFrom (M : MDPModel S A) :
    ∀ {s s' : S} {π : List (Edge S A)} {η : ℕ → Edge S A},
      IsPathIn M.E s s' π → η ∈ M.XiFrom s' → trajAppend π η ∈ M.XiFrom s
  | _, _, [], _, hπ, hη => by simpa [IsPathIn] using hπ ▸ hη
  | _, _, e :: rest, _, ⟨he, hsrc, hrest⟩, hη => by
      subst hsrc
      exact M.trajCons_mem_XiFrom he (M.trajAppend_mem_XiFrom hrest hη)

lemma XiIn_subset_XiFrom (M : MDPModel S A) {C : Set S} {u : S} :
    M.XiIn C u ⊆ M.XiFrom u :=
  fun _ h => ⟨fun t => (h.1 t).1.1, h.2.1, h.2.2⟩

lemma KC_subset_Ks (M : MDPModel S A) (R : Reward S A) {C : Set S} {u : S} :
    M.KC R C u ⊆ M.Ks R u :=
  Set.image_mono M.XiIn_subset_XiFrom

lemma XiFrom_mem_Efeas (M : MDPModel S A) {s : S} (hs : s ∈ M.Sfeas) {η : ℕ → Edge S A}
    (hη : η ∈ M.XiFrom s) (t : ℕ) : η t ∈ M.Efeas := by
  have hpath : IsPathIn M.E s (η t).1 (trajTake t η) := by
    rw [← hη.2.1]
    exact trajTake_isPathIn t hη.1 hη.2.2
  exact ⟨hη.1 t, (M.isPathIn_E_to_Efeas hpath hs).2⟩

lemma Xi_mem_Efeas (M : MDPModel S A) {ξ : ℕ → Edge S A} (hξ : ξ ∈ M.Xi) (t : ℕ) :
    ξ t ∈ M.Efeas := by
  rcases Set.mem_iUnion₂.1 hξ with ⟨s0, hs0, hξ0⟩
  exact M.XiFrom_mem_Efeas (M.S0_subset_Sfeas hs0) hξ0 t

lemma trajAppend_mem_XiIn (M : MDPModel S A) {C : Set S} :
    ∀ {u v : S} {π : List (Edge S A)} {η : ℕ → Edge S A},
      IsPathIn (M.EdgeIn C) u v π → η ∈ M.XiIn C v → trajAppend π η ∈ M.XiIn C u
  | _, _, [], _, hπ, hη => by simpa [IsPathIn] using hπ ▸ hη
  | _, _, e :: rest, _, ⟨he, hsrc, hrest⟩, hη => by
      subst hsrc
      have htail := M.trajAppend_mem_XiIn hrest hη
      refine ⟨?_, rfl, ?_⟩
      · intro t; cases t with | zero => exact he | succ n => exact htail.1 n
      · intro t; cases t with | zero => exact htail.2.1.symm | succ n => exact htail.2.2 n

-- ============================================================================
-- Section 3: Summability, return identities, and inner-product duality
-- ============================================================================

noncomputable def rewardBound (R : Reward S A) : ℝ :=
  ∑ e : Edge S A, |R e|

lemma rewardBound_nonneg (R : Reward S A) : 0 ≤ rewardBound R :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma abs_reward_le_bound (R : Reward S A) (e : Edge S A) : |R e| ≤ rewardBound R :=
  Finset.single_le_sum (f := fun e' => |R e'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ e)

lemma summable_geom_mul_reward (M : MDPModel S A) (R : Reward S A) (η : ℕ → Edge S A) :
    Summable (fun t : ℕ => M.γ ^ t * R (η t)) := by
  have hgeom : Summable (fun t : ℕ => M.γ ^ t * rewardBound R) :=
    (summable_geometric_of_lt_one M.hγ0.le M.hγ1).mul_right (rewardBound R)
  refine Summable.of_norm_bounded (g := fun t => M.γ ^ t * rewardBound R) hgeom fun t => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg M.hγ0.le t)]
  exact mul_le_mul_of_nonneg_left (abs_reward_le_bound R (η t)) (pow_nonneg M.hγ0.le t)

lemma summable_occ_term (M : MDPModel S A) (η : ℕ → Edge S A) (e : Edge S A) :
    Summable (fun t : ℕ => if η t = e then M.γ ^ t else (0 : ℝ)) := by
  have hgeom : Summable (fun t : ℕ => M.γ ^ t) :=
    summable_geometric_of_lt_one M.hγ0.le M.hγ1
  refine Summable.of_norm_bounded (g := fun t => M.γ ^ t) hgeom fun t => ?_
  split_ifs
  · rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg M.hγ0.le t)]
  · simp [pow_nonneg M.hγ0.le t]

lemma ret_eq_rInner_occ (M : MDPModel S A) (R : Reward S A) (η : ℕ → Edge S A) :
    M.ret R η = rInner R (M.occ η) := by
  unfold ret rInner occ
  have h1 : ∀ e : Edge S A,
      R e * (∑' t : ℕ, if η t = e then M.γ ^ t else (0 : ℝ)) =
      ∑' t : ℕ, R e * (if η t = e then M.γ ^ t else (0 : ℝ)) :=
    fun e => (tsum_mul_left).symm
  simp_rw [h1]
  rw [← Summable.tsum_finsetSum (s := Finset.univ)
    (fun e _ => (M.summable_occ_term η e).mul_left (R e))]
  congr 1
  ext t
  rw [Finset.sum_eq_single (η t)]
  · simp [mul_comm]
  · intro e _ hne
    simp [Ne.symm hne]
  · intro h
    exact (h (Finset.mem_univ _)).elim

lemma ret_cons (M : MDPModel S A) (R : Reward S A) (e : Edge S A) (η : ℕ → Edge S A) :
    M.ret R (trajCons e η) = R e + M.γ * M.ret R η := by
  unfold ret
  rw [(M.summable_geom_mul_reward R (trajCons e η)).tsum_eq_zero_add]
  simp only [trajCons, pow_zero, one_mul]
  congr 1
  rw [← tsum_mul_left]
  congr 1
  ext t
  rw [pow_succ']
  ring

lemma ret_append (M : MDPModel S A) (R : Reward S A) :
    ∀ (π : List (Edge S A)) (η : ℕ → Edge S A),
      M.ret R (trajAppend π η) = M.pathMap R π (M.ret R η)
  | [], η => by simp [trajAppend, pathMap, pathRet]
  | e :: rest, η => by
      rw [trajAppend_cons, M.ret_cons, M.ret_append R rest η]
      simp only [pathMap, pathRet, List.length_cons, pow_succ']
      ring

lemma ret_split (M : MDPModel S A) (R : Reward S A) (k : ℕ) (η : ℕ → Edge S A) :
    M.ret R η = M.pathMap R (trajTake k η) (M.ret R (trajTail k η)) := by
  conv_lhs => rw [← trajAppend_trajTake_trajTail k η]
  exact M.ret_append R (trajTake k η) (trajTail k η)

lemma ret_add (M : MDPModel S A) (R₁ R₂ : Reward S A) (η : ℕ → Edge S A) :
    M.ret (R₁ + R₂) η = M.ret R₁ η + M.ret R₂ η := by
  simp [ret_eq_rInner_occ, rInner, add_mul, Finset.sum_add_distrib]

lemma ret_smul (M : MDPModel S A) (c : ℝ) (R : Reward S A) (η : ℕ → Edge S A) :
    M.ret (c • R) η = c * M.ret R η := by
  simp [ret_eq_rInner_occ, rInner, mul_assoc, Finset.mul_sum]

lemma ret_sub (M : MDPModel S A) (R₁ R₂ : Reward S A) (η : ℕ → Edge S A) :
    M.ret (R₁ - R₂) η = M.ret R₁ η - M.ret R₂ η := by
  simp [ret_eq_rInner_occ, rInner, sub_mul, Finset.sum_sub_distrib]

lemma ret_zero (M : MDPModel S A) (η : ℕ → Edge S A) : M.ret 0 η = 0 := by
  simp [ret]

lemma ret_const_edge (M : MDPModel S A) (R : Reward S A) (e : Edge S A) :
    M.ret R (fun _ => e) = R e / (1 - M.γ) := by
  unfold ret
  rw [tsum_mul_right, tsum_geometric_of_lt_one M.hγ0.le M.hγ1]
  ring

lemma abs_ret_le (M : MDPModel S A) (R : Reward S A) (η : ℕ → Edge S A) :
    |M.ret R η| ≤ rewardBound R / (1 - M.γ) := by
  unfold ret
  have hsum := M.summable_geom_mul_reward R η
  have hgeom : Summable (fun t : ℕ => M.γ ^ t * rewardBound R) :=
    (summable_geometric_of_lt_one M.hγ0.le M.hγ1).mul_right (rewardBound R)
  have h1 : |∑' t : ℕ, M.γ ^ t * R (η t)| ≤ ∑' t : ℕ, |M.γ ^ t * R (η t)| :=
    norm_tsum_le_tsum_norm hsum.norm
  have h2 : ∑' t : ℕ, |M.γ ^ t * R (η t)| ≤ ∑' t : ℕ, M.γ ^ t * rewardBound R := by
    refine Summable.tsum_le_tsum (fun t => ?_) hsum.norm hgeom
    rw [abs_mul, abs_of_nonneg (pow_nonneg M.hγ0.le t)]
    exact mul_le_mul_of_nonneg_left (abs_reward_le_bound R (η t)) (pow_nonneg M.hγ0.le t)
  calc |∑' t : ℕ, M.γ ^ t * R (η t)|
      ≤ ∑' t : ℕ, M.γ ^ t * rewardBound R := h1.trans h2
    _ = (∑' t : ℕ, M.γ ^ t) * rewardBound R := tsum_mul_right
    _ = (1 - M.γ)⁻¹ * rewardBound R := by rw [tsum_geometric_of_lt_one M.hγ0.le M.hγ1]
    _ = rewardBound R / (1 - M.γ) := by ring

lemma abs_ret_sub_le_of_eq_prefix (M : MDPModel S A) (R : Reward S A)
    {η₁ η₂ : ℕ → Edge S A} {N : ℕ} (hpre : ∀ t < N, η₁ t = η₂ t) :
    |M.ret R η₁ - M.ret R η₂| ≤ M.γ ^ N * (2 * rewardBound R / (1 - M.γ)) := by
  have htake : trajTake N η₁ = trajTake N η₂ := by
    simp only [trajTake]
    congr 1
    funext i
    exact hpre i.1 i.2
  rw [M.ret_split R N η₁, M.ret_split R N η₂, htake]
  simp only [pathMap, trajTake_length]
  have hdiff :
      M.pathRet R (trajTake N η₂) + M.γ ^ N * M.ret R (trajTail N η₁) -
        (M.pathRet R (trajTake N η₂) + M.γ ^ N * M.ret R (trajTail N η₂)) =
      M.γ ^ N * (M.ret R (trajTail N η₁) - M.ret R (trajTail N η₂)) := by ring
  rw [hdiff, abs_mul, abs_of_nonneg (pow_nonneg M.hγ0.le N)]
  have htri : |M.ret R (trajTail N η₁) - M.ret R (trajTail N η₂)| ≤
      2 * rewardBound R / (1 - M.γ) := by
    have h1 := M.abs_ret_le R (trajTail N η₁)
    have h2 := M.abs_ret_le R (trajTail N η₂)
    calc |M.ret R (trajTail N η₁) - M.ret R (trajTail N η₂)|
        ≤ |M.ret R (trajTail N η₁)| + |M.ret R (trajTail N η₂)| := abs_sub _ _
      _ ≤ rewardBound R / (1 - M.γ) + rewardBound R / (1 - M.γ) := add_le_add h1 h2
      _ = 2 * rewardBound R / (1 - M.γ) := by ring
  exact mul_le_mul_of_nonneg_left htri (pow_nonneg M.hγ0.le N)

lemma ret_eq_of_eq_on_Efeas (M : MDPModel S A) {R₁ R₂ : Reward S A}
    (heq : ∀ e ∈ M.Efeas, R₁ e = R₂ e) {s : S} (hs : s ∈ M.Sfeas)
    {η : ℕ → Edge S A} (hη : η ∈ M.XiFrom s) :
    M.ret R₁ η = M.ret R₂ η := by
  unfold ret
  congr 1
  ext t
  rw [heq (η t) (M.XiFrom_mem_Efeas hs hη t)]

lemma ret_eq_of_eq_on_Efeas_Xi (M : MDPModel S A) {R₁ R₂ : Reward S A}
    (heq : ∀ e ∈ M.Efeas, R₁ e = R₂ e) {ξ : ℕ → Edge S A} (hξ : ξ ∈ M.Xi) :
    M.ret R₁ ξ = M.ret R₂ ξ := by
  rcases Set.mem_iUnion₂.1 hξ with ⟨s0, hs0, hξ0⟩
  exact M.ret_eq_of_eq_on_Efeas heq (M.S0_subset_Sfeas hs0) hξ0

lemma ret_potential_telescope (M : MDPModel S A) (Φ : S → ℝ) {R : Reward S A}
    {s : S} {η : ℕ → Edge S A} (hη : η ∈ M.XiFrom s)
    (hpot : ∀ t, R (η t) = M.γ * Φ (η t).2.2 - Φ (η t).1) :
    M.ret R η = -Φ s := by
  have hpart : ∀ N : ℕ,
      (∑ t ∈ Finset.range N, M.γ ^ t * R (η t)) = M.γ ^ N * Φ (η N).1 - Φ s := by
    intro N
    induction N with
    | zero => simp [hη.2.1]
    | succ n ih =>
        rw [Finset.sum_range_succ, ih, hpot n, hη.2.2 n, pow_succ']
        ring
  have hsum := M.summable_geom_mul_reward R η
  have htend1 : Filter.Tendsto (fun N => ∑ t ∈ Finset.range N, M.γ ^ t * R (η t))
      Filter.atTop (nhds (M.ret R η)) := hsum.hasSum.tendsto_sum_nat
  have hΦbdd : ∃ B : ℝ, ∀ u : S, |Φ u| ≤ B :=
    ⟨∑ u : S, |Φ u|, fun u =>
      Finset.single_le_sum (f := fun u' => |Φ u'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ u)⟩
  rcases hΦbdd with ⟨B, hB⟩
  have hpow0 : Filter.Tendsto (fun N : ℕ => M.γ ^ N * Φ (η N).1) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hB1 : 0 < B + 1 := by
      have h0 : 0 ≤ B := (abs_nonneg (Φ s)).trans (hB s)
      linarith
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one M.hγ0.le M.hγ1
    rw [Metric.tendsto_atTop] at hpow
    obtain ⟨N, hN⟩ := hpow (ε / (B + 1)) (div_pos hε hB1)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (pow_nonneg M.hγ0.le n)]
    have hgn : M.γ ^ n < ε / (B + 1) := by
      have := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg M.hγ0.le n)] at this
    calc M.γ ^ n * |Φ (η n).1|
        ≤ M.γ ^ n * B := mul_le_mul_of_nonneg_left (hB _) (pow_nonneg M.hγ0.le n)
      _ ≤ M.γ ^ n * (B + 1) := by
          have := pow_nonneg M.hγ0.le n; nlinarith
      _ < (ε / (B + 1)) * (B + 1) := mul_lt_mul_of_pos_right hgn hB1
      _ = ε := div_mul_cancel₀ ε hB1.ne'
  have htend2 : Filter.Tendsto (fun N => M.γ ^ N * Φ (η N).1 - Φ s)
      Filter.atTop (nhds (0 - Φ s)) := hpow0.sub tendsto_const_nhds
  rw [zero_sub] at htend2
  have htend1' : Filter.Tendsto (fun N => M.γ ^ N * Φ (η N).1 - Φ s)
      Filter.atTop (nhds (M.ret R η)) := by
    simpa [hpart] using htend1
  exact tendsto_nhds_unique htend1' htend2

-- ============================================================================
-- Section 4: Compactness of trajectory sets and continuity of return / occ
-- ============================================================================

lemma isCompact_XiFrom_discrete (M : MDPModel S A) (s : S) :
    @IsCompact (ℕ → Edge S A) (@Pi.topologicalSpace ℕ (fun _ => Edge S A) (fun _ => ⊥))
      (M.XiFrom s) := by
  letI : TopologicalSpace (Edge S A) := ⊥
  haveI : DiscreteTopology (Edge S A) := ⟨rfl⟩
  haveI : CompactSpace (Edge S A) := Finite.compactSpace
  haveI : CompactSpace (ℕ → Edge S A) := Pi.compactSpace
  have hcl : IsClosed (M.XiFrom s) := by
    have heq : M.XiFrom s =
        (⋂ t : ℕ, { η : ℕ → Edge S A | η t ∈ M.E }) ∩
        { η : ℕ → Edge S A | (η 0).1 = s } ∩
        (⋂ t : ℕ, { η : ℕ → Edge S A | (η t).2.2 = (η (t + 1)).1 }) := by
      ext η
      simp [XiFrom, IsTrajFrom, and_assoc]
    rw [heq]
    have happly : ∀ t : ℕ, Continuous (fun η : ℕ → Edge S A => η t) := continuous_apply
    refine ((isClosed_iInter fun t => ?_).inter ?_).inter (isClosed_iInter fun t => ?_)
    · exact isClosed_discrete M.E |>.preimage (happly t)
    · exact isClosed_discrete { e : Edge S A | e.1 = s } |>.preimage (happly 0)
    · have hcont : Continuous (fun η : ℕ → Edge S A => (η t, η (t + 1))) :=
        (happly t).prodMk (happly (t + 1))
      exact isClosed_discrete { p : Edge S A × Edge S A | p.1.2.2 = p.2.1 } |>.preimage hcont
  exact hcl.isCompact

lemma isCompact_Xi_discrete (M : MDPModel S A) :
    @IsCompact (ℕ → Edge S A) (@Pi.topologicalSpace ℕ (fun _ => Edge S A) (fun _ => ⊥))
      M.Xi := by
  letI : TopologicalSpace (Edge S A) := ⊥
  exact (Set.toFinite M.S0).isCompact_biUnion fun s0 _ => M.isCompact_XiFrom_discrete s0

lemma continuous_ret_discrete (M : MDPModel S A) (R : Reward S A) :
    @Continuous (ℕ → Edge S A) ℝ
      (@Pi.topologicalSpace ℕ (fun _ => Edge S A) (fun _ => ⊥)) _ (M.ret R) := by
  letI : TopologicalSpace (Edge S A) := ⊥
  haveI : DiscreteTopology (Edge S A) := ⟨rfl⟩
  rw [continuous_iff_continuousAt]
  intro η₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  set C := 2 * rewardBound R / (1 - M.γ) + 1
  have hC : 0 < C := by
    have h1 : 0 < 1 - M.γ := sub_pos.2 M.hγ1
    have h2 : 0 ≤ 2 * rewardBound R / (1 - M.γ) :=
      div_nonneg (mul_nonneg (by norm_num) (rewardBound_nonneg R)) h1.le
    linarith
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one M.hγ0.le M.hγ1
  rw [Metric.tendsto_atTop] at hpow
  obtain ⟨N, hN⟩ := hpow (ε / C) (div_pos hε hC)
  have hγN : M.γ ^ N < ε / C := by
    have := hN N le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg M.hγ0.le N)] at this
  have hU_open : IsOpen { η : ℕ → Edge S A | ∀ t < N, η t = η₀ t } := by
    have hset : { η : ℕ → Edge S A | ∀ t < N, η t = η₀ t } =
        ⋂ t ∈ Finset.range N, (fun η : ℕ → Edge S A => η t) ⁻¹' {η₀ t} := by
      ext η; simp [Finset.mem_range]
    rw [hset]
    have happly : ∀ t : ℕ, Continuous (fun η : ℕ → Edge S A => η t) := continuous_apply
    exact isOpen_biInter_finset fun t _ =>
      (isOpen_discrete {η₀ t}).preimage (happly t)
  have hU_mem : η₀ ∈ { η : ℕ → Edge S A | ∀ t < N, η t = η₀ t } := fun _ _ => rfl
  refine Filter.mem_of_superset (hU_open.mem_nhds hU_mem) fun η hη => ?_
  change dist (M.ret R η) (M.ret R η₀) < ε
  rw [Real.dist_eq]
  have hbd := M.abs_ret_sub_le_of_eq_prefix R hη
  have hCge : 2 * rewardBound R / (1 - M.γ) ≤ C := by simp [C]
  calc |M.ret R η - M.ret R η₀|
      ≤ M.γ ^ N * (2 * rewardBound R / (1 - M.γ)) := hbd
    _ ≤ M.γ ^ N * C := mul_le_mul_of_nonneg_left hCge (pow_nonneg M.hγ0.le N)
    _ < (ε / C) * C := mul_lt_mul_of_pos_right hγN hC
    _ = ε := div_mul_cancel₀ ε hC.ne'

lemma isCompact_Ks (M : MDPModel S A) (R : Reward S A) (s : S) :
    IsCompact (M.Ks R s) := by
  letI : TopologicalSpace (Edge S A) := ⊥
  exact (M.isCompact_XiFrom_discrete s).image (M.continuous_ret_discrete R)

lemma Ks_nonempty (M : MDPModel S A) (R : Reward S A) (s : S) :
    (M.Ks R s).Nonempty :=
  (M.XiFrom_nonempty s).image (M.ret R)

lemma isCompact_K (M : MDPModel S A) (R : Reward S A) :
    IsCompact (M.K R) := by
  letI : TopologicalSpace (Edge S A) := ⊥
  exact M.isCompact_Xi_discrete.image (M.continuous_ret_discrete R)

lemma K_nonempty (M : MDPModel S A) (R : Reward S A) :
    (M.K R).Nonempty :=
  M.Xi_nonempty.image (M.ret R)

lemma K_eq_biUnion_Ks (M : MDPModel S A) (R : Reward S A) :
    M.K R = ⋃ s0 ∈ M.S0, M.Ks R s0 := by
  ext x
  simp only [K, Ks, Xi, Set.mem_image, Set.mem_iUnion]
  constructor
  · rintro ⟨η, ⟨s0, hs0, hη⟩, rfl⟩
    exact ⟨s0, hs0, η, hη, rfl⟩
  · rintro ⟨s0, hs0, η, hη, rfl⟩
    exact ⟨η, ⟨s0, hs0, hη⟩, rfl⟩

lemma continuous_occ_discrete (M : MDPModel S A) :
    @Continuous (ℕ → Edge S A) (Reward S A)
      (@Pi.topologicalSpace ℕ (fun _ => Edge S A) (fun _ => ⊥)) _ M.occ := by
  letI : TopologicalSpace (Edge S A) := ⊥
  refine continuous_pi fun e => ?_
  have heq : (fun η => M.occ η e) = M.ret (fun e' => if e' = e then 1 else 0) := by
    funext η
    unfold occ ret
    congr 1
    funext t
    by_cases h : η t = e <;> simp [h]
  rw [heq]
  exact M.continuous_ret_discrete _

lemma isCompact_MSet (M : MDPModel S A) : IsCompact M.MSet := by
  letI : TopologicalSpace (Edge S A) := ⊥
  exact M.isCompact_Xi_discrete.image M.continuous_occ_discrete

lemma isCompact_DSet (M : MDPModel S A) : IsCompact M.DSet := by
  have heq : M.DSet = (fun p : Reward S A × Reward S A => p.1 - p.2) '' (M.MSet ×ˢ M.MSet) := by
    ext d
    simp only [DSet, Set.mem_setOf_eq, Set.mem_image, Set.mem_prod, Prod.exists]
    constructor
    · rintro ⟨m1, hm1, m2, hm2, rfl⟩
      exact ⟨m1, m2, ⟨hm1, hm2⟩, rfl⟩
    · rintro ⟨m1, m2, ⟨hm1, hm2⟩, rfl⟩
      exact ⟨m1, hm1, m2, hm2, rfl⟩
  rw [heq]
  exact (M.isCompact_MSet.prod M.isCompact_MSet).image continuous_sub

lemma ordEquiv_refl (M : MDPModel S A) (R : Reward S A) : M.OrdEquiv R R :=
  fun _ _ _ _ => Iff.rfl

lemma ordEquiv_symm (M : MDPModel S A) {R R' : Reward S A} (h : M.OrdEquiv R R') :
    M.OrdEquiv R' R :=
  fun ξ hξ ζ hζ => (h ξ hξ ζ hζ).symm

lemma ordEquiv_trans (M : MDPModel S A) {R₁ R₂ R₃ : Reward S A}
    (h12 : M.OrdEquiv R₁ R₂) (h23 : M.OrdEquiv R₂ R₃) : M.OrdEquiv R₁ R₃ :=
  fun ξ hξ ζ hζ => (h12 ξ hξ ζ hζ).trans (h23 ξ hξ ζ hζ)

lemma ordEquiv_eq_iff (M : MDPModel S A) {R R' : Reward S A} (h : M.OrdEquiv R R')
    {ξ ζ : ℕ → Edge S A} (hξ : ξ ∈ M.Xi) (hζ : ζ ∈ M.Xi) :
    M.ret R ξ = M.ret R ζ ↔ M.ret R' ξ = M.ret R' ζ := by
  rw [le_antisymm_iff, le_antisymm_iff, h ξ hξ ζ hζ, h ζ hζ ξ hξ]

lemma ordEquiv_lt_iff (M : MDPModel S A) {R R' : Reward S A} (h : M.OrdEquiv R R')
    {ξ ζ : ℕ → Edge S A} (hξ : ξ ∈ M.Xi) (hζ : ζ ∈ M.Xi) :
    M.ret R ξ < M.ret R ζ ↔ M.ret R' ξ < M.ret R' ζ := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, h ξ hξ ζ hζ, h ζ hζ ξ hξ]

lemma ordEquiv_statewise (M : MDPModel S A) {R R' : Reward S A} (h : M.OrdEquiv R R')
    {s : S} (hs : s ∈ M.Sfeas) {η₁ η₂ : ℕ → Edge S A}
    (h1 : η₁ ∈ M.XiFrom s) (h2 : η₂ ∈ M.XiFrom s) :
    M.ret R η₁ ≤ M.ret R η₂ ↔ M.ret R' η₁ ≤ M.ret R' η₂ := by
  rcases hs with ⟨s0, hs0, α, hα⟩
  have h1' : trajAppend α η₁ ∈ M.Xi := Set.mem_biUnion hs0 (M.trajAppend_mem_XiFrom hα h1)
  have h2' : trajAppend α η₂ ∈ M.Xi := Set.mem_biUnion hs0 (M.trajAppend_mem_XiFrom hα h2)
  have hpos : 0 < M.γ ^ α.length := pow_pos M.hγ0 _
  have heq := h (trajAppend α η₁) h1' (trajAppend α η₂) h2'
  rw [M.ret_append R α η₁, M.ret_append R α η₂,
      M.ret_append R' α η₁, M.ret_append R' α η₂] at heq
  simp only [pathMap, add_le_add_iff_left, mul_le_mul_iff_right₀ hpos] at heq
  exact heq

lemma ordEquiv_statewise_eq_iff (M : MDPModel S A) {R R' : Reward S A} (h : M.OrdEquiv R R')
    {s : S} (hs : s ∈ M.Sfeas) {η₁ η₂ : ℕ → Edge S A}
    (h1 : η₁ ∈ M.XiFrom s) (h2 : η₂ ∈ M.XiFrom s) :
    M.ret R η₁ = M.ret R η₂ ↔ M.ret R' η₁ = M.ret R' η₂ := by
  rw [le_antisymm_iff, le_antisymm_iff, M.ordEquiv_statewise h hs h1 h2,
      M.ordEquiv_statewise h hs h2 h1]

lemma ordEquiv_statewise_lt_iff (M : MDPModel S A) {R R' : Reward S A} (h : M.OrdEquiv R R')
    {s : S} (hs : s ∈ M.Sfeas) {η₁ η₂ : ℕ → Edge S A}
    (h1 : η₁ ∈ M.XiFrom s) (h2 : η₂ ∈ M.XiFrom s) :
    M.ret R η₁ < M.ret R η₂ ↔ M.ret R' η₁ < M.ret R' η₂ := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, M.ordEquiv_statewise h hs h1 h2,
      M.ordEquiv_statewise h hs h2 h1]

end MDPModel

end FrontierRL.RewardRanking120

end Stage_Core

section Stage_Thm1

open scoped Classical BigOperators Topology

namespace FrontierRL.RewardRanking120.MDPModel

variable {S A : Type*} [Fintype S] [Fintype A]

-- ============================================================================
-- Section 5: Lemma 4.1 (GDIFS Fixed-Point Characterization of Return Sets)
-- ============================================================================

def bellmanOp (M : MDPModel S A) (R : Reward S A) (X : S → Set ℝ) (s : S) : Set ℝ :=
  ⋃ e ∈ { e ∈ M.Efeas | e.1 = s }, (fun x => R e + M.γ * x) '' X e.2.2

lemma ks_fixedPoint (M : MDPModel S A) (R : Reward S A) {s : S} (hs : s ∈ M.Sfeas) :
    M.bellmanOp R (M.Ks R) s = M.Ks R s := by
  ext y
  simp only [bellmanOp, Set.mem_iUnion, Set.mem_setOf_eq, Set.mem_image, Ks]
  constructor
  · rintro ⟨e, ⟨he, hsrc⟩, x, ⟨η, hη, rfl⟩, rfl⟩
    refine ⟨trajCons e η, ?_, M.ret_cons R e η⟩
    rw [← hsrc]
    exact M.trajCons_mem_XiFrom he.1 hη
  · rintro ⟨η, hη, rfl⟩
    refine ⟨η 0, ⟨M.XiFrom_mem_Efeas hs hη 0, hη.2.1⟩,
      M.ret R (trajTail 1 η), ⟨trajTail 1 η, ?_, rfl⟩, ?_⟩
    · have htail := M.trajTail_mem_XiFrom hη 1
      rwa [← hη.2.2 0] at htail
    · conv_rhs => rw [← trajCons_trajTail_one η, M.ret_cons R (η 0) (trajTail 1 η)]

noncomputable def supHausdorffDist (M : MDPModel S A) (X Y : S → Set ℝ) : ℝ :=
  have hne : M.Sfeas.toFinset.Nonempty := by
    rcases M.hS0 with ⟨s0, hs0⟩
    exact ⟨s0, Set.mem_toFinset.2 (M.S0_subset_Sfeas hs0)⟩
  M.Sfeas.toFinset.sup' hne (fun s => Metric.hausdorffDist (X s) (Y s))

lemma supHausdorffDist_nonneg (M : MDPModel S A) (X Y : S → Set ℝ) :
    0 ≤ M.supHausdorffDist X Y := by
  rcases M.hS0 with ⟨s0, hs0⟩
  have hs0' : s0 ∈ M.Sfeas.toFinset := Set.mem_toFinset.2 (M.S0_subset_Sfeas hs0)
  exact le_trans Metric.hausdorffDist_nonneg
    (Finset.le_sup' (f := fun s => Metric.hausdorffDist (X s) (Y s)) hs0')

lemma hausdorffDist_le_supHausdorffDist (M : MDPModel S A) (X Y : S → Set ℝ)
    {s : S} (hs : s ∈ M.Sfeas) :
    Metric.hausdorffDist (X s) (Y s) ≤ M.supHausdorffDist X Y :=
  Finset.le_sup' (f := fun s => Metric.hausdorffDist (X s) (Y s)) (Set.mem_toFinset.2 hs)

lemma hausdorffEdist_ne_top_of_compact {X Y : Set ℝ}
    (hXn : X.Nonempty) (hXc : IsCompact X) (hYn : Y.Nonempty) (hYc : IsCompact Y) :
    EMetric.hausdorffEdist X Y ≠ ⊤ :=
  Metric.hausdorffEdist_ne_top_of_nonempty_of_bounded hXn hYn hXc.isBounded hYc.isBounded

lemma exists_dist_le_hausdorffDist_of_compact {X Y : Set ℝ}
    (hXc : IsCompact X) (hYn : Y.Nonempty) (hYc : IsCompact Y) {x : ℝ} (hx : x ∈ X) :
    ∃ y ∈ Y, dist x y ≤ Metric.hausdorffDist X Y := by
  have hXn : X.Nonempty := ⟨x, hx⟩
  have hfin := hausdorffEdist_ne_top_of_compact hXn hXc hYn hYc
  have hcont : ContinuousOn (fun y : ℝ => dist x y) Y :=
    (continuous_const.dist continuous_id).continuousOn
  obtain ⟨y, hyY, hymin⟩ := hYc.exists_isMinOn hYn hcont
  refine ⟨y, hyY, ?_⟩
  haveI : Nonempty Y := hYn.to_subtype
  have hle_inf : dist x y ≤ Metric.infDist x Y := by
    rw [Metric.infDist_eq_iInf]
    exact le_ciInf fun z => hymin z.2
  exact hle_inf.trans (Metric.infDist_le_hausdorffDist_of_mem hx hfin)

lemma hausdorffDist_bellmanOp_le (M : MDPModel S A) (R : Reward S A)
    {X Y : S → Set ℝ}
    (hX : ∀ s ∈ M.Sfeas, (X s).Nonempty ∧ IsCompact (X s))
    (hY : ∀ s ∈ M.Sfeas, (Y s).Nonempty ∧ IsCompact (Y s))
    (s : S) :
    Metric.hausdorffDist (M.bellmanOp R X s) (M.bellmanOp R Y s) ≤
      M.γ * M.supHausdorffDist X Y := by
  have hr : 0 ≤ M.γ * M.supHausdorffDist X Y :=
    mul_nonneg M.hγ0.le (M.supHausdorffDist_nonneg X Y)
  refine Metric.hausdorffDist_le_of_mem_dist hr ?_ ?_
  · intro z hz
    simp only [bellmanOp, Set.mem_iUnion, Set.mem_setOf_eq, Set.mem_image] at hz
    rcases hz with ⟨e, ⟨he, hsrc⟩, x, hx, rfl⟩
    have htgt : e.2.2 ∈ M.Sfeas := M.Efeas_tgt_mem_Sfeas he
    obtain ⟨y, hy, hxy⟩ := exists_dist_le_hausdorffDist_of_compact
      (hX _ htgt).2 (hY _ htgt).1 (hY _ htgt).2 hx
    refine ⟨R e + M.γ * y, ?_, ?_⟩
    · simp only [bellmanOp, Set.mem_iUnion, Set.mem_setOf_eq, Set.mem_image]
      exact ⟨e, ⟨he, hsrc⟩, y, hy, rfl⟩
    · rw [Real.dist_eq]
      have hsub : (R e + M.γ * x) - (R e + M.γ * y) = M.γ * (x - y) := by ring
      rw [hsub, abs_mul, abs_of_nonneg M.hγ0.le, ← Real.dist_eq]
      exact mul_le_mul_of_nonneg_left
        (hxy.trans (M.hausdorffDist_le_supHausdorffDist X Y htgt)) M.hγ0.le
  · intro z hz
    simp only [bellmanOp, Set.mem_iUnion, Set.mem_setOf_eq, Set.mem_image] at hz
    rcases hz with ⟨e, ⟨he, hsrc⟩, y, hy, rfl⟩
    have htgt : e.2.2 ∈ M.Sfeas := M.Efeas_tgt_mem_Sfeas he
    obtain ⟨x, hx, hyx⟩ := exists_dist_le_hausdorffDist_of_compact
      (hY _ htgt).2 (hX _ htgt).1 (hX _ htgt).2 hy
    refine ⟨R e + M.γ * x, ?_, ?_⟩
    · simp only [bellmanOp, Set.mem_iUnion, Set.mem_setOf_eq, Set.mem_image]
      exact ⟨e, ⟨he, hsrc⟩, x, hx, rfl⟩
    · rw [Real.dist_eq]
      have hsub : (R e + M.γ * y) - (R e + M.γ * x) = M.γ * (y - x) := by ring
      rw [hsub, abs_mul, abs_of_nonneg M.hγ0.le, ← Real.dist_eq, Metric.hausdorffDist_comm] at *
      exact mul_le_mul_of_nonneg_left
        (hyx.trans (M.hausdorffDist_le_supHausdorffDist X Y htgt)) M.hγ0.le

lemma supHausdorffDist_bellmanOp_le (M : MDPModel S A) (R : Reward S A)
    {X Y : S → Set ℝ}
    (hX : ∀ s ∈ M.Sfeas, (X s).Nonempty ∧ IsCompact (X s))
    (hY : ∀ s ∈ M.Sfeas, (Y s).Nonempty ∧ IsCompact (Y s)) :
    M.supHausdorffDist (M.bellmanOp R X) (M.bellmanOp R Y) ≤
      M.γ * M.supHausdorffDist X Y := by
  unfold supHausdorffDist
  refine Finset.sup'_le _ _ fun s _ => ?_
  exact M.hausdorffDist_bellmanOp_le R hX hY s

theorem lemma41_gdifs_fixedPoint (M : MDPModel S A) (R : Reward S A) :
    (∀ s ∈ M.Sfeas, (M.Ks R s).Nonempty ∧ IsCompact (M.Ks R s) ∧
      M.bellmanOp R (M.Ks R) s = M.Ks R s) ∧
    (∀ X Y : S → Set ℝ,
      (∀ s ∈ M.Sfeas, (X s).Nonempty ∧ IsCompact (X s)) →
      (∀ s ∈ M.Sfeas, (Y s).Nonempty ∧ IsCompact (Y s)) →
      M.supHausdorffDist (M.bellmanOp R X) (M.bellmanOp R Y) ≤
        M.γ * M.supHausdorffDist X Y) ∧
    (∀ X : S → Set ℝ,
      (∀ s ∈ M.Sfeas, (X s).Nonempty ∧ IsCompact (X s)) →
      (∀ s ∈ M.Sfeas, M.bellmanOp R X s = X s) →
      ∀ s ∈ M.Sfeas, X s = M.Ks R s) := by
  refine ⟨fun s hs => ⟨M.Ks_nonempty R s, M.isCompact_Ks R s, M.ks_fixedPoint R hs⟩,
    fun X Y hX hY => M.supHausdorffDist_bellmanOp_le R hX hY, ?_⟩
  intro X hX hfix
  have hK : ∀ s ∈ M.Sfeas, (M.Ks R s).Nonempty ∧ IsCompact (M.Ks R s) :=
    fun s _ => ⟨M.Ks_nonempty R s, M.isCompact_Ks R s⟩
  have hcontr := M.supHausdorffDist_bellmanOp_le R hX hK
  have heq_dist : M.supHausdorffDist (M.bellmanOp R X) (M.bellmanOp R (M.Ks R)) =
      M.supHausdorffDist X (M.Ks R) := by
    unfold supHausdorffDist
    refine Finset.sup'_congr _ rfl fun s hs => ?_
    have hs' : s ∈ M.Sfeas := Set.mem_toFinset.1 hs
    rw [hfix s hs', M.ks_fixedPoint R hs']
  rw [heq_dist] at hcontr
  have hd0 : M.supHausdorffDist X (M.Ks R) = 0 := by
    have hnn := M.supHausdorffDist_nonneg X (M.Ks R)
    have h1 := M.hγ1
    nlinarith
  intro s hs
  have hzero : Metric.hausdorffDist (X s) (M.Ks R s) = 0 :=
    le_antisymm (hd0 ▸ M.hausdorffDist_le_supHausdorffDist X (M.Ks R) hs) Metric.hausdorffDist_nonneg
  have hfin := hausdorffEdist_ne_top_of_compact (hX s hs).1 (hX s hs).2 (hK s hs).1 (hK s hs).2
  exact ((hX s hs).2.isClosed.hausdorffDist_zero_iff_eq (hK s hs).2.isClosed hfin).1 hzero

-- ============================================================================
-- Section 6: Theorem 1 (Exact Global GDIFS Bellman-Conjugacy Characterization)
-- ============================================================================

def IsBellmanConjugacy (M : MDPModel S A) (R R' : Reward S A)
    (f : ℝ → ℝ) (fs : S → ℝ → ℝ) : Prop :=
  StrictMonoOn f (M.K R) ∧
  (∀ s ∈ M.Sfeas, ∃ B : ℝ, ∀ x ∈ M.Ks R s, |fs s x| ≤ B) ∧
  (∀ s0 ∈ M.S0, ∀ x ∈ M.Ks R s0, f x = fs s0 x) ∧
  (∀ e ∈ M.Efeas, ∀ x ∈ M.Ks R e.2.2,
    fs e.1 (R e + M.γ * x) = R' e + M.γ * fs e.2.2 x)

lemma bellmanConjugacy_iter (M : MDPModel S A) {R R' : Reward S A}
    {f : ℝ → ℝ} {fs : S → ℝ → ℝ} (hbc : M.IsBellmanConjugacy R R' f fs) :
    ∀ (T : ℕ) {s : S}, s ∈ M.Sfeas → ∀ {η : ℕ → Edge S A}, η ∈ M.XiFrom s →
      fs s (M.ret R η) =
        (∑ t ∈ Finset.range T, M.γ ^ t * R' (η t)) +
          M.γ ^ T * fs (η T).1 (M.ret R (trajTail T η))
  | 0, s, _, η, hη => by
      simp [hη.2.1]
  | T + 1, s, hs, η, hη => by
      have ih := M.bellmanConjugacy_iter hbc T hs hη
      have he : η T ∈ M.Efeas := M.XiFrom_mem_Efeas hs hη T
      have htail_next : trajTail (T + 1) η ∈ M.XiFrom (η T).2.2 := by
        have ht := M.trajTail_mem_XiFrom hη (T + 1)
        rwa [← hη.2.2 T] at ht
      have hmem : M.ret R (trajTail (T + 1) η) ∈ M.Ks R (η T).2.2 :=
        ⟨trajTail (T + 1) η, htail_next, rfl⟩
      have hstep_ret : M.ret R (trajTail T η) =
          R (η T) + M.γ * M.ret R (trajTail (T + 1) η) := by
        have hcons : trajCons (η T) (trajTail (T + 1) η) = trajTail T η := by
          funext t
          cases t with
          | zero => simp [trajCons, trajTail]
          | succ n =>
              simp only [trajCons, trajTail]
              congr 1
              omega
        rw [← hcons, M.ret_cons]
      have hconj := hbc.2.2.2 (η T) he (M.ret R (trajTail (T + 1) η)) hmem
      rw [← hstep_ret] at hconj
      rw [ih, hconj, Finset.sum_range_succ, hη.2.2 T, pow_succ']
      ring

lemma bellmanConjugacy_state_ret_eq (M : MDPModel S A) {R R' : Reward S A}
    {f : ℝ → ℝ} {fs : S → ℝ → ℝ} (hbc : M.IsBellmanConjugacy R R' f fs)
    {s : S} (hs : s ∈ M.Sfeas) {η : ℕ → Edge S A} (hη : η ∈ M.XiFrom s) :
    fs s (M.ret R η) = M.ret R' η := by
  let B : ℝ := ∑ u : S, if hu : u ∈ M.Sfeas then max (hbc.2.1 u hu).choose 0 else 0
  have hB_bound : ∀ u ∈ M.Sfeas, ∀ x ∈ M.Ks R u, |fs u x| ≤ B := by
    intro u hu x hx
    have h1 : |fs u x| ≤ (hbc.2.1 u hu).choose := (hbc.2.1 u hu).choose_spec x hx
    have h2 : (hbc.2.1 u hu).choose ≤ max (hbc.2.1 u hu).choose 0 := le_max_left _ _
    have h3 : max (hbc.2.1 u hu).choose 0 ≤ B := by
      have hterm : (if hu' : u ∈ M.Sfeas then max (hbc.2.1 u hu').choose 0 else 0) =
          max (hbc.2.1 u hu).choose 0 := dif_pos hu
      rw [← hterm]
      refine Finset.single_le_sum (f := fun v : S =>
        if hv : v ∈ M.Sfeas then max (hbc.2.1 v hv).choose 0 else 0)
        (fun v _ => by dsimp; split_ifs; exact le_max_right _ _; exact le_rfl)
        (Finset.mem_univ u)
    exact (h1.trans h2).trans h3
  have hB_nonneg : 0 ≤ B :=
    Finset.sum_nonneg fun v _ => by split_ifs; exact le_max_right _ _; exact le_rfl
  have hrem0 : Filter.Tendsto
      (fun T : ℕ => M.γ ^ T * fs (η T).1 (M.ret R (trajTail T η)))
      Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hB1 : 0 < B + 1 := by linarith
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one M.hγ0.le M.hγ1
    rw [Metric.tendsto_atTop] at hpow
    obtain ⟨N, hN⟩ := hpow (ε / (B + 1)) (div_pos hε hB1)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (pow_nonneg M.hγ0.le n)]
    have hgn : M.γ ^ n < ε / (B + 1) := by
      have := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg M.hγ0.le n)] at this
    have hu : (η n).1 ∈ M.Sfeas := (M.XiFrom_mem_Efeas hs hη n).2
    have hmem : M.ret R (trajTail n η) ∈ M.Ks R (η n).1 :=
      ⟨trajTail n η, M.trajTail_mem_XiFrom hη n, rfl⟩
    calc M.γ ^ n * |fs (η n).1 (M.ret R (trajTail n η))|
        ≤ M.γ ^ n * B := mul_le_mul_of_nonneg_left (hB_bound _ hu _ hmem) (pow_nonneg M.hγ0.le n)
      _ ≤ M.γ ^ n * (B + 1) := by
          have := pow_nonneg M.hγ0.le n; nlinarith
      _ < (ε / (B + 1)) * (B + 1) := mul_lt_mul_of_pos_right hgn hB1
      _ = ε := div_mul_cancel₀ ε hB1.ne'
  have hsum := (M.summable_geom_mul_reward R' η).hasSum.tendsto_sum_nat
  have hcomb : Filter.Tendsto
      (fun T : ℕ => (∑ t ∈ Finset.range T, M.γ ^ t * R' (η t)) +
        M.γ ^ T * fs (η T).1 (M.ret R (trajTail T η)))
      Filter.atTop (nhds (M.ret R' η + 0)) := hsum.add hrem0
  rw [add_zero] at hcomb
  have hconst : Filter.Tendsto (fun _ : ℕ => fs s (M.ret R η))
      Filter.atTop (nhds (fs s (M.ret R η))) := tendsto_const_nhds
  have hconst' : Filter.Tendsto
      (fun T : ℕ => (∑ t ∈ Finset.range T, M.γ ^ t * R' (η t)) +
        M.γ ^ T * fs (η T).1 (M.ret R (trajTail T η)))
      Filter.atTop (nhds (fs s (M.ret R η))) := by
    refine hconst.congr fun T => M.bellmanConjugacy_iter hbc T hs hη
  exact tendsto_nhds_unique hconst' hcomb

lemma bellmanConjugacy_global_ret_eq (M : MDPModel S A) {R R' : Reward S A}
    {f : ℝ → ℝ} {fs : S → ℝ → ℝ} (hbc : M.IsBellmanConjugacy R R' f fs)
    {ξ : ℕ → Edge S A} (hξ : ξ ∈ M.Xi) :
    f (M.ret R ξ) = M.ret R' ξ := by
  rcases Set.mem_iUnion₂.1 hξ with ⟨s0, hs0, hξ0⟩
  rw [hbc.2.2.1 s0 hs0 (M.ret R ξ) ⟨ξ, hξ0, rfl⟩]
  exact M.bellmanConjugacy_state_ret_eq hbc (M.S0_subset_Sfeas hs0) hξ0

lemma bellmanConjugacy_imp_ordEquiv (M : MDPModel S A) {R R' : Reward S A}
    {f : ℝ → ℝ} {fs : S → ℝ → ℝ} (hbc : M.IsBellmanConjugacy R R' f fs) :
    M.OrdEquiv R R' := by
  intro ξ hξ ζ hζ
  rw [← M.bellmanConjugacy_global_ret_eq hbc hξ, ← M.bellmanConjugacy_global_ret_eq hbc hζ]
  exact (hbc.1.le_iff_le ⟨ξ, hξ, rfl⟩ ⟨ζ, hζ, rfl⟩).symm

lemma ordEquiv_imp_exists_bellmanConjugacy (M : MDPModel S A) {R R' : Reward S A}
    (h : M.OrdEquiv R R') :
    ∃ (f : ℝ → ℝ) (fs : S → ℝ → ℝ), M.IsBellmanConjugacy R R' f fs := by
  let f : ℝ → ℝ := fun x => if hx : x ∈ M.K R then M.ret R' hx.choose else 0
  let fs : S → ℝ → ℝ := fun s x => if hx : x ∈ M.Ks R s then M.ret R' hx.choose else 0
  have hf_ret : ∀ ξ ∈ M.Xi, f (M.ret R ξ) = M.ret R' ξ := by
    intro ξ hξ
    have hx : M.ret R ξ ∈ M.K R := ⟨ξ, hξ, rfl⟩
    simp only [f, dif_pos hx]
    exact (M.ordEquiv_eq_iff h hx.choose_spec.1 hξ).1 hx.choose_spec.2
  have hfs_ret : ∀ s ∈ M.Sfeas, ∀ η ∈ M.XiFrom s, fs s (M.ret R η) = M.ret R' η := by
    intro s hs η hη
    have hx : M.ret R η ∈ M.Ks R s := ⟨η, hη, rfl⟩
    simp only [fs, dif_pos hx]
    exact (M.ordEquiv_statewise_eq_iff h hs hx.choose_spec.1 hη).1 hx.choose_spec.2
  refine ⟨f, fs, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    rcases hx with ⟨ξ, hξ, rfl⟩
    rcases hy with ⟨ζ, hζ, rfl⟩
    rw [hf_ret ξ hξ, hf_ret ζ hζ]
    exact (M.ordEquiv_lt_iff h hξ hζ).1 hxy
  · intro s hs
    refine ⟨rewardBound R' / (1 - M.γ), fun x hx => ?_⟩
    rcases hx with ⟨η, hη, rfl⟩
    rw [hfs_ret s hs η hη]
    exact M.abs_ret_le R' η
  · intro s0 hs0 x hx
    rcases hx with ⟨η, hη, rfl⟩
    rw [hf_ret η (Set.mem_biUnion hs0 hη), hfs_ret s0 (M.S0_subset_Sfeas hs0) η hη]
  · intro e he x hx
    rcases hx with ⟨η', hη', rfl⟩
    have hcons : trajCons e η' ∈ M.XiFrom e.1 := M.trajCons_mem_XiFrom he.1 hη'
    rw [← M.ret_cons R e η', hfs_ret e.1 he.2 (trajCons e η') hcons, M.ret_cons R' e η',
      hfs_ret e.2.2 (M.Efeas_tgt_mem_Sfeas he) η' hη']

lemma bellmanConjugacy_strictMono_state (M : MDPModel S A) {R R' : Reward S A}
    {f : ℝ → ℝ} {fs : S → ℝ → ℝ} (hbc : M.IsBellmanConjugacy R R' f fs)
    {s : S} (hs : s ∈ M.Sfeas) :
    StrictMonoOn (fs s) (M.Ks R s) := by
  have hord := M.bellmanConjugacy_imp_ordEquiv hbc
  intro x hx y hy hxy
  rcases hx with ⟨η₁, h1, rfl⟩
  rcases hy with ⟨η₂, h2, rfl⟩
  rw [M.bellmanConjugacy_state_ret_eq hbc hs h1, M.bellmanConjugacy_state_ret_eq hbc hs h2]
  exact (M.ordEquiv_statewise_lt_iff hord hs h1 h2).1 hxy

lemma bellmanConjugacy_bijOn_state (M : MDPModel S A) {R R' : Reward S A}
    {f : ℝ → ℝ} {fs : S → ℝ → ℝ} (hbc : M.IsBellmanConjugacy R R' f fs)
    {s : S} (hs : s ∈ M.Sfeas) :
    Set.BijOn (fs s) (M.Ks R s) (M.Ks R' s) := by
  refine ⟨?_, (M.bellmanConjugacy_strictMono_state hbc hs).injOn, ?_⟩
  · rintro _ ⟨η, hη, rfl⟩
    rw [M.bellmanConjugacy_state_ret_eq hbc hs hη]
    exact ⟨η, hη, rfl⟩
  · rintro _ ⟨η, hη, rfl⟩
    exact ⟨M.ret R η, ⟨η, hη, rfl⟩, M.bellmanConjugacy_state_ret_eq hbc hs hη⟩

lemma bellmanConjugacy_bijOn_global (M : MDPModel S A) {R R' : Reward S A}
    {f : ℝ → ℝ} {fs : S → ℝ → ℝ} (hbc : M.IsBellmanConjugacy R R' f fs) :
    Set.BijOn f (M.K R) (M.K R') := by
  refine ⟨?_, hbc.1.injOn, ?_⟩
  · rintro _ ⟨ξ, hξ, rfl⟩
    rw [M.bellmanConjugacy_global_ret_eq hbc hξ]
    exact ⟨ξ, hξ, rfl⟩
  · rintro _ ⟨ξ, hξ, rfl⟩
    exact ⟨M.ret R ξ, ⟨ξ, hξ, rfl⟩, M.bellmanConjugacy_global_ret_eq hbc hξ⟩

noncomputable def homeomorphOfRetMap {X : Set (ℕ → Edge S A)}
    {g₁ g₂ : (ℕ → Edge S A) → ℝ} {φ : ℝ → ℝ}
    (hX : @IsCompact (ℕ → Edge S A)
      (@Pi.topologicalSpace ℕ (fun _ => Edge S A) (fun _ => ⊥)) X)
    (hg₁ : @Continuous (ℕ → Edge S A) ℝ
      (@Pi.topologicalSpace ℕ (fun _ => Edge S A) (fun _ => ⊥)) _ g₁)
    (hg₂ : @Continuous (ℕ → Edge S A) ℝ
      (@Pi.topologicalSpace ℕ (fun _ => Edge S A) (fun _ => ⊥)) _ g₂)
    (hcomm : ∀ η ∈ X, φ (g₁ η) = g₂ η)
    (hbij : Set.BijOn φ (g₁ '' X) (g₂ '' X)) :
    (g₁ '' X) ≃ₜ (g₂ '' X) := by
  letI : TopologicalSpace (Edge S A) := ⊥
  let e : (g₁ '' X) ≃ (g₂ '' X) := hbij.equiv φ
  have hcomp : CompactSpace (g₁ '' X) := isCompact_iff_compactSpace.mp (hX.image hg₁)
  have hcont : Continuous e := by
    rw [continuous_iff_isClosed]
    intro F hF
    rw [isClosed_induced_iff] at hF ⊢
    rcases hF with ⟨F', hF'_closed, rfl⟩
    let P : Set (ℕ → Edge S A) := X ∩ g₂ ⁻¹' F'
    have hP_comp : IsCompact P := hX.inter_right (hF'_closed.preimage hg₂)
    refine ⟨g₁ '' P, (hP_comp.image hg₁).isClosed, ?_⟩
    ext ⟨x, hx⟩
    simp only [Set.mem_preimage, Set.mem_image, P, Set.mem_inter_iff]
    constructor
    · rintro ⟨η, ⟨hηX, hηF⟩, hηx⟩
      change φ x ∈ F'
      rw [← hηx, hcomm η hηX]
      exact hηF
    · intro hxF
      change φ x ∈ F' at hxF
      rcases hx with ⟨η, hηX, rfl⟩
      refine ⟨η, ⟨hηX, ?_⟩, rfl⟩
      rwa [← hcomm η hηX]
  exact hcont.homeoOfEquivCompactToT2

lemma bellmanConjugacy_homeomorph_state (M : MDPModel S A) {R R' : Reward S A}
    {f : ℝ → ℝ} {fs : S → ℝ → ℝ} (hbc : M.IsBellmanConjugacy R R' f fs)
    {s : S} (hs : s ∈ M.Sfeas) :
    ∃ h : (M.Ks R s) ≃ₜ (M.Ks R' s), ∀ x : M.Ks R s, (h x : ℝ) = fs s x := by
  let h := homeomorphOfRetMap (M.isCompact_XiFrom_discrete s)
    (M.continuous_ret_discrete R) (M.continuous_ret_discrete R')
    (fun η hη => M.bellmanConjugacy_state_ret_eq hbc hs hη)
    (M.bellmanConjugacy_bijOn_state hbc hs)
  exact ⟨h, fun x => rfl⟩

lemma bellmanConjugacy_homeomorph_global (M : MDPModel S A) {R R' : Reward S A}
    {f : ℝ → ℝ} {fs : S → ℝ → ℝ} (hbc : M.IsBellmanConjugacy R R' f fs) :
    ∃ h : (M.K R) ≃ₜ (M.K R'), ∀ x : M.K R, (h x : ℝ) = f x := by
  let h := homeomorphOfRetMap M.isCompact_Xi_discrete
    (M.continuous_ret_discrete R) (M.continuous_ret_discrete R')
    (fun ξ hξ => M.bellmanConjugacy_global_ret_eq hbc hξ)
    (M.bellmanConjugacy_bijOn_global hbc)
  exact ⟨h, fun x => rfl⟩

lemma ordEquiv_congr_Efeas (M : MDPModel S A) {R R₁ R₂ : Reward S A}
    (heq : ∀ e ∈ M.Efeas, R₁ e = R₂ e) :
    M.OrdEquiv R R₁ ↔ M.OrdEquiv R R₂ := by
  constructor <;> intro h ξ hξ ζ hζ
  · rw [← M.ret_eq_of_eq_on_Efeas_Xi heq hξ, ← M.ret_eq_of_eq_on_Efeas_Xi heq hζ]
    exact h ξ hξ ζ hζ
  · rw [M.ret_eq_of_eq_on_Efeas_Xi heq hξ, M.ret_eq_of_eq_on_Efeas_Xi heq hζ]
    exact h ξ hξ ζ hζ

theorem theorem1_bellman_conjugacy (M : MDPModel S A) (R R' : Reward S A) :
    (M.OrdEquiv R R' ↔ ∃ (f : ℝ → ℝ) (fs : S → ℝ → ℝ), M.IsBellmanConjugacy R R' f fs) ∧
    (∀ (f : ℝ → ℝ) (fs : S → ℝ → ℝ), M.IsBellmanConjugacy R R' f fs →
      (∀ s ∈ M.Sfeas, ∀ η ∈ M.XiFrom s, fs s (M.ret R η) = M.ret R' η) ∧
      (∀ ξ ∈ M.Xi, f (M.ret R ξ) = M.ret R' ξ) ∧
      (∀ (f₂ : ℝ → ℝ) (fs₂ : S → ℝ → ℝ), M.IsBellmanConjugacy R R' f₂ fs₂ →
        (∀ x ∈ M.K R, f₂ x = f x) ∧ ∀ s ∈ M.Sfeas, ∀ x ∈ M.Ks R s, fs₂ s x = fs s x) ∧
      (∀ s ∈ M.Sfeas, StrictMonoOn (fs s) (M.Ks R s) ∧
        ∃ h : (M.Ks R s) ≃ₜ (M.Ks R' s), ∀ x : M.Ks R s, (h x : ℝ) = fs s x) ∧
      (∃ h : (M.K R) ≃ₜ (M.K R'), ∀ x : M.K R, (h x : ℝ) = f x)) ∧
    (∀ R'' : Reward S A, (∀ e ∈ M.Efeas, R' e = R'' e) →
      (M.OrdEquiv R R' ↔ M.OrdEquiv R R'')) := by
  refine ⟨⟨M.ordEquiv_imp_exists_bellmanConjugacy,
      fun ⟨_, _, hbc⟩ => M.bellmanConjugacy_imp_ordEquiv hbc⟩,
    ?_, fun R'' heq => M.ordEquiv_congr_Efeas heq⟩
  intro f fs hbc
  refine ⟨fun s hs η hη => M.bellmanConjugacy_state_ret_eq hbc hs hη,
    fun ξ hξ => M.bellmanConjugacy_global_ret_eq hbc hξ,
    ?_,
    fun s hs => ⟨M.bellmanConjugacy_strictMono_state hbc hs,
      M.bellmanConjugacy_homeomorph_state hbc hs⟩,
    M.bellmanConjugacy_homeomorph_global hbc⟩
  intro f₂ fs₂ hbc₂
  refine ⟨?_, ?_⟩
  · rintro x ⟨ξ, hξ, rfl⟩
    rw [M.bellmanConjugacy_global_ret_eq hbc₂ hξ, M.bellmanConjugacy_global_ret_eq hbc hξ]
  · rintro s hs x ⟨η, hη, rfl⟩
    rw [M.bellmanConjugacy_state_ret_eq hbc₂ hs hη, M.bellmanConjugacy_state_ret_eq hbc hs hη]

end FrontierRL.RewardRanking120.MDPModel

end Stage_Thm1

section Stage_Thm2

open scoped Classical BigOperators Topology

namespace FrontierRL.RewardRanking120.MDPModel

variable {S A : Type*} [Fintype S] [Fintype A]

-- ============================================================================
-- Section 7: Theorem 2 (Conic Geometry & Exact Indifference Subspace)
-- ============================================================================

lemma realSign_eq_iff (x y : ℝ) :
    realSign x = realSign y ↔ ((0 < x ↔ 0 < y) ∧ (x < 0 ↔ y < 0)) := by
  unfold realSign
  by_cases hx1 : 0 < x <;> by_cases hx2 : x < 0 <;>
  by_cases hy1 : 0 < y <;> by_cases hy2 : y < 0 <;>
  simp [hx1, hx2, hy1, hy2] <;> linarith

lemma realSign_eq_zero_iff (x : ℝ) : realSign x = 0 ↔ x = 0 := by
  unfold realSign
  by_cases hx1 : 0 < x <;> by_cases hx2 : x < 0 <;>
  simp [hx1, hx2] <;> linarith

lemma realSign_mul_pos {c : ℝ} (hc : 0 < c) (x : ℝ) :
    realSign (c * x) = realSign x := by
  rw [realSign_eq_iff]
  refine ⟨mul_pos_iff_of_pos_left hc, ?_⟩
  constructor <;> intro h <;> nlinarith

lemma realSign_add_of_eq {x y : ℝ} (h : realSign x = realSign y) :
    realSign (x + y) = realSign x := by
  rw [realSign_eq_iff] at h ⊢
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hy : y < 0 := h.2.1 hx
    constructor
    · constructor <;> intro h' <;> linarith
    · constructor <;> intro _ <;> linarith
  · have hy : y = 0 := by
      rcases lt_trichotomy y 0 with hlt | rfl | hgt
      · exfalso; exact (lt_irrefl 0) (h.2.2 hlt)
      · rfl
      · exfalso; exact (lt_irrefl 0) (h.1.2 hgt)
    simp [hy]
  · have hy : 0 < y := h.1.1 hx
    constructor
    · constructor <;> intro _ <;> linarith
    · constructor <;> intro h' <;> linarith

lemma rInner_add_left (R₁ R₂ μ : Reward S A) :
    rInner (R₁ + R₂) μ = rInner R₁ μ + rInner R₂ μ := by
  simp [rInner, add_mul, Finset.sum_add_distrib]

lemma rInner_sub_right (R μ₁ μ₂ : Reward S A) :
    rInner R (μ₁ - μ₂) = rInner R μ₁ - rInner R μ₂ := by
  simp [rInner, mul_sub, Finset.sum_sub_distrib]

lemma rInner_smul_left (c : ℝ) (R μ : Reward S A) :
    rInner (c • R) μ = c * rInner R μ := by
  simp [rInner, mul_assoc, Finset.mul_sum]

lemma rInner_zero_left (μ : Reward S A) : rInner (0 : Reward S A) μ = 0 := by
  simp [rInner]

lemma rInner_sum_left {ι : Type*} (I : Finset ι) (f : ι → Reward S A) (μ : Reward S A) :
    rInner (∑ i ∈ I, f i) μ = ∑ i ∈ I, rInner (f i) μ := by
  simp only [rInner, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

lemma ordEquiv_iff_sign_DSet (M : MDPModel S A) (R R' : Reward S A) :
    M.OrdEquiv R R' ↔ ∀ d ∈ M.DSet, realSign (rInner R' d) = realSign (rInner R d) := by
  constructor
  · intro h d hd
    rcases hd with ⟨m1, ⟨ξ, hξ, rfl⟩, m2, ⟨ζ, hζ, rfl⟩, rfl⟩
    rw [rInner_sub_right, rInner_sub_right, ← M.ret_eq_rInner_occ, ← M.ret_eq_rInner_occ,
        ← M.ret_eq_rInner_occ, ← M.ret_eq_rInner_occ, realSign_eq_iff]
    constructor
    · rw [sub_pos, sub_pos]
      exact (M.ordEquiv_lt_iff h hζ hξ).symm
    · rw [sub_lt_zero, sub_lt_zero]
      exact (M.ordEquiv_lt_iff h hξ hζ).symm
  · intro h ξ hξ ζ hζ
    have hd : M.occ ξ - M.occ ζ ∈ M.DSet := ⟨M.occ ξ, ⟨ξ, hξ, rfl⟩, M.occ ζ, ⟨ζ, hζ, rfl⟩, rfl⟩
    have hs := h _ hd
    rw [rInner_sub_right, rInner_sub_right, ← M.ret_eq_rInner_occ, ← M.ret_eq_rInner_occ,
        ← M.ret_eq_rInner_occ, ← M.ret_eq_rInner_occ, realSign_eq_iff] at hs
    have hgt : M.ret R ζ < M.ret R ξ ↔ M.ret R' ζ < M.ret R' ξ := by
      simpa [sub_pos] using hs.1.symm
    rw [← not_lt, ← not_lt]
    exact not_congr hgt

lemma equivClass_smul (M : MDPModel S A) {R R' : Reward S A} {c : ℝ}
    (hc : 0 < c) (hR' : R' ∈ M.EquivClass R) : c • R' ∈ M.EquivClass R := by
  change M.OrdEquiv R R' at hR'
  change M.OrdEquiv R (c • R')
  rw [M.ordEquiv_iff_sign_DSet] at hR' ⊢
  intro d hd
  rw [rInner_smul_left, realSign_mul_pos hc, hR' d hd]

lemma equivClass_add (M : MDPModel S A) {R R₁ R₂ : Reward S A}
    (h1 : R₁ ∈ M.EquivClass R) (h2 : R₂ ∈ M.EquivClass R) :
    R₁ + R₂ ∈ M.EquivClass R := by
  change M.OrdEquiv R R₁ at h1
  change M.OrdEquiv R R₂ at h2
  change M.OrdEquiv R (R₁ + R₂)
  rw [M.ordEquiv_iff_sign_DSet] at h1 h2 ⊢
  intro d hd
  rw [rInner_add_left]
  have h12 : realSign (rInner R₁ d) = realSign (rInner R₂ d) := (h1 d hd).trans (h2 d hd).symm
  rw [realSign_add_of_eq h12, h1 d hd]

lemma equivClass_posLinComb (M : MDPModel S A) {R : Reward S A} {ι : Type*}
    (I : Finset ι) (hI : I.Nonempty) (c : ι → ℝ) (f : ι → Reward S A)
    (hc : ∀ i ∈ I, 0 < c i) (hf : ∀ i ∈ I, f i ∈ M.EquivClass R) :
    (∑ i ∈ I, c i • f i) ∈ M.EquivClass R := by
  induction I using Finset.cons_induction with
  | empty => exact (Finset.not_nonempty_empty hI).elim
  | cons a s ha ih =>
      rw [Finset.sum_cons]
      have ha_mem : c a • f a ∈ M.EquivClass R :=
        M.equivClass_smul (hc a (Finset.mem_cons_self a s)) (hf a (Finset.mem_cons_self a s))
      by_cases hs : s.Nonempty
      · have hs_mem := ih hs
          (fun i hi => hc i (Finset.mem_cons_of_mem hi))
          (fun i hi => hf i (Finset.mem_cons_of_mem hi))
        exact M.equivClass_add ha_mem hs_mem
      · rw [Finset.not_nonempty_iff_eq_empty.1 hs, Finset.sum_empty, add_zero]
        exact ha_mem

lemma V0_eq_equivClass_zero (M : MDPModel S A) : M.V0 = M.EquivClass 0 := by
  ext ΔR
  change (∀ d ∈ M.DSet, rInner ΔR d = 0) ↔ M.OrdEquiv 0 ΔR
  rw [M.ordEquiv_iff_sign_DSet]
  constructor
  · intro h d hd
    rw [h d hd, rInner_zero_left]
  · intro h d hd
    have hs := h d hd
    rw [rInner_zero_left, (realSign_eq_zero_iff 0).2 rfl, realSign_eq_zero_iff] at hs
    exact hs

lemma potentialShift_mem_V0 (M : MDPModel S A) {ΔR : Reward S A}
    (h : M.IsPotentialShift ΔR) : ΔR ∈ M.V0 := by
  rcases h with ⟨Φ, k, hS0, hpot⟩
  intro d hd
  rcases hd with ⟨m1, ⟨ξ, hξ, rfl⟩, m2, ⟨ζ, hζ, rfl⟩, rfl⟩
  rw [rInner_sub_right, ← M.ret_eq_rInner_occ, ← M.ret_eq_rInner_occ]
  rcases Set.mem_iUnion₂.1 hξ with ⟨s1, hs1, hξ1⟩
  rcases Set.mem_iUnion₂.1 hζ with ⟨s2, hs2, hζ2⟩
  have hret1 : M.ret ΔR ξ = -k := by
    rw [M.ret_potential_telescope Φ hξ1
      (fun t => hpot (ξ t) (M.XiFrom_mem_Efeas (M.S0_subset_Sfeas hs1) hξ1 t)), hS0 s1 hs1]
  have hret2 : M.ret ΔR ζ = -k := by
    rw [M.ret_potential_telescope Φ hζ2
      (fun t => hpot (ζ t) (M.XiFrom_mem_Efeas (M.S0_subset_Sfeas hs2) hζ2 t)), hS0 s2 hs2]
  rw [hret1, hret2, sub_self]

lemma mem_V0_imp_potentialShift (M : MDPModel S A) {ΔR : Reward S A}
    (h : ΔR ∈ M.V0) : M.IsPotentialShift ΔR := by
  rcases M.Xi_nonempty with ⟨ξ₀, hξ₀⟩
  have hconst_Xi : ∀ ξ ∈ M.Xi, M.ret ΔR ξ = M.ret ΔR ξ₀ := by
    intro ξ hξ
    have hd : M.occ ξ - M.occ ξ₀ ∈ M.DSet := ⟨M.occ ξ, ⟨ξ, hξ, rfl⟩, M.occ ξ₀, ⟨ξ₀, hξ₀, rfl⟩, rfl⟩
    have h0 := h _ hd
    rw [rInner_sub_right, ← M.ret_eq_rInner_occ, ← M.ret_eq_rInner_occ, sub_eq_zero] at h0
    exact h0
  have hconst_state : ∀ s ∈ M.Sfeas, ∀ η₁ ∈ M.XiFrom s, ∀ η₂ ∈ M.XiFrom s,
      M.ret ΔR η₁ = M.ret ΔR η₂ := by
    intro s hs η₁ h1 η₂ h2
    rcases hs with ⟨s0, hs0, α, hα⟩
    have h1' : trajAppend α η₁ ∈ M.Xi := Set.mem_biUnion hs0 (M.trajAppend_mem_XiFrom hα h1)
    have h2' : trajAppend α η₂ ∈ M.Xi := Set.mem_biUnion hs0 (M.trajAppend_mem_XiFrom hα h2)
    have heq : M.ret ΔR (trajAppend α η₁) = M.ret ΔR (trajAppend α η₂) :=
      (hconst_Xi _ h1').trans (hconst_Xi _ h2').symm
    rw [M.ret_append ΔR α η₁, M.ret_append ΔR α η₂] at heq
    simp only [pathMap, add_right_inj] at heq
    exact mul_left_cancel₀ (pow_pos M.hγ0 _).ne' heq
  let Φ : S → ℝ := fun s => if s ∈ M.Sfeas then -M.ret ΔR (M.defaultTraj s) else 0
  refine ⟨Φ, -M.ret ΔR ξ₀, ?_, ?_⟩
  · intro s0 hs0
    have hfeas : s0 ∈ M.Sfeas := M.S0_subset_Sfeas hs0
    simp only [Φ, if_pos hfeas, neg_inj]
    exact hconst_Xi (M.defaultTraj s0) (Set.mem_biUnion hs0 (M.defaultTraj_mem_XiFrom s0))
  · intro e he
    have hs1 : e.1 ∈ M.Sfeas := he.2
    have hs2 : e.2.2 ∈ M.Sfeas := M.Efeas_tgt_mem_Sfeas he
    simp only [Φ, if_pos hs1, if_pos hs2]
    have hcons : trajCons e (M.defaultTraj e.2.2) ∈ M.XiFrom e.1 :=
      M.trajCons_mem_XiFrom he.1 (M.defaultTraj_mem_XiFrom e.2.2)
    have heq := hconst_state e.1 hs1 (trajCons e (M.defaultTraj e.2.2)) hcons
      (M.defaultTraj e.1) (M.defaultTraj_mem_XiFrom e.1)
    rw [M.ret_cons] at heq
    linarith

lemma V0_eq_potentialShift (M : MDPModel S A) :
    M.V0 = { ΔR | M.IsPotentialShift ΔR } := by
  ext ΔR
  exact ⟨M.mem_V0_imp_potentialShift, M.potentialShift_mem_V0⟩

lemma cardinalOrbit_subset_equivClass (M : MDPModel S A) (R : Reward S A) :
    M.CardinalOrbit R ⊆ M.EquivClass R := by
  rintro R' ⟨c, hc, ΔR, hΔR, rfl⟩
  change M.OrdEquiv R (c • R + ΔR)
  rw [M.ordEquiv_iff_sign_DSet]
  intro d hd
  rw [rInner_add_left, rInner_smul_left, hΔR d hd, add_zero, realSign_mul_pos hc]

-- Remark 3.3: absorbing terminal state potential normalization
lemma potential_zero_at_absorbing_terminal (M : MDPModel S A)
    {s_bot : S} (hs_bot : s_bot ∈ M.Sfeas)
    (habs : ∀ e ∈ M.Efeas, e.1 = s_bot → e.2.2 = s_bot)
    {R R' : Reward S A} {c : ℝ} {Φ : S → ℝ}
    (hR0 : ∀ e ∈ M.Efeas, e.1 = s_bot → R e = 0)
    (hR'0 : ∀ e ∈ M.Efeas, e.1 = s_bot → R' e = 0)
    (hpot : ∀ e ∈ M.Efeas, R' e = c * R e + M.γ * Φ e.2.2 - Φ e.1) :
    Φ s_bot = 0 := by
  let e : Edge S A := M.defaultOut s_bot
  have he : e ∈ M.Efeas := ⟨M.defaultOut_mem s_bot, hs_bot⟩
  have hsrc : e.1 = s_bot := rfl
  have htgt : e.2.2 = s_bot := habs e he hsrc
  have h1 := hpot e he
  rw [hR0 e he hsrc, hR'0 e he hsrc, hsrc, htgt] at h1
  have hγ1 : M.γ - 1 ≠ 0 := sub_ne_zero.2 M.hγ1.ne
  have h2 : (M.γ - 1) * Φ s_bot = 0 := by linarith
  exact (mul_eq_zero.1 h2).resolve_left hγ1

theorem theorem2_conic_geometry (M : MDPModel S A) (R : Reward S A) :
    (∀ R' : Reward S A,
      M.OrdEquiv R R' ↔ ∀ d ∈ M.DSet, realSign (rInner R' d) = realSign (rInner R d)) ∧
    (∀ {c : ℝ} {R' : Reward S A}, 0 < c → R' ∈ M.EquivClass R → c • R' ∈ M.EquivClass R) ∧
    (∀ {R₁ R₂ : Reward S A}, R₁ ∈ M.EquivClass R → R₂ ∈ M.EquivClass R →
      R₁ + R₂ ∈ M.EquivClass R) ∧
    (M.V0 = M.EquivClass 0 ∧ M.V0 = { ΔR | M.IsPotentialShift ΔR }) ∧
    (M.CardinalOrbit R ⊆ M.EquivClass R) :=
  ⟨fun R' => M.ordEquiv_iff_sign_DSet R R',
   fun hc hR' => M.equivClass_smul hc hR',
   fun h1 h2 => M.equivClass_add h1 h2,
   ⟨M.V0_eq_equivClass_zero, M.V0_eq_potentialShift⟩,
   M.cardinalOrbit_subset_equivClass R⟩

end FrontierRL.RewardRanking120.MDPModel

end Stage_Thm2

section Stage_Thm3

open scoped Classical BigOperators Topology ENNReal

namespace FrontierRL.RewardRanking120

-- ============================================================================
-- Section 8: One-Point Differentiability of Continuous Monotone Functions
-- ============================================================================

lemma exists_interior_diff_of_continuousOn_monotoneOn {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hcont : ContinuousOn f (Set.Icc a b))
    (hmono : MonotoneOn f (Set.Icc a b)) :
    ∃ y ∈ Set.Ioo a b, ∃ c : ℝ, 0 ≤ c ∧
      ∀ ε > 0, ∃ δ > 0, Set.Ioo (y - δ) (y + δ) ⊆ Set.Ioo a b ∧
        ∀ z ∈ Set.Ioo (y - δ) (y + δ), |f z - f y - c * (z - y)| ≤ ε * |z - y| := by
  let clamp : ℝ → ℝ := fun x => max a (min x b)
  have hclamp_mem : ∀ x : ℝ, clamp x ∈ Set.Icc a b := fun x =>
    ⟨le_max_left _ _, max_le hab.le (min_le_right _ _)⟩
  have hclamp_eq : ∀ x ∈ Set.Icc a b, clamp x = x := by
    intro x hx
    simp only [clamp, min_eq_left hx.2, max_eq_right hx.1]
  have hclamp_cont : Continuous clamp :=
    continuous_const.max (continuous_id.min continuous_const)
  have hclamp_mono : Monotone clamp := fun x y hxy =>
    max_le_max_left a (min_le_min_right b hxy)
  let g : ℝ → ℝ := fun x => f (clamp x)
  have hg_eq : ∀ x ∈ Set.Icc a b, g x = f x := fun x hx => by simp [g, hclamp_eq x hx]
  have hg_cont : Continuous g := hcont.comp_continuous hclamp_cont hclamp_mem
  have hg_mono : Monotone g := fun x y hxy =>
    hmono (hclamp_mem x) (hclamp_mem y) (hclamp_mono hxy)
  let G : StieltjesFunction :=
    { toFun := g
      mono' := hg_mono
      right_continuous' := fun x => hg_cont.continuousAt.continuousWithinAt }
  let ρ : MeasureTheory.Measure ℝ := G.measure
  have hρ_univ_le : ρ Set.univ ≤ ENNReal.ofReal (f b - f a) := by
    have hunion : (Set.univ : Set ℝ) = ⋃ n : ℕ, Set.Ioc (a - (n : ℝ)) (b + (n : ℝ)) := by
      ext x
      simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_Ioc, true_iff]
      obtain ⟨n, hn⟩ := exists_nat_gt (max (a - x) (x - b))
      refine ⟨n, ?_, ?_⟩
      · have : a - x < (n : ℝ) := (le_max_left _ _).trans_lt hn
        linarith
      · have : x - b < (n : ℝ) := (le_max_right _ _).trans_lt hn
        linarith
    have hmono_sets : Monotone (fun n : ℕ => Set.Ioc (a - (n : ℝ)) (b + (n : ℝ))) := by
      intro m n hmn
      have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hmn
      exact Set.Ioc_subset_Ioc (by linarith) (by linarith)
    rw [hunion, hmono_sets.measure_iUnion]
    refine iSup_le fun n => ?_
    change G.measure (Set.Ioc (a - (n : ℝ)) (b + (n : ℝ))) ≤ ENNReal.ofReal (f b - f a)
    rw [StieltjesFunction.measure_Ioc]
    have hlow : G (a - (n : ℝ)) = f a := by
      change f (max a (min (a - (n : ℝ)) b)) = f a
      have h1 : min (a - (n : ℝ)) b = a - (n : ℝ) := min_eq_left (by linarith)
      rw [h1, max_eq_left (by linarith)]
    have hhi : G (b + (n : ℝ)) = f b := by
      change f (max a (min (b + (n : ℝ)) b)) = f b
      have h1 : min (b + (n : ℝ)) b = b := min_eq_right (by linarith)
      rw [h1, max_eq_right hab.le]
    rw [hlow, hhi]
  haveI hρ_fin : MeasureTheory.IsFiniteMeasure ρ :=
    ⟨lt_of_le_of_lt hρ_univ_le ENNReal.ofReal_lt_top⟩
  let σ : MeasureTheory.Measure ℝ := ρ.singularPart MeasureTheory.volume
  have hσ_le : σ ≤ ρ := MeasureTheory.Measure.singularPart_le ρ MeasureTheory.volume
  haveI hσ_fin : MeasureTheory.IsFiniteMeasure σ :=
    ⟨lt_of_le_of_lt (hσ_le Set.univ) (MeasureTheory.measure_lt_top ρ Set.univ)⟩
  let d : ℝ → ℝ := fun x => (ρ.rnDeriv MeasureTheory.volume x).toReal
  have hdecomp : MeasureTheory.volume.withDensity (ρ.rnDeriv MeasureTheory.volume) + σ = ρ :=
    MeasureTheory.Measure.rnDeriv_add_singularPart ρ MeasureTheory.volume
  have hσ_rn0 : σ.rnDeriv MeasureTheory.volume =ᵐ[MeasureTheory.volume] 0 :=
    MeasureTheory.Measure.rnDeriv_eq_zero_of_mutuallySingular
      (MeasureTheory.Measure.mutuallySingular_singularPart ρ MeasureTheory.volume)
      MeasureTheory.Measure.AbsolutelyContinuous.rfl
  have hlint_lt_top : ∫⁻ x, ρ.rnDeriv MeasureTheory.volume x ∂MeasureTheory.volume < ⊤ := by
    have hle : MeasureTheory.volume.withDensity (ρ.rnDeriv MeasureTheory.volume) Set.univ ≤
        ρ Set.univ := by
      conv_rhs => rw [← hdecomp]
      rw [MeasureTheory.Measure.coe_add, Pi.add_apply]
      exact le_self_add
    rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, MeasureTheory.Measure.restrict_univ] at hle
    exact lt_of_le_of_lt hle (MeasureTheory.measure_lt_top ρ Set.univ)
  have hd_meas : Measurable (ρ.rnDeriv MeasureTheory.volume) :=
    MeasureTheory.Measure.measurable_rnDeriv ρ MeasureTheory.volume
  have hd_int : MeasureTheory.Integrable d MeasureTheory.volume :=
    MeasureTheory.integrable_toReal_of_lintegral_ne_top hd_meas.aemeasurable hlint_lt_top.ne
  have hd_ae_lt : ∀ᵐ x ∂MeasureTheory.volume, ρ.rnDeriv MeasureTheory.volume x < ⊤ :=
    MeasureTheory.ae_lt_top hd_meas hlint_lt_top.ne
  -- Key identity: for u ≤ v, g v - g u = (∫ x in Ioc u v, d x) + (σ (Ioc u v)).toReal
  have hg_diff_eq : ∀ u v : ℝ, u ≤ v →
      g v - g u = (∫ x in Set.Ioc u v, d x ∂MeasureTheory.volume) + (σ (Set.Ioc u v)).toReal := by
    intro u v huv
    have hρ_ioc : ρ (Set.Ioc u v) = ENNReal.ofReal (g v - g u) := by
      change G.measure (Set.Ioc u v) = ENNReal.ofReal (G v - G u)
      exact StieltjesFunction.measure_Ioc G u v
    have hsplit : ρ (Set.Ioc u v) =
        (∫⁻ x in Set.Ioc u v, ρ.rnDeriv MeasureTheory.volume x ∂MeasureTheory.volume) +
          σ (Set.Ioc u v) := by
      conv_lhs => rw [← hdecomp]
      rw [MeasureTheory.Measure.coe_add, Pi.add_apply,
        MeasureTheory.withDensity_apply _ measurableSet_Ioc]
    have hfin1 : (∫⁻ x in Set.Ioc u v, ρ.rnDeriv MeasureTheory.volume x ∂MeasureTheory.volume) ≠ ⊤ := by
      refine ne_of_lt (lt_of_le_of_lt ?_ hlint_lt_top)
      exact MeasureTheory.setLIntegral_le_lintegral (Set.Ioc u v) _
    have hfin2 : σ (Set.Ioc u v) ≠ ⊤ := MeasureTheory.measure_ne_top σ _
    have htoReal : (ρ (Set.Ioc u v)).toReal =
        (∫⁻ x in Set.Ioc u v, ρ.rnDeriv MeasureTheory.volume x ∂MeasureTheory.volume).toReal +
          (σ (Set.Ioc u v)).toReal := by
      rw [hsplit, ENNReal.toReal_add hfin1 hfin2]
    rw [hρ_ioc, ENNReal.toReal_ofReal (sub_nonneg.2 (hg_mono huv))] at htoReal
    have hint_eq :
        (∫⁻ x in Set.Ioc u v, ρ.rnDeriv MeasureTheory.volume x ∂MeasureTheory.volume).toReal =
          ∫ x in Set.Ioc u v, d x ∂MeasureTheory.volume := by
      rw [MeasureTheory.integral_toReal hd_meas.aemeasurable
        (MeasureTheory.ae_restrict_of_ae hd_ae_lt)]
    rw [hint_eq] at htoReal
    exact htoReal
  -- Combine a.e. Besicovitch differentiation for σ and Lebesgue points for d
  have hae1 : ∀ᵐ y ∂MeasureTheory.volume,
      Filter.Tendsto (fun r => σ (Metric.closedBall y r) / MeasureTheory.volume (Metric.closedBall y r))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    filter_upwards [Besicovitch.ae_tendsto_rnDeriv σ MeasureTheory.volume, hσ_rn0] with y hy h0
    simpa [h0] using hy
  have hae2 : ∀ᵐ y ∂MeasureTheory.volume,
      Filter.Tendsto (fun r => ⨍ x in Metric.closedBall y r, ‖d x - d y‖ ∂MeasureTheory.volume)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    filter_upwards [VitaliFamily.ae_tendsto_average_norm_sub
      (Besicovitch.vitaliFamily (MeasureTheory.volume : MeasureTheory.Measure ℝ))
      hd_int.locallyIntegrable] with y hy
    exact hy.comp (Besicovitch.tendsto_filterAt MeasureTheory.volume y)
  have hae : ∀ᵐ y ∂(MeasureTheory.volume.restrict (Set.Ioo a b)),
      (Filter.Tendsto (fun r => σ (Metric.closedBall y r) / MeasureTheory.volume (Metric.closedBall y r))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
      (Filter.Tendsto (fun r => ⨍ x in Metric.closedBall y r, ‖d x - d y‖ ∂MeasureTheory.volume)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :=
    MeasureTheory.ae_restrict_of_ae (hae1.and hae2)
  have hne_Ioo : (MeasureTheory.volume.restrict (Set.Ioo a b)) ≠ 0 := by
    intro h0
    have hvol : MeasureTheory.volume (Set.Ioo a b) = 0 := by
      have := congrArg (fun μ => μ Set.univ) h0
      simpa [MeasureTheory.Measure.restrict_apply_univ] using this
    rw [Real.volume_Ioo] at hvol
    have hpos : 0 < b - a := sub_pos.2 hab
    exact (ENNReal.ofReal_pos.2 hpos).ne' hvol
  haveI : Filter.NeBot (MeasureTheory.ae (MeasureTheory.volume.restrict (Set.Ioo a b))) :=
    MeasureTheory.ae_neBot.2 hne_Ioo
  have hmem_ae : ∀ᵐ y ∂(MeasureTheory.volume.restrict (Set.Ioo a b)), y ∈ Set.Ioo a b :=
    MeasureTheory.ae_restrict_mem measurableSet_Ioo
  obtain ⟨y, hy_mem, hy_sig, hy_leb⟩ := (hmem_ae.and hae).exists
  refine ⟨y, hy_mem, d y, ENNReal.toReal_nonneg, ?_⟩
  intro ε hε
  -- Extract radius thresholds from hy_sig and hy_leb
  have hsig_ev : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      σ (Metric.closedBall y r) / MeasureTheory.volume (Metric.closedBall y r) <
        ENNReal.ofReal (ε / 4) :=
    hy_sig.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (by linarith)))
  have hleb_ev : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (⨍ x in Metric.closedBall y r, ‖d x - d y‖ ∂MeasureTheory.volume) < ε / 4 :=
    hy_leb.eventually (gt_mem_nhds (by linarith))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (hsig_ev.and hleb_ev)
  let δ := min (min (y - a) (b - y)) δ₁
  have hδ_pos : 0 < δ := by
    have h1 : 0 < y - a := sub_pos.2 hy_mem.1
    have h2 : 0 < b - y := sub_pos.2 hy_mem.2
    exact lt_min (lt_min h1 h2) hδ₁_pos
  have hδ_sub : Set.Ioo (y - δ) (y + δ) ⊆ Set.Ioo a b := by
    intro z hz
    have hδa : δ ≤ y - a := (min_le_left _ _).trans (min_le_left _ _)
    have hδb : δ ≤ b - y := (min_le_left _ _).trans (min_le_right _ _)
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  refine ⟨δ, hδ_pos, hδ_sub, ?_⟩
  intro z hz
  have hz_ab : z ∈ Set.Icc a b := Set.Ioo_subset_Icc_self (hδ_sub hz)
  have hy_ab : y ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hy_mem
  rw [← hg_eq z hz_ab, ← hg_eq y hy_ab]
  rcases lt_trichotomy z y with hzy | rfl | hyz
  · -- Case z < y
    let r := y - z
    have hr_pos : 0 < r := sub_pos.2 hzy
    have hr_le : r ≤ δ₁ := by
      have h1 : r < δ := by linarith [hz.1]
      exact h1.le.trans (min_le_right _ _)
    have hr_good := hδ₁ ⟨hr_pos, hr_le⟩
    have hvol_ball : MeasureTheory.volume (Metric.closedBall y r) = ENNReal.ofReal (2 * r) := by
      rw [Real.closedBall_eq_Icc, Real.volume_Icc]
      congr 1; ring
    have hσ_bound : (σ (Metric.closedBall y r)).toReal ≤ (ε / 4) * (2 * r) := by
      have hlt := hr_good.1
      rw [hvol_ball] at hlt
      have h2r_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (2 * r) := ENNReal.ofReal_pos.2 (by linarith)
      have h2r_top : ENNReal.ofReal (2 * r) ≠ ⊤ := ENNReal.ofReal_ne_top
      have hmul : σ (Metric.closedBall y r) ≤ ENNReal.ofReal (ε / 4) * ENNReal.ofReal (2 * r) :=
        (ENNReal.div_le_iff_le_mul (Or.inl h2r_pos.ne') (Or.inl h2r_top)).1 hlt.le
      rw [← ENNReal.ofReal_mul (by linarith)] at hmul
      exact (ENNReal.toReal_le_toReal (MeasureTheory.measure_ne_top σ _) ENNReal.ofReal_ne_top).2
        hmul |>.trans_eq (ENNReal.toReal_ofReal (by nlinarith))
    have hleb_bound : (∫ x in Metric.closedBall y r, |d x - d y| ∂MeasureTheory.volume) ≤
        (ε / 4) * (2 * r) := by
      have havg := hr_good.2
      rw [MeasureTheory.setAverage_eq, smul_eq_mul, MeasureTheory.Measure.real, hvol_ball,
        ENNReal.toReal_ofReal (by linarith)] at havg
      have h2r : 0 < 2 * r := by linarith
      have hnorm : (∫ x in Metric.closedBall y r, ‖d x - d y‖ ∂MeasureTheory.volume) =
          ∫ x in Metric.closedBall y r, |d x - d y| ∂MeasureTheory.volume := by
        simp [Real.norm_eq_abs]
      rw [hnorm] at havg
      have := (inv_mul_lt_iff₀ h2r).1 havg
      linarith
    have hsub_ball : Set.Ioc z y ⊆ Metric.closedBall y r := by
      intro x hx
      rw [Real.closedBall_eq_Icc]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hdiff := hg_diff_eq z y hzy.le
    have hvol_ioc : MeasureTheory.volume.real (Set.Ioc z y) = r := by
      rw [MeasureTheory.Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal hr_pos.le]
    have hconst_int : ∫ _x in Set.Ioc z y, d y ∂MeasureTheory.volume = r * d y := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, hvol_ioc]
    have hint_sub : (∫ x in Set.Ioc z y, d x ∂MeasureTheory.volume) - r * d y =
        ∫ x in Set.Ioc z y, (d x - d y) ∂MeasureTheory.volume := by
      rw [← hconst_int, ← MeasureTheory.integral_sub hd_int.integrableOn
        (MeasureTheory.integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))]
    have hrewrite : g z - g y - d y * (z - y) =
        -((∫ x in Set.Ioc z y, (d x - d y) ∂MeasureTheory.volume) + (σ (Set.Ioc z y)).toReal) := by
      rw [← hint_sub]
      have : r = y - z := rfl
      linarith [hdiff]
    have h1 : |∫ x in Set.Ioc z y, (d x - d y) ∂MeasureTheory.volume| ≤
        ∫ x in Set.Ioc z y, |d x - d y| ∂MeasureTheory.volume := by
      simpa [Real.norm_eq_abs] using
        MeasureTheory.norm_integral_le_integral_norm (fun x => d x - d y)
    have h2 : (∫ x in Set.Ioc z y, |d x - d y| ∂MeasureTheory.volume) ≤
        ∫ x in Metric.closedBall y r, |d x - d y| ∂MeasureTheory.volume := by
      have hint_abs : MeasureTheory.IntegrableOn (fun x => |d x - d y|)
          (Metric.closedBall y r) MeasureTheory.volume :=
        (hd_int.integrableOn.sub (MeasureTheory.integrableOn_const
          (by rw [hvol_ball]; exact ENNReal.ofReal_ne_top))).abs
      exact MeasureTheory.setIntegral_mono_set hint_abs
        (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        (Filter.Eventually.of_forall hsub_ball)
    have h3 : (σ (Set.Ioc z y)).toReal ≤ (σ (Metric.closedBall y r)).toReal :=
      ENNReal.toReal_mono (MeasureTheory.measure_ne_top σ _) (MeasureTheory.measure_mono hsub_ball)
    have habs_r : |z - y| = r := by rw [abs_of_neg (sub_neg.2 hzy)]; ring
    rw [hrewrite, abs_neg, habs_r]
    have htri := abs_add_le (∫ x in Set.Ioc z y, (d x - d y) ∂MeasureTheory.volume)
      (σ (Set.Ioc z y)).toReal
    rw [abs_of_nonneg ENNReal.toReal_nonneg] at htri
    linarith
  · -- Case z = y
    simp
  · -- Case y < z
    let r := z - y
    have hr_pos : 0 < r := sub_pos.2 hyz
    have hr_le : r ≤ δ₁ := by
      have h1 : r < δ := by linarith [hz.2]
      exact h1.le.trans (min_le_right _ _)
    have hr_good := hδ₁ ⟨hr_pos, hr_le⟩
    have hvol_ball : MeasureTheory.volume (Metric.closedBall y r) = ENNReal.ofReal (2 * r) := by
      rw [Real.closedBall_eq_Icc, Real.volume_Icc]
      congr 1; ring
    have hσ_bound : (σ (Metric.closedBall y r)).toReal ≤ (ε / 4) * (2 * r) := by
      have hlt := hr_good.1
      rw [hvol_ball] at hlt
      have h2r_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (2 * r) := ENNReal.ofReal_pos.2 (by linarith)
      have h2r_top : ENNReal.ofReal (2 * r) ≠ ⊤ := ENNReal.ofReal_ne_top
      have hmul : σ (Metric.closedBall y r) ≤ ENNReal.ofReal (ε / 4) * ENNReal.ofReal (2 * r) :=
        (ENNReal.div_le_iff_le_mul (Or.inl h2r_pos.ne') (Or.inl h2r_top)).1 hlt.le
      rw [← ENNReal.ofReal_mul (by linarith)] at hmul
      exact (ENNReal.toReal_le_toReal (MeasureTheory.measure_ne_top σ _) ENNReal.ofReal_ne_top).2
        hmul |>.trans_eq (ENNReal.toReal_ofReal (by nlinarith))
    have hleb_bound : (∫ x in Metric.closedBall y r, |d x - d y| ∂MeasureTheory.volume) ≤
        (ε / 4) * (2 * r) := by
      have havg := hr_good.2
      rw [MeasureTheory.setAverage_eq, smul_eq_mul, MeasureTheory.Measure.real, hvol_ball,
        ENNReal.toReal_ofReal (by linarith)] at havg
      have h2r : 0 < 2 * r := by linarith
      have hnorm : (∫ x in Metric.closedBall y r, ‖d x - d y‖ ∂MeasureTheory.volume) =
          ∫ x in Metric.closedBall y r, |d x - d y| ∂MeasureTheory.volume := by
        simp [Real.norm_eq_abs]
      rw [hnorm] at havg
      have := (inv_mul_lt_iff₀ h2r).1 havg
      linarith
    have hsub_ball : Set.Ioc y z ⊆ Metric.closedBall y r := by
      intro x hx
      rw [Real.closedBall_eq_Icc]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hdiff := hg_diff_eq y z hyz.le
    have hvol_ioc : MeasureTheory.volume.real (Set.Ioc y z) = r := by
      rw [MeasureTheory.Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal hr_pos.le]
    have hconst_int : ∫ _x in Set.Ioc y z, d y ∂MeasureTheory.volume = r * d y := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, hvol_ioc]
    have hint_sub : (∫ x in Set.Ioc y z, d x ∂MeasureTheory.volume) - r * d y =
        ∫ x in Set.Ioc y z, (d x - d y) ∂MeasureTheory.volume := by
      rw [← hconst_int, ← MeasureTheory.integral_sub hd_int.integrableOn
        (MeasureTheory.integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))]
    have hrewrite : g z - g y - d y * (z - y) =
        (∫ x in Set.Ioc y z, (d x - d y) ∂MeasureTheory.volume) + (σ (Set.Ioc y z)).toReal := by
      rw [← hint_sub]
      have : r = z - y := rfl
      linarith [hdiff]
    have h1 : |∫ x in Set.Ioc y z, (d x - d y) ∂MeasureTheory.volume| ≤
        ∫ x in Set.Ioc y z, |d x - d y| ∂MeasureTheory.volume := by
      simpa [Real.norm_eq_abs] using
        MeasureTheory.norm_integral_le_integral_norm (fun x => d x - d y)
    have h2 : (∫ x in Set.Ioc y z, |d x - d y| ∂MeasureTheory.volume) ≤
        ∫ x in Metric.closedBall y r, |d x - d y| ∂MeasureTheory.volume := by
      have hint_abs : MeasureTheory.IntegrableOn (fun x => |d x - d y|)
          (Metric.closedBall y r) MeasureTheory.volume :=
        (hd_int.integrableOn.sub (MeasureTheory.integrableOn_const
          (by rw [hvol_ball]; exact ENNReal.ofReal_ne_top))).abs
      exact MeasureTheory.setIntegral_mono_set hint_abs
        (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        (Filter.Eventually.of_forall hsub_ball)
    have h3 : (σ (Set.Ioc y z)).toReal ≤ (σ (Metric.closedBall y r)).toReal :=
      ENNReal.toReal_mono (MeasureTheory.measure_ne_top σ _) (MeasureTheory.measure_mono hsub_ball)
    have habs_r : |z - y| = r := abs_of_pos hr_pos
    rw [hrewrite, habs_r]
    have htri := abs_add_le (∫ x in Set.Ioc y z, (d x - d y) ∂MeasureTheory.volume)
      (σ (Set.Ioc y z)).toReal
    rw [abs_of_nonneg ENNReal.toReal_nonneg] at htri
    linarith

namespace MDPModel

variable {S A : Type*} [Fintype S] [Fintype A]

-- ============================================================================
-- Section 9: Lemma 6.1 (Explicit Cycle-Covering Criterion for Interval-SCCs)
-- ============================================================================

def concatCyclesGo {ι : Type*} (cyc : ι → List (Edge S A))
    (hlen : ∀ i, 1 ≤ (cyc i).length) (seq : ℕ → ι) (k rem : ℕ) : Edge S A :=
  if h : rem < (cyc (seq k)).length then
    (cyc (seq k))[rem]
  else
    concatCyclesGo cyc hlen seq (k + 1) (rem - (cyc (seq k)).length)
termination_by rem
decreasing_by
  have hpos : 0 < (cyc (seq k)).length := Nat.lt_of_lt_of_le Nat.zero_lt_one (hlen (seq k))
  omega

def concatCycles {ι : Type*} (cyc : ι → List (Edge S A))
    (hlen : ∀ i, 1 ≤ (cyc i).length) (seq : ℕ → ι) : ℕ → Edge S A :=
  fun t => concatCyclesGo cyc hlen seq 0 t

omit [Fintype S] [Fintype A] in
lemma concatCyclesGo_shift {ι : Type*} (cyc : ι → List (Edge S A))
    (hlen : ∀ i, 1 ≤ (cyc i).length) :
    ∀ (t : ℕ) (seq : ℕ → ι) (k : ℕ),
      concatCyclesGo cyc hlen seq k t =
        concatCycles cyc hlen (fun j => seq (j + k)) t := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro seq k
    unfold concatCycles
    conv_lhs => rw [concatCyclesGo]
    conv_rhs => rw [concatCyclesGo]
    simp only [zero_add]
    by_cases h : t < (cyc (seq k)).length
    · simp [h]
    · have hpos : 0 < (cyc (seq k)).length := Nat.lt_of_lt_of_le Nat.zero_lt_one (hlen (seq k))
      have hlt : t - (cyc (seq k)).length < t := Nat.sub_lt (by omega) hpos
      have hseq : (fun j => seq (j + (k + 1))) = (fun j => seq (j + 1 + k)) := by
        funext j; congr 1; omega
      simp only [h, ↓reduceDIte]
      rw [ih (t - (cyc (seq k)).length) hlt seq (k + 1), hseq,
          ← ih (t - (cyc (seq k)).length) hlt (fun j => seq (j + k)) 1]

omit [Fintype S] [Fintype A] in
lemma concatCycles_eq_append {ι : Type*} (cyc : ι → List (Edge S A))
    (hlen : ∀ i, 1 ≤ (cyc i).length) (seq : ℕ → ι) :
    concatCycles cyc hlen seq =
      trajAppend (cyc (seq 0)) (concatCycles cyc hlen (fun j => seq (j + 1))) := by
  have haux : ∀ (l : List (Edge S A)) (η : ℕ → Edge S A) (t : ℕ),
      trajAppend l η t = if h : t < l.length then l[t] else η (t - l.length) := by
    intro l η
    induction l with
    | nil => intro t; simp [trajAppend]
    | cons e rest ih =>
        intro t
        cases t with
        | zero => simp [trajAppend, trajCons]
        | succ n =>
            simp only [trajAppend, trajCons, List.length_cons, Nat.add_lt_add_iff_right,
              List.getElem_cons_succ, Nat.succ_sub_succ_eq_sub]
            exact ih n
  funext t
  rw [haux]
  unfold concatCycles
  rw [concatCyclesGo]
  split_ifs with h
  · rfl
  · exact concatCyclesGo_shift cyc hlen (t - (cyc (seq 0)).length) seq 1

lemma concatCycles_mem_XiIn (M : MDPModel S A) {C : Set S} {u : S}
    {ι : Type*} (cyc : ι → List (Edge S A))
    (hcyc : ∀ i, IsPathIn (M.EdgeIn C) u u (cyc i))
    (hlen : ∀ i, 1 ≤ (cyc i).length) (seq : ℕ → ι) :
    concatCycles cyc hlen seq ∈ M.XiIn C u := by
  -- Prove by induction on t that for every seq, edges up to t are valid and linked
  have hfirst : ∀ s : ℕ → ι, (concatCycles cyc hlen s 0).1 = u := by
    intro s
    rw [concatCycles_eq_append]
    cases h : cyc (s 0) with
    | nil =>
        have := hlen (s 0)
        rw [h] at this
        simp at this
    | cons e rest =>
        have hp := hcyc (s 0)
        rw [h] at hp
        simpa [trajAppend, trajCons] using hp.2.1
  have hvalid : ∀ t : ℕ, ∀ s : ℕ → ι,
      concatCycles cyc hlen s t ∈ M.EdgeIn C ∧
        (concatCycles cyc hlen s t).2.2 = (concatCycles cyc hlen s (t + 1)).1 := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro s
      have hpath_step : ∀ (l : List (Edge S A)) (v : S) (η : ℕ → Edge S A),
          IsPathIn (M.EdgeIn C) v u l → (η 0).1 = u →
          ∀ j < l.length,
            trajAppend l η j ∈ M.EdgeIn C ∧ (trajAppend l η j).2.2 = (trajAppend l η (j + 1)).1 := by
        intro l
        induction l with
        | nil => intro _ _ _ _ j hj; simp at hj
        | cons e rest ihl =>
            intro v η ⟨he, _, hrest⟩ hη0 j hj
            cases j with
            | zero =>
                refine ⟨he, ?_⟩
                cases rest with
                | nil =>
                    simp [IsPathIn] at hrest
                    simp [trajAppend, trajCons, hrest, hη0]
                | cons e2 rest2 =>
                    simp [IsPathIn] at hrest
                    simp [trajAppend, trajCons, hrest.2.1]
            | succ m =>
                simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
                exact ihl e.2.2 η hrest hη0 m hj
      rw [concatCycles_eq_append]
      by_cases ht : t < (cyc (s 0)).length
      · exact hpath_step (cyc (s 0)) u _ (hcyc (s 0)) (hfirst (fun j => s (j + 1))) t ht
      · have hpos : 0 < (cyc (s 0)).length := Nat.lt_of_lt_of_le Nat.zero_lt_one (hlen (s 0))
        have hlt : t - (cyc (s 0)).length < t := Nat.sub_lt (by omega) hpos
        have haux : ∀ (l : List (Edge S A)) (η : ℕ → Edge S A) (m : ℕ),
            l.length ≤ m → trajAppend l η m = η (m - l.length) := by
          intro l η
          induction l with
          | nil => intro m _; simp [trajAppend]
          | cons e rest ihl =>
              intro m hm
              cases m with
              | zero => simp at hm
              | succ m' =>
                  simp only [trajAppend, trajCons, List.length_cons, Nat.succ_sub_succ_eq_sub]
                  exact ihl m' (Nat.le_of_succ_le_succ hm)
        have hge : (cyc (s 0)).length ≤ t := Nat.le_of_not_lt ht
        rw [haux _ _ t hge, haux _ _ (t + 1) (Nat.le_succ_of_le hge)]
        have hsub : t + 1 - (cyc (s 0)).length = (t - (cyc (s 0)).length) + 1 := by omega
        rw [hsub]
        exact ih (t - (cyc (s 0)).length) hlt (fun j => s (j + 1))
  exact ⟨fun t => (hvalid t seq).1, hfirst seq, fun t => (hvalid t seq).2⟩

theorem lemma61_cycle_covering (M : MDPModel S A) (R : Reward S A) {C : Set S}
    (hC : M.IsSCC C) {u : S} (hu : u ∈ C) {ι : Type*} [Fintype ι] [Nonempty ι]
    (cyc : ι → List (Edge S A))
    (hcyc : ∀ i, IsPathIn (M.EdgeIn C) u u (cyc i))
    (hlen : ∀ i, 1 ≤ (cyc i).length)
    (a b : ℝ) (hab : a < b)
    (hcover : Set.Icc a b ⊆ ⋃ i : ι, M.pathMap R (cyc i) '' Set.Icc a b) :
    Set.Icc a b ⊆ M.KC R C u ∧ M.IsIntervalSCC R C := by
  have hsub : Set.Icc a b ⊆ M.KC R C u := by
    intro z hz
    -- Build recursive sequence (idx k, z_seq k) with z_seq k ∈ Icc a b and z_seq k = pathMap (cyc (idx k)) (z_seq (k+1))
    have hstep : ∀ x : { y : ℝ // y ∈ Set.Icc a b },
        ∃ (i : ι) (y' : { y : ℝ // y ∈ Set.Icc a b }), M.pathMap R (cyc i) y'.1 = x.1 := by
      intro x
      have hx := hcover x.2
      simp only [Set.mem_iUnion, Set.mem_image] at hx
      rcases hx with ⟨i, y', hy', hxy⟩
      exact ⟨i, ⟨y', hy'⟩, hxy⟩
    let stepFn : { y : ℝ // y ∈ Set.Icc a b } → ι × { y : ℝ // y ∈ Set.Icc a b } :=
      fun x => ((hstep x).choose, (hstep x).choose_spec.choose)
    let stateSeq : ℕ → { y : ℝ // y ∈ Set.Icc a b } :=
      Nat.rec ⟨z, hz⟩ (fun _ cur => (stepFn cur).2)
    let idxSeq : ℕ → ι := fun k => (stepFn (stateSeq k)).1
    have hrel : ∀ k : ℕ,
        M.pathMap R (cyc (idxSeq k)) (stateSeq (k + 1)).1 = (stateSeq k).1 := by
      intro k
      exact (hstep (stateSeq k)).choose_spec.choose_spec
    let η : ℕ → Edge S A := concatCycles cyc hlen idxSeq
    have hη_in : η ∈ M.XiIn C u := M.concatCycles_mem_XiIn cyc hcyc hlen idxSeq
    -- Show |z - M.ret R η| ≤ M.γ ^ k * B for all k
    let B : ℝ := max |a| |b| + rewardBound R / (1 - M.γ)
    have hstate_bd : ∀ k : ℕ, |(stateSeq k).1| ≤ max |a| |b| := by
      intro k
      have hk := (stateSeq k).2
      rw [abs_le]
      have ha : -max |a| |b| ≤ a := by
        have := le_max_left |a| |b|
        linarith [neg_abs_le a]
      have hb : b ≤ max |a| |b| := (le_abs_self b).trans (le_max_right |a| |b|)
      exact ⟨ha.trans hk.1, hk.2.trans hb⟩
    have hB_nonneg : 0 ≤ B := by
      have h1 : 0 ≤ max |a| |b| := (abs_nonneg a).trans (le_max_left _ _)
      have h2 : 0 ≤ rewardBound R / (1 - M.γ) :=
        div_nonneg (rewardBound_nonneg R) (sub_pos.2 M.hγ1).le
      linarith
    have hbound : ∀ k : ℕ,
        |(stateSeq 0).1 - M.ret R (concatCycles cyc hlen idxSeq)| ≤ M.γ ^ k * B := by
      have hgen : ∀ k : ℕ, ∀ m : ℕ,
          |(stateSeq m).1 - M.ret R (concatCycles cyc hlen (fun j => idxSeq (j + m)))| ≤
            M.γ ^ k * B := by
        intro k
        induction k with
        | zero =>
            intro m
            simp only [pow_zero, one_mul]
            calc |(stateSeq m).1 - M.ret R (concatCycles cyc hlen (fun j => idxSeq (j + m)))|
                ≤ |(stateSeq m).1| + |M.ret R (concatCycles cyc hlen (fun j => idxSeq (j + m)))| :=
                  abs_sub _ _
              _ ≤ max |a| |b| + rewardBound R / (1 - M.γ) :=
                  add_le_add (hstate_bd m) (M.abs_ret_le R _)
        | succ k ih =>
            intro m
            rw [← hrel m, concatCycles_eq_append cyc hlen (fun j => idxSeq (j + m)),
                M.ret_append R]
            simp only [zero_add, pathMap]
            have hshift : (fun j => idxSeq (j + 1 + m)) = (fun j => idxSeq (j + (m + 1))) := by
              funext j
              rw [Nat.add_assoc, Nat.add_comm 1 m]
            rw [hshift]
            have hsub_eq :
                (M.pathRet R (cyc (idxSeq m)) + M.γ ^ (cyc (idxSeq m)).length * (stateSeq (m + 1)).1) -
                  (M.pathRet R (cyc (idxSeq m)) + M.γ ^ (cyc (idxSeq m)).length *
                    M.ret R (concatCycles cyc hlen (fun j => idxSeq (j + (m + 1))))) =
                M.γ ^ (cyc (idxSeq m)).length *
                  ((stateSeq (m + 1)).1 - M.ret R (concatCycles cyc hlen (fun j => idxSeq (j + (m + 1))))) := by
              ring
            rw [hsub_eq, abs_mul, abs_of_nonneg (pow_nonneg M.hγ0.le _)]
            have hγ_le : M.γ ^ (cyc (idxSeq m)).length ≤ M.γ := by
              simpa [pow_one] using pow_le_pow_of_le_one M.hγ0.le M.hγ1.le (hlen (idxSeq m))
            have hih := ih (m + 1)
            calc M.γ ^ (cyc (idxSeq m)).length *
                  |(stateSeq (m + 1)).1 - M.ret R (concatCycles cyc hlen (fun j => idxSeq (j + (m + 1))))|
                ≤ M.γ * (M.γ ^ k * B) :=
                  mul_le_mul hγ_le hih (abs_nonneg _) M.hγ0.le
              _ = M.γ ^ (k + 1) * B := by rw [pow_succ']; ring
      intro k
      simpa using hgen k 0
    have hdist0 : |z - M.ret R η| = 0 := by
      refine le_antisymm ?_ (abs_nonneg _)
      have htend : Filter.Tendsto (fun k : ℕ => M.γ ^ k * B) Filter.atTop (nhds (0 * B)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one M.hγ0.le M.hγ1).mul_const B
      rw [zero_mul] at htend
      exact ge_of_tendsto' htend hbound
    have hz_eq : M.ret R η = z := by linarith [abs_eq_zero.1 hdist0]
    exact ⟨η, hη_in, hz_eq⟩
  exact ⟨hsub, hC, u, hu, a, b, hab, hsub⟩

theorem lemma61_two_cycles (M : MDPModel S A) (R : Reward S A) {C : Set S}
    (hC : M.IsSCC C) {u : S} (hu : u ∈ C)
    (C₁ C₂ : List (Edge S A))
    (hC₁ : IsPathIn (M.EdgeIn C) u u C₁) (hC₂ : IsPathIn (M.EdgeIn C) u u C₂)
    (hL₁ : 1 ≤ C₁.length) (hL₂ : 1 ≤ C₂.length)
    (hne : M.pathRet R C₁ / (1 - M.γ ^ C₁.length) ≠ M.pathRet R C₂ / (1 - M.γ ^ C₂.length))
    (hsum : 1 ≤ M.γ ^ C₁.length + M.γ ^ C₂.length) :
    M.IsIntervalSCC R C := by
  let x₁ := M.pathRet R C₁ / (1 - M.γ ^ C₁.length)
  let x₂ := M.pathRet R C₂ / (1 - M.γ ^ C₂.length)
  have h1m1 : 0 < 1 - M.γ ^ C₁.length :=
    sub_pos.2 (pow_lt_one₀ M.hγ0.le M.hγ1 (Nat.pos_iff_ne_zero.1 (Nat.lt_of_lt_of_le Nat.zero_lt_one hL₁)))
  have h1m2 : 0 < 1 - M.γ ^ C₂.length :=
    sub_pos.2 (pow_lt_one₀ M.hγ0.le M.hγ1 (Nat.pos_iff_ne_zero.1 (Nat.lt_of_lt_of_le Nat.zero_lt_one hL₂)))
  have hfix1 : ∀ x, M.pathMap R C₁ x = x₁ + M.γ ^ C₁.length * (x - x₁) := by
    intro x
    simp only [pathMap, x₁]
    field_simp [h1m1.ne']
    ring
  have hfix2 : ∀ x, M.pathMap R C₂ x = x₂ + M.γ ^ C₂.length * (x - x₂) := by
    intro x
    simp only [pathMap, x₂]
    field_simp [h1m2.ne']
    ring
  -- WLOG x₁ < x₂ (or handle both via symmetry)
  have haux : ∀ (P₁ P₂ : List (Edge S A)),
      IsPathIn (M.EdgeIn C) u u P₁ → IsPathIn (M.EdgeIn C) u u P₂ →
      1 ≤ P₁.length → 1 ≤ P₂.length →
      M.pathRet R P₁ / (1 - M.γ ^ P₁.length) < M.pathRet R P₂ / (1 - M.γ ^ P₂.length) →
      1 ≤ M.γ ^ P₁.length + M.γ ^ P₂.length →
      M.IsIntervalSCC R C := by
    intro P₁ P₂ hP₁ hP₂ hlen1 hlen2 hlt hge
    let a := M.pathRet R P₁ / (1 - M.γ ^ P₁.length)
    let b := M.pathRet R P₂ / (1 - M.γ ^ P₂.length)
    have hp1 : 0 < M.γ ^ P₁.length := pow_pos M.hγ0 _
    have hp2 : 0 < M.γ ^ P₂.length := pow_pos M.hγ0 _
    have hd1 : 0 < 1 - M.γ ^ P₁.length :=
      sub_pos.2 (pow_lt_one₀ M.hγ0.le M.hγ1 (Nat.pos_iff_ne_zero.1 (Nat.lt_of_lt_of_le Nat.zero_lt_one hlen1)))
    have hd2 : 0 < 1 - M.γ ^ P₂.length :=
      sub_pos.2 (pow_lt_one₀ M.hγ0.le M.hγ1 (Nat.pos_iff_ne_zero.1 (Nat.lt_of_lt_of_le Nat.zero_lt_one hlen2)))
    let cyc : Bool → List (Edge S A) := fun b => if b then P₂ else P₁
    refine (M.lemma61_cycle_covering R hC hu cyc (fun i => by cases i <;> assumption)
      (fun i => by cases i <;> assumption) a b hlt ?_).2
    intro y hy
    simp only [Set.mem_iUnion, Set.mem_image]
    by_cases hmid : y ≤ a + M.γ ^ P₁.length * (b - a)
    · refine ⟨false, a + (y - a) / M.γ ^ P₁.length, ⟨?_, ?_⟩, ?_⟩
      · have : 0 ≤ (y - a) / M.γ ^ P₁.length := div_nonneg (sub_nonneg.2 hy.1) hp1.le
        linarith
      · have : (y - a) / M.γ ^ P₁.length ≤ b - a := (div_le_iff₀ hp1).2 (by linarith)
        linarith
      · simp only [cyc, Bool.false_eq_true, ↓reduceIte, pathMap, a]
        field_simp [hp1.ne', hd1.ne']
        ring
    · push_neg at hmid
      have hy_ge : b - M.γ ^ P₂.length * (b - a) ≤ y := by nlinarith
      refine ⟨true, b - (b - y) / M.γ ^ P₂.length, ⟨?_, ?_⟩, ?_⟩
      · have : (b - y) / M.γ ^ P₂.length ≤ b - a := (div_le_iff₀ hp2).2 (by linarith)
        linarith
      · have : 0 ≤ (b - y) / M.γ ^ P₂.length := div_nonneg (sub_nonneg.2 hy.2) hp2.le
        linarith
      · simp only [cyc, ↓reduceIte, pathMap, b]
        field_simp [hp2.ne', hd2.ne']
        ring
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact haux C₁ C₂ hC₁ hC₂ hL₁ hL₂ hlt hsum
  · exact haux C₂ C₁ hC₂ hC₁ hL₂ hL₁ hgt (by linarith)

-- ============================================================================
-- Section 10: Theorem 3 (Downstream Interval Rigidity Theorem)
-- ============================================================================

lemma bellmanConjugacy_path (M : MDPModel S A) {R R' : Reward S A}
    {f : ℝ → ℝ} {fs : S → ℝ → ℝ} (hbc : M.IsBellmanConjugacy R R' f fs) :
    ∀ {s s' : S} {π : List (Edge S A)},
      IsPathIn M.Efeas s s' π → ∀ x ∈ M.Ks R s',
        fs s (M.pathMap R π x) = M.pathMap R' π (fs s' x)
  | s, s', [], hπ, x, _ => by
      simp [IsPathIn] at hπ
      subst hπ
      simp [pathMap, pathRet]
  | s, s', e :: rest, ⟨he, hsrc, hrest⟩, x, hx => by
      subst hsrc
      have hsub_mem : M.pathMap R rest x ∈ M.Ks R e.2.2 := by
        rcases hx with ⟨η, hη, rfl⟩
        exact ⟨trajAppend rest η, M.trajAppend_mem_XiFrom (hrest.mono M.Efeas_subset_E) hη,
          M.ret_append R rest η⟩
      have hih := M.bellmanConjugacy_path hbc hrest x hx
      have hstep := hbc.2.2.2 e he (M.pathMap R rest x) hsub_mem
      have hmap : M.pathMap R (e :: rest) x = R e + M.γ * M.pathMap R rest x := by
        simp only [pathMap, pathRet, List.length_cons, pow_succ']; ring
      have hmap' : M.pathMap R' (e :: rest) (fs s' x) =
          R' e + M.γ * M.pathMap R' rest (fs s' x) := by
        simp only [pathMap, pathRet, List.length_cons, pow_succ']; ring
      rw [hmap, hstep, hih, hmap']

theorem theorem3_downstream_interval_rigidity (M : MDPModel S A) {R R' : Reward S A}
    {C : Set S} (hInt : M.IsIntervalSCC R C) (hord : M.OrdEquiv R R') :
    ∃ (c : ℝ) (Φ : S → ℝ), 0 < c ∧
      (∀ s ∈ M.ReachFrom C, ∀ η ∈ M.XiFrom s, M.ret R' η = c * M.ret R η - Φ s) ∧
      (∀ e ∈ M.Efeas, e.1 ∈ M.ReachFrom C →
        R' e = c * R e + M.γ * Φ e.2.2 - Φ e.1) ∧
      (∀ (c' : ℝ) (Φ' : S → ℝ),
        (∀ e ∈ M.Efeas, e.1 ∈ M.ReachFrom C → R' e = c' * R e + M.γ * Φ' e.2.2 - Φ' e.1) →
        c' = c ∧ ∀ s ∈ M.ReachFrom C, Φ' s = Φ s) := by
  rcases hInt with ⟨hC, u0, hu0, a, b, hab, hIcc⟩
  obtain ⟨f, fs, hbc⟩ := M.ordEquiv_imp_exists_bellmanConjugacy hord
  have hu0_feas : u0 ∈ M.Sfeas := hC.1 hu0
  have hIcc_Ks : Set.Icc a b ⊆ M.Ks R u0 := hIcc.trans (M.KC_subset_Ks R)
  -- Step 1: Differentiability at one interior point y ∈ (a, b)
  obtain ⟨hu0_homeo, hhomeo_eq⟩ := M.bellmanConjugacy_homeomorph_state hbc hu0_feas
  have hcont_Ks : ContinuousOn (fs u0) (M.Ks R u0) := by
    rw [continuousOn_iff_continuous_restrict]
    have hcomp : (Set.restrict (M.Ks R u0) (fs u0)) =
        Subtype.val ∘ (hu0_homeo : M.Ks R u0 → M.Ks R' u0) := by
      funext x
      exact (hhomeo_eq x).symm
    rw [hcomp]
    exact continuous_subtype_val.comp hu0_homeo.continuous
  have hcont_Icc : ContinuousOn (fs u0) (Set.Icc a b) := hcont_Ks.mono hIcc_Ks
  have hmono_Icc : MonotoneOn (fs u0) (Set.Icc a b) :=
    ((M.bellmanConjugacy_strictMono_state hbc hu0_feas).mono hIcc_Ks).monotoneOn
  obtain ⟨y, hy_Ioo, c, hc_nonneg, hdiff⟩ :=
    exists_interior_diff_of_continuousOn_monotoneOn hab hcont_Icc hmono_Icc
  -- Step 2: Recurrent zoom along a coding trajectory η ∈ XiIn C u0 with ret R η = y
  obtain ⟨η, hη_in, hη_ret⟩ := hIcc (Set.Ioo_subset_Icc_self hy_Ioo)
  obtain ⟨v, hv_inf_coe⟩ := Finite.exists_infinite_fiber (fun n : ℕ => (η n).1)
  have hv_inf : { n : ℕ | (η n).1 = v }.Infinite := Set.infinite_coe_iff.1 hv_inf_coe
  obtain ⟨n₀, hn₀⟩ := hv_inf.nonempty
  have hv_C : v ∈ C := by
    have hmem : (η n₀).1 ∈ C := (hη_in.1 n₀).2.1
    have heq : (η n₀).1 = v := hn₀
    rwa [heq] at hmem
  have hv_feas : v ∈ M.Sfeas := hC.1 hv_C
  -- Step 3: Global affinity of fs v on the entire return set Ks R v
  let D : ℝ := 2 * rewardBound R / (1 - M.γ) + 1
  have hD_pos : 0 < D := by
    have h1 : 0 < 1 - M.γ := sub_pos.2 M.hγ1
    have h2 : 0 ≤ 2 * rewardBound R / (1 - M.γ) :=
      div_nonneg (mul_nonneg (by norm_num) (rewardBound_nonneg R)) h1.le
    linarith
  have hdiam : ∀ x₁ ∈ M.Ks R v, ∀ x₂ ∈ M.Ks R v, |x₁ - x₂| ≤ D := by
    rintro _ ⟨η₁, _, rfl⟩ _ ⟨η₂, _, rfl⟩
    have h1 := M.abs_ret_le R η₁
    have h2 := M.abs_ret_le R η₂
    have htri := abs_sub (M.ret R η₁) (M.ret R η₂)
    have hdiv : rewardBound R / (1 - M.γ) + rewardBound R / (1 - M.γ) =
        2 * rewardBound R / (1 - M.γ) := by ring
    linarith
  have haff_v : ∀ x₁ ∈ M.Ks R v, ∀ x₂ ∈ M.Ks R v,
      fs v x₂ - fs v x₁ = c * (x₂ - x₁) := by
    intro x₁ hx₁ x₂ hx₂
    suffices h0 : |(fs v x₂ - fs v x₁) - c * (x₂ - x₁)| = 0 by linarith [abs_eq_zero.1 h0]
    refine le_antisymm ?_ (abs_nonneg _)
    by_contra hgt
    push_neg at hgt
    set ε := |(fs v x₂ - fs v x₁) - c * (x₂ - x₁)| / 2
    have hε_pos : 0 < ε := by positivity
    obtain ⟨δ, hδ_pos, hδ_sub, hδ_est⟩ := hdiff (ε / (2 * D)) (div_pos hε_pos (by positivity))
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one M.hγ0.le M.hγ1
    rw [Metric.tendsto_atTop] at hpow
    obtain ⟨N, hN⟩ := hpow (δ / D) (div_pos hδ_pos hD_pos)
    obtain ⟨n, hn_eq, hn_ge⟩ := hv_inf.exists_gt N
    have hγn : M.γ ^ n * D < δ := by
      have h1 := hN n hn_ge.le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg M.hγ0.le n)] at h1
      calc M.γ ^ n * D < (δ / D) * D := mul_lt_mul_of_pos_right h1 hD_pos
        _ = δ := div_mul_cancel₀ δ hD_pos.ne'
    let π := trajTake n η
    have hπ_len : π.length = n := trajTake_length n η
    have hπ_path : IsPathIn M.Efeas u0 v π := by
      have hp := trajTake_isPathIn n (fun t => (hη_in.1 t).1) hη_in.2.2
      rwa [hη_in.2.1, hn_eq] at hp
    let yn := M.ret R (trajTail n η)
    have hyn_mem : yn ∈ M.Ks R v := by
      refine ⟨trajTail n η, ?_, rfl⟩
      have ht := M.trajTail_mem_XiFrom (M.XiIn_subset_XiFrom hη_in) n
      rwa [hn_eq] at ht
    have hy_split : y = M.pathMap R π yn := by
      rw [← hη_ret]
      exact M.ret_split R n η
    let z₁ := M.pathMap R π x₁
    let z₂ := M.pathMap R π x₂
    have hz₁_dist : |z₁ - y| < δ := by
      rw [hy_split]
      simp only [z₁, pathMap, hπ_len]
      have hsub : (M.pathRet R π + M.γ ^ n * x₁) - (M.pathRet R π + M.γ ^ n * yn) =
          M.γ ^ n * (x₁ - yn) := by ring
      rw [hsub, abs_mul, abs_of_nonneg (pow_nonneg M.hγ0.le n)]
      exact (mul_le_mul_of_nonneg_left (hdiam x₁ hx₁ yn hyn_mem) (pow_nonneg M.hγ0.le n)).trans_lt hγn
    have hz₂_dist : |z₂ - y| < δ := by
      rw [hy_split]
      simp only [z₂, pathMap, hπ_len]
      have hsub : (M.pathRet R π + M.γ ^ n * x₂) - (M.pathRet R π + M.γ ^ n * yn) =
          M.γ ^ n * (x₂ - yn) := by ring
      rw [hsub, abs_mul, abs_of_nonneg (pow_nonneg M.hγ0.le n)]
      exact (mul_le_mul_of_nonneg_left (hdiam x₂ hx₂ yn hyn_mem) (pow_nonneg M.hγ0.le n)).trans_lt hγn
    have hz₁_Ioo : z₁ ∈ Set.Ioo (y - δ) (y + δ) := by
      rw [abs_lt] at hz₁_dist; exact ⟨by linarith, by linarith⟩
    have hz₂_Ioo : z₂ ∈ Set.Ioo (y - δ) (y + δ) := by
      rw [abs_lt] at hz₂_dist; exact ⟨by linarith, by linarith⟩
    have hest₁ := hδ_est z₁ hz₁_Ioo
    have hest₂ := hδ_est z₂ hz₂_Ioo
    have hconj₁ := M.bellmanConjugacy_path hbc hπ_path x₁ hx₁
    have hconj₂ := M.bellmanConjugacy_path hbc hπ_path x₂ hx₂
    have hfz_diff : fs u0 z₂ - fs u0 z₁ = M.γ ^ n * (fs v x₂ - fs v x₁) := by
      change fs u0 (M.pathMap R π x₂) - fs u0 (M.pathMap R π x₁) = _
      rw [hconj₂, hconj₁]
      simp only [pathMap, hπ_len]
      ring
    have hz_diff : z₂ - z₁ = M.γ ^ n * (x₂ - x₁) := by
      simp only [z₁, z₂, pathMap, hπ_len]; ring
    have hcomb : |(fs u0 z₂ - fs u0 z₁) - c * (z₂ - z₁)| ≤
        (ε / (2 * D)) * (|z₂ - y| + |z₁ - y|) := by
      have hrew : (fs u0 z₂ - fs u0 z₁) - c * (z₂ - z₁) =
          (fs u0 z₂ - fs u0 y - c * (z₂ - y)) - (fs u0 z₁ - fs u0 y - c * (z₁ - y)) := by ring
      rw [hrew]
      calc |(fs u0 z₂ - fs u0 y - c * (z₂ - y)) - (fs u0 z₁ - fs u0 y - c * (z₁ - y))|
          ≤ |fs u0 z₂ - fs u0 y - c * (z₂ - y)| + |fs u0 z₁ - fs u0 y - c * (z₁ - y)| :=
            abs_sub _ _
        _ ≤ (ε / (2 * D)) * |z₂ - y| + (ε / (2 * D)) * |z₁ - y| := add_le_add hest₂ hest₁
        _ = (ε / (2 * D)) * (|z₂ - y| + |z₁ - y|) := by ring
    have hz₁_le : |z₁ - y| ≤ M.γ ^ n * D := by
      rw [hy_split]; simp only [z₁, pathMap, hπ_len]
      have hsub : (M.pathRet R π + M.γ ^ n * x₁) - (M.pathRet R π + M.γ ^ n * yn) =
          M.γ ^ n * (x₁ - yn) := by ring
      rw [hsub, abs_mul, abs_of_nonneg (pow_nonneg M.hγ0.le n)]
      exact mul_le_mul_of_nonneg_left (hdiam x₁ hx₁ yn hyn_mem) (pow_nonneg M.hγ0.le n)
    have hz₂_le : |z₂ - y| ≤ M.γ ^ n * D := by
      rw [hy_split]; simp only [z₂, pathMap, hπ_len]
      have hsub : (M.pathRet R π + M.γ ^ n * x₂) - (M.pathRet R π + M.γ ^ n * yn) =
          M.γ ^ n * (x₂ - yn) := by ring
      rw [hsub, abs_mul, abs_of_nonneg (pow_nonneg M.hγ0.le n)]
      exact mul_le_mul_of_nonneg_left (hdiam x₂ hx₂ yn hyn_mem) (pow_nonneg M.hγ0.le n)
    have hrhs : (ε / (2 * D)) * (|z₂ - y| + |z₁ - y|) ≤ M.γ ^ n * ε := by
      have h1 : |z₂ - y| + |z₁ - y| ≤ 2 * (M.γ ^ n * D) := by linarith
      calc (ε / (2 * D)) * (|z₂ - y| + |z₁ - y|)
          ≤ (ε / (2 * D)) * (2 * (M.γ ^ n * D)) :=
            mul_le_mul_of_nonneg_left h1 (div_nonneg hε_pos.le (by positivity))
        _ = M.γ ^ n * ε := by field_simp [hD_pos.ne']
    rw [hfz_diff, hz_diff] at hcomb
    have hfac : M.γ ^ n * (fs v x₂ - fs v x₁) - c * (M.γ ^ n * (x₂ - x₁)) =
        M.γ ^ n * ((fs v x₂ - fs v x₁) - c * (x₂ - x₁)) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (pow_nonneg M.hγ0.le n)] at hcomb
    have hfinal := le_of_mul_le_mul_left (hcomb.trans hrhs) (pow_pos M.hγ0 n)
    dsimp only [ε] at hfinal
    linarith [hgt]
  -- Step 4a: Positivity of c via strong connectivity v → u0
  have hc_pos : 0 < c := by
    obtain ⟨ρ, hρ⟩ := hC.2.2.1 v hv_C u0 hu0
    have ha_mem : M.pathMap R ρ a ∈ M.Ks R v := by
      obtain ⟨ηa, hηa, ha_eq⟩ := hIcc_Ks (Set.left_mem_Icc.2 hab.le)
      exact ⟨trajAppend ρ ηa, M.trajAppend_mem_XiFrom (hρ.mono M.Efeas_subset_E) hηa,
        by rw [M.ret_append, ha_eq]⟩
    have hb_mem : M.pathMap R ρ b ∈ M.Ks R v := by
      obtain ⟨ηb, hηb, hb_eq⟩ := hIcc_Ks (Set.right_mem_Icc.2 hab.le)
      exact ⟨trajAppend ρ ηb, M.trajAppend_mem_XiFrom (hρ.mono M.Efeas_subset_E) hηb,
        by rw [M.ret_append, hb_eq]⟩
    have hlt_ab : M.pathMap R ρ a < M.pathMap R ρ b := by
      simp only [pathMap]
      have hpos := pow_pos M.hγ0 ρ.length
      nlinarith
    have hlt_fs := M.bellmanConjugacy_strictMono_state hbc hv_feas ha_mem hb_mem hlt_ab
    have hlin := haff_v _ ha_mem _ hb_mem
    have hpos_diff : 0 < M.pathMap R ρ b - M.pathMap R ρ a := sub_pos.2 hlt_ab
    have hmul_pos : 0 < c * (M.pathMap R ρ b - M.pathMap R ρ a) := by linarith
    exact pos_of_mul_pos_left hmul_pos hpos_diff.le
  -- Step 4b: Propagate affinity to all s ∈ ReachFrom C
  let Φ : S → ℝ := fun s => c * M.ret R (M.defaultTraj s) - M.ret R' (M.defaultTraj s)
  have haff_reach : ∀ s ∈ M.ReachFrom C, ∀ x₁ ∈ M.Ks R s, ∀ x₂ ∈ M.Ks R s,
      fs s x₂ - fs s x₁ = c * (x₂ - x₁) := by
    intro s hs x₁ hx₁ x₂ hx₂
    rcases hs with ⟨_, u, hu, hreach_us⟩
    obtain ⟨σ, hσ⟩ := (hC.2.2.1 v hv_C u hu).trans hreach_us
    have h1_mem : M.pathMap R σ x₁ ∈ M.Ks R v := by
      rcases hx₁ with ⟨η₁, hη₁, rfl⟩
      exact ⟨trajAppend σ η₁, M.trajAppend_mem_XiFrom (hσ.mono M.Efeas_subset_E) hη₁,
        M.ret_append R σ η₁⟩
    have h2_mem : M.pathMap R σ x₂ ∈ M.Ks R v := by
      rcases hx₂ with ⟨η₂, hη₂, rfl⟩
      exact ⟨trajAppend σ η₂, M.trajAppend_mem_XiFrom (hσ.mono M.Efeas_subset_E) hη₂,
        M.ret_append R σ η₂⟩
    have hlin := haff_v _ h1_mem _ h2_mem
    rw [M.bellmanConjugacy_path hbc hσ x₁ hx₁, M.bellmanConjugacy_path hbc hσ x₂ hx₂] at hlin
    simp only [pathMap] at hlin
    have hpos := pow_pos M.hγ0 σ.length
    have hmul : M.γ ^ σ.length * (fs s x₂ - fs s x₁) = M.γ ^ σ.length * (c * (x₂ - x₁)) := by
      linarith
    exact mul_left_cancel₀ hpos.ne' hmul
  have hret_reach : ∀ s ∈ M.ReachFrom C, ∀ η ∈ M.XiFrom s,
      M.ret R' η = c * M.ret R η - Φ s := by
    intro s hs η hη
    have hs_feas : s ∈ M.Sfeas := hs.1
    have hdef_mem : M.ret R (M.defaultTraj s) ∈ M.Ks R s := ⟨M.defaultTraj s, M.defaultTraj_mem_XiFrom s, rfl⟩
    have hη_mem : M.ret R η ∈ M.Ks R s := ⟨η, hη, rfl⟩
    have hlin := haff_reach s hs _ hdef_mem _ hη_mem
    rw [M.bellmanConjugacy_state_ret_eq hbc hs_feas hη,
        M.bellmanConjugacy_state_ret_eq hbc hs_feas (M.defaultTraj_mem_XiFrom s)] at hlin
    simp only [Φ]
    linarith
  have hedge_reach : ∀ e ∈ M.Efeas, e.1 ∈ M.ReachFrom C →
      R' e = c * R e + M.γ * Φ e.2.2 - Φ e.1 := by
    intro e he hs1
    have hs2 : e.2.2 ∈ M.ReachFrom C := M.reachFrom_mem_of_edge he hs1
    let η₂ := M.defaultTraj e.2.2
    have hη₂ : η₂ ∈ M.XiFrom e.2.2 := M.defaultTraj_mem_XiFrom e.2.2
    have hcons : trajCons e η₂ ∈ M.XiFrom e.1 := M.trajCons_mem_XiFrom he.1 hη₂
    have h1 := hret_reach e.1 hs1 (trajCons e η₂) hcons
    have h2 := hret_reach e.2.2 hs2 η₂ hη₂
    rw [M.ret_cons R' e η₂, M.ret_cons R e η₂] at h1
    linarith
  -- Step 4c: Uniqueness of (c, Φ) on ReachFrom C
  refine ⟨c, Φ, hc_pos, hret_reach, hedge_reach, ?_⟩
  intro c' Φ' hpot'
  have hret' : ∀ s ∈ M.ReachFrom C, ∀ η ∈ M.XiFrom s,
      M.ret R' η = c' * M.ret R η - Φ' s := by
    intro s hs η hη
    have hreach_t : ∀ t : ℕ, (η t).1 ∈ M.ReachFrom C := by
      intro t
      induction t with
      | zero => rwa [hη.2.1]
      | succ k ih =>
          rw [← hη.2.2 k]
          exact M.reachFrom_mem_of_edge (M.XiFrom_mem_Efeas hs.1 hη k) ih
    have htel := M.ret_potential_telescope Φ' (R := R' - c' • R) hη fun t => by
      have he : η t ∈ M.Efeas := M.XiFrom_mem_Efeas hs.1 hη t
      have h1 := hpot' (η t) he (hreach_t t)
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    rw [M.ret_sub, M.ret_smul] at htel
    linarith
  have hu0_reach : u0 ∈ M.ReachFrom C := ⟨hu0_feas, u0, hu0, ReachableIn.refl M.Efeas u0⟩
  obtain ⟨ηa, hηa, ha_eq⟩ := hIcc_Ks (Set.left_mem_Icc.2 hab.le)
  obtain ⟨ηb, hηb, hb_eq⟩ := hIcc_Ks (Set.right_mem_Icc.2 hab.le)
  have hc_eq : c' = c := by
    have ha1 := hret_reach u0 hu0_reach ηa hηa
    have hb1 := hret_reach u0 hu0_reach ηb hηb
    have ha2 := hret' u0 hu0_reach ηa hηa
    have hb2 := hret' u0 hu0_reach ηb hηb
    rw [ha_eq] at ha1 ha2
    rw [hb_eq] at hb1 hb2
    have hdiff_eq : (c' - c) * (b - a) = 0 := by linarith
    have hba_ne : b - a ≠ 0 := (sub_pos.2 hab).ne'
    linarith [(mul_eq_zero.1 hdiff_eq).resolve_right hba_ne]
  refine ⟨hc_eq, fun s hs => ?_⟩
  have h1 := hret_reach s hs (M.defaultTraj s) (M.defaultTraj_mem_XiFrom s)
  have h2 := hret' s hs (M.defaultTraj s) (M.defaultTraj_mem_XiFrom s)
  rw [hc_eq] at h2
  linarith

end MDPModel

end FrontierRL.RewardRanking120

end Stage_Thm3

section Stage_Cor3a

open scoped Classical BigOperators Topology

namespace FrontierRL.RewardRanking120.MDPModel

variable {S A : Type*} [Fintype S] [Fintype A]

-- ============================================================================
-- Section 11: Corollary 3.1 (Single Interval-SCC / Downstream-Covered MDPs)
-- ============================================================================

noncomputable def gapLower (M : MDPModel S A) (R : Reward S A) (s1 s2 : S) : EReal :=
  sSup { d : EReal | ∃ x1 ∈ M.Ks R s1, ∃ x2 ∈ M.Ks R s2, x2 < x1 ∧ d = ((x2 - x1 : ℝ) : EReal) }

noncomputable def gapUpper (M : MDPModel S A) (R : Reward S A) (s1 s2 : S) : EReal :=
  sInf { d : EReal | ∃ x1 ∈ M.Ks R s1, ∃ x2 ∈ M.Ks R s2, x1 < x2 ∧ d = ((x2 - x1 : ℝ) : EReal) }

lemma gapLower_lt_iff_of_disjoint (M : MDPModel S A) (R : Reward S A) {s1 s2 : S}
    (hdisj : M.Ks R s1 ∩ M.Ks R s2 = ∅) (δ : ℝ) :
    M.gapLower R s1 s2 < (δ : EReal) ↔
      ∀ x1 ∈ M.Ks R s1, ∀ x2 ∈ M.Ks R s2, x2 < x1 → x2 - x1 < δ := by
  constructor
  · intro hlt x1 hx1 x2 hx2 h21
    have hmem : ((x2 - x1 : ℝ) : EReal) ≤ M.gapLower R s1 s2 :=
      le_sSup ⟨x1, hx1, x2, hx2, h21, rfl⟩
    exact EReal.coe_lt_coe_iff.1 (lt_of_le_of_lt hmem hlt)
  · intro hall
    let P : Set (ℝ × ℝ) := { p | p.1 ∈ M.Ks R s1 ∧ p.2 ∈ M.Ks R s2 ∧ p.2 ≤ p.1 }
    by_cases hP : P.Nonempty
    · have hP_comp : IsCompact P := by
        have heq : P = (M.Ks R s1 ×ˢ M.Ks R s2) ∩ { p : ℝ × ℝ | p.2 ≤ p.1 } := by
          ext p; simp [P, and_assoc]
        rw [heq]
        exact ((M.isCompact_Ks R s1).prod (M.isCompact_Ks R s2)).inter_right
          (isClosed_le continuous_snd continuous_fst)
      have hcont : ContinuousOn (fun p : ℝ × ℝ => p.2 - p.1) P :=
        (continuous_snd.sub continuous_fst).continuousOn
      obtain ⟨pmax, hpmax, hismax⟩ := hP_comp.exists_isMaxOn hP hcont
      have hpmax_lt : pmax.2 < pmax.1 := by
        rcases lt_or_eq_of_le hpmax.2.2 with hlt | heq
        · exact hlt
        · exfalso
          have hmem : pmax.1 ∈ M.Ks R s1 ∩ M.Ks R s2 := ⟨hpmax.1, heq ▸ hpmax.2.1⟩
          rw [hdisj] at hmem
          exact hmem
      have hsup_le : M.gapLower R s1 s2 ≤ ((pmax.2 - pmax.1 : ℝ) : EReal) := by
        refine sSup_le ?_
        rintro d ⟨x1, hx1, x2, hx2, h21, rfl⟩
        exact EReal.coe_le_coe_iff.2 (hismax (show (x1, x2) ∈ P from ⟨hx1, hx2, h21.le⟩))
      have hlt_δ : ((pmax.2 - pmax.1 : ℝ) : EReal) < (δ : EReal) :=
        EReal.coe_lt_coe_iff.2 (hall pmax.1 hpmax.1 pmax.2 hpmax.2.1 hpmax_lt)
      exact lt_of_le_of_lt hsup_le hlt_δ
    · have hemp : { d : EReal | ∃ x1 ∈ M.Ks R s1, ∃ x2 ∈ M.Ks R s2,
          x2 < x1 ∧ d = ((x2 - x1 : ℝ) : EReal) } = ∅ := by
        ext d
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨x1, hx1, x2, hx2, h21, _⟩
        exact hP ⟨(x1, x2), hx1, hx2, h21.le⟩
      rw [gapLower, hemp, sSup_empty]
      exact EReal.bot_lt_coe δ

lemma lt_gapUpper_iff_of_disjoint (M : MDPModel S A) (R : Reward S A) {s1 s2 : S}
    (hdisj : M.Ks R s1 ∩ M.Ks R s2 = ∅) (δ : ℝ) :
    (δ : EReal) < M.gapUpper R s1 s2 ↔
      ∀ x1 ∈ M.Ks R s1, ∀ x2 ∈ M.Ks R s2, x1 < x2 → δ < x2 - x1 := by
  constructor
  · intro hlt x1 hx1 x2 hx2 h12
    have hmem : M.gapUpper R s1 s2 ≤ ((x2 - x1 : ℝ) : EReal) :=
      sInf_le ⟨x1, hx1, x2, hx2, h12, rfl⟩
    exact EReal.coe_lt_coe_iff.1 (lt_of_lt_of_le hlt hmem)
  · intro hall
    let P : Set (ℝ × ℝ) := { p | p.1 ∈ M.Ks R s1 ∧ p.2 ∈ M.Ks R s2 ∧ p.1 ≤ p.2 }
    by_cases hP : P.Nonempty
    · have hP_comp : IsCompact P := by
        have heq : P = (M.Ks R s1 ×ˢ M.Ks R s2) ∩ { p : ℝ × ℝ | p.1 ≤ p.2 } := by
          ext p; simp [P, and_assoc]
        rw [heq]
        exact ((M.isCompact_Ks R s1).prod (M.isCompact_Ks R s2)).inter_right
          (isClosed_le continuous_fst continuous_snd)
      have hcont : ContinuousOn (fun p : ℝ × ℝ => p.2 - p.1) P :=
        (continuous_snd.sub continuous_fst).continuousOn
      obtain ⟨pmin, hpmin, hismin⟩ := hP_comp.exists_isMinOn hP hcont
      have hpmin_lt : pmin.1 < pmin.2 := by
        rcases lt_or_eq_of_le hpmin.2.2 with hlt | heq
        · exact hlt
        · exfalso
          have hmem : pmin.1 ∈ M.Ks R s1 ∩ M.Ks R s2 := ⟨hpmin.1, heq ▸ hpmin.2.1⟩
          rw [hdisj] at hmem
          exact hmem
      have hle_inf : ((pmin.2 - pmin.1 : ℝ) : EReal) ≤ M.gapUpper R s1 s2 := by
        refine le_sInf ?_
        rintro d ⟨x1, hx1, x2, hx2, h12, rfl⟩
        exact EReal.coe_le_coe_iff.2 (hismin (show (x1, x2) ∈ P from ⟨hx1, hx2, h12.le⟩))
      have hlt_δ : (δ : EReal) < ((pmin.2 - pmin.1 : ℝ) : EReal) :=
        EReal.coe_lt_coe_iff.2 (hall pmin.1 hpmin.1 pmin.2 hpmin.2.1 hpmin_lt)
      exact lt_of_lt_of_le hlt_δ hle_inf
    · have hemp : { d : EReal | ∃ x1 ∈ M.Ks R s1, ∃ x2 ∈ M.Ks R s2,
          x1 < x2 ∧ d = ((x2 - x1 : ℝ) : EReal) } = ∅ := by
        ext d
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨x1, hx1, x2, hx2, h12, _⟩
        exact hP ⟨(x1, x2), hx1, hx2, h12.le⟩
      rw [gapUpper, hemp, sInf_empty]
      exact EReal.coe_lt_top δ

theorem corollary31_single_interval_scc (M : MDPModel S A) {R R' : Reward S A}
    {C : Set S} (hInt : M.IsIntervalSCC R C) (hcov : M.Sfeas ⊆ M.ReachFrom C) :
    M.OrdEquiv R R' ↔
      ∃ (c : ℝ) (Φ : S → ℝ), 0 < c ∧
        (∀ e ∈ M.Efeas, R' e = c * R e + M.γ * Φ e.2.2 - Φ e.1) ∧
        ∀ s1 ∈ M.S0, ∀ s2 ∈ M.S0,
          ((M.Ks R s1 ∩ M.Ks R s2).Nonempty → Φ s1 = Φ s2) ∧
          (M.Ks R s1 ∩ M.Ks R s2 = ∅ →
            M.gapLower R s1 s2 < (((Φ s2 - Φ s1) / c : ℝ) : EReal) ∧
            (((Φ s2 - Φ s1) / c : ℝ) : EReal) < M.gapUpper R s1 s2) := by
  constructor
  · intro hord
    obtain ⟨c, Φ, hc, hret, hedge, _⟩ := M.theorem3_downstream_interval_rigidity hInt hord
    refine ⟨c, Φ, hc, fun e he => hedge e he (hcov he.2), ?_⟩
    intro s1 hs1 s2 hs2
    have hiff_xy : ∀ x1 ∈ M.Ks R s1, ∀ x2 ∈ M.Ks R s2,
        x1 ≤ x2 ↔ c * x1 - Φ s1 ≤ c * x2 - Φ s2 := by
      rintro _ ⟨η1, hη1, rfl⟩ _ ⟨η2, hη2, rfl⟩
      have h1 := hret s1 (hcov (M.S0_subset_Sfeas hs1)) η1 hη1
      have h2 := hret s2 (hcov (M.S0_subset_Sfeas hs2)) η2 hη2
      rw [← h1, ← h2]
      exact hord η1 (Set.mem_biUnion hs1 hη1) η2 (Set.mem_biUnion hs2 hη2)
    constructor
    · rintro ⟨x, hx1, hx2⟩
      have hle1 : c * x - Φ s1 ≤ c * x - Φ s2 := (hiff_xy x hx1 x hx2).1 le_rfl
      have hle2 : c * x - Φ s2 ≤ c * x - Φ s1 := by
        have := (hord (hx2.choose) (Set.mem_biUnion hs2 hx2.choose_spec.1)
          (hx1.choose) (Set.mem_biUnion hs1 hx1.choose_spec.1)).1
          (by rw [hx2.choose_spec.2, hx1.choose_spec.2])
        rw [hret s2 (hcov (M.S0_subset_Sfeas hs2)) _ hx2.choose_spec.1,
            hret s1 (hcov (M.S0_subset_Sfeas hs1)) _ hx1.choose_spec.1,
            hx2.choose_spec.2, hx1.choose_spec.2] at this
        exact this
      linarith
    · intro hdisj
      rw [M.gapLower_lt_iff_of_disjoint R hdisj, M.lt_gapUpper_iff_of_disjoint R hdisj]
      refine ⟨fun x1 hx1 x2 hx2 h21 => ?_, fun x1 hx1 x2 hx2 h12 => ?_⟩
      · have hnotle : ¬ c * x1 - Φ s1 ≤ c * x2 - Φ s2 :=
          fun h => (not_le_of_gt h21) ((hiff_xy x1 hx1 x2 hx2).2 h)
        rw [lt_div_iff₀ hc]
        linarith
      · have hlt : c * x1 - Φ s1 < c * x2 - Φ s2 := by
          rcases lt_or_eq_of_le ((hiff_xy x1 hx1 x2 hx2).1 h12.le) with hlt | heq
          · exact hlt
          · exfalso
            have hle2 : x2 ≤ x1 := by
              have := (hord (hx2.choose) (Set.mem_biUnion hs2 hx2.choose_spec.1)
                (hx1.choose) (Set.mem_biUnion hs1 hx1.choose_spec.1)).2
                (by
                  rw [hret s2 (hcov (M.S0_subset_Sfeas hs2)) _ hx2.choose_spec.1,
                      hret s1 (hcov (M.S0_subset_Sfeas hs1)) _ hx1.choose_spec.1,
                      hx2.choose_spec.2, hx1.choose_spec.2]
                  linarith)
              rwa [hx2.choose_spec.2, hx1.choose_spec.2] at this
            linarith
        rw [div_lt_iff₀ hc]
        linarith
  · rintro ⟨c, Φ, hc, hedge, hgap⟩
    have hret_s : ∀ s0 ∈ M.S0, ∀ η ∈ M.XiFrom s0, M.ret R' η = c * M.ret R η - Φ s0 := by
      intro s0 hs0 η hη
      have htel := M.ret_potential_telescope Φ (R := R' - c • R) hη fun t => by
        have he := M.XiFrom_mem_Efeas (M.S0_subset_Sfeas hs0) hη t
        have h1 := hedge (η t) he
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      rw [M.ret_sub, M.ret_smul] at htel
      linarith
    intro ξ hξ ζ hζ
    rcases Set.mem_iUnion₂.1 hξ with ⟨s1, hs1, hξ1⟩
    rcases Set.mem_iUnion₂.1 hζ with ⟨s2, hs2, hζ2⟩
    rw [hret_s s1 hs1 ξ hξ1, hret_s s2 hs2 ζ hζ2]
    by_cases hinter : (M.Ks R s1 ∩ M.Ks R s2).Nonempty
    · have hΦeq : Φ s1 = Φ s2 := (hgap s1 hs1 s2 hs2).1 hinter
      rw [hΦeq]
      constructor <;> intro h <;> nlinarith
    · have hdisj : M.Ks R s1 ∩ M.Ks R s2 = ∅ := Set.not_nonempty_iff_eq_empty.1 hinter
      have ⟨hlo, hhi⟩ := (hgap s1 hs1 s2 hs2).2 hdisj
      rw [M.gapLower_lt_iff_of_disjoint R hdisj] at hlo
      rw [M.lt_gapUpper_iff_of_disjoint R hdisj] at hhi
      have hx1 : M.ret R ξ ∈ M.Ks R s1 := ⟨ξ, hξ1, rfl⟩
      have hx2 : M.ret R ζ ∈ M.Ks R s2 := ⟨ζ, hζ2, rfl⟩
      have hne : M.ret R ξ ≠ M.ret R ζ := fun heq =>
        hinter ⟨M.ret R ξ, hx1, heq ▸ hx2⟩
      constructor
      · intro hle
        have hlt : M.ret R ξ < M.ret R ζ := lt_of_le_of_ne hle hne
        have h1 := (div_lt_iff₀ hc).1 (hhi _ hx1 _ hx2 hlt)
        linarith
      · intro hle'
        by_contra hnotle
        push_neg at hnotle
        have h1 := (lt_div_iff₀ hc).1 (hlo _ hx1 _ hx2 hnotle)
        linarith

def OverlapRel (M : MDPModel S A) (R : Reward S A) (s1 s2 : S) : Prop :=
  s1 ∈ M.S0 ∧ s2 ∈ M.S0 ∧ (M.Ks R s1 ∩ M.Ks R s2).Nonempty

theorem corollary31_overlap_connected_rigid (M : MDPModel S A) {R : Reward S A}
    {C : Set S} (hInt : M.IsIntervalSCC R C) (hcov : M.Sfeas ⊆ M.ReachFrom C)
    (hconn : ∀ s1 ∈ M.S0, ∀ s2 ∈ M.S0, Relation.ReflTransGen (M.OverlapRel R) s1 s2) :
    M.CardinallyRigid R := by
  ext R'
  constructor
  · intro hord
    obtain ⟨c, Φ, hc, hedge, hgap⟩ := (M.corollary31_single_interval_scc hInt hcov).1 hord
    rcases M.hS0 with ⟨s0, hs0⟩
    have hΦ_const : ∀ s ∈ M.S0, Φ s = Φ s0 := by
      intro s hs
      have hrel := hconn s hs s0 hs0
      induction hrel with
      | refl => rfl
      | tail _ hstep ih =>
          rw [ih hstep.1, (hgap _ hstep.1 _ hstep.2.1).1 hstep.2.2]
    refine ⟨c, hc, R' - c • R, ?_, by ext e; simp⟩
    rw [M.V0_eq_potentialShift]
    refine ⟨Φ, Φ s0, hΦ_const, fun e he => ?_⟩
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hedge e he]
  · exact fun h => M.cardinalOrbit_subset_equivClass R h

-- ============================================================================
-- Section 12: Counterexample 1 (Non-constant Φ on S0 on Complete 2-State Graph)
-- ============================================================================

def completeGraphMDP (S A : Type*) [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) : MDPModel S A where
  hA := ‹Nonempty A›
  S0 := Set.univ
  hS0 := Set.univ_nonempty
  E := Set.univ
  hTot := fun s a => ⟨s, trivial⟩
  γ := γ
  hγ0 := hγ0
  hγ1 := hγ1

theorem counterexample1_complete_graph_nonconst_potential {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    let M := completeGraphMDP Bool Bool γ hγ0 hγ1
    ∃ R R' : Reward Bool Bool, M.OrdEquiv R R' ∧ R' ∉ M.CardinalOrbit R := by
  intro M
  let P : ℝ := 1 / (1 - γ) + 1
  let Ψ : Bool → ℝ := fun b => if b then -P else 0
  let R : Reward Bool Bool := fun e => (if e.2.1 then (1 : ℝ) else 0) + γ * Ψ e.2.2 - Ψ e.1
  let Φ : Bool → ℝ := fun b => if b then (1 / 2 : ℝ) else 0
  let R' : Reward Bool Bool := fun e => R e + γ * Φ e.2.2 - Φ e.1
  have hret_base : ∀ (s : Bool) (η : ℕ → Edge Bool Bool), η ∈ M.XiFrom s →
      M.ret R η = (∑' t : ℕ, γ ^ t * (if (η t).2.1 then (1 : ℝ) else 0)) - Ψ s := by
    intro s η hη
    let R0 : Reward Bool Bool := fun e => if e.2.1 then (1 : ℝ) else 0
    have htel := M.ret_potential_telescope Ψ (R := R - R0) hη fun t => by
      simp only [Pi.sub_apply, R, R0, M, completeGraphMDP]
      ring
    rw [M.ret_sub] at htel
    have hR0 : M.ret R0 η = ∑' t : ℕ, γ ^ t * (if (η t).2.1 then (1 : ℝ) else 0) := rfl
    linarith
  have hbase_bd : ∀ η : ℕ → Edge Bool Bool,
      0 ≤ (∑' t : ℕ, γ ^ t * (if (η t).2.1 then (1 : ℝ) else 0)) ∧
      (∑' t : ℕ, γ ^ t * (if (η t).2.1 then (1 : ℝ) else 0)) ≤ 1 / (1 - γ) := by
    intro η
    have hgeom : Summable (fun t : ℕ => γ ^ t) := summable_geometric_of_lt_one hγ0.le hγ1
    have hsum : Summable (fun t : ℕ => γ ^ t * (if (η t).2.1 then (1 : ℝ) else 0)) := by
      refine Summable.of_nonneg_of_le (fun t => by split_ifs <;> positivity)
        (fun t => by split_ifs <;> simp [pow_nonneg hγ0.le]) hgeom
    refine ⟨tsum_nonneg fun t => by split_ifs <;> positivity, ?_⟩
    calc (∑' t : ℕ, γ ^ t * (if (η t).2.1 then (1 : ℝ) else 0))
        ≤ ∑' t : ℕ, γ ^ t := Summable.tsum_le_tsum
          (fun t => by split_ifs <;> simp [pow_nonneg hγ0.le]) hsum hgeom
      _ = (1 - γ)⁻¹ := tsum_geometric_of_lt_one hγ0.le hγ1
      _ = 1 / (1 - γ) := by ring
  have hret_R' : ∀ (s : Bool) (η : ℕ → Edge Bool Bool), η ∈ M.XiFrom s →
      M.ret R' η = M.ret R η - Φ s := by
    intro s η hη
    have htel := M.ret_potential_telescope Φ (R := R' - R) hη fun t => by
      simp only [Pi.sub_apply, R', M, completeGraphMDP]
      ring
    rw [M.ret_sub] at htel
    linarith
  refine ⟨R, R', ?_, ?_⟩
  · intro ξ hξ ζ hζ
    rcases Set.mem_iUnion₂.1 hξ with ⟨s1, _, hξ1⟩
    rcases Set.mem_iUnion₂.1 hζ with ⟨s2, _, hζ2⟩
    rw [hret_R' s1 ξ hξ1, hret_R' s2 ζ hζ2]
    have h1 := hret_base s1 ξ hξ1
    have h2 := hret_base s2 ζ hζ2
    have hb1 := hbase_bd ξ
    have hb2 := hbase_bd ζ
    cases s1 <;> cases s2
    · simp only [Φ]
      constructor <;> intro h <;> linarith
    · simp only [Ψ, Φ, P, Bool.false_eq_true, ↓reduceIte, sub_zero, sub_neg_eq_add] at h1 h2 ⊢
      constructor <;> intro _ <;> linarith
    · simp only [Ψ, Φ, P, Bool.false_eq_true, ↓reduceIte, sub_zero, sub_neg_eq_add] at h1 h2 ⊢
      constructor <;> intro h <;> linarith
    · simp only [Φ]
      constructor <;> intro h <;> linarith
  · rintro ⟨c, hc, ΔR, hΔR, hEq⟩
    rw [M.V0_eq_potentialShift] at hΔR
    rcases hΔR with ⟨Φ0, k, hk, hpot⟩
    have hfeas_all : ∀ e : Edge Bool Bool, e ∈ M.Efeas := fun e =>
      ⟨trivial, ⟨e.1, trivial, ReachableIn.refl _ _⟩⟩
    have hret_eq : ∀ ξ ∈ M.Xi, M.ret R' ξ = c * M.ret R ξ - k := by
      intro ξ hξ
      rcases Set.mem_iUnion₂.1 hξ with ⟨s0, hs0, hξ0⟩
      have htel := M.ret_potential_telescope Φ0 hξ0 fun t => hpot (ξ t) (hfeas_all _)
      rw [hk s0 hs0] at htel
      have hsub : M.ret R' ξ = c * M.ret R ξ + M.ret ΔR ξ := by
        rw [hEq, M.ret_add, M.ret_smul]
      linarith
    -- Evaluate on three constant trajectories
    let ξ0 : ℕ → Edge Bool Bool := fun _ => (false, false, false)
    let ξ1 : ℕ → Edge Bool Bool := fun _ => (false, true, false)
    let ξ2 : ℕ → Edge Bool Bool := fun _ => (true, false, true)
    have hξ0 : ξ0 ∈ M.Xi := Set.mem_biUnion (Set.mem_univ false) ⟨fun _ => trivial, rfl, fun _ => rfl⟩
    have hξ1 : ξ1 ∈ M.Xi := Set.mem_biUnion (Set.mem_univ false) ⟨fun _ => trivial, rfl, fun _ => rfl⟩
    have hξ2 : ξ2 ∈ M.Xi := Set.mem_biUnion (Set.mem_univ true) ⟨fun _ => trivial, rfl, fun _ => rfl⟩
    have hr0 : M.ret R ξ0 = 0 := by rw [M.ret_const_edge]; simp [R, Ψ]
    have hr'0 : M.ret R' ξ0 = 0 := by rw [M.ret_const_edge]; simp [R', R, Ψ, Φ]
    have hr1 : M.ret R ξ1 = 1 / (1 - γ) := by rw [M.ret_const_edge]; simp [R, Ψ, M, completeGraphMDP]
    have hr'1 : M.ret R' ξ1 = 1 / (1 - γ) := by rw [M.ret_const_edge]; simp [R', R, Ψ, Φ, M, completeGraphMDP]
    have hr2 : M.ret R ξ2 = P := by
      rw [hret_base true ξ2 ⟨fun _ => trivial, rfl, fun _ => rfl⟩]
      simp [ξ2, Ψ]
    have hr'2 : M.ret R' ξ2 = P - 1 / 2 := by
      rw [hret_R' true ξ2 ⟨fun _ => trivial, rfl, fun _ => rfl⟩, hr2]
      simp [Φ]
    have eq0 := hret_eq ξ0 hξ0; rw [hr0, hr'0] at eq0
    have eq1 := hret_eq ξ1 hξ1; rw [hr1, hr'1] at eq1
    have eq2 := hret_eq ξ2 hξ2; rw [hr2, hr'2] at eq2
    have hk0 : k = 0 := by linarith
    have h1mg : 0 < 1 - γ := sub_pos.2 hγ1
    have hc1 : c = 1 := by
      rw [hk0, sub_zero] at eq1
      have hpos : (0 : ℝ) < 1 / (1 - γ) := div_pos one_pos h1mg
      have : (c - 1) * (1 / (1 - γ)) = 0 := by linarith
      linarith [(mul_eq_zero.1 this).resolve_right hpos.ne']
    rw [hc1, hk0] at eq2
    linarith

-- ============================================================================
-- Section 13: Corollary 3.2 (DAG of Transient States Feeding Terminal SCCs)
-- ============================================================================

def pathEnd : S → List (Edge S A) → S
  | s, [] => s
  | _, e :: rest => pathEnd e.2.2 rest

omit [Fintype S] [Fintype A] in
lemma pathEnd_of_isPathIn {E' : Set (Edge S A)} {s s' : S} {π : List (Edge S A)}
    (h : IsPathIn E' s s' π) : pathEnd s π = s' := by
  induction π generalizing s with
  | nil => exact h
  | cons e rest ih => exact ih h.2.2

def IsTerminalSCC (M : MDPModel S A) (C : Set S) : Prop :=
  M.IsSCC C ∧ ∀ e ∈ M.Efeas, e.1 ∈ C → e.2.2 ∈ C

def IsConstReturnSCC (M : MDPModel S A) (R : Reward S A) (C : Set S) : Prop :=
  M.IsTerminalSCC C ∧ ∀ v ∈ C, (M.KC R C v).Subsingleton

def TermStates (M : MDPModel S A) : Set S :=
  { s | ∃ C, M.IsTerminalSCC C ∧ s ∈ C }

def EntryPaths (M : MDPModel S A) : Set (S × List (Edge S A)) :=
  { p | p.1 ∈ M.S0 ∧ pathEnd p.1 p.2 ∈ M.TermStates ∧
      IsPathIn M.Efeas p.1 (pathEnd p.1 p.2) p.2 ∧
      ∀ e ∈ p.2, e.1 ∉ M.TermStates }

lemma terminalSCC_XiIn_eq_XiFrom (M : MDPModel S A) {C : Set S} (hT : M.IsTerminalSCC C)
    {v : S} (hv : v ∈ C) : M.XiIn C v = M.XiFrom v := by
  ext η
  constructor
  · exact fun h => M.XiIn_subset_XiFrom h
  · intro hη
    have hv_feas : v ∈ M.Sfeas := hT.1.1 hv
    have hmemC : ∀ t : ℕ, (η t).1 ∈ C := by
      intro t
      induction t with
      | zero => rwa [hη.2.1]
      | succ k ih =>
          rw [← hη.2.2 k]
          exact hT.2 (η k) (M.XiFrom_mem_Efeas hv_feas hη k) ih
    refine ⟨fun t => ⟨M.XiFrom_mem_Efeas hv_feas hη t, hmemC t, ?_⟩, hη.2.1, hη.2.2⟩
    exact hT.2 (η t) (M.XiFrom_mem_Efeas hv_feas hη t) (hmemC t)

lemma terminalSCC_KC_eq_Ks (M : MDPModel S A) (R : Reward S A) {C : Set S}
    (hT : M.IsTerminalSCC C) {v : S} (hv : v ∈ C) : M.KC R C v = M.Ks R v := by
  rw [KC, Ks, M.terminalSCC_XiIn_eq_XiFrom hT hv]

lemma terminalSCC_reachFrom_eq (M : MDPModel S A) {C : Set S} (hT : M.IsTerminalSCC C) :
    M.ReachFrom C = C := by
  ext s
  constructor
  · rintro ⟨_, u, hu, π, hπ⟩
    have hwalk : ∀ {a b : S} {l : List (Edge S A)},
        a ∈ C → IsPathIn M.Efeas a b l → b ∈ C := by
      intro a b l
      induction l generalizing a with
      | nil => intro ha hp; exact hp ▸ ha
      | cons e rest ih =>
          rintro ha ⟨he, hsrc, hrest⟩
          exact ih (hT.2 e he (hsrc.symm ▸ ha)) hrest
    exact hwalk hu hπ
  · intro hs
    exact ⟨hT.1.1 hs, s, hs, ReachableIn.refl M.Efeas s⟩

lemma terminalSCC_unique (M : MDPModel S A) {C₁ C₂ : Set S}
    (h1 : M.IsTerminalSCC C₁) (h2 : M.IsTerminalSCC C₂) {v : S} (hv1 : v ∈ C₁) (hv2 : v ∈ C₂) :
    C₁ = C₂ := by
  ext w
  constructor
  · intro hw
    have hreach : ReachableIn M.Efeas v w := h1.1.2.2.1 v hv1 w hw
    have hreach' : ReachableIn M.Efeas w v := h1.1.2.2.1 w hw v hv1
    exact h2.1.2.2.2 v hv2 w (h1.1.1 hw) hreach hreach'
  · intro hw
    have hreach : ReachableIn M.Efeas v w := h2.1.2.2.1 v hv2 w hw
    have hreach' : ReachableIn M.Efeas w v := h2.1.2.2.1 w hw v hv2
    exact h1.1.2.2.2 v hv1 w (h2.1.1 hw) hreach hreach'

-- Helper: any path of length > card S contains a nonempty cycle starting at one of its edges' sources
omit [Fintype A] in
lemma exists_cycle_of_length_gt_card {E' : Set (Edge S A)} :
    ∀ {s s' : S} {π : List (Edge S A)},
      IsPathIn E' s s' π → Fintype.card S < π.length →
      ∃ e ∈ π, ∃ cyc : List (Edge S A), 1 ≤ cyc.length ∧ IsPathIn E' e.1 e.1 cyc := by
  intro s s' π hπ hlen
  let v : Fin π.length → S := fun i => (π[i.1]).1
  have hnotinj : ¬ Function.Injective v := fun hinj =>
    not_le_of_gt hlen (by simpa using Fintype.card_le_of_injective v hinj)
  rw [Function.Injective] at hnotinj
  push_neg at hnotinj
  rcases hnotinj with ⟨i, j, hvij, hij⟩
  have hsub : ∀ {a b : S} {l : List (Edge S A)},
      IsPathIn E' a b l → ∀ (p q : ℕ) (hpq : p < q) (hq : q < l.length),
      (l[p]'(lt_trans hpq hq)).1 = (l[q]'hq).1 →
      ∃ e ∈ l, ∃ cyc : List (Edge S A), 1 ≤ cyc.length ∧ IsPathIn E' e.1 e.1 cyc := by
    intro a b l hl p q hpq hq heq
    -- Extract slice l[p..q-1]
    have hslice : ∀ {u w : S} {m : List (Edge S A)}, IsPathIn E' u w m →
        ∀ (k : ℕ) (hk : k < m.length),
          IsPathIn E' u (m[k]).1 (m.take k) ∧ IsPathIn E' (m[k]).1 w (m.drop k) := by
      intro u w m
      induction m generalizing u with
      | nil => intro _ _ hk; simp at hk
      | cons e rest ih =>
          rintro ⟨he, hsrc, hrest⟩ k hk
          cases k with
          | zero =>
              simp [IsPathIn, hsrc, he, hrest]
          | succ k' =>
              simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
              have ⟨h1, h2⟩ := ih hrest k' hk
              exact ⟨⟨he, hsrc, h1⟩, h2⟩
    have h1 := (hslice hl q hq).1
    have hlt_take : p < (l.take q).length := by rw [List.length_take]; omega
    have h2 := (hslice h1 p hlt_take).2
    have hp_eq : ((l.take q)[p]).1 = (l[p]).1 := by simp [List.getElem_take]
    rw [hp_eq, heq] at h2
    refine ⟨l[q], List.getElem_mem hq, (l.take q).drop p, ?_, h2⟩
    rw [List.length_drop, List.length_take]
    omega
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · exact hsub hπ i.1 j.1 hlt j.2 hvij
  · exact hsub hπ j.1 i.1 hgt i.2 hvij.symm

lemma entryPaths_finite_of_no_nonterm_cycles (M : MDPModel S A)
    (hacyc : ∀ s ∈ M.Sfeas, s ∉ M.TermStates →
      ∀ cyc : List (Edge S A), 1 ≤ cyc.length → ¬ IsPathIn M.Efeas s s cyc) :
    M.EntryPaths.Finite := by
  have hsub : M.EntryPaths ⊆
      { p : S × List (Edge S A) | p.2.length ≤ Fintype.card S } := by
    intro p hp
    change p.2.length ≤ Fintype.card S
    by_contra hgt
    rw [not_le] at hgt
    obtain ⟨e, he_mem, cyc, hlen, hcyc⟩ := exists_cycle_of_length_gt_card hp.2.2.1 hgt
    have he_feas : e.1 ∈ M.Sfeas := by
      have hmem_e : ∀ {a b : S} {l : List (Edge S A)},
          IsPathIn M.Efeas a b l → ∀ e' ∈ l, e' ∈ M.Efeas := by
        intro a b l hl
        induction l generalizing a with
        | nil => intro e' he'; simp at he'
        | cons x rest ih =>
            rintro e' he'
            rcases List.mem_cons.1 he' with rfl | hrest'
            · exact hl.1
            · exact ih hl.2.2 e' hrest'
      exact (hmem_e hp.2.2.1 e he_mem).2
    exact hacyc e.1 he_feas (hp.2.2.2 e he_mem) cyc hlen hcyc
  refine Set.Finite.subset ?_ hsub
  have hlen_fin : ∀ n : ℕ, { l : List (Edge S A) | l.length = n }.Finite := by
    intro n
    have heq : { l : List (Edge S A) | l.length = n } =
        Set.range (fun f : Fin n → Edge S A => List.ofFn f) := by
      ext l
      simp only [Set.mem_setOf_eq, Set.mem_range]
      constructor
      · intro hl
        refine ⟨fun i => l[i.1]'(hl.symm ▸ i.2), ?_⟩
        exact List.ext_getElem (by simp [hl]) (fun i h1 h2 => by simp)
      · rintro ⟨f, rfl⟩
        simp
    rw [heq]
    exact Set.finite_range _
  have hlists : { l : List (Edge S A) | l.length ≤ Fintype.card S }.Finite := by
    have hunion : { l : List (Edge S A) | l.length ≤ Fintype.card S } =
        ⋃ n ∈ Finset.range (Fintype.card S + 1), { l : List (Edge S A) | l.length = n } := by
      ext l
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_range, exists_prop]
      constructor
      · intro h; exact ⟨l.length, by omega, rfl⟩
      · rintro ⟨n, hn, rfl⟩; omega
    rw [hunion]
    exact (Finset.range (Fintype.card S + 1)).finite_toSet.biUnion fun n _ => hlen_fin n
  have hprod : ((Set.univ : Set S) ×ˢ { l : List (Edge S A) | l.length ≤ Fintype.card S }).Finite :=
    Set.finite_univ.prod hlists
  exact hprod.subset fun p hp => ⟨trivial, hp⟩

lemma traj_splits_at_entryPath (M : MDPModel S A)
    (hacyc : ∀ s ∈ M.Sfeas, s ∉ M.TermStates →
      ∀ cyc : List (Edge S A), 1 ≤ cyc.length → ¬ IsPathIn M.Efeas s s cyc)
    {ξ : ℕ → Edge S A} (hξ : ξ ∈ M.Xi) :
    ∃ p ∈ M.EntryPaths, ∃ η ∈ M.XiFrom (pathEnd p.1 p.2), ξ = trajAppend p.2 η := by
  rcases Set.mem_iUnion₂.1 hξ with ⟨s0, hs0, hξ0⟩
  have hhit : ∃ t : ℕ, (ξ t).1 ∈ M.TermStates := by
    by_contra hnone
    push_neg at hnone
    let f : Fin (Fintype.card S + 1) → S := fun i => (ξ i.1).1
    have hnotinj : ¬ Function.Injective f := fun hinj => by
      have := Fintype.card_le_of_injective f hinj
      simp at this
    rw [Function.Injective] at hnotinj
    push_neg at hnotinj
    rcases hnotinj with ⟨i, j, hij_eq, hij_ne⟩
    have hcycle_pair : ∀ (a b : ℕ), a < b → (ξ a).1 = (ξ b).1 → False := by
      intro a b hab heq
      have htail : trajTail a ξ ∈ M.XiFrom (ξ a).1 := M.trajTail_mem_XiFrom hξ0 a
      have hp := trajTake_isPathIn (b - a)
        (fun t => M.Xi_mem_Efeas hξ (t + a))
        (fun t => by simpa [trajTail, Nat.add_right_comm] using hξ0.2.2 (t + a))
      simp only [zero_add] at hp
      have hba : b - a + a = b := Nat.sub_add_cancel hab.le
      rw [hba, ← heq] at hp
      have hfeas : (ξ a).1 ∈ M.Sfeas := (M.Xi_mem_Efeas hξ a).2
      exact hacyc (ξ a).1 hfeas (hnone a) (trajTake (b - a) (trajTail a ξ))
        (by rw [trajTake_length]; omega) hp
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne) with hlt | hgt
    · exact hcycle_pair i.1 j.1 hlt hij_eq
    · exact hcycle_pair j.1 i.1 hgt hij_eq.symm
  let t0 := Nat.find hhit
  have ht0_mem : (ξ t0).1 ∈ M.TermStates := Nat.find_spec hhit
  have ht0_min : ∀ k < t0, (ξ k).1 ∉ M.TermStates := fun k hk => Nat.find_min hhit hk
  let π := trajTake t0 ξ
  have hπ_path : IsPathIn M.Efeas s0 (ξ t0).1 π := by
    have hp := trajTake_isPathIn t0 (M.Xi_mem_Efeas hξ) hξ0.2.2
    rwa [hξ0.2.1] at hp
  have hend : pathEnd s0 π = (ξ t0).1 := pathEnd_of_isPathIn hπ_path
  have hmem_π : ∀ e ∈ π, e.1 ∉ M.TermStates := by
    intro e he
    simp only [π, trajTake, List.mem_ofFn] at he
    rcases he with ⟨i, rfl⟩
    exact ht0_min i.1 i.2
  refine ⟨(s0, π), ⟨hs0, hend ▸ ht0_mem, hend ▸ hπ_path, hmem_π⟩,
    trajTail t0 ξ, ?_, (trajAppend_trajTake_trajTail t0 ξ).symm⟩
  rw [hend]
  exact M.trajTail_mem_XiFrom hξ0 t0

theorem corollary32_dag_terminal_sccs (M : MDPModel S A) {R R' : Reward S A}
    (hacyc : ∀ s ∈ M.Sfeas, s ∉ M.TermStates →
      ∀ cyc : List (Edge S A), 1 ≤ cyc.length → ¬ IsPathIn M.Efeas s s cyc)
    (hterm_dich : ∀ C, M.IsTerminalSCC C → M.IsIntervalSCC R C ∨ M.IsConstReturnSCC R C) :
    M.EntryPaths.Finite ∧
    M.K R = ⋃ p ∈ M.EntryPaths, M.pathMap R p.2 '' M.Ks R (pathEnd p.1 p.2) ∧
    (M.OrdEquiv R R' ↔
      ∃ (cOf Φ : S → ℝ),
        (∀ C, M.IsTerminalSCC C → M.IsIntervalSCC R C →
          ∃ cC > 0, (∀ v ∈ C, cOf v = cC) ∧
            ∀ e ∈ M.EdgeIn C, R' e = cC * R e + M.γ * Φ e.2.2 - Φ e.1) ∧
        (∀ C, M.IsConstReturnSCC R C →
          ∀ v ∈ C, cOf v = 1 ∧ (M.KC R' C v).Subsingleton ∧
            ∀ x ∈ M.KC R C v, ∀ x' ∈ M.KC R' C v, Φ v = x - x') ∧
        (∀ p1 ∈ M.EntryPaths, ∀ p2 ∈ M.EntryPaths,
          let g := fun (p : S × List (Edge S A)) (x : ℝ) =>
            cOf (pathEnd p.1 p.2) * x +
              (M.pathRet R' p.2 - cOf (pathEnd p.1 p.2) * M.pathRet R p.2 -
                M.γ ^ p.2.length * Φ (pathEnd p.1 p.2))
          ∀ x ∈ M.pathMap R p1.2 '' M.Ks R (pathEnd p1.1 p1.2),
          ∀ y ∈ M.pathMap R p2.2 '' M.Ks R (pathEnd p2.1 p2.2),
            x ≤ y ↔ g p1 x ≤ g p2 y)) := by
  have hfin := M.entryPaths_finite_of_no_nonterm_cycles hacyc
  have hK_eq : M.K R = ⋃ p ∈ M.EntryPaths, M.pathMap R p.2 '' M.Ks R (pathEnd p.1 p.2) := by
    ext x
    simp only [K, Set.mem_image, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨ξ, hξ, rfl⟩
      obtain ⟨p, hp, η, hη, hsplit⟩ := M.traj_splits_at_entryPath hacyc hξ
      refine ⟨p, hp, M.ret R η, ⟨η, hη, rfl⟩, ?_⟩
      rw [hsplit, M.ret_append]
    · rintro ⟨p, hp, z, ⟨η, hη, rfl⟩, rfl⟩
      refine ⟨trajAppend p.2 η, ?_, M.ret_append R p.2 η⟩
      exact Set.mem_biUnion hp.1 (M.trajAppend_mem_XiFrom (hp.2.2.1.mono M.Efeas_subset_E) hη)
  refine ⟨hfin, hK_eq, ?_⟩
  constructor
  · intro hord
    -- Build cOf and Φ on every terminal SCC via Theorem 3 (interval) or constant value (const-return)
    have hterm_data : ∀ C, M.IsTerminalSCC C →
        ∃ (cC : ℝ) (ΦC : S → ℝ),
          (M.IsIntervalSCC R C → 0 < cC ∧ ∀ e ∈ M.EdgeIn C, R' e = cC * R e + M.γ * ΦC e.2.2 - ΦC e.1) ∧
          (M.IsConstReturnSCC R C → cC = 1 ∧ ∀ v ∈ C, (M.KC R' C v).Subsingleton ∧
            ∀ x ∈ M.KC R C v, ∀ x' ∈ M.KC R' C v, ΦC v = x - x') ∧
          (∀ v ∈ C, ∀ η ∈ M.XiFrom v, M.ret R' η = cC * M.ret R η - ΦC v) := by
      intro C hT
      rcases hterm_dich C hT with hInt | hConst
      · obtain ⟨cC, ΦC, hcC, hret, hedge, _⟩ := M.theorem3_downstream_interval_rigidity hInt hord
        have hreach_eq := M.terminalSCC_reachFrom_eq hT
        refine ⟨cC, ΦC, ?_, ?_, ?_⟩
        · intro _
          refine ⟨hcC, fun e he => hedge e he.1 (hreach_eq.symm ▸ he.2.1)⟩
        · intro hCst
          exfalso
          rcases hInt with ⟨_, u0, hu0, a, b, hab, hIcc⟩
          have ha : a ∈ M.KC R C u0 := hIcc (Set.left_mem_Icc.2 hab.le)
          have hb : b ∈ M.KC R C u0 := hIcc (Set.right_mem_Icc.2 hab.le)
          exact hab.ne (hCst.2 u0 hu0 ha hb)
        · intro v hv η hη
          exact hret v (hreach_eq.symm ▸ hv) η hη
      · let ΦC : S → ℝ := fun v => M.ret R (M.defaultTraj v) - M.ret R' (M.defaultTraj v)
        have hsub' : ∀ v ∈ C, (M.KC R' C v).Subsingleton := by
          intro v hv
          rw [M.terminalSCC_KC_eq_Ks R' hT hv]
          rintro _ ⟨η1, h1, rfl⟩ _ ⟨η2, h2, rfl⟩
          have h1R : M.ret R η1 ∈ M.KC R C v := by
            rw [M.terminalSCC_KC_eq_Ks R hT hv]; exact ⟨η1, h1, rfl⟩
          have h2R : M.ret R η2 ∈ M.KC R C v := by
            rw [M.terminalSCC_KC_eq_Ks R hT hv]; exact ⟨η2, h2, rfl⟩
          have heqR : M.ret R η1 = M.ret R η2 := hConst.2 v hv h1R h2R
          exact (M.ordEquiv_statewise_eq_iff hord (hT.1.1 hv) h1 h2).1 heqR
        refine ⟨1, ΦC, ?_, ?_, ?_⟩
        · intro hInt
          exfalso
          rcases hInt with ⟨_, u0, hu0, a, b, hab, hIcc⟩
          exact hab.ne (hConst.2 u0 hu0 (hIcc (Set.left_mem_Icc.2 hab.le))
            (hIcc (Set.right_mem_Icc.2 hab.le)))
        · intro _
          refine ⟨rfl, fun v hv => ⟨hsub' v hv, fun x hx x' hx' => ?_⟩⟩
          have hdefR : M.ret R (M.defaultTraj v) ∈ M.KC R C v := by
            rw [M.terminalSCC_KC_eq_Ks R hT hv]; exact ⟨M.defaultTraj v, M.defaultTraj_mem_XiFrom v, rfl⟩
          have hdefR' : M.ret R' (M.defaultTraj v) ∈ M.KC R' C v := by
            rw [M.terminalSCC_KC_eq_Ks R' hT hv]; exact ⟨M.defaultTraj v, M.defaultTraj_mem_XiFrom v, rfl⟩
          dsimp only [ΦC]
          rw [hConst.2 v hv hdefR hx, hsub' v hv hdefR' hx']
        · intro v hv η hη
          have hdefR : M.ret R (M.defaultTraj v) ∈ M.KC R C v := by
            rw [M.terminalSCC_KC_eq_Ks R hT hv]; exact ⟨M.defaultTraj v, M.defaultTraj_mem_XiFrom v, rfl⟩
          have hdefR' : M.ret R' (M.defaultTraj v) ∈ M.KC R' C v := by
            rw [M.terminalSCC_KC_eq_Ks R' hT hv]; exact ⟨M.defaultTraj v, M.defaultTraj_mem_XiFrom v, rfl⟩
          have hηR : M.ret R η ∈ M.KC R C v := by
            rw [M.terminalSCC_KC_eq_Ks R hT hv]; exact ⟨η, hη, rfl⟩
          have hηR' : M.ret R' η ∈ M.KC R' C v := by
            rw [M.terminalSCC_KC_eq_Ks R' hT hv]; exact ⟨η, hη, rfl⟩
          have e1 := hConst.2 v hv hηR hdefR
          have e2 := hsub' v hv hηR' hdefR'
          simp only [ΦC, one_mul]
          linarith
    -- Assemble global cOf and Φ from unique terminal SCC per v ∈ TermStates
    let cOf : S → ℝ := fun v =>
      if hv : v ∈ M.TermStates then (hterm_data hv.choose hv.choose_spec.1).choose else 1
    let Φ : S → ℝ := fun v =>
      if hv : v ∈ M.TermStates then (hterm_data hv.choose hv.choose_spec.1).choose_spec.choose v else 0
    have hcOf_eq : ∀ C (hT : M.IsTerminalSCC C), ∀ v ∈ C,
        cOf v = (hterm_data C hT).choose ∧ Φ v = (hterm_data C hT).choose_spec.choose v := by
      intro C hT v hv
      have hvT : v ∈ M.TermStates := ⟨C, hT, hv⟩
      have hCeq : hvT.choose = C :=
        M.terminalSCC_unique hvT.choose_spec.1 hT hvT.choose_spec.2 hv
      simp only [cOf, Φ, dif_pos hvT]
      subst hCeq
      exact ⟨rfl, rfl⟩
    refine ⟨cOf, Φ, ?_, ?_, ?_⟩
    · intro C hT hInt
      refine ⟨(hterm_data C hT).choose,
        ((hterm_data C hT).choose_spec.choose_spec.1 hInt).1,
        fun v hv => (hcOf_eq C hT v hv).1,
        fun e he => ?_⟩
      rw [(hcOf_eq C hT e.2.2 he.2.2).2, (hcOf_eq C hT e.1 he.2.1).2]
      exact ((hterm_data C hT).choose_spec.choose_spec.1 hInt).2 e he
    · intro C hConst v hv
      have hT := hConst.1
      have hspec := (hterm_data C hT).choose_spec.choose_spec.2.1 hConst
      rw [(hcOf_eq C hT v hv).1, (hcOf_eq C hT v hv).2]
      exact ⟨hspec.1, (hspec.2 v hv).1, (hspec.2 v hv).2⟩
    · intro p1 hp1 p2 hp2 g x hx y hy
      rcases hx with ⟨z1, ⟨η1, hη1, rfl⟩, rfl⟩
      rcases hy with ⟨z2, ⟨η2, hη2, rfl⟩, rfl⟩
      rcases hp1.2.1 with ⟨C1, hT1, hv1⟩
      rcases hp2.2.1 with ⟨C2, hT2, hv2⟩
      have hret1 : M.ret R' η1 = cOf (pathEnd p1.1 p1.2) * M.ret R η1 - Φ (pathEnd p1.1 p1.2) := by
        rw [(hcOf_eq C1 hT1 _ hv1).1, (hcOf_eq C1 hT1 _ hv1).2]
        exact (hterm_data C1 hT1).choose_spec.choose_spec.2.2 _ hv1 η1 hη1
      have hret2 : M.ret R' η2 = cOf (pathEnd p2.1 p2.2) * M.ret R η2 - Φ (pathEnd p2.1 p2.2) := by
        rw [(hcOf_eq C2 hT2 _ hv2).1, (hcOf_eq C2 hT2 _ hv2).2]
        exact (hterm_data C2 hT2).choose_spec.choose_spec.2.2 _ hv2 η2 hη2
      have hξ1 : trajAppend p1.2 η1 ∈ M.Xi :=
        Set.mem_biUnion hp1.1 (M.trajAppend_mem_XiFrom (hp1.2.2.1.mono M.Efeas_subset_E) hη1)
      have hξ2 : trajAppend p2.2 η2 ∈ M.Xi :=
        Set.mem_biUnion hp2.1 (M.trajAppend_mem_XiFrom (hp2.2.2.1.mono M.Efeas_subset_E) hη2)
      have hg1 : g p1 (M.pathMap R p1.2 (M.ret R η1)) = M.ret R' (trajAppend p1.2 η1) := by
        rw [M.ret_append R' p1.2 η1, hret1]
        simp only [g, pathMap]
        ring
      have hg2 : g p2 (M.pathMap R p2.2 (M.ret R η2)) = M.ret R' (trajAppend p2.2 η2) := by
        rw [M.ret_append R' p2.2 η2, hret2]
        simp only [g, pathMap]
        ring
      rw [hg1, hg2, ← M.ret_append R p1.2 η1, ← M.ret_append R p2.2 η2]
      exact hord (trajAppend p1.2 η1) hξ1 (trajAppend p2.2 η2) hξ2
  · rintro ⟨cOf, Φ, hInt_cond, hConst_cond, hglue⟩
    have hterm_ret : ∀ v ∈ M.TermStates, ∀ η ∈ M.XiFrom v,
        M.ret R' η = cOf v * M.ret R η - Φ v := by
      rintro v ⟨C, hT, hv⟩ η hη
      rcases hterm_dich C hT with hInt | hConst
      · obtain ⟨cC, _, hcC_eq, hpot⟩ := hInt_cond C hT hInt
        have hη_in : η ∈ M.XiIn C v := (M.terminalSCC_XiIn_eq_XiFrom hT hv).symm ▸ hη
        have htel := M.ret_potential_telescope Φ (R := R' - cC • R) hη fun t => by
          have h1 := hpot (η t) (hη_in.1 t)
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          linarith
        rw [M.ret_sub, M.ret_smul] at htel
        rw [hcC_eq v hv]
        linarith
      · obtain ⟨hc1, _, hΦeq⟩ := hConst_cond C hConst v hv
        have hηR : M.ret R η ∈ M.KC R C v := by
          rw [M.terminalSCC_KC_eq_Ks R hT hv]; exact ⟨η, hη, rfl⟩
        have hηR' : M.ret R' η ∈ M.KC R' C v := by
          rw [M.terminalSCC_KC_eq_Ks R' hT hv]; exact ⟨η, hη, rfl⟩
        have h1 := hΦeq _ hηR _ hηR'
        rw [hc1, one_mul]
        linarith
    intro ξ hξ ζ hζ
    obtain ⟨p1, hp1, η1, hη1, hsp1⟩ := M.traj_splits_at_entryPath hacyc hξ
    obtain ⟨p2, hp2, η2, hη2, hsp2⟩ := M.traj_splits_at_entryPath hacyc hζ
    have h1 := hterm_ret (pathEnd p1.1 p1.2) hp1.2.1 η1 hη1
    have h2 := hterm_ret (pathEnd p2.1 p2.2) hp2.2.1 η2 hη2
    have hgl := hglue p1 hp1 p2 hp2
      (M.pathMap R p1.2 (M.ret R η1)) ⟨M.ret R η1, ⟨η1, hη1, rfl⟩, rfl⟩
      (M.pathMap R p2.2 (M.ret R η2)) ⟨M.ret R η2, ⟨η2, hη2, rfl⟩, rfl⟩
    have hrew1 : M.ret R ξ = M.pathMap R p1.2 (M.ret R η1) := by rw [hsp1, M.ret_append]
    have hrew2 : M.ret R ζ = M.pathMap R p2.2 (M.ret R η2) := by rw [hsp2, M.ret_append]
    have hrew1' : M.ret R' ξ =
        cOf (pathEnd p1.1 p1.2) * M.pathMap R p1.2 (M.ret R η1) +
          (M.pathRet R' p1.2 - cOf (pathEnd p1.1 p1.2) * M.pathRet R p1.2 -
            M.γ ^ p1.2.length * Φ (pathEnd p1.1 p1.2)) := by
      rw [hsp1, M.ret_append, h1]; simp only [pathMap]; ring
    have hrew2' : M.ret R' ζ =
        cOf (pathEnd p2.1 p2.2) * M.pathMap R p2.2 (M.ret R η2) +
          (M.pathRet R' p2.2 - cOf (pathEnd p2.1 p2.2) * M.pathRet R p2.2 -
            M.γ ^ p2.2.length * Φ (pathEnd p2.1 p2.2)) := by
      rw [hsp2, M.ret_append, h2]; simp only [pathMap]; ring
    rw [hrew1, hrew2, hrew1', hrew2']
    exact hgl

-- ============================================================================
-- Section 14: Counterexample 2 (Piecewise-Affine Kink on Full Interval [0, 2])
-- ============================================================================

noncomputable def kinkMDP : MDPModel (Fin 3) Bool where
  hA := ⟨false⟩
  S0 := {0}
  hS0 := ⟨0, rfl⟩
  E := { e | (e.1 = 0 ∧ ((e.2.1 = false ∧ e.2.2 = 1) ∨ (e.2.1 = true ∧ e.2.2 = 2))) ∨
             (e.1 = 1 ∧ e.2.2 = 1) ∨
             (e.1 = 2 ∧ e.2.2 = 2) }
  hTot := by
    intro s a
    fin_cases s
    · cases a
      · exact ⟨1, Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
      · exact ⟨2, Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩⟩
    · exact ⟨1, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨2, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  γ := 1 / 2
  hγ0 := by norm_num
  hγ1 := by norm_num

-- Greedy binary expansion for γ ∈ [1/2, 1): every y ∈ [0, 1/(1-γ)] is ∑ γ^k b_k
lemma greedy_binary_expansion {γ : ℝ} (hγ0 : 1 / 2 ≤ γ) (hγ1 : γ < 1)
    {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / (1 - γ)) :
    ∃ b : ℕ → Bool, y = ∑' k : ℕ, γ ^ k * (if b k then (1 : ℝ) else 0) := by
  have hγpos : 0 < γ := by linarith
  have h1m : 0 < 1 - γ := sub_pos.2 hγ1
  let M : ℝ := 1 / (1 - γ)
  have hM_eq : γ * M + 1 = M := by simp only [M]; field_simp [h1m.ne']; ring
  have hγM : 1 ≤ γ * M := by
    simp only [M]
    rw [mul_one_div, le_div_iff₀ h1m]
    linarith
  let step : ℝ → ℝ := fun x => if 1 ≤ x then (x - 1) / γ else x / γ
  let seq : ℕ → ℝ := Nat.rec y (fun _ x => step x)
  let b : ℕ → Bool := fun k => @ite Bool (1 ≤ seq k) (Classical.propDecidable _) true false
  have hinv : ∀ k : ℕ, 0 ≤ seq k ∧ seq k ≤ M := by
    intro k
    induction k with
    | zero => exact ⟨hy0, hy1⟩
    | succ n ih =>
        dsimp only [seq, step]
        split_ifs with h1
        · constructor
          · exact div_nonneg (sub_nonneg.2 h1) hγpos.le
          · rw [div_le_iff₀ hγpos]; linarith [ih.2, hM_eq]
        · push_neg at h1
          constructor
          · exact div_nonneg ih.1 hγpos.le
          · rw [div_le_iff₀ hγpos]; linarith [h1, hγM]
  have hrec : ∀ k : ℕ, seq k = (if b k then (1 : ℝ) else 0) + γ * seq (k + 1) := by
    intro k
    have hseq_succ : seq (k + 1) = step (seq k) := rfl
    rw [hseq_succ]
    dsimp only [b, step]
    rcases le_or_gt 1 (seq k) with h1 | h1
    · rw [if_pos h1, if_pos h1]
      simp only [↓reduceIte]
      field_simp [hγpos.ne']; ring
    · have hnot1 : ¬ (1 : ℝ) ≤ seq k := not_le.2 h1
      rw [if_neg hnot1, if_neg hnot1]
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      field_simp [hγpos.ne']
  have hpart : ∀ N : ℕ,
      y = (∑ k ∈ Finset.range N, γ ^ k * (if b k then (1 : ℝ) else 0)) + γ ^ N * seq N := by
    intro N
    induction N with
    | zero => simp [seq]
    | succ n ih =>
        rw [Finset.sum_range_succ, add_assoc, ih]
        have hstep := hrec n
        rw [pow_succ']
        linear_combination γ ^ n * hstep
  have hsum : Summable (fun k : ℕ => γ ^ k * (if b k then (1 : ℝ) else 0)) := by
    refine Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
      (fun k => by split_ifs <;> simp [pow_nonneg hγpos.le])
      (summable_geometric_of_lt_one hγpos.le hγ1)
  have hrem0 : Filter.Tendsto (fun N : ℕ => γ ^ N * seq N) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm (fun N => ?_)
      (by simpa [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hγpos.le hγ1).mul_const M)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγpos.le N),
      abs_of_nonneg (hinv N).1]
    exact mul_le_mul_of_nonneg_left (hinv N).2 (pow_nonneg hγpos.le N)
  have ht1 := hsum.hasSum.tendsto_sum_nat.add hrem0
  rw [add_zero] at ht1
  have ht2 : Filter.Tendsto
      (fun N => (∑ k ∈ Finset.range N, γ ^ k * (if b k then (1 : ℝ) else 0)) + γ ^ N * seq N)
      Filter.atTop (nhds y) := by
    exact tendsto_const_nhds.congr (fun N => hpart N)
  exact ⟨b, tendsto_nhds_unique ht2 ht1⟩

theorem counterexample2_touching_interval_kink :
    ∃ R R' : Reward (Fin 3) Bool,
      kinkMDP.Ks R 0 = Set.Icc 0 2 ∧
      kinkMDP.OrdEquiv R R' ∧
      R' ∉ kinkMDP.CardinalOrbit R := by
  let R : Reward (Fin 3) Bool := fun e =>
    if e.1 = 0 then (if e.2.1 then 1 else 0)
    else (if e.2.1 then 1 else 0)
  let R' : Reward (Fin 3) Bool := fun e =>
    if e.1 = 2 then (if e.2.1 then 10 else 0)
    else R e
  have h1_Ks : kinkMDP.Ks R 1 = Set.Icc 0 2 := by
    ext x
    constructor
    · rintro ⟨η, hη, rfl⟩
      have hgeom : Summable (fun t : ℕ => ((1 / 2 : ℝ)) ^ t) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have hsum : Summable (fun t : ℕ => ((1 / 2 : ℝ)) ^ t * R (η t)) :=
        kinkMDP.summable_geom_mul_reward R η
      have h01 : ∀ t, 0 ≤ R (η t) ∧ R (η t) ≤ 1 := fun t => by
        dsimp [R]; split_ifs <;> norm_num
      refine ⟨tsum_nonneg fun t => mul_nonneg (pow_nonneg kinkMDP.hγ0.le t) (h01 t).1, ?_⟩
      calc kinkMDP.ret R η
          ≤ ∑' t : ℕ, ((1 / 2 : ℝ)) ^ t := Summable.tsum_le_tsum
            (fun t => by
              change ((1 / 2 : ℝ)) ^ t * R (η t) ≤ ((1 / 2 : ℝ)) ^ t
              have := (h01 t).2; have hp : 0 ≤ ((1 / 2 : ℝ)) ^ t := by positivity
              nlinarith)
            hsum hgeom
        _ = (1 - (1 / 2 : ℝ))⁻¹ := tsum_geometric_of_lt_one (by norm_num) (by norm_num)
        _ = 2 := by norm_num
    · rintro ⟨hx0, hx2⟩
      obtain ⟨b, hb⟩ := greedy_binary_expansion (γ := 1 / 2) (by norm_num) (by norm_num) hx0
        (by norm_num; exact hx2)
      let η : ℕ → Edge (Fin 3) Bool := fun t => (1, b t, 1)
      have hη : η ∈ kinkMDP.XiFrom 1 :=
        ⟨fun _ => Or.inr (Or.inl ⟨rfl, rfl⟩), rfl, fun _ => rfl⟩
      refine ⟨η, hη, ?_⟩
      rw [hb]
      unfold ret
      simp [η, R, kinkMDP]
  have h2_Ks : kinkMDP.Ks R 2 = Set.Icc 0 2 := by
    ext x
    constructor
    · rintro ⟨η, hη, rfl⟩
      have hgeom : Summable (fun t : ℕ => ((1 / 2 : ℝ)) ^ t) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have hsum : Summable (fun t : ℕ => ((1 / 2 : ℝ)) ^ t * R (η t)) :=
        kinkMDP.summable_geom_mul_reward R η
      have h01 : ∀ t, 0 ≤ R (η t) ∧ R (η t) ≤ 1 := fun t => by
        dsimp [R]; split_ifs <;> norm_num
      refine ⟨tsum_nonneg fun t => mul_nonneg (pow_nonneg kinkMDP.hγ0.le t) (h01 t).1, ?_⟩
      calc kinkMDP.ret R η
          ≤ ∑' t : ℕ, ((1 / 2 : ℝ)) ^ t := Summable.tsum_le_tsum
            (fun t => by
              change ((1 / 2 : ℝ)) ^ t * R (η t) ≤ ((1 / 2 : ℝ)) ^ t
              have := (h01 t).2; have hp : 0 ≤ ((1 / 2 : ℝ)) ^ t := by positivity
              nlinarith)
            hsum hgeom
        _ = (1 - (1 / 2 : ℝ))⁻¹ := tsum_geometric_of_lt_one (by norm_num) (by norm_num)
        _ = 2 := by norm_num
    · rintro ⟨hx0, hx2⟩
      obtain ⟨b, hb⟩ := greedy_binary_expansion (γ := 1 / 2) (by norm_num) (by norm_num) hx0
        (by norm_num; exact hx2)
      let η : ℕ → Edge (Fin 3) Bool := fun t => (2, b t, 2)
      have hη : η ∈ kinkMDP.XiFrom 2 :=
        ⟨fun _ => Or.inr (Or.inr ⟨rfl, rfl⟩), rfl, fun _ => rfl⟩
      refine ⟨η, hη, ?_⟩
      rw [hb]
      unfold ret
      simp [η, R, kinkMDP]
  have hstay1 : ∀ η ∈ kinkMDP.XiFrom 1, ∀ t, (η t).1 = 1 ∧ (η t).2.2 = 1 := by
    intro η hη t
    induction t with
    | zero =>
        have h0 := hη.2.1
        have he := hη.1 0
        rcases he with ⟨h, _⟩ | ⟨h1, h2⟩ | ⟨h, _⟩
        · exact absurd (h0.symm.trans h) (by decide)
        · exact ⟨h1, h2⟩
        · exact absurd (h0.symm.trans h) (by decide)
    | succ n ih =>
        have h1 : (η (n + 1)).1 = 1 := (hη.2.2 n).symm.trans ih.2
        rcases hη.1 (n + 1) with ⟨h, _⟩ | ⟨h1', h2'⟩ | ⟨h, _⟩
        · exact absurd (h1.symm.trans h) (by decide)
        · exact ⟨h1', h2'⟩
        · exact absurd (h1.symm.trans h) (by decide)
  have hstay2 : ∀ η ∈ kinkMDP.XiFrom 2, ∀ t, (η t).1 = 2 ∧ (η t).2.2 = 2 := by
    intro η hη t
    induction t with
    | zero =>
        have h0 := hη.2.1
        rcases hη.1 0 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h1, h2⟩
        · exact absurd (h0.symm.trans h) (by decide)
        · exact absurd (h0.symm.trans h) (by decide)
        · exact ⟨h1, h2⟩
    | succ n ih =>
        have h2 : (η (n + 1)).1 = 2 := (hη.2.2 n).symm.trans ih.2
        rcases hη.1 (n + 1) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h1', h2'⟩
        · exact absurd (h2.symm.trans h) (by decide)
        · exact absurd (h2.symm.trans h) (by decide)
        · exact ⟨h1', h2'⟩
  have hret1 : ∀ η ∈ kinkMDP.XiFrom 1, kinkMDP.ret R' η = kinkMDP.ret R η := by
    intro η hη
    unfold ret; congr 1; funext t
    have h1 := (hstay1 η hη t).1
    simp [R', h1]
  have hret2 : ∀ η ∈ kinkMDP.XiFrom 2, kinkMDP.ret R' η = 10 * kinkMDP.ret R η := by
    intro η hη
    unfold ret
    rw [← tsum_mul_left]
    congr 1; funext t
    have h2 := (hstay2 η hη t).1
    simp only [R', R, h2, ↓reduceIte]
    have h2ne0 : (2 : Fin 3) ≠ 0 := by decide
    simp only [h2ne0, ↓reduceIte]
    split_ifs <;> ring
  let g : ℝ → ℝ := fun x => if x ≤ 1 then x else 1 + 10 * (x - 1)
  have hg_strict : StrictMono g := by
    intro x y hxy
    dsimp only [g]
    split_ifs <;> linarith
  have hfg : ∀ ξ ∈ kinkMDP.XiFrom 0, kinkMDP.ret R' ξ = g (kinkMDP.ret R ξ) := by
    intro ξ hξ
    have h0 := hξ.2.1
    have htail := kinkMDP.trajTail_mem_XiFrom hξ 1
    have hsplitR : kinkMDP.ret R ξ = R (ξ 0) + (1 / 2 : ℝ) * kinkMDP.ret R (trajTail 1 ξ) := by
      conv_lhs => rw [← trajCons_trajTail_one ξ, kinkMDP.ret_cons]
      rfl
    have hsplitR' : kinkMDP.ret R' ξ = R' (ξ 0) + (1 / 2 : ℝ) * kinkMDP.ret R' (trajTail 1 ξ) := by
      conv_lhs => rw [← trajCons_trajTail_one ξ, kinkMDP.ret_cons]
      rfl
    rcases hξ.1 0 with ⟨_, ⟨ha, htgt⟩ | ⟨ha, htgt⟩⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · have htail1 : trajTail 1 ξ ∈ kinkMDP.XiFrom 1 := by
        rwa [← hξ.2.2 0, htgt] at htail
      have hmem : kinkMDP.ret R (trajTail 1 ξ) ∈ Set.Icc (0 : ℝ) 2 :=
        h1_Ks ▸ ⟨trajTail 1 ξ, htail1, rfl⟩
      have hR0 : R (ξ 0) = 0 := by simp [R, ha]
      have hR'0 : R' (ξ 0) = 0 := by simp [R', R, h0, ha]
      rw [hsplitR', hsplitR, hR'0, hR0, hret1 _ htail1]
      dsimp only [g]
      rw [if_pos (by linarith [hmem.2])]
    · have htail2 : trajTail 1 ξ ∈ kinkMDP.XiFrom 2 := by
        rwa [← hξ.2.2 0, htgt] at htail
      have hmem : kinkMDP.ret R (trajTail 1 ξ) ∈ Set.Icc (0 : ℝ) 2 :=
        h2_Ks ▸ ⟨trajTail 1 ξ, htail2, rfl⟩
      have hR0 : R (ξ 0) = 1 := by simp [R, ha]
      have hR'0 : R' (ξ 0) = 1 := by simp [R', R, h0, ha]
      rw [hsplitR', hsplitR, hR'0, hR0, hret2 _ htail2]
      dsimp only [g]
      split_ifs with hle
      · have : kinkMDP.ret R (trajTail 1 ξ) = 0 := by linarith [hmem.1]
        linarith
      · ring
    · exact absurd (h0.symm.trans h) (by decide)
    · exact absurd (h0.symm.trans h) (by decide)
  refine ⟨R, R', ?_, ?_, ?_⟩
  · -- kinkMDP.Ks R 0 = Icc 0 2
    ext x
    constructor
    · rintro ⟨ξ, hξ, rfl⟩
      have h0 := hξ.2.1
      have htail := kinkMDP.trajTail_mem_XiFrom hξ 1
      have hsplit : kinkMDP.ret R ξ = R (ξ 0) + (1 / 2 : ℝ) * kinkMDP.ret R (trajTail 1 ξ) := by
        conv_lhs => rw [← trajCons_trajTail_one ξ, kinkMDP.ret_cons]
        rfl
      rcases hξ.1 0 with ⟨_, ⟨ha, htgt⟩ | ⟨ha, htgt⟩⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · have htail1 : trajTail 1 ξ ∈ kinkMDP.XiFrom 1 := by rwa [← hξ.2.2 0, htgt] at htail
        have hmem : kinkMDP.ret R (trajTail 1 ξ) ∈ Set.Icc (0 : ℝ) 2 :=
          h1_Ks ▸ ⟨trajTail 1 ξ, htail1, rfl⟩
        have hR0 : R (ξ 0) = 0 := by simp [R, ha]
        rw [hsplit, hR0]; exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      · have htail2 : trajTail 1 ξ ∈ kinkMDP.XiFrom 2 := by rwa [← hξ.2.2 0, htgt] at htail
        have hmem : kinkMDP.ret R (trajTail 1 ξ) ∈ Set.Icc (0 : ℝ) 2 :=
          h2_Ks ▸ ⟨trajTail 1 ξ, htail2, rfl⟩
        have hR0 : R (ξ 0) = 1 := by simp [R, ha]
        rw [hsplit, hR0]; exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      · exact absurd (h0.symm.trans h) (by decide)
      · exact absurd (h0.symm.trans h) (by decide)
    · rintro ⟨hx0, hx2⟩
      by_cases h1 : x ≤ 1
      · have hmem : 2 * x ∈ kinkMDP.Ks R 1 := by rw [h1_Ks]; exact ⟨by linarith, by linarith⟩
        rcases hmem with ⟨η, hη, hret⟩
        refine ⟨trajCons (0, false, 1) η,
          kinkMDP.trajCons_mem_XiFrom (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩) hη, ?_⟩
        rw [kinkMDP.ret_cons, hret]; simp [R, kinkMDP]
      · push_neg at h1
        have hmem : 2 * (x - 1) ∈ kinkMDP.Ks R 2 := by rw [h2_Ks]; exact ⟨by linarith, by linarith⟩
        rcases hmem with ⟨η, hη, hret⟩
        refine ⟨trajCons (0, true, 2) η,
          kinkMDP.trajCons_mem_XiFrom (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩) hη, ?_⟩
        rw [kinkMDP.ret_cons, hret]; simp [R, kinkMDP]
  · -- OrdEquiv R R'
    intro ξ hξ ζ hζ
    rcases Set.mem_iUnion₂.1 hξ with ⟨s1, hs1, hξ1⟩
    rcases Set.mem_iUnion₂.1 hζ with ⟨s2, hs2, hζ2⟩
    have hs1' : s1 = 0 := hs1
    have hs2' : s2 = 0 := hs2
    subst hs1'; subst hs2'
    rw [hfg ξ hξ1, hfg ζ hζ2, hg_strict.le_iff_le]
  · -- R' ∉ CardinalOrbit R
    rintro ⟨c, hc, ΔR, hΔR, hEq⟩
    rw [kinkMDP.V0_eq_potentialShift] at hΔR
    rcases hΔR with ⟨Φ, k, hk, hpot⟩
    have hret_lin : ∀ ξ ∈ kinkMDP.XiFrom 0, kinkMDP.ret R' ξ = c * kinkMDP.ret R ξ - k := by
      intro ξ hξ
      have htel := kinkMDP.ret_potential_telescope Φ hξ
        (fun t => hpot (ξ t) (kinkMDP.XiFrom_mem_Efeas (kinkMDP.S0_subset_Sfeas rfl) hξ t))
      rw [hk 0 rfl] at htel
      have h1 : kinkMDP.ret R' ξ = c * kinkMDP.ret R ξ + kinkMDP.ret ΔR ξ := by
        rw [hEq, kinkMDP.ret_add, kinkMDP.ret_smul]
      linarith
    -- Evaluate at ξ0 (ret 0 -> 0), ξ1 (ret 1 -> 1), ξ2 (ret 2 -> 11)
    let ξ0 : ℕ → Edge (Fin 3) Bool := trajCons (0, false, 1) (fun _ => (1, false, 1))
    let ξ1 : ℕ → Edge (Fin 3) Bool := trajCons (0, true, 2) (fun _ => (2, false, 2))
    let ξ2 : ℕ → Edge (Fin 3) Bool := trajCons (0, true, 2) (fun _ => (2, true, 2))
    have hξ0 : ξ0 ∈ kinkMDP.XiFrom 0 :=
      kinkMDP.trajCons_mem_XiFrom (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
        ⟨fun _ => Or.inr (Or.inl ⟨rfl, rfl⟩), rfl, fun _ => rfl⟩
    have hξ1 : ξ1 ∈ kinkMDP.XiFrom 0 :=
      kinkMDP.trajCons_mem_XiFrom (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
        ⟨fun _ => Or.inr (Or.inr ⟨rfl, rfl⟩), rfl, fun _ => rfl⟩
    have hξ2 : ξ2 ∈ kinkMDP.XiFrom 0 :=
      kinkMDP.trajCons_mem_XiFrom (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
        ⟨fun _ => Or.inr (Or.inr ⟨rfl, rfl⟩), rfl, fun _ => rfl⟩
    have r0 : kinkMDP.ret R ξ0 = 0 := by
      rw [kinkMDP.ret_cons, kinkMDP.ret_const_edge]; simp [R, kinkMDP]
    have r1 : kinkMDP.ret R ξ1 = 1 := by
      rw [kinkMDP.ret_cons, kinkMDP.ret_const_edge]; simp [R, kinkMDP]
    have r2 : kinkMDP.ret R ξ2 = 2 := by
      rw [kinkMDP.ret_cons, kinkMDP.ret_const_edge]; simp [R, kinkMDP]; norm_num
    have e0 := hret_lin ξ0 hξ0; rw [hfg ξ0 hξ0, r0] at e0
    have e1 := hret_lin ξ1 hξ1; rw [hfg ξ1 hξ1, r1] at e1
    have e2 := hret_lin ξ2 hξ2; rw [hfg ξ2 hξ2, r2] at e2
    dsimp only [g] at e0 e1 e2
    norm_num at e0 e1 e2
    linarith

end FrontierRL.RewardRanking120.MDPModel

end Stage_Cor3a

section Stage_Cor3b

open scoped Classical BigOperators Topology

namespace FrontierRL.RewardRanking120.MDPModel

variable {S A : Type*} [Fintype S] [Fintype A]

-- ============================================================================
-- Section 15: Corollary 3.3 (Sharp Universal Rigidity Thresholds 1/3 vs 1/2)
-- ============================================================================

-- Signed-digit expansion lemma for γ ∈ [1/3, 1)
lemma signed_digit_expansion {γ : ℝ} (hγ0 : 1 / 3 ≤ γ) (hγ1 : γ < 1)
    {y : ℝ} (hy0 : -(1 / (1 - γ)) ≤ y) (hy1 : y ≤ 1 / (1 - γ)) :
    ∃ u v : ℕ → Bool,
      y = ∑' k : ℕ, γ ^ k * ((if u k then (1 : ℝ) else 0) - (if v k then (1 : ℝ) else 0)) := by
  have hγpos : 0 < γ := by linarith
  have h1m : 0 < 1 - γ := sub_pos.2 hγ1
  let M : ℝ := 1 / (1 - γ)
  have hM_eq : γ * M + 1 = M := by simp only [M]; field_simp [h1m.ne']; ring
  have h2γM : 1 ≤ 2 * (γ * M) := by
    simp only [M]
    rw [mul_one_div, mul_div_assoc', le_div_iff₀ h1m]
    linarith
  let step : ℝ → ℝ := fun x =>
    if γ * M < x then (x - 1) / γ
    else if x < -(γ * M) then (x + 1) / γ
    else x / γ
  let seq : ℕ → ℝ := Nat.rec y (fun _ x => step x)
  let u : ℕ → Bool := fun k => @ite Bool (γ * M < seq k) (Classical.propDecidable _) true false
  let v : ℕ → Bool := fun k => @ite Bool (seq k < -(γ * M)) (Classical.propDecidable _) true false
  have hinv : ∀ k : ℕ, -M ≤ seq k ∧ seq k ≤ M := by
    intro k
    induction k with
    | zero => exact ⟨hy0, hy1⟩
    | succ n ih =>
        have hstep : seq (n + 1) = step (seq n) := rfl
        rw [hstep]
        dsimp only [step]
        rcases lt_or_ge (γ * M) (seq n) with h1 | h1
        · rw [if_pos h1]
          constructor
          · rw [le_div_iff₀ hγpos]; linarith [h2γM]
          · rw [div_le_iff₀ hγpos]; linarith [ih.2, hM_eq]
        · have hnot1 : ¬ γ * M < seq n := not_lt.2 h1
          rw [if_neg hnot1]
          rcases lt_or_ge (seq n) (-(γ * M)) with h2 | h2
          · rw [if_pos h2]
            constructor
            · rw [le_div_iff₀ hγpos]; linarith [ih.1, hM_eq]
            · rw [div_le_iff₀ hγpos]; linarith [h2γM]
          · have hnot2 : ¬ seq n < -(γ * M) := not_lt.2 h2
            rw [if_neg hnot2]
            constructor
            · rw [le_div_iff₀ hγpos]; linarith
            · rw [div_le_iff₀ hγpos]; linarith
  have hrec : ∀ k : ℕ,
      seq k = ((if u k then (1 : ℝ) else 0) - (if v k then (1 : ℝ) else 0)) + γ * seq (k + 1) := by
    intro k
    have hstep : seq (k + 1) = step (seq k) := rfl
    rw [hstep]
    dsimp only [u, v, step]
    have hγM_pos : 0 < γ * M := mul_pos hγpos (div_pos one_pos h1m)
    rcases lt_or_ge (γ * M) (seq k) with h1 | h1
    · have hnot2 : ¬ seq k < -(γ * M) := by linarith
      rw [if_pos h1, if_neg hnot2, if_pos h1]
      simp only [↓reduceIte, Bool.false_eq_true, sub_zero]
      field_simp [hγpos.ne']; ring
    · have hnot1 : ¬ γ * M < seq k := not_lt.2 h1
      rw [if_neg hnot1, if_neg hnot1]
      rcases lt_or_ge (seq k) (-(γ * M)) with h2 | h2
      · rw [if_pos h2, if_pos h2]
        simp only [Bool.false_eq_true, ↓reduceIte, zero_sub]
        field_simp [hγpos.ne']; ring
      · have hnot2 : ¬ seq k < -(γ * M) := not_lt.2 h2
        rw [if_neg hnot2, if_neg hnot2]
        simp only [Bool.false_eq_true, ↓reduceIte, sub_self, zero_add]
        field_simp [hγpos.ne']
  have hpart : ∀ N : ℕ,
      y = (∑ k ∈ Finset.range N,
        γ ^ k * ((if u k then (1 : ℝ) else 0) - (if v k then (1 : ℝ) else 0))) +
        γ ^ N * seq N := by
    intro N
    induction N with
    | zero => simp [seq]
    | succ n ih =>
        rw [Finset.sum_range_succ, add_assoc, ih]
        have hr := hrec n
        rw [pow_succ']
        linear_combination γ ^ n * hr
  have hsum : Summable (fun k : ℕ =>
      γ ^ k * ((if u k then (1 : ℝ) else 0) - (if v k then (1 : ℝ) else 0))) := by
    refine Summable.of_norm_bounded (g := fun k => γ ^ k)
      (summable_geometric_of_lt_one hγpos.le hγ1) fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγpos.le k)]
    have hd : |(if u k then (1 : ℝ) else 0) - (if v k then (1 : ℝ) else 0)| ≤ 1 := by
      cases u k <;> cases v k <;> norm_num
    calc γ ^ k * |(if u k then (1 : ℝ) else 0) - (if v k then (1 : ℝ) else 0)|
        ≤ γ ^ k * 1 := mul_le_mul_of_nonneg_left hd (pow_nonneg hγpos.le k)
      _ = γ ^ k := mul_one _
  have hrem0 : Filter.Tendsto (fun N : ℕ => γ ^ N * seq N) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm (fun N => ?_)
      (by simpa [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hγpos.le hγ1).mul_const M)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγpos.le N)]
    have habs : |seq N| ≤ M := abs_le.2 (hinv N)
    exact mul_le_mul_of_nonneg_left habs (pow_nonneg hγpos.le N)
  have ht1 := hsum.hasSum.tendsto_sum_nat.add hrem0
  rw [add_zero] at ht1
  have ht2 : Filter.Tendsto (fun N =>
      (∑ k ∈ Finset.range N,
        γ ^ k * ((if u k then (1 : ℝ) else 0) - (if v k then (1 : ℝ) else 0))) +
      γ ^ N * seq N) Filter.atTop (nhds y) :=
    tendsto_const_nhds.congr fun N => hpart N
  exact ⟨u, v, tendsto_nhds_unique ht2 ht1⟩

-- Helper: discounted return on a full shift Alph^ℕ
noncomputable def shiftRet {Alph : Type*} (γ : ℝ) (r : Alph → ℝ) (ω : ℕ → Alph) : ℝ :=
  ∑' t : ℕ, γ ^ t * r (ω t)

lemma summable_shiftRet {Alph : Type*} [Fintype Alph] {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (r : Alph → ℝ) (ω : ℕ → Alph) : Summable (fun t : ℕ => γ ^ t * r (ω t)) := by
  let B := ∑ a : Alph, |r a|
  refine Summable.of_norm_bounded (g := fun t => γ ^ t * B)
    ((summable_geometric_of_lt_one hγ0.le hγ1).mul_right B) fun t => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0.le t)]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun a => |r a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (ω t)))
    (pow_nonneg hγ0.le t)

lemma shiftRet_cons {Alph : Type*} [Fintype Alph] {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (r : Alph → ℝ) (a : Alph) (ω : ℕ → Alph) :
    shiftRet γ r (fun t => match t with | 0 => a | n + 1 => ω n) = r a + γ * shiftRet γ r ω := by
  unfold shiftRet
  rw [(summable_shiftRet hγ0 hγ1 r _).tsum_eq_zero_add]
  simp only [pow_zero, one_mul]
  congr 1
  rw [← tsum_mul_left]
  congr 1
  funext t
  rw [pow_succ']
  ring

lemma shiftRet_const {Alph : Type*} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (r : Alph → ℝ) (a : Alph) :
    shiftRet γ r (fun _ => a) = r a / (1 - γ) := by
  unfold shiftRet
  rw [tsum_mul_right, tsum_geometric_of_lt_one hγ0.le hγ1]
  ring

-- Full-shift rigidity for γ ≥ 1/3
lemma full_shift_rigidity_ge_third {Alph : Type*} [Fintype Alph] [Nonempty Alph]
    {γ : ℝ} (hγ0 : 1 / 3 ≤ γ) (hγ1 : γ < 1) {r r' : Alph → ℝ}
    (hord : ∀ ω₁ ω₂ : ℕ → Alph, shiftRet γ r ω₁ ≤ shiftRet γ r ω₂ ↔
      shiftRet γ r' ω₁ ≤ shiftRet γ r' ω₂) :
    ∃ (c k : ℝ), 0 < c ∧ ∀ a : Alph, r' a = c * r a + k := by
  have hγpos : 0 < γ := by linarith
  have h1m : 0 < 1 - γ := sub_pos.2 hγ1
  have htie : ∀ x y : Alph, r x = r y → r' x = r' y := by
    intro x y hxy
    let ω₁ : ℕ → Alph := fun t => match t with | 0 => x | _ + 1 => x
    let ω₂ : ℕ → Alph := fun t => match t with | 0 => y | _ + 1 => x
    have h1 := shiftRet_cons hγpos hγ1 r x (fun _ => x)
    have h2 := shiftRet_cons hγpos hγ1 r y (fun _ => x)
    have h1' := shiftRet_cons hγpos hγ1 r' x (fun _ => x)
    have h2' := shiftRet_cons hγpos hγ1 r' y (fun _ => x)
    have heq : shiftRet γ r ω₁ = shiftRet γ r ω₂ := by rw [h1, h2, hxy]
    have heq' : shiftRet γ r' ω₁ = shiftRet γ r' ω₂ := by
      rw [le_antisymm_iff, ← hord ω₁ ω₂, ← hord ω₂ ω₁, ← le_antisymm_iff]
      exact heq
    rw [h1', h2'] at heq'
    linarith
  obtain ⟨amin, _, hmin⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
  obtain ⟨amax, _, hmax⟩ := Finset.exists_max_image Finset.univ r Finset.univ_nonempty
  by_cases hconst : r amin = r amax
  · refine ⟨1, r' amin - r amin, zero_lt_one, fun a => ?_⟩
    have ha : r a = r amin := le_antisymm ((hmax a (Finset.mem_univ a)).trans hconst.symm.le)
      (hmin a (Finset.mem_univ a))
    rw [htie a amin ha, ha]; ring
  · have hlt_r : r amin < r amax := lt_of_le_of_ne (hmin amax (Finset.mem_univ amax)) hconst
    have hlt_r' : r' amin < r' amax := by
      have h1 : shiftRet γ r (fun _ => amin) < shiftRet γ r (fun _ => amax) := by
        rw [shiftRet_const hγpos hγ1, shiftRet_const hγpos hγ1]
        exact div_lt_div_of_pos_right hlt_r h1m
      have h1' : shiftRet γ r' (fun _ => amin) < shiftRet γ r' (fun _ => amax) := by
        rw [lt_iff_le_not_ge, ← hord, ← hord, ← lt_iff_le_not_ge]
        exact h1
      rw [shiftRet_const hγpos hγ1, shiftRet_const hγpos hγ1] at h1'
      exact (div_lt_div_iff_of_pos_right h1m).1 h1'
    let Δ := r amax - r amin
    let Δ' := r' amax - r' amin
    have hΔ : 0 < Δ := sub_pos.2 hlt_r
    have hΔ' : 0 < Δ' := sub_pos.2 hlt_r'
    let rn : Alph → ℝ := fun a => (r a - r amin) / Δ
    let r'n : Alph → ℝ := fun a => (r' a - r' amin) / Δ'
    have hshift_rn : ∀ ω : ℕ → Alph, shiftRet γ rn ω = (shiftRet γ r ω - r amin / (1 - γ)) / Δ := by
      intro ω
      have h1 := summable_shiftRet hγpos hγ1 r ω
      have h2 := (summable_geometric_of_lt_one hγpos.le hγ1).mul_right (r amin)
      unfold shiftRet rn
      have hfun : (fun t : ℕ => γ ^ t * ((r (ω t) - r amin) / Δ)) =
          fun t => (γ ^ t * r (ω t) - γ ^ t * r amin) / Δ := by
        funext t; ring
      rw [hfun, tsum_div_const, h1.tsum_sub h2, tsum_mul_right,
        tsum_geometric_of_lt_one hγpos.le hγ1]
      ring
    have hshift_r'n : ∀ ω : ℕ → Alph, shiftRet γ r'n ω = (shiftRet γ r' ω - r' amin / (1 - γ)) / Δ' := by
      intro ω
      have h1 := summable_shiftRet hγpos hγ1 r' ω
      have h2 := (summable_geometric_of_lt_one hγpos.le hγ1).mul_right (r' amin)
      unfold shiftRet r'n
      have hfun : (fun t : ℕ => γ ^ t * ((r' (ω t) - r' amin) / Δ')) =
          fun t => (γ ^ t * r' (ω t) - γ ^ t * r' amin) / Δ' := by
        funext t; ring
      rw [hfun, tsum_div_const, h1.tsum_sub h2, tsum_mul_right,
        tsum_geometric_of_lt_one hγpos.le hγ1]
      ring
    have hord_n : ∀ ω₁ ω₂ : ℕ → Alph, shiftRet γ rn ω₁ = shiftRet γ rn ω₂ →
        shiftRet γ r'n ω₁ = shiftRet γ r'n ω₂ := by
      intro ω₁ ω₂ heq
      rw [hshift_rn, hshift_rn] at heq
      have h1 : shiftRet γ r ω₁ = shiftRet γ r ω₂ := by
        have := (div_left_inj' hΔ.ne').1 heq
        linarith
      have h1' : shiftRet γ r' ω₁ = shiftRet γ r' ω₂ := by
        rw [le_antisymm_iff, ← hord, ← hord, ← le_antisymm_iff]
        exact h1
      rw [hshift_r'n, hshift_r'n, h1']
    have hrn_min : rn amin = 0 := by simp [rn]
    have hrn_max : rn amax = 1 := by simp [rn, Δ, div_self hΔ.ne']
    have hr'n_min : r'n amin = 0 := by simp [r'n]
    have hr'n_max : r'n amax = 1 := by simp [r'n, Δ', div_self hΔ'.ne']
    have hrn_eq : ∀ a : Alph, r'n a = rn a := by
      intro a
      let t := rn a
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 (hmin a (Finset.mem_univ a))) hΔ.le
      have ht1 : t ≤ 1 := (div_le_one hΔ).2 (sub_le_sub_right (hmax a (Finset.mem_univ a)) _)
      have hhalf : (1 / 2 : ℝ) ≤ γ / (1 - γ) := by
        rw [div_le_div_iff₀ (by norm_num) h1m]; linarith
      let M := 1 / (1 - γ)
      have hγM : γ / (1 - γ) = γ * M := by simp [M]; ring
      by_cases hcase : t ≤ γ * M
      · have hlo : -M ≤ -t / γ := by
          rw [le_div_iff₀ hγpos]; linarith
        have hhi : -t / γ ≤ M := by
          have : -t / γ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hγpos.le
          have hMpos : 0 ≤ M := div_nonneg zero_le_one h1m.le
          linarith
        obtain ⟨u, v, huv⟩ := signed_digit_expansion hγ0 hγ1 hlo hhi
        let ω₁ : ℕ → Alph := fun n => match n with | 0 => a | k + 1 => if u k then amax else amin
        let ω₂ : ℕ → Alph := fun n => match n with | 0 => amin | k + 1 => if v k then amax else amin
        have hdiff_rn : shiftRet γ rn ω₁ - shiftRet γ rn ω₂ = 0 := by
          rw [shiftRet_cons hγpos hγ1 rn a, shiftRet_cons hγpos hγ1 rn amin, hrn_min]
          have hsub : shiftRet γ rn (fun k => if u k then amax else amin) -
              shiftRet γ rn (fun k => if v k then amax else amin) = -t / γ := by
            unfold shiftRet
            rw [← (summable_shiftRet hγpos hγ1 rn _).tsum_sub (summable_shiftRet hγpos hγ1 rn _)]
            rw [huv]
            congr 1; funext k
            cases u k <;> cases v k <;> simp [hrn_min, hrn_max]
          have hmul : γ * (shiftRet γ rn (fun k => if u k then amax else amin) -
              shiftRet γ rn (fun k => if v k then amax else amin)) = -t := by
            rw [hsub]; field_simp [hγpos.ne']
          linarith
        have heq_r'n := hord_n ω₁ ω₂ (sub_eq_zero.1 hdiff_rn)
        rw [shiftRet_cons hγpos hγ1 r'n a, shiftRet_cons hγpos hγ1 r'n amin, hr'n_min] at heq_r'n
        have hsub' : shiftRet γ r'n (fun k => if u k then amax else amin) -
            shiftRet γ r'n (fun k => if v k then amax else amin) = -t / γ := by
          unfold shiftRet
          rw [← (summable_shiftRet hγpos hγ1 r'n _).tsum_sub (summable_shiftRet hγpos hγ1 r'n _)]
          rw [huv]
          congr 1; funext k
          cases u k <;> cases v k <;> simp [hr'n_min, hr'n_max]
        have hmul' : γ * (shiftRet γ r'n (fun k => if u k then amax else amin) -
            shiftRet γ r'n (fun k => if v k then amax else amin)) = -t := by
          rw [hsub']; field_simp [hγpos.ne']
        linarith
      · push_neg at hcase
        have h1mt : 1 - t ≤ γ * M := by linarith
        have hlo : -M ≤ (1 - t) / γ := by
          have hnn : 0 ≤ (1 - t) / γ := div_nonneg (by linarith) hγpos.le
          have hMpos : 0 ≤ M := div_nonneg zero_le_one h1m.le
          linarith
        have hhi : (1 - t) / γ ≤ M := by
          rw [div_le_iff₀ hγpos]; linarith
        obtain ⟨u, v, huv⟩ := signed_digit_expansion hγ0 hγ1 hlo hhi
        let ω₁ : ℕ → Alph := fun n => match n with | 0 => a | k + 1 => if u k then amax else amin
        let ω₂ : ℕ → Alph := fun n => match n with | 0 => amax | k + 1 => if v k then amax else amin
        have hdiff_rn : shiftRet γ rn ω₁ - shiftRet γ rn ω₂ = 0 := by
          rw [shiftRet_cons hγpos hγ1 rn a, shiftRet_cons hγpos hγ1 rn amax, hrn_max]
          have hsub : shiftRet γ rn (fun k => if u k then amax else amin) -
              shiftRet γ rn (fun k => if v k then amax else amin) = (1 - t) / γ := by
            unfold shiftRet
            rw [← (summable_shiftRet hγpos hγ1 rn _).tsum_sub (summable_shiftRet hγpos hγ1 rn _)]
            rw [huv]
            congr 1; funext k
            cases u k <;> cases v k <;> simp [hrn_min, hrn_max]
          have hmul : γ * (shiftRet γ rn (fun k => if u k then amax else amin) -
              shiftRet γ rn (fun k => if v k then amax else amin)) = 1 - t := by
            rw [hsub]; field_simp [hγpos.ne']
          linarith
        have heq_r'n := hord_n ω₁ ω₂ (sub_eq_zero.1 hdiff_rn)
        rw [shiftRet_cons hγpos hγ1 r'n a, shiftRet_cons hγpos hγ1 r'n amax, hr'n_max] at heq_r'n
        have hsub' : shiftRet γ r'n (fun k => if u k then amax else amin) -
            shiftRet γ r'n (fun k => if v k then amax else amin) = (1 - t) / γ := by
          unfold shiftRet
          rw [← (summable_shiftRet hγpos hγ1 r'n _).tsum_sub (summable_shiftRet hγpos hγ1 r'n _)]
          rw [huv]
          congr 1; funext k
          cases u k <;> cases v k <;> simp [hr'n_min, hr'n_max]
        have hmul' : γ * (shiftRet γ r'n (fun k => if u k then amax else amin) -
            shiftRet γ r'n (fun k => if v k then amax else amin)) = 1 - t := by
          rw [hsub']; field_simp [hγpos.ne']
        linarith
    refine ⟨Δ' / Δ, r' amin - (Δ' / Δ) * r amin, div_pos hΔ' hΔ, fun a => ?_⟩
    have h1 := hrn_eq a
    simp only [rn, r'n] at h1
    have h2 : (r' a - r' amin) * Δ = (r a - r amin) * Δ' := by
      have := (div_eq_div_iff hΔ'.ne' hΔ.ne').1 h1
      exact this
    field_simp [hΔ.ne']
    linarith

-- Full-shift non-rigidity for γ < 1/3 with |Alph| ≥ 3
lemma full_shift_nonrigid_lt_third {Alph : Type*} [Fintype Alph]
    (hcard : 3 ≤ Fintype.card Alph) {γ : ℝ} (hγ0 : 0 < γ) (hγ13 : γ < 1 / 3) :
    ∃ r r' : Alph → ℝ,
      (∀ ω₁ ω₂ : ℕ → Alph, shiftRet γ r ω₁ ≤ shiftRet γ r ω₂ ↔
        shiftRet γ r' ω₁ ≤ shiftRet γ r' ω₂) ∧
      ¬ ∃ c > 0, ∃ k : ℝ, ∀ a : Alph, r' a = c * r a + k := by
  have hγ1 : γ < 1 := by linarith
  have h1m : 0 < 1 - γ := sub_pos.2 hγ1
  have h2lt : 2 < (Finset.univ : Finset Alph).card := by simpa [Finset.card_univ] using hcard
  obtain ⟨a₀, _, a₁, _, a₂, _, h01, h02, h12⟩ := Finset.two_lt_card.1 h2lt
  let gval := γ / (1 - γ)
  have hgval : gval < 1 / 2 := by
    simp only [gval]; rw [div_lt_iff₀ h1m]; linarith
  let t' : ℝ := (gval + 1 / 2) / 2
  have ht'_lo : gval < t' := by dsimp [t']; linarith
  have ht'_lt : t' < 1 / 2 := by dsimp [t']; linarith
  have ht'_hi : t' < 1 - gval := by linarith
  let r : Alph → ℝ := fun a => if a = a₀ then 0 else if a = a₁ then 1 / 2 else 1
  let r' : Alph → ℝ := fun a => if a = a₀ then 0 else if a = a₁ then t' else 1
  -- Show any reward with values 0 < u < 1 and min(u, 1-u) > γ/(1-γ) gives the exact lex weak order
  have hlex : ∀ (u : ℝ), gval < u → u < 1 - gval →
      let ru : Alph → ℝ := fun a => if a = a₀ then 0 else if a = a₁ then u else 1
      let rank : Alph → ℕ := fun a => if a = a₀ then 0 else if a = a₁ then 1 else 2
      ∀ ω₁ ω₂ : ℕ → Alph,
        shiftRet γ ru ω₁ < shiftRet γ ru ω₂ ↔
          ∃ k : ℕ, (∀ j < k, rank (ω₁ j) = rank (ω₂ j)) ∧ rank (ω₁ k) < rank (ω₂ k) := by
    intro u hu1 hu2 ru rank
    have hru_bd : ∀ ω : ℕ → Alph, 0 ≤ shiftRet γ ru ω ∧ shiftRet γ ru ω ≤ 1 / (1 - γ) := by
      intro ω
      have h01' : ∀ a, 0 ≤ ru a ∧ ru a ≤ 1 := fun a => by
        dsimp only [ru]
        have hg0 : 0 < gval := div_pos hγ0 h1m
        split_ifs <;> constructor <;> linarith
      have hsum := summable_shiftRet hγ0 hγ1 ru ω
      have hgeom := summable_geometric_of_lt_one hγ0.le hγ1
      refine ⟨tsum_nonneg fun t => mul_nonneg (pow_nonneg hγ0.le t) (h01' _).1, ?_⟩
      calc shiftRet γ ru ω
          ≤ ∑' t : ℕ, γ ^ t := Summable.tsum_le_tsum
            (fun t => by
              have hp := pow_nonneg hγ0.le t
              have hle := (h01' (ω t)).2
              nlinarith)
            hsum hgeom
        _ = (1 - γ)⁻¹ := tsum_geometric_of_lt_one hγ0.le hγ1
        _ = 1 / (1 - γ) := by ring
    have hru_eq_rank : ∀ x y : Alph, rank x = rank y → ru x = ru y := by
      intro x y hxy
      dsimp only [rank, ru] at hxy ⊢
      split_ifs at hxy ⊢ <;> first | rfl | omega
    have hru_lt_gap : ∀ x y : Alph, rank x < rank y → gval < ru y - ru x := by
      intro x y hxy
      dsimp only [rank, ru] at hxy ⊢
      split_ifs at hxy ⊢ <;> first | omega | linarith
    have hshift_split : ∀ (k : ℕ) (ω : ℕ → Alph),
        shiftRet γ ru ω = (∑ j ∈ Finset.range k, γ ^ j * ru (ω j)) +
          γ ^ k * shiftRet γ ru (fun t => ω (t + k)) := by
      intro k
      induction k with
      | zero => intro ω; simp
      | succ n ih =>
          intro ω
          rw [Finset.sum_range_succ, add_assoc]
          have h1 := ih ω
          have h2 : shiftRet γ ru (fun t => ω (t + n)) =
              ru (ω n) + γ * shiftRet γ ru (fun t => ω (t + (n + 1))) := by
            have heq : (fun t => ω (t + n)) =
                (fun t => match t with | 0 => ω n | m + 1 => ω (m + (n + 1))) := by
              funext t; cases t with | zero => simp | succ m => congr 1; omega
            conv_lhs => rw [heq]
            exact shiftRet_cons hγ0 hγ1 ru (ω n) (fun m => ω (m + (n + 1)))
          rw [h1, h2, pow_succ']
          ring
    have hstep_lt : ∀ ω₁ ω₂ : ℕ → Alph, rank (ω₁ 0) < rank (ω₂ 0) →
        shiftRet γ ru ω₁ < shiftRet γ ru ω₂ := by
      intro ω₁ ω₂ hlt0
      have h1 : shiftRet γ ru ω₁ = ru (ω₁ 0) + γ * shiftRet γ ru (fun t => ω₁ (t + 1)) := by
        have heq : ω₁ = (fun t => match t with | 0 => ω₁ 0 | m + 1 => ω₁ (m + 1)) := by
          funext t; cases t <;> rfl
        conv_lhs => rw [heq]
        exact shiftRet_cons hγ0 hγ1 ru (ω₁ 0) (fun m => ω₁ (m + 1))
      have h2 : shiftRet γ ru ω₂ = ru (ω₂ 0) + γ * shiftRet γ ru (fun t => ω₂ (t + 1)) := by
        have heq : ω₂ = (fun t => match t with | 0 => ω₂ 0 | m + 1 => ω₂ (m + 1)) := by
          funext t; cases t <;> rfl
        conv_lhs => rw [heq]
        exact shiftRet_cons hγ0 hγ1 ru (ω₂ 0) (fun m => ω₂ (m + 1))
      rw [h1, h2]
      have hb1 := (hru_bd (fun t => ω₁ (t + 1))).2
      have hb2 := (hru_bd (fun t => ω₂ (t + 1))).1
      have hgap := hru_lt_gap (ω₁ 0) (ω₂ 0) hlt0
      have hγg : γ * (1 / (1 - γ)) = gval := by simp [gval]; ring
      nlinarith
    intro ω₁ ω₂
    constructor
    · intro hlt
      have hex : ∃ k : ℕ, rank (ω₁ k) ≠ rank (ω₂ k) := by
        by_contra hall
        push_neg at hall
        have heq : shiftRet γ ru ω₁ = shiftRet γ ru ω₂ := by
          unfold shiftRet; congr 1; funext t; rw [hru_eq_rank _ _ (hall t)]
        exact hlt.ne heq
      let k := Nat.find hex
      have hk_ne : rank (ω₁ k) ≠ rank (ω₂ k) := Nat.find_spec hex
      have hk_pre : ∀ j < k, rank (ω₁ j) = rank (ω₂ j) := fun j hj =>
        Classical.not_not.1 (Nat.find_min hex hj)
      have hpre_eq : (∑ j ∈ Finset.range k, γ ^ j * ru (ω₁ j)) =
          (∑ j ∈ Finset.range k, γ ^ j * ru (ω₂ j)) :=
        Finset.sum_congr rfl fun j hj => by rw [hru_eq_rank _ _ (hk_pre j (Finset.mem_range.1 hj))]
      rcases lt_or_gt_of_ne hk_ne with hlt_k | hgt_k
      · exact ⟨k, hk_pre, hlt_k⟩
      · exfalso
        have htail_gt := hstep_lt (fun t => ω₂ (t + k)) (fun t => ω₁ (t + k)) (by simpa using hgt_k)
        rw [hshift_split k ω₁, hshift_split k ω₂, hpre_eq] at hlt
        have hpos := pow_pos hγ0 k
        nlinarith
    · rintro ⟨k, hk_pre, hk_lt⟩
      have hpre_eq : (∑ j ∈ Finset.range k, γ ^ j * ru (ω₁ j)) =
          (∑ j ∈ Finset.range k, γ ^ j * ru (ω₂ j)) :=
        Finset.sum_congr rfl fun j hj => by rw [hru_eq_rank _ _ (hk_pre j (Finset.mem_range.1 hj))]
      have htail_lt := hstep_lt (fun t => ω₁ (t + k)) (fun t => ω₂ (t + k)) (by simpa using hk_lt)
      rw [hshift_split k ω₁, hshift_split k ω₂, hpre_eq]
      have hpos := pow_pos hγ0 k
      nlinarith
  refine ⟨r, r', ?_, ?_⟩
  · intro ω₁ ω₂
    have hlt_iff : shiftRet γ r ω₁ < shiftRet γ r ω₂ ↔ shiftRet γ r' ω₁ < shiftRet γ r' ω₂ :=
      (hlex (1 / 2) hgval (by linarith) ω₁ ω₂).trans (hlex t' ht'_lo ht'_hi ω₁ ω₂).symm
    have hgt_iff : shiftRet γ r ω₂ < shiftRet γ r ω₁ ↔ shiftRet γ r' ω₂ < shiftRet γ r' ω₁ :=
      (hlex (1 / 2) hgval (by linarith) ω₂ ω₁).trans (hlex t' ht'_lo ht'_hi ω₂ ω₁).symm
    rw [← not_lt, ← not_lt]
    exact not_congr hgt_iff
  · rintro ⟨c, hc, k, haff⟩
    have e0 := haff a₀; simp [r, r'] at e0
    have e1 := haff a₁; simp [r, r', h01.symm] at e1
    have e2 := haff a₂; simp [r, r', h02.symm, h12.symm] at e2
    linarith

-- Corollary 3.3 Part 1: Single-state MDPs (|S| = 1), sharp threshold γ = 1/3
theorem corollary33_part1_single_state (M : MDPModel S A) (hcard : Fintype.card S = 1) :
    (1 / 3 ≤ M.γ → ∀ R : Reward S A, M.CardinallyRigid R) ∧
    (M.γ < 1 / 3 → 3 ≤ Fintype.card A → ∃ R : Reward S A, ¬ M.CardinallyRigid R) := by
  haveI : Subsingleton S := Fintype.card_le_one_iff_subsingleton.1 hcard.le
  rcases M.hS0 with ⟨s0, hs0⟩
  have hS_eq : ∀ s : S, s = s0 := fun s => Subsingleton.elim s s0
  have hE_all : ∀ e : Edge S A, e ∈ M.E := by
    intro ⟨s1, a, s2⟩
    obtain ⟨s', hs'⟩ := M.hTot s1 a
    rwa [Subsingleton.elim s' s2] at hs'
  have htraj_bij : ∀ ω : ℕ → A, (fun t => (s0, ω t, s0)) ∈ M.Xi := fun ω =>
    Set.mem_biUnion hs0 ⟨fun _ => hE_all _, rfl, fun _ => rfl⟩
  have htraj_eq : ∀ ξ ∈ M.Xi, ξ = fun t => (s0, (ξ t).2.1, s0) := by
    intro ξ _
    funext t
    cases h : ξ t with
    | mk s1 p =>
        cases p with
        | mk a s2 =>
            simp [hS_eq s1, hS_eq s2]
  constructor
  · intro hγ13 R
    ext R'
    constructor
    · intro hord
      let r : A → ℝ := fun a => R (s0, a, s0)
      let r' : A → ℝ := fun a => R' (s0, a, s0)
      have hshift_ord : ∀ ω₁ ω₂ : ℕ → A,
          shiftRet M.γ r ω₁ ≤ shiftRet M.γ r ω₂ ↔ shiftRet M.γ r' ω₁ ≤ shiftRet M.γ r' ω₂ := by
        intro ω₁ ω₂
        exact hord (fun t => (s0, ω₁ t, s0)) (htraj_bij ω₁) (fun t => (s0, ω₂ t, s0)) (htraj_bij ω₂)
      haveI : Nonempty A := M.hA
      obtain ⟨c, k, hc, haff⟩ := full_shift_rigidity_ge_third hγ13 M.hγ1 hshift_ord
      refine ⟨c, hc, R' - c • R, ?_, by ext e; simp⟩
      rw [M.V0_eq_potentialShift]
      refine ⟨fun _ => -k / (1 - M.γ), -k / (1 - M.γ), fun _ _ => rfl, fun e _ => ?_⟩
      have he_eq : e = (s0, e.2.1, s0) := by
        cases e with | mk s1 p => cases p with | mk a s2 => simp [hS_eq s1, hS_eq s2]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [he_eq]
      have h1 := haff e.2.1
      simp only [r, r'] at h1
      have h1m : 1 - M.γ ≠ 0 := (sub_pos.2 M.hγ1).ne'
      rw [h1]
      field_simp [h1m]
      ring
    · exact fun h => M.cardinalOrbit_subset_equivClass R h
  · intro hγlt hA3
    obtain ⟨r, r', hshift_ord, hnotaff⟩ := full_shift_nonrigid_lt_third hA3 M.hγ0 hγlt
    let R : Reward S A := fun e => r e.2.1
    let R' : Reward S A := fun e => r' e.2.1
    refine ⟨R, fun hrig => ?_⟩
    have hord : M.OrdEquiv R R' := by
      intro ξ hξ ζ hζ
      rw [htraj_eq ξ hξ, htraj_eq ζ hζ]
      exact hshift_ord (fun t => (ξ t).2.1) (fun t => (ζ t).2.1)
    have horb : R' ∈ M.CardinalOrbit R := hrig ▸ hord
    rcases horb with ⟨c, hc, ΔR, hΔR, hEq⟩
    rw [M.V0_eq_potentialShift] at hΔR
    rcases hΔR with ⟨Φ, k, hk, hpot⟩
    apply hnotaff
    refine ⟨c, hc, (M.γ - 1) * k, fun a => ?_⟩
    have he : (s0, a, s0) ∈ M.Efeas := ⟨hE_all _, M.S0_subset_Sfeas hs0⟩
    have h1 := congrFun hEq (s0, a, s0)
    simp only [R, R', Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
    rw [hpot (s0, a, s0) he, hk s0 hs0] at h1
    linarith

-- Corollary 3.3 Part 2: Complete-graph MDPs within R_SI, sharp threshold γ = 1/3
theorem corollary33_part2_complete_graph_SI (M : MDPModel S A)
    (hS0 : M.S0 = Set.univ) (hE : M.E = Set.univ) :
    (1 / 3 ≤ M.γ → ∀ R : Reward S A, IsSuccIndep R →
      { R' | M.OrdEquiv R R' ∧ IsSuccIndep R' } =
        { R' | ∃ c > 0, ∃ k : ℝ, ∀ e : Edge S A, R' e = c * R e + k }) ∧
    (M.γ < 1 / 3 → 3 ≤ Fintype.card (S × A) →
      ∃ R : Reward S A, IsSuccIndep R ∧
        ∃ R' : Reward S A, IsSuccIndep R' ∧ M.OrdEquiv R R' ∧
          ¬ ∃ c > 0, ∃ k : ℝ, ∀ e : Edge S A, R' e = c * R e + k) := by
  haveI : Nonempty S := ⟨M.hS0.some⟩
  haveI : Nonempty A := M.hA
  -- Bijection between sequences ω : ℕ → S × A and trajectories in M.Xi (for SI rewards)
  let mkTraj : (ℕ → S × A) → (ℕ → Edge S A) := fun ω t => ((ω t).1, (ω t).2, (ω (t + 1)).1)
  have hmk_Xi : ∀ ω : ℕ → S × A, mkTraj ω ∈ M.Xi := fun ω =>
    Set.mem_biUnion (hS0.symm ▸ Set.mem_univ (ω 0).1)
      ⟨fun _ => hE.symm ▸ Set.mem_univ _, rfl, fun _ => rfl⟩
  have hret_SI : ∀ (R : Reward S A), IsSuccIndep R → ∀ (ω : ℕ → S × A),
      M.ret R (mkTraj ω) = shiftRet M.γ (fun p : S × A => R (p.1, p.2, p.1)) ω := by
    intro R hSI ω
    unfold ret shiftRet
    congr 1; funext t
    rw [hSI (ω t).1 (ω t).2 (ω (t + 1)).1 (ω t).1]
  have hret_SI_traj : ∀ (R : Reward S A), IsSuccIndep R → ∀ (ξ : ℕ → Edge S A),
      M.ret R ξ = shiftRet M.γ (fun p : S × A => R (p.1, p.2, p.1)) (fun t => ((ξ t).1, (ξ t).2.1)) := by
    intro R hSI ξ
    unfold ret shiftRet
    congr 1; funext t
    rw [hSI (ξ t).1 (ξ t).2.1 (ξ t).2.2 (ξ t).1]
  constructor
  · intro hγ13 R hSI
    ext R'
    constructor
    · rintro ⟨hord, hSI'⟩
      let r : S × A → ℝ := fun p => R (p.1, p.2, p.1)
      let r' : S × A → ℝ := fun p => R' (p.1, p.2, p.1)
      have hshift_ord : ∀ ω₁ ω₂ : ℕ → S × A,
          shiftRet M.γ r ω₁ ≤ shiftRet M.γ r ω₂ ↔ shiftRet M.γ r' ω₁ ≤ shiftRet M.γ r' ω₂ := by
        intro ω₁ ω₂
        rw [← hret_SI R hSI ω₁, ← hret_SI R hSI ω₂, ← hret_SI R' hSI' ω₁, ← hret_SI R' hSI' ω₂]
        exact hord (mkTraj ω₁) (hmk_Xi ω₁) (mkTraj ω₂) (hmk_Xi ω₂)
      obtain ⟨c, k, hc, haff⟩ := full_shift_rigidity_ge_third hγ13 M.hγ1 hshift_ord
      refine ⟨c, hc, k, fun ⟨s, a, s'⟩ => ?_⟩
      rw [hSI' s a s' s, hSI s a s' s]
      exact haff (s, a)
    · rintro ⟨c, hc, k, haff⟩
      refine ⟨?_, ?_⟩
      · have hconst_V0 : (fun _ : Edge S A => k) ∈ M.V0 := by
          rw [M.V0_eq_potentialShift]
          refine ⟨fun _ => -k / (1 - M.γ), -k / (1 - M.γ), fun _ _ => rfl, fun _ _ => ?_⟩
          have h1m : 1 - M.γ ≠ 0 := (sub_pos.2 M.hγ1).ne'
          field_simp [h1m]; ring
        have horb : R' ∈ M.CardinalOrbit R := ⟨c, hc, fun _ => k, hconst_V0, by ext e; exact haff e⟩
        exact M.cardinalOrbit_subset_equivClass R horb
      · intro s a s' s''
        rw [haff (s, a, s'), haff (s, a, s''), hSI s a s' s'']
  · intro hγlt hcard3
    obtain ⟨r, r', hshift_ord, hnotaff⟩ := full_shift_nonrigid_lt_third hcard3 M.hγ0 hγlt
    let R : Reward S A := fun e => r (e.1, e.2.1)
    let R' : Reward S A := fun e => r' (e.1, e.2.1)
    have hSI : IsSuccIndep R := fun _ _ _ _ => rfl
    have hSI' : IsSuccIndep R' := fun _ _ _ _ => rfl
    refine ⟨R, hSI, R', hSI', ?_, ?_⟩
    · intro ξ _ ζ _
      rw [hret_SI_traj R hSI ξ, hret_SI_traj R hSI ζ,
          hret_SI_traj R' hSI' ξ, hret_SI_traj R' hSI' ζ]
      exact hshift_ord (fun t => ((ξ t).1, (ξ t).2.1)) (fun t => ((ζ t).1, (ζ t).2.1))
    · rintro ⟨c, hc, k, haff⟩
      exact hnotaff ⟨c, hc, k, fun ⟨s, a⟩ => haff (s, a, s)⟩

-- Corollary 3.3 Part 3: Complete-graph MDPs (|S| ≥ 2), R ∈ R_SI in full R: exact threshold γ = 1/2
theorem corollary33_part3_complete_graph_full_iff (M : MDPModel S A)
    (hS0 : M.S0 = Set.univ) (hE : M.E = Set.univ) (hS2 : 2 ≤ Fintype.card S) :
    (∀ R : Reward S A, IsSuccIndep R → M.CardinallyRigid R) ↔ 1 / 2 ≤ M.γ := by
  haveI : Nonempty S := ⟨M.hS0.some⟩
  haveI : Nonempty A := M.hA
  have hSfeas_all : M.Sfeas = Set.univ := by
    ext s; simp only [Set.mem_univ, iff_true]; exact M.S0_subset_Sfeas (hS0.symm ▸ Set.mem_univ s)
  have hEfeas_all : M.Efeas = Set.univ := by
    ext e; simp [Efeas, hE, hSfeas_all]
  constructor
  · intro hall
    by_contra hlt
    push_neg at hlt
    have h1lt : 1 < (Finset.univ : Finset S).card := by simpa [Finset.card_univ] using hS2
    obtain ⟨s0, _, s1, _, h01⟩ := Finset.one_lt_card.1 h1lt
    let R : Reward S A := fun e => if e.1 = s1 then 1 else 0
    have hSI : IsSuccIndep R := fun _ _ _ _ => rfl
    let δ : ℝ := (1 - 2 * M.γ) / (2 * (1 - M.γ))
    have h1m : 0 < 1 - M.γ := sub_pos.2 M.hγ1
    have hδ_pos : 0 < δ := div_pos (by linarith) (by linarith)
    let Φ : S → ℝ := fun s => if s = s1 then δ else 0
    let R' : Reward S A := fun e => R e + M.γ * Φ e.2.2 - Φ e.1
    have hret_R' : ∀ (s : S) (η : ℕ → Edge S A), η ∈ M.XiFrom s → M.ret R' η = M.ret R η - Φ s := by
      intro s η hη
      have htel := M.ret_potential_telescope Φ (R := R' - R) hη fun t => by
        simp only [Pi.sub_apply, R']; ring
      rw [M.ret_sub] at htel
      linarith
    have hret_bd : ∀ η : ℕ → Edge S A, 0 ≤ M.ret R η ∧ M.ret R η ≤ 1 / (1 - M.γ) := by
      intro η
      have h01' : ∀ t, 0 ≤ R (η t) ∧ R (η t) ≤ 1 := fun t => by dsimp [R]; split_ifs <;> norm_num
      have hsum := M.summable_geom_mul_reward R η
      have hgeom := summable_geometric_of_lt_one M.hγ0.le M.hγ1
      refine ⟨tsum_nonneg fun t => mul_nonneg (pow_nonneg M.hγ0.le t) (h01' t).1, ?_⟩
      calc M.ret R η
          ≤ ∑' t : ℕ, M.γ ^ t := Summable.tsum_le_tsum
            (fun t => by have := (h01' t).2; have hp := pow_nonneg M.hγ0.le t; nlinarith)
            hsum hgeom
        _ = (1 - M.γ)⁻¹ := tsum_geometric_of_lt_one M.hγ0.le M.hγ1
        _ = 1 / (1 - M.γ) := by ring
    have hret_state_bd : ∀ (s : S) (η : ℕ → Edge S A), η ∈ M.XiFrom s →
        (s ≠ s1 → 0 ≤ M.ret R η ∧ M.ret R η ≤ M.γ / (1 - M.γ)) ∧
        (s = s1 → 1 ≤ M.ret R η ∧ M.ret R η ≤ 1 / (1 - M.γ)) := by
      intro s η hη
      have hsplit : M.ret R η = R (η 0) + M.γ * M.ret R (trajTail 1 η) := by
        conv_lhs => rw [← trajCons_trajTail_one η, M.ret_cons]
      have htb := hret_bd (trajTail 1 η)
      constructor
      · intro hne
        have hR0 : R (η 0) = 0 := by simp [R, hη.2.1, hne]
        rw [hsplit, hR0, zero_add]
        refine ⟨mul_nonneg M.hγ0.le htb.1, ?_⟩
        calc M.γ * M.ret R (trajTail 1 η)
            ≤ M.γ * (1 / (1 - M.γ)) := mul_le_mul_of_nonneg_left htb.2 M.hγ0.le
          _ = M.γ / (1 - M.γ) := by ring
      · intro heq
        have hR0 : R (η 0) = 1 := by simp [R, hη.2.1, heq]
        rw [hsplit, hR0]
        refine ⟨by nlinarith [M.hγ0, htb.1], ?_⟩
        calc 1 + M.γ * M.ret R (trajTail 1 η)
            ≤ 1 + M.γ * (1 / (1 - M.γ)) := by nlinarith [M.hγ0, htb.2]
          _ = 1 / (1 - M.γ) := by field_simp [h1m.ne']; ring
    have hsep : M.γ / (1 - M.γ) < 1 - δ := by
      have hdiff : (1 - δ) - M.γ / (1 - M.γ) = (1 - 2 * M.γ) / (2 * (1 - M.γ)) := by
        simp only [δ]; field_simp [h1m.ne']; ring
      have hpos : 0 < (1 - 2 * M.γ) / (2 * (1 - M.γ)) := div_pos (by linarith) (by linarith)
      linarith
    have hord : M.OrdEquiv R R' := by
      intro ξ hξ ζ hζ
      rcases Set.mem_iUnion₂.1 hξ with ⟨u1, _, hξ1⟩
      rcases Set.mem_iUnion₂.1 hζ with ⟨u2, _, hζ2⟩
      rw [hret_R' u1 ξ hξ1, hret_R' u2 ζ hζ2]
      have hb1 := hret_state_bd u1 ξ hξ1
      have hb2 := hret_state_bd u2 ζ hζ2
      by_cases h1 : u1 = s1 <;> by_cases h2 : u2 = s1
      · simp only [Φ, h1, h2, ↓reduceIte]
        constructor <;> intro h <;> linarith
      · have a1 := hb1.2 h1; have a2 := hb2.1 h2
        simp only [Φ, h1, h2, ↓reduceIte, sub_zero]
        constructor <;> intro h <;> linarith
      · have a1 := hb1.1 h1; have a2 := hb2.2 h2
        simp only [Φ, h1, h2, ↓reduceIte, sub_zero]
        constructor <;> intro _ <;> linarith
      · simp only [Φ, h1, h2, ↓reduceIte, sub_zero]
    have horb : R' ∈ M.CardinalOrbit R := (hall R hSI) ▸ hord
    rcases horb with ⟨c, hc, ΔR, hΔR, hEq⟩
    rw [M.V0_eq_potentialShift] at hΔR
    rcases hΔR with ⟨Φ0, k, hk, hpot⟩
    have hret_lin : ∀ ξ ∈ M.Xi, M.ret R' ξ = c * M.ret R ξ - k := by
      intro ξ hξ
      rcases Set.mem_iUnion₂.1 hξ with ⟨u, hu, hξu⟩
      have htel := M.ret_potential_telescope Φ0 hξu
        (fun t => hpot (ξ t) (hEfeas_all.symm ▸ Set.mem_univ _))
      rw [hk u hu] at htel
      have h1 : M.ret R' ξ = c * M.ret R ξ + M.ret ΔR ξ := by rw [hEq, M.ret_add, M.ret_smul]
      linarith
    let a := Classical.choice M.hA
    let ξ0 : ℕ → Edge S A := fun _ => (s0, a, s0)
    let ξ1 : ℕ → Edge S A := fun _ => (s1, a, s1)
    let ξ2 : ℕ → Edge S A := trajCons (s0, a, s1) (fun _ => (s1, a, s1))
    have hξ0 : ξ0 ∈ M.XiFrom s0 := ⟨fun _ => hE.symm ▸ Set.mem_univ _, rfl, fun _ => rfl⟩
    have hξ1 : ξ1 ∈ M.XiFrom s1 := ⟨fun _ => hE.symm ▸ Set.mem_univ _, rfl, fun _ => rfl⟩
    have hξ2 : ξ2 ∈ M.XiFrom s0 := M.trajCons_mem_XiFrom (hE.symm ▸ Set.mem_univ _) hξ1
    have r0 : M.ret R ξ0 = 0 := by rw [M.ret_const_edge]; simp [R, h01]
    have r1 : M.ret R ξ1 = 1 / (1 - M.γ) := by rw [M.ret_const_edge]; simp [R]
    have r2 : M.ret R ξ2 = M.γ / (1 - M.γ) := by
      rw [M.ret_cons, M.ret_const_edge]; simp [R, h01]; ring
    have e0 := hret_lin ξ0 (Set.mem_biUnion (hS0.symm ▸ Set.mem_univ _) hξ0)
    have e1 := hret_lin ξ1 (Set.mem_biUnion (hS0.symm ▸ Set.mem_univ _) hξ1)
    have e2 := hret_lin ξ2 (Set.mem_biUnion (hS0.symm ▸ Set.mem_univ _) hξ2)
    rw [hret_R' s0 ξ0 hξ0, r0] at e0
    rw [hret_R' s1 ξ1 hξ1, r1] at e1
    rw [hret_R' s0 ξ2 hξ2, r2] at e2
    simp only [Φ, h01, ↓reduceIte, sub_zero] at e0 e1 e2
    have hk0 : k = 0 := by linarith
    have hγdiv_pos : 0 < M.γ / (1 - M.γ) := div_pos M.hγ0 h1m
    have hc1 : c = 1 := by
      rw [hk0, sub_zero] at e2
      have hmul : (c - 1) * (M.γ / (1 - M.γ)) = 0 := by linarith
      linarith [(mul_eq_zero.1 hmul).resolve_right hγdiv_pos.ne']
    rw [hc1, hk0] at e1
    linarith
  · intro hγhalf R hSI
    let r : S × A → ℝ := fun p => R (p.1, p.2, p.1)
    obtain ⟨pmin, _, hpmin⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
    obtain ⟨pmax, _, hpmax⟩ := Finset.exists_max_image Finset.univ r Finset.univ_nonempty
    by_cases hconst : r pmin = r pmax
    · -- Constant reward lies in V0, so EquivClass R = V0 = CardinalOrbit R
      have hRV0 : R ∈ M.V0 := by
        rw [M.V0_eq_potentialShift]
        refine ⟨fun _ => -r pmin / (1 - M.γ), -r pmin / (1 - M.γ), fun _ _ => rfl, fun ⟨s, a, s'⟩ _ => ?_⟩
        have hRa : R (s, a, s') = r pmin := by
          rw [hSI s a s' s]
          exact le_antisymm ((hpmax (s, a) (Finset.mem_univ _)).trans hconst.symm.le)
            (hpmin (s, a) (Finset.mem_univ _))
        rw [hRa]
        have h1m : 1 - M.γ ≠ 0 := (sub_pos.2 M.hγ1).ne'
        field_simp [h1m]; ring
      ext R'
      constructor
      · intro hord
        have hR'V0 : R' ∈ M.V0 := by
          rw [M.V0_eq_equivClass_zero]
          have h0R : M.OrdEquiv 0 R := by
            have := M.V0_eq_equivClass_zero; rw [this] at hRV0; exact hRV0
          exact M.ordEquiv_trans h0R hord
        refine ⟨1, zero_lt_one, R' - R, ?_, by ext e; simp⟩
        intro d hd
        have hsub : rInner (R' - R) d = rInner R' d - rInner R d := by
          simp [rInner, sub_mul, Finset.sum_sub_distrib]
        rw [hsub, hR'V0 d hd, hRV0 d hd, sub_self]
      · exact fun h => M.cardinalOrbit_subset_equivClass R h
    · -- Non-constant R: normalize to [0, 1] and apply greedy binary expansion + Cor. 3.1
      have hlt : r pmin < r pmax := lt_of_le_of_ne (hpmin pmax (Finset.mem_univ _)) hconst
      let Δ := r pmax - r pmin
      have hΔ : 0 < Δ := sub_pos.2 hlt
      let Rn : Reward S A := fun e => (R e - r pmin) / Δ
      have hRn_orb : Rn ∈ M.CardinalOrbit R := by
        refine ⟨Δ⁻¹, inv_pos.2 hΔ, fun _ => -r pmin / Δ, ?_, ?_⟩
        · rw [M.V0_eq_potentialShift]
          refine ⟨fun _ => (r pmin / Δ) / (1 - M.γ), (r pmin / Δ) / (1 - M.γ),
            fun _ _ => rfl, fun _ _ => ?_⟩
          have h1m : 1 - M.γ ≠ 0 := (sub_pos.2 M.hγ1).ne'
          field_simp [h1m, hΔ.ne']; ring
        · ext e; simp [Rn, div_eq_inv_mul]; ring
      have hRn_eq : M.OrdEquiv R Rn := M.cardinalOrbit_subset_equivClass R hRn_orb
      have hSCC_univ : M.IsSCC Set.univ := by
        refine ⟨hSfeas_all ▸ subset_rfl, Set.univ_nonempty, ?_, fun _ _ v _ _ _ => Set.mem_univ v⟩
        intro u _ v _
        let a := Classical.choice M.hA
        exact ReachableIn.step (e := (u, a, v)) (hEfeas_all.symm ▸ Set.mem_univ _)
      have hXiIn_univ : ∀ s : S, M.XiIn Set.univ s = M.XiFrom s := fun s => by
        ext η
        simp [XiIn, XiFrom, IsTrajFrom, EdgeIn, hEfeas_all, hE]
      -- For every s, [rn(s,a), rn(s,a) + γ/(1-γ)] ⊆ Ks Rn s
      have hIcc_Ks : ∀ s : S,
          let a := Classical.choice M.hA
          Set.Icc (Rn (s, a, s)) (Rn (s, a, s) + M.γ / (1 - M.γ)) ⊆ M.Ks Rn s := by
        intro s a x ⟨hxlo, hxhi⟩
        have h1m : 0 < 1 - M.γ := sub_pos.2 M.hγ1
        let y := (x - Rn (s, a, s)) / M.γ
        have hy0 : 0 ≤ y := div_nonneg (sub_nonneg.2 hxlo) M.hγ0.le
        have hy1 : y ≤ 1 / (1 - M.γ) := by
          simp only [y]
          rw [div_le_iff₀ M.hγ0]
          have hrew : 1 / (1 - M.γ) * M.γ = M.γ / (1 - M.γ) := by ring
          linarith
        obtain ⟨b, hb⟩ := greedy_binary_expansion hγhalf M.hγ1 hy0 hy1
        let seqP : ℕ → S × A := fun k => if b k then pmax else pmin
        let tail : ℕ → Edge S A := fun k => ((seqP k).1, (seqP k).2, (seqP (k + 1)).1)
        let η : ℕ → Edge S A := trajCons (s, a, (seqP 0).1) tail
        have htail_Xi : tail ∈ M.XiFrom (seqP 0).1 :=
          ⟨fun _ => hE.symm ▸ Set.mem_univ _, rfl, fun _ => rfl⟩
        have hη_Xi : η ∈ M.XiFrom s := M.trajCons_mem_XiFrom (hE.symm ▸ Set.mem_univ _) htail_Xi
        refine ⟨η, hη_Xi, ?_⟩
        rw [M.ret_cons]
        have hstep0 : Rn (s, a, (seqP 0).1) = Rn (s, a, s) := by
          simp only [Rn, hSI s a (seqP 0).1 s]
        have htail_ret : M.ret Rn tail = y := by
          rw [hb]
          unfold ret
          congr 1; funext k
          dsimp only [tail, seqP, Rn]
          cases b k
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hSI pmin.1 pmin.2 _ pmin.1]
            change M.γ ^ k * ((r pmin - r pmin) / Δ) = M.γ ^ k * 0
            simp
          · simp only [↓reduceIte]
            rw [hSI pmax.1 pmax.2 _ pmax.1]
            change M.γ ^ k * ((r pmax - r pmin) / Δ) = M.γ ^ k * 1
            simp [Δ, div_self hΔ.ne']
        rw [hstep0, htail_ret]
        simp only [y]
        field_simp [M.hγ0.ne']; ring
      -- Every Ks Rn s contains 1, and Set.univ is an interval-SCC for Rn
      have h1_in_Ks : ∀ s : S, (1 : ℝ) ∈ M.Ks Rn s := by
        intro s
        let a := Classical.choice M.hA
        apply hIcc_Ks s
        have h0 : 0 ≤ Rn (s, a, s) :=
          div_nonneg (sub_nonneg.2 (hpmin (s, a) (Finset.mem_univ _))) hΔ.le
        have h1 : Rn (s, a, s) ≤ 1 :=
          (div_le_one hΔ).2 (sub_le_sub_right (hpmax (s, a) (Finset.mem_univ _)) _)
        have hγ_ge1 : (1 : ℝ) ≤ M.γ / (1 - M.γ) := by
          rw [le_div_iff₀ (sub_pos.2 M.hγ1)]; linarith
        exact ⟨h1, by linarith⟩
      have hInt : M.IsIntervalSCC Rn Set.univ := by
        let s := Classical.choice ‹Nonempty S›
        let a := Classical.choice M.hA
        refine ⟨hSCC_univ, s, Set.mem_univ s, Rn (s, a, s), Rn (s, a, s) + M.γ / (1 - M.γ), ?_, ?_⟩
        · have : 0 < M.γ / (1 - M.γ) := div_pos M.hγ0 (sub_pos.2 M.hγ1)
          linarith
        · rw [KC, hXiIn_univ s]
          exact hIcc_Ks s
      have hcov : M.Sfeas ⊆ M.ReachFrom Set.univ := by
        intro s hs
        exact ⟨hs, s, Set.mem_univ s, ReachableIn.refl M.Efeas s⟩
      have hconn : ∀ s1 ∈ M.S0, ∀ s2 ∈ M.S0, Relation.ReflTransGen (M.OverlapRel Rn) s1 s2 := by
        intro s1 hs1 s2 hs2
        exact Relation.ReflTransGen.single ⟨hs1, hs2, 1, h1_in_Ks s1, h1_in_Ks s2⟩
      have hrig_Rn : M.CardinallyRigid Rn := M.corollary31_overlap_connected_rigid hInt hcov hconn
      -- Transfer rigidity from Rn back to R
      ext R'
      constructor
      · intro hord
        have hord' : M.OrdEquiv Rn R' := M.ordEquiv_trans (M.ordEquiv_symm hRn_eq) hord
        have horb' : R' ∈ M.CardinalOrbit Rn := hrig_Rn ▸ hord'
        rcases horb' with ⟨c1, hc1, Δ1, hΔ1, hEq1⟩
        rcases hRn_orb with ⟨c0, hc0, Δ0, hΔ0, hEq0⟩
        refine ⟨c1 * c0, mul_pos hc1 hc0, c1 • Δ0 + Δ1, ?_, ?_⟩
        · intro d hd
          rw [rInner_add_left, rInner_smul_left, hΔ0 d hd, hΔ1 d hd]; ring
        · rw [hEq1, hEq0]
          ext e
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
      · exact fun h => M.cardinalOrbit_subset_equivClass R h

-- ============================================================================
-- Section 16: Corollary 3.4 / Counterexample 3 (Multi-State SCC γ = 1/2 Sharp)
-- ============================================================================

def multiStateSCCMDP (L : ℕ) (hL : 2 ≤ L) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    MDPModel (Fin L) (Fin 3) where
  hA := ⟨0⟩
  S0 := {⟨0, by omega⟩}
  hS0 := ⟨⟨0, by omega⟩, rfl⟩
  E := { e | (e.1.1 = 0 ∧ ((e.2.1 = 0 ∧ e.2.2.1 = 0) ∨
                           (e.2.1 = 1 ∧ e.2.2.1 = 0) ∨
                           (e.2.1 = 2 ∧ e.2.2.1 = 1))) ∨
             (e.1.1 ≠ 0 ∧ e.2.2.1 = (e.1.1 + 1) % L) }
  hTot := by
    intro s a
    by_cases hs : s.1 = 0
    · fin_cases a
      · exact ⟨⟨0, by omega⟩, Or.inl ⟨hs, Or.inl ⟨rfl, rfl⟩⟩⟩
      · exact ⟨⟨0, by omega⟩, Or.inl ⟨hs, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩⟩
      · exact ⟨⟨1, by omega⟩, Or.inl ⟨hs, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩⟩
    · exact ⟨⟨(s.1 + 1) % L, Nat.mod_lt _ (by omega)⟩, Or.inr ⟨hs, rfl⟩⟩
  γ := γ
  hγ0 := hγ0
  hγ1 := hγ1

theorem corollary34_multistate_scc_sharp {γ : ℝ} (hγ0 : 0 < γ) (hγhalf : γ < 1 / 2) :
    ∃ (L : ℕ) (hL : 2 ≤ L),
      let M := multiStateSCCMDP L hL γ hγ0 (by linarith)
      let Rw : ℝ → Reward (Fin L) (Fin 3) := fun w e =>
        if e.1.1 = 0 then (if e.2.1 = 1 then 1 else if e.2.1 = 2 then w else 0) else 0
      M.IsSCC Set.univ ∧
      γ / (1 - γ) < 1 - γ ^ L / (1 - γ) ∧
      (1 / 3 ≤ γ → ∀ w, Set.Icc (-(1 / (1 - γ))) (1 / (1 - γ)) ⊆
        { d | ∃ x ∈ M.KC (Rw w) Set.univ ⟨0, by omega⟩,
              ∃ y ∈ M.KC (Rw w) Set.univ ⟨0, by omega⟩, d = x - y }) ∧
      (∀ w ∈ Set.Ioo (γ / (1 - γ)) (1 - γ ^ L / (1 - γ)),
       ∀ w' ∈ Set.Ioo (γ / (1 - γ)) (1 - γ ^ L / (1 - γ)),
         M.OrdEquiv (Rw w) (Rw w') ∧ (w ≠ w' → Rw w' ∉ M.CardinalOrbit (Rw w))) := by
  have hγ1 : γ < 1 := by linarith
  have h1m : 0 < 1 - γ := sub_pos.2 hγ1
  have h1m2γ : 0 < 1 - 2 * γ := by linarith
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hγ0.le hγ1
  rw [Metric.tendsto_atTop] at hpow
  obtain ⟨N, hN⟩ := hpow (1 - 2 * γ) h1m2γ
  let L := max N 2
  have hL : 2 ≤ L := le_max_right N 2
  have hγL : γ ^ L < 1 - 2 * γ := by
    have := hN L (le_max_left N 2)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hγ0.le L)] at this
  refine ⟨L, hL, ?_⟩
  let M := multiStateSCCMDP L hL γ hγ0 hγ1
  let Rw : ℝ → Reward (Fin L) (Fin 3) := fun w e =>
    if e.1.1 = 0 then (if e.2.1 = 1 then 1 else if e.2.1 = 2 then w else 0) else 0
  let s0 : Fin L := ⟨0, by omega⟩
  -- Helper: step around the cycle 0 -> 1 -> ... -> L-1 -> 0
  have hreach_from0 : ∀ (k : ℕ) (hk : k < L), ReachableIn M.E s0 ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact ReachableIn.refl M.E s0
    | succ m ih =>
        intro hm
        have hprev := ih (by omega)
        by_cases hm0 : m = 0
        · subst hm0
          have he : (s0, (2 : Fin 3), (⟨1, hm⟩ : Fin L)) ∈ M.E :=
            Or.inl ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
          exact hprev.trans (ReachableIn.step he)
        · have he : ((⟨m, by omega⟩ : Fin L), (0 : Fin 3), (⟨m + 1, hm⟩ : Fin L)) ∈ M.E :=
            Or.inr ⟨hm0, (Nat.mod_eq_of_lt hm).symm⟩
          exact hprev.trans (ReachableIn.step he)
  have hSfeas_all : M.Sfeas = Set.univ := by
    ext s
    simp only [Set.mem_univ, iff_true]
    exact ⟨s0, rfl, hreach_from0 s.1 s.2⟩
  have hEfeas_eq : M.Efeas = M.E := by
    ext e; simp [Efeas, hSfeas_all]
  have hreach_to0 : ∀ (k : ℕ) (hk : k < L), ReachableIn M.E ⟨k, hk⟩ s0 := by
    intro k hk
    have haux : ∀ d : ℕ, ∀ (j : ℕ) (hj : j < L), L - j = d → ReachableIn M.E ⟨j, hj⟩ s0 := by
      intro d
      induction d with
      | zero => intro j hj hd; omega
      | succ d' ih =>
          intro j hj hd
          by_cases hj0 : j = 0
          · subst hj0; exact ReachableIn.refl M.E s0
          · by_cases hlast : j + 1 = L
            · have he : ((⟨j, hj⟩ : Fin L), (0 : Fin 3), s0) ∈ M.E :=
                Or.inr ⟨hj0, by simp [s0, hlast]⟩
              exact ReachableIn.step he
            · have hlt : j + 1 < L := by omega
              have he : ((⟨j, hj⟩ : Fin L), (0 : Fin 3), (⟨j + 1, hlt⟩ : Fin L)) ∈ M.E :=
                Or.inr ⟨hj0, (Nat.mod_eq_of_lt hlt).symm⟩
              exact (ReachableIn.step he).trans (ih (j + 1) hlt (by omega))
    exact haux (L - k) k hk rfl
  haveI : Nonempty (Fin L) := ⟨s0⟩
  have hSCC : M.IsSCC Set.univ := by
    refine ⟨hSfeas_all ▸ subset_rfl, Set.univ_nonempty, ?_, fun _ _ v _ _ _ => Set.mem_univ v⟩
    intro u _ v _
    rw [hEfeas_eq]
    exact (hreach_to0 u.1 u.2).trans (hreach_from0 v.1 v.2)
  have hgap_nonempty : γ / (1 - γ) < 1 - γ ^ L / (1 - γ) := by
    have : (1 - γ ^ L / (1 - γ)) - γ / (1 - γ) = (1 - 2 * γ - γ ^ L) / (1 - γ) := by
      field_simp [h1m.ne']; ring
    have hpos : 0 < (1 - 2 * γ - γ ^ L) / (1 - γ) := div_pos (by linarith) h1m
    linarith
  have hEdgeIn_univ : M.EdgeIn Set.univ = M.E := by
    ext e; simp [EdgeIn, hEfeas_eq]
  -- Part 1: difference set contains [-1/(1-γ), 1/(1-γ)] when γ ≥ 1/3
  have hdiff_Icc : 1 / 3 ≤ γ → ∀ w, Set.Icc (-(1 / (1 - γ))) (1 / (1 - γ)) ⊆
      { d | ∃ x ∈ M.KC (Rw w) Set.univ s0, ∃ y ∈ M.KC (Rw w) Set.univ s0, d = x - y } := by
    intro hγ13 w d ⟨hd0, hd1⟩
    obtain ⟨u, v, huv⟩ := signed_digit_expansion hγ13 hγ1 hd0 hd1
    let η₁ : ℕ → Edge (Fin L) (Fin 3) := fun t => (s0, if u t then 1 else 0, s0)
    let η₂ : ℕ → Edge (Fin L) (Fin 3) := fun t => (s0, if v t then 1 else 0, s0)
    have hη₁ : η₁ ∈ M.XiIn Set.univ s0 := by
      rw [XiIn, hEdgeIn_univ]
      refine ⟨fun t => ?_, rfl, fun _ => rfl⟩
      dsimp only [η₁]
      cases hu : u t
      · exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    have hη₂ : η₂ ∈ M.XiIn Set.univ s0 := by
      rw [XiIn, hEdgeIn_univ]
      refine ⟨fun t => ?_, rfl, fun _ => rfl⟩
      dsimp only [η₂]
      cases hv : v t
      · exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    refine ⟨M.ret (Rw w) η₁, ⟨η₁, hη₁, rfl⟩, M.ret (Rw w) η₂, ⟨η₂, hη₂, rfl⟩, ?_⟩
    rw [huv]
    unfold ret
    rw [← (M.summable_geom_mul_reward (Rw w) η₁).tsum_sub (M.summable_geom_mul_reward (Rw w) η₂)]
    congr 1; funext t
    change γ ^ t * ((if u t then 1 else 0) - (if v t then 1 else 0)) =
      γ ^ t * Rw w (η₁ t) - γ ^ t * Rw w (η₂ t)
    dsimp only [η₁, η₂, Rw, s0]
    cases hu : u t <;> cases hv : v t <;> simp
  -- Helper: return bounds and cycle traversal for w ∈ (γ/(1-γ), 1 - γ^L/(1-γ))
  have hret_bounds : ∀ (w : ℝ), γ / (1 - γ) < w → w < 1 - γ ^ L / (1 - γ) →
      ∀ η ∈ M.XiFrom s0, 0 ≤ M.ret (Rw w) η ∧ M.ret (Rw w) η ≤ 1 / (1 - γ) := by
    intro w hwlo hwhi η _
    have h0w : 0 < w := lt_trans (div_pos hγ0 h1m) hwlo
    have hw1 : w < 1 := by
      have : 0 < γ ^ L / (1 - γ) := div_pos (pow_pos hγ0 L) h1m
      linarith
    have h01 : ∀ t, 0 ≤ Rw w (η t) ∧ Rw w (η t) ≤ 1 := fun t => by
      dsimp only [Rw]
      split_ifs <;> constructor <;> linarith
    have hsum := M.summable_geom_mul_reward (Rw w) η
    have hgeom := summable_geometric_of_lt_one hγ0.le hγ1
    refine ⟨tsum_nonneg fun t => mul_nonneg (pow_nonneg hγ0.le t) (h01 t).1, ?_⟩
    calc M.ret (Rw w) η
        ≤ ∑' t : ℕ, γ ^ t := Summable.tsum_le_tsum
          (fun t => by have hp := pow_nonneg hγ0.le t; have h2 := (h01 t).2; change γ ^ t * Rw w (η t) ≤ γ ^ t; nlinarith)
          hsum hgeom
      _ = (1 - γ)⁻¹ := tsum_geometric_of_lt_one hγ0.le hγ1
      _ = 1 / (1 - γ) := by ring
  -- Helper: when η ∈ XiFrom s0 takes action 2 at step 0, steps 1..L-1 have state j ≠ 0 and step L is back at s0
  have hcycle_action2 : ∀ {η : ℕ → Edge (Fin L) (Fin 3)}, η ∈ M.XiFrom s0 → (η 0).2.1 = 2 →
      (∀ j, 1 ≤ j → j < L → (η j).1.1 = j) ∧ (η L).1 = s0 := by
    intro η hη ha2
    have h1 : (η 1).1.1 = 1 := by
      have h0 : (η 0).1.1 = 0 := congrArg Fin.val hη.2.1
      have hlink := congrArg Fin.val (hη.2.2 0)
      rcases hη.1 0 with ⟨_, ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, htgt⟩⟩ | ⟨hne, _⟩
      · exact absurd (ha2.symm.trans h) (by decide)
      · exact absurd (ha2.symm.trans h) (by decide)
      · exact hlink.symm.trans htgt
      · exact absurd h0 hne
    have hstep : ∀ j, 1 ≤ j → j < L → (η j).1.1 = j := by
      intro j
      induction j with
      | zero => intro h1'; omega
      | succ m ih =>
          intro _ hm
          by_cases hm0 : m = 0
          · subst hm0; exact h1
          · have hm_eq : (η m).1.1 = m := ih (by omega) (by omega)
            have hlink := congrArg Fin.val (hη.2.2 m)
            rcases hη.1 m with ⟨hz, _⟩ | ⟨_, htgt⟩
            · omega
            · rw [← hlink, htgt, hm_eq, Nat.mod_eq_of_lt hm]
    refine ⟨hstep, ?_⟩
    apply Fin.ext
    have hm_eq : (η (L - 1)).1.1 = L - 1 := hstep (L - 1) (by omega) (by omega)
    have hlink := congrArg Fin.val (hη.2.2 (L - 1))
    have hL_eq : L - 1 + 1 = L := by omega
    rw [hL_eq] at hlink
    rcases hη.1 (L - 1) with ⟨hz, _⟩ | ⟨_, htgt⟩
    · omega
    · rw [← hlink, htgt, hm_eq, hL_eq, Nat.mod_self]
  have hret_action_bands : ∀ (w : ℝ), γ / (1 - γ) < w → w < 1 - γ ^ L / (1 - γ) →
      ∀ η ∈ M.XiFrom s0,
        ((η 0).2.1 = 0 → M.ret (Rw w) η ≤ γ / (1 - γ)) ∧
        ((η 0).2.1 = 2 → w ≤ M.ret (Rw w) η ∧ M.ret (Rw w) η ≤ w + γ ^ L / (1 - γ)) ∧
        ((η 0).2.1 = 1 → 1 ≤ M.ret (Rw w) η) := by
    intro w hwlo hwhi η hη
    have h0 : (η 0).1.1 = 0 := congrArg Fin.val hη.2.1
    have hsplit1 : M.ret (Rw w) η = Rw w (η 0) + γ * M.ret (Rw w) (trajTail 1 η) := by
      conv_lhs => rw [← trajCons_trajTail_one η, M.ret_cons]
      rfl
    refine ⟨?_, ?_, ?_⟩
    · intro ha0
      have htgt0 : (η 1).1 = s0 := by
        apply Fin.ext
        have hlink := congrArg Fin.val (hη.2.2 0)
        rcases hη.1 0 with ⟨_, ⟨_, htgt⟩ | ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨hne, _⟩
        · simpa [s0] using hlink.symm.trans htgt
        · exact absurd (ha0.symm.trans h) (by decide)
        · exact absurd (ha0.symm.trans h) (by decide)
        · exact absurd h0 hne
      have htail : trajTail 1 η ∈ M.XiFrom s0 := by
        have ht := M.trajTail_mem_XiFrom hη 1; rwa [htgt0] at ht
      have hbd := (hret_bounds w hwlo hwhi _ htail).2
      have hR0 : Rw w (η 0) = 0 := by simp [Rw, h0, ha0]
      rw [hsplit1, hR0, zero_add]
      calc γ * M.ret (Rw w) (trajTail 1 η)
          ≤ γ * (1 / (1 - γ)) := mul_le_mul_of_nonneg_left hbd hγ0.le
        _ = γ / (1 - γ) := by ring
    · intro ha2
      have ⟨hmid, hback⟩ := hcycle_action2 hη ha2
      have htail : trajTail L η ∈ M.XiFrom s0 := by
        have ht := M.trajTail_mem_XiFrom hη L; rwa [hback] at ht
      have hbd := hret_bounds w hwlo hwhi _ htail
      have hret_L : M.ret (Rw w) η = w + γ ^ L * M.ret (Rw w) (trajTail L η) := by
        rw [M.ret_split (Rw w) L η]
        simp only [pathMap, trajTake_length]
        have hpre : M.pathRet (Rw w) (trajTake L η) = w := by
          have hpath_sum : ∀ k : ℕ, ∀ ξ : ℕ → Edge (Fin L) (Fin 3),
              M.pathRet (Rw w) (trajTake k ξ) = ∑ j ∈ Finset.range k, γ ^ j * Rw w (ξ j) := by
            intro k
            induction k with
            | zero => intro ξ; simp [trajTake_zero, pathRet]
            | succ m ih =>
                intro ξ
                rw [trajTake_succ, pathRet, ih (trajTail 1 ξ), Finset.sum_range_succ']
                simp only [pow_zero, one_mul, trajTail, Finset.mul_sum]
                have heq_sum : (∑ x ∈ Finset.range m, M.γ * (γ ^ x * Rw w (ξ (x + 1)))) =
                    ∑ x ∈ Finset.range m, γ ^ (x + 1) * Rw w (ξ (x + 1)) := by
                  refine Finset.sum_congr rfl fun x _ => ?_
                  change γ * (γ ^ x * Rw w (ξ (x + 1))) = γ ^ (x + 1) * Rw w (ξ (x + 1))
                  rw [pow_succ']; ring
                rw [heq_sum, add_comm]
          rw [hpath_sum L η, Finset.sum_eq_single 0]
          · simp [Rw, h0, ha2]
          · intro j hj hne
            have hj_lt : j < L := Finset.mem_range.1 hj
            have hst := hmid j (by omega) hj_lt
            simp [Rw, hst, hne]
          · intro h0mem; exact (h0mem (Finset.mem_range.2 (by omega))).elim
        rw [hpre]
        rfl
      rw [hret_L]
      refine ⟨by nlinarith [pow_pos hγ0 L, hbd.1], ?_⟩
      calc w + γ ^ L * M.ret (Rw w) (trajTail L η)
          ≤ w + γ ^ L * (1 / (1 - γ)) := by nlinarith [pow_pos hγ0 L, hbd.2]
        _ = w + γ ^ L / (1 - γ) := by ring
    · intro ha1
      have htgt0 : (η 1).1 = s0 := by
        apply Fin.ext
        have hlink := congrArg Fin.val (hη.2.2 0)
        rcases hη.1 0 with ⟨_, ⟨h, _⟩ | ⟨_, htgt⟩ | ⟨h, _⟩⟩ | ⟨hne, _⟩
        · exact absurd (ha1.symm.trans h) (by decide)
        · simpa [s0] using hlink.symm.trans htgt
        · exact absurd (ha1.symm.trans h) (by decide)
        · exact absurd h0 hne
      have htail : trajTail 1 η ∈ M.XiFrom s0 := by
        have ht := M.trajTail_mem_XiFrom hη 1; rwa [htgt0] at ht
      have hbd := (hret_bounds w hwlo hwhi _ htail).1
      have hR0 : Rw w (η 0) = 1 := by simp [Rw, h0, ha1]
      rw [hsplit1, hR0]
      nlinarith [hγ0, hbd]
  -- Comparing two trajectories starting at s0 across all w, w' in the open interval
  have hlt_transfer : ∀ (w w' : ℝ),
      w ∈ Set.Ioo (γ / (1 - γ)) (1 - γ ^ L / (1 - γ)) →
      w' ∈ Set.Ioo (γ / (1 - γ)) (1 - γ ^ L / (1 - γ)) →
      ∀ ξ ∈ M.XiFrom s0, ∀ ζ ∈ M.XiFrom s0,
        M.ret (Rw w) ξ < M.ret (Rw w) ζ → M.ret (Rw w') ξ < M.ret (Rw w') ζ := by
    intro w w' ⟨hwlo, hwhi⟩ ⟨hw'lo, hw'hi⟩ ξ hξ ζ hζ hlt
    -- Define predicate: ξ and ζ disagree at step t while both are at s0, with identical rewards before t
    have hex_diff : ∃ t : ℕ, (ξ t).1 = s0 ∧ (ζ t).1 = s0 ∧ (ξ t).2.1 ≠ (ζ t).2.1 ∧
        (∀ j < t, ∀ u : ℝ, Rw u (ξ j) = Rw u (ζ j)) := by
      by_contra hnone
      push_neg at hnone
      -- By strong induction on t: both have identical state-0 membership and identical rewards at every t!
      have hsync : ∀ t : ℕ, ((ξ t).1 = s0 ∧ (ζ t).1 = s0 → (ξ t).2.1 = (ζ t).2.1) ∧
          (∀ j < t, ∀ u : ℝ, Rw u (ξ j) = Rw u (ζ j)) ∧ ((ξ t).1 = s0 ↔ (ζ t).1 = s0) := by
        intro t
        -- Better: prove by strong induction that for all t:
        --   (1) (ξ t).1.1 = (ζ t).1.1, and
        --   (2) ∀ u, Rw u (ξ t) = Rw u (ζ t)
        have hstrong : ∀ m : ℕ, (ξ m).1.1 = (ζ m).1.1 ∧ ∀ u : ℝ, Rw u (ξ m) = Rw u (ζ m) := by
          intro m
          induction m using Nat.strong_induction_on with
          | h m ihm =>
            have hst_eq : (ξ m).1.1 = (ζ m).1.1 := by
              cases m with
              | zero => rw [hξ.2.1, hζ.2.1]
              | succ k =>
                  have hprev := (ihm k (Nat.lt_succ_self k)).1
                  have hlk1 := congrArg Fin.val (hξ.2.2 k)
                  have hlk2 := congrArg Fin.val (hζ.2.2 k)
                  by_cases hk0 : (ξ k).1.1 = 0
                  · have hk0' : (ζ k).1.1 = 0 := hprev.symm.trans hk0
                    have haeq : (ξ k).2.1 = (ζ k).2.1 := by
                      by_contra hane
                      rcases hnone k (Fin.ext hk0) (Fin.ext hk0') hane with ⟨j, hj, u, hne'⟩
                      exact hne' ((ihm j (lt_trans hj (Nat.lt_succ_self k))).2 u)
                    rcases hξ.1 k with ⟨_, ⟨h1, t1⟩ | ⟨h1, t1⟩ | ⟨h1, t1⟩⟩ | ⟨hne, _⟩ <;>
                    rcases hζ.1 k with ⟨_, ⟨h2, t2⟩ | ⟨h2, t2⟩ | ⟨h2, t2⟩⟩ | ⟨hne', _⟩
                    all_goals
                      try exact absurd hk0 hne
                      try exact absurd hk0' hne'
                      try exact absurd (h1.symm.trans (haeq.trans h2)) (by decide)
                      try omega
                  · have hk0' : (ζ k).1.1 ≠ 0 := fun h => hk0 (hprev.trans h)
                    rcases hξ.1 k with ⟨hz, _⟩ | ⟨_, t1⟩
                    · exact absurd hz hk0
                    · rcases hζ.1 k with ⟨hz', _⟩ | ⟨_, t2⟩
                      · exact absurd hz' hk0'
                      · rw [← hlk1, ← hlk2, t1, t2, hprev]
            refine ⟨hst_eq, fun u => ?_⟩
            by_cases hm0 : (ξ m).1.1 = 0
            · have hm0' : (ζ m).1.1 = 0 := hst_eq.symm.trans hm0
              have haeq : (ξ m).2.1 = (ζ m).2.1 := by
                by_contra hane
                rcases hnone m (Fin.ext hm0) (Fin.ext hm0') hane with ⟨j, hj, u', hne'⟩
                exact hne' ((ihm j hj).2 u')
              simp [Rw, hm0, hm0', haeq]
            · have hm0' : (ζ m).1.1 ≠ 0 := fun h => hm0 (hst_eq.trans h)
              simp [Rw, hm0, hm0']
        have hm := hstrong t
        refine ⟨?_, fun j hj u => (hstrong j).2 u, ?_⟩
        · intro ⟨h1, h2⟩
          by_contra hne
          rcases hnone t h1 h2 hne with ⟨j, _, u, hne'⟩
          exact hne' ((hstrong j).2 u)
        · constructor <;> intro h <;> apply Fin.ext <;>
            have := congrArg Fin.val h <;> linarith [hm.1]
      have heq_ret : M.ret (Rw w) ξ = M.ret (Rw w) ζ := by
        unfold ret; congr 1; funext t
        rw [(hsync (t + 1)).2.1 t (Nat.lt_succ_self t) w]
      exact hlt.ne heq_ret
    rcases hex_diff with ⟨t, hξt, hζt, hane, hpre⟩
    have hsplit_eq : ∀ u : ℝ,
        M.ret (Rw u) ξ - M.ret (Rw u) ζ =
          γ ^ t * (M.ret (Rw u) (trajTail t ξ) - M.ret (Rw u) (trajTail t ζ)) := by
      intro u
      rw [M.ret_split (Rw u) t ξ, M.ret_split (Rw u) t ζ]
      simp only [pathMap, trajTake_length]
      have hpeq : M.pathRet (Rw u) (trajTake t ξ) = M.pathRet (Rw u) (trajTake t ζ) := by
        have hpath_sum : ∀ k : ℕ, ∀ η : ℕ → Edge (Fin L) (Fin 3),
            M.pathRet (Rw u) (trajTake k η) = ∑ j ∈ Finset.range k, γ ^ j * Rw u (η j) := by
          intro k
          induction k with
          | zero => intro η; simp [trajTake_zero, pathRet]
          | succ m ih =>
              intro η
              rw [trajTake_succ, pathRet, ih (trajTail 1 η), Finset.sum_range_succ']
              simp only [pow_zero, one_mul, trajTail, Finset.mul_sum]
              have heq_sum : (∑ x ∈ Finset.range m, M.γ * (γ ^ x * Rw u (η (x + 1)))) =
                  ∑ x ∈ Finset.range m, γ ^ (x + 1) * Rw u (η (x + 1)) := by
                refine Finset.sum_congr rfl fun x _ => ?_
                change γ * (γ ^ x * Rw u (η (x + 1))) = γ ^ (x + 1) * Rw u (η (x + 1))
                rw [pow_succ']; ring
              rw [heq_sum, add_comm]
        rw [hpath_sum t ξ, hpath_sum t ζ]
        exact Finset.sum_congr rfl fun j hj => by rw [hpre j (Finset.mem_range.1 hj) u]
      rw [hpeq]
      change (M.pathRet (Rw u) (trajTake t ζ) + γ ^ t * M.ret (Rw u) (trajTail t ξ)) -
        (M.pathRet (Rw u) (trajTake t ζ) + γ ^ t * M.ret (Rw u) (trajTail t ζ)) = _
      ring
    have htail1 : trajTail t ξ ∈ M.XiFrom s0 := by
      have ht := M.trajTail_mem_XiFrom hξ t; rwa [hξt] at ht
    have htail2 : trajTail t ζ ∈ M.XiFrom s0 := by
      have ht := M.trajTail_mem_XiFrom hζ t; rwa [hζt] at ht
    have hpos_t : 0 < γ ^ t := pow_pos hγ0 t
    have htail_lt : M.ret (Rw w) (trajTail t ξ) < M.ret (Rw w) (trajTail t ζ) := by
      have h1 := hsplit_eq w
      have hneg : M.ret (Rw w) ξ - M.ret (Rw w) ζ < 0 := sub_neg.2 hlt
      rw [h1] at hneg
      nlinarith
    have hb1w := hret_action_bands w hwlo hwhi _ htail1
    have hb2w := hret_action_bands w hwlo hwhi _ htail2
    have hb1w' := hret_action_bands w' hw'lo hw'hi _ htail1
    have hb2w' := hret_action_bands w' hw'lo hw'hi _ htail2
    have htail_lt' : M.ret (Rw w') (trajTail t ξ) < M.ret (Rw w') (trajTail t ζ) := by
      have ha1_eq : (trajTail t ξ 0).2.1 = (ξ t).2.1 := by simp [trajTail]
      have ha2_eq : (trajTail t ζ 0).2.1 = (ζ t).2.1 := by simp [trajTail]
      rw [ha1_eq] at hb1w hb1w'
      rw [ha2_eq] at hb2w hb2w'
      have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by intro x; fin_cases x <;> simp
      have hγL_pos : 0 < γ ^ L / (1 - γ) := div_pos (pow_pos hγ0 L) h1m
      rcases hfin3 (ξ t).2.1 with h1 | h1 | h1 <;> rcases hfin3 (ζ t).2.1 with h2 | h2 | h2
      · exact absurd (h1.trans h2.symm) hane
      · have a := hb1w'.1 h1; have b := hb2w'.2.2 h2; linarith [hgap_nonempty, hγL_pos]
      · have a := hb1w'.1 h1; have b := (hb2w'.2.1 h2).1; linarith
      · exfalso; have a := hb1w.2.2 h1; have b := hb2w.1 h2; linarith [hgap_nonempty, hγL_pos]
      · exact absurd (h1.trans h2.symm) hane
      · exfalso; have a := hb1w.2.2 h1; have b := (hb2w.2.1 h2).2; linarith
      · exfalso; have a := (hb1w.2.1 h1).1; have b := hb2w.1 h2; linarith
      · have a := (hb1w'.2.1 h1).2; have b := hb2w'.2.2 h2; linarith
      · exact absurd (h1.trans h2.symm) hane
    have h1' := hsplit_eq w'
    have : M.ret (Rw w') ξ - M.ret (Rw w') ζ < 0 := by
      rw [h1']; exact mul_neg_of_pos_of_neg hpos_t (sub_neg.2 htail_lt')
    linarith
  refine ⟨hSCC, hgap_nonempty, hdiff_Icc, ?_⟩
  intro w hw w' hw'
  refine ⟨?_, ?_⟩
  · intro ξ hξ ζ hζ
    rcases Set.mem_iUnion₂.1 hξ with ⟨u1, hu1, hξ1⟩
    rcases Set.mem_iUnion₂.1 hζ with ⟨u2, hu2, hζ2⟩
    have hu1' : u1 = s0 := hu1
    have hu2' : u2 = s0 := hu2
    subst hu1'; subst hu2'
    constructor
    · intro hle
      by_contra hlt
      push_neg at hlt
      exact (not_lt_of_ge hle) (hlt_transfer w' w hw' hw ζ hζ2 ξ hξ1 hlt)
    · intro hle
      by_contra hlt
      push_neg at hlt
      exact (not_lt_of_ge hle) (hlt_transfer w w' hw hw' ζ hζ2 ξ hξ1 hlt)
  · intro hne horb
    rcases horb with ⟨c, hc, ΔR, hΔR, hEq⟩
    rw [M.V0_eq_potentialShift] at hΔR
    rcases hΔR with ⟨Φ, k, hk, hpot⟩
    have hret_lin : ∀ ξ ∈ M.XiFrom s0, M.ret (Rw w') ξ = c * M.ret (Rw w) ξ - k := by
      intro ξ hξ
      have htel := M.ret_potential_telescope Φ hξ
        (fun t => hpot (ξ t) (M.XiFrom_mem_Efeas (M.S0_subset_Sfeas rfl) hξ t))
      rw [hk s0 rfl] at htel
      have hEq' : Rw w' = c • Rw w + ΔR := hEq
      have h1 : M.ret (Rw w') ξ = c * M.ret (Rw w) ξ + M.ret ΔR ξ := by
        rw [hEq', M.ret_add, M.ret_smul]
      linarith
    let ξ0 : ℕ → Edge (Fin L) (Fin 3) := fun _ => (s0, 0, s0)
    let ξ1 : ℕ → Edge (Fin L) (Fin 3) := fun _ => (s0, 1, s0)
    -- Periodic length-L cycle starting with (s0, 2, 1)
    let ξW : ℕ → Edge (Fin L) (Fin 3) := fun t =>
      let m := t % L
      if h : m = 0 then (s0, 2, ⟨1, by omega⟩)
      else (⟨m, Nat.mod_lt t (by omega)⟩, 0, ⟨(m + 1) % L, Nat.mod_lt _ (by omega)⟩)
    have hξ0 : ξ0 ∈ M.XiFrom s0 := ⟨fun _ => Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, rfl, fun _ => rfl⟩
    have hξ1 : ξ1 ∈ M.XiFrom s0 := ⟨fun _ => Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, rfl, fun _ => rfl⟩
    have hξW : ξW ∈ M.XiFrom s0 := by
      refine ⟨fun t => ?_, ?_, fun t => ?_⟩
      · dsimp only [ξW]
        split_ifs with h
        · exact Or.inl ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
        · exact Or.inr ⟨h, rfl⟩
      · simp [ξW, s0]
      · dsimp only [ξW]
        by_cases h1 : t % L = 0
        · have h2 : (t + 1) % L = 1 := by
            rw [Nat.add_mod, h1, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
          have h2ne : (t + 1) % L ≠ 0 := by omega
          rw [dif_pos h1, dif_neg h2ne]
          apply Fin.ext; simp [h2]
        · rw [dif_neg h1]
          have hmod : (t + 1) % L = (t % L + 1) % L := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < L by omega)]
          by_cases h2 : (t + 1) % L = 0
          · rw [dif_pos h2]
            apply Fin.ext; dsimp only [s0]; rw [← hmod, h2]
          · rw [dif_neg h2]
            apply Fin.ext; exact hmod.symm
    have hr0 : ∀ u, M.ret (Rw u) ξ0 = 0 := fun u => by
      rw [M.ret_const_edge]; simp [Rw, s0]
    have hr1 : ∀ u, M.ret (Rw u) ξ1 = 1 / (1 - γ) := fun u => by
      rw [M.ret_const_edge]; simp [Rw, s0, M, multiStateSCCMDP]
    have hrW : ∀ u, M.ret (Rw u) ξW = u / (1 - γ ^ L) := by
      intro u
      have hshift : trajTail L ξW = ξW := by
        funext t
        dsimp only [trajTail, ξW]
        have hm : (t + L) % L = t % L := Nat.add_mod_right t L
        by_cases h0 : t % L = 0
        · rw [dif_pos (by omega), dif_pos h0]
        · rw [dif_neg (by omega), dif_neg h0]
          apply Prod.ext
          · apply Fin.ext; exact hm
          · apply Prod.ext
            · rfl
            · apply Fin.ext; simp [hm]
      have hsplit := M.ret_split (Rw u) L ξW
      rw [hshift] at hsplit
      simp only [pathMap, trajTake_length] at hsplit
      have hpre : M.pathRet (Rw u) (trajTake L ξW) = u := by
        have hpath_sum : ∀ k : ℕ, ∀ η : ℕ → Edge (Fin L) (Fin 3),
            M.pathRet (Rw u) (trajTake k η) = ∑ j ∈ Finset.range k, γ ^ j * Rw u (η j) := by
          intro k
          induction k with
          | zero => intro η; simp [trajTake_zero, pathRet]
          | succ m ih =>
              intro η
              rw [trajTake_succ, pathRet, ih (trajTail 1 η), Finset.sum_range_succ']
              simp only [pow_zero, one_mul, trajTail, Finset.mul_sum]
              have heq_sum : (∑ x ∈ Finset.range m, M.γ * (γ ^ x * Rw u (η (x + 1)))) =
                  ∑ x ∈ Finset.range m, γ ^ (x + 1) * Rw u (η (x + 1)) := by
                refine Finset.sum_congr rfl fun x _ => ?_
                change γ * (γ ^ x * Rw u (η (x + 1))) = γ ^ (x + 1) * Rw u (η (x + 1))
                rw [pow_succ']; ring
              rw [heq_sum, add_comm]
        rw [hpath_sum L ξW, Finset.sum_eq_single 0]
        · simp [ξW, Rw, s0]
        · intro j hj hne0
          have hj_lt : j < L := Finset.mem_range.1 hj
          have hmod : j % L = j := Nat.mod_eq_of_lt hj_lt
          simp [ξW, Rw, hmod, hne0]
        · intro h0mem; exact (h0mem (Finset.mem_range.2 (by omega))).elim
      rw [hpre] at hsplit
      have h1mL : 1 - γ ^ L ≠ 0 := (sub_pos.2 (pow_lt_one₀ hγ0.le hγ1 (by omega))).ne'
      have hmul : M.ret (Rw u) ξW * (1 - γ ^ L) = u := by
        change M.ret (Rw u) ξW = u + γ ^ L * M.ret (Rw u) ξW at hsplit
        linarith
      exact eq_div_of_mul_eq h1mL hmul
    have e0 := hret_lin ξ0 hξ0; rw [hr0, hr0] at e0
    have e1 := hret_lin ξ1 hξ1; rw [hr1, hr1] at e1
    have eW := hret_lin ξW hξW; rw [hrW, hrW] at eW
    have hk0 : k = 0 := by linarith
    have hc1 : c = 1 := by
      rw [hk0, sub_zero] at e1
      have hpos : (0 : ℝ) < 1 / (1 - γ) := div_pos one_pos h1m
      have : (c - 1) * (1 / (1 - γ)) = 0 := by linarith
      linarith [(mul_eq_zero.1 this).resolve_right hpos.ne']
    rw [hc1, hk0, one_mul, sub_zero] at eW
    have h1mL : 0 < 1 - γ ^ L := sub_pos.2 (pow_lt_one₀ hγ0.le hγ1 (by omega))
    have : w' = w := (div_left_inj' h1mL.ne').1 eW
    exact hne this.symm

end FrontierRL.RewardRanking120.MDPModel

end Stage_Cor3b

section Stage_Thm4

open scoped Classical BigOperators Topology

namespace FrontierRL.RewardRanking120.MDPModel

variable {S A : Type*} [Fintype S] [Fintype A]

-- ============================================================================
-- Section 17: Definition 7.1 (First Divergence, Lassos, Finite Lookahead)
-- ============================================================================

noncomputable def firstDiff {S A : Type*} (ξ ζ : ℕ → Edge S A) (hne : ξ ≠ ζ) : ℕ :=
  Nat.find (Function.ne_iff.1 hne)

lemma firstDiff_spec {S A : Type*} {ξ ζ : ℕ → Edge S A} (hne : ξ ≠ ζ) :
    ξ (firstDiff ξ ζ hne) ≠ ζ (firstDiff ξ ζ hne) :=
  Nat.find_spec (Function.ne_iff.1 hne)

lemma firstDiff_min {S A : Type*} {ξ ζ : ℕ → Edge S A} (hne : ξ ≠ ζ)
    {t : ℕ} (ht : t < firstDiff ξ ζ hne) : ξ t = ζ t :=
  Classical.not_not.1 (Nat.find_min (Function.ne_iff.1 hne) ht)

def StatSelector (M : MDPModel S A) : Set (S → Edge S A) :=
  { π | ∀ s ∈ M.Sfeas, π s ∈ M.Efeas ∧ (π s).1 = s }

def lassoTraj (π : S → Edge S A) (s : S) : ℕ → Edge S A
  | 0 => π s
  | n + 1 => π (lassoTraj π s n).2.2

def Lassos (M : MDPModel S A) (s : S) : Set (ℕ → Edge S A) :=
  (fun π => lassoTraj π s) '' M.StatSelector

lemma lassos_finite (M : MDPModel S A) (s : S) : (M.Lassos s).Finite :=
  (Set.toFinite M.StatSelector).image _

lemma lassoTraj_mem_XiFrom (M : MDPModel S A) {π : S → Edge S A} (hπ : π ∈ M.StatSelector)
    {s : S} (hs : s ∈ M.Sfeas) : lassoTraj π s ∈ M.XiFrom s := by
  have hfeas_t : ∀ t : ℕ, lassoTraj π s t ∈ M.Efeas ∧ (lassoTraj π s t).2.2 ∈ M.Sfeas := by
    intro t
    induction t with
    | zero =>
        have h0 := (hπ s hs).1
        exact ⟨h0, M.Efeas_tgt_mem_Sfeas h0⟩
    | succ n ih =>
        have hn := (hπ _ ih.2).1
        exact ⟨hn, M.Efeas_tgt_mem_Sfeas hn⟩
  refine ⟨fun t => (hfeas_t t).1.1, (hπ s hs).2, fun t => ?_⟩
  exact ((hπ _ (hfeas_t t).2).2).symm

lemma lassos_subset_XiFrom (M : MDPModel S A) {s : S} (hs : s ∈ M.Sfeas) :
    M.Lassos s ⊆ M.XiFrom s := by
  rintro _ ⟨π, hπ, rfl⟩
  exact M.lassoTraj_mem_XiFrom hπ hs

def blockSrc {D : ℕ} (u : Fin (D + 1) → Edge S A) : S :=
  (u ⟨0, Nat.zero_lt_succ D⟩).1

def blockEnd {D : ℕ} (u : Fin (D + 1) → Edge S A) : S :=
  (u ⟨D, Nat.lt_succ_self D⟩).2.2

def IsFeasBlock (M : MDPModel S A) (D : ℕ) (u : Fin (D + 1) → Edge S A) : Prop :=
  (∀ i, u i ∈ M.Efeas) ∧
  ∀ (i : ℕ) (hi : i + 1 < D + 1), (u ⟨i, by omega⟩).2.2 = (u ⟨i + 1, hi⟩).1

lemma isFeasBlock_isPathIn (M : MDPModel S A) {D : ℕ} {u : Fin (D + 1) → Edge S A}
    (hu : M.IsFeasBlock D u) :
    IsPathIn M.Efeas (blockSrc u) (blockEnd u) (List.ofFn u) := by
  induction D with
  | zero =>
      simp only [List.ofFn_succ, List.ofFn_zero, IsPathIn, blockSrc, blockEnd]
      exact ⟨hu.1 0, rfl, rfl⟩
  | succ D' ih =>
      rw [List.ofFn_succ]
      have hu' : M.IsFeasBlock D' (fun i : Fin (D' + 1) => u i.succ) := by
        refine ⟨fun i => hu.1 i.succ, fun i hi => ?_⟩
        exact hu.2 (i + 1) (by omega)
      have hrest := ih hu'
      have hlink : (u 0).2.2 = blockSrc (fun i : Fin (D' + 1) => u i.succ) :=
        hu.2 0 (by omega)
      refine ⟨hu.1 0, rfl, ?_⟩
      rw [hlink]
      exact hrest

lemma isFeasBlock_end_mem_Sfeas (M : MDPModel S A) {D : ℕ} {u : Fin (D + 1) → Edge S A}
    (hu : M.IsFeasBlock D u) : blockEnd u ∈ M.Sfeas :=
  M.Efeas_tgt_mem_Sfeas (hu.1 ⟨D, Nat.lt_succ_self D⟩)

def PD (M : MDPModel S A) (D : ℕ) :
    Set ((Fin (D + 1) → Edge S A) × (Fin (D + 1) → Edge S A)) :=
  { p | M.IsFeasBlock D p.1 ∧ M.IsFeasBlock D p.2 ∧
      p.1 ⟨0, Nat.zero_lt_succ D⟩ ≠ p.2 ⟨0, Nat.zero_lt_succ D⟩ ∧
      ((blockSrc p.1 ∈ M.S0 ∧ blockSrc p.2 ∈ M.S0) ∨ blockSrc p.1 = blockSrc p.2) }

def HasFiniteLookahead (M : MDPModel S A) (R : Reward S A) (D : ℕ) : Prop :=
  ∀ p ∈ M.PD D, ∃ σ : Int, (σ = 1 ∨ σ = -1) ∧
    ∀ η₁ ∈ M.XiFrom (blockEnd p.1), ∀ η₂ ∈ M.XiFrom (blockEnd p.2),
      realSign (M.ret R (trajAppend (List.ofFn p.1) η₁) -
        M.ret R (trajAppend (List.ofFn p.2) η₂)) = σ

def FiniteFacets (M : MDPModel S A) (R : Reward S A) (D : ℕ) : Set (Reward S A) :=
  { d | ∃ p ∈ M.PD D, ∃ las1 ∈ M.Lassos (blockEnd p.1), ∃ las2 ∈ M.Lassos (blockEnd p.2),
      let σ : Int := realSign (M.ret R (trajAppend (List.ofFn p.1) las1) -
        M.ret R (trajAppend (List.ofFn p.2) las2))
      d = (σ : ℝ) • (M.occ (trajAppend (List.ofFn p.1) las1) -
        M.occ (trajAppend (List.ofFn p.2) las2)) }

lemma finiteFacets_finite (M : MDPModel S A) (R : Reward S A) (D : ℕ) :
    (M.FiniteFacets R D).Finite := by
  let I := ((Fin (D + 1) → Edge S A) × (Fin (D + 1) → Edge S A)) × (S → Edge S A) × (S → Edge S A)
  let fn : I → Reward S A := fun x =>
    let p := x.1
    let las1 := lassoTraj x.2.1 (blockEnd p.1)
    let las2 := lassoTraj x.2.2 (blockEnd p.2)
    let σ : Int := realSign (M.ret R (trajAppend (List.ofFn p.1) las1) -
      M.ret R (trajAppend (List.ofFn p.2) las2))
    (σ : ℝ) • (M.occ (trajAppend (List.ofFn p.1) las1) -
      M.occ (trajAppend (List.ofFn p.2) las2))
  refine (Set.finite_range fn).subset ?_
  rintro d ⟨p, _, _, ⟨π₁, _, rfl⟩, _, ⟨π₂, _, rfl⟩, rfl⟩
  exact ⟨(p, π₁, π₂), rfl⟩

-- ============================================================================
-- Section 18: Lemma 7.2 (Lasso Attainment of Bellman Extrema)
-- ============================================================================

lemma lemma72_lasso_max (M : MDPModel S A) (R' : Reward S A) {s : S} (hs : s ∈ M.Sfeas) :
    ∃ lasMax ∈ M.Lassos s, ∀ η ∈ M.XiFrom s, M.ret R' η ≤ M.ret R' lasMax := by
  have hex_max : ∀ u : S, ∃ η ∈ M.XiFrom u, ∀ η' ∈ M.XiFrom u, M.ret R' η' ≤ M.ret R' η := by
    intro u
    obtain ⟨x, hx, hxmax⟩ := (M.isCompact_Ks R' u).exists_isMaxOn (M.Ks_nonempty R' u) continuousOn_id
    rcases hx with ⟨η, hη, rfl⟩
    exact ⟨η, hη, fun η' hη' => hxmax ⟨η', hη', rfl⟩⟩
  let V : S → ℝ := fun u => M.ret R' (hex_max u).choose
  let π : S → Edge S A := fun u => (hex_max u).choose 0
  have hπ_sel : π ∈ M.StatSelector := by
    intro u hu
    have hη := (hex_max u).choose_spec.1
    exact ⟨M.XiFrom_mem_Efeas hu hη 0, hη.2.1⟩
  have hbellman : ∀ u ∈ M.Sfeas, R' (π u) = V u - M.γ * V (π u).2.2 := by
    intro u hu
    let η := (hex_max u).choose
    have hη : η ∈ M.XiFrom u := (hex_max u).choose_spec.1
    have hmax := (hex_max u).choose_spec.2
    have htail : trajTail 1 η ∈ M.XiFrom (π u).2.2 := by
      have ht := M.trajTail_mem_XiFrom hη 1
      rwa [← hη.2.2 0] at ht
    have hle1 : M.ret R' (trajTail 1 η) ≤ V (π u).2.2 :=
      (hex_max (π u).2.2).choose_spec.2 _ htail
    have hcons : trajCons (π u) (hex_max (π u).2.2).choose ∈ M.XiFrom u := by
      have hsrc : (π u).1 = u := hη.2.1
      have hcons' : trajCons (π u) (hex_max (π u).2.2).choose ∈ M.XiFrom (π u).1 :=
        M.trajCons_mem_XiFrom (M.XiFrom_mem_Efeas hu hη 0).1 (hex_max (π u).2.2).choose_spec.1
      rwa [hsrc] at hcons'
    have hle2 : R' (π u) + M.γ * V (π u).2.2 ≤ V u := by
      have h1 := hmax _ hcons
      rwa [M.ret_cons] at h1
    have heq_split : V u = R' (π u) + M.γ * M.ret R' (trajTail 1 η) := by
      change M.ret R' η = _
      conv_lhs => rw [← trajCons_trajTail_one η, M.ret_cons]
    have hge : V u ≤ R' (π u) + M.γ * V (π u).2.2 := by nlinarith [M.hγ0]
    linarith
  let las := lassoTraj π s
  have hlas_Xi : las ∈ M.XiFrom s := M.lassoTraj_mem_XiFrom hπ_sel hs
  have hlas_ret : M.ret R' las = V s := by
    have htel := M.ret_potential_telescope (fun u => -V u) (R := R') hlas_Xi fun t => by
      have he : las t ∈ M.Efeas := M.XiFrom_mem_Efeas hs hlas_Xi t
      have hlast : las t = π (las t).1 := by
        cases t with
        | zero => simp [las, lassoTraj, (hπ_sel s hs).2]
        | succ n =>
            have hfeas_n : (las n).2.2 ∈ M.Sfeas :=
              M.Efeas_tgt_mem_Sfeas (M.XiFrom_mem_Efeas hs hlas_Xi n)
            have h2 := (hπ_sel (las n).2.2 hfeas_n).2
            change π (las n).2.2 = π (π (las n).2.2).1
            rw [h2]
      have h1 := hbellman (las t).1 he.2
      rw [← hlast] at h1
      linarith
    linarith
  refine ⟨las, ⟨π, hπ_sel, rfl⟩, fun η hη => ?_⟩
  rw [hlas_ret]
  exact (hex_max s).choose_spec.2 η hη

theorem lemma72_lasso_extremum (M : MDPModel S A) (R' : Reward S A) {s : S} (hs : s ∈ M.Sfeas) :
    (∃ lasMax ∈ M.Lassos s, ∀ η ∈ M.XiFrom s, M.ret R' η ≤ M.ret R' lasMax) ∧
    (∃ lasMin ∈ M.Lassos s, ∀ η ∈ M.XiFrom s, M.ret R' lasMin ≤ M.ret R' η) := by
  refine ⟨M.lemma72_lasso_max R' hs, ?_⟩
  obtain ⟨lasMin, hlas, hmax⟩ := M.lemma72_lasso_max (-R') hs
  refine ⟨lasMin, hlas, fun η hη => ?_⟩
  have h1 := hmax η hη
  have hneg : ∀ ξ : ℕ → Edge S A, M.ret (-R') ξ = -M.ret R' ξ := fun ξ => by
    have : -R' = (-1 : ℝ) • R' := by ext e; simp
    rw [this, M.ret_smul]; ring
  rw [hneg η, hneg lasMin] at h1
  linarith

-- ============================================================================
-- Section 19: Lemma 7.3 (Injectivity & Sup-Norm Bounds on occ for γ < 1/2)
-- ============================================================================

noncomputable def supNorm (M : MDPModel S A) (x : Reward S A) : ℝ :=
  have hne : (Finset.univ : Finset (Edge S A)).Nonempty :=
    ⟨(M.hS0.some, Classical.choice M.hA, M.hS0.some), Finset.mem_univ _⟩
  Finset.univ.sup' hne (fun e => |x e|)

theorem lemma73_occ_bounds_lt_half (M : MDPModel S A) (hγhalf : M.γ < 1 / 2) :
    (∀ ξ ∈ M.Xi, ∀ ζ ∈ M.Xi, ∀ hne : ξ ≠ ζ,
      let k := firstDiff ξ ζ hne
      M.γ ^ k * ((1 - 2 * M.γ) / (1 - M.γ)) ≤ M.supNorm (M.occ ξ - M.occ ζ) ∧
      M.supNorm (M.occ ξ - M.occ ζ) ≤ M.γ ^ k * (1 / (1 - M.γ))) ∧
    Set.InjOn M.occ M.Xi := by
  have h1m : 0 < 1 - M.γ := sub_pos.2 M.hγ1
  have hbounds : ∀ ξ ∈ M.Xi, ∀ ζ ∈ M.Xi, ∀ hne : ξ ≠ ζ,
      let k := firstDiff ξ ζ hne
      M.γ ^ k * ((1 - 2 * M.γ) / (1 - M.γ)) ≤ M.supNorm (M.occ ξ - M.occ ζ) ∧
      M.supNorm (M.occ ξ - M.occ ζ) ≤ M.γ ^ k * (1 / (1 - M.γ)) := by
    intro ξ _ ζ _ hne k
    have hgeom : Summable (fun t : ℕ => M.γ ^ t) := summable_geometric_of_lt_one M.hγ0.le M.hγ1
    have htail_geom : ∀ m : ℕ, (∑' t : ℕ, M.γ ^ (t + m)) = M.γ ^ m / (1 - M.γ) := by
      intro m
      have hfun : (fun t : ℕ => M.γ ^ (t + m)) = fun t => M.γ ^ m * M.γ ^ t := by
        funext t; rw [pow_add]; ring
      rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one M.hγ0.le M.hγ1]
      ring
    -- Helper: split M.occ η e at step m
    have hocc_split : ∀ (η : ℕ → Edge S A) (e : Edge S A) (m : ℕ),
        M.occ η e = (∑ t ∈ Finset.range m, if η t = e then M.γ ^ t else 0) +
          ∑' t : ℕ, if η (t + m) = e then M.γ ^ (t + m) else 0 := by
      intro η e m
      unfold occ
      exact ((M.summable_occ_term η e).sum_add_tsum_nat_add m).symm
    constructor
    · -- Lower bound at e := ξ k ≠ ζ k
      let e := ξ k
      have he_ne : ζ k ≠ e := (firstDiff_spec hne).symm
      have hpre : ∀ t < k, ξ t = ζ t := fun t ht => firstDiff_min hne ht
      have hsum_pre : (∑ t ∈ Finset.range k, if ξ t = e then M.γ ^ t else (0 : ℝ)) =
          ∑ t ∈ Finset.range k, if ζ t = e then M.γ ^ t else (0 : ℝ) :=
        Finset.sum_congr rfl fun t ht => by rw [hpre t (Finset.mem_range.1 ht)]
      have h1 := hocc_split ξ e (k + 1)
      have h2 := hocc_split ζ e (k + 1)
      rw [Finset.sum_range_succ, if_pos rfl] at h1
      rw [Finset.sum_range_succ, if_neg he_ne, add_zero] at h2
      have htail1_nn : 0 ≤ ∑' t : ℕ, if ξ (t + (k + 1)) = e then M.γ ^ (t + (k + 1)) else 0 :=
        tsum_nonneg fun t => by split_ifs; exact pow_nonneg M.hγ0.le _; exact le_rfl
      have htail2_le : (∑' t : ℕ, if ζ (t + (k + 1)) = e then M.γ ^ (t + (k + 1)) else 0) ≤
          M.γ ^ (k + 1) / (1 - M.γ) := by
        have hsum_t2 : Summable (fun t : ℕ => if ζ (t + (k + 1)) = e then M.γ ^ (t + (k + 1)) else (0 : ℝ)) :=
          (M.summable_occ_term ζ e).comp_injective (add_left_injective (k + 1))
        have hsum_g : Summable (fun t : ℕ => M.γ ^ (t + (k + 1))) :=
          hgeom.comp_injective (add_left_injective (k + 1))
        calc (∑' t : ℕ, if ζ (t + (k + 1)) = e then M.γ ^ (t + (k + 1)) else 0)
            ≤ ∑' t : ℕ, M.γ ^ (t + (k + 1)) := Summable.tsum_le_tsum
              (fun t => by split_ifs <;> simp [pow_nonneg M.hγ0.le]) hsum_t2 hsum_g
          _ = M.γ ^ (k + 1) / (1 - M.γ) := htail_geom (k + 1)
      have hdiff_ge : M.γ ^ k * ((1 - 2 * M.γ) / (1 - M.γ)) ≤ M.occ ξ e - M.occ ζ e := by
        rw [h1, h2, hsum_pre]
        have halg : M.γ ^ k - M.γ ^ (k + 1) / (1 - M.γ) = M.γ ^ k * ((1 - 2 * M.γ) / (1 - M.γ)) := by
          rw [pow_succ]; field_simp [h1m.ne']; ring
        linarith
      have hle_abs : M.occ ξ e - M.occ ζ e ≤ |(M.occ ξ - M.occ ζ) e| := le_abs_self _
      have hle_sup : |(M.occ ξ - M.occ ζ) e| ≤ M.supNorm (M.occ ξ - M.occ ζ) :=
        Finset.le_sup' (f := fun e' => |(M.occ ξ - M.occ ζ) e'|) (Finset.mem_univ e)
      exact (hdiff_ge.trans hle_abs).trans hle_sup
    · -- Upper bound for every e : Edge S A
      unfold supNorm
      refine Finset.sup'_le _ _ fun e _ => ?_
      have hpre : ∀ t < k, ξ t = ζ t := fun t ht => firstDiff_min hne ht
      have hsum_pre : (∑ t ∈ Finset.range k, if ξ t = e then M.γ ^ t else (0 : ℝ)) =
          ∑ t ∈ Finset.range k, if ζ t = e then M.γ ^ t else (0 : ℝ) :=
        Finset.sum_congr rfl fun t ht => by rw [hpre t (Finset.mem_range.1 ht)]
      have h1 := hocc_split ξ e k
      have h2 := hocc_split ζ e k
      have hsum_t1 : Summable (fun t : ℕ => if ξ (t + k) = e then M.γ ^ (t + k) else (0 : ℝ)) :=
        (M.summable_occ_term ξ e).comp_injective (add_left_injective k)
      have hsum_t2 : Summable (fun t : ℕ => if ζ (t + k) = e then M.γ ^ (t + k) else (0 : ℝ)) :=
        (M.summable_occ_term ζ e).comp_injective (add_left_injective k)
      have hsum_g : Summable (fun t : ℕ => M.γ ^ (t + k)) :=
        hgeom.comp_injective (add_left_injective k)
      have ht1_nn : 0 ≤ ∑' t : ℕ, if ξ (t + k) = e then M.γ ^ (t + k) else 0 :=
        tsum_nonneg fun t => by split_ifs; exact pow_nonneg M.hγ0.le _; exact le_rfl
      have ht2_nn : 0 ≤ ∑' t : ℕ, if ζ (t + k) = e then M.γ ^ (t + k) else 0 :=
        tsum_nonneg fun t => by split_ifs; exact pow_nonneg M.hγ0.le _; exact le_rfl
      have ht1_le : (∑' t : ℕ, if ξ (t + k) = e then M.γ ^ (t + k) else 0) ≤ M.γ ^ k / (1 - M.γ) := by
        calc _ ≤ ∑' t : ℕ, M.γ ^ (t + k) := Summable.tsum_le_tsum
              (fun t => by split_ifs <;> simp [pow_nonneg M.hγ0.le]) hsum_t1 hsum_g
          _ = M.γ ^ k / (1 - M.γ) := htail_geom k
      have ht2_le : (∑' t : ℕ, if ζ (t + k) = e then M.γ ^ (t + k) else 0) ≤ M.γ ^ k / (1 - M.γ) := by
        calc _ ≤ ∑' t : ℕ, M.γ ^ (t + k) := Summable.tsum_le_tsum
              (fun t => by split_ifs <;> simp [pow_nonneg M.hγ0.le]) hsum_t2 hsum_g
          _ = M.γ ^ k / (1 - M.γ) := htail_geom k
      have hrew : (M.occ ξ - M.occ ζ) e =
          (∑' t : ℕ, if ξ (t + k) = e then M.γ ^ (t + k) else 0) -
          (∑' t : ℕ, if ζ (t + k) = e then M.γ ^ (t + k) else 0) := by
        simp only [Pi.sub_apply]; rw [h1, h2, hsum_pre]; ring
      rw [hrew, abs_le]
      have heq_div : M.γ ^ k * (1 / (1 - M.γ)) = M.γ ^ k / (1 - M.γ) := by ring
      rw [heq_div]
      exact ⟨by linarith, by linarith⟩
  refine ⟨hbounds, ?_⟩
  intro ξ hξ ζ hζ heq
  by_contra hne
  have hlo := (hbounds ξ hξ ζ hζ hne).1
  have hpos : 0 < M.γ ^ firstDiff ξ ζ hne * ((1 - 2 * M.γ) / (1 - M.γ)) :=
    mul_pos (pow_pos M.hγ0 _) (div_pos (by linarith) h1m)
  have hzero : M.supNorm (M.occ ξ - M.occ ζ) = 0 := by
    rw [heq, sub_self]
    unfold supNorm
    exact le_antisymm (Finset.sup'_le _ _ fun _ _ => by simp) (by
      have hne' : (Finset.univ : Finset (Edge S A)).Nonempty :=
        ⟨(M.hS0.some, Classical.choice M.hA, M.hS0.some), Finset.mem_univ _⟩
      exact le_trans (abs_nonneg _) (Finset.le_sup' (f := fun e : Edge S A => |(0 : Reward S A) e|)
        (Finset.mem_univ hne'.choose)))
  linarith

-- ============================================================================
-- Section 20: Theorem 4 (Polyhedral Cones, Finite Xi, & γ < 1/2 4-Way Equiv)
-- ============================================================================

theorem theorem4_part1_polyhedral_cone (M : MDPModel S A) {R : Reward S A} {D : ℕ}
    (hla : M.HasFiniteLookahead R D) :
    (M.FiniteFacets R D).Finite ∧
    M.EquivClass R = { R' | ∀ d ∈ M.FiniteFacets R D, 0 < rInner R' d } := by
  refine ⟨M.finiteFacets_finite R D, ?_⟩
  ext R'
  constructor
  · intro hord d hd
    rcases hd with ⟨p, hp, las1, hlas1, las2, hlas2, rfl⟩
    obtain ⟨σ, hσ_pm, hσ_const⟩ := hla p hp
    have hlas1_Xi : las1 ∈ M.XiFrom (blockEnd p.1) :=
      M.lassos_subset_XiFrom (M.isFeasBlock_end_mem_Sfeas hp.1) hlas1
    have hlas2_Xi : las2 ∈ M.XiFrom (blockEnd p.2) :=
      M.lassos_subset_XiFrom (M.isFeasBlock_end_mem_Sfeas hp.2.1) hlas2
    have hsign_eq : realSign (M.ret R (trajAppend (List.ofFn p.1) las1) -
        M.ret R (trajAppend (List.ofFn p.2) las2)) = σ := hσ_const las1 hlas1_Xi las2 hlas2_Xi
    rw [hsign_eq]
    have hpath1 := M.isFeasBlock_isPathIn hp.1
    have hpath2 := M.isFeasBlock_isPathIn hp.2.1
    have hξ₁_from : trajAppend (List.ofFn p.1) las1 ∈ M.XiFrom (blockSrc p.1) :=
      M.trajAppend_mem_XiFrom (hpath1.mono M.Efeas_subset_E) hlas1_Xi
    have hξ₂_from : trajAppend (List.ofFn p.2) las2 ∈ M.XiFrom (blockSrc p.2) :=
      M.trajAppend_mem_XiFrom (hpath2.mono M.Efeas_subset_E) hlas2_Xi
    have hord_pair :
        (M.ret R (trajAppend (List.ofFn p.1) las1) < M.ret R (trajAppend (List.ofFn p.2) las2) ↔
         M.ret R' (trajAppend (List.ofFn p.1) las1) < M.ret R' (trajAppend (List.ofFn p.2) las2)) ∧
        (M.ret R (trajAppend (List.ofFn p.2) las2) < M.ret R (trajAppend (List.ofFn p.1) las1) ↔
         M.ret R' (trajAppend (List.ofFn p.2) las2) < M.ret R' (trajAppend (List.ofFn p.1) las1)) := by
      rcases hp.2.2.2 with ⟨hs1, hs2⟩ | hsame
      · have h1 : trajAppend (List.ofFn p.1) las1 ∈ M.Xi := Set.mem_biUnion hs1 hξ₁_from
        have h2 : trajAppend (List.ofFn p.2) las2 ∈ M.Xi := Set.mem_biUnion hs2 hξ₂_from
        exact ⟨M.ordEquiv_lt_iff hord h1 h2, M.ordEquiv_lt_iff hord h2 h1⟩
      · have hs1_feas : blockSrc p.1 ∈ M.Sfeas := (hp.1.1 ⟨0, Nat.zero_lt_succ D⟩).2
        rw [← hsame] at hξ₂_from
        exact ⟨M.ordEquiv_statewise_lt_iff hord hs1_feas hξ₁_from hξ₂_from,
               M.ordEquiv_statewise_lt_iff hord hs1_feas hξ₂_from hξ₁_from⟩
    have hinner' : rInner R' ((σ : ℝ) • (M.occ (trajAppend (List.ofFn p.1) las1) -
        M.occ (trajAppend (List.ofFn p.2) las2))) =
        (σ : ℝ) * (M.ret R' (trajAppend (List.ofFn p.1) las1) -
          M.ret R' (trajAppend (List.ofFn p.2) las2)) := by
      simp only [rInner, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
      rw [M.ret_eq_rInner_occ, M.ret_eq_rInner_occ]
      simp only [rInner, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun e _ => by ring
    rw [hinner']
    rcases hσ_pm with rfl | rfl
    · have hposR : 0 < M.ret R (trajAppend (List.ofFn p.1) las1) -
          M.ret R (trajAppend (List.ofFn p.2) las2) := by
        unfold realSign at hsign_eq
        rcases lt_trichotomy (M.ret R (trajAppend (List.ofFn p.1) las1) -
            M.ret R (trajAppend (List.ofFn p.2) las2)) 0 with hlt | heq | hgt
        · rw [if_neg (not_lt.2 hlt.le), if_pos hlt] at hsign_eq; omega
        · rw [heq, if_neg (lt_irrefl _), if_neg (lt_irrefl _)] at hsign_eq; omega
        · exact hgt
      have hposR' : 0 < M.ret R' (trajAppend (List.ofFn p.1) las1) -
          M.ret R' (trajAppend (List.ofFn p.2) las2) :=
        sub_pos.2 (hord_pair.2.1 (sub_pos.1 hposR))
      simp only [Int.cast_one, one_mul]; exact hposR'
    · have hnegR : M.ret R (trajAppend (List.ofFn p.1) las1) -
          M.ret R (trajAppend (List.ofFn p.2) las2) < 0 := by
        unfold realSign at hsign_eq
        rcases lt_trichotomy (M.ret R (trajAppend (List.ofFn p.1) las1) -
            M.ret R (trajAppend (List.ofFn p.2) las2)) 0 with hlt | heq | hgt
        · exact hlt
        · rw [heq, if_neg (lt_irrefl _), if_neg (lt_irrefl _)] at hsign_eq; omega
        · rw [if_pos hgt] at hsign_eq; omega
      have hnegR' : M.ret R' (trajAppend (List.ofFn p.1) las1) -
          M.ret R' (trajAppend (List.ofFn p.2) las2) < 0 :=
        sub_neg.2 (hord_pair.1.1 (sub_neg.1 hnegR))
      simp only [Int.cast_neg, Int.cast_one]
      linarith
  · intro hpos
    -- Prove ∀ ξ, ζ ∈ M.Xi, M.ret R ξ < M.ret R ζ → M.ret R' ξ < M.ret R' ζ, and conversely
    have hlt_imp : ∀ ξ ∈ M.Xi, ∀ ζ ∈ M.Xi, ξ ≠ ζ →
        (M.ret R ξ < M.ret R ζ → M.ret R' ξ < M.ret R' ζ) ∧
        (M.ret R ζ < M.ret R ξ → M.ret R' ζ < M.ret R' ξ) := by
      intro ξ hξ ζ hζ hne
      let k := firstDiff ξ ζ hne
      let u : Fin (D + 1) → Edge S A := fun i => ξ (k + i.1)
      let v : Fin (D + 1) → Edge S A := fun i => ζ (k + i.1)
      rcases Set.mem_iUnion₂.1 hξ with ⟨s1, hs1, hξ1⟩
      rcases Set.mem_iUnion₂.1 hζ with ⟨s2, hs2, hζ2⟩
      have hu_block : M.IsFeasBlock D u := by
        refine ⟨fun i => M.Xi_mem_Efeas hξ (k + i.1), fun i hi => ?_⟩
        simpa [u, Nat.add_assoc] using hξ1.2.2 (k + i)
      have hv_block : M.IsFeasBlock D v := by
        refine ⟨fun i => M.Xi_mem_Efeas hζ (k + i.1), fun i hi => ?_⟩
        simpa [v, Nat.add_assoc] using hζ2.2.2 (k + i)
      have huv_ne : u ⟨0, Nat.zero_lt_succ D⟩ ≠ v ⟨0, Nat.zero_lt_succ D⟩ := by
        simpa [u, v] using firstDiff_spec hne
      have huv_src : (blockSrc u ∈ M.S0 ∧ blockSrc v ∈ M.S0) ∨ blockSrc u = blockSrc v := by
        cases hk : k with
        | zero =>
            left
            have h1 : blockSrc u = s1 := by simp [blockSrc, u, hk, hξ1.2.1]
            have h2 : blockSrc v = s2 := by simp [blockSrc, v, hk, hζ2.2.1]
            rw [h1, h2]; exact ⟨hs1, hs2⟩
        | succ m =>
            right
            have hprev : ξ m = ζ m := firstDiff_min hne (by omega)
            have h1 : (ξ (m + 1)).1 = (ξ m).2.2 := (hξ1.2.2 m).symm
            have h2 : (ζ (m + 1)).1 = (ζ m).2.2 := (hζ2.2.2 m).symm
            simp only [blockSrc, u, v, hk, add_zero]
            rw [h1, h2, hprev]
      have hp_mem : (u, v) ∈ M.PD D := ⟨hu_block, hv_block, huv_ne, huv_src⟩
      obtain ⟨σ, hσ_pm, hσ_const⟩ := hla (u, v) hp_mem
      let η₁ := trajTail (k + (D + 1)) ξ
      let η₂ := trajTail (k + (D + 1)) ζ
      have hη₁ : η₁ ∈ M.XiFrom (blockEnd u) := by
        have ht := M.trajTail_mem_XiFrom hξ1 (k + (D + 1))
        have hlink : (ξ (k + (D + 1))).1 = (ξ (k + D)).2.2 := by
          simpa [Nat.add_assoc] using (hξ1.2.2 (k + D)).symm
        simpa [η₁, blockEnd, u, hlink] using ht
      have hη₂ : η₂ ∈ M.XiFrom (blockEnd v) := by
        have ht := M.trajTail_mem_XiFrom hζ2 (k + (D + 1))
        have hlink : (ζ (k + (D + 1))).1 = (ζ (k + D)).2.2 := by
          simpa [Nat.add_assoc] using (hζ2.2.2 (k + D)).symm
        simpa [η₂, blockEnd, v, hlink] using ht
      have htail_eq1 : trajTail k ξ = trajAppend (List.ofFn u) η₁ := by
        have htake : trajTake (D + 1) (trajTail k ξ) = List.ofFn u := by
          simp only [trajTake, u, trajTail]
          congr 1; funext i; congr 1; omega
        rw [← htake]
        have ht2 : trajTail (D + 1) (trajTail k ξ) = η₁ := by
          rw [trajTail_add]
        rw [← ht2, trajAppend_trajTake_trajTail]
      have htail_eq2 : trajTail k ζ = trajAppend (List.ofFn v) η₂ := by
        have htake : trajTake (D + 1) (trajTail k ζ) = List.ofFn v := by
          simp only [trajTake, v, trajTail]
          congr 1; funext i; congr 1; omega
        rw [← htake]
        have ht2 : trajTail (D + 1) (trajTail k ζ) = η₂ := by
          rw [trajTail_add]
        rw [← ht2, trajAppend_trajTake_trajTail]
      have hpre_eq : trajTake k ξ = trajTake k ζ := by
        simp only [trajTake]
        congr 1; funext i; exact firstDiff_min hne i.2
      have hsplit_diff : ∀ Q : Reward S A,
          M.ret Q ξ - M.ret Q ζ =
            M.γ ^ k * (M.ret Q (trajAppend (List.ofFn u) η₁) -
              M.ret Q (trajAppend (List.ofFn v) η₂)) := by
        intro Q
        rw [M.ret_split Q k ξ, M.ret_split Q k ζ, hpre_eq, htail_eq1, htail_eq2]
        simp only [pathMap, trajTake_length]; ring
      obtain ⟨las1Max, hlas1Max_mem, hlas1Max⟩ :=
        (M.lemma72_lasso_extremum R' (M.isFeasBlock_end_mem_Sfeas hu_block)).1
      obtain ⟨las1Min, hlas1Min_mem, hlas1Min⟩ :=
        (M.lemma72_lasso_extremum R' (M.isFeasBlock_end_mem_Sfeas hu_block)).2
      obtain ⟨las2Max, hlas2Max_mem, hlas2Max⟩ :=
        (M.lemma72_lasso_extremum R' (M.isFeasBlock_end_mem_Sfeas hv_block)).1
      obtain ⟨las2Min, hlas2Min_mem, hlas2Min⟩ :=
        (M.lemma72_lasso_extremum R' (M.isFeasBlock_end_mem_Sfeas hv_block)).2
      have hγk : 0 < M.γ ^ k := pow_pos M.hγ0 k
      have hsign_η := hσ_const η₁ hη₁ η₂ hη₂
      have hinner_eval : ∀ (σ' : Int) (ξ₁ ξ₂ : ℕ → Edge S A),
          rInner R' ((σ' : ℝ) • (M.occ ξ₁ - M.occ ξ₂)) = (σ' : ℝ) * (M.ret R' ξ₁ - M.ret R' ξ₂) := by
        intro σ' ξ₁ ξ₂
        simp only [rInner, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
        rw [M.ret_eq_rInner_occ, M.ret_eq_rInner_occ]
        simp only [rInner, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun e _ => by ring
      constructor
      · intro hltR
        have hnegR : M.ret R (trajAppend (List.ofFn u) η₁) -
            M.ret R (trajAppend (List.ofFn v) η₂) < 0 := by
          have := hsplit_diff R
          nlinarith
        have hσ_neg : σ = -1 := by
          rw [← hsign_η]; unfold realSign; rw [if_neg (not_lt.2 hnegR.le), if_pos hnegR]
        have hfacet_mem : (-1 : ℝ) • (M.occ (trajAppend (List.ofFn u) las1Max) -
            M.occ (trajAppend (List.ofFn v) las2Min)) ∈ M.FiniteFacets R D := by
          refine ⟨(u, v), hp_mem, las1Max, hlas1Max_mem, las2Min, hlas2Min_mem, ?_⟩
          have hs := hσ_const las1Max (M.lassos_subset_XiFrom (M.isFeasBlock_end_mem_Sfeas hu_block) hlas1Max_mem)
            las2Min (M.lassos_subset_XiFrom (M.isFeasBlock_end_mem_Sfeas hv_block) hlas2Min_mem)
          rw [hs, hσ_neg]; simp
        have hfpos := hpos _ hfacet_mem
        have h1 := hinner_eval (-1) (trajAppend (List.ofFn u) las1Max) (trajAppend (List.ofFn v) las2Min)
        simp only [Int.cast_neg, Int.cast_one] at h1
        rw [h1] at hfpos
        have hneg_las : M.ret R' (trajAppend (List.ofFn u) las1Max) <
            M.ret R' (trajAppend (List.ofFn v) las2Min) := by linarith
        have hle1 : M.ret R' (trajAppend (List.ofFn u) η₁) ≤
            M.ret R' (trajAppend (List.ofFn u) las1Max) := by
          rw [M.ret_append, M.ret_append]; simp only [pathMap]
          have := hlas1Max η₁ hη₁; have := pow_pos M.hγ0 (List.ofFn u).length; nlinarith
        have hle2 : M.ret R' (trajAppend (List.ofFn v) las2Min) ≤
            M.ret R' (trajAppend (List.ofFn v) η₂) := by
          rw [M.ret_append, M.ret_append]; simp only [pathMap]
          have := hlas2Min η₂ hη₂; have := pow_pos M.hγ0 (List.ofFn v).length; nlinarith
        have hdiff' := hsplit_diff R'
        nlinarith
      · intro hgtR
        have hposR : 0 < M.ret R (trajAppend (List.ofFn u) η₁) -
            M.ret R (trajAppend (List.ofFn v) η₂) := by
          have := hsplit_diff R
          nlinarith
        have hσ_pos : σ = 1 := by
          rw [← hsign_η]; unfold realSign; rw [if_pos hposR]
        have hfacet_mem : (1 : ℝ) • (M.occ (trajAppend (List.ofFn u) las1Min) -
            M.occ (trajAppend (List.ofFn v) las2Max)) ∈ M.FiniteFacets R D := by
          refine ⟨(u, v), hp_mem, las1Min, hlas1Min_mem, las2Max, hlas2Max_mem, ?_⟩
          have hs := hσ_const las1Min (M.lassos_subset_XiFrom (M.isFeasBlock_end_mem_Sfeas hu_block) hlas1Min_mem)
            las2Max (M.lassos_subset_XiFrom (M.isFeasBlock_end_mem_Sfeas hv_block) hlas2Max_mem)
          rw [hs, hσ_pos]; simp
        have hfpos := hpos _ hfacet_mem
        have h1 := hinner_eval 1 (trajAppend (List.ofFn u) las1Min) (trajAppend (List.ofFn v) las2Max)
        simp only [Int.cast_one, one_mul] at h1
        rw [h1] at hfpos
        have hpos_las : M.ret R' (trajAppend (List.ofFn v) las2Max) <
            M.ret R' (trajAppend (List.ofFn u) las1Min) := by linarith
        have hle1 : M.ret R' (trajAppend (List.ofFn u) las1Min) ≤
            M.ret R' (trajAppend (List.ofFn u) η₁) := by
          rw [M.ret_append, M.ret_append]; simp only [pathMap]
          have := hlas1Min η₁ hη₁; have := pow_pos M.hγ0 (List.ofFn u).length; nlinarith
        have hle2 : M.ret R' (trajAppend (List.ofFn v) η₂) ≤
            M.ret R' (trajAppend (List.ofFn v) las2Max) := by
          rw [M.ret_append, M.ret_append]; simp only [pathMap]
          have := hlas2Max η₂ hη₂; have := pow_pos M.hγ0 (List.ofFn v).length; nlinarith
        have hdiff' := hsplit_diff R'
        nlinarith
    -- Also no distinct trajectories can tie under R (since σ ∈ {1, -1})
    have hinjR : ∀ ξ ∈ M.Xi, ∀ ζ ∈ M.Xi, ξ ≠ ζ → M.ret R ξ ≠ M.ret R ζ := by
      intro ξ hξ ζ hζ hne heq
      let k := firstDiff ξ ζ hne
      let u : Fin (D + 1) → Edge S A := fun i => ξ (k + i.1)
      let v : Fin (D + 1) → Edge S A := fun i => ζ (k + i.1)
      rcases Set.mem_iUnion₂.1 hξ with ⟨s1, hs1, hξ1⟩
      rcases Set.mem_iUnion₂.1 hζ with ⟨s2, hs2, hζ2⟩
      have hu_block : M.IsFeasBlock D u :=
        ⟨fun i => M.Xi_mem_Efeas hξ (k + i.1), fun i hi => by simpa [u, Nat.add_assoc] using hξ1.2.2 (k + i)⟩
      have hv_block : M.IsFeasBlock D v :=
        ⟨fun i => M.Xi_mem_Efeas hζ (k + i.1), fun i hi => by simpa [v, Nat.add_assoc] using hζ2.2.2 (k + i)⟩
      have huv_src : (blockSrc u ∈ M.S0 ∧ blockSrc v ∈ M.S0) ∨ blockSrc u = blockSrc v := by
        cases hk : k with
        | zero =>
            left
            exact ⟨by simp [blockSrc, u, hk, hξ1.2.1, hs1], by simp [blockSrc, v, hk, hζ2.2.1, hs2]⟩
        | succ m =>
            right
            have hprev : ξ m = ζ m := firstDiff_min hne (by omega)
            simp only [blockSrc, u, v, hk, add_zero]
            rw [(hξ1.2.2 m).symm, (hζ2.2.2 m).symm, hprev]
      obtain ⟨σ, hσ_pm, hσ_const⟩ := hla (u, v) ⟨hu_block, hv_block, by simpa [u, v] using firstDiff_spec hne, huv_src⟩
      let η₁ := trajTail (k + (D + 1)) ξ
      let η₂ := trajTail (k + (D + 1)) ζ
      have hη₁ : η₁ ∈ M.XiFrom (blockEnd u) := by
        have ht := M.trajTail_mem_XiFrom hξ1 (k + (D + 1))
        have hlink : (ξ (k + (D + 1))).1 = (ξ (k + D)).2.2 := by simpa [Nat.add_assoc] using (hξ1.2.2 (k + D)).symm
        simpa [η₁, blockEnd, u, hlink] using ht
      have hη₂ : η₂ ∈ M.XiFrom (blockEnd v) := by
        have ht := M.trajTail_mem_XiFrom hζ2 (k + (D + 1))
        have hlink : (ζ (k + (D + 1))).1 = (ζ (k + D)).2.2 := by simpa [Nat.add_assoc] using (hζ2.2.2 (k + D)).symm
        simpa [η₂, blockEnd, v, hlink] using ht
      have htail1 : trajTail k ξ = trajAppend (List.ofFn u) η₁ := by
        have htake : trajTake (D + 1) (trajTail k ξ) = List.ofFn u := by
          simp only [trajTake, u, trajTail]; congr 1; funext i; congr 1; omega
        dsimp only [η₁]
        rw [← htake, ← trajTail_add, trajAppend_trajTake_trajTail]
      have htail2 : trajTail k ζ = trajAppend (List.ofFn v) η₂ := by
        have htake : trajTake (D + 1) (trajTail k ζ) = List.ofFn v := by
          simp only [trajTake, v, trajTail]; congr 1; funext i; congr 1; omega
        dsimp only [η₂]
        rw [← htake, ← trajTail_add, trajAppend_trajTake_trajTail]
      have hpre_eq : trajTake k ξ = trajTake k ζ := by
        simp only [trajTake]; congr 1; funext i; exact firstDiff_min hne i.2
      have hsub0 : M.ret R (trajAppend (List.ofFn u) η₁) -
          M.ret R (trajAppend (List.ofFn v) η₂) = 0 := by
        have h1 : M.ret R ξ - M.ret R ζ = 0 := sub_eq_zero.2 heq
        rw [M.ret_split R k ξ, M.ret_split R k ζ, hpre_eq, htail1, htail2] at h1
        simp only [pathMap, trajTake_length] at h1
        have hmul : M.γ ^ k * (M.ret R (trajAppend (List.ofFn u) η₁) -
            M.ret R (trajAppend (List.ofFn v) η₂)) = 0 := by linarith
        exact (mul_eq_zero.1 hmul).resolve_left (pow_pos M.hγ0 k).ne'
      have hsign0 := hσ_const η₁ hη₁ η₂ hη₂
      rw [hsub0, (realSign_eq_zero_iff 0).2 rfl] at hsign0
      rcases hσ_pm with rfl | rfl <;> omega
    -- Conclude OrdEquiv R R'
    intro ξ hξ ζ hζ
    by_cases heq : ξ = ζ
    · subst heq; simp
    · rcases lt_or_gt_of_ne (hinjR ξ hξ ζ hζ heq) with hlt | hgt
      · have hlt' := (hlt_imp ξ hξ ζ hζ heq).1 hlt
        exact ⟨fun _ => hlt'.le, fun _ => hlt.le⟩
      · have hgt' := (hlt_imp ξ hξ ζ hζ heq).2 hgt
        exact ⟨fun h => absurd h (not_le_of_gt hgt), fun h => absurd h (not_le_of_gt hgt')⟩

-- Theorem 4 Part 2: Finite trajectory space characterization & hyperplane arrangement face
theorem theorem4_part2_finite_xi (M : MDPModel S A) :
    (M.Xi.Finite ↔
      ∀ C : Set S, M.IsSCC C → (M.EdgeIn C).Nonempty →
        ∀ s ∈ C, { e ∈ M.Efeas | e.1 = s }.Subsingleton) ∧
    (M.Xi.Finite → M.DSet.Finite ∧
      ∀ R : Reward S A,
        M.EquivClass R = { R' | (∀ d ∈ M.DSet, 0 < rInner R d → 0 < rInner R' d) ∧
                                (∀ d ∈ M.DSet, rInner R d = 0 → rInner R' d = 0) }) := by
  constructor
  · constructor
    · intro hfin C hC hne s hs e1 he1 e2 he2
      by_contra hne_e
      -- Construct a nonempty cycle cyc in EdgeIn C starting at s
      rcases hne with ⟨eStar, heStar⟩
      obtain ⟨p1, hp1⟩ := M.scc_reachableIn_edgeIn hC hs heStar.2.1
      obtain ⟨p2, hp2⟩ := M.scc_reachableIn_edgeIn hC heStar.2.2 hs
      let cyc := p1 ++ (eStar :: p2)
      have hcyc_path : IsPathIn (M.EdgeIn C) s s cyc :=
        hp1.append ⟨heStar, rfl, hp2⟩
      have hcyc_len : 1 ≤ cyc.length := by
        dsimp only [cyc]; simp only [List.length_append, List.length_cons]; omega
      have hcyc_head : ∃ c0 rest, cyc = c0 :: rest := by
        cases h : cyc with
        | nil => rw [h] at hcyc_len; simp at hcyc_len
        | cons c0 rest => exact ⟨c0, rest, rfl⟩
      rcases hcyc_head with ⟨c0, rest, hcyc_eq⟩
      have hex_alt : ∃ eAlt ∈ M.Efeas, eAlt.1 = s ∧ eAlt ≠ c0 := by
        by_cases h1 : e1 = c0
        · exact ⟨e2, he2.1, he2.2, fun h2 => hne_e (h1.trans h2.symm)⟩
        · exact ⟨e1, he1.1, he1.2, h1⟩
      rcases hex_alt with ⟨eAlt, heAlt, hsrcAlt, hneAlt⟩
      -- Path α from S0 to s
      rcases hC.1 hs with ⟨s0, hs0, α, hα⟩
      let tailAlt := trajCons eAlt (M.defaultTraj eAlt.2.2)
      have htailAlt : tailAlt ∈ M.XiFrom s := by
        rw [← hsrcAlt]; exact M.trajCons_mem_XiFrom heAlt.1 (M.defaultTraj_mem_XiFrom eAlt.2.2)
      -- Repeat cyc n times then take tailAlt
      let repCyc : ℕ → List (Edge S A) := fun n => Nat.rec [] (fun _ acc => cyc ++ acc) n
      have hrep_path : ∀ n : ℕ, IsPathIn M.E s s (repCyc n) := by
        intro n
        induction n with
        | zero => rfl
        | succ m ih => exact (hcyc_path.mono (fun _ h => h.1.1)).append ih
      have hrep_len : ∀ n : ℕ, (repCyc n).length = n * cyc.length := by
        intro n
        induction n with
        | zero => simp [repCyc]
        | succ m ih =>
            change (cyc ++ repCyc m).length = (m + 1) * cyc.length
            rw [List.length_append, ih, Nat.succ_mul, Nat.add_comm]
      let f : ℕ → ℕ → Edge S A := fun n => trajAppend (α ++ repCyc n) tailAlt
      have hf_mem : ∀ n : ℕ, f n ∈ M.Xi := fun n =>
        Set.mem_biUnion hs0 (M.trajAppend_mem_XiFrom (hα.append (hrep_path n)) htailAlt)
      have hf_inj : Function.Injective f := by
        intro n1 n2 heq
        by_contra hne_n
        have haux_append : ∀ (l : List (Edge S A)) (η : ℕ → Edge S A),
            trajAppend l η l.length = η 0 := by
          intro l η
          induction l with
          | nil => rfl
          | cons _ r ih => exact ih
        have hlt_case : ∀ a b : ℕ, a < b → f a ≠ f b := by
          intro a b hab heq_ab
          let pos := α.length + a * cyc.length
          have h1 : f a pos = eAlt := by
            have hlen : (α ++ repCyc a).length = pos := by
              rw [List.length_append, hrep_len]
            dsimp only [f]
            rw [← hlen, haux_append]
            rfl
          have h2 : f b pos = c0 := by
            have hsplit : repCyc b = repCyc a ++ (cyc ++ repCyc (b - a - 1)) := by
              have hadd : ∀ p q : ℕ, repCyc (p + q) = repCyc p ++ repCyc q := by
                intro p
                induction p with
                | zero => intro q; simp [repCyc]
                | succ p' ih =>
                    intro q
                    have : p' + 1 + q = (p' + q) + 1 := by omega
                    rw [this]
                    change cyc ++ repCyc (p' + q) = (cyc ++ repCyc p') ++ repCyc q
                    rw [ih q]
                    exact (List.append_assoc cyc (repCyc p') (repCyc q)).symm
              have hb_eq : b = a + (b - a - 1 + 1) := by omega
              conv_lhs => rw [hb_eq]
              exact hadd a (b - a - 1 + 1)
            have hlen : (α ++ repCyc a).length = pos := by
              rw [List.length_append, hrep_len]
            dsimp only [f]
            rw [hsplit, ← List.append_assoc, trajAppend_append, ← hlen, haux_append,
              hcyc_eq, List.cons_append, trajAppend_cons]
            rfl
          have hcontra := congrFun heq_ab pos
          rw [h1, h2] at hcontra
          exact hneAlt hcontra
        rcases lt_or_gt_of_ne hne_n with hlt | hgt
        · exact hlt_case n1 n2 hlt heq
        · exact hlt_case n2 n1 hgt heq.symm
      have hinf : (Set.range f).Infinite := Set.infinite_range_of_injective hf_inj
      exact hinf (hfin.subset (by rintro _ ⟨n, rfl⟩; exact hf_mem n))
    · intro hout1
      -- Every cyclic state s belongs to an SCC with an edge, hence has out-degree 1 in M.Efeas!
      let Tcyc : Set S := { s ∈ M.Sfeas | ∃ cyc : List (Edge S A), 1 ≤ cyc.length ∧ IsPathIn M.Efeas s s cyc }
      have hTcyc_out1 : ∀ s ∈ Tcyc, { e ∈ M.Efeas | e.1 = s }.Subsingleton := by
        rintro s ⟨hs, cyc, hlen, hcyc⟩
        let Cs : Set S := { v ∈ M.Sfeas | ReachableIn M.Efeas s v ∧ ReachableIn M.Efeas v s }
        have hCs_SCC : M.IsSCC Cs := by
          refine ⟨fun _ h => h.1, ⟨s, hs, ReachableIn.refl _ _, ReachableIn.refl _ _⟩, ?_, ?_⟩
          · intro u hu v hv
            exact hu.2.2.trans hv.2.1
          · intro u hu v hv huv hvu
            exact ⟨hv, hu.2.1.trans huv, hvu.trans hu.2.2⟩
        have hCs_edge : (M.EdgeIn Cs).Nonempty := by
          cases h : cyc with
          | nil => rw [h] at hlen; simp at hlen
          | cons e rest =>
              rw [h] at hcyc
              have hinside := M.scc_path_inside hCs_SCC
                ⟨hs, ReachableIn.refl _ _, ReachableIn.refl _ _⟩
                ⟨hs, ReachableIn.refl _ _, ReachableIn.refl _ _⟩ hcyc
              exact ⟨e, hinside.1⟩
        exact hout1 Cs hCs_SCC hCs_edge s ⟨hs, ReachableIn.refl _ _, ReachableIn.refl _ _⟩
      have hTcyc_closed : ∀ s ∈ Tcyc, ∀ e ∈ M.Efeas, e.1 = s → e.2.2 ∈ Tcyc := by
        rintro s ⟨hs, cyc, hlen, hcyc⟩ e he hsrc
        cases h : cyc with
        | nil => rw [h] at hlen; simp at hlen
        | cons e0 rest =>
            rw [h] at hcyc
            have he_eq : e = e0 := hTcyc_out1 s ⟨hs, cyc, hlen, h ▸ hcyc⟩
              ⟨he, hsrc⟩ ⟨hcyc.1, hcyc.2.1⟩
            subst he_eq
            refine ⟨M.Efeas_tgt_mem_Sfeas he, rest ++ [e], by simp, ?_⟩
            exact hcyc.2.2.append ⟨he, hcyc.2.1, rfl⟩
      have hTcyc_unique : ∀ s ∈ Tcyc, (M.XiFrom s).Subsingleton := by
        intro s hs η₁ h1 η₂ h2
        funext t
        have hstep : ∀ n : ℕ, η₁ n = η₂ n ∧ (η₁ n).2.2 ∈ Tcyc := by
          intro n
          induction n with
          | zero =>
              have he1 : η₁ 0 ∈ M.Efeas := M.XiFrom_mem_Efeas hs.1 h1 0
              have he2 : η₂ 0 ∈ M.Efeas := M.XiFrom_mem_Efeas hs.1 h2 0
              have heq := hTcyc_out1 s hs ⟨he1, h1.2.1⟩ ⟨he2, h2.2.1⟩
              exact ⟨heq, hTcyc_closed s hs (η₁ 0) he1 h1.2.1⟩
          | succ m ih =>
              have hsrc1 : (η₁ (m + 1)).1 = (η₁ m).2.2 := (h1.2.2 m).symm
              have hsrc2 : (η₂ (m + 1)).1 = (η₁ m).2.2 := (h2.2.2 m).symm.trans (by rw [ih.1])
              have he1 : η₁ (m + 1) ∈ M.Efeas := M.XiFrom_mem_Efeas hs.1 h1 (m + 1)
              have he2 : η₂ (m + 1) ∈ M.Efeas := M.XiFrom_mem_Efeas hs.1 h2 (m + 1)
              have heq := hTcyc_out1 _ ih.2 ⟨he1, hsrc1⟩ ⟨he2, hsrc2⟩
              exact ⟨heq, hTcyc_closed _ ih.2 (η₁ (m + 1)) he1 hsrc1⟩
        exact (hstep t).1
      -- Every ξ ∈ M.Xi hits Tcyc at some time ≤ card S, so ξ is determined by trajTake (card S) ξ
      have hhit_le : ∀ ξ ∈ M.Xi, (ξ (Fintype.card S)).1 ∈ Tcyc := by
        intro ξ hξ
        rcases Set.mem_iUnion₂.1 hξ with ⟨s0, hs0, hξ0⟩
        -- Pigeonhole on indices 0..card S
        let f : Fin (Fintype.card S + 1) → S := fun i => (ξ i.1).1
        have hnotinj : ¬ Function.Injective f := fun hinj => by
          have := Fintype.card_le_of_injective f hinj; simp at this
        rw [Function.Injective] at hnotinj; push_neg at hnotinj
        rcases hnotinj with ⟨i, j, hij_eq, hij_ne⟩
        have hex_hit : ∃ t ≤ Fintype.card S, (ξ t).1 ∈ Tcyc := by
          have hpair : ∀ a b : ℕ, a < b → b ≤ Fintype.card S → (ξ a).1 = (ξ b).1 →
              (ξ a).1 ∈ Tcyc := by
            intro a b hab _ heq
            have hp := trajTake_isPathIn (b - a)
              (fun t => M.Xi_mem_Efeas hξ (t + a))
              (fun t => by simpa [trajTail, Nat.add_right_comm] using hξ0.2.2 (t + a))
            simp only [zero_add] at hp
            rw [Nat.sub_add_cancel hab.le, ← heq] at hp
            exact ⟨(M.Xi_mem_Efeas hξ a).2, trajTake (b - a) (trajTail a ξ),
              by rw [trajTake_length]; omega, hp⟩
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne) with hlt | hgt
          · exact ⟨i.1, by omega, hpair i.1 j.1 hlt (by omega) hij_eq⟩
          · exact ⟨j.1, by omega, hpair j.1 i.1 hgt (by omega) hij_eq.symm⟩
        rcases hex_hit with ⟨t, ht, hT⟩
        have hprop : ∀ d : ℕ, (ξ (t + d)).1 ∈ Tcyc := by
          intro d
          induction d with
          | zero => simpa using hT
          | succ m ih =>
              have hsrc : (ξ (t + m + 1)).1 = (ξ (t + m)).2.2 := (hξ0.2.2 (t + m)).symm
              rw [← Nat.add_assoc, hsrc]
              exact hTcyc_closed _ ih (ξ (t + m)) (M.Xi_mem_Efeas hξ (t + m)) rfl
        have hcard_eq : t + (Fintype.card S - t) = Fintype.card S := Nat.add_sub_of_le ht
        simpa [hcard_eq] using hprop (Fintype.card S - t)
      -- Injection from M.Xi into Fin (card S + 1) → Edge S A
      let trunc : (ℕ → Edge S A) → (Fin (Fintype.card S + 1) → Edge S A) := fun ξ i => ξ i.1
      have hinj : Set.InjOn trunc M.Xi := by
        intro ξ hξ ζ hζ htr
        have hpre : ∀ t ≤ Fintype.card S, ξ t = ζ t := fun t ht =>
          congrFun htr ⟨t, by omega⟩
        rcases Set.mem_iUnion₂.1 hξ with ⟨s1, _, hξ1⟩
        rcases Set.mem_iUnion₂.1 hζ with ⟨s2, _, hζ2⟩
        have ht1 : trajTail (Fintype.card S) ξ ∈ M.XiFrom (ξ (Fintype.card S)).1 :=
          M.trajTail_mem_XiFrom hξ1 (Fintype.card S)
        have ht2 : trajTail (Fintype.card S) ζ ∈ M.XiFrom (ξ (Fintype.card S)).1 := by
          rw [hpre (Fintype.card S) le_rfl]
          exact M.trajTail_mem_XiFrom hζ2 (Fintype.card S)
        have htail_eq : trajTail (Fintype.card S) ξ = trajTail (Fintype.card S) ζ :=
          hTcyc_unique _ (hhit_le ξ hξ) ht1 ht2
        funext t
        by_cases ht : t ≤ Fintype.card S
        · exact hpre t ht
        · have hsub : t = (t - Fintype.card S) + Fintype.card S := by omega
          rw [hsub]
          exact congrFun htail_eq (t - Fintype.card S)
      exact Set.Finite.of_finite_image (Set.toFinite _) hinj
  · intro hfin
    have hM_fin : M.MSet.Finite := hfin.image M.occ
    have hD_fin : M.DSet.Finite := by
      have heq : M.DSet = (fun p : Reward S A × Reward S A => p.1 - p.2) '' (M.MSet ×ˢ M.MSet) := by
        ext d
        simp only [DSet, Set.mem_setOf_eq, Set.mem_image, Set.mem_prod, Prod.exists]
        exact ⟨fun ⟨m1, h1, m2, h2, h⟩ => ⟨m1, m2, ⟨h1, h2⟩, h.symm⟩,
               fun ⟨m1, m2, ⟨h1, h2⟩, h⟩ => ⟨m1, h1, m2, h2, h.symm⟩⟩
      rw [heq]
      exact (hM_fin.prod hM_fin).image _
    refine ⟨hD_fin, fun R => ?_⟩
    ext R'
    change M.OrdEquiv R R' ↔ _
    rw [M.ordEquiv_iff_sign_DSet]
    constructor
    · intro h
      refine ⟨fun d hd hpos => ?_, fun d hd hzero => ?_⟩
      · have hs := (realSign_eq_iff _ _).1 (h d hd)
        exact hs.1.2 hpos
      · have hs := h d hd
        rw [hzero, (realSign_eq_zero_iff 0).2 rfl, realSign_eq_zero_iff] at hs
        exact hs
    · rintro ⟨hpos, hzero⟩ d hd
      have hneg_mem : -d ∈ M.DSet := by
        rcases hd with ⟨m1, h1, m2, h2, rfl⟩
        exact ⟨m2, h2, m1, h1, by ext e; simp⟩
      have hinner_neg : ∀ Q : Reward S A, rInner Q (-d) = -rInner Q d := fun Q => by
        simp [rInner, Finset.sum_neg_distrib]
      rw [realSign_eq_iff]
      rcases lt_trichotomy (rInner R d) 0 with hlt | heq | hgt
      · have hpos_neg : 0 < rInner R (-d) := by rw [hinner_neg]; linarith
        have hpos_neg' : 0 < rInner R' (-d) := hpos (-d) hneg_mem hpos_neg
        have hlt' : rInner R' d < 0 := by rw [hinner_neg] at hpos_neg'; linarith
        exact ⟨⟨fun h => absurd h (not_lt.2 hlt'.le), fun h => absurd h (not_lt.2 hlt.le)⟩,
               ⟨fun _ => hlt, fun _ => hlt'⟩⟩
      · have heq' : rInner R' d = 0 := hzero d hd heq
        simp [heq, heq']
      · have hgt' : 0 < rInner R' d := hpos d hd hgt
        exact ⟨⟨fun _ => hgt, fun _ => hgt'⟩,
               ⟨fun h => absurd h (not_lt.2 hgt'.le), fun h => absurd h (not_lt.2 hgt.le)⟩⟩

-- Theorem 4 Part 3: 4-way structural stability equivalence for γ ∈ (0, 1/2)
theorem theorem4_part3_equiv_lt_half (M : MDPModel S A) (hγhalf : M.γ < 1 / 2) (R : Reward S A) :
    let condA : Prop := Set.InjOn (M.ret R) M.Xi
    let condB : Prop := R ∈ interior (M.EquivClass R)
    let condC : Prop := ∃ c : ℝ, 0 < c ∧
      ∀ ξ ∈ M.Xi, ∀ ζ ∈ M.Xi, ∀ hne : ξ ≠ ζ,
        c * M.γ ^ (firstDiff ξ ζ hne) ≤ |M.ret R ξ - M.ret R ζ|
    let condD : Prop := ∃ D : ℕ, M.HasFiniteLookahead R D
    (condA ↔ condB) ∧ (condB ↔ condC) ∧ (condC ↔ condD) := by
  intro condA condB condC condD
  -- (d) → (b)
  have hDB : condD → condB := by
    rintro ⟨D, hla⟩
    obtain ⟨hfin, hcone⟩ := M.theorem4_part1_polyhedral_cone hla
    have hopen : IsOpen (M.EquivClass R) := by
      rw [hcone]
      have heq : { R' : Reward S A | ∀ d ∈ M.FiniteFacets R D, 0 < rInner R' d } =
          ⋂ d ∈ M.FiniteFacets R D, { R' : Reward S A | 0 < rInner R' d } := by
        ext R'; simp
      rw [heq]
      refine hfin.isOpen_biInter fun d _ => ?_
      have hcont : Continuous (fun R' : Reward S A => rInner R' d) :=
        continuous_finset_sum Finset.univ fun e _ => (continuous_apply e).mul continuous_const
      exact isOpen_Ioi.preimage hcont
    exact mem_interior.2 ⟨M.EquivClass R, subset_rfl, hopen, M.ordEquiv_refl R⟩
  -- (b) → (a)
  have hBA : condB → condA := by
    intro hB ξ hξ ζ hζ heq_ret
    by_contra hne
    let d : Reward S A := M.occ ξ - M.occ ζ
    have hd_ne : d ≠ 0 := by
      intro h0
      have hocc_eq : M.occ ξ = M.occ ζ := sub_eq_zero.1 h0
      exact hne ((M.lemma73_occ_bounds_lt_half hγhalf).2 hξ hζ hocc_eq)
    have hdd_pos : 0 < rInner d d := by
      obtain ⟨e0, he0⟩ : ∃ e0 : Edge S A, d e0 ≠ 0 := by
        by_contra hall; push_neg at hall; exact hd_ne (funext hall)
      have hsq_pos : 0 < d e0 * d e0 := mul_self_pos.2 he0
      have hle : d e0 * d e0 ≤ ∑ e : Edge S A, d e * d e :=
        Finset.single_le_sum (f := fun e => d e * d e) (fun e _ => mul_self_nonneg _) (Finset.mem_univ e0)
      exact lt_of_lt_of_le hsq_pos hle
    have hRd0 : rInner R d = 0 := by
      simp only [d, rInner_sub_right, ← M.ret_eq_rInner_occ]
      exact sub_eq_zero.2 heq_ret
    have hline_cont : Continuous (fun t : ℝ => R + t • d) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hmem0 : M.EquivClass R ∈ nhds (R + (0 : ℝ) • d) := by
      simpa using mem_interior_iff_mem_nhds.1 hB
    have hev : ∀ᶠ t : ℝ in nhds 0, R + t • d ∈ M.EquivClass R :=
      hline_cont.continuousAt.preimage_mem_nhds hmem0
    rw [Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨δ, hδ_pos, hδ⟩
    let t := δ / 2
    have ht_pos : 0 < t := half_pos hδ_pos
    have ht_mem : R + t • d ∈ M.EquivClass R :=
      hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; dsimp only [t]; linarith)
    have hsign := (M.ordEquiv_iff_sign_DSet R (R + t • d)).1 ht_mem d
      ⟨M.occ ξ, ⟨ξ, hξ, rfl⟩, M.occ ζ, ⟨ζ, hζ, rfl⟩, rfl⟩
    have hrhs_pos : 0 < rInner (R + t • d) d := by
      rw [rInner_add_left, rInner_smul_left, hRd0, zero_add]
      exact mul_pos ht_pos hdd_pos
    rw [hRd0] at hsign
    have h1 := (realSign_eq_iff _ _).1 hsign
    exact (lt_irrefl 0) (h1.1.1 hrhs_pos)
  -- (a) → (c)
  have hAC : condA → condC := by
    intro hA
    by_contra hno
    dsimp only [condC] at hno
    push_neg at hno
    -- For each n : ℕ, pick ξ n ≠ ζ n ∈ M.Xi with |ret R (ξ n) - ret R (ζ n)| < (1/(n+1)) * γ^k_n
    have hex : ∀ n : ℕ, ∃ (ξ ζ : ℕ → Edge S A) (hne : ξ ≠ ζ),
        ξ ∈ M.Xi ∧ ζ ∈ M.Xi ∧
        |M.ret R ξ - M.ret R ζ| < (1 / ((n : ℝ) + 1)) * M.γ ^ firstDiff ξ ζ hne := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨ξ, hξ, ζ, hζ, hne, hlt⟩ := hno (1 / ((n : ℝ) + 1)) hpos
      exact ⟨ξ, ζ, hne, hξ, hζ, hlt⟩
    let ξs : ℕ → (ℕ → Edge S A) := fun n => (hex n).choose
    let ζs : ℕ → (ℕ → Edge S A) := fun n => (hex n).choose_spec.choose
    let hnes : ∀ n, ξs n ≠ ζs n := fun n => (hex n).choose_spec.choose_spec.choose
    have hξs : ∀ n, ξs n ∈ M.Xi := fun n => (hex n).choose_spec.choose_spec.choose_spec.1
    have hζs : ∀ n, ζs n ∈ M.Xi := fun n => (hex n).choose_spec.choose_spec.choose_spec.2.1
    have hlts : ∀ n, |M.ret R (ξs n) - M.ret R (ζs n)| <
        (1 / ((n : ℝ) + 1)) * M.γ ^ firstDiff (ξs n) (ζs n) (hnes n) :=
      fun n => (hex n).choose_spec.choose_spec.choose_spec.2.2
    -- Set discrete topology on Edge S A for compactness of (ℕ → Edge S A) × (ℕ → Edge S A)
    letI : TopologicalSpace (Edge S A) := ⊥
    haveI : DiscreteTopology (Edge S A) := ⟨rfl⟩
    have hcont_ret : Continuous (M.ret R) := M.continuous_ret_discrete R
    have hfirst_count : FirstCountableTopology (ℕ → Edge S A) := inferInstance
    have hex_subseq : ∀ {T : Set ℕ}, T.Infinite → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m, φ m ∈ T := by
      intro T hT
      let φ : ℕ → ℕ := Nat.rec hT.nonempty.some (fun _ prev => (hT.exists_gt prev).choose)
      have hmem : ∀ m, φ m ∈ T := by
        intro m; cases m with
        | zero => exact hT.nonempty.some_mem
        | succ n => exact (hT.exists_gt (φ n)).choose_spec.1
      have hstep : ∀ n, φ n < φ (n + 1) := fun n => (hT.exists_gt (φ n)).choose_spec.2
      exact ⟨φ, strictMono_nat_of_lt_succ hstep, hmem⟩
    -- Case split: firstDiff = 0 infinitely often vs firstDiff ≥ 1 infinitely often
    by_cases hzero_inf : { n : ℕ | firstDiff (ξs n) (ζs n) (hnes n) = 0 }.Infinite
    · -- Case 1: extract strictly increasing subsequence φ with firstDiff = 0
      obtain ⟨φ, hφ_strict, hφ_k0⟩ := hex_subseq hzero_inf
      have hφ_ge : ∀ m : ℕ, m ≤ φ m := hφ_strict.id_le
      have hcomp_prod : IsCompact (M.Xi ×ˢ M.Xi) :=
        M.isCompact_Xi_discrete.prod M.isCompact_Xi_discrete
      obtain ⟨⟨ξ, ζ⟩, ⟨hξ, hζ⟩, ψ, hψ_strict, htend⟩ :=
        hcomp_prod.tendsto_subseq (x := fun m => (ξs (φ m), ζs (φ m)))
          (fun m => ⟨hξs (φ m), hζs (φ m)⟩)
      have hne0 : ξ 0 ≠ ζ 0 := by
        have hcl : IsClosed { p : (ℕ → Edge S A) × (ℕ → Edge S A) | p.1 0 ≠ p.2 0 } := by
          have happ : Continuous (fun p : (ℕ → Edge S A) × (ℕ → Edge S A) => (p.1 0, p.2 0)) :=
            ((continuous_apply (ι := ℕ) (A := fun _ => Edge S A) 0).comp continuous_fst).prodMk
              ((continuous_apply (ι := ℕ) (A := fun _ => Edge S A) 0).comp continuous_snd)
          exact (isClosed_discrete { q : Edge S A × Edge S A | q.1 ≠ q.2 }).preimage happ
        exact hcl.mem_of_tendsto htend (Filter.Eventually.of_forall fun m => by
          have h0 := firstDiff_spec (hnes (φ (ψ m)))
          rwa [hφ_k0 (ψ m)] at h0)
      have hret_eq : M.ret R ξ = M.ret R ζ := by
        have htend_diff : Filter.Tendsto
            (fun m => |M.ret R (ξs (φ (ψ m))) - M.ret R (ζs (φ (ψ m)))|)
            Filter.atTop (nhds |M.ret R ξ - M.ret R ζ|) := by
          have h1 := ((hcont_ret.comp continuous_fst).sub (hcont_ret.comp continuous_snd)).abs
          exact h1.continuousAt.tendsto.comp htend
        have htend0 : Filter.Tendsto
            (fun m => |M.ret R (ξs (φ (ψ m))) - M.ret R (ζs (φ (ψ m)))|)
            Filter.atTop (nhds 0) := by
          refine squeeze_zero (fun _ => abs_nonneg _) (fun m => ?_)
            (tendsto_one_div_add_atTop_nhds_zero_nat)
          have h1 := hlts (φ (ψ m))
          rw [hφ_k0 (ψ m), pow_zero, mul_one] at h1
          have hle_m : (m : ℝ) + 1 ≤ (φ (ψ m) : ℝ) + 1 := by
            have : m ≤ φ (ψ m) := (hψ_strict.id_le m).trans (hφ_ge (ψ m))
            exact_mod_cast Nat.add_le_add_right this 1
          have hdiv_le : 1 / ((φ (ψ m) : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) hle_m
          exact h1.le.trans hdiv_le
        have h0 : |M.ret R ξ - M.ret R ζ| = 0 := tendsto_nhds_unique htend_diff htend0
        linarith [abs_eq_zero.1 h0]
      exact hne0 (congrFun (hA hξ hζ hret_eq) 0)
    · -- Case 2: firstDiff ≥ 1 for all sufficiently large n; strip common prefix
      have hge1_inf : { n : ℕ | 1 ≤ firstDiff (ξs n) (ζs n) (hnes n) }.Infinite := by
        have hfin0 : { n : ℕ | firstDiff (ξs n) (ζs n) (hnes n) = 0 }.Finite :=
          Set.not_infinite.1 hzero_inf
        have hunion : ({ n : ℕ | firstDiff (ξs n) (ζs n) (hnes n) = 0 } ∪
            { n : ℕ | 1 ≤ firstDiff (ξs n) (ζs n) (hnes n) }) = Set.univ := by
          ext n; simp; omega
        by_contra hfin1
        have hfin1' : { n : ℕ | 1 ≤ firstDiff (ξs n) (ζs n) (hnes n) }.Finite :=
          Set.not_infinite.1 hfin1
        have huniv_fin : (Set.univ : Set ℕ).Finite := hunion ▸ hfin0.union hfin1'
        exact Set.infinite_univ huniv_fin
      obtain ⟨φ, hφ_strict, hφ_ge1⟩ := hex_subseq hge1_inf
      let st : ℕ → S := fun m => (ξs (φ m) (firstDiff (ξs (φ m)) (ζs (φ m)) (hnes (φ m)))).1
      obtain ⟨sStar, hsStar_inf_coe⟩ := Finite.exists_infinite_fiber st
      have hsStar_inf : { m : ℕ | st m = sStar }.Infinite := Set.infinite_coe_iff.1 hsStar_inf_coe
      obtain ⟨ρ, hρ_strict, hρ_st⟩ := hex_subseq hsStar_inf
      have hρ_st_eq : ∀ j, st (ρ j) = sStar := hρ_st
      have hsStar_feas : sStar ∈ M.Sfeas := by
        rw [← hρ_st_eq 0]
        exact (M.Xi_mem_Efeas (hξs (φ (ρ 0))) _).2
      let tξ : ℕ → (ℕ → Edge S A) := fun j =>
        trajTail (firstDiff (ξs (φ (ρ j))) (ζs (φ (ρ j))) (hnes (φ (ρ j)))) (ξs (φ (ρ j)))
      let tζ : ℕ → (ℕ → Edge S A) := fun j =>
        trajTail (firstDiff (ξs (φ (ρ j))) (ζs (φ (ρ j))) (hnes (φ (ρ j)))) (ζs (φ (ρ j)))
      have htξ_mem : ∀ j : ℕ, tξ j ∈ M.XiFrom sStar := fun j => by
        rcases Set.mem_iUnion₂.1 (hξs (φ (ρ j))) with ⟨_, _, hξj⟩
        have ht := M.trajTail_mem_XiFrom hξj (firstDiff (ξs (φ (ρ j))) (ζs (φ (ρ j))) (hnes (φ (ρ j))))
        have hstj : (ξs (φ (ρ j)) (firstDiff (ξs (φ (ρ j))) (ζs (φ (ρ j))) (hnes (φ (ρ j))))).1 = sStar := hρ_st_eq j
        simpa [tξ, hstj] using ht
      have htζ_mem : ∀ j : ℕ, tζ j ∈ M.XiFrom sStar := fun j => by
        rcases Set.mem_iUnion₂.1 (hζs (φ (ρ j))) with ⟨_, _, hζj⟩
        rcases Set.mem_iUnion₂.1 (hξs (φ (ρ j))) with ⟨_, _, hξj⟩
        let k := firstDiff (ξs (φ (ρ j))) (ζs (φ (ρ j))) (hnes (φ (ρ j)))
        have hk1 : 1 ≤ k := hφ_ge1 (ρ j)
        have hprev : ξs (φ (ρ j)) (k - 1) = ζs (φ (ρ j)) (k - 1) :=
          firstDiff_min (hnes (φ (ρ j))) (by omega)
        have hsrc_eq : (ζs (φ (ρ j)) k).1 = (ξs (φ (ρ j)) k).1 := by
          have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk1
          have h1 := hξj.2.2 (k - 1)
          have h2 := hζj.2.2 (k - 1)
          rw [hk_eq] at h1 h2
          rw [← h1, ← h2, hprev]
        have ht := M.trajTail_mem_XiFrom hζj k
        have hstj : (ξs (φ (ρ j)) k).1 = sStar := hρ_st_eq j
        simpa [tζ, hsrc_eq, hstj] using ht
      have hcomp_prod : IsCompact (M.XiFrom sStar ×ˢ M.XiFrom sStar) :=
        (M.isCompact_XiFrom_discrete sStar).prod (M.isCompact_XiFrom_discrete sStar)
      obtain ⟨⟨η₁, η₂⟩, ⟨hη₁, hη₂⟩, ψ, hψ_strict, htend⟩ :=
        hcomp_prod.tendsto_subseq (x := fun j => (tξ j, tζ j)) (fun j => ⟨htξ_mem j, htζ_mem j⟩)
      have hne0 : η₁ 0 ≠ η₂ 0 := by
        have hcl : IsClosed { p : (ℕ → Edge S A) × (ℕ → Edge S A) | p.1 0 ≠ p.2 0 } := by
          have happ : Continuous (fun p : (ℕ → Edge S A) × (ℕ → Edge S A) => (p.1 0, p.2 0)) :=
            ((continuous_apply (ι := ℕ) (A := fun _ => Edge S A) 0).comp continuous_fst).prodMk
              ((continuous_apply (ι := ℕ) (A := fun _ => Edge S A) 0).comp continuous_snd)
          exact (isClosed_discrete { q : Edge S A × Edge S A | q.1 ≠ q.2 }).preimage happ
        exact hcl.mem_of_tendsto htend (Filter.Eventually.of_forall fun j => by
          simpa [tξ, tζ, trajTail] using firstDiff_spec (hnes (φ (ρ (ψ j)))))
      have hret_eq : M.ret R η₁ = M.ret R η₂ := by
        have htend_diff : Filter.Tendsto
            (fun j => |M.ret R (tξ (ψ j)) - M.ret R (tζ (ψ j))|)
            Filter.atTop (nhds |M.ret R η₁ - M.ret R η₂|) := by
          have h1 := ((hcont_ret.comp continuous_fst).sub (hcont_ret.comp continuous_snd)).abs
          exact h1.continuousAt.tendsto.comp htend
        have htend0 : Filter.Tendsto
            (fun j => |M.ret R (tξ (ψ j)) - M.ret R (tζ (ψ j))|)
            Filter.atTop (nhds 0) := by
          refine squeeze_zero (fun _ => abs_nonneg _) (fun j => ?_)
            (tendsto_one_div_add_atTop_nhds_zero_nat)
          let idx := φ (ρ (ψ j))
          let k := firstDiff (ξs idx) (ζs idx) (hnes idx)
          have hpre_eq : trajTake k (ξs idx) = trajTake k (ζs idx) := by
            simp only [trajTake]; congr 1; funext i; exact firstDiff_min (hnes idx) i.2
          have hsplit : |M.ret R (ξs idx) - M.ret R (ζs idx)| =
              M.γ ^ k * |M.ret R (tξ (ψ j)) - M.ret R (tζ (ψ j))| := by
            rw [M.ret_split R k (ξs idx), M.ret_split R k (ζs idx), hpre_eq]
            simp only [pathMap, trajTake_length, tξ, tζ]
            have hrew : (M.pathRet R (trajTake k (ζs idx)) + M.γ ^ k * M.ret R (trajTail k (ξs idx))) -
                (M.pathRet R (trajTake k (ζs idx)) + M.γ ^ k * M.ret R (trajTail k (ζs idx))) =
                M.γ ^ k * (M.ret R (trajTail k (ξs idx)) - M.ret R (trajTail k (ζs idx))) := by ring
            rw [hrew, abs_mul, abs_of_nonneg (pow_nonneg M.hγ0.le k)]
          have hltj := hlts idx
          rw [hsplit] at hltj
          have hbound_idx : |M.ret R (tξ (ψ j)) - M.ret R (tζ (ψ j))| < 1 / ((idx : ℝ) + 1) := by
            have hpos := pow_pos M.hγ0 k
            nlinarith
          have hj_le : j ≤ idx := (hψ_strict.id_le j).trans ((hρ_strict.id_le _).trans (hφ_strict.id_le _))
          have hdiv_le : 1 / ((idx : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hj_le 1)
          exact hbound_idx.le.trans hdiv_le
        have h0 : |M.ret R η₁ - M.ret R η₂| = 0 := tendsto_nhds_unique htend_diff htend0
        linarith [abs_eq_zero.1 h0]
      -- Prepend feasible prefix α from S0 to sStar
      rcases hsStar_feas with ⟨s0, hs0, α, hα⟩
      have h1 : trajAppend α η₁ ∈ M.Xi := Set.mem_biUnion hs0 (M.trajAppend_mem_XiFrom hα hη₁)
      have h2 : trajAppend α η₂ ∈ M.Xi := Set.mem_biUnion hs0 (M.trajAppend_mem_XiFrom hα hη₂)
      have heq_full : M.ret R (trajAppend α η₁) = M.ret R (trajAppend α η₂) := by
        rw [M.ret_append, M.ret_append, hret_eq]
      have htraj_eq := hA h1 h2 heq_full
      have haux_append : ∀ (l : List (Edge S A)) (η : ℕ → Edge S A),
          trajAppend l η l.length = η 0 := by
        intro l η; induction l with | nil => rfl | cons _ _ ih => exact ih
      have h0_eq := congrFun htraj_eq α.length
      rw [haux_append, haux_append] at h0_eq
      exact hne0 h0_eq
  -- (c) → (d)
  have hCD : condC → condD := by
    rintro ⟨c, hc, hmargin⟩
    let B : ℝ := 4 * rewardBound R / (1 - M.γ) + 1
    have hB : 0 < B := by
      have h1 : 0 < 1 - M.γ := sub_pos.2 M.hγ1
      have h2 : 0 ≤ 4 * rewardBound R / (1 - M.γ) :=
        div_nonneg (mul_nonneg (by norm_num) (rewardBound_nonneg R)) h1.le
      linarith
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one M.hγ0.le M.hγ1
    rw [Metric.tendsto_atTop] at hpow
    obtain ⟨D, hD⟩ := hpow (c / B) (div_pos hc hB)
    have hγD : M.γ ^ (D + 1) * B < c := by
      have h1 := hD (D + 1) (Nat.le_succ D)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg M.hγ0.le (D + 1))] at h1
      calc M.γ ^ (D + 1) * B < (c / B) * B := mul_lt_mul_of_pos_right h1 hB
        _ = c := div_mul_cancel₀ c hB.ne'
    refine ⟨D, fun p hp => ?_⟩
    have hbase_margin : ∀ η₁ ∈ M.XiFrom (blockEnd p.1), ∀ η₂ ∈ M.XiFrom (blockEnd p.2),
        c ≤ |M.ret R (trajAppend (List.ofFn p.1) η₁) - M.ret R (trajAppend (List.ofFn p.2) η₂)| := by
      intro η₁ hη₁ η₂ hη₂
      have hpath1 := M.isFeasBlock_isPathIn hp.1
      have hpath2 := M.isFeasBlock_isPathIn hp.2.1
      have hξ₁ : trajAppend (List.ofFn p.1) η₁ ∈ M.XiFrom (blockSrc p.1) :=
        M.trajAppend_mem_XiFrom (hpath1.mono M.Efeas_subset_E) hη₁
      have hξ₂ : trajAppend (List.ofFn p.2) η₂ ∈ M.XiFrom (blockSrc p.2) :=
        M.trajAppend_mem_XiFrom (hpath2.mono M.Efeas_subset_E) hη₂
      have h0_1 : trajAppend (List.ofFn p.1) η₁ 0 = p.1 ⟨0, Nat.zero_lt_succ D⟩ := by
        rw [List.ofFn_succ, trajAppend_cons]; rfl
      have h0_2 : trajAppend (List.ofFn p.2) η₂ 0 = p.2 ⟨0, Nat.zero_lt_succ D⟩ := by
        rw [List.ofFn_succ, trajAppend_cons]; rfl
      rcases hp.2.2.2 with ⟨hs1, hs2⟩ | hsame
      · have h1 : trajAppend (List.ofFn p.1) η₁ ∈ M.Xi := Set.mem_biUnion hs1 hξ₁
        have h2 : trajAppend (List.ofFn p.2) η₂ ∈ M.Xi := Set.mem_biUnion hs2 hξ₂
        have hne : trajAppend (List.ofFn p.1) η₁ ≠ trajAppend (List.ofFn p.2) η₂ := fun heq =>
          hp.2.2.1 (by rw [← h0_1, ← h0_2, heq])
        have hk0 : firstDiff _ _ hne = 0 := by
          apply Nat.eq_zero_of_le_zero
          exact Nat.find_min' _ (by rw [h0_1, h0_2]; exact hp.2.2.1)
        have hm := hmargin _ h1 _ h2 hne
        rwa [hk0, pow_zero, mul_one] at hm
      · have hs1_feas : blockSrc p.1 ∈ M.Sfeas := (hp.1.1 ⟨0, Nat.zero_lt_succ D⟩).2
        rcases hs1_feas with ⟨s0, hs0, α, hα⟩
        rw [← hsame] at hξ₂
        have h1 : trajAppend α (trajAppend (List.ofFn p.1) η₁) ∈ M.Xi :=
          Set.mem_biUnion hs0 (M.trajAppend_mem_XiFrom hα hξ₁)
        have h2 : trajAppend α (trajAppend (List.ofFn p.2) η₂) ∈ M.Xi :=
          Set.mem_biUnion hs0 (M.trajAppend_mem_XiFrom hα hξ₂)
        have haux_lt : ∀ (l : List (Edge S A)) (ξ₁ ξ₂ : ℕ → Edge S A) (t : ℕ),
            t < l.length → trajAppend l ξ₁ t = trajAppend l ξ₂ t := by
          intro l ξ₁ ξ₂
          induction l with
          | nil => intro t ht; simp at ht
          | cons e rest ih =>
              intro t ht
              cases t with
              | zero => rfl
              | succ m => exact ih m (Nat.lt_of_succ_lt_succ ht)
        have haux_eq : ∀ (l : List (Edge S A)) (η : ℕ → Edge S A),
            trajAppend l η l.length = η 0 := by
          intro l η; induction l with | nil => rfl | cons _ _ ih => exact ih
        have hne : trajAppend α (trajAppend (List.ofFn p.1) η₁) ≠
            trajAppend α (trajAppend (List.ofFn p.2) η₂) := fun heq => by
          have h := congrFun heq α.length
          rw [haux_eq, haux_eq, h0_1, h0_2] at h
          exact hp.2.2.1 h
        have hk_eq : firstDiff _ _ hne = α.length := by
          apply le_antisymm
          · exact Nat.find_min' _ (by rw [haux_eq, haux_eq, h0_1, h0_2]; exact hp.2.2.1)
          · by_contra hlt
            push_neg at hlt
            exact firstDiff_spec hne (haux_lt α _ _ _ hlt)
        have hm := hmargin _ h1 _ h2 hne
        rw [hk_eq, M.ret_append R α, M.ret_append R α] at hm
        simp only [pathMap] at hm
        have hsub : (M.pathRet R α + M.γ ^ α.length * M.ret R (trajAppend (List.ofFn p.1) η₁)) -
            (M.pathRet R α + M.γ ^ α.length * M.ret R (trajAppend (List.ofFn p.2) η₂)) =
            M.γ ^ α.length * (M.ret R (trajAppend (List.ofFn p.1) η₁) -
              M.ret R (trajAppend (List.ofFn p.2) η₂)) := by ring
        rw [hsub, abs_mul, abs_of_nonneg (pow_nonneg M.hγ0.le α.length)] at hm
        have hpos := pow_pos M.hγ0 α.length
        nlinarith
    -- Pick reference tails η₁₀, η₂₀ and show all tails give the same nonzero sign
    let η₁₀ := M.defaultTraj (blockEnd p.1)
    let η₂₀ := M.defaultTraj (blockEnd p.2)
    have hη₁₀ : η₁₀ ∈ M.XiFrom (blockEnd p.1) := M.defaultTraj_mem_XiFrom _
    have hη₂₀ : η₂₀ ∈ M.XiFrom (blockEnd p.2) := M.defaultTraj_mem_XiFrom _
    let d₀ := M.ret R (trajAppend (List.ofFn p.1) η₁₀) - M.ret R (trajAppend (List.ofFn p.2) η₂₀)
    have hd₀_abs : c ≤ |d₀| := hbase_margin η₁₀ hη₁₀ η₂₀ hη₂₀
    refine ⟨realSign d₀, ?_, fun η₁ hη₁ η₂ hη₂ => ?_⟩
    · unfold realSign
      have hd₀_ne : d₀ ≠ 0 := fun h => by rw [h, abs_zero] at hd₀_abs; linarith
      rcases lt_or_gt_of_ne hd₀_ne with hlt | hgt
      · rw [if_neg (not_lt.2 hlt.le), if_pos hlt]; exact Or.inr rfl
      · rw [if_pos hgt]; exact Or.inl rfl
    · let d := M.ret R (trajAppend (List.ofFn p.1) η₁) - M.ret R (trajAppend (List.ofFn p.2) η₂)
      have hdiff_small : |d - d₀| < c := by
        have hrew : d - d₀ =
            M.γ ^ (D + 1) * ((M.ret R η₁ - M.ret R η₁₀) - (M.ret R η₂ - M.ret R η₂₀)) := by
          simp only [d, d₀, M.ret_append, pathMap, List.length_ofFn]; ring
        rw [hrew, abs_mul, abs_of_nonneg (pow_nonneg M.hγ0.le (D + 1))]
        have htri : |(M.ret R η₁ - M.ret R η₁₀) - (M.ret R η₂ - M.ret R η₂₀)| ≤ B := by
          have a1 := M.abs_ret_le R η₁
          have a2 := M.abs_ret_le R η₁₀
          have a3 := M.abs_ret_le R η₂
          have a4 := M.abs_ret_le R η₂₀
          have h1 := abs_sub (M.ret R η₁ - M.ret R η₁₀) (M.ret R η₂ - M.ret R η₂₀)
          have h2 := abs_sub (M.ret R η₁) (M.ret R η₁₀)
          have h3 := abs_sub (M.ret R η₂) (M.ret R η₂₀)
          have hdiv : rewardBound R / (1 - M.γ) + rewardBound R / (1 - M.γ) +
              (rewardBound R / (1 - M.γ) + rewardBound R / (1 - M.γ)) =
              4 * rewardBound R / (1 - M.γ) := by ring
          dsimp only [B]; linarith
        exact (mul_le_mul_of_nonneg_left htri (pow_nonneg M.hγ0.le (D + 1))).trans_lt hγD
      rw [realSign_eq_iff]
      have hdd : |d - d₀| < |d₀| := hdiff_small.trans_le hd₀_abs
      rw [abs_lt] at hdd
      rcases lt_or_gt_of_ne (show d₀ ≠ 0 from fun h => by rw [h, abs_zero] at hd₀_abs; linarith) with hlt | hgt
      · rw [abs_of_neg hlt] at hdd
        have hd_neg : d < 0 := by linarith
        exact ⟨⟨fun h => absurd h (not_lt.2 hd_neg.le), fun h => absurd h (not_lt.2 hlt.le)⟩,
               ⟨fun _ => hlt, fun _ => hd_neg⟩⟩
      · rw [abs_of_pos hgt] at hdd
        have hd_pos : 0 < d := by linarith
        exact ⟨⟨fun _ => hgt, fun _ => hd_pos⟩,
               ⟨fun h => absurd h (not_lt.2 hd_pos.le), fun h => absurd h (not_lt.2 hgt.le)⟩⟩
  exact ⟨⟨fun h => hDB (hCD (hAC h)), hBA⟩, ⟨fun h => hAC (hBA h), fun h => hDB (hCD h)⟩,
    ⟨hCD, fun h => hAC (hBA (hDB h))⟩⟩

-- ============================================================================
-- Section 21: Example 7.4 (Non-Lexicographic Finite-Lookahead Open Cone)
-- ============================================================================

noncomputable def example74MDP : MDPModel Unit (Fin 3) where
  hA := ⟨0⟩
  S0 := Set.univ
  hS0 := Set.univ_nonempty
  E := Set.univ
  hTot := fun _ _ => ⟨(), trivial⟩
  γ := 1 / 4
  hγ0 := by norm_num
  hγ1 := by norm_num

theorem example74_nonlex_polyhedral_cone :
    let R : Reward Unit (Fin 3) := fun e =>
      if e.2.1 = 0 then 0 else if e.2.1 = 1 then 1 / 8 else 1
    let R' : ℝ → Reward Unit (Fin 3) := fun t' e =>
      if e.2.1 = 0 then 0 else if e.2.1 = 1 then t' else 1
    (example74MDP.ret R (trajCons ((), 1, ()) (fun _ => ((), 0, ()))) <
     example74MDP.ret R (trajCons ((), 0, ()) (trajCons ((), 2, ()) (fun _ => ((), 0, ()))))) ∧
    example74MDP.HasFiniteLookahead R 1 ∧
    ∀ t' : ℝ, example74MDP.OrdEquiv R (R' t') ↔ 1 / 9 < t' ∧ t' < 2 / 15 := by
  intro R R'
  -- Helper: evaluate return bounds for any normalized reward R' t' with 0 ≤ t' ≤ 1
  have hret_bd : ∀ (u : ℝ), 0 ≤ u → u ≤ 1 → ∀ η : ℕ → Edge Unit (Fin 3),
      0 ≤ example74MDP.ret (R' u) η ∧ example74MDP.ret (R' u) η ≤ 4 / 3 := by
    intro u hu0 hu1 η
    have h01 : ∀ t, 0 ≤ R' u (η t) ∧ R' u (η t) ≤ 1 := fun t => by
      dsimp only [R']; split_ifs <;> constructor <;> linarith
    have hsum := example74MDP.summable_geom_mul_reward (R' u) η
    have hgeom := summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
    refine ⟨tsum_nonneg fun t => mul_nonneg (pow_nonneg example74MDP.hγ0.le t) (h01 t).1, ?_⟩
    calc example74MDP.ret (R' u) η
        ≤ ∑' t : ℕ, ((1 / 4 : ℝ)) ^ t := Summable.tsum_le_tsum
          (fun t => by change ((1 / 4 : ℝ)) ^ t * R' u (η t) ≤ ((1 / 4 : ℝ)) ^ t
                       have hp : 0 ≤ ((1 / 4 : ℝ)) ^ t := by positivity
                       have h2 := (h01 t).2; nlinarith)
          hsum hgeom
      _ = (1 - (1 / 4 : ℝ))⁻¹ := tsum_geometric_of_lt_one (by norm_num) (by norm_num)
      _ = 4 / 3 := by norm_num
  have hret_2step : ∀ (u : ℝ) (a0 a1 : Fin 3) (η : ℕ → Edge Unit (Fin 3)),
      example74MDP.ret (R' u) (trajCons ((), a0, ()) (trajCons ((), a1, ()) η)) =
        R' u ((), a0, ()) + (1 / 4 : ℝ) * R' u ((), a1, ()) + (1 / 16 : ℝ) * example74MDP.ret (R' u) η := by
    intro u a0 a1 η
    rw [example74MDP.ret_cons, example74MDP.ret_cons]
    change R' u ((), a0, ()) + (1 / 4 : ℝ) * (R' u ((), a1, ()) + (1 / 4 : ℝ) * example74MDP.ret (R' u) η) = _
    ring
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by intro x; fin_cases x <;> simp
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have hR0 : ∀ u, R' u ((), 0, ()) = 0 := fun u => by simp [R']
  have hR1 : ∀ u, R' u ((), 1, ()) = u := fun u => by simp [R', h10]
  have hR2 : ∀ u, R' u ((), 2, ()) = 1 := fun u => by simp [R', h20, h21]
  have h2step_lt_01 : ∀ (u : ℝ), 1 / 9 < u → u < 2 / 15 →
      ∀ (a1 b1 : Fin 3),
        (∀ η₁ η₂ : ℕ → Edge Unit (Fin 3),
          0 < example74MDP.ret (R' u) (trajCons ((), 0, ()) (trajCons ((), a1, ()) η₁)) -
              example74MDP.ret (R' u) (trajCons ((), 1, ()) (trajCons ((), b1, ()) η₂))) ∨
        (∀ η₁ η₂ : ℕ → Edge Unit (Fin 3),
          example74MDP.ret (R' u) (trajCons ((), 0, ()) (trajCons ((), a1, ()) η₁)) -
            example74MDP.ret (R' u) (trajCons ((), 1, ()) (trajCons ((), b1, ()) η₂)) < 0) := by
    intro u hu1 hu2 a1 b1
    have h01 : 0 ≤ u ∧ u ≤ 1 := ⟨by linarith, by linarith⟩
    have hR01 : ∀ a : Fin 3, 0 ≤ R' u ((), a, ()) ∧ R' u ((), a, ()) ≤ 1 := fun a => by
      dsimp only [R']; split_ifs <;> constructor <;> linarith
    rcases hfin3 a1 with rfl | rfl | rfl
    · right; intro η₁ η₂; rw [hret_2step, hret_2step, hR0, hR1]
      have h1 := hret_bd u h01.1 h01.2 η₁; have h2 := hret_bd u h01.1 h01.2 η₂
      have hb := (hR01 b1).1; linarith
    · right; intro η₁ η₂; rw [hret_2step, hret_2step, hR0, hR1]
      have h1 := hret_bd u h01.1 h01.2 η₁; have h2 := hret_bd u h01.1 h01.2 η₂
      have hb := (hR01 b1).1; linarith
    · rcases hfin3 b1 with rfl | rfl | rfl
      · left; intro η₁ η₂; rw [hret_2step, hret_2step, hR0, hR1, hR2]
        have h1 := hret_bd u h01.1 h01.2 η₁; have h2 := hret_bd u h01.1 h01.2 η₂; linarith
      · left; intro η₁ η₂; rw [hret_2step, hret_2step, hR0, hR1, hR2]
        have h1 := hret_bd u h01.1 h01.2 η₁; have h2 := hret_bd u h01.1 h01.2 η₂; linarith
      · right; intro η₁ η₂; rw [hret_2step, hret_2step, hR0, hR1, hR2]
        have h1 := hret_bd u h01.1 h01.2 η₁; have h2 := hret_bd u h01.1 h01.2 η₂; linarith
  have h2step_sign : ∀ (u : ℝ), 1 / 9 < u → u < 2 / 15 →
      ∀ (a0 a1 b0 b1 : Fin 3), a0 ≠ b0 →
        (∀ η₁ η₂ : ℕ → Edge Unit (Fin 3),
          0 < example74MDP.ret (R' u) (trajCons ((), a0, ()) (trajCons ((), a1, ()) η₁)) -
              example74MDP.ret (R' u) (trajCons ((), b0, ()) (trajCons ((), b1, ()) η₂))) ∨
        (∀ η₁ η₂ : ℕ → Edge Unit (Fin 3),
          example74MDP.ret (R' u) (trajCons ((), a0, ()) (trajCons ((), a1, ()) η₁)) -
            example74MDP.ret (R' u) (trajCons ((), b0, ()) (trajCons ((), b1, ()) η₂)) < 0) := by
    intro u hu1 hu2 a0 a1 b0 b1 hne
    have h01 : 0 ≤ u ∧ u ≤ 1 := ⟨by linarith, by linarith⟩
    have hR01 : ∀ a : Fin 3, 0 ≤ R' u ((), a, ()) ∧ R' u ((), a, ()) ≤ 1 := fun a => by
      dsimp only [R']; split_ifs <;> constructor <;> linarith
    rcases hfin3 a0 with rfl | rfl | rfl <;> rcases hfin3 b0 with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact h2step_lt_01 u hu1 hu2 a1 b1
    · right; intro η₁ η₂; rw [hret_2step, hret_2step, hR0, hR2]
      have h1 := hret_bd u h01.1 h01.2 η₁; have h2 := hret_bd u h01.1 h01.2 η₂
      have ha := (hR01 a1).2; have hb := (hR01 b1).1; linarith
    · rcases h2step_lt_01 u hu1 hu2 b1 a1 with hpos | hneg
      · right; intro η₁ η₂; linarith [hpos η₂ η₁]
      · left; intro η₁ η₂; linarith [hneg η₂ η₁]
    · exact absurd rfl hne
    · right; intro η₁ η₂; rw [hret_2step, hret_2step, hR1, hR2]
      have h1 := hret_bd u h01.1 h01.2 η₁; have h2 := hret_bd u h01.1 h01.2 η₂
      have ha := (hR01 a1).2; have hb := (hR01 b1).1; linarith
    · left; intro η₁ η₂; rw [hret_2step, hret_2step, hR2, hR0]
      have h1 := hret_bd u h01.1 h01.2 η₁; have h2 := hret_bd u h01.1 h01.2 η₂
      have ha := (hR01 a1).1; have hb := (hR01 b1).2; linarith
    · left; intro η₁ η₂; rw [hret_2step, hret_2step, hR2, hR1]
      have h1 := hret_bd u h01.1 h01.2 η₁; have h2 := hret_bd u h01.1 h01.2 η₂
      have ha := (hR01 a1).1; have hb := (hR01 b1).2; linarith
    · exact absurd rfl hne
  have hR_eq : R = R' (1 / 8) := rfl
  have h18 : (1 / 9 : ℝ) < 1 / 8 ∧ (1 / 8 : ℝ) < 2 / 15 := by norm_num
  have hLA1 : example74MDP.HasFiniteLookahead R 1 := by
    intro p hp
    have hne : (p.1 0).2.1 ≠ (p.2 0).2.1 := fun h =>
      hp.2.2.1 (Prod.ext (Subsingleton.elim _ _) (Prod.ext h (Subsingleton.elim _ _)))
    have hof1 : ∀ η, trajAppend (List.ofFn p.1) η =
        trajCons ((), (p.1 0).2.1, ()) (trajCons ((), (p.1 1).2.1, ()) η) := fun η => by
      simp [List.ofFn_succ, trajAppend]
    have hof2 : ∀ η, trajAppend (List.ofFn p.2) η =
        trajCons ((), (p.2 0).2.1, ()) (trajCons ((), (p.2 1).2.1, ()) η) := fun η => by
      simp [List.ofFn_succ, trajAppend]
    rcases h2step_sign (1 / 8) h18.1 h18.2 (p.1 0).2.1 (p.1 1).2.1 (p.2 0).2.1 (p.2 1).2.1 hne with hpos | hneg
    · refine ⟨1, Or.inl rfl, fun η₁ _ η₂ _ => ?_⟩
      rw [hof1, hof2, hR_eq]
      unfold realSign; rw [if_pos (hpos η₁ η₂)]
    · refine ⟨-1, Or.inr rfl, fun η₁ _ η₂ _ => ?_⟩
      rw [hof1, hof2, hR_eq]
      have hn := hneg η₁ η₂
      unfold realSign; rw [if_neg (not_lt.2 hn.le), if_pos hn]
  refine ⟨?_, hLA1, ?_⟩
  · -- Non-lexicographic witness
    rw [hR_eq, example74MDP.ret_cons, example74MDP.ret_const_edge, hret_2step,
      example74MDP.ret_const_edge, hR0, hR1, hR2]
    change (1 / 8 : ℝ) + 1 / 4 * (0 / (1 - 1 / 4)) < 0 + 1 / 4 * 1 + 1 / 16 * (0 / (1 - 1 / 4))
    norm_num
  · intro t'
    constructor
    · intro hord
      -- Tight lower facet: (1, 0, 0^ω) > (0, 1, 2^ω)
      let ξ1 := trajCons ((), (1 : Fin 3), ()) (trajCons ((), 0, ()) (fun _ => ((), 0, ())))
      let ζ1 := trajCons ((), (0 : Fin 3), ()) (trajCons ((), 1, ()) (fun _ => ((), 2, ())))
      have hξ1 : ξ1 ∈ example74MDP.Xi := Set.mem_biUnion (Set.mem_univ ()) ⟨fun _ => trivial, rfl, fun _ => rfl⟩
      have hζ1 : ζ1 ∈ example74MDP.Xi := Set.mem_biUnion (Set.mem_univ ()) ⟨fun _ => trivial, rfl, fun _ => rfl⟩
      have hlt1_R : example74MDP.ret R ζ1 < example74MDP.ret R ξ1 := by
        rw [hR_eq, hret_2step, hret_2step, example74MDP.ret_const_edge, example74MDP.ret_const_edge,
          hR0, hR1, hR2]
        change 0 + 1 / 4 * (1 / 8) + 1 / 16 * (1 / (1 - 1 / 4)) < 1 / 8 + 1 / 4 * 0 + 1 / 16 * (0 / (1 - 1 / 4))
        norm_num
      have hlt1_R' := (example74MDP.ordEquiv_lt_iff hord hζ1 hξ1).1 hlt1_R
      rw [hret_2step, hret_2step, example74MDP.ret_const_edge, example74MDP.ret_const_edge,
        hR0, hR1, hR2] at hlt1_R'
      -- Tight upper facet: (1, 1, 2^ω) < (0, 2, 0^ω)
      let ξ2 := trajCons ((), (1 : Fin 3), ()) (trajCons ((), 1, ()) (fun _ => ((), 2, ())))
      let ζ2 := trajCons ((), (0 : Fin 3), ()) (trajCons ((), 2, ()) (fun _ => ((), 0, ())))
      have hξ2 : ξ2 ∈ example74MDP.Xi := Set.mem_biUnion (Set.mem_univ ()) ⟨fun _ => trivial, rfl, fun _ => rfl⟩
      have hζ2 : ζ2 ∈ example74MDP.Xi := Set.mem_biUnion (Set.mem_univ ()) ⟨fun _ => trivial, rfl, fun _ => rfl⟩
      have hlt2_R : example74MDP.ret R ξ2 < example74MDP.ret R ζ2 := by
        rw [hR_eq, hret_2step, hret_2step, example74MDP.ret_const_edge, example74MDP.ret_const_edge,
          hR0, hR1, hR2]
        change 1 / 8 + 1 / 4 * (1 / 8) + 1 / 16 * (1 / (1 - 1 / 4)) < 0 + 1 / 4 * 1 + 1 / 16 * (0 / (1 - 1 / 4))
        norm_num
      have hlt2_R' := (example74MDP.ordEquiv_lt_iff hord hξ2 hζ2).1 hlt2_R
      rw [hret_2step, hret_2step, example74MDP.ret_const_edge, example74MDP.ret_const_edge,
        hR0, hR1, hR2] at hlt2_R'
      change 0 + 1 / 4 * t' + 1 / 16 * (1 / (1 - 1 / 4)) < t' + 1 / 4 * 0 + 1 / 16 * (0 / (1 - 1 / 4)) at hlt1_R'
      change t' + 1 / 4 * t' + 1 / 16 * (1 / (1 - 1 / 4)) < 0 + 1 / 4 * 1 + 1 / 16 * (0 / (1 - 1 / 4)) at hlt2_R'
      norm_num at hlt1_R' hlt2_R'
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨ht1, ht2⟩
      -- By Theorem 4(1), check all facets in F_1(R) are positive under R' t'!
      -- Even simpler: direct 2-step comparison via h2step_sign + continuity of sign across (1/9, 2/15)!
      have hsame_sign : ∀ (a0 a1 b0 b1 : Fin 3), a0 ≠ b0 →
          ∀ (η₁ η₂ : ℕ → Edge Unit (Fin 3)),
            realSign (example74MDP.ret R (trajCons ((), a0, ()) (trajCons ((), a1, ()) η₁)) -
              example74MDP.ret R (trajCons ((), b0, ()) (trajCons ((), b1, ()) η₂))) =
            realSign (example74MDP.ret (R' t') (trajCons ((), a0, ()) (trajCons ((), a1, ()) η₁)) -
              example74MDP.ret (R' t') (trajCons ((), b0, ()) (trajCons ((), b1, ()) η₂))) := by
        intro a0 a1 b0 b1 hne η₁ η₂
        -- Connect 1/8 and t' by the segment [min(1/8, t'), max(1/8, t')] ⊆ (1/9, 2/15) using IVT!
        let f : ℝ → ℝ := fun u =>
          example74MDP.ret (R' u) (trajCons ((), a0, ()) (trajCons ((), a1, ()) η₁)) -
          example74MDP.ret (R' u) (trajCons ((), b0, ()) (trajCons ((), b1, ()) η₂))
        have hf_ne0 : ∀ u ∈ Set.Ioo (1 / 9 : ℝ) (2 / 15), f u ≠ 0 := by
          intro u ⟨hu1, hu2⟩
          rcases h2step_sign u hu1 hu2 a0 a1 b0 b1 hne with hpos | hneg
          · exact (hpos η₁ η₂).ne'
          · exact (hneg η₁ η₂).ne
        have hf_cont : Continuous f := by
          let ξa := trajCons ((), a0, ()) (trajCons ((), a1, ()) η₁)
          let ξb := trajCons ((), b0, ()) (trajCons ((), b1, ()) η₂)
          have hlin : f = fun u => u * (example74MDP.occ ξa ((), 1, ()) - example74MDP.occ ξb ((), 1, ())) +
              (example74MDP.occ ξa ((), 2, ()) - example74MDP.occ ξb ((), 2, ())) := by
            funext u
            dsimp only [f]
            rw [example74MDP.ret_eq_rInner_occ, example74MDP.ret_eq_rInner_occ]
            unfold rInner
            have hsum_u : ∀ ξ, (∑ e : Edge Unit (Fin 3), R' u e * example74MDP.occ ξ e) =
                u * example74MDP.occ ξ ((), 1, ()) + example74MDP.occ ξ ((), 2, ()) := by
              intro ξ
              rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_prod_type]
              simp only [Fintype.sum_unique, Fin.sum_univ_three, hR0, hR1, hR2, zero_mul, one_mul, zero_add]
            rw [hsum_u ξa, hsum_u ξb]
            ring
          rw [hlin]
          exact (continuous_id.mul continuous_const).add continuous_const
        have hsame_pos : (0 < f (1 / 8)) ↔ (0 < f t') := by
          constructor <;> intro hpos
          · by_contra hle; push_neg at hle
            have hlt : f t' < 0 := lt_of_le_of_ne hle (hf_ne0 t' ⟨ht1, ht2⟩)
            rcases le_or_gt (1 / 8 : ℝ) t' with hord_u | hord_u
            · obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc' hord_u hf_cont.continuousOn ⟨hlt.le, hpos.le⟩
              exact hf_ne0 u ⟨lt_of_lt_of_le h18.1 hu.1, lt_of_le_of_lt hu.2 ht2⟩ hu0
            · obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc hord_u.le hf_cont.continuousOn ⟨hlt.le, hpos.le⟩
              exact hf_ne0 u ⟨lt_of_lt_of_le ht1 hu.1, lt_of_le_of_lt hu.2 h18.2⟩ hu0
          · by_contra hle; push_neg at hle
            have hlt : f (1 / 8) < 0 := lt_of_le_of_ne hle (hf_ne0 (1 / 8) h18)
            rcases le_or_gt (1 / 8 : ℝ) t' with hord_u | hord_u
            · obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc hord_u hf_cont.continuousOn ⟨hlt.le, hpos.le⟩
              exact hf_ne0 u ⟨lt_of_lt_of_le h18.1 hu.1, lt_of_le_of_lt hu.2 ht2⟩ hu0
            · obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc' hord_u.le hf_cont.continuousOn ⟨hlt.le, hpos.le⟩
              exact hf_ne0 u ⟨lt_of_lt_of_le ht1 hu.1, lt_of_le_of_lt hu.2 h18.2⟩ hu0
        rw [realSign_eq_iff]
        have h1ne : f (1 / 8) ≠ 0 := hf_ne0 (1 / 8) h18
        have h2ne : f t' ≠ 0 := hf_ne0 t' ⟨ht1, ht2⟩
        change (0 < f (1 / 8) ↔ 0 < f t') ∧ (f (1 / 8) < 0 ↔ f t' < 0)
        refine ⟨hsame_pos, ?_⟩
        constructor <;> intro h <;> rcases lt_or_gt_of_ne h2ne with a | a <;>
          rcases lt_or_gt_of_ne h1ne with b | b <;> first | exact a | exact b | linarith | exact absurd (hsame_pos.1 b) (not_lt.2 a.le) | exact absurd (hsame_pos.2 a) (not_lt.2 b.le)
      -- Now deduce OrdEquiv R (R' t') directly from Theorem 4(1)
      change R' t' ∈ example74MDP.EquivClass R
      rw [(example74MDP.theorem4_part1_polyhedral_cone hLA1).2]
      rintro d ⟨p, hp, las1, hlas1, las2, hlas2, rfl⟩
      have hne : (p.1 0).2.1 ≠ (p.2 0).2.1 := fun h =>
        hp.2.2.1 (Prod.ext (Subsingleton.elim _ _) (Prod.ext h (Subsingleton.elim _ _)))
      have hof1 : trajAppend (List.ofFn p.1) las1 =
          trajCons ((), (p.1 0).2.1, ()) (trajCons ((), (p.1 1).2.1, ()) las1) := by
        simp [List.ofFn_succ, trajAppend]
      have hof2 : trajAppend (List.ofFn p.2) las2 =
          trajCons ((), (p.2 0).2.1, ()) (trajCons ((), (p.2 1).2.1, ()) las2) := by
        simp [List.ofFn_succ, trajAppend]
      have hs := hsame_sign (p.1 0).2.1 (p.1 1).2.1 (p.2 0).2.1 (p.2 1).2.1 hne las1 las2
      rw [← hof1, ← hof2] at hs
      have hinner : rInner (R' t') ((realSign (example74MDP.ret R (trajAppend (List.ofFn p.1) las1) -
          example74MDP.ret R (trajAppend (List.ofFn p.2) las2)) : ℝ) •
          (example74MDP.occ (trajAppend (List.ofFn p.1) las1) -
           example74MDP.occ (trajAppend (List.ofFn p.2) las2))) =
          (realSign (example74MDP.ret (R' t') (trajAppend (List.ofFn p.1) las1) -
            example74MDP.ret (R' t') (trajAppend (List.ofFn p.2) las2)) : ℝ) *
          (example74MDP.ret (R' t') (trajAppend (List.ofFn p.1) las1) -
            example74MDP.ret (R' t') (trajAppend (List.ofFn p.2) las2)) := by
        rw [hs]
        simp only [rInner, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
        rw [example74MDP.ret_eq_rInner_occ, example74MDP.ret_eq_rInner_occ]
        simp only [rInner, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun e _ => by ring
      rw [hinner]
      set x := example74MDP.ret (R' t') (trajAppend (List.ofFn p.1) las1) -
        example74MDP.ret (R' t') (trajAppend (List.ofFn p.2) las2)
      have hx_ne : x ≠ 0 := by
        dsimp only [x]
        rw [hof1, hof2]
        rcases h2step_sign t' ht1 ht2 (p.1 0).2.1 (p.1 1).2.1 (p.2 0).2.1 (p.2 1).2.1 hne with hp' | hn'
        · exact (hp' las1 las2).ne'
        · exact (hn' las1 las2).ne
      unfold realSign
      rcases lt_or_gt_of_ne hx_ne with hlt | hgt
      · rw [if_neg (not_lt.2 hlt.le), if_pos hlt]; norm_num; linarith
      · rw [if_pos hgt]; norm_num; linarith

end FrontierRL.RewardRanking120.MDPModel

end Stage_Thm4

section Stage_Thm5

namespace FrontierRL.RewardRanking120

open scoped BigOperators Classical
open MeasureTheory

-- ============================================================================
-- Section 8.1: Self-similar Cantor Set C_β
-- ============================================================================

def cantorSet (β : ℝ) : Set ℝ :=
  { x | ∃ w : ℕ → Bool, x = ∑' k : ℕ, (if w k then (1 : ℝ) else 0) * β ^ k }

lemma pow_inj_of_pos_lt_one {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Function.Injective (fun k : ℕ => β ^ k) := by
  intro a b hab
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact absurd hab (ne_of_gt (pow_lt_pow_right_of_lt_one₀ hβ0 hβ1 hlt))
  · rfl
  · exact absurd hab (ne_of_lt (pow_lt_pow_right_of_lt_one₀ hβ0 hβ1 hgt))

lemma cantorSet_summable {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (w : ℕ → Bool) :
    Summable (fun k : ℕ => (if w k then (1 : ℝ) else 0) * β ^ k) := by
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) (summable_geometric_of_lt_one hβ0.le hβ1)
  · split_ifs <;> positivity
  · split_ifs
    · simp
    · simp only [zero_mul]; positivity

lemma cantorSet_bounds {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {x : ℝ} (hx : x ∈ cantorSet β) :
    0 ≤ x ∧ x ≤ 1 / (1 - β) := by
  rcases hx with ⟨w, rfl⟩
  have hs := cantorSet_summable hβ0 hβ1 w
  have hg := summable_geometric_of_lt_one hβ0.le hβ1
  constructor
  · exact tsum_nonneg fun k => by split_ifs <;> positivity
  · calc ∑' k : ℕ, (if w k then (1 : ℝ) else 0) * β ^ k
        ≤ ∑' k : ℕ, β ^ k := hs.tsum_le_tsum (fun k => by split_ifs <;> [simp; exact by simp; positivity]) hg
      _ = (1 - β)⁻¹ := tsum_geometric_of_lt_one hβ0.le hβ1
      _ = 1 / (1 - β) := by rw [one_div]

lemma cantorSet_pow_mem (β : ℝ) (k : ℕ) : β ^ k ∈ cantorSet β := by
  refine ⟨fun n => decide (n = k), ?_⟩
  have hterm : ∀ n : ℕ, (if decide (n = k) then (1 : ℝ) else 0) * β ^ n =
      if n = k then β ^ k else 0 := by
    intro n
    by_cases h : n = k
    · subst h; simp
    · simp [h]
  simp_rw [hterm]
  rw [tsum_ite_eq]

lemma cantorSet_inter_Ioo_infinite {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    (cantorSet β ∩ Set.Ioo (0 : ℝ) 1).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => β ^ (n + 1)) ?_ ?_
  · intro m n h
    have hmn := pow_inj_of_pos_lt_one hβ0 hβ1 h
    omega
  · intro n
    exact ⟨cantorSet_pow_mem β (n + 1), pow_pos hβ0 _, pow_lt_one₀ hβ0.le hβ1 (Nat.succ_ne_zero n)⟩

lemma isClosed_cantorSet {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    IsClosed (cantorSet β) := by
  let M2 : MDPModel Unit Bool :=
    { hA := inferInstance, S0 := Set.univ, hS0 := ⟨(), trivial⟩,
      E := Set.univ, hTot := fun _ _ => ⟨(), trivial⟩, γ := β, hγ0 := hβ0, hγ1 := hβ1 }
  let R2 : Reward Unit Bool := fun e => if e.2.1 then 1 else 0
  have heq : cantorSet β = M2.Ks R2 () := by
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨fun k => ((), w k, ()), ⟨fun _ => trivial, rfl, fun _ => rfl⟩, ?_⟩
      unfold MDPModel.ret
      refine tsum_congr fun k => ?_
      dsimp only [M2, R2]; ring
    · rintro ⟨η, _, rfl⟩
      refine ⟨fun k => (η k).2.1, ?_⟩
      unfold MDPModel.ret
      refine tsum_congr fun k => ?_
      dsimp only [M2, R2]; ring
  rw [heq]
  exact (M2.isCompact_Ks R2 ()).isClosed

lemma volume_cantorSet_eq_zero {β : ℝ} (hβ0 : 0 < β) (hβhalf : β < 1 / 2) :
    volume (cantorSet β) = 0 := by
  have hβ1 : β < 1 := by linarith
  have h1β : 0 < 1 - β := by linarith
  have hbound : ∀ n : ℕ, volume (cantorSet β) ≤ ENNReal.ofReal ((2 * β) ^ n / (1 - β)) := by
    intro n
    let c : (Fin n → Bool) → ℝ := fun p => ∑ i : Fin n, (if p i then (1 : ℝ) else 0) * β ^ (i : ℕ)
    have hcov : cantorSet β ⊆ ⋃ p : Fin n → Bool, Set.Icc (c p) (c p + β ^ n / (1 - β)) := by
      rintro x ⟨w, rfl⟩
      refine Set.mem_iUnion.2 ⟨fun i => w i.1, ?_⟩
      have hs := cantorSet_summable hβ0 hβ1 w
      have hsplit := hs.sum_add_tsum_nat_add n
      have hpref : (∑ k ∈ Finset.range n, (if w k then (1 : ℝ) else 0) * β ^ k) = c (fun i => w i.1) := by
        dsimp only [c]
        exact (Fin.sum_univ_eq_sum_range (fun k => (if w k then (1 : ℝ) else 0) * β ^ k) n).symm
      have htail : (∑' j : ℕ, (if w (j + n) then (1 : ℝ) else 0) * β ^ (j + n)) =
          β ^ n * (∑' j : ℕ, (if w (j + n) then (1 : ℝ) else 0) * β ^ j) := by
        rw [← tsum_mul_left]
        refine tsum_congr fun j => ?_
        rw [pow_add]; ring
      have htail_bd := cantorSet_bounds hβ0 hβ1 (x := ∑' j : ℕ, (if w (j + n) then (1 : ℝ) else 0) * β ^ j)
        ⟨fun j => w (j + n), rfl⟩
      rw [← hsplit, hpref, htail]
      constructor
      · have : 0 ≤ β ^ n * (∑' j : ℕ, (if w (j + n) then (1 : ℝ) else 0) * β ^ j) :=
          mul_nonneg (pow_nonneg hβ0.le n) htail_bd.1
        linarith
      · have : β ^ n * (∑' j : ℕ, (if w (j + n) then (1 : ℝ) else 0) * β ^ j) ≤ β ^ n * (1 / (1 - β)) :=
          mul_le_mul_of_nonneg_left htail_bd.2 (pow_nonneg hβ0.le n)
        have hmul : β ^ n * (1 / (1 - β)) = β ^ n / (1 - β) := by ring
        linarith
    calc volume (cantorSet β)
        ≤ volume (⋃ p : Fin n → Bool, Set.Icc (c p) (c p + β ^ n / (1 - β))) := measure_mono hcov
      _ ≤ ∑ p : Fin n → Bool, volume (Set.Icc (c p) (c p + β ^ n / (1 - β))) := measure_iUnion_fintype_le _ _
      _ = ∑ _p : Fin n → Bool, ENNReal.ofReal (β ^ n / (1 - β)) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Real.volume_Icc, add_sub_cancel_left]
      _ = (Fintype.card (Fin n → Bool) : ENNReal) * ENNReal.ofReal (β ^ n / (1 - β)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ENNReal.ofReal ((2 * β) ^ n / (1 - β)) := by
          have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
          rw [hcard, ← ENNReal.ofReal_natCast (2 ^ n), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; push_cast; rw [mul_pow]; ring
  have htend : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal ((2 * β) ^ n / (1 - β)))
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun n : ℕ => (2 * β) ^ n / (1 - β)) Filter.atTop (nhds 0) := by
      have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2 * β) (by linarith) (by linarith)
      simpa using hpow.div_const (1 - β)
    simpa using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0
  exact le_antisymm (ge_of_tendsto' htend hbound) (zero_le _)

lemma exists_pow_lt_of_pos {γ ε : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hε : 0 < ε) :
    ∃ L : ℕ, 1 ≤ L ∧ γ ^ L < ε := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hγ0.le hγ1
  rw [Metric.tendsto_atTop] at ht
  obtain ⟨N, hN⟩ := ht ε hε
  refine ⟨max N 1, le_max_right _ _, ?_⟩
  have h := hN (max N 1) (le_max_left _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hγ0.le _)] at h
  exact h

-- ============================================================================
-- Shared Uniform Cycle Potential Normalization
-- ============================================================================

noncomputable def cyclePotential {L : ℕ} (hL : 1 ≤ L) (γ : ℝ) (r : Fin L → ℝ) (i : Fin L) : ℝ :=
  (∑ m : Fin L, γ ^ m.1 * r ⟨(i.1 + m.1) % L, Nat.mod_lt _ hL⟩) / (1 - γ ^ L)

lemma cyclePotential_bellman {L : ℕ} (hL : 1 ≤ L) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (r : Fin L → ℝ) (i : Fin L) :
    r i + γ * cyclePotential hL γ r ⟨(i.1 + 1) % L, Nat.mod_lt _ hL⟩ -
      cyclePotential hL γ r i = 0 := by
  have h1γL : 1 - γ ^ L ≠ 0 := ne_of_gt (sub_pos.2 (pow_lt_one₀ hγ0.le hγ1 (by omega)))
  unfold cyclePotential
  suffices hnum : (1 - γ ^ L) * r i +
      γ * (∑ m : Fin L, γ ^ m.1 * r ⟨((i.1 + 1) % L + m.1) % L, Nat.mod_lt _ hL⟩) =
      ∑ m : Fin L, γ ^ m.1 * r ⟨(i.1 + m.1) % L, Nat.mod_lt _ hL⟩ by
    field_simp [h1γL]
    linarith
  have hL_eq : L = (L - 1) + 1 := by omega
  have hsplit_last : ∀ f : ℕ → ℝ, ∑ m ∈ Finset.range L, f m =
      (∑ m ∈ Finset.range (L - 1), f m) + f (L - 1) := by
    intro f; conv_lhs => rw [hL_eq]; exact Finset.sum_range_succ f (L - 1)
  have hsplit_first : ∀ f : ℕ → ℝ, ∑ m ∈ Finset.range L, f m =
      f 0 + ∑ m ∈ Finset.range (L - 1), f (m + 1) := by
    intro f; conv_lhs => rw [hL_eq]
    rw [Finset.sum_range_succ', add_comm]
  have hLHS_sum : γ * (∑ m : Fin L, γ ^ m.1 * r ⟨((i.1 + 1) % L + m.1) % L, Nat.mod_lt _ hL⟩) =
      (∑ m ∈ Finset.range (L - 1), γ ^ (m + 1) * r ⟨(i.1 + (m + 1)) % L, Nat.mod_lt _ hL⟩) +
      γ ^ L * r i := by
    rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun m => γ * (γ ^ m * r ⟨((i.1 + 1) % L + m) % L, Nat.mod_lt _ hL⟩)) L]
    rw [hsplit_last]
    congr 1
    · refine Finset.sum_congr rfl fun m _ => ?_
      have hmod : ((i.1 + 1) % L + m) % L = (i.1 + (m + 1)) % L := by
        rw [Nat.mod_add_mod]; congr 1; omega
      have hpow : γ * γ ^ m = γ ^ (m + 1) := by rw [pow_succ']
      simp_rw [hmod]
      calc γ * (γ ^ m * r ⟨(i.1 + (m + 1)) % L, Nat.mod_lt _ hL⟩)
          = (γ * γ ^ m) * r ⟨(i.1 + (m + 1)) % L, Nat.mod_lt _ hL⟩ := by ring
        _ = γ ^ (m + 1) * r ⟨(i.1 + (m + 1)) % L, Nat.mod_lt _ hL⟩ := by rw [hpow]
    · have hmod : ((i.1 + 1) % L + (L - 1)) % L = i.1 := by
        rw [Nat.mod_add_mod]
        have heq : i.1 + 1 + (L - 1) = i.1 + L := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
      have hpow : γ * γ ^ (L - 1) = γ ^ L := by
        conv_rhs => rw [hL_eq, pow_succ']
      have hfin : (⟨((i.1 + 1) % L + (L - 1)) % L, Nat.mod_lt _ hL⟩ : Fin L) = i :=
        Fin.ext hmod
      rw [hfin]
      calc γ * (γ ^ (L - 1) * r i) = (γ * γ ^ (L - 1)) * r i := by ring
        _ = γ ^ L * r i := by rw [hpow]
  have hRHS_sum : (∑ m : Fin L, γ ^ m.1 * r ⟨(i.1 + m.1) % L, Nat.mod_lt _ hL⟩) =
      r i + ∑ m ∈ Finset.range (L - 1), γ ^ (m + 1) * r ⟨(i.1 + (m + 1)) % L, Nat.mod_lt _ hL⟩ := by
    rw [Fin.sum_univ_eq_sum_range (fun m => γ ^ m * r ⟨(i.1 + m) % L, Nat.mod_lt _ hL⟩) L]
    rw [hsplit_first]
    have h0 : (⟨(i.1 + 0) % L, Nat.mod_lt _ hL⟩ : Fin L) = i := Fin.ext (by simp [Nat.mod_eq_of_lt i.2])
    simp only [pow_zero, one_mul, h0]
  rw [hLHS_sum, hRHS_sum]
  ring

-- ============================================================================
-- Section 8.2: Theorem 5 Part 1 — Exact Reduction of TDS on M_L(γ)
-- ============================================================================

def tdsNext {L : ℕ} (hL : 1 ≤ L) : (Bool ⊕ Fin L) → Bool → (Bool ⊕ Fin L)
  | Sum.inl false, false => Sum.inr ⟨0, hL⟩
  | Sum.inl false, true => Sum.inl true
  | Sum.inl true, _ => Sum.inl true
  | Sum.inr i, _ => Sum.inr ⟨(i.1 + 1) % L, Nat.mod_lt _ hL⟩

def tdsMDP {L : ℕ} (hL : 1 ≤ L) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    MDPModel (Bool ⊕ Fin L) Bool where
  hA := inferInstance
  S0 := { Sum.inl false }
  hS0 := ⟨Sum.inl false, rfl⟩
  E := { e | e.2.2 = tdsNext hL e.1 e.2.1 }
  hTot := fun s a => ⟨tdsNext hL s a, rfl⟩
  γ := γ
  hγ0 := hγ0
  hγ1 := hγ1

def tdsReward {L : ℕ} (γ : ℝ) (t : ℝ) : Reward (Bool ⊕ Fin L) Bool
  | (Sum.inl false, true, _) => γ * t
  | (Sum.inr i, true, _) => if i.1 = 0 then 1 else 0
  | _ => 0

lemma tdsReward_isSuccIndep {L : ℕ} (γ t : ℝ) : IsSuccIndep (tdsReward (L := L) γ t) := by
  intro s a s1 s2
  cases s with
  | inl b => cases b <;> cases a <;> rfl
  | inr i => cases a <;> rfl

def tdsBotTraj {L : ℕ} (a : ℕ → Bool) : ℕ → Edge (Bool ⊕ Fin L) Bool
  | 0 => (Sum.inl false, true, Sum.inl true)
  | n + 1 => (Sum.inl true, a n, Sum.inl true)

lemma tdsBotTraj_mem_Xi {L : ℕ} (hL : 1 ≤ L) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (a : ℕ → Bool) :
    tdsBotTraj (L := L) a ∈ (tdsMDP hL γ hγ0 hγ1).Xi := by
  refine Set.mem_biUnion (Set.mem_singleton _) ⟨?_, rfl, ?_⟩
  · intro n; cases n <;> rfl
  · intro n; cases n <;> rfl

lemma tdsMDP_ret_botTraj {L : ℕ} (hL : 1 ≤ L) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (t : ℝ) (a : ℕ → Bool) :
    (tdsMDP hL γ hγ0 hγ1).ret (tdsReward γ t) (tdsBotTraj a) = γ * t := by
  unfold MDPModel.ret
  rw [tsum_eq_single 0]
  · simp [tdsBotTraj, tdsReward]
  · intro n hn
    cases n with
    | zero => exact absurd rfl hn
    | succ m => simp [tdsBotTraj, tdsReward]

def tdsCycTraj {L : ℕ} (hL : 1 ≤ L) (act : ℕ → Bool) : ℕ → Edge (Bool ⊕ Fin L) Bool
  | 0 => (Sum.inl false, false, Sum.inr ⟨0, hL⟩)
  | n + 1 =>
    (Sum.inr ⟨n % L, Nat.mod_lt _ hL⟩, act n, Sum.inr ⟨(n + 1) % L, Nat.mod_lt _ hL⟩)

lemma tdsCycTraj_mem_Xi {L : ℕ} (hL : 1 ≤ L) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (act : ℕ → Bool) :
    tdsCycTraj hL act ∈ (tdsMDP hL γ hγ0 hγ1).Xi := by
  refine Set.mem_biUnion (Set.mem_singleton _) ⟨?_, rfl, ?_⟩
  · intro n
    cases n with
    | zero => rfl
    | succ m =>
      show (Sum.inr ⟨(m + 1) % L, Nat.mod_lt _ hL⟩ : Bool ⊕ Fin L) =
        Sum.inr ⟨(m % L + 1) % L, Nat.mod_lt _ hL⟩
      congr 1; exact Fin.ext (by dsimp only; rw [Nat.mod_add_mod])
  · intro n
    cases n with
    | zero =>
      show (Sum.inr ⟨0, hL⟩ : Bool ⊕ Fin L) = Sum.inr ⟨0 % L, Nat.mod_lt _ hL⟩
      rfl
    | succ m => rfl

lemma tdsMDP_ret_cycTraj {L : ℕ} (hL : 1 ≤ L) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (t : ℝ) (act : ℕ → Bool) :
    (tdsMDP hL γ hγ0 hγ1).ret (tdsReward γ t) (tdsCycTraj hL act) =
      γ * ∑' k : ℕ, (if act (k * L) then (1 : ℝ) else 0) * (γ ^ L) ^ k := by
  have hs_orig := (tdsMDP hL γ hγ0 hγ1).summable_geom_mul_reward (tdsReward γ t) (tdsCycTraj hL act)
  unfold MDPModel.ret
  rw [← hs_orig.sum_add_tsum_nat_add 1]
  have h0 : ∑ n ∈ Finset.range 1, γ ^ n * tdsReward (L := L) γ t (tdsCycTraj hL act n) = 0 := by
    simp [tdsCycTraj, tdsReward]
  change (∑ n ∈ Finset.range 1, γ ^ n * tdsReward (L := L) γ t (tdsCycTraj hL act n)) +
    (∑' n : ℕ, γ ^ (n + 1) * tdsReward (L := L) γ t (tdsCycTraj hL act (n + 1))) = _
  rw [h0, zero_add]
  have hf_eq : (fun n : ℕ => γ ^ (n + 1) * tdsReward (L := L) γ t (tdsCycTraj hL act (n + 1))) =
      fun n : ℕ => if L ∣ n then γ * ((if act n then (1 : ℝ) else 0) * γ ^ n) else 0 := by
    funext n
    simp only [tdsCycTraj, tdsReward]
    by_cases hd : L ∣ n
    · have hmod : n % L = 0 := Nat.mod_eq_zero_of_dvd hd
      rw [if_pos hd]
      cases hact : act n <;> (simp [hmod, pow_succ]; try ring)
    · have hmod : n % L ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
      rw [if_neg hd]
      cases hact : act n <;> simp [hmod]
  rw [hf_eq]
  let g : ℕ → ℝ := fun n => if L ∣ n then γ * ((if act n then (1 : ℝ) else 0) * γ ^ n) else 0
  have hinj : Function.Injective (fun k : ℕ => k * L) := fun k1 k2 h =>
    mul_right_cancel₀ (show L ≠ 0 by omega) h
  have hsupp : Function.support g ⊆ Set.range (fun k : ℕ => k * L) := by
    intro n hn
    simp only [Function.mem_support, g] at hn
    by_cases hd : L ∣ n
    · rcases hd with ⟨k, rfl⟩
      exact ⟨k, mul_comm k L⟩
    · simp [hd] at hn
  rw [← hinj.tsum_eq hsupp, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have hd : L ∣ k * L := dvd_mul_left L k
  simp only [g, if_pos hd, pow_mul']

lemma tdsMDP_Xi_dichotomy {L : ℕ} (hL : 1 ≤ L) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {ξ : ℕ → Edge (Bool ⊕ Fin L) Bool} (hξ : ξ ∈ (tdsMDP hL γ hγ0 hγ1).Xi) :
    (∃ a : ℕ → Bool, ξ = tdsBotTraj a) ∨
    (∃ act : ℕ → Bool, ξ = tdsCycTraj hL act) := by
  rcases Set.mem_iUnion₂.1 hξ with ⟨s, hs, htr⟩
  have hs0 : s = Sum.inl false := Set.mem_singleton_iff.1 hs
  subst hs0
  rcases htr with ⟨hE, hstart, hchain⟩
  cases ha0 : (ξ 0).2.1
  · right
    refine ⟨fun n => (ξ (n + 1)).2.1, ?_⟩
    have hsrc : ∀ n : ℕ, (ξ (n + 1)).1 = Sum.inr ⟨n % L, Nat.mod_lt _ hL⟩ := by
      intro n
      induction n with
      | zero =>
        have hc := hchain 0; have he := hE 0
        change (ξ 0).2.2 = tdsNext hL (ξ 0).1 (ξ 0).2.1 at he
        rw [hstart, ha0] at he; rw [← hc, he]; rfl
      | succ m ih =>
        have hc := hchain (m + 1); have he := hE (m + 1)
        change (ξ (m + 1)).2.2 = tdsNext hL (ξ (m + 1)).1 (ξ (m + 1)).2.1 at he
        rw [ih] at he; rw [← hc, he]
        show (Sum.inr ⟨(m % L + 1) % L, Nat.mod_lt _ hL⟩ : Bool ⊕ Fin L) =
          Sum.inr ⟨(m + 1) % L, Nat.mod_lt _ hL⟩
        congr 1; exact Fin.ext (by dsimp only; rw [Nat.mod_add_mod])
    funext n
    cases n with
    | zero =>
      have he := hE 0
      change (ξ 0).2.2 = tdsNext hL (ξ 0).1 (ξ 0).2.1 at he
      rw [hstart, ha0] at he
      exact Prod.ext hstart (Prod.ext ha0 he)
    | succ m =>
      have he := hE (m + 1)
      change (ξ (m + 1)).2.2 = tdsNext hL (ξ (m + 1)).1 (ξ (m + 1)).2.1 at he
      rw [hsrc m] at he
      refine Prod.ext (hsrc m) (Prod.ext rfl ?_)
      rw [he]
      show (Sum.inr ⟨(m % L + 1) % L, Nat.mod_lt _ hL⟩ : Bool ⊕ Fin L) =
        Sum.inr ⟨(m + 1) % L, Nat.mod_lt _ hL⟩
      congr 1; exact Fin.ext (by dsimp only; rw [Nat.mod_add_mod])
  · left
    refine ⟨fun n => (ξ (n + 1)).2.1, ?_⟩
    have hsrc : ∀ n : ℕ, (ξ (n + 1)).1 = Sum.inl true := by
      intro n
      induction n with
      | zero =>
        have hc := hchain 0; have he := hE 0
        change (ξ 0).2.2 = tdsNext hL (ξ 0).1 (ξ 0).2.1 at he
        rw [hstart, ha0] at he; rw [← hc, he]; rfl
      | succ m ih =>
        have hc := hchain (m + 1); have he := hE (m + 1)
        change (ξ (m + 1)).2.2 = tdsNext hL (ξ (m + 1)).1 (ξ (m + 1)).2.1 at he
        rw [ih] at he; rw [← hc, he]; rfl
    funext n
    cases n with
    | zero =>
      have he := hE 0
      change (ξ 0).2.2 = tdsNext hL (ξ 0).1 (ξ 0).2.1 at he
      rw [hstart, ha0] at he
      exact Prod.ext hstart (Prod.ext ha0 he)
    | succ m =>
      have he := hE (m + 1)
      change (ξ (m + 1)).2.2 = tdsNext hL (ξ (m + 1)).1 (ξ (m + 1)).2.1 at he
      rw [hsrc m] at he
      exact Prod.ext (hsrc m) (Prod.ext rfl he)

lemma tdsMDP_normalize {L : ℕ} (hL : 1 ≤ L) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (t : ℝ) {R' : Reward (Bool ⊕ Fin L) Bool}
    (hord : (tdsMDP hL γ hγ0 hγ1).OrdEquiv (tdsReward γ t) R') :
    ∃ t' : ℝ, R' ∈ (tdsMDP hL γ hγ0 hγ1).CardinalOrbit (tdsReward γ t') ∧
      (tdsMDP hL γ hγ0 hγ1).OrdEquiv (tdsReward γ t) (tdsReward γ t') := by
  let M := tdsMDP hL γ hγ0 hγ1
  have hflip : ∀ (ξ₁ ξ₂ : ℕ → Edge (Bool ⊕ Fin L) Bool) (k : ℕ),
      (∀ n, n ≠ k → ξ₁ n = ξ₂ n) →
      M.ret R' ξ₁ - M.ret R' ξ₂ = γ ^ k * (R' (ξ₁ k) - R' (ξ₂ k)) := by
    intro ξ₁ ξ₂ k hne
    unfold MDPModel.ret
    rw [← (M.summable_geom_mul_reward R' ξ₁).tsum_sub (M.summable_geom_mul_reward R' ξ₂)]
    rw [tsum_eq_single k]
    · change γ ^ k * R' (ξ₁ k) - γ ^ k * R' (ξ₂ k) = _; ring
    · intro n hnk; rw [hne n hnk, sub_self]
  have hrBot_eq : R' (Sum.inl true, false, Sum.inl true) = R' (Sum.inl true, true, Sum.inl true) := by
    let ξ₁ : ℕ → Edge (Bool ⊕ Fin L) Bool := tdsBotTraj (fun _ => false)
    let ξ₂ : ℕ → Edge (Bool ⊕ Fin L) Bool := tdsBotTraj (fun n => decide (n = 0))
    have hξ₁ : ξ₁ ∈ M.Xi := tdsBotTraj_mem_Xi hL γ hγ0 hγ1 _
    have hξ₂ : ξ₂ ∈ M.Xi := tdsBotTraj_mem_Xi hL γ hγ0 hγ1 _
    have heqR : M.ret (tdsReward γ t) ξ₁ = M.ret (tdsReward γ t) ξ₂ := by
      rw [tdsMDP_ret_botTraj, tdsMDP_ret_botTraj]
    have heqR' := (M.ordEquiv_eq_iff hord hξ₁ hξ₂).1 heqR
    have hd := hflip ξ₁ ξ₂ 1 (fun n hn => by
      cases n with
      | zero => rfl
      | succ m =>
        have hm : m ≠ 0 := by omega
        simp [ξ₁, ξ₂, tdsBotTraj, hm])
    rw [heqR', sub_self] at hd
    have hsub : R' (ξ₁ 1) - R' (ξ₂ 1) = 0 := (mul_eq_zero.1 hd.symm).resolve_left (pow_ne_zero 1 hγ0.ne')
    simpa [ξ₁, ξ₂, tdsBotTraj] using sub_eq_zero.1 hsub
  have hri_eq : ∀ i : Fin L, i.1 ≠ 0 →
      R' (Sum.inr i, false, tdsNext hL (Sum.inr i) false) =
      R' (Sum.inr i, true, tdsNext hL (Sum.inr i) true) := by
    intro i hi
    let ξ₁ := tdsCycTraj hL (fun _ => false)
    let ξ₂ := tdsCycTraj hL (fun n => decide (n = i.1))
    have hξ₁ : ξ₁ ∈ M.Xi := tdsCycTraj_mem_Xi hL γ hγ0 hγ1 _
    have hξ₂ : ξ₂ ∈ M.Xi := tdsCycTraj_mem_Xi hL γ hγ0 hγ1 _
    have heqR : M.ret (tdsReward γ t) ξ₁ = M.ret (tdsReward γ t) ξ₂ := by
      rw [tdsMDP_ret_cycTraj, tdsMDP_ret_cycTraj]
      congr 1; refine tsum_congr fun k => ?_
      have hne : k * L ≠ i.1 := by
        intro h
        have h1 : i.1 < L := i.2
        rcases k with _ | k'
        · simp at h; exact hi h.symm
        · have : L ≤ (k' + 1) * L := Nat.le_mul_of_pos_left L (Nat.succ_pos k')
          omega
      simp [hne]
    have heqR' := (M.ordEquiv_eq_iff hord hξ₁ hξ₂).1 heqR
    have hd := hflip ξ₁ ξ₂ (i.1 + 1) (fun n hn => by
      cases n with
      | zero => rfl
      | succ m =>
        have hm : m ≠ i.1 := by omega
        simp [ξ₁, ξ₂, tdsCycTraj, hm])
    rw [heqR', sub_self] at hd
    have hsub : R' (ξ₁ (i.1 + 1)) - R' (ξ₂ (i.1 + 1)) = 0 :=
      (mul_eq_zero.1 hd.symm).resolve_left (pow_ne_zero _ hγ0.ne')
    have hmod_i : i.1 % L = i.1 := Nat.mod_eq_of_lt i.2
    have h1 : ξ₁ (i.1 + 1) = (Sum.inr i, false, tdsNext hL (Sum.inr i) false) := by
      simp only [ξ₁, tdsCycTraj, tdsNext]
      exact Prod.ext (congrArg Sum.inr (Fin.ext hmod_i)) (Prod.ext rfl rfl)
    have h2 : ξ₂ (i.1 + 1) = (Sum.inr i, true, tdsNext hL (Sum.inr i) true) := by
      simp only [ξ₂, tdsCycTraj, tdsNext, decide_true]
      exact Prod.ext (congrArg Sum.inr (Fin.ext hmod_i)) (Prod.ext rfl rfl)
    rw [h1, h2] at hsub
    exact sub_eq_zero.1 hsub
  let c0 : Fin L := ⟨0, hL⟩
  have hrc0_lt : R' (Sum.inr c0, false, tdsNext hL (Sum.inr c0) false) <
      R' (Sum.inr c0, true, tdsNext hL (Sum.inr c0) true) := by
    let ξ₁ := tdsCycTraj hL (fun _ => false)
    let ξ₂ := tdsCycTraj hL (fun n => decide (n = 0))
    have hξ₁ : ξ₁ ∈ M.Xi := tdsCycTraj_mem_Xi hL γ hγ0 hγ1 _
    have hξ₂ : ξ₂ ∈ M.Xi := tdsCycTraj_mem_Xi hL γ hγ0 hγ1 _
    have hltR : M.ret (tdsReward γ t) ξ₁ < M.ret (tdsReward γ t) ξ₂ := by
      rw [tdsMDP_ret_cycTraj, tdsMDP_ret_cycTraj]
      have hs1 : (∑' k : ℕ, (if false = true then (1 : ℝ) else 0) * (γ ^ L) ^ k) = 0 := by simp
      have hs2 : (∑' k : ℕ, (if decide (k * L = 0) then (1 : ℝ) else 0) * (γ ^ L) ^ k) = 1 := by
        rw [tsum_eq_single 0]
        · simp
        · intro k hk; have hne : k * L ≠ 0 := mul_ne_zero hk (by omega); simp [hne]
      rw [hs1, hs2]; linarith
    have hltR' := (M.ordEquiv_lt_iff hord hξ₁ hξ₂).1 hltR
    have hd := hflip ξ₂ ξ₁ 1 (fun n hn => by
      cases n with
      | zero => rfl
      | succ m =>
        have hm : m ≠ 0 := by omega
        simp [ξ₁, ξ₂, tdsCycTraj, hm])
    have hpos : 0 < γ ^ 1 * (R' (ξ₂ 1) - R' (ξ₁ 1)) := by linarith
    have hsub : 0 < R' (ξ₂ 1) - R' (ξ₁ 1) := by nlinarith [pow_pos hγ0 1]
    have h1 : ξ₁ 1 = (Sum.inr c0, false, tdsNext hL (Sum.inr c0) false) := by
      simp only [ξ₁, tdsCycTraj, tdsNext, c0]
      exact Prod.ext (congrArg Sum.inr (Fin.ext (Nat.zero_mod L))) (Prod.ext rfl rfl)
    have h2 : ξ₂ 1 = (Sum.inr c0, true, tdsNext hL (Sum.inr c0) true) := by
      simp only [ξ₂, tdsCycTraj, tdsNext, decide_true, c0]
      exact Prod.ext (congrArg Sum.inr (Fin.ext (Nat.zero_mod L))) (Prod.ext rfl rfl)
    rw [h1, h2] at hsub; linarith
  let Δ := R' (Sum.inr c0, true, tdsNext hL (Sum.inr c0) true) -
    R' (Sum.inr c0, false, tdsNext hL (Sum.inr c0) false)
  have hΔ : 0 < Δ := sub_pos.2 hrc0_lt
  let c : ℝ := Δ⁻¹
  have hc : 0 < c := inv_pos.2 hΔ
  let r : Fin L → ℝ := fun i => c * R' (Sum.inr i, false, tdsNext hL (Sum.inr i) false)
  let Φ : (Bool ⊕ Fin L) → ℝ
    | Sum.inl true => c * R' (Sum.inl true, false, Sum.inl true) / (1 - γ)
    | Sum.inr i => cyclePotential hL γ r i
    | Sum.inl false => c * R' (Sum.inl false, false, Sum.inr c0) + γ * cyclePotential hL γ r c0
  let t' : ℝ := γ⁻¹ * (c * R' (Sum.inl false, true, Sum.inl true) + γ * Φ (Sum.inl true) - Φ (Sum.inl false))
  have hmatch : ∀ e ∈ M.E, tdsReward γ t' e = c * R' e + γ * Φ e.2.2 - Φ e.1 := by
    rintro ⟨s, a, s'⟩ he
    change s' = tdsNext hL s a at he; subst he
    cases s with
    | inl b =>
      cases b with
      | false =>
        cases a with
        | false => simp only [tdsReward, tdsNext, Φ, c0]; ring
        | true => simp only [tdsReward, tdsNext, t']; field_simp [hγ0.ne']
      | true =>
        have h1γ : 1 - γ ≠ 0 := by linarith
        cases a with
        | false => simp only [tdsReward, tdsNext, Φ]; field_simp [h1γ]; ring
        | true => simp only [tdsReward, tdsNext, Φ, ← hrBot_eq]; field_simp [h1γ]; ring
    | inr i =>
      have hbell := cyclePotential_bellman hL hγ0 hγ1 r i
      cases a with
      | false =>
        change (0 : ℝ) = r i + γ * cyclePotential hL γ r ⟨(i.1 + 1) % L, Nat.mod_lt _ hL⟩ -
          cyclePotential hL γ r i
        exact hbell.symm
      | true =>
        by_cases hi : i.1 = 0
        · have hi0 : i = c0 := Fin.ext hi; subst hi0
          have hcΔ : c * (R' (Sum.inr c0, true, tdsNext hL (Sum.inr c0) false) -
              R' (Sum.inr c0, false, tdsNext hL (Sum.inr c0) false)) = 1 := inv_mul_cancel₀ hΔ.ne'
          change (if (0 : ℕ) = 0 then (1 : ℝ) else 0) =
            c * R' (Sum.inr c0, true, tdsNext hL (Sum.inr c0) false) +
            γ * cyclePotential hL γ r ⟨(c0.1 + 1) % L, Nat.mod_lt _ hL⟩ - cyclePotential hL γ r c0
          rw [if_pos rfl]
          dsimp only [r] at hbell
          linarith
        · have hreq := hri_eq i hi
          change (if i.1 = 0 then (1 : ℝ) else 0) =
            c * R' (Sum.inr i, true, tdsNext hL (Sum.inr i) true) +
            γ * cyclePotential hL γ r ⟨(i.1 + 1) % L, Nat.mod_lt _ hL⟩ - cyclePotential hL γ r i
          rw [if_neg hi, ← hreq]
          exact hbell.symm
  have hshift : M.IsPotentialShift (R' - c⁻¹ • tdsReward γ t') := by
    refine ⟨(-c⁻¹) • Φ, (-c⁻¹) * Φ (Sum.inl false), fun s hs => ?_, fun e he => ?_⟩
    · rw [Set.mem_singleton_iff.1 hs]; simp
    · have hm := hmatch e (M.Efeas_subset_E he)
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hcc : c⁻¹ * c = 1 := inv_mul_cancel₀ hc.ne'
      calc R' e - c⁻¹ * tdsReward (L := L) γ t' e
          = R' e - c⁻¹ * (c * R' e + γ * Φ e.2.2 - Φ e.1) := by rw [hm]
        _ = (1 - c⁻¹ * c) * R' e + M.γ * (-c⁻¹ * Φ e.2.2) - -c⁻¹ * Φ e.1 := by dsimp only [M, tdsMDP]; ring
        _ = M.γ * (-c⁻¹ * Φ e.2.2) - -c⁻¹ * Φ e.1 := by rw [hcc]; ring
  have hR'_orb : R' ∈ M.CardinalOrbit (tdsReward γ t') := by
    refine ⟨c⁻¹, inv_pos.2 hc, R' - c⁻¹ • tdsReward γ t', ?_, by simp⟩
    rw [M.V0_eq_potentialShift]; exact hshift
  have hord' : M.OrdEquiv (tdsReward γ t) (tdsReward γ t') :=
    M.ordEquiv_trans hord (M.ordEquiv_symm (M.cardinalOrbit_subset_equivClass (tdsReward γ t') hR'_orb))
  exact ⟨t', hR'_orb, hord'⟩

lemma tdsMDP_param_unique {L : ℕ} (hL : 1 ≤ L) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {t₁ t₂ : ℝ} (h : tdsReward (L := L) γ t₁ ∈ (tdsMDP hL γ hγ0 hγ1).CardinalOrbit (tdsReward γ t₂)) :
    t₁ = t₂ := by
  let M := tdsMDP hL γ hγ0 hγ1
  rcases h with ⟨c, hc, ΔR, hΔR, hEq⟩
  rw [M.V0_eq_potentialShift] at hΔR
  rcases hΔR with ⟨Φ, k, hΦ0, hΔE⟩
  have hret : ∀ ξ ∈ M.Xi, M.ret (tdsReward γ t₁) ξ = c * M.ret (tdsReward γ t₂) ξ - k := by
    intro ξ hξ
    rcases Set.mem_iUnion₂.1 hξ with ⟨s0, hs0, hξ0⟩
    have htele := M.ret_potential_telescope Φ hξ0 (R := ΔR)
      (fun n => hΔE _ (M.XiFrom_mem_Efeas (M.S0_subset_Sfeas hs0) hξ0 n))
    rw [hΦ0 s0 hs0] at htele
    have hlin : M.ret (c • tdsReward γ t₂ + ΔR) ξ = c * M.ret (tdsReward γ t₂) ξ + M.ret ΔR ξ := by
      unfold MDPModel.ret
      have hs1 := M.summable_geom_mul_reward (tdsReward γ t₂) ξ
      have hs2 := M.summable_geom_mul_reward ΔR ξ
      have hsc : Summable (fun n => c * (M.γ ^ n * tdsReward (L := L) γ t₂ (ξ n))) := hs1.mul_left c
      have hfun : (fun n => M.γ ^ n * (c • tdsReward (L := L) γ t₂ + ΔR) (ξ n)) =
          fun n => c * (M.γ ^ n * tdsReward (L := L) γ t₂ (ξ n)) + M.γ ^ n * ΔR (ξ n) := by
        funext n; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hfun, hsc.tsum_add hs2, tsum_mul_left]
    rw [hEq, hlin, htele]; ring
  have hk : k = 0 := by
    have h0 := hret (tdsCycTraj hL (fun _ => false)) (tdsCycTraj_mem_Xi hL γ hγ0 hγ1 _)
    rw [tdsMDP_ret_cycTraj, tdsMDP_ret_cycTraj] at h0
    simp at h0; linarith
  have hc1 : c = 1 := by
    have h1 := hret (tdsCycTraj hL (fun _ => true)) (tdsCycTraj_mem_Xi hL γ hγ0 hγ1 _)
    rw [tdsMDP_ret_cycTraj, tdsMDP_ret_cycTraj, hk, sub_zero] at h1
    have hβ0 : 0 < γ ^ L := pow_pos hγ0 L
    have hβ1 : γ ^ L < 1 := pow_lt_one₀ hγ0.le hγ1 (by omega)
    have hsum : (∑' m : ℕ, (if true = true then (1 : ℝ) else 0) * (γ ^ L) ^ m) = (1 - γ ^ L)⁻¹ := by
      simpa using tsum_geometric_of_lt_one hβ0.le hβ1
    rw [hsum] at h1
    have hpos : 0 < γ * (1 - γ ^ L)⁻¹ := mul_pos hγ0 (inv_pos.2 (sub_pos.2 hβ1))
    nlinarith
  have hb := hret (tdsBotTraj (fun _ => false)) (tdsBotTraj_mem_Xi hL γ hγ0 hγ1 _)
  rw [tdsMDP_ret_botTraj, tdsMDP_ret_botTraj, hk, hc1, one_mul, sub_zero] at hb
  exact mul_left_cancel₀ hγ0.ne' hb

theorem theorem5_part1_tds_reduction {L : ℕ} (hL : 1 ≤ L) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hβhalf : γ ^ L < 1 / 2) :
    let M := tdsMDP hL γ hγ0 hγ1
    let R := tdsReward (L := L) γ
    Fintype.card (Bool ⊕ Fin L) = L + 2 ∧
    (∀ t, IsSuccIndep (R t)) ∧
    volume (cantorSet (γ ^ L)) = 0 ∧
    (∀ t : ℝ, M.CardinallyRigid (R t) ↔ t ∈ cantorSet (γ ^ L)) ∧
    (∀ t₁ t₂ : ℝ, t₁ ≤ t₂ →
      (M.OrdEquiv (R t₁) (R t₂) ↔ t₁ = t₂ ∨ Set.Icc t₁ t₂ ∩ cantorSet (γ ^ L) = ∅)) := by
  intro M R
  have hβ0 : 0 < γ ^ L := pow_pos hγ0 L
  have hβ1 : γ ^ L < 1 := by linarith
  have hord_iff : ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ →
      (M.OrdEquiv (R t₁) (R t₂) ↔ t₁ = t₂ ∨ Set.Icc t₁ t₂ ∩ cantorSet (γ ^ L) = ∅) := by
    intro t₁ t₂ hle
    constructor
    · intro hord
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact Or.inl rfl
      · right
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_empty_iff_false, iff_false, not_and]
        rintro ⟨h1, h2⟩ ⟨w, rfl⟩
        let ξb : ℕ → Edge (Bool ⊕ Fin L) Bool := tdsBotTraj (fun _ => false)
        let ξc := tdsCycTraj hL (fun n => w (n / L))
        have hξb : ξb ∈ M.Xi := tdsBotTraj_mem_Xi hL γ hγ0 hγ1 _
        have hξc : ξc ∈ M.Xi := tdsCycTraj_mem_Xi hL γ hγ0 hγ1 _
        have hret_c : ∀ t, M.ret (R t) ξc = γ * ∑' k : ℕ, (if w k then (1 : ℝ) else 0) * (γ ^ L) ^ k := by
          intro t; rw [tdsMDP_ret_cycTraj]
          congr 1; refine tsum_congr fun k => ?_
          rw [Nat.mul_div_cancel k (by omega)]
        rcases eq_or_lt_of_le h1 with heq | hlt1
        · have heqR1 : M.ret (R t₁) ξb = M.ret (R t₁) ξc := by
            rw [tdsMDP_ret_botTraj, hret_c, ← heq]
          have heqR2 := (M.ordEquiv_eq_iff hord hξb hξc).1 heqR1
          rw [tdsMDP_ret_botTraj, hret_c, ← heq] at heqR2
          nlinarith
        · have hltR1 : M.ret (R t₁) ξb < M.ret (R t₁) ξc := by
            rw [tdsMDP_ret_botTraj, hret_c]; exact mul_lt_mul_of_pos_left hlt1 hγ0
          have hltR2 := (M.ordEquiv_lt_iff hord hξb hξc).1 hltR1
          rw [tdsMDP_ret_botTraj, hret_c] at hltR2
          nlinarith
    · intro hdisj
      rcases hdisj with rfl | hdisj
      · exact M.ordEquiv_refl (R t₁)
      · intro ξ hξ ζ hζ
        have hpair : ∀ x ∈ cantorSet (γ ^ L),
            (x ≤ t₁ ↔ x ≤ t₂) ∧ (t₁ ≤ x ↔ t₂ ≤ x) := by
          intro x hx
          have hnot : ¬ (t₁ ≤ x ∧ x ≤ t₂) := fun h => by
            have : x ∈ Set.Icc t₁ t₂ ∩ cantorSet (γ ^ L) := ⟨h, hx⟩
            rw [hdisj] at this; exact this
          have hcases : x < t₁ ∨ t₂ < x := by
            by_contra h; push_neg at h; exact hnot h
          rcases hcases with hlt1 | hgt2
          · constructor <;> constructor <;> intro _ <;> linarith
          · constructor <;> constructor <;> intro _ <;> linarith
        rcases tdsMDP_Xi_dichotomy hL γ hγ0 hγ1 hξ with ⟨a1, rfl⟩ | ⟨act1, rfl⟩ <;>
        rcases tdsMDP_Xi_dichotomy hL γ hγ0 hγ1 hζ with ⟨a2, rfl⟩ | ⟨act2, rfl⟩
        · rw [tdsMDP_ret_botTraj, tdsMDP_ret_botTraj, tdsMDP_ret_botTraj, tdsMDP_ret_botTraj]
          exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
        · rw [tdsMDP_ret_botTraj, tdsMDP_ret_cycTraj, tdsMDP_ret_botTraj, tdsMDP_ret_cycTraj,
              mul_le_mul_iff_right₀ hγ0, mul_le_mul_iff_right₀ hγ0]
          exact (hpair _ ⟨fun k => act2 (k * L), rfl⟩).2
        · rw [tdsMDP_ret_cycTraj, tdsMDP_ret_botTraj, tdsMDP_ret_cycTraj, tdsMDP_ret_botTraj,
              mul_le_mul_iff_right₀ hγ0, mul_le_mul_iff_right₀ hγ0]
          exact (hpair _ ⟨fun k => act1 (k * L), rfl⟩).1
        · rw [tdsMDP_ret_cycTraj, tdsMDP_ret_cycTraj, tdsMDP_ret_cycTraj, tdsMDP_ret_cycTraj]
  refine ⟨by simp [add_comm], fun t => tdsReward_isSuccIndep γ t, volume_cantorSet_eq_zero hβ0 hβhalf, ?_, hord_iff⟩
  intro t
  constructor
  · intro hrig
    by_contra hnot
    have hopen : IsOpen (cantorSet (γ ^ L))ᶜ := (isClosed_cantorSet hβ0 hβ1).isOpen_compl
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen t hnot
    let t' := t + ε / 2
    have ht_le : t ≤ t' := by dsimp only [t']; linarith
    have hdisj : Set.Icc t t' ∩ cantorSet (γ ^ L) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨h1, h2⟩ hx
      have hdist : dist x t < ε := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h1)]; dsimp only [t'] at h2; linarith
      exact hball hdist hx
    have hord : M.OrdEquiv (R t) (R t') := (hord_iff t t' ht_le).2 (Or.inr hdisj)
    have horb : R t' ∈ M.CardinalOrbit (R t) := by rw [← hrig]; exact hord
    have heq := tdsMDP_param_unique hL γ hγ0 hγ1 horb
    dsimp only [t'] at heq; linarith
  · intro ht
    refine Set.Subset.antisymm ?_ (M.cardinalOrbit_subset_equivClass (R t))
    intro R' hR'
    obtain ⟨t', hR'_orb, hord'⟩ := tdsMDP_normalize hL γ hγ0 hγ1 t hR'
    have ht_eq : t' = t := by
      rcases lt_trichotomy t' t with hlt | rfl | hgt
      · rcases (hord_iff t' t hlt.le).1 (M.ordEquiv_symm hord') with heq | hdisj
        · exact heq
        · have : t ∈ Set.Icc t' t ∩ cantorSet (γ ^ L) := ⟨⟨hlt.le, le_rfl⟩, ht⟩
          rw [hdisj] at this; exact this.elim
      · rfl
      · rcases (hord_iff t t' hgt.le).1 hord' with heq | hdisj
        · exact heq.symm
        · have : t ∈ Set.Icc t t' ∩ cantorSet (γ ^ L) := ⟨⟨le_rfl, hgt.le⟩, ht⟩
          rw [hdisj] at this; exact this.elim
    rw [ht_eq] at hR'_orb
    exact hR'_orb

-- ============================================================================
-- Section 8.3: Theorem 5 Part 2 — Strongly Connected Fractal Rigid Locus Q_β
-- ============================================================================

def shift3MDP (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) : MDPModel Unit (Fin 3) where
  hA := inferInstance
  S0 := Set.univ
  hS0 := ⟨(), trivial⟩
  E := Set.univ
  hTot := fun _ _ => ⟨(), trivial⟩
  γ := β
  hγ0 := hβ0
  hγ1 := hβ1

def shift3Reward (t : ℝ) : Reward Unit (Fin 3) :=
  fun e => if e.2.1 = 1 then t else if e.2.1 = 2 then 1 else 0

noncomputable def mu1 (β : ℝ) (w : ℕ → Fin 3) : ℝ :=
  ∑' k : ℕ, (if w k = 1 then (1 : ℝ) else 0) * β ^ k

noncomputable def mu2 (β : ℝ) (w : ℕ → Fin 3) : ℝ :=
  ∑' k : ℕ, (if w k = 2 then (1 : ℝ) else 0) * β ^ k

def QBeta (β : ℝ) : Set ℝ :=
  { q ∈ Set.Ioo (0 : ℝ) 1 |
      ∃ w₁ w₂ : ℕ → Fin 3, mu1 β w₁ ≠ mu1 β w₂ ∧
        q = -(mu2 β w₁ - mu2 β w₂) / (mu1 β w₁ - mu1 β w₂) }

lemma shift3_ret_eq {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (t : ℝ)
    (η : ℕ → Edge Unit (Fin 3)) :
    (shift3MDP β hβ0 hβ1).ret (shift3Reward t) η =
      t * mu1 β (fun k => (η k).2.1) + mu2 β (fun k => (η k).2.1) := by
  have hs1 : Summable (fun k : ℕ => (if (η k).2.1 = 1 then (1 : ℝ) else 0) * β ^ k) :=
    Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
      (fun k => by split_ifs <;> [simp; exact by simp; positivity])
      (summable_geometric_of_lt_one hβ0.le hβ1)
  have hs2 : Summable (fun k : ℕ => (if (η k).2.1 = 2 then (1 : ℝ) else 0) * β ^ k) :=
    Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
      (fun k => by split_ifs <;> [simp; exact by simp; positivity])
      (summable_geometric_of_lt_one hβ0.le hβ1)
  unfold MDPModel.ret mu1 mu2
  rw [← tsum_mul_left, ← (hs1.mul_left t).tsum_add hs2]
  refine tsum_congr fun k => ?_
  dsimp only [shift3MDP, shift3Reward]
  have hfin3 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by intro a; fin_cases a <;> simp
  rcases hfin3 (η k).2.1 with h | h | h <;> rw [h]
  · simp
  · simp; ring
  · simp [show (2 : Fin 3) ≠ 1 by decide]

lemma shift3_occ_eq {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (η : ℕ → Edge Unit (Fin 3)) :
    (shift3MDP β hβ0 hβ1).occ η ((), 1, ()) = mu1 β (fun k => (η k).2.1) ∧
    (shift3MDP β hβ0 hβ1).occ η ((), 2, ()) = mu2 β (fun k => (η k).2.1) := by
  constructor
  · unfold MDPModel.occ mu1
    refine tsum_congr fun k => ?_
    have hiff : η k = ((), (1 : Fin 3), ()) ↔ (η k).2.1 = 1 := by
      constructor
      · intro h; rw [h]
      · intro h; exact Prod.ext (Subsingleton.elim _ _) (Prod.ext h (Subsingleton.elim _ _))
    by_cases he : (η k).2.1 = 1
    · rw [if_pos (hiff.2 he), if_pos he]; dsimp only [shift3MDP]; ring
    · rw [if_neg (mt hiff.1 he), if_neg he]; ring
  · unfold MDPModel.occ mu2
    refine tsum_congr fun k => ?_
    have hiff : η k = ((), (2 : Fin 3), ()) ↔ (η k).2.1 = 2 := by
      constructor
      · intro h; rw [h]
      · intro h; exact Prod.ext (Subsingleton.elim _ _) (Prod.ext h (Subsingleton.elim _ _))
    by_cases he : (η k).2.1 = 2
    · rw [if_pos (hiff.2 he), if_pos he]; dsimp only [shift3MDP]; ring
    · rw [if_neg (mt hiff.1 he), if_neg he]; ring

lemma shift3_occ_sum {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (η : ℕ → Edge Unit (Fin 3)) :
    (shift3MDP β hβ0 hβ1).occ η ((), 0, ()) +
    (shift3MDP β hβ0 hβ1).occ η ((), 1, ()) +
    (shift3MDP β hβ0 hβ1).occ η ((), 2, ()) = 1 / (1 - β) := by
  let M := shift3MDP β hβ0 hβ1
  have h1 : M.ret (fun _ => (1 : ℝ)) η = 1 / (1 - β) := by
    unfold MDPModel.ret
    dsimp only [M, shift3MDP]
    simp only [mul_one, tsum_geometric_of_lt_one hβ0.le hβ1, one_div]
  rw [← h1, M.ret_eq_rInner_occ]
  unfold rInner
  rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_prod_type]
  simp only [Fintype.sum_unique, Fin.sum_univ_three]
  ring

-- Strongly connected L-state 3-action MDP G_L(γ)
def fractalNext {L : ℕ} (hL : 1 ≤ L) (i : Fin L) : Fin L :=
  ⟨(i.1 + 1) % L, Nat.mod_lt _ hL⟩

def fractalSCCMDP {L : ℕ} (hL : 1 ≤ L) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    MDPModel (Fin L) (Fin 3) where
  hA := inferInstance
  S0 := { ⟨0, hL⟩ }
  hS0 := ⟨⟨0, hL⟩, rfl⟩
  E := { e | e.2.2 = fractalNext hL e.1 }
  hTot := fun s _ => ⟨fractalNext hL s, rfl⟩
  γ := γ
  hγ0 := hγ0
  hγ1 := hγ1

def fractalReward {L : ℕ} (t : ℝ) : Reward (Fin L) (Fin 3) :=
  fun e => if e.1.1 = 0 then (if e.2.1 = 1 then t else if e.2.1 = 2 then 1 else 0) else 0

lemma fractalReward_isSuccIndep {L : ℕ} (t : ℝ) : IsSuccIndep (fractalReward (L := L) t) :=
  fun _ _ _ _ => rfl

lemma fractalSCCMDP_isSCC_univ {L : ℕ} (hL : 1 ≤ L) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (fractalSCCMDP hL γ hγ0 hγ1).IsSCC Set.univ := by
  let G := fractalSCCMDP hL γ hγ0 hγ1
  have hreach_step : ∀ (i : Fin L) (m : ℕ),
      ReachableIn G.E i ⟨(i.1 + m) % L, Nat.mod_lt _ hL⟩ := by
    intro i m
    induction m with
    | zero =>
      have hi : (⟨(i.1 + 0) % L, Nat.mod_lt _ hL⟩ : Fin L) = i :=
        Fin.ext (by simp [Nat.mod_eq_of_lt i.2])
      rw [hi]; exact ReachableIn.refl G.E i
    | succ k ih =>
      let cur : Fin L := ⟨(i.1 + k) % L, Nat.mod_lt _ hL⟩
      let nxt : Fin L := ⟨(i.1 + (k + 1)) % L, Nat.mod_lt _ hL⟩
      have hnxt : nxt = fractalNext hL cur :=
        Fin.ext (by simp [nxt, cur, fractalNext, Nat.mod_add_mod, Nat.add_assoc])
      exact ih.trans (ReachableIn.step (e := (cur, 0, nxt)) hnxt)
  have hreach_all : ∀ u v : Fin L, ReachableIn G.E u v := by
    intro u v
    let d := (v.1 + L - u.1) % L
    have hd : (⟨(u.1 + d) % L, Nat.mod_lt _ hL⟩ : Fin L) = v := by
      apply Fin.ext
      dsimp only
      have hu : u.1 < L := u.2
      have hv : v.1 < L := v.2
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hsum : u.1 + (v.1 + L - u.1) = v.1 + L := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hv]
    have hr := hreach_step u d
    rwa [hd] at hr
  have hSfeas : G.Sfeas = Set.univ := by
    ext v; simp only [Set.mem_univ, iff_true]
    exact ⟨⟨0, hL⟩, Set.mem_singleton _, hreach_all ⟨0, hL⟩ v⟩
  have hEfeas : G.Efeas = G.E := by
    ext e; simp [MDPModel.Efeas, hSfeas]
  refine ⟨fun s _ => by rw [hSfeas]; trivial, ⟨⟨0, hL⟩, trivial⟩, ?_, fun _ _ _ _ _ _ => trivial⟩
  intro u _ v _
  rw [hEfeas]
  exact hreach_all u v

def fractalLift {L : ℕ} (hL : 1 ≤ L) (act : ℕ → Fin 3) : ℕ → Edge (Fin L) (Fin 3) :=
  fun n => (⟨n % L, Nat.mod_lt _ hL⟩, act n, ⟨(n + 1) % L, Nat.mod_lt _ hL⟩)

lemma fractalLift_mem_Xi {L : ℕ} (hL : 1 ≤ L) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (act : ℕ → Fin 3) :
    fractalLift hL act ∈ (fractalSCCMDP hL γ hγ0 hγ1).Xi := by
  refine Set.mem_biUnion (Set.mem_singleton _) ⟨?_, ?_, ?_⟩
  · intro n; show (⟨(n + 1) % L, _⟩ : Fin L) = ⟨(n % L + 1) % L, _⟩
    exact Fin.ext (by dsimp only; rw [Nat.mod_add_mod])
  · exact Fin.ext (Nat.zero_mod L)
  · intro n; rfl

lemma fractalSCCMDP_Xi_eq_lift {L : ℕ} (hL : 1 ≤ L) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {ξ : ℕ → Edge (Fin L) (Fin 3)} (hξ : ξ ∈ (fractalSCCMDP hL γ hγ0 hγ1).Xi) :
    ξ = fractalLift hL (fun n => (ξ n).2.1) := by
  rcases Set.mem_iUnion₂.1 hξ with ⟨s, hs, hE, hstart, hchain⟩
  have hs0 : s = ⟨0, hL⟩ := Set.mem_singleton_iff.1 hs
  subst hs0
  have hsrc : ∀ n : ℕ, (ξ n).1 = ⟨n % L, Nat.mod_lt _ hL⟩ := by
    intro n
    induction n with
    | zero => rw [hstart]; exact Fin.ext (Nat.zero_mod L).symm
    | succ m ih =>
      have hc := hchain m; have he := hE m
      change (ξ m).2.2 = fractalNext hL (ξ m).1 at he
      rw [ih] at he; rw [← hc, he]
      exact Fin.ext (by simp [fractalNext, Nat.mod_add_mod])
  funext n
  have he := hE n
  change (ξ n).2.2 = fractalNext hL (ξ n).1 at he
  rw [hsrc n] at he
  refine Prod.ext (hsrc n) (Prod.ext rfl ?_)
  rw [he]; exact Fin.ext (by dsimp only [fractalNext, fractalLift]; rw [Nat.mod_add_mod])

lemma fractalSCCMDP_ret_eq_shift3 {L : ℕ} (hL : 1 ≤ L) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (t : ℝ) (act : ℕ → Fin 3) :
    (fractalSCCMDP hL γ hγ0 hγ1).ret (fractalReward t) (fractalLift hL act) =
      (shift3MDP (γ ^ L) (pow_pos hγ0 L) (pow_lt_one₀ hγ0.le hγ1 (by omega))).ret
        (shift3Reward t) (fun k => ((), act (k * L), ())) := by
  unfold MDPModel.ret
  have hfun : (fun n : ℕ => γ ^ n * fractalReward (L := L) t (fractalLift hL act n)) =
      fun n : ℕ => if L ∣ n then γ ^ n * shift3Reward t ((), act n, ()) else 0 := by
    funext n
    simp only [fractalLift, fractalReward, shift3Reward]
    by_cases hd : L ∣ n
    · rw [if_pos hd, if_pos (Nat.mod_eq_zero_of_dvd hd)]
    · rw [if_neg hd, if_neg (fun h => hd (Nat.dvd_of_mod_eq_zero h)), mul_zero]
  change (∑' n : ℕ, γ ^ n * fractalReward (L := L) t (fractalLift hL act n)) = _
  rw [hfun]
  let g : ℕ → ℝ := fun n => if L ∣ n then γ ^ n * shift3Reward t ((), act n, ()) else 0
  have hinj : Function.Injective (fun k : ℕ => k * L) := fun k1 k2 h =>
    mul_right_cancel₀ (show L ≠ 0 by omega) h
  have hsupp : Function.support g ⊆ Set.range (fun k : ℕ => k * L) := by
    intro n hn
    simp only [Function.mem_support, g] at hn
    by_cases hd : L ∣ n
    · rcases hd with ⟨k, rfl⟩; exact ⟨k, mul_comm k L⟩
    · simp [hd] at hn
  rw [← hinj.tsum_eq hsupp]
  refine tsum_congr fun k => ?_
  have hd : L ∣ k * L := dvd_mul_left L k
  dsimp only [shift3MDP, g]
  rw [if_pos hd, pow_mul']

lemma fractalSCCMDP_ordEquiv_iff_shift3 {L : ℕ} (hL : 1 ≤ L) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (t₁ t₂ : ℝ) :
    (fractalSCCMDP hL γ hγ0 hγ1).OrdEquiv (fractalReward t₁) (fractalReward t₂) ↔
      (shift3MDP (γ ^ L) (pow_pos hγ0 L) (pow_lt_one₀ hγ0.le hγ1 (by omega))).OrdEquiv
        (shift3Reward t₁) (shift3Reward t₂) := by
  let G := fractalSCCMDP hL γ hγ0 hγ1
  let β := γ ^ L
  have hβ0 : 0 < β := pow_pos hγ0 L
  have hβ1 : β < 1 := pow_lt_one₀ hγ0.le hγ1 (by omega)
  let M3 := shift3MDP β hβ0 hβ1
  constructor
  · intro hord η₁ _ η₂ _
    let ξ₁ := fractalLift hL (fun n => (η₁ (n / L)).2.1)
    let ξ₂ := fractalLift hL (fun n => (η₂ (n / L)).2.1)
    have hξ₁ : ξ₁ ∈ G.Xi := fractalLift_mem_Xi hL γ hγ0 hγ1 _
    have hξ₂ : ξ₂ ∈ G.Xi := fractalLift_mem_Xi hL γ hγ0 hγ1 _
    have h1 : ∀ t, G.ret (fractalReward t) ξ₁ = M3.ret (shift3Reward t) η₁ := fun t => by
      dsimp only [G, M3, ξ₁]
      rw [fractalSCCMDP_ret_eq_shift3]
      congr 1; funext k
      rw [Nat.mul_div_cancel k (by omega)]
    have h2 : ∀ t, G.ret (fractalReward t) ξ₂ = M3.ret (shift3Reward t) η₂ := fun t => by
      dsimp only [G, M3, ξ₂]
      rw [fractalSCCMDP_ret_eq_shift3]
      congr 1; funext k
      rw [Nat.mul_div_cancel k (by omega)]
    have h := hord ξ₁ hξ₁ ξ₂ hξ₂
    rw [h1 t₁, h2 t₁, h1 t₂, h2 t₂] at h
    exact h
  · intro hord ξ₁ hξ₁ ξ₂ hξ₂
    have heq1 := fractalSCCMDP_Xi_eq_lift hL γ hγ0 hγ1 hξ₁
    have heq2 := fractalSCCMDP_Xi_eq_lift hL γ hγ0 hγ1 hξ₂
    let η₁ : ℕ → Edge Unit (Fin 3) := fun k => ((), (ξ₁ (k * L)).2.1, ())
    let η₂ : ℕ → Edge Unit (Fin 3) := fun k => ((), (ξ₂ (k * L)).2.1, ())
    have hη₁ : η₁ ∈ M3.Xi := Set.mem_biUnion (Set.mem_univ ()) ⟨fun _ => trivial, rfl, fun _ => rfl⟩
    have hη₂ : η₂ ∈ M3.Xi := Set.mem_biUnion (Set.mem_univ ()) ⟨fun _ => trivial, rfl, fun _ => rfl⟩
    have h := hord η₁ hη₁ η₂ hη₂
    rw [heq1, heq2]
    rw [fractalSCCMDP_ret_eq_shift3, fractalSCCMDP_ret_eq_shift3,
        fractalSCCMDP_ret_eq_shift3, fractalSCCMDP_ret_eq_shift3]
    exact h

lemma fractalSCCMDP_normalize {L : ℕ} (hL : 1 ≤ L) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) {R' : Reward (Fin L) (Fin 3)}
    (hord : (fractalSCCMDP hL γ hγ0 hγ1).OrdEquiv (fractalReward t) R') :
    ∃ t' ∈ Set.Ioo (0 : ℝ) 1,
      R' ∈ (fractalSCCMDP hL γ hγ0 hγ1).CardinalOrbit (fractalReward t') ∧
      (fractalSCCMDP hL γ hγ0 hγ1).OrdEquiv (fractalReward t) (fractalReward t') := by
  let G := fractalSCCMDP hL γ hγ0 hγ1
  have hflip : ∀ (ξ₁ ξ₂ : ℕ → Edge (Fin L) (Fin 3)) (k : ℕ),
      (∀ n, n ≠ k → ξ₁ n = ξ₂ n) →
      G.ret R' ξ₁ - G.ret R' ξ₂ = γ ^ k * (R' (ξ₁ k) - R' (ξ₂ k)) := by
    intro ξ₁ ξ₂ k hne
    unfold MDPModel.ret
    rw [← (G.summable_geom_mul_reward R' ξ₁).tsum_sub (G.summable_geom_mul_reward R' ξ₂), tsum_eq_single k]
    · change γ ^ k * R' (ξ₁ k) - γ ^ k * R' (ξ₂ k) = _; ring
    · intro n hnk; rw [hne n hnk, sub_self]
  have hri_eq : ∀ (i : Fin L) (a : Fin 3), i.1 ≠ 0 →
      R' (i, a, fractalNext hL i) = R' (i, 0, fractalNext hL i) := by
    intro i a hi
    let ξ₁ := fractalLift hL (fun n => if n = i.1 then a else 0)
    let ξ₂ := fractalLift hL (fun _ => 0)
    have hξ₁ : ξ₁ ∈ G.Xi := fractalLift_mem_Xi hL γ hγ0 hγ1 _
    have hξ₂ : ξ₂ ∈ G.Xi := fractalLift_mem_Xi hL γ hγ0 hγ1 _
    have heqR : G.ret (fractalReward t) ξ₁ = G.ret (fractalReward t) ξ₂ := by
      rw [fractalSCCMDP_ret_eq_shift3, fractalSCCMDP_ret_eq_shift3]
      unfold MDPModel.ret
      refine tsum_congr fun k => ?_
      have hne : k * L ≠ i.1 := by
        intro h; rcases k with _ | k'
        · simp at h; exact hi h.symm
        · have : L ≤ (k' + 1) * L := Nat.le_mul_of_pos_left L (Nat.succ_pos k')
          have := i.2; omega
      simp [hne]
    have heqR' := (G.ordEquiv_eq_iff hord hξ₁ hξ₂).1 heqR
    have hd := hflip ξ₁ ξ₂ i.1 (fun n hn => by simp [ξ₁, ξ₂, fractalLift, hn])
    rw [heqR', sub_self] at hd
    have hsub := sub_eq_zero.1 ((mul_eq_zero.1 hd.symm).resolve_left (pow_ne_zero _ hγ0.ne'))
    have hmod_i : i.1 % L = i.1 := Nat.mod_eq_of_lt i.2
    have h1 : ξ₁ i.1 = (i, a, fractalNext hL i) := by
      simp only [ξ₁, fractalLift, fractalNext, ite_true]
      exact Prod.ext (Fin.ext hmod_i) (Prod.ext rfl rfl)
    have h2 : ξ₂ i.1 = (i, 0, fractalNext hL i) := by
      simp only [ξ₂, fractalLift, fractalNext]
      exact Prod.ext (Fin.ext hmod_i) (Prod.ext rfl rfl)
    rw [h1, h2] at hsub; exact hsub
  let c0 : Fin L := ⟨0, hL⟩
  have hc0_lt : ∀ a b : Fin 3, shift3Reward t ((), a, ()) < shift3Reward t ((), b, ()) →
      R' (c0, a, fractalNext hL c0) < R' (c0, b, fractalNext hL c0) := by
    intro a b hab
    let ξ₁ := fractalLift hL (fun n => if n = 0 then a else 0)
    let ξ₂ := fractalLift hL (fun n => if n = 0 then b else 0)
    have hξ₁ : ξ₁ ∈ G.Xi := fractalLift_mem_Xi hL γ hγ0 hγ1 _
    have hξ₂ : ξ₂ ∈ G.Xi := fractalLift_mem_Xi hL γ hγ0 hγ1 _
    have hltR : G.ret (fractalReward t) ξ₁ < G.ret (fractalReward t) ξ₂ := by
      rw [fractalSCCMDP_ret_eq_shift3, fractalSCCMDP_ret_eq_shift3]
      unfold MDPModel.ret
      rw [tsum_eq_single 0, tsum_eq_single 0]
      · simpa using hab
      · intro k hk; have hne : k * L ≠ 0 := mul_ne_zero hk (by omega); simp [hne, shift3Reward]
      · intro k hk; have hne : k * L ≠ 0 := mul_ne_zero hk (by omega); simp [hne, shift3Reward]
    have hltR' := (G.ordEquiv_lt_iff hord hξ₁ hξ₂).1 hltR
    have hd := hflip ξ₂ ξ₁ 0 (fun n hn => by simp [ξ₁, ξ₂, fractalLift, hn])
    simp only [pow_zero, one_mul] at hd
    have h1 : ξ₁ 0 = (c0, a, fractalNext hL c0) := by
      simp only [ξ₁, fractalLift, fractalNext, c0, ite_true]
      exact Prod.ext (Fin.ext (Nat.zero_mod L)) (Prod.ext rfl rfl)
    have h2 : ξ₂ 0 = (c0, b, fractalNext hL c0) := by
      simp only [ξ₂, fractalLift, fractalNext, c0, ite_true]
      exact Prod.ext (Fin.ext (Nat.zero_mod L)) (Prod.ext rfl rfl)
    rw [h1, h2] at hd; linarith
  have hlt01 : R' (c0, 0, fractalNext hL c0) < R' (c0, 1, fractalNext hL c0) :=
    hc0_lt 0 1 (by simp [shift3Reward, ht.1])
  have hlt12 : R' (c0, 1, fractalNext hL c0) < R' (c0, 2, fractalNext hL c0) :=
    hc0_lt 1 2 (by simp [shift3Reward, ht.2])
  let Δ := R' (c0, 2, fractalNext hL c0) - R' (c0, 0, fractalNext hL c0)
  have hΔ : 0 < Δ := by linarith
  let c : ℝ := Δ⁻¹
  have hc : 0 < c := inv_pos.2 hΔ
  let t' : ℝ := c * (R' (c0, 1, fractalNext hL c0) - R' (c0, 0, fractalNext hL c0))
  have ht' : t' ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨mul_pos hc (sub_pos.2 hlt01), ?_⟩
    have hlt : R' (c0, 1, fractalNext hL c0) - R' (c0, 0, fractalNext hL c0) < Δ := by linarith
    calc t' = Δ⁻¹ * (R' (c0, 1, fractalNext hL c0) - R' (c0, 0, fractalNext hL c0)) := rfl
      _ < Δ⁻¹ * Δ := mul_lt_mul_of_pos_left hlt hc
      _ = 1 := inv_mul_cancel₀ hΔ.ne'
  let r : Fin L → ℝ := fun i => c * R' (i, 0, fractalNext hL i)
  let Φ : Fin L → ℝ := cyclePotential hL γ r
  have hmatch : ∀ e ∈ G.E, fractalReward t' e = c * R' e + γ * Φ e.2.2 - Φ e.1 := by
    rintro ⟨i, a, j⟩ he
    change j = fractalNext hL i at he; subst he
    have hbell := cyclePotential_bellman hL hγ0 hγ1 r i
    by_cases hi : i.1 = 0
    · have hi0 : i = c0 := Fin.ext hi; subst hi0
      fin_cases a
      · change (0 : ℝ) = r c0 + γ * Φ (fractalNext hL c0) - Φ c0
        exact hbell.symm
      · change t' = c * R' (c0, 1, fractalNext hL c0) + γ * Φ (fractalNext hL c0) - Φ c0
        dsimp only [t', Φ, r, fractalNext] at hbell ⊢; linarith
      · change (1 : ℝ) = c * R' (c0, 2, fractalNext hL c0) + γ * Φ (fractalNext hL c0) - Φ c0
        have hcΔ : c * Δ = 1 := inv_mul_cancel₀ hΔ.ne'
        dsimp only [Δ, Φ, r, fractalNext] at hcΔ hbell ⊢; linarith
    · change (if i.1 = 0 then _ else (0 : ℝ)) = c * R' (i, a, fractalNext hL i) + γ * Φ (fractalNext hL i) - Φ i
      rw [if_neg hi, hri_eq i a hi]
      exact hbell.symm
  have hshift : G.IsPotentialShift (R' - c⁻¹ • fractalReward t') := by
    refine ⟨(-c⁻¹) • Φ, (-c⁻¹) * Φ c0, fun s hs => ?_, fun e he => ?_⟩
    · have hsc : s = c0 := Set.mem_singleton_iff.1 hs
      rw [hsc]; simp
    have hm := hmatch e (G.Efeas_subset_E he)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hcc : c⁻¹ * c = 1 := inv_mul_cancel₀ hc.ne'
    calc R' e - c⁻¹ * fractalReward t' e
        = R' e - c⁻¹ * (c * R' e + γ * Φ e.2.2 - Φ e.1) := by rw [hm]
      _ = (1 - c⁻¹ * c) * R' e + G.γ * (-c⁻¹ * Φ e.2.2) - -c⁻¹ * Φ e.1 := by dsimp only [G, fractalSCCMDP]; ring
      _ = G.γ * (-c⁻¹ * Φ e.2.2) - -c⁻¹ * Φ e.1 := by rw [hcc]; ring
  have hR'_orb : R' ∈ G.CardinalOrbit (fractalReward t') := by
    refine ⟨c⁻¹, inv_pos.2 hc, R' - c⁻¹ • fractalReward t', ?_, by simp⟩
    rw [G.V0_eq_potentialShift]; exact hshift
  have hord' : G.OrdEquiv (fractalReward t) (fractalReward t') :=
    G.ordEquiv_trans hord (G.ordEquiv_symm (G.cardinalOrbit_subset_equivClass (fractalReward t') hR'_orb))
  exact ⟨t', ht', hR'_orb, hord'⟩

lemma fractalSCCMDP_param_unique {L : ℕ} (hL : 1 ≤ L) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {t₁ t₂ : ℝ} (h : fractalReward (L := L) t₁ ∈ (fractalSCCMDP hL γ hγ0 hγ1).CardinalOrbit (fractalReward t₂)) :
    t₁ = t₂ := by
  let G := fractalSCCMDP hL γ hγ0 hγ1
  rcases h with ⟨c, hc, ΔR, hΔR, hEq⟩
  rw [G.V0_eq_potentialShift] at hΔR
  rcases hΔR with ⟨Φ, k, hΦ0, hΔE⟩
  have hret : ∀ ξ ∈ G.Xi, G.ret (fractalReward t₁) ξ = c * G.ret (fractalReward t₂) ξ - k := by
    intro ξ hξ
    rcases Set.mem_iUnion₂.1 hξ with ⟨s0, hs0, hξ0⟩
    have htele := G.ret_potential_telescope Φ hξ0 (R := ΔR)
      (fun n => hΔE _ (G.XiFrom_mem_Efeas (G.S0_subset_Sfeas hs0) hξ0 n))
    rw [hΦ0 s0 hs0] at htele
    have hlin : G.ret (c • fractalReward t₂ + ΔR) ξ = c * G.ret (fractalReward t₂) ξ + G.ret ΔR ξ := by
      unfold MDPModel.ret
      have hs1 := G.summable_geom_mul_reward (fractalReward t₂) ξ
      have hs2 := G.summable_geom_mul_reward ΔR ξ
      have hsc : Summable (fun n => c * (G.γ ^ n * fractalReward (L := L) t₂ (ξ n))) := hs1.mul_left c
      have hfun : (fun n => G.γ ^ n * (c • fractalReward (L := L) t₂ + ΔR) (ξ n)) =
          fun n => c * (G.γ ^ n * fractalReward (L := L) t₂ (ξ n)) + G.γ ^ n * ΔR (ξ n) := by
        funext n; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hfun, hsc.tsum_add hs2, tsum_mul_left]
    rw [hEq, hlin, htele]; ring
  have hβ0 : 0 < γ ^ L := pow_pos hγ0 L
  have hβ1 : γ ^ L < 1 := pow_lt_one₀ hγ0.le hγ1 (by omega)
  have hconst : ∀ (a : Fin 3) (t : ℝ),
      G.ret (fractalReward t) (fractalLift hL (fun _ => a)) =
        shift3Reward t ((), a, ()) * (1 - γ ^ L)⁻¹ := by
    intro a t
    rw [fractalSCCMDP_ret_eq_shift3]
    unfold MDPModel.ret
    change (∑' k : ℕ, (γ ^ L) ^ k * shift3Reward t ((), a, ())) = _
    rw [tsum_mul_right, tsum_geometric_of_lt_one hβ0.le hβ1]; ring
  have hk : k = 0 := by
    have h0 := hret (fractalLift hL (fun _ => 0)) (fractalLift_mem_Xi hL γ hγ0 hγ1 _)
    rw [hconst, hconst] at h0; simp [shift3Reward] at h0; linarith
  have hc1 : c = 1 := by
    have h2 := hret (fractalLift hL (fun _ => 2)) (fractalLift_mem_Xi hL γ hγ0 hγ1 _)
    rw [hconst, hconst, hk, sub_zero] at h2
    simp only [shift3Reward, Fin.isValue, show (2 : Fin 3) ≠ 1 by decide, ite_false, ite_true, one_mul] at h2
    have hinv : 0 < (1 - γ ^ L)⁻¹ := inv_pos.2 (sub_pos.2 hβ1)
    nlinarith
  have h1 := hret (fractalLift hL (fun _ => 1)) (fractalLift_mem_Xi hL γ hγ0 hγ1 _)
  rw [hconst, hconst, hk, hc1, one_mul, sub_zero] at h1
  simp only [shift3Reward, Fin.isValue, ite_true] at h1
  exact mul_right_cancel₀ (inv_ne_zero (sub_ne_zero.2 hβ1.ne')) h1

lemma QBeta_pow_mem {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {k : ℕ} (hk : 1 ≤ k) :
    β ^ k ∈ QBeta β := by
  have h11 : mu1 β (fun n => if n = 0 then 1 else 0) = 1 := by
    unfold mu1; rw [tsum_eq_single 0]
    · simp
    · intro n hn; simp [hn]
  have h12 : mu1 β (fun n => if n = k then 2 else 0) = 0 := by
    unfold mu1
    rw [show (fun n : ℕ => (if (if n = k then (2 : Fin 3) else 0) = 1 then (1 : ℝ) else 0) * β ^ n) =
        fun _ => 0 from funext fun n => by split_ifs <;> simp_all]
    exact tsum_zero
  have h21 : mu2 β (fun n => if n = 0 then 1 else 0) = 0 := by
    unfold mu2
    rw [show (fun n : ℕ => (if (if n = 0 then (1 : Fin 3) else 0) = 2 then (1 : ℝ) else 0) * β ^ n) =
        fun _ => 0 from funext fun n => by split_ifs <;> simp_all]
    exact tsum_zero
  have h22 : mu2 β (fun n => if n = k then 2 else 0) = β ^ k := by
    unfold mu2; rw [tsum_eq_single k]
    · simp
    · intro n hn; simp [hn]
  refine ⟨⟨pow_pos hβ0 k, pow_lt_one₀ hβ0.le hβ1 (by omega)⟩,
    fun n => if n = 0 then 1 else 0, fun n => if n = k then 2 else 0, ?_, ?_⟩
  · rw [h11, h12]; norm_num
  · rw [h11, h12, h21, h22]; ring

lemma QBeta_infinite {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    (QBeta β).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => β ^ (n + 1)) ?_ ?_
  · intro m n h; have hmn := pow_inj_of_pos_lt_one hβ0 hβ1 h; omega
  · intro n; exact QBeta_pow_mem hβ0 hβ1 (Nat.succ_pos n)

def diffAlph : Fin 7 → ℝ × ℝ
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (-1, 0)
  | 3 => (0, 1)
  | 4 => (0, -1)
  | 5 => (1, -1)
  | 6 => (-1, 1)

lemma diffAlph_abs_le_one (d : Fin 7) : |(diffAlph d).1| ≤ 1 ∧ |(diffAlph d).2| ≤ 1 := by
  fin_cases d <;> norm_num [diffAlph]

lemma diffAlph_ne_zero_cases (d : Fin 7) (hd : diffAlph d ≠ (0, 0)) :
    |(diffAlph d).1| = 1 ∨ ((diffAlph d).1 = 0 ∧ |(diffAlph d).2| = 1) := by
  fin_cases d
  · exact absurd rfl hd
  · left; norm_num [diffAlph]
  · left; norm_num [diffAlph]
  · right; norm_num [diffAlph]
  · right; norm_num [diffAlph]
  · left; norm_num [diffAlph]
  · left; norm_num [diffAlph]

lemma exists_diffAlph (u v : Fin 3) :
    ∃ d : Fin 7,
      (diffAlph d).1 = (if u = 1 then (1 : ℝ) else 0) - (if v = 1 then (1 : ℝ) else 0) ∧
      (diffAlph d).2 = (if u = 2 then (1 : ℝ) else 0) - (if v = 2 then (1 : ℝ) else 0) := by
  fin_cases u <;> fin_cases v
  · exact ⟨0, by simp [diffAlph]⟩
  · exact ⟨2, by simp [diffAlph]⟩
  · exact ⟨4, by simp [diffAlph]⟩
  · exact ⟨1, by simp [diffAlph]⟩
  · exact ⟨0, by simp [diffAlph]⟩
  · exact ⟨5, by simp [diffAlph]⟩
  · exact ⟨3, by simp [diffAlph]⟩
  · exact ⟨6, by simp [diffAlph]⟩
  · exact ⟨0, by simp [diffAlph]⟩

lemma volume_QBeta_eq_zero {β : ℝ} (hβ0 : 0 < β) (hβ7 : β < 1 / 7) :
    volume (QBeta β) = 0 := by
  have hβ1 : β < 1 := by linarith
  have h1β : 0 < 1 - β := by linarith
  let τ : ℝ := β / (1 - β)
  have hτ_lt : τ < 1 / 6 := by dsimp only [τ]; rw [div_lt_iff₀ h1β]; linarith
  have h1τ : 0 < 1 - τ := by linarith
  let rad : ℝ := 2 / ((1 - β) ^ 2 * (1 - τ) ^ 2)
  have hrad_pos : 0 < rad := by positivity
  have habs_tri : ∀ x y : ℝ, |x| - |y| ≤ |x + y| := fun x y => by
    have h := abs_add_le (x + y) (-y)
    rw [add_neg_cancel_right, abs_neg] at h; linarith
  have hbound : ∀ n : ℕ, 1 ≤ n → volume (QBeta β) ≤ ENNReal.ofReal (2 * rad * (7 * β) ^ n) := by
    intro n hn
    let c1 : (Fin n → Fin 7) → ℝ := fun p => ∑ i : Fin n, (diffAlph (p i)).1 * β ^ (i : ℕ)
    let c2 : (Fin n → Fin 7) → ℝ := fun p => ∑ i : Fin n, (diffAlph (p i)).2 * β ^ (i : ℕ)
    let ctr : (Fin n → Fin 7) → ℝ := fun p => -(c2 p) / (c1 p)
    have hcov : QBeta β ⊆ ⋃ p : Fin n → Fin 7, Set.Icc (ctr p - rad * β ^ n) (ctr p + rad * β ^ n) := by
      rintro q ⟨⟨hq0, hq1⟩, w₁, w₂, hmu1_ne, rfl⟩
      have hne : ∃ k : ℕ, w₁ k ≠ w₂ k := by
        by_contra h; push_neg at h
        have hw : w₁ = w₂ := funext h
        exact hmu1_ne (by rw [hw])
      let k0 := Nat.find hne
      have hk0_ne : w₁ k0 ≠ w₂ k0 := Nat.find_spec hne
      have hk0_min : ∀ k < k0, w₁ k = w₂ k := fun k hk => by
        by_contra h; exact Nat.find_min hne hk h
      let seq : ℕ → Fin 7 := fun j => Classical.choose (exists_diffAlph (w₁ (k0 + j)) (w₂ (k0 + j)))
      have hseq : ∀ j : ℕ,
          (diffAlph (seq j)).1 = (if w₁ (k0 + j) = 1 then (1 : ℝ) else 0) - (if w₂ (k0 + j) = 1 then (1 : ℝ) else 0) ∧
          (diffAlph (seq j)).2 = (if w₁ (k0 + j) = 2 then (1 : ℝ) else 0) - (if w₂ (k0 + j) = 2 then (1 : ℝ) else 0) :=
        fun j => Classical.choose_spec (exists_diffAlph (w₁ (k0 + j)) (w₂ (k0 + j)))
      have hseq0_ne : diffAlph (seq 0) ≠ (0, 0) := by
        intro h0
        have h1 := (hseq 0).1; have h2 := (hseq 0).2
        rw [h0] at h1 h2; simp only [Nat.add_zero] at h1 h2
        have hu1 : w₁ k0 = 1 ↔ w₂ k0 = 1 := by
          by_cases a : w₁ k0 = 1 <;> by_cases b : w₂ k0 = 1 <;> simp [a, b] at h1 ⊢
        have hu2 : w₁ k0 = 2 ↔ w₂ k0 = 2 := by
          by_cases a : w₁ k0 = 2 <;> by_cases b : w₂ k0 = 2 <;> simp [a, b] at h2 ⊢
        have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by intro x; fin_cases x <;> simp
        rcases hfin3 (w₁ k0) with h | h | h
        · rcases hfin3 (w₂ k0) with g | g | g
          · exact hk0_ne (h.trans g.symm)
          · have := hu1.2 g; rw [h] at this; exact absurd this (by decide)
          · have := hu2.2 g; rw [h] at this; exact absurd this (by decide)
        · exact hk0_ne (h.trans (hu1.1 h).symm)
        · exact hk0_ne (h.trans (hu2.1 h).symm)
      have hsum_d1 : Summable (fun j : ℕ => (diffAlph (seq j)).1 * β ^ j) :=
        Summable.of_norm_bounded (summable_geometric_of_lt_one hβ0.le hβ1) fun j => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0.le j)]
          nlinarith [(diffAlph_abs_le_one (seq j)).1, pow_nonneg hβ0.le j]
      have hsum_d2 : Summable (fun j : ℕ => (diffAlph (seq j)).2 * β ^ j) :=
        Summable.of_norm_bounded (summable_geometric_of_lt_one hβ0.le hβ1) fun j => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0.le j)]
          nlinarith [(diffAlph_abs_le_one (seq j)).2, pow_nonneg hβ0.le j]
      let d1 := ∑' j : ℕ, (diffAlph (seq j)).1 * β ^ j
      let d2 := ∑' j : ℕ, (diffAlph (seq j)).2 * β ^ j
      have hmu_shift : ∀ (cval : Fin 3) (sel : ℝ × ℝ → ℝ),
          (∀ j, sel (diffAlph (seq j)) =
            (if w₁ (k0 + j) = cval then (1 : ℝ) else 0) - (if w₂ (k0 + j) = cval then (1 : ℝ) else 0)) →
          (∑' k : ℕ, (if w₁ k = cval then (1 : ℝ) else 0) * β ^ k) -
          (∑' k : ℕ, (if w₂ k = cval then (1 : ℝ) else 0) * β ^ k) =
          β ^ k0 * ∑' j : ℕ, sel (diffAlph (seq j)) * β ^ j := by
        intro cval sel hsel
        have hs1 : Summable (fun k : ℕ => (if w₁ k = cval then (1 : ℝ) else 0) * β ^ k) :=
          Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
            (fun k => by split_ifs <;> [simp; exact by simp; positivity])
            (summable_geometric_of_lt_one hβ0.le hβ1)
        have hs2 : Summable (fun k : ℕ => (if w₂ k = cval then (1 : ℝ) else 0) * β ^ k) :=
          Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
            (fun k => by split_ifs <;> [simp; exact by simp; positivity])
            (summable_geometric_of_lt_one hβ0.le hβ1)
        rw [← hs1.tsum_sub hs2, ← (hs1.sub hs2).sum_add_tsum_nat_add k0]
        have hpref0 : ∑ k ∈ Finset.range k0,
            ((if w₁ k = cval then (1 : ℝ) else 0) * β ^ k - (if w₂ k = cval then (1 : ℝ) else 0) * β ^ k) = 0 :=
          Finset.sum_eq_zero fun k hk => by rw [hk0_min k (Finset.mem_range.1 hk), sub_self]
        rw [hpref0, zero_add, ← tsum_mul_left]
        refine tsum_congr fun j => ?_
        rw [add_comm j k0, hsel j, pow_add]; ring
      have hd1_eq : mu1 β w₁ - mu1 β w₂ = β ^ k0 * d1 := hmu_shift 1 Prod.fst (fun j => (hseq j).1)
      have hd2_eq : mu2 β w₁ - mu2 β w₂ = β ^ k0 * d2 := hmu_shift 2 Prod.snd (fun j => (hseq j).2)
      have hd1_ne : d1 ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hd1_eq; exact hmu1_ne (sub_eq_zero.1 hd1_eq)
      have hq_eq : -(mu2 β w₁ - mu2 β w₂) / (mu1 β w₁ - mu1 β w₂) = -d2 / d1 := by
        rw [hd1_eq, hd2_eq]; field_simp [pow_ne_zero k0 hβ0.ne', hd1_ne]
      have htail_bd : ∀ (f : ℕ → ℝ) (m : ℕ), (∀ j, |f j| ≤ 1) →
          |∑' j : ℕ, f (j + m) * β ^ (j + m)| ≤ β ^ m / (1 - β) := by
        intro f m hf
        have hsm : Summable (fun j : ℕ => f (j + m) * β ^ (j + m)) :=
          Summable.of_norm_bounded ((summable_geometric_of_lt_one hβ0.le hβ1).mul_left (β ^ m)) fun j => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0.le _), pow_add]
            have hle : |f (j + m)| * (β ^ j * β ^ m) ≤ 1 * (β ^ j * β ^ m) :=
              mul_le_mul_of_nonneg_right (hf _) (by positivity)
            linarith
        have hsn : Summable (fun j : ℕ => |f (j + m) * β ^ (j + m)|) := hsm.abs
        calc |∑' j : ℕ, f (j + m) * β ^ (j + m)|
            ≤ ∑' j : ℕ, |f (j + m) * β ^ (j + m)| := by
              simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsm.norm
          _ ≤ ∑' j : ℕ, β ^ m * β ^ j := hsn.tsum_le_tsum (fun j => by
                rw [abs_mul, abs_of_nonneg (pow_nonneg hβ0.le _), pow_add]
                have hle : |f (j + m)| * (β ^ j * β ^ m) ≤ 1 * (β ^ j * β ^ m) :=
                  mul_le_mul_of_nonneg_right (hf _) (by positivity)
                linarith)
              ((summable_geometric_of_lt_one hβ0.le hβ1).mul_left (β ^ m))
          _ = β ^ m * (1 - β)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hβ0.le hβ1]
          _ = β ^ m / (1 - β) := by rw [div_eq_mul_inv]
      have htail1_1 := htail_bd (fun j => (diffAlph (seq j)).1) 1 (fun j => (diffAlph_abs_le_one (seq j)).1)
      have htail2_1 := htail_bd (fun j => (diffAlph (seq j)).2) 1 (fun j => (diffAlph_abs_le_one (seq j)).2)
      simp only [pow_one] at htail1_1 htail2_1
      have hd1_split := hsum_d1.sum_add_tsum_nat_add 1
      have hd2_split := hsum_d2.sum_add_tsum_nat_add 1
      simp only [Finset.sum_range_one, pow_zero, mul_one] at hd1_split hd2_split
      have ha0_one : |(diffAlph (seq 0)).1| = 1 := by
        rcases diffAlph_ne_zero_cases (seq 0) hseq0_ne with h1 | ⟨h10, h21⟩
        · exact h1
        · exfalso
          have hd1_le : |d1| ≤ τ := by
            dsimp only [d1]; rw [← hd1_split, h10, zero_add]; exact htail1_1
          have hd2_ge : 1 - τ ≤ |d2| := by
            have htri := habs_tri (diffAlph (seq 0)).2
              (∑' j : ℕ, (diffAlph (seq (j + 1))).2 * β ^ (j + 1))
            rw [hd2_split, h21] at htri
            dsimp only [d2]; linarith
          have hq_abs : |-d2 / d1| < 1 := by rw [← hq_eq, abs_of_pos hq0]; exact hq1
          rw [abs_div, abs_neg, div_lt_one (abs_pos.2 hd1_ne)] at hq_abs
          linarith
      let p : Fin n → Fin 7 := fun i => seq i.1
      refine Set.mem_iUnion.2 ⟨p, ?_⟩
      have hd1_ge : 1 - τ ≤ |d1| := by
        have htri := habs_tri (diffAlph (seq 0)).1
          (∑' j : ℕ, (diffAlph (seq (j + 1))).1 * β ^ (j + 1))
        rw [hd1_split, ha0_one] at htri
        dsimp only [d1]; linarith
      have hc1_ge : 1 - τ ≤ |c1 p| := by
        have hn' : n = (n - 1) + 1 := by omega
        have hsplit_n : ∀ f : ℕ → ℝ, ∑ j ∈ Finset.range n, f j =
            f 0 + ∑ j ∈ Finset.range (n - 1), f (j + 1) := by
          intro f; conv_lhs => rw [hn']
          rw [Finset.sum_range_succ', add_comm]
        have hc1_split : c1 p = (diffAlph (seq 0)).1 +
            ∑ j ∈ Finset.range (n - 1), (diffAlph (seq (j + 1))).1 * β ^ (j + 1) := by
          dsimp only [c1, p]
          rw [Fin.sum_univ_eq_sum_range (fun j => (diffAlph (seq j)).1 * β ^ j) n, hsplit_n]
          simp only [pow_zero, mul_one]
        have hrest : |∑ j ∈ Finset.range (n - 1), (diffAlph (seq (j + 1))).1 * β ^ (j + 1)| ≤ τ := by
          calc |∑ j ∈ Finset.range (n - 1), (diffAlph (seq (j + 1))).1 * β ^ (j + 1)|
              ≤ ∑ j ∈ Finset.range (n - 1), |(diffAlph (seq (j + 1))).1 * β ^ (j + 1)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j ∈ Finset.range (n - 1), β * β ^ j := Finset.sum_le_sum fun j _ => by
                rw [abs_mul, abs_of_nonneg (pow_nonneg hβ0.le _), pow_succ']
                have hle : |(diffAlph (seq (j + 1))).1| * (β * β ^ j) ≤ 1 * (β * β ^ j) :=
                  mul_le_mul_of_nonneg_right (diffAlph_abs_le_one (seq (j + 1))).1 (by positivity)
                linarith
            _ ≤ ∑' j : ℕ, β * β ^ j :=
                ((summable_geometric_of_lt_one hβ0.le hβ1).mul_left β).sum_le_tsum _ (fun j _ => by positivity)
            _ = τ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hβ0.le hβ1, ← div_eq_mul_inv]
        have htri := habs_tri (diffAlph (seq 0)).1
          (∑ j ∈ Finset.range (n - 1), (diffAlph (seq (j + 1))).1 * β ^ (j + 1))
        rw [← hc1_split, ha0_one] at htri; linarith
      have hc1_ne : c1 p ≠ 0 := abs_pos.1 (by linarith)
      have hc_le : ∀ f : Fin n → ℝ, (∀ i, |f i| ≤ 1) →
          |∑ i : Fin n, f i * β ^ (i : ℕ)| ≤ 1 / (1 - β) := by
        intro f hf
        calc |∑ i : Fin n, f i * β ^ (i : ℕ)|
            ≤ ∑ i : Fin n, |f i * β ^ (i : ℕ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin n, β ^ (i : ℕ) := Finset.sum_le_sum fun i _ => by
              rw [abs_mul, abs_of_nonneg (pow_nonneg hβ0.le _)]
              have hle : |f i| * β ^ i.1 ≤ 1 * β ^ i.1 :=
                mul_le_mul_of_nonneg_right (hf i) (pow_nonneg hβ0.le _)
              linarith
          _ = ∑ k ∈ Finset.range n, β ^ k := Fin.sum_univ_eq_sum_range (fun k => β ^ k) n
          _ ≤ ∑' k : ℕ, β ^ k := (summable_geometric_of_lt_one hβ0.le hβ1).sum_le_tsum _ (fun k _ => by positivity)
          _ = 1 / (1 - β) := by rw [tsum_geometric_of_lt_one hβ0.le hβ1, one_div]
      have hc1_le : |c1 p| ≤ 1 / (1 - β) := hc_le _ fun i => (diffAlph_abs_le_one (p i)).1
      have hc2_le : |c2 p| ≤ 1 / (1 - β) := hc_le _ fun i => (diffAlph_abs_le_one (p i)).2
      have hdiff1 : |d1 - c1 p| ≤ β ^ n / (1 - β) := by
        have hs := hsum_d1.sum_add_tsum_nat_add n
        have hp_eq : ∑ i ∈ Finset.range n, (diffAlph (seq i)).1 * β ^ i = c1 p := by
          dsimp only [c1, p]; exact (Fin.sum_univ_eq_sum_range (fun i => (diffAlph (seq i)).1 * β ^ i) n).symm
        have hsub : d1 - c1 p = ∑' j : ℕ, (diffAlph (seq (j + n))).1 * β ^ (j + n) := by
          dsimp only [d1]; rw [← hs, hp_eq]; ring
        rw [hsub]; exact htail_bd (fun j => (diffAlph (seq j)).1) n (fun j => (diffAlph_abs_le_one (seq j)).1)
      have hdiff2 : |d2 - c2 p| ≤ β ^ n / (1 - β) := by
        have hs := hsum_d2.sum_add_tsum_nat_add n
        have hp_eq : ∑ i ∈ Finset.range n, (diffAlph (seq i)).2 * β ^ i = c2 p := by
          dsimp only [c2, p]; exact (Fin.sum_univ_eq_sum_range (fun i => (diffAlph (seq i)).2 * β ^ i) n).symm
        have hsub : d2 - c2 p = ∑' j : ℕ, (diffAlph (seq (j + n))).2 * β ^ (j + n) := by
          dsimp only [d2]; rw [← hs, hp_eq]; ring
        rw [hsub]; exact htail_bd (fun j => (diffAlph (seq j)).2) n (fun j => (diffAlph_abs_le_one (seq j)).2)
      have hdist : |-d2 / d1 - ctr p| ≤ rad * β ^ n := by
        have hident : -d2 / d1 - ctr p = (c2 p * (d1 - c1 p) - c1 p * (d2 - c2 p)) / (d1 * c1 p) := by
          dsimp only [ctr]; field_simp [hd1_ne, hc1_ne]; ring
        rw [hident, abs_div, abs_mul]
        have hnum : |c2 p * (d1 - c1 p) - c1 p * (d2 - c2 p)| ≤ 2 * β ^ n / (1 - β) ^ 2 := by
          calc |c2 p * (d1 - c1 p) - c1 p * (d2 - c2 p)|
              ≤ |c2 p * (d1 - c1 p)| + |c1 p * (d2 - c2 p)| := abs_sub _ _
            _ = |c2 p| * |d1 - c1 p| + |c1 p| * |d2 - c2 p| := by rw [abs_mul, abs_mul]
            _ ≤ (1 / (1 - β)) * (β ^ n / (1 - β)) + (1 / (1 - β)) * (β ^ n / (1 - β)) :=
                add_le_add (mul_le_mul hc2_le hdiff1 (abs_nonneg _) (by positivity))
                  (mul_le_mul hc1_le hdiff2 (abs_nonneg _) (by positivity))
            _ = 2 * β ^ n / (1 - β) ^ 2 := by field_simp [h1β.ne']; ring
        have hden : (1 - τ) ^ 2 ≤ |d1| * |c1 p| := by nlinarith
        calc |c2 p * (d1 - c1 p) - c1 p * (d2 - c2 p)| / (|d1| * |c1 p|)
            ≤ (2 * β ^ n / (1 - β) ^ 2) / (1 - τ) ^ 2 :=
              div_le_div₀ (by positivity) hnum (sq_pos_of_pos h1τ) hden
          _ = rad * β ^ n := by dsimp only [rad]; rw [div_div]; ring
      rw [hq_eq]
      rw [abs_le] at hdist
      exact ⟨by linarith, by linarith⟩
    calc volume (QBeta β)
        ≤ volume (⋃ p : Fin n → Fin 7, Set.Icc (ctr p - rad * β ^ n) (ctr p + rad * β ^ n)) :=
          measure_mono hcov
      _ ≤ ∑ p : Fin n → Fin 7, volume (Set.Icc (ctr p - rad * β ^ n) (ctr p + rad * β ^ n)) :=
          measure_iUnion_fintype_le _ _
      _ = ∑ _p : Fin n → Fin 7, ENNReal.ofReal (2 * rad * β ^ n) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Real.volume_Icc]; congr 1; ring
      _ = (Fintype.card (Fin n → Fin 7) : ENNReal) * ENNReal.ofReal (2 * rad * β ^ n) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ENNReal.ofReal (2 * rad * (7 * β) ^ n) := by
          have hcard : Fintype.card (Fin n → Fin 7) = 7 ^ n := by simp
          rw [hcard, ← ENNReal.ofReal_natCast (7 ^ n), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; push_cast; rw [mul_pow]; ring
  have htend : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal (2 * rad * (7 * β) ^ (n + 1)))
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun n : ℕ => 2 * rad * (7 * β) ^ (n + 1)) Filter.atTop (nhds 0) := by
      have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 7 * β) (by linarith) (by linarith)).comp
        (Filter.tendsto_add_atTop_nat 1)
      simpa using hpow.const_mul (2 * rad)
    simpa using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0
  exact le_antisymm (ge_of_tendsto' htend fun n => hbound (n + 1) (Nat.succ_pos n)) (zero_le _)

theorem theorem5_part2_strongly_connected_fractal {L : ℕ} (hL : 1 ≤ L) (γ : ℝ)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hβ7 : γ ^ L < 1 / 7) :
    let G := fractalSCCMDP hL γ hγ0 hγ1
    let R := fractalReward (L := L)
    let β := γ ^ L
    G.IsSCC Set.univ ∧
    (∀ t, IsSuccIndep (R t)) ∧
    { t ∈ Set.Ioo (0 : ℝ) 1 | G.CardinallyRigid (R t) } = QBeta β ∧
    (∀ k : ℕ, 1 ≤ k → β ^ k ∈ QBeta β) ∧
    (QBeta β).Infinite ∧
    volume (QBeta β) = 0 ∧
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, t ∉ QBeta β →
      ∃ ε > 0, ∀ t' ∈ Set.Ioo (t - ε) (t + ε), t' ∈ Set.Ioo (0 : ℝ) 1 →
        G.OrdEquiv (R t) (R t')) ∧
    IsOpen (Set.Ioo (0 : ℝ) 1 \ QBeta β) := by
  intro G R β
  have hβ0 : 0 < β := pow_pos hγ0 L
  have hβ1 : β < 1 := by linarith
  have hβhalf : β < 1 / 2 := by linarith
  let M3 := shift3MDP β hβ0 hβ1
  have hnonQ_open : ∀ t ∈ Set.Ioo (0 : ℝ) 1, t ∉ QBeta β →
      ∃ ε > 0, ∀ t' ∈ Set.Ioo (t - ε) (t + ε), t' ∈ Set.Ioo (0 : ℝ) 1 →
        G.OrdEquiv (R t) (R t') := by
    intro t ht hnotQ
    have hinj : Set.InjOn (M3.ret (shift3Reward t)) M3.Xi := by
      intro η₁ hη₁ η₂ hη₂ heq
      by_contra hne
      have hocc_ne : M3.occ η₁ ≠ M3.occ η₂ :=
        fun h => hne ((M3.lemma73_occ_bounds_lt_half hβhalf).2 hη₁ hη₂ h)
      rw [shift3_ret_eq hβ0 hβ1, shift3_ret_eq hβ0 hβ1] at heq
      let w₁ : ℕ → Fin 3 := fun k => (η₁ k).2.1
      let w₂ : ℕ → Fin 3 := fun k => (η₂ k).2.1
      change t * mu1 β w₁ + mu2 β w₁ = t * mu1 β w₂ + mu2 β w₂ at heq
      by_cases h1 : mu1 β w₁ = mu1 β w₂
      · have h2 : mu2 β w₁ = mu2 β w₂ := by rw [h1] at heq; linarith
        have ho1 := shift3_occ_eq hβ0 hβ1 η₁
        have ho2 := shift3_occ_eq hβ0 hβ1 η₂
        have hs1 := shift3_occ_sum hβ0 hβ1 η₁
        have hs2 := shift3_occ_sum hβ0 hβ1 η₂
        have h0 : M3.occ η₁ ((), 0, ()) = M3.occ η₂ ((), 0, ()) := by
          dsimp only [M3] at ho1 ho2 hs1 hs2 ⊢
          change M3.occ η₁ ((), 1, ()) = mu1 β w₁ ∧ M3.occ η₁ ((), 2, ()) = mu2 β w₁ at ho1
          change M3.occ η₂ ((), 1, ()) = mu1 β w₂ ∧ M3.occ η₂ ((), 2, ()) = mu2 β w₂ at ho2
          linarith
        apply hocc_ne
        funext e
        rcases e with ⟨⟨⟩, a, ⟨⟩⟩
        fin_cases a
        · exact h0
        · change M3.occ η₁ ((), 1, ()) = M3.occ η₂ ((), 1, ())
          rw [ho1.1, ho2.1]; exact h1
        · change M3.occ η₁ ((), 2, ()) = M3.occ η₂ ((), 2, ())
          rw [ho1.2, ho2.2]; exact h2
      · apply hnotQ
        refine ⟨ht, w₁, w₂, h1, ?_⟩
        have hsub : t * (mu1 β w₁ - mu1 β w₂) = -(mu2 β w₁ - mu2 β w₂) := by linarith
        exact eq_div_of_mul_eq (sub_ne_zero.2 h1) hsub
    have h43 := M3.theorem4_part3_equiv_lt_half hβhalf (shift3Reward t)
    have hint : shift3Reward t ∈ interior (M3.EquivClass (shift3Reward t)) := h43.1.mp hinj
    have hcont : Continuous (fun u : ℝ => shift3Reward u) := by
      refine continuous_pi fun e => ?_
      dsimp only [shift3Reward]
      split_ifs
      · exact continuous_id
      · exact continuous_const
      · exact continuous_const
    have hopen_pre : IsOpen ((fun u : ℝ => shift3Reward u) ⁻¹' interior (M3.EquivClass (shift3Reward t))) :=
      isOpen_interior.preimage hcont
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen_pre t hint
    refine ⟨ε, hε, fun t' ht' _ => ?_⟩
    have hdist : dist t' t < ε := by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
    have h3 : M3.OrdEquiv (shift3Reward t) (shift3Reward t') := interior_subset (hball hdist)
    exact (fractalSCCMDP_ordEquiv_iff_shift3 hL γ hγ0 hγ1 t t').2 h3
  have hrig_eq : { t ∈ Set.Ioo (0 : ℝ) 1 | G.CardinallyRigid (R t) } = QBeta β := by
    ext t
    constructor
    · rintro ⟨ht, hrig⟩
      by_contra hnotQ
      obtain ⟨ε, hε, hnbhd⟩ := hnonQ_open t ht hnotQ
      let δ := min (ε / 2) ((1 - t) / 2)
      have hδ : 0 < δ := lt_min (by linarith) (by linarith [ht.2])
      let t' := t + δ
      have ht'_nbhd : t' ∈ Set.Ioo (t - ε) (t + ε) := ⟨by linarith, by linarith [min_le_left (ε / 2) ((1 - t) / 2)]⟩
      have ht'_01 : t' ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [min_le_right (ε / 2) ((1 - t) / 2)]⟩
      have hord := hnbhd t' ht'_nbhd ht'_01
      have horb : R t' ∈ G.CardinalOrbit (R t) := by rw [← hrig]; exact hord
      have heq := fractalSCCMDP_param_unique hL γ hγ0 hγ1 horb
      dsimp only [t'] at heq; linarith
    · intro htQ
      refine ⟨htQ.1, Set.Subset.antisymm ?_ (G.cardinalOrbit_subset_equivClass (R t))⟩
      intro R' hR'
      obtain ⟨t', _, hR'_orb, hord'⟩ := fractalSCCMDP_normalize hL γ hγ0 hγ1 htQ.1 hR'
      rcases htQ with ⟨_, w₁, w₂, hmu1_ne, ht_eq⟩
      have h3ord := (fractalSCCMDP_ordEquiv_iff_shift3 hL γ hγ0 hγ1 t t').1 hord'
      let η₁ : ℕ → Edge Unit (Fin 3) := fun k => ((), w₁ k, ())
      let η₂ : ℕ → Edge Unit (Fin 3) := fun k => ((), w₂ k, ())
      have hη₁ : η₁ ∈ M3.Xi := Set.mem_biUnion (Set.mem_univ ()) ⟨fun _ => trivial, rfl, fun _ => rfl⟩
      have hη₂ : η₂ ∈ M3.Xi := Set.mem_biUnion (Set.mem_univ ()) ⟨fun _ => trivial, rfl, fun _ => rfl⟩
      have htie_t : M3.ret (shift3Reward t) η₁ = M3.ret (shift3Reward t) η₂ := by
        rw [shift3_ret_eq hβ0 hβ1, shift3_ret_eq hβ0 hβ1]
        have hsub : t * (mu1 β w₁ - mu1 β w₂) = -(mu2 β w₁ - mu2 β w₂) := by
          rw [ht_eq]; exact div_mul_cancel₀ _ (sub_ne_zero.2 hmu1_ne)
        linarith
      have htie_t' := (M3.ordEquiv_eq_iff h3ord hη₁ hη₂).1 htie_t
      rw [shift3_ret_eq hβ0 hβ1, shift3_ret_eq hβ0 hβ1] at htie_t'
      have ht'_eq : t' = t := by
        have h1 : t' * (mu1 β w₁ - mu1 β w₂) = -(mu2 β w₁ - mu2 β w₂) := by linarith
        have h2 : t * (mu1 β w₁ - mu1 β w₂) = -(mu2 β w₁ - mu2 β w₂) := by
          rw [ht_eq]; exact div_mul_cancel₀ _ (sub_ne_zero.2 hmu1_ne)
        exact mul_right_cancel₀ (sub_ne_zero.2 hmu1_ne) (h1.trans h2.symm)
      rw [ht'_eq] at hR'_orb
      exact hR'_orb
  have hopen_compl : IsOpen (Set.Ioo (0 : ℝ) 1 \ QBeta β) := by
    rw [Metric.isOpen_iff]
    rintro t ⟨ht, hnotQ⟩
    obtain ⟨ε, hε, hnbhd⟩ := hnonQ_open t ht hnotQ
    let δ := min ε (min t (1 - t))
    have hδ : 0 < δ := lt_min hε (lt_min ht.1 (sub_pos.2 ht.2))
    refine ⟨δ, hδ, fun t' ht' => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht'
    have ht'_01 : t' ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by linarith [min_le_right ε (min t (1 - t)), min_le_left t (1 - t)],
       by linarith [min_le_right ε (min t (1 - t)), min_le_right t (1 - t)]⟩
    have ht'_nbhd : t' ∈ Set.Ioo (t - ε) (t + ε) :=
      ⟨by linarith [min_le_left ε (min t (1 - t))], by linarith [min_le_left ε (min t (1 - t))]⟩
    refine ⟨ht'_01, fun ht'Q => ?_⟩
    have hrig' : G.CardinallyRigid (R t') := by
      have hm : t' ∈ { u ∈ Set.Ioo (0 : ℝ) 1 | G.CardinallyRigid (R u) } := by rw [hrig_eq]; exact ht'Q
      exact hm.2
    have hord := hnbhd t' ht'_nbhd ht'_01
    have horb : R t ∈ G.CardinalOrbit (R t') := by rw [← hrig']; exact G.ordEquiv_symm hord
    have heq := fractalSCCMDP_param_unique hL γ hγ0 hγ1 horb
    exact hnotQ (heq ▸ ht'Q)
  exact ⟨fractalSCCMDP_isSCC_univ hL γ hγ0 hγ1, fun t => fractalReward_isSuccIndep t, hrig_eq,
    fun k hk => QBeta_pow_mem hβ0 hβ1 hk, QBeta_infinite hβ0 hβ1,
    volume_QBeta_eq_zero hβ0 hβ7, hnonQ_open, hopen_compl⟩

-- ============================================================================
-- Section 8.4: Theorem 5 Part 3 — Non-Semialgebraicity for Every γ ∈ (0, 1)
-- ============================================================================

inductive IsSemialgebraic {ι : Type*} : Set (ι → ℝ) → Prop
  | pos (p : MvPolynomial ι ℝ) : IsSemialgebraic { x | 0 < MvPolynomial.eval x p }
  | compl {X : Set (ι → ℝ)} : IsSemialgebraic X → IsSemialgebraic Xᶜ
  | inter {X Y : Set (ι → ℝ)} : IsSemialgebraic X → IsSemialgebraic Y → IsSemialgebraic (X ∩ Y)

lemma IsSemialgebraic.union {ι : Type*} {X Y : Set (ι → ℝ)}
    (hX : IsSemialgebraic X) (hY : IsSemialgebraic Y) : IsSemialgebraic (X ∪ Y) := by
  have heq : X ∪ Y = (Xᶜ ∩ Yᶜ)ᶜ := by ext x; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_inter_iff]; tauto
  rw [heq]; exact (hX.compl.inter hY.compl).compl

lemma IsSemialgebraic.nonneg {ι : Type*} (p : MvPolynomial ι ℝ) :
    IsSemialgebraic { x : ι → ℝ | 0 ≤ MvPolynomial.eval x p } := by
  have heq : { x : ι → ℝ | 0 ≤ MvPolynomial.eval x p } = { x | 0 < MvPolynomial.eval x (-p) }ᶜ := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_compl_iff, map_neg, Left.neg_pos_iff, not_lt]
  rw [heq]; exact (IsSemialgebraic.pos (-p)).compl

lemma IsSemialgebraic.eq_zero {ι : Type*} (p : MvPolynomial ι ℝ) :
    IsSemialgebraic { x : ι → ℝ | MvPolynomial.eval x p = 0 } := by
  have heq : { x : ι → ℝ | MvPolynomial.eval x p = 0 } =
      { x | 0 ≤ MvPolynomial.eval x p } ∩ { x | 0 < MvPolynomial.eval x p }ᶜ := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_compl_iff, not_lt, ← le_antisymm_iff]
    exact eq_comm
  rw [heq]; exact (IsSemialgebraic.nonneg p).inter (IsSemialgebraic.pos p).compl

lemma IsSemialgebraic.exists_finset_determined {ι : Type*} {X : Set (ι → ℝ)}
    (hX : IsSemialgebraic X) :
    ∃ A : Finset (MvPolynomial ι ℝ), ∀ x y : ι → ℝ,
      (∀ p ∈ A, 0 < MvPolynomial.eval x p ↔ 0 < MvPolynomial.eval y p) →
      (x ∈ X ↔ y ∈ X) := by
  induction hX with
  | pos p => exact ⟨{p}, fun x y h => h p (Finset.mem_singleton_self p)⟩
  | compl _ ih =>
    rcases ih with ⟨A, hA⟩
    exact ⟨A, fun x y h => not_congr (hA x y h)⟩
  | inter _ _ ihX ihY =>
    rcases ihX with ⟨AX, hAX⟩
    rcases ihY with ⟨AY, hAY⟩
    exact ⟨AX ∪ AY, fun x y h => and_congr
      (hAX x y fun p hp => h p (Finset.mem_union_left _ hp))
      (hAY x y fun p hp => h p (Finset.mem_union_right _ hp))⟩

noncomputable def poly1D {ι : Type*} (a b : ι → ℝ) (p : MvPolynomial ι ℝ) : Polynomial ℝ :=
  MvPolynomial.eval₂ Polynomial.C (fun i => Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i)) p

lemma poly1D_eval {ι : Type*} (a b : ι → ℝ) (p : MvPolynomial ι ℝ) (t : ℝ) :
    (poly1D a b p).eval t = MvPolynomial.eval (fun i => a i + t * b i) p := by
  unfold poly1D
  change Polynomial.evalRingHom t (MvPolynomial.eval₂Hom Polynomial.C
    (fun i => Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i)) p) =
    MvPolynomial.eval (fun i => a i + t * b i) p
  rw [← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom]
  have hC : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℝ := by ext r; simp
  have hv : (fun i => Polynomial.evalRingHom t (Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i))) =
      fun i => a i + t * b i := by funext i; simp; ring
  rw [hC, hv]; rfl

lemma poly_continuous (q : Polynomial ℝ) : Continuous (fun t : ℝ => q.eval t) := by
  have heq : (fun t : ℝ => q.eval t) = fun t => ∑ j ∈ Finset.range (q.natDegree + 1), q.coeff j * t ^ j := by
    funext t; exact q.eval_eq_sum_range t
  rw [heq]
  exact continuous_finset_sum _ fun j _ => continuous_const.mul (continuous_pow j)

lemma poly_sign_const_of_no_roots (q : Polynomial ℝ) {u v : ℝ}
    (hno : ∀ t ∈ Set.Icc (min u v) (max u v), q.eval t ≠ 0) :
    0 < q.eval u ↔ 0 < q.eval v := by
  have hcont := poly_continuous q
  have hsub : ∀ w z : ℝ, w ≤ z → (∀ t ∈ Set.Icc w z, q.eval t ≠ 0) →
      (0 < q.eval w → 0 < q.eval z) ∧ (0 < q.eval z → 0 < q.eval w) := by
    intro w z hwz hnz
    constructor
    · intro hw; by_contra hle; push_neg at hle
      have hlt : q.eval z < 0 := lt_of_le_of_ne hle (hnz z ⟨hwz, le_rfl⟩)
      obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' hwz hcont.continuousOn ⟨hlt.le, hw.le⟩
      exact hnz t ht ht0
    · intro hz; by_contra hle; push_neg at hle
      have hlt : q.eval w < 0 := lt_of_le_of_ne hle (hnz w ⟨le_rfl, hwz⟩)
      obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc hwz hcont.continuousOn ⟨hlt.le, hz.le⟩
      exact hnz t ht ht0
  rcases le_total u v with huv | hvu
  · rw [min_eq_left huv, max_eq_right huv] at hno
    have h := hsub u v huv hno; exact ⟨h.1, h.2⟩
  · rw [min_eq_right hvu, max_eq_left hvu] at hno
    have h := hsub v u hvu hno; exact ⟨h.2, h.1⟩

theorem not_isSemialgebraic_of_affine_slice {ι : Type*} {X : Set (ι → ℝ)}
    (a b : ι → ℝ)
    (hinf : { t ∈ Set.Ioo (0 : ℝ) 1 | (fun i => a i + t * b i) ∈ X }.Infinite)
    (hvol : volume { t ∈ Set.Ioo (0 : ℝ) 1 | (fun i => a i + t * b i) ∈ X } = 0) :
    ¬ IsSemialgebraic X := by
  intro hX
  obtain ⟨A, hA⟩ := hX.exists_finset_determined
  let S := { t ∈ Set.Ioo (0 : ℝ) 1 | (fun i => a i + t * b i) ∈ X }
  let F : Set ℝ := ⋃ p ∈ A, if poly1D a b p = 0 then ∅ else { t : ℝ | (poly1D a b p).eval t = 0 }
  have hF_fin : F.Finite := by
    refine A.finite_toSet.biUnion fun p _ => ?_
    by_cases hp : poly1D a b p = 0
    · simp [hp]
    · rw [if_neg hp]
      have hsub : { t : ℝ | (poly1D a b p).eval t = 0 } ⊆ ((poly1D a b p).roots.toFinset : Set ℝ) := fun t ht => by
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp]; exact ht
      exact ((poly1D a b p).roots.toFinset.finite_toSet).subset hsub
  obtain ⟨tStar, htStarS, htStarF⟩ := (hinf.diff hF_fin).nonempty
  have hopen : IsOpen (Set.Ioo (0 : ℝ) 1 ∩ Fᶜ) := isOpen_Ioo.inter hF_fin.isClosed.isOpen_compl
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen tStar ⟨htStarS.1, htStarF⟩
  have hsub_S : Set.Ioo (tStar - δ) (tStar + δ) ⊆ S := by
    intro t ht
    have hmem : t ∈ Set.Ioo (0 : ℝ) 1 ∩ Fᶜ := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    refine ⟨hmem.1, (hA (fun i => a i + t * b i) (fun i => a i + tStar * b i) ?_).2 htStarS.2⟩
    intro p hp
    rw [← poly1D_eval, ← poly1D_eval]
    by_cases hq0 : poly1D a b p = 0
    · simp [hq0]
    · refine poly_sign_const_of_no_roots (poly1D a b p) fun u hu => ?_
      have hu_ball : u ∈ Set.Ioo (tStar - δ) (tStar + δ) :=
        ⟨lt_of_lt_of_le (lt_min ht.1 (by linarith)) hu.1,
         lt_of_le_of_lt hu.2 (max_lt ht.2 (by linarith))⟩
      have hu_notF : u ∉ F := (hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hu_ball.1], by linarith [hu_ball.2]⟩)).2
      intro hev0
      exact hu_notF (Set.mem_biUnion hp (by rw [if_neg hq0]; exact hev0))
  have hpos : (0 : ENNReal) < volume (Set.Ioo (tStar - δ) (tStar + δ)) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.2 (by linarith)
  have hle : volume (Set.Ioo (tStar - δ) (tStar + δ)) ≤ volume S := measure_mono hsub_S
  rw [hvol] at hle
  exact not_lt_of_ge hle hpos

noncomputable def poly2D {ι : Type*} (a b : ι → ℝ) (p : MvPolynomial (ι ⊕ ι) ℝ) :
    Polynomial (Polynomial ℝ) :=
  MvPolynomial.eval₂ (Polynomial.C.comp Polynomial.C)
    (Sum.elim
      (fun i => Polynomial.C (Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i)))
      (fun i => Polynomial.C (Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i)) +
                Polynomial.X * Polynomial.C (Polynomial.C (b i)))) p

lemma poly2D_eval {ι : Type*} (a b : ι → ℝ) (p : MvPolynomial (ι ⊕ ι) ℝ) (t h : ℝ) :
    ((poly2D a b p).map (Polynomial.evalRingHom t)).eval h =
      MvPolynomial.eval (Sum.elim (fun i => a i + t * b i) (fun i => a i + (t + h) * b i)) p := by
  unfold poly2D
  let ev : Polynomial (Polynomial ℝ) →+* ℝ :=
    (Polynomial.evalRingHom h).comp (Polynomial.mapRingHom (Polynomial.evalRingHom t))
  change ev (MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C) _ p) = _
  rw [← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom]
  have hC : ev.comp (Polynomial.C.comp Polynomial.C) = RingHom.id ℝ := by
    ext r
    change ((Polynomial.C (Polynomial.C r)).map (Polynomial.evalRingHom t)).eval h = r
    simp
  have hv : (fun e : ι ⊕ ι => ev (Sum.elim
      (fun i => Polynomial.C (Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i)))
      (fun i => Polynomial.C (Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i)) +
                Polynomial.X * Polynomial.C (Polynomial.C (b i))) e)) =
      Sum.elim (fun i => a i + t * b i) (fun i => a i + (t + h) * b i) := by
    funext e
    cases e with
    | inl i =>
      change ((Polynomial.C (Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i))).map
        (Polynomial.evalRingHom t)).eval h = a i + t * b i
      simp; ring
    | inr i =>
      change ((Polynomial.C (Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i)) +
        Polynomial.X * Polynomial.C (Polynomial.C (b i))).map
        (Polynomial.evalRingHom t)).eval h = a i + (t + h) * b i
      simp; ring
  rw [hC, hv]; rfl

lemma poly_exists_low_coeff {Q : Polynomial (Polynomial ℝ)} (hQ : Q ≠ 0) :
    ∃ k : ℕ, Q.coeff k ≠ 0 ∧ ∀ j < k, Q.coeff j = 0 := by
  have hex : ∃ k : ℕ, Q.coeff k ≠ 0 := by
    by_contra h; push_neg at h
    exact hQ (Polynomial.ext fun k => by simpa using h k)
  exact ⟨Nat.find hex, Nat.find_spec hex, fun j hj => by
    by_contra hne; exact Nat.find_min hex hj hne⟩

lemma poly_small_pos_sign (Q : Polynomial (Polynomial ℝ)) {k : ℕ}
    (hmin : ∀ j < k, Q.coeff j = 0) {t : ℝ} (hc_ne : (Q.coeff k).eval t ≠ 0) :
    ∃ ε > 0, ∀ h ∈ Set.Ioo (0 : ℝ) ε,
      0 < (Q.map (Polynomial.evalRingHom t)).eval h ↔ 0 < (Q.coeff k).eval t := by
  let q : Polynomial ℝ := Q.map (Polynomial.evalRingHom t)
  let M := max (q.natDegree + 1) (k + 1)
  have hq_eval : ∀ h : ℝ, q.eval h = ∑ j ∈ Finset.range M, q.coeff j * h ^ j := fun h =>
    q.eval_eq_sum_range' (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)) h
  have hq_coeff : ∀ j, q.coeff j = (Q.coeff j).eval t := fun j => by simp [q, Polynomial.coeff_map]
  have hq_low : ∀ j < k, q.coeff j = 0 := fun j hj => by rw [hq_coeff, hmin j hj, Polynomial.eval_zero]
  have hq_factor : ∀ h : ℝ, q.eval h =
      h ^ k * (q.coeff k + ∑ m ∈ Finset.range (M - (k + 1)), q.coeff (k + 1 + m) * h ^ (m + 1)) := by
    intro h
    rw [hq_eval h]
    have hM_eq : M = (k + 1) + (M - (k + 1)) := by omega
    conv_lhs => rw [hM_eq, Finset.sum_range_add]
    have hfirst : ∑ j ∈ Finset.range (k + 1), q.coeff j * h ^ j = q.coeff k * h ^ k := by
      rw [Finset.sum_range_succ]
      have h0 : ∑ j ∈ Finset.range k, q.coeff j * h ^ j = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [hq_low j (Finset.mem_range.1 hj), zero_mul]
      rw [h0, zero_add]
    rw [hfirst, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [show k + 1 + m = k + (m + 1) by omega, pow_add]; ring
  let B : ℝ := ∑ m ∈ Finset.range (M - (k + 1)), |q.coeff (k + 1 + m)|
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hc_pos : 0 < |q.coeff k| := abs_pos.2 (by rw [hq_coeff]; exact hc_ne)
  let ε := min (1 : ℝ) (|q.coeff k| / (2 * (B + 1)))
  have hε : 0 < ε := lt_min one_pos (div_pos hc_pos (by linarith))
  refine ⟨ε, hε, fun h ⟨hh0, hhε⟩ => ?_⟩
  have hh1 : h ≤ 1 := le_trans hhε.le (min_le_left _ _)
  have hrem_bd : |∑ m ∈ Finset.range (M - (k + 1)), q.coeff (k + 1 + m) * h ^ (m + 1)| ≤ B * h := by
    calc |∑ m ∈ Finset.range (M - (k + 1)), q.coeff (k + 1 + m) * h ^ (m + 1)|
        ≤ ∑ m ∈ Finset.range (M - (k + 1)), |q.coeff (k + 1 + m) * h ^ (m + 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.range (M - (k + 1)), |q.coeff (k + 1 + m)| * h := Finset.sum_le_sum fun m _ => by
          rw [abs_mul, abs_of_nonneg (pow_nonneg hh0.le _), pow_succ']
          have hpow1 : h ^ m ≤ 1 := pow_le_one₀ hh0.le hh1
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hh0.le hpow1) (abs_nonneg _)
      _ = B * h := by rw [← Finset.sum_mul]
  have hBh_lt : B * h < |q.coeff k| := by
    have hh_lt : h < |q.coeff k| / (2 * (B + 1)) := lt_of_lt_of_le hhε (min_le_right _ _)
    have h1 : B * h ≤ (B + 1) * h := by nlinarith
    have h2 : (B + 1) * h < |q.coeff k| / 2 := by
      have hmul := (lt_div_iff₀ (show (0 : ℝ) < 2 * (B + 1) by linarith)).1 hh_lt
      nlinarith
    linarith
  set rem := ∑ m ∈ Finset.range (M - (k + 1)), q.coeff (k + 1 + m) * h ^ (m + 1)
  have hrem_lt : |rem| < |(Q.coeff k).eval t| := by
    rw [← hq_coeff k]; exact lt_of_le_of_lt hrem_bd hBh_lt
  rw [hq_factor h, mul_pos_iff_of_pos_left (pow_pos hh0 k), hq_coeff k]
  have hrem_lo : -|(Q.coeff k).eval t| < rem := (abs_lt.1 hrem_lt).1
  have hrem_hi : rem < |(Q.coeff k).eval t| := (abs_lt.1 hrem_lt).2
  constructor <;> intro hpos
  · by_contra hle; push_neg at hle
    have hneg : (Q.coeff k).eval t < 0 := lt_of_le_of_ne hle hc_ne
    rw [abs_of_neg hneg] at hrem_hi; linarith
  · rw [abs_of_pos hpos] at hrem_lo; linarith

theorem not_isSemialgebraic_rel_of_affine_slice {ι : Type*} {E : Set ((ι ⊕ ι) → ℝ)}
    (a b : ι → ℝ) {S : Set ℝ}
    (hS_sub : S ⊆ Set.Ioo (0 : ℝ) 1)
    (hS_inf : S.Infinite)
    (hS_vol : volume S = 0)
    (hS_rigid : ∀ t ∈ S, ∀ h > 0, t + h < 1 →
      Sum.elim (fun i => a i + t * b i) (fun i => a i + (t + h) * b i) ∉ E)
    (hS_open : ∀ t ∈ Set.Ioo (0 : ℝ) 1 \ S, ∃ ε > 0, ∀ h ∈ Set.Ioo (0 : ℝ) ε,
      Sum.elim (fun i => a i + t * b i) (fun i => a i + (t + h) * b i) ∈ E) :
    ¬ IsSemialgebraic E := by
  intro hE
  obtain ⟨A, hA⟩ := hE.exists_finset_determined
  let kOf : MvPolynomial (ι ⊕ ι) ℝ → ℕ := fun p =>
    if h : poly2D a b p = 0 then 0 else Classical.choose (poly_exists_low_coeff h)
  let cOf : MvPolynomial (ι ⊕ ι) ℝ → Polynomial ℝ := fun p => (poly2D a b p).coeff (kOf p)
  have hcOf_spec : ∀ p, poly2D a b p ≠ 0 →
      cOf p ≠ 0 ∧ ∀ j < kOf p, (poly2D a b p).coeff j = 0 := fun p hp => by
    dsimp only [cOf, kOf]; rw [dif_neg hp]
    exact Classical.choose_spec (poly_exists_low_coeff hp)
  let F : Set ℝ := ⋃ p ∈ A, if poly2D a b p = 0 then ∅ else { t : ℝ | (cOf p).eval t = 0 }
  have hF_fin : F.Finite := by
    refine A.finite_toSet.biUnion fun p _ => ?_
    by_cases hp : poly2D a b p = 0
    · simp [hp]
    · rw [if_neg hp]
      have hne := (hcOf_spec p hp).1
      have hsub : { t : ℝ | (cOf p).eval t = 0 } ⊆ ((cOf p).roots.toFinset : Set ℝ) := fun t ht => by
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne]; exact ht
      exact ((cOf p).roots.toFinset.finite_toSet).subset hsub
  obtain ⟨tStar, htStarS, htStarF⟩ := (hS_inf.diff hF_fin).nonempty
  have hopen : IsOpen (Set.Ioo (0 : ℝ) 1 ∩ Fᶜ) := isOpen_Ioo.inter hF_fin.isClosed.isOpen_compl
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen tStar ⟨hS_sub htStarS, htStarF⟩
  have hex_t0 : (Set.Ioo (tStar - δ) (tStar + δ) \ S).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at hempty
    have hpos : (0 : ENNReal) < volume (Set.Ioo (tStar - δ) (tStar + δ)) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.2 (by linarith)
    have hle : volume (Set.Ioo (tStar - δ) (tStar + δ)) ≤ volume S := measure_mono hempty
    rw [hS_vol] at hle
    exact not_lt_of_ge hle hpos
  obtain ⟨t0, ht0_ball, ht0_notS⟩ := hex_t0
  have ht0_mem : t0 ∈ Set.Ioo (0 : ℝ) 1 ∩ Fᶜ := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht0_ball.1], by linarith [ht0_ball.2]⟩)
  have hstab : ∀ t, t ∉ F → ∃ ε > 0, ∀ h ∈ Set.Ioo (0 : ℝ) ε, ∀ p ∈ A,
      0 < MvPolynomial.eval (Sum.elim (fun i => a i + t * b i) (fun i => a i + (t + h) * b i)) p ↔
        (poly2D a b p ≠ 0 ∧ 0 < (cOf p).eval t) := by
    intro t htF
    have hex_p : ∀ p ∈ A, ∃ ε > 0, ∀ h ∈ Set.Ioo (0 : ℝ) ε,
        0 < MvPolynomial.eval (Sum.elim (fun i => a i + t * b i) (fun i => a i + (t + h) * b i)) p ↔
          (poly2D a b p ≠ 0 ∧ 0 < (cOf p).eval t) := by
      intro p hp
      by_cases h0 : poly2D a b p = 0
      · refine ⟨1, one_pos, fun h _ => ?_⟩
        rw [← poly2D_eval, h0]; simp
      · have hne_t : (cOf p).eval t ≠ 0 := fun hev => htF (Set.mem_biUnion hp (by rw [if_neg h0]; exact hev))
        obtain ⟨ε, hε, hsign⟩ := poly_small_pos_sign (poly2D a b p) (hcOf_spec p h0).2 hne_t
        refine ⟨ε, hε, fun h hh => ?_⟩
        rw [← poly2D_eval, hsign h hh]
        exact ⟨fun hpos => ⟨h0, hpos⟩, fun h => h.2⟩
    choose εp hεp_pos hεp_sign using hex_p
    let εmin : ℝ := Finset.fold min (1 : ℝ) (fun x : { p // p ∈ A } => εp x.1 x.2) A.attach
    have hεmin_pos : 0 < εmin := by
      have hfold : ∀ (s : Finset { p // p ∈ A }),
          0 < Finset.fold min (1 : ℝ) (fun x : { p // p ∈ A } => εp x.1 x.2) s := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.fold_insert ha]; exact lt_min (hεp_pos a.1 a.2) ih
      exact hfold A.attach
    have hεmin_le : ∀ p (hp : p ∈ A), εmin ≤ εp p hp := by
      intro p hp
      have hfold : ∀ (s : Finset { q // q ∈ A }) (x : { q // q ∈ A }), x ∈ s →
          Finset.fold min (1 : ℝ) (fun y : { q // q ∈ A } => εp y.1 y.2) s ≤ εp x.1 x.2 := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro x hx; exact absurd hx (Finset.notMem_empty _)
        | insert a s ha ih =>
          intro x hx
          rw [Finset.fold_insert ha]
          rcases Finset.mem_insert.1 hx with rfl | hxs
          · exact min_le_left _ _
          · exact le_trans (min_le_right _ _) (ih x hxs)
      exact hfold A.attach ⟨p, hp⟩ (Finset.mem_attach _ _)
    refine ⟨εmin, hεmin_pos, fun h ⟨hh0, hhε⟩ p hp =>
      hεp_sign p hp h ⟨hh0, lt_of_lt_of_le hhε (hεmin_le p hp)⟩⟩
  obtain ⟨ε1, hε1, hstab1⟩ := hstab tStar htStarF
  obtain ⟨ε2, hε2, hstab2⟩ := hstab t0 ht0_mem.2
  obtain ⟨ε0, hε0, hE0⟩ := hS_open t0 ⟨ht0_mem.1, ht0_notS⟩
  let h1 := min (ε1 / 2) ((1 - tStar) / 2)
  have hh1_pos : 0 < h1 := lt_min (by linarith) (by linarith [(hS_sub htStarS).2])
  have hh1_ε1 : h1 < ε1 := by linarith [min_le_left (ε1 / 2) ((1 - tStar) / 2)]
  have hh1_lt1 : tStar + h1 < 1 := by linarith [min_le_right (ε1 / 2) ((1 - tStar) / 2)]
  let h2 := min (ε0 / 2) (ε2 / 2)
  have hh2_pos : 0 < h2 := lt_min (by linarith) (by linarith)
  have hh2_ε0 : h2 < ε0 := by linarith [min_le_left (ε0 / 2) (ε2 / 2)]
  have hh2_ε2 : h2 < ε2 := by linarith [min_le_right (ε0 / 2) (ε2 / 2)]
  have hsame : ∀ p ∈ A,
      0 < MvPolynomial.eval (Sum.elim (fun i => a i + tStar * b i) (fun i => a i + (tStar + h1) * b i)) p ↔
      0 < MvPolynomial.eval (Sum.elim (fun i => a i + t0 * b i) (fun i => a i + (t0 + h2) * b i)) p := by
    intro p hp
    rw [hstab1 h1 ⟨hh1_pos, hh1_ε1⟩ p hp, hstab2 h2 ⟨hh2_pos, hh2_ε2⟩ p hp]
    refine and_congr_right fun hnz => ?_
    refine poly_sign_const_of_no_roots (cOf p) fun u hu => ?_
    have hu_ball : u ∈ Set.Ioo (tStar - δ) (tStar + δ) :=
      ⟨lt_of_lt_of_le (lt_min (by linarith) ht0_ball.1) hu.1,
       lt_of_le_of_lt hu.2 (max_lt (by linarith) ht0_ball.2)⟩
    have hu_notF : u ∉ F := (hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hu_ball.1], by linarith [hu_ball.2]⟩)).2
    intro hev0
    exact hu_notF (Set.mem_biUnion hp (by rw [if_neg hnz]; exact hev0))
  have hmem2 : Sum.elim (fun i => a i + t0 * b i) (fun i => a i + (t0 + h2) * b i) ∈ E :=
    hE0 h2 ⟨hh2_pos, hh2_ε0⟩
  have hmem1 : Sum.elim (fun i => a i + tStar * b i) (fun i => a i + (tStar + h1) * b i) ∈ E :=
    (hA _ _ hsame).2 hmem2
  exact hS_rigid tStar htStarS h1 hh1_pos hh1_lt1 hmem1

lemma not_eq_finite_union_intervals {S : Set ℝ}
    (hinf : S.Infinite) (hvol : volume S = 0) :
    ¬ ∃ (I : Finset (ℝ × ℝ)), S = ⋃ p ∈ I, Set.Icc p.1 p.2 := by
  rintro ⟨I, hI⟩
  have hsub : S ⊆ (I.image Prod.fst : Set ℝ) := by
    intro x hx
    rw [hI] at hx
    rcases Set.mem_iUnion₂.1 hx with ⟨⟨u, v⟩, huv, hx_u, hx_v⟩
    have huv_eq : u = v := by
      by_contra hne
      have hlt : u < v := lt_of_le_of_ne (le_trans hx_u hx_v) hne
      have hpos : (0 : ENNReal) < volume (Set.Icc u v) := by
        rw [Real.volume_Icc]; exact ENNReal.ofReal_pos.2 (sub_pos.2 hlt)
      have hle : volume (Set.Icc u v) ≤ volume S := by
        refine measure_mono fun y hy => ?_
        rw [hI]; exact Set.mem_iUnion₂.2 ⟨(u, v), huv, hy⟩
      rw [hvol] at hle
      exact not_lt_of_ge hle hpos
    subst huv_eq
    have hx_eq : x = u := le_antisymm hx_v hx_u
    subst hx_eq
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨(x, x), huv, rfl⟩)
  exact hinf ((I.image Prod.fst).finite_toSet.subset hsub)

theorem theorem5_part3_non_semialgebraic (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (∃ (L : ℕ) (hL : 1 ≤ L),
      let M := tdsMDP hL γ hγ0 hγ1
      ¬ IsSemialgebraic { p : (Edge (Bool ⊕ Fin L) Bool ⊕ Edge (Bool ⊕ Fin L) Bool) → ℝ |
          M.OrdEquiv (p ∘ Sum.inl) (p ∘ Sum.inr) } ∧
      ¬ IsSemialgebraic { R : Reward (Bool ⊕ Fin L) Bool | M.CardinallyRigid R } ∧
      (¬ ∃ I : Finset (ℝ × ℝ), cantorSet (γ ^ L) ∩ Set.Ioo (0 : ℝ) 1 = ⋃ p ∈ I, Set.Icc p.1 p.2)) ∧
    (∃ (L : ℕ) (hL : 1 ≤ L),
      let G := fractalSCCMDP hL γ hγ0 hγ1
      G.IsSCC Set.univ ∧
      ¬ IsSemialgebraic { p : (Edge (Fin L) (Fin 3) ⊕ Edge (Fin L) (Fin 3)) → ℝ |
          G.OrdEquiv (p ∘ Sum.inl) (p ∘ Sum.inr) } ∧
      ¬ IsSemialgebraic { R : Reward (Fin L) (Fin 3) | G.CardinallyRigid R } ∧
      (¬ ∃ I : Finset (ℝ × ℝ), QBeta (γ ^ L) = ⋃ p ∈ I, Set.Icc p.1 p.2)) := by
  constructor
  · obtain ⟨L, hL, hβhalf⟩ := exists_pow_lt_of_pos hγ0 hγ1 (by norm_num : (0 : ℝ) < 1 / 2)
    have h51 := theorem5_part1_tds_reduction hL γ hγ0 hγ1 hβhalf
    let M := tdsMDP hL γ hγ0 hγ1
    let a : Reward (Bool ⊕ Fin L) Bool := tdsReward γ 0
    let b : Reward (Bool ⊕ Fin L) Bool := fun e =>
      match e with
      | (Sum.inl false, true, _) => γ
      | _ => 0
    have haff : ∀ t : ℝ, (fun e => a e + t * b e) = tdsReward (L := L) γ t := by
      intro t; funext ⟨s, act, s'⟩
      cases s with
      | inl u => cases u <;> cases act <;> (simp [a, b, tdsReward]; try ring)
      | inr i => cases act <;> simp [a, b, tdsReward]
    have hS_vol : volume (cantorSet (γ ^ L) ∩ Set.Ioo (0 : ℝ) 1) = 0 :=
      le_antisymm (le_trans (measure_mono Set.inter_subset_left) (by rw [h51.2.2.1])) (zero_le _)
    have hS_inf := cantorSet_inter_Ioo_infinite (pow_pos hγ0 L) (by linarith)
    refine ⟨L, hL, ?_, ?_, not_eq_finite_union_intervals hS_inf hS_vol⟩
    · refine not_isSemialgebraic_rel_of_affine_slice a b Set.inter_subset_right hS_inf hS_vol ?_ ?_
      · intro t ht h hh0 hlt1 hmem
        change M.OrdEquiv ((Sum.elim (fun e => a e + t * b e) (fun e => a e + (t + h) * b e)) ∘ Sum.inl)
          ((Sum.elim (fun e => a e + t * b e) (fun e => a e + (t + h) * b e)) ∘ Sum.inr) at hmem
        simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, haff] at hmem
        rcases (h51.2.2.2.2 t (t + h) (by linarith)).1 hmem with heq | hdisj
        · linarith
        · have : t ∈ Set.Icc t (t + h) ∩ cantorSet (γ ^ L) := ⟨⟨le_rfl, by linarith⟩, ht.1⟩
          rw [hdisj] at this; exact this
      · rintro t ⟨ht01, hnotS⟩
        have hnotC : t ∉ cantorSet (γ ^ L) := fun hC => hnotS ⟨hC, ht01⟩
        have hopen : IsOpen (cantorSet (γ ^ L))ᶜ :=
          (isClosed_cantorSet (pow_pos hγ0 L) (by linarith)).isOpen_compl
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen t hnotC
        refine ⟨ε, hε, fun h ⟨hh0, hhε⟩ => ?_⟩
        change M.OrdEquiv ((Sum.elim (fun e => a e + t * b e) (fun e => a e + (t + h) * b e)) ∘ Sum.inl)
          ((Sum.elim (fun e => a e + t * b e) (fun e => a e + (t + h) * b e)) ∘ Sum.inr)
        simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, haff]
        refine (h51.2.2.2.2 t (t + h) (by linarith)).2 (Or.inr ?_)
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_empty_iff_false, iff_false, not_and]
        rintro ⟨hx1, hx2⟩ hxC
        have hd : dist x t < ε := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hx1)]; linarith
        exact hball hd hxC
    · have hslice : { t ∈ Set.Ioo (0 : ℝ) 1 |
          (fun e => a e + t * b e) ∈ { R : Reward (Bool ⊕ Fin L) Bool | M.CardinallyRigid R } } =
          cantorSet (γ ^ L) ∩ Set.Ioo (0 : ℝ) 1 := by
        ext t
        change (t ∈ Set.Ioo (0 : ℝ) 1 ∧ M.CardinallyRigid (fun e => a e + t * b e)) ↔
          t ∈ cantorSet (γ ^ L) ∧ t ∈ Set.Ioo (0 : ℝ) 1
        rw [haff, h51.2.2.2.1, and_comm]
      exact not_isSemialgebraic_of_affine_slice a b (hslice.symm ▸ hS_inf) (hslice.symm ▸ hS_vol)
  · obtain ⟨L, hL, hβ7⟩ := exists_pow_lt_of_pos hγ0 hγ1 (by norm_num : (0 : ℝ) < 1 / 7)
    have h52 := theorem5_part2_strongly_connected_fractal hL γ hγ0 hγ1 hβ7
    let G := fractalSCCMDP hL γ hγ0 hγ1
    let a : Reward (Fin L) (Fin 3) := fractalReward 0
    let b : Reward (Fin L) (Fin 3) := fun e => if e.1.1 = 0 ∧ e.2.1 = 1 then 1 else 0
    have haff : ∀ t : ℝ, (fun e => a e + t * b e) = fractalReward (L := L) t := by
      intro t; funext e
      dsimp only [a, b, fractalReward]
      by_cases h1 : e.1.1 = 0
      · by_cases h2 : e.2.1 = 1 <;> simp [h1, h2]
      · simp [h1]
    refine ⟨L, hL, h52.1, ?_, ?_, not_eq_finite_union_intervals h52.2.2.2.2.1 h52.2.2.2.2.2.1⟩
    · refine not_isSemialgebraic_rel_of_affine_slice a b (fun _ ht => ht.1)
        h52.2.2.2.2.1 h52.2.2.2.2.2.1 ?_ ?_
      · intro t ht h hh0 hlt1 hmem
        change G.OrdEquiv ((Sum.elim (fun e => a e + t * b e) (fun e => a e + (t + h) * b e)) ∘ Sum.inl)
          ((Sum.elim (fun e => a e + t * b e) (fun e => a e + (t + h) * b e)) ∘ Sum.inr) at hmem
        simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, haff] at hmem
        have hrig : G.CardinallyRigid (fractalReward t) := by
          have hm : t ∈ { u ∈ Set.Ioo (0 : ℝ) 1 | G.CardinallyRigid (fractalReward u) } := by
            rw [h52.2.2.1]; exact ht
          exact hm.2
        have horb : fractalReward (L := L) (t + h) ∈ G.CardinalOrbit (fractalReward t) := by
          rw [← hrig]; exact hmem
        have heq := fractalSCCMDP_param_unique hL γ hγ0 hγ1 horb
        linarith
      · rintro t ⟨ht01, hnotQ⟩
        obtain ⟨ε, hε, hnbhd⟩ := h52.2.2.2.2.2.2.1 t ht01 hnotQ
        let δ := min ε (1 - t)
        have hδ : 0 < δ := lt_min hε (sub_pos.2 ht01.2)
        refine ⟨δ, hδ, fun h ⟨hh0, hhδ⟩ => ?_⟩
        change G.OrdEquiv ((Sum.elim (fun e => a e + t * b e) (fun e => a e + (t + h) * b e)) ∘ Sum.inl)
          ((Sum.elim (fun e => a e + t * b e) (fun e => a e + (t + h) * b e)) ∘ Sum.inr)
        simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, haff]
        refine hnbhd (t + h) ⟨by linarith, by linarith [min_le_left ε (1 - t)]⟩
          ⟨by linarith [ht01.1], by linarith [min_le_right ε (1 - t)]⟩
    · have hslice : { t ∈ Set.Ioo (0 : ℝ) 1 |
          (fun e => a e + t * b e) ∈ { R : Reward (Fin L) (Fin 3) | G.CardinallyRigid R } } =
          QBeta (γ ^ L) := by
        rw [← h52.2.2.1]; ext t
        change (t ∈ Set.Ioo (0 : ℝ) 1 ∧ G.CardinallyRigid (fun e => a e + t * b e)) ↔
          t ∈ Set.Ioo (0 : ℝ) 1 ∧ G.CardinallyRigid (fractalReward t)
        rw [haff]
      exact not_isSemialgebraic_of_affine_slice a b
        (hslice.symm ▸ h52.2.2.2.2.1) (hslice.symm ▸ h52.2.2.2.2.2.1)

end FrontierRL.RewardRanking120

end Stage_Thm5

section Stage_Cert

namespace FrontierRL.RewardRanking120.Certificate

open scoped Classical BigOperators Topology
open MeasureTheory

-- Target 1: Lemma 4.1 (GDIFS Fixed Point, γ-Contraction, Uniqueness)
def lemma41Spec : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A] (M : MDPModel S A) (R : Reward S A),
    (∀ s ∈ M.Sfeas, (M.Ks R s).Nonempty ∧ IsCompact (M.Ks R s) ∧
      M.bellmanOp R (M.Ks R) s = M.Ks R s) ∧
    (∀ X Y : S → Set ℝ,
      (∀ s ∈ M.Sfeas, (X s).Nonempty ∧ IsCompact (X s)) →
      (∀ s ∈ M.Sfeas, (Y s).Nonempty ∧ IsCompact (Y s)) →
      M.supHausdorffDist (M.bellmanOp R X) (M.bellmanOp R Y) ≤
        M.γ * M.supHausdorffDist X Y) ∧
    (∀ X : S → Set ℝ,
      (∀ s ∈ M.Sfeas, (X s).Nonempty ∧ IsCompact (X s)) →
      (∀ s ∈ M.Sfeas, M.bellmanOp R X s = X s) →
      ∀ s ∈ M.Sfeas, X s = M.Ks R s)

theorem checkedLemma41 : lemma41Spec :=
  fun M R => M.lemma41_gdifs_fixedPoint R

-- Target 2: Theorem 1 (Global GDIFS Bellman-Conjugacy Characterization)
def theorem1Spec : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A] (M : MDPModel S A) (R R' : Reward S A),
    (M.OrdEquiv R R' ↔ ∃ (f : ℝ → ℝ) (fs : S → ℝ → ℝ), M.IsBellmanConjugacy R R' f fs) ∧
    (∀ (f : ℝ → ℝ) (fs : S → ℝ → ℝ), M.IsBellmanConjugacy R R' f fs →
      (∀ s ∈ M.Sfeas, ∀ η ∈ M.XiFrom s, fs s (M.ret R η) = M.ret R' η) ∧
      (∀ ξ ∈ M.Xi, f (M.ret R ξ) = M.ret R' ξ) ∧
      (∀ (f₂ : ℝ → ℝ) (fs₂ : S → ℝ → ℝ), M.IsBellmanConjugacy R R' f₂ fs₂ →
        (∀ x ∈ M.K R, f₂ x = f x) ∧ ∀ s ∈ M.Sfeas, ∀ x ∈ M.Ks R s, fs₂ s x = fs s x) ∧
      (∀ s ∈ M.Sfeas, StrictMonoOn (fs s) (M.Ks R s) ∧
        ∃ h : (M.Ks R s) ≃ₜ (M.Ks R' s), ∀ x : M.Ks R s, (h x : ℝ) = fs s x) ∧
      (∃ h : (M.K R) ≃ₜ (M.K R'), ∀ x : M.K R, (h x : ℝ) = f x)) ∧
    (∀ R'' : Reward S A, (∀ e ∈ M.Efeas, R' e = R'' e) →
      (M.OrdEquiv R R' ↔ M.OrdEquiv R R''))

theorem checkedTheorem1 : theorem1Spec :=
  fun M R R' => M.theorem1_bellman_conjugacy R R'

-- Target 3: Theorem 2 (Conic Geometry, Exact Indifference Subspace V0, Absorbing Terminal Normalization)
def theorem2Spec : Prop :=
  (∀ {S A : Type} [Fintype S] [Fintype A] (M : MDPModel S A) (R : Reward S A),
    (∀ R' : Reward S A,
      M.OrdEquiv R R' ↔ ∀ d ∈ M.DSet, realSign (rInner R' d) = realSign (rInner R d)) ∧
    (∀ {c : ℝ} {R' : Reward S A}, 0 < c → R' ∈ M.EquivClass R → c • R' ∈ M.EquivClass R) ∧
    (∀ {R₁ R₂ : Reward S A}, R₁ ∈ M.EquivClass R → R₂ ∈ M.EquivClass R →
      R₁ + R₂ ∈ M.EquivClass R) ∧
    (M.V0 = M.EquivClass 0 ∧ M.V0 = { ΔR | M.IsPotentialShift ΔR }) ∧
    (M.CardinalOrbit R ⊆ M.EquivClass R)) ∧
  (∀ {S A : Type} [Fintype S] [Fintype A] (M : MDPModel S A)
    {s_bot : S}, s_bot ∈ M.Sfeas →
    (∀ e ∈ M.Efeas, e.1 = s_bot → e.2.2 = s_bot) →
    ∀ {R R' : Reward S A} {c : ℝ} {Φ : S → ℝ},
      (∀ e ∈ M.Efeas, e.1 = s_bot → R e = 0) →
      (∀ e ∈ M.Efeas, e.1 = s_bot → R' e = 0) →
      (∀ e ∈ M.Efeas, R' e = c * R e + M.γ * Φ e.2.2 - Φ e.1) →
      Φ s_bot = 0)

theorem checkedTheorem2 : theorem2Spec :=
  ⟨fun M R => M.theorem2_conic_geometry R,
   by intro _ _ _ _ M _ hs_bot habs _ _ _ _ hR0 hR'0 hpot
      exact M.potential_zero_at_absorbing_terminal hs_bot habs hR0 hR'0 hpot⟩

-- Target 4: Lemma 6.1 (Cycle-Covering & Two-Cycle Interval Criteria)
def lemma61Spec : Prop :=
  (∀ {S A : Type} [Fintype S] [Fintype A] (M : MDPModel S A) (R : Reward S A)
    {C : Set S}, M.IsSCC C → ∀ {u : S}, u ∈ C →
    ∀ {ι : Type} [Fintype ι] [Nonempty ι] (cyc : ι → List (Edge S A)),
      (∀ i, IsPathIn (M.EdgeIn C) u u (cyc i)) →
      (∀ i, 1 ≤ (cyc i).length) →
      ∀ (a b : ℝ), a < b →
        (Set.Icc a b ⊆ ⋃ i : ι, M.pathMap R (cyc i) '' Set.Icc a b) →
        Set.Icc a b ⊆ M.KC R C u ∧ M.IsIntervalSCC R C) ∧
  (∀ {S A : Type} [Fintype S] [Fintype A] (M : MDPModel S A) (R : Reward S A)
    {C : Set S}, M.IsSCC C → ∀ {u : S}, u ∈ C →
    ∀ (C₁ C₂ : List (Edge S A)),
      IsPathIn (M.EdgeIn C) u u C₁ → IsPathIn (M.EdgeIn C) u u C₂ →
      1 ≤ C₁.length → 1 ≤ C₂.length →
      M.pathRet R C₁ / (1 - M.γ ^ C₁.length) ≠ M.pathRet R C₂ / (1 - M.γ ^ C₂.length) →
      1 ≤ M.γ ^ C₁.length + M.γ ^ C₂.length →
      M.IsIntervalSCC R C)

theorem checkedLemma61 : lemma61Spec :=
  ⟨by intro _ _ _ _ M R _ hC _ hu _ _ _ cyc hcyc hlen a b hab hcov
      exact M.lemma61_cycle_covering R hC hu cyc hcyc hlen a b hab hcov,
   by intro _ _ _ _ M R _ hC _ hu C₁ C₂ hC₁ hC₂ hL₁ hL₂ hne hsum
      exact M.lemma61_two_cycles R hC hu C₁ C₂ hC₁ hC₂ hL₁ hL₂ hne hsum⟩

-- Target 5: Theorem 3 (Downstream Interval Rigidity & Uniqueness)
def theorem3Spec : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A] (M : MDPModel S A)
    {R R' : Reward S A} {C : Set S},
    M.IsIntervalSCC R C → M.OrdEquiv R R' →
    ∃ (c : ℝ) (Φ : S → ℝ), 0 < c ∧
      (∀ s ∈ M.ReachFrom C, ∀ η ∈ M.XiFrom s, M.ret R' η = c * M.ret R η - Φ s) ∧
      (∀ e ∈ M.Efeas, e.1 ∈ M.ReachFrom C →
        R' e = c * R e + M.γ * Φ e.2.2 - Φ e.1) ∧
      (∀ (c' : ℝ) (Φ' : S → ℝ),
        (∀ e ∈ M.Efeas, e.1 ∈ M.ReachFrom C → R' e = c' * R e + M.γ * Φ' e.2.2 - Φ' e.1) →
        c' = c ∧ ∀ s ∈ M.ReachFrom C, Φ' s = Φ s)

theorem checkedTheorem3 : theorem3Spec := by
  intro _ _ _ _ M _ _ _ hInt hord
  exact M.theorem3_downstream_interval_rigidity hInt hord

-- Target 6: Corollary 3.1 (Single Interval-SCC Exact Gap Margins, Overlap Connectivity, Counterexample 1)
def corollary31Spec : Prop :=
  (∀ {S A : Type} [Fintype S] [Fintype A] (M : MDPModel S A)
    {R R' : Reward S A} {C : Set S},
    M.IsIntervalSCC R C → M.Sfeas ⊆ M.ReachFrom C →
    (M.OrdEquiv R R' ↔
      ∃ (c : ℝ) (Φ : S → ℝ), 0 < c ∧
        (∀ e ∈ M.Efeas, R' e = c * R e + M.γ * Φ e.2.2 - Φ e.1) ∧
        ∀ s1 ∈ M.S0, ∀ s2 ∈ M.S0,
          ((M.Ks R s1 ∩ M.Ks R s2).Nonempty → Φ s1 = Φ s2) ∧
          (M.Ks R s1 ∩ M.Ks R s2 = ∅ →
            M.gapLower R s1 s2 < (((Φ s2 - Φ s1) / c : ℝ) : EReal) ∧
            (((Φ s2 - Φ s1) / c : ℝ) : EReal) < M.gapUpper R s1 s2))) ∧
  (∀ {S A : Type} [Fintype S] [Fintype A] (M : MDPModel S A)
    {R : Reward S A} {C : Set S},
    M.IsIntervalSCC R C → M.Sfeas ⊆ M.ReachFrom C →
    (∀ s1 ∈ M.S0, ∀ s2 ∈ M.S0, Relation.ReflTransGen (M.OverlapRel R) s1 s2) →
    M.CardinallyRigid R) ∧
  (∀ {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1),
    let M := MDPModel.completeGraphMDP Bool Bool γ hγ0 hγ1
    ∃ R R' : Reward Bool Bool, M.OrdEquiv R R' ∧ R' ∉ M.CardinalOrbit R)

theorem checkedCorollary31 : corollary31Spec :=
  ⟨by intro _ _ _ _ M _ _ _ hInt hcov; exact M.corollary31_single_interval_scc hInt hcov,
   by intro _ _ _ _ M _ _ hInt hcov hconn; exact M.corollary31_overlap_connected_rigid hInt hcov hconn,
   fun hγ0 hγ1 => MDPModel.counterexample1_complete_graph_nonconst_potential hγ0 hγ1⟩

-- Target 7: Corollary 3.2 (DAG to Terminal Interval/Const-Return SCCs & Counterexample 2)
def corollary32Spec : Prop :=
  (∀ {S A : Type} [Fintype S] [Fintype A] (M : MDPModel S A) {R R' : Reward S A},
    (∀ s ∈ M.Sfeas, s ∉ M.TermStates →
      ∀ cyc : List (Edge S A), 1 ≤ cyc.length → ¬ IsPathIn M.Efeas s s cyc) →
    (∀ C, M.IsTerminalSCC C → M.IsIntervalSCC R C ∨ M.IsConstReturnSCC R C) →
    M.EntryPaths.Finite ∧
    M.K R = ⋃ p ∈ M.EntryPaths, M.pathMap R p.2 '' M.Ks R (MDPModel.pathEnd p.1 p.2) ∧
    (M.OrdEquiv R R' ↔
      ∃ (cOf Φ : S → ℝ),
        (∀ C, M.IsTerminalSCC C → M.IsIntervalSCC R C →
          ∃ cC > 0, (∀ v ∈ C, cOf v = cC) ∧
            ∀ e ∈ M.EdgeIn C, R' e = cC * R e + M.γ * Φ e.2.2 - Φ e.1) ∧
        (∀ C, M.IsConstReturnSCC R C →
          ∀ v ∈ C, cOf v = 1 ∧ (M.KC R' C v).Subsingleton ∧
            ∀ x ∈ M.KC R C v, ∀ x' ∈ M.KC R' C v, Φ v = x - x') ∧
        (∀ p1 ∈ M.EntryPaths, ∀ p2 ∈ M.EntryPaths,
          let g := fun (p : S × List (Edge S A)) (x : ℝ) =>
            cOf (MDPModel.pathEnd p.1 p.2) * x +
              (M.pathRet R' p.2 - cOf (MDPModel.pathEnd p.1 p.2) * M.pathRet R p.2 -
                M.γ ^ p.2.length * Φ (MDPModel.pathEnd p.1 p.2))
          ∀ x ∈ M.pathMap R p1.2 '' M.Ks R (MDPModel.pathEnd p1.1 p1.2),
          ∀ y ∈ M.pathMap R p2.2 '' M.Ks R (MDPModel.pathEnd p2.1 p2.2),
            x ≤ y ↔ g p1 x ≤ g p2 y))) ∧
  (∃ R R' : Reward (Fin 3) Bool,
    MDPModel.kinkMDP.Ks R 0 = Set.Icc 0 2 ∧
    MDPModel.kinkMDP.OrdEquiv R R' ∧
    R' ∉ MDPModel.kinkMDP.CardinalOrbit R)

theorem checkedCorollary32 : corollary32Spec :=
  ⟨by intro _ _ _ _ M _ _ hacyc hdich; exact M.corollary32_dag_terminal_sccs hacyc hdich,
   MDPModel.counterexample2_touching_interval_kink⟩

-- Target 8: Corollary 3.3 (Exact Three-Way Sharp Thresholds: γ = 1/3 vs γ = 1/2)
def corollary33Spec : Prop :=
  (∀ {S A : Type} [Fintype S] [Fintype A] (M : MDPModel S A),
    Fintype.card S = 1 →
    (1 / 3 ≤ M.γ → ∀ R : Reward S A, M.CardinallyRigid R) ∧
    (M.γ < 1 / 3 → 3 ≤ Fintype.card A → ∃ R : Reward S A, ¬ M.CardinallyRigid R)) ∧
  (∀ {S A : Type} [Fintype S] [Fintype A] (M : MDPModel S A),
    M.S0 = Set.univ → M.E = Set.univ →
    (1 / 3 ≤ M.γ → ∀ R : Reward S A, IsSuccIndep R →
      { R' | M.OrdEquiv R R' ∧ IsSuccIndep R' } =
        { R' | ∃ c > 0, ∃ k : ℝ, ∀ e : Edge S A, R' e = c * R e + k }) ∧
    (M.γ < 1 / 3 → 3 ≤ Fintype.card (S × A) →
      ∃ R : Reward S A, IsSuccIndep R ∧
        ∃ R' : Reward S A, IsSuccIndep R' ∧ M.OrdEquiv R R' ∧
          ¬ ∃ c > 0, ∃ k : ℝ, ∀ e : Edge S A, R' e = c * R e + k)) ∧
  (∀ {S A : Type} [Fintype S] [Fintype A] (M : MDPModel S A),
    M.S0 = Set.univ → M.E = Set.univ → 2 ≤ Fintype.card S →
    ((∀ R : Reward S A, IsSuccIndep R → M.CardinallyRigid R) ↔ 1 / 2 ≤ M.γ))

theorem checkedCorollary33 : corollary33Spec :=
  ⟨fun M hcard => M.corollary33_part1_single_state hcard,
   fun M hS0 hE => M.corollary33_part2_complete_graph_SI hS0 hE,
   fun M hS0 hE hS2 => M.corollary33_part3_complete_graph_full_iff hS0 hE hS2⟩

-- Target 9: Corollary 3.4 / Counterexample 3 (Multi-State SCC γ = 1/2 Sharpness)
def corollary34Spec : Prop :=
  ∀ {γ : ℝ} (hγ0 : 0 < γ) (hγhalf : γ < 1 / 2),
    ∃ (L : ℕ) (hL : 2 ≤ L),
      let M := MDPModel.multiStateSCCMDP L hL γ hγ0 (by linarith)
      let Rw : ℝ → Reward (Fin L) (Fin 3) := fun w e =>
        if e.1.1 = 0 then (if e.2.1 = 1 then 1 else if e.2.1 = 2 then w else 0) else 0
      M.IsSCC Set.univ ∧
      γ / (1 - γ) < 1 - γ ^ L / (1 - γ) ∧
      (1 / 3 ≤ γ → ∀ w, Set.Icc (-(1 / (1 - γ))) (1 / (1 - γ)) ⊆
        { d | ∃ x ∈ M.KC (Rw w) Set.univ ⟨0, by omega⟩,
              ∃ y ∈ M.KC (Rw w) Set.univ ⟨0, by omega⟩, d = x - y }) ∧
      (∀ w ∈ Set.Ioo (γ / (1 - γ)) (1 - γ ^ L / (1 - γ)),
       ∀ w' ∈ Set.Ioo (γ / (1 - γ)) (1 - γ ^ L / (1 - γ)),
         M.OrdEquiv (Rw w) (Rw w') ∧ (w ≠ w' → Rw w' ∉ M.CardinalOrbit (Rw w)))

theorem checkedCorollary34 : corollary34Spec :=
  fun hγ0 hγhalf => MDPModel.corollary34_multistate_scc_sharp hγ0 hγhalf

-- Target 10: Theorem 4 (Lemmas 7.2-7.3, Polyhedral Cone, Finite Xi, 4-Way Equivalence, Example 7.4)
def theorem4Spec : Prop :=
  (∀ {S A : Type} [Fintype S] [Fintype A] (M : MDPModel S A) (R' : Reward S A)
    {s : S}, s ∈ M.Sfeas →
    (∃ lasMax ∈ M.Lassos s, ∀ η ∈ M.XiFrom s, M.ret R' η ≤ M.ret R' lasMax) ∧
    (∃ lasMin ∈ M.Lassos s, ∀ η ∈ M.XiFrom s, M.ret R' lasMin ≤ M.ret R' η)) ∧
  (∀ {S A : Type} [Fintype S] [Fintype A] (M : MDPModel S A), M.γ < 1 / 2 →
    (∀ ξ ∈ M.Xi, ∀ ζ ∈ M.Xi, ∀ hne : ξ ≠ ζ,
      let k := MDPModel.firstDiff ξ ζ hne
      M.γ ^ k * ((1 - 2 * M.γ) / (1 - M.γ)) ≤ M.supNorm (M.occ ξ - M.occ ζ) ∧
      M.supNorm (M.occ ξ - M.occ ζ) ≤ M.γ ^ k * (1 / (1 - M.γ))) ∧
    Set.InjOn M.occ M.Xi) ∧
  (∀ {S A : Type} [Fintype S] [Fintype A] (M : MDPModel S A) {R : Reward S A} {D : ℕ},
    M.HasFiniteLookahead R D →
    (M.FiniteFacets R D).Finite ∧
    M.EquivClass R = { R' | ∀ d ∈ M.FiniteFacets R D, 0 < rInner R' d }) ∧
  (∀ {S A : Type} [Fintype S] [Fintype A] (M : MDPModel S A),
    (M.Xi.Finite ↔
      ∀ C : Set S, M.IsSCC C → (M.EdgeIn C).Nonempty →
        ∀ s ∈ C, { e ∈ M.Efeas | e.1 = s }.Subsingleton) ∧
    (M.Xi.Finite → M.DSet.Finite ∧
      ∀ R : Reward S A,
        M.EquivClass R = { R' | (∀ d ∈ M.DSet, 0 < rInner R d → 0 < rInner R' d) ∧
                                (∀ d ∈ M.DSet, rInner R d = 0 → rInner R' d = 0) })) ∧
  (∀ {S A : Type} [Fintype S] [Fintype A] (M : MDPModel S A), M.γ < 1 / 2 →
    ∀ R : Reward S A,
      let condA : Prop := Set.InjOn (M.ret R) M.Xi
      let condB : Prop := R ∈ interior (M.EquivClass R)
      let condC : Prop := ∃ c : ℝ, 0 < c ∧
        ∀ ξ ∈ M.Xi, ∀ ζ ∈ M.Xi, ∀ hne : ξ ≠ ζ,
          c * M.γ ^ (MDPModel.firstDiff ξ ζ hne) ≤ |M.ret R ξ - M.ret R ζ|
      let condD : Prop := ∃ D : ℕ, M.HasFiniteLookahead R D
      (condA ↔ condB) ∧ (condB ↔ condC) ∧ (condC ↔ condD)) ∧
  (let R : Reward Unit (Fin 3) := fun e =>
     if e.2.1 = 0 then 0 else if e.2.1 = 1 then 1 / 8 else 1
   let R' : ℝ → Reward Unit (Fin 3) := fun t' e =>
     if e.2.1 = 0 then 0 else if e.2.1 = 1 then t' else 1
   (MDPModel.example74MDP.ret R (trajCons ((), 1, ()) (fun _ => ((), 0, ()))) <
    MDPModel.example74MDP.ret R (trajCons ((), 0, ()) (trajCons ((), 2, ()) (fun _ => ((), 0, ()))))) ∧
   MDPModel.example74MDP.HasFiniteLookahead R 1 ∧
   ∀ t' : ℝ, MDPModel.example74MDP.OrdEquiv R (R' t') ↔ 1 / 9 < t' ∧ t' < 2 / 15)

theorem checkedTheorem4 : theorem4Spec :=
  ⟨by intro _ _ _ _ M R' _ hs; exact M.lemma72_lasso_extremum R' hs,
   fun M hγ => M.lemma73_occ_bounds_lt_half hγ,
   by intro _ _ _ _ M _ _ hla; exact M.theorem4_part1_polyhedral_cone hla,
   fun M => M.theorem4_part2_finite_xi,
   fun M hγ R => M.theorem4_part3_equiv_lt_half hγ R,
   MDPModel.example74_nonlex_polyhedral_cone⟩

-- Target 11: Theorem 5 (Universal TDS Reduction, Strongly Connected Fractal Measure-Zero Locus, Non-Semialgebraicity)
def theorem5Spec : Prop :=
  (∀ {L : ℕ} (hL : 1 ≤ L) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1),
    γ ^ L < 1 / 2 →
    let M := tdsMDP hL γ hγ0 hγ1
    let R := tdsReward (L := L) γ
    Fintype.card (Bool ⊕ Fin L) = L + 2 ∧
    (∀ t, IsSuccIndep (R t)) ∧
    volume (cantorSet (γ ^ L)) = 0 ∧
    (∀ t : ℝ, M.CardinallyRigid (R t) ↔ t ∈ cantorSet (γ ^ L)) ∧
    (∀ t₁ t₂ : ℝ, t₁ ≤ t₂ →
      (M.OrdEquiv (R t₁) (R t₂) ↔ t₁ = t₂ ∨ Set.Icc t₁ t₂ ∩ cantorSet (γ ^ L) = ∅))) ∧
  (∀ {L : ℕ} (hL : 1 ≤ L) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1),
    γ ^ L < 1 / 7 →
    let G := fractalSCCMDP hL γ hγ0 hγ1
    let R := fractalReward (L := L)
    let β := γ ^ L
    G.IsSCC Set.univ ∧
    (∀ t, IsSuccIndep (R t)) ∧
    { t ∈ Set.Ioo (0 : ℝ) 1 | G.CardinallyRigid (R t) } = QBeta β ∧
    (∀ k : ℕ, 1 ≤ k → β ^ k ∈ QBeta β) ∧
    (QBeta β).Infinite ∧
    volume (QBeta β) = 0 ∧
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, t ∉ QBeta β →
      ∃ ε > 0, ∀ t' ∈ Set.Ioo (t - ε) (t + ε), t' ∈ Set.Ioo (0 : ℝ) 1 →
        G.OrdEquiv (R t) (R t')) ∧
    IsOpen (Set.Ioo (0 : ℝ) 1 \ QBeta β)) ∧
  (∀ (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1),
    (∃ (L : ℕ) (hL : 1 ≤ L),
      let M := tdsMDP hL γ hγ0 hγ1
      ¬ IsSemialgebraic { p : (Edge (Bool ⊕ Fin L) Bool ⊕ Edge (Bool ⊕ Fin L) Bool) → ℝ |
          M.OrdEquiv (p ∘ Sum.inl) (p ∘ Sum.inr) } ∧
      ¬ IsSemialgebraic { R : Reward (Bool ⊕ Fin L) Bool | M.CardinallyRigid R } ∧
      (¬ ∃ I : Finset (ℝ × ℝ), cantorSet (γ ^ L) ∩ Set.Ioo (0 : ℝ) 1 = ⋃ p ∈ I, Set.Icc p.1 p.2)) ∧
    (∃ (L : ℕ) (hL : 1 ≤ L),
      let G := fractalSCCMDP hL γ hγ0 hγ1
      G.IsSCC Set.univ ∧
      ¬ IsSemialgebraic { p : (Edge (Fin L) (Fin 3) ⊕ Edge (Fin L) (Fin 3)) → ℝ |
          G.OrdEquiv (p ∘ Sum.inl) (p ∘ Sum.inr) } ∧
      ¬ IsSemialgebraic { R : Reward (Fin L) (Fin 3) | G.CardinallyRigid R } ∧
      (¬ ∃ I : Finset (ℝ × ℝ), QBeta (γ ^ L) = ⋃ p ∈ I, Set.Icc p.1 p.2)))

theorem checkedTheorem5 : theorem5Spec :=
  ⟨fun hL γ hγ0 hγ1 hβ => theorem5_part1_tds_reduction hL γ hγ0 hγ1 hβ,
   fun hL γ hγ0 hγ1 hβ => theorem5_part2_strongly_connected_fractal hL γ hγ0 hγ1 hβ,
   fun γ hγ0 hγ1 => theorem5_part3_non_semialgebraic γ hγ0 hγ1⟩

end FrontierRL.RewardRanking120.Certificate

end Stage_Cert

-- Public target comparisons and axiom reports.
example : FrontierRL.RewardRanking120.Certificate.lemma41Spec := FrontierRL.RewardRanking120.Certificate.checkedLemma41
#print axioms FrontierRL.RewardRanking120.Certificate.checkedLemma41
example : FrontierRL.RewardRanking120.Certificate.theorem1Spec := FrontierRL.RewardRanking120.Certificate.checkedTheorem1
#print axioms FrontierRL.RewardRanking120.Certificate.checkedTheorem1
example : FrontierRL.RewardRanking120.Certificate.theorem2Spec := FrontierRL.RewardRanking120.Certificate.checkedTheorem2
#print axioms FrontierRL.RewardRanking120.Certificate.checkedTheorem2
example : FrontierRL.RewardRanking120.Certificate.lemma61Spec := FrontierRL.RewardRanking120.Certificate.checkedLemma61
#print axioms FrontierRL.RewardRanking120.Certificate.checkedLemma61
example : FrontierRL.RewardRanking120.Certificate.theorem3Spec := FrontierRL.RewardRanking120.Certificate.checkedTheorem3
#print axioms FrontierRL.RewardRanking120.Certificate.checkedTheorem3
example : FrontierRL.RewardRanking120.Certificate.corollary31Spec := FrontierRL.RewardRanking120.Certificate.checkedCorollary31
#print axioms FrontierRL.RewardRanking120.Certificate.checkedCorollary31
example : FrontierRL.RewardRanking120.Certificate.corollary32Spec := FrontierRL.RewardRanking120.Certificate.checkedCorollary32
#print axioms FrontierRL.RewardRanking120.Certificate.checkedCorollary32
example : FrontierRL.RewardRanking120.Certificate.corollary33Spec := FrontierRL.RewardRanking120.Certificate.checkedCorollary33
#print axioms FrontierRL.RewardRanking120.Certificate.checkedCorollary33
example : FrontierRL.RewardRanking120.Certificate.corollary34Spec := FrontierRL.RewardRanking120.Certificate.checkedCorollary34
#print axioms FrontierRL.RewardRanking120.Certificate.checkedCorollary34
example : FrontierRL.RewardRanking120.Certificate.theorem4Spec := FrontierRL.RewardRanking120.Certificate.checkedTheorem4
#print axioms FrontierRL.RewardRanking120.Certificate.checkedTheorem4
example : FrontierRL.RewardRanking120.Certificate.theorem5Spec := FrontierRL.RewardRanking120.Certificate.checkedTheorem5
#print axioms FrontierRL.RewardRanking120.Certificate.checkedTheorem5

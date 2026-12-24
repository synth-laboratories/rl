import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace FrontierRL.Imitation495

noncomputable section

-- Section 1: Finite probability distributions, finite MDPs, value functions,
-- recoverability, and deployment policies.

def Psi (N H B : ℕ) (μ : ℝ) : ℝ :=
  min (H : ℝ)
    (min ((H : ℝ) * (B : ℝ) / (N : ℝ))
      (μ * (H : ℝ) * Real.log (B : ℝ) / ((N : ℝ) * Real.log (μ + 1))))

structure FinDist (α : Type*) [Fintype α] where
  prob : α → ℝ
  nonneg : ∀ x, 0 ≤ prob x
  sum_eq_one : ∑ x : α, prob x = 1

namespace FinDist

def point {α : Type*} [Fintype α] [DecidableEq α] (a : α) : FinDist α where
  prob x := if x = a then 1 else 0
  nonneg x := by split_ifs <;> norm_num
  sum_eq_one := by simp

def uniform (α : Type*) [Fintype α] [Nonempty α] : FinDist α where
  prob _ := 1 / (Fintype.card α : ℝ)
  nonneg _ := by positivity
  sum_eq_one := by
    have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [hcard]

def mix {α : Type*} [Fintype α] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (d₁ d₂ : FinDist α) : FinDist α where
  prob x := p * d₁.prob x + (1 - p) * d₂.prob x
  nonneg x := add_nonneg (mul_nonneg hp0 (d₁.nonneg x))
    (mul_nonneg (sub_nonneg.mpr hp1) (d₂.nonneg x))
  sum_eq_one := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      d₁.sum_eq_one, d₂.sum_eq_one]
    ring

lemma prob_le_one {α : Type*} [Fintype α] (d : FinDist α) (x : α) : d.prob x ≤ 1 := by
  rw [← d.sum_eq_one]
  exact Finset.single_le_sum (fun y _ => d.nonneg y) (Finset.mem_univ x)

lemma nonempty {α : Type*} [Fintype α] (d : FinDist α) : Nonempty α := by
  by_contra h
  haveI : IsEmpty α := not_nonempty_iff.mp h
  have h0 := d.sum_eq_one
  simp at h0

lemma sum_point_mul {α : Type*} [Fintype α] [DecidableEq α] (a : α) (f : α → ℝ) :
    ∑ x : α, (point a).prob x * f x = f a := by
  simp [point]

end FinDist

structure FiniteMDP (S A : Type*) [Fintype S] [Fintype A] where
  P0 : FinDist S
  P : S → A → FinDist S
  r : S → A → ℝ
  r_nonneg : ∀ s a, 0 ≤ r s a
  r_le_one : ∀ s a, r s a ≤ 1

-- Expert state-value and action-value functions indexed by remaining steps.
def VExpert {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (πE : S → A) : ℕ → S → ℝ
  | 0, _ => 0
  | k + 1, s => M.r s (πE s) + ∑ s' : S, (M.P s (πE s)).prob s' * VExpert M πE k s'

def QExpert {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (πE : S → A) (k : ℕ) (s : S) (a : A) : ℝ :=
  M.r s a + ∑ s' : S, (M.P s a).prob s' * VExpert M πE k s'

lemma VExpert_succ {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (πE : S → A) (k : ℕ) (s : S) :
    VExpert M πE (k + 1) s = QExpert M πE k s (πE s) := rfl

lemma VExpert_nonneg {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (πE : S → A) : ∀ k s, 0 ≤ VExpert M πE k s
  | 0, _ => le_refl 0
  | k + 1, s =>
    add_nonneg (M.r_nonneg s (πE s))
      (Finset.sum_nonneg fun s' _ => mul_nonneg ((M.P s (πE s)).nonneg s') (VExpert_nonneg M πE k s'))

lemma VExpert_le {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (πE : S → A) : ∀ k s, VExpert M πE k s ≤ (k : ℝ)
  | 0, _ => by simp [VExpert]
  | k + 1, s => by
    rw [VExpert]
    have hsum : ∑ s' : S, (M.P s (πE s)).prob s' * VExpert M πE k s' ≤ (k : ℝ) := by
      calc ∑ s' : S, (M.P s (πE s)).prob s' * VExpert M πE k s'
          ≤ ∑ s' : S, (M.P s (πE s)).prob s' * (k : ℝ) :=
            Finset.sum_le_sum fun s' _ =>
              mul_le_mul_of_nonneg_left (VExpert_le M πE k s') ((M.P s (πE s)).nonneg s')
        _ = (∑ s' : S, (M.P s (πE s)).prob s') * (k : ℝ) := (Finset.sum_mul _ _ _).symm
        _ = (k : ℝ) := by rw [(M.P s (πE s)).sum_eq_one, one_mul]
    push_cast
    linarith [M.r_le_one s (πE s)]

-- One-sided reward recoverability (does not assume V^E >= Q^E).
def Recoverable {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (H : ℕ) (πE : S → A) (μ : ℝ) : Prop :=
  ∀ (h : Fin H) (s : S) (a : A),
    VExpert M πE (H - h.1) s - QExpert M πE (H - h.1 - 1) s a ≤ μ

-- Time-dependent randomized Markov policies and episode-start mixtures.
structure MarkovPolicy (S A : Type*) [Fintype A] (H : ℕ) where
  act : Fin H → S → FinDist A

def MarkovPolicy.ofDet {S A : Type*} [Fintype A] [DecidableEq A]
    (H : ℕ) (π : S → A) : MarkovPolicy S A H where
  act _ s := FinDist.point (π s)

def stateOccAux {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) {H : ℕ} (π : MarkovPolicy S A H) :
    (h : ℕ) → h < H → S → ℝ
  | 0, _ => M.P0.prob
  | h + 1, hh => fun s' =>
      ∑ s : S, ∑ a : A,
        stateOccAux M π h (Nat.lt_of_succ_lt hh) s *
        (π.act ⟨h, Nat.lt_of_succ_lt hh⟩ s).prob a *
        (M.P s a).prob s'

def stateOcc {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) {H : ℕ} (π : MarkovPolicy S A H) (h : Fin H) (s : S) : ℝ :=
  stateOccAux M π h.1 h.2 s

def saOcc {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) {H : ℕ} (π : MarkovPolicy S A H) (h : Fin H) (s : S) (a : A) : ℝ :=
  stateOcc M π h s * (π.act h s).prob a

def JMarkov {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (H : ℕ) (π : MarkovPolicy S A H) : ℝ :=
  ∑ h : Fin H, ∑ s : S, ∑ a : A, saOcc M π h s a * M.r s a

def JDet {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A]
    (M : FiniteMDP S A) (H : ℕ) (π : S → A) : ℝ :=
  JMarkov M H (MarkovPolicy.ofDet H π)

lemma stateOccAux_nonneg {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) {H : ℕ} (π : MarkovPolicy S A H) :
    ∀ (h : ℕ) (hh : h < H) (s : S), 0 ≤ stateOccAux M π h hh s
  | 0, _, s => M.P0.nonneg s
  | h + 1, hh, s' =>
    Finset.sum_nonneg fun s _ =>
      Finset.sum_nonneg fun a _ =>
        mul_nonneg
          (mul_nonneg (stateOccAux_nonneg M π h (Nat.lt_of_succ_lt hh) s)
            ((π.act ⟨h, Nat.lt_of_succ_lt hh⟩ s).nonneg a))
          ((M.P s a).nonneg s')

lemma stateOccAux_sum_eq_one {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) {H : ℕ} (π : MarkovPolicy S A H) :
    ∀ (h : ℕ) (hh : h < H), ∑ s : S, stateOccAux M π h hh s = 1
  | 0, _ => M.P0.sum_eq_one
  | h + 1, hh => by
    have ih := stateOccAux_sum_eq_one M π h (Nat.lt_of_succ_lt hh)
    dsimp only [stateOccAux]
    rw [Finset.sum_comm]
    calc ∑ s : S, ∑ s' : S, ∑ a : A,
            stateOccAux M π h (Nat.lt_of_succ_lt hh) s *
            (π.act ⟨h, Nat.lt_of_succ_lt hh⟩ s).prob a * (M.P s a).prob s'
        = ∑ s : S, ∑ a : A, ∑ s' : S,
            stateOccAux M π h (Nat.lt_of_succ_lt hh) s *
            (π.act ⟨h, Nat.lt_of_succ_lt hh⟩ s).prob a * (M.P s a).prob s' :=
          Finset.sum_congr rfl fun s _ => Finset.sum_comm
      _ = ∑ s : S, ∑ a : A,
            stateOccAux M π h (Nat.lt_of_succ_lt hh) s *
            (π.act ⟨h, Nat.lt_of_succ_lt hh⟩ s).prob a := by
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.mul_sum, (M.P s a).sum_eq_one, mul_one]
      _ = ∑ s : S, stateOccAux M π h (Nat.lt_of_succ_lt hh) s := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← Finset.mul_sum, (π.act ⟨h, Nat.lt_of_succ_lt hh⟩ s).sum_eq_one, mul_one]
      _ = 1 := ih

lemma saOcc_nonneg {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) {H : ℕ} (π : MarkovPolicy S A H) (h : Fin H) (s : S) (a : A) :
    0 ≤ saOcc M π h s a :=
  mul_nonneg (stateOccAux_nonneg M π h.1 h.2 s) ((π.act h s).nonneg a)

lemma JMarkov_nonneg {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (H : ℕ) (π : MarkovPolicy S A H) : 0 ≤ JMarkov M H π :=
  Finset.sum_nonneg fun h _ => Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun a _ =>
    mul_nonneg (saOcc_nonneg M π h s a) (M.r_nonneg s a)

lemma JMarkov_le_H {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (H : ℕ) (π : MarkovPolicy S A H) : JMarkov M H π ≤ (H : ℝ) := by
  calc JMarkov M H π
      ≤ ∑ h : Fin H, ∑ s : S, ∑ a : A, saOcc M π h s a * 1 :=
        Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (M.r_le_one s a) (saOcc_nonneg M π h s a)
    _ = ∑ _h : Fin H, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun h _ => ?_
        calc ∑ s : S, ∑ a : A, saOcc M π h s a * 1
            = ∑ s : S, stateOcc M π h s * ∑ a : A, (π.act h s).prob a := by
              refine Finset.sum_congr rfl fun s _ => ?_
              unfold saOcc
              simp_rw [mul_one]
              rw [← Finset.mul_sum]
          _ = ∑ s : S, stateOcc M π h s := by
              refine Finset.sum_congr rfl fun s _ => by rw [(π.act h s).sum_eq_one, mul_one]
          _ = 1 := stateOccAux_sum_eq_one M π h.1 h.2
    _ = (H : ℝ) := by simp

def stateOccDet {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (π : S → A) : ℕ → S → ℝ
  | 0, s => M.P0.prob s
  | h + 1, s' => ∑ s : S, stateOccDet M π h s * (M.P s (π s)).prob s'

lemma stateOccAux_ofDet_eq {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A]
    (M : FiniteMDP S A) {H : ℕ} (π : S → A) :
    ∀ (h : ℕ) (hh : h < H) (s : S),
      stateOccAux M (MarkovPolicy.ofDet H π) h hh s = stateOccDet M π h s
  | 0, _, _ => rfl
  | h + 1, hh, s' => by
    dsimp only [stateOccAux, stateOccDet]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h1 : ∀ a : A,
        stateOccAux M (MarkovPolicy.ofDet H π) h (Nat.lt_of_succ_lt hh) s *
          ((MarkovPolicy.ofDet H π).act ⟨h, Nat.lt_of_succ_lt hh⟩ s).prob a * (M.P s a).prob s' =
        (FinDist.point (π s)).prob a *
          (stateOccAux M (MarkovPolicy.ofDet H π) h (Nat.lt_of_succ_lt hh) s * (M.P s a).prob s') := by
      intro a; dsimp [MarkovPolicy.ofDet]; ring
    simp_rw [h1]
    rw [FinDist.sum_point_mul (π s), stateOccAux_ofDet_eq M π h (Nat.lt_of_succ_lt hh) s]

lemma JDet_eq_sum_stateOccDet {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A]
    (M : FiniteMDP S A) (H : ℕ) (π : S → A) :
    JDet M H π = ∑ h : Fin H, ∑ s : S, stateOccDet M π h.1 s * M.r s (π s) := by
  unfold JDet JMarkov saOcc stateOcc
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun s _ => ?_
  have h1 : ∀ a : A,
      stateOccAux M (MarkovPolicy.ofDet H π) h.1 h.2 s *
        ((MarkovPolicy.ofDet H π).act h s).prob a * M.r s a =
      (FinDist.point (π s)).prob a *
        (stateOccAux M (MarkovPolicy.ofDet H π) h.1 h.2 s * M.r s a) := by
    intro a; dsimp [MarkovPolicy.ofDet]; ring
  simp_rw [h1]
  rw [FinDist.sum_point_mul (π s), stateOccAux_ofDet_eq M π h.1 h.2 s]

lemma JDet_tail_eq_VExpert {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (H : ℕ) (π : S → A) :
    ∀ (m : ℕ), m ≤ H →
      ∑ s : S, stateOccDet M π (H - m) s * VExpert M π m s =
      ∑ h : Fin H, if H - m ≤ h.1 then
        ∑ s : S, stateOccDet M π h.1 s * M.r s (π s)
      else 0
  | 0, _ => by
    simp only [VExpert, mul_zero, Finset.sum_const_zero, Nat.sub_zero]
    symm
    exact Finset.sum_eq_zero fun h _ => if_neg (not_le.mpr h.2)
  | m + 1, hm => by
    have hlt : H - (m + 1) < H := by omega
    have heq : H - (m + 1) + 1 = H - m := by omega
    have ih := JDet_tail_eq_VExpert M H π m (Nat.le_of_succ_le hm)
    have hsplit : ∑ s : S, stateOccDet M π (H - (m + 1)) s * VExpert M π (m + 1) s =
        (∑ s : S, stateOccDet M π (H - (m + 1)) s * M.r s (π s)) +
        (∑ s' : S, stateOccDet M π (H - m) s' * VExpert M π m s') := by
      simp_rw [VExpert, mul_add, Finset.sum_add_distrib]
      congr 1
      calc ∑ s : S, stateOccDet M π (H - (m + 1)) s *
            ∑ s' : S, (M.P s (π s)).prob s' * VExpert M π m s'
          = ∑ s : S, ∑ s' : S,
              stateOccDet M π (H - (m + 1)) s * (M.P s (π s)).prob s' * VExpert M π m s' := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s' _ => by ring
        _ = ∑ s' : S, ∑ s : S,
              stateOccDet M π (H - (m + 1)) s * (M.P s (π s)).prob s' * VExpert M π m s' :=
            Finset.sum_comm
        _ = ∑ s' : S,
              (∑ s : S, stateOccDet M π (H - (m + 1)) s * (M.P s (π s)).prob s') *
                VExpert M π m s' := by
            refine Finset.sum_congr rfl fun s' _ => (Finset.sum_mul _ _ _).symm
        _ = ∑ s' : S, stateOccDet M π (H - m) s' * VExpert M π m s' := by
            refine Finset.sum_congr rfl fun s' _ => ?_
            rw [← heq, stateOccDet]
    rw [hsplit, ih]
    have hterm : ∀ h : Fin H,
        (if H - (m + 1) ≤ h.1 then
          ∑ s : S, stateOccDet M π h.1 s * M.r s (π s) else 0) =
        (if h = ⟨H - (m + 1), hlt⟩ then
          ∑ s : S, stateOccDet M π h.1 s * M.r s (π s) else 0) +
        (if H - m ≤ h.1 then
          ∑ s : S, stateOccDet M π h.1 s * M.r s (π s) else 0) := by
      intro h
      by_cases h1 : h.1 = H - (m + 1)
      · have he : h = ⟨H - (m + 1), hlt⟩ := Fin.ext h1
        have h2 : H - (m + 1) ≤ h.1 := by omega
        have h3 : ¬ (H - m ≤ h.1) := by omega
        rw [if_pos h2, if_pos he, if_neg h3, add_zero]
      · have he : h ≠ ⟨H - (m + 1), hlt⟩ := fun hc => h1 (congrArg Fin.val hc)
        have hiff : H - (m + 1) ≤ h.1 ↔ H - m ≤ h.1 := by omega
        by_cases h2 : H - m ≤ h.1
        · rw [if_pos (hiff.mpr h2), if_neg he, if_pos h2, zero_add]
        · rw [if_neg (mt hiff.mp h2), if_neg he, if_neg h2, add_zero]
    symm
    calc ∑ h : Fin H, (if H - (m + 1) ≤ h.1 then
            ∑ s : S, stateOccDet M π h.1 s * M.r s (π s) else 0)
        = ∑ h : Fin H, ((if h = ⟨H - (m + 1), hlt⟩ then
            ∑ s : S, stateOccDet M π h.1 s * M.r s (π s) else 0) +
          (if H - m ≤ h.1 then
            ∑ s : S, stateOccDet M π h.1 s * M.r s (π s) else 0)) :=
          Finset.sum_congr rfl fun h _ => hterm h
      _ = (∑ s : S, stateOccDet M π (H - (m + 1)) s * M.r s (π s)) +
          ∑ h : Fin H, (if H - m ≤ h.1 then
            ∑ s : S, stateOccDet M π h.1 s * M.r s (π s) else 0) := by
          rw [Finset.sum_add_distrib]
          simp

lemma JDet_eq_init_VExpert {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A]
    (M : FiniteMDP S A) (H : ℕ) (π : S → A) :
    JDet M H π = ∑ s : S, M.P0.prob s * VExpert M π H s := by
  have h := JDet_tail_eq_VExpert M H π H le_rfl
  simp only [Nat.sub_self, Nat.zero_le, ↓reduceIte] at h
  rw [JDet_eq_sum_stateOccDet, ← h]
  rfl

-- Episode-start mixtures of randomized time-dependent Markov policies.
structure DeployPolicy (S A : Type*) [Fintype A] (H : ℕ) where
  nMix : ℕ
  weights : FinDist (Fin nMix)
  policies : Fin nMix → MarkovPolicy S A H

def JDeploy {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (H : ℕ) (d : DeployPolicy S A H) : ℝ :=
  ∑ m : Fin d.nMix, d.weights.prob m * JMarkov M H (d.policies m)

lemma JDeploy_nonneg {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (H : ℕ) (d : DeployPolicy S A H) : 0 ≤ JDeploy M H d :=
  Finset.sum_nonneg fun m _ => mul_nonneg (d.weights.nonneg m) (JMarkov_nonneg M H (d.policies m))

lemma JDeploy_le_H {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (H : ℕ) (d : DeployPolicy S A H) : JDeploy M H d ≤ (H : ℝ) := by
  calc JDeploy M H d
      ≤ ∑ m : Fin d.nMix, d.weights.prob m * (H : ℝ) :=
        Finset.sum_le_sum fun m _ =>
          mul_le_mul_of_nonneg_left (JMarkov_le_H M H (d.policies m)) (d.weights.nonneg m)
    _ = (∑ m : Fin d.nMix, d.weights.prob m) * (H : ℝ) := (Finset.sum_mul _ _ _).symm
    _ = (H : ℝ) := by rw [d.weights.sum_eq_one, one_mul]

def DeployPolicy.uniformOfDet {S A : Type*} [Fintype A] [DecidableEq A]
    (H N : ℕ) (hN : 0 < N) (ps : Fin N → (S → A)) : DeployPolicy S A H where
  nMix := N
  weights :=
    letI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    FinDist.uniform (Fin N)
  policies t := MarkovPolicy.ofDet H (ps t)

lemma JDeploy_uniformOfDet {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A]
    (M : FiniteMDP S A) (H N : ℕ) (hN : 0 < N) (ps : Fin N → (S → A)) :
    JDeploy M H (DeployPolicy.uniformOfDet H N hN ps) =
      (1 / (N : ℝ)) * ∑ t : Fin N, JDet M H (ps t) := by
  unfold JDeploy DeployPolicy.uniformOfDet JDet FinDist.uniform
  simp [Finset.mul_sum]

-- Section 2: Finite state rollouts and Lemma 1 (Stopping-Time PDL).

def snocFn {α : Type*} {n : ℕ} (f : Fin n → α) (x : α) : Fin (n + 1) → α :=
  Fin.snoc f x

def initFn {α : Type*} {n : ℕ} (f : Fin (n + 1) → α) : Fin n → α :=
  Fin.init f

def snocEquiv (α : Type*) (n : ℕ) : (Fin n → α) × α ≃ (Fin (n + 1) → α) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (Fin.init f, f (Fin.last n))
  left_inv p := by
    ext i
    · simp [Fin.init_snoc]
    · simp [Fin.snoc_last]
  right_inv f := Fin.snoc_init_self f

lemma snocEquiv_castSucc {α : Type*} {n : ℕ} (p : (Fin n → α) × α) (i : Fin n) :
    snocEquiv α n p i.castSucc = p.1 i := by
  simp [snocEquiv]

lemma snocEquiv_last {α : Type*} {n : ℕ} (p : (Fin n → α) × α) :
    snocEquiv α n p (Fin.last n) = p.2 := by
  simp [snocEquiv]

def stateRolloutProb {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (π : S → A) : ∀ {H : ℕ}, (Fin H → S) → ℝ
  | 0, _ => 1
  | H + 1, τ =>
      M.P0.prob (τ 0) *
        ∏ h : Fin H, (M.P (τ h.castSucc) (π (τ h.castSucc))).prob (τ h.succ)

lemma stateRolloutProb_nonneg {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (π : S → A) : ∀ {H : ℕ} (τ : Fin H → S), 0 ≤ stateRolloutProb M π τ
  | 0, _ => by simp [stateRolloutProb]
  | _ + 1, τ =>
    mul_nonneg (M.P0.nonneg (τ 0))
      (Finset.prod_nonneg fun h _ => (M.P (τ h.castSucc) (π (τ h.castSucc))).nonneg (τ h.succ))

lemma stateRolloutProb_snoc_zero {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (π : S → A) (p : (Fin 0 → S) × S) :
    stateRolloutProb M π (snocEquiv S 0 p) = M.P0.prob p.2 := by
  have h0 : snocEquiv S 0 p 0 = p.2 := by
    simpa [Fin.last] using snocEquiv_last p
  simp [stateRolloutProb, h0]

lemma stateRolloutProb_snoc_succ {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (π : S → A) {H : ℕ} (p : (Fin (H + 1) → S) × S) :
    stateRolloutProb M π (snocEquiv S (H + 1) p) =
      stateRolloutProb M π p.1 *
        (M.P (p.1 (Fin.last H)) (π (p.1 (Fin.last H)))).prob p.2 := by
  simp only [stateRolloutProb]
  rw [Fin.prod_univ_castSucc]
  have h0 : snocEquiv S (H + 1) p 0 = p.1 0 := by
    simpa using snocEquiv_castSucc p 0
  have hlast1 : snocEquiv S (H + 1) p (Fin.last H).castSucc = p.1 (Fin.last H) :=
    snocEquiv_castSucc p (Fin.last H)
  have hlast2 : snocEquiv S (H + 1) p (Fin.last H).succ = p.2 := by
    simpa [Fin.succ_last] using snocEquiv_last p
  have hprod : ∏ i : Fin H,
        (M.P (snocEquiv S (H + 1) p i.castSucc.castSucc)
          (π (snocEquiv S (H + 1) p i.castSucc.castSucc))).prob
          (snocEquiv S (H + 1) p i.castSucc.succ) =
      ∏ i : Fin H, (M.P (p.1 i.castSucc) (π (p.1 i.castSucc))).prob (p.1 i.succ) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    have h1 : snocEquiv S (H + 1) p i.castSucc.castSucc = p.1 i.castSucc :=
      snocEquiv_castSucc p i.castSucc
    have h2 : snocEquiv S (H + 1) p i.castSucc.succ = p.1 i.succ := by
      have : i.castSucc.succ = i.succ.castSucc := rfl
      rw [this]
      exact snocEquiv_castSucc p i.succ
    rw [h1, h2]
  rw [h0, hlast1, hlast2, hprod]
  ring

lemma stateRolloutProb_sum_peel {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (π : S → A) {H : ℕ} (f : (Fin (H + 1) → S) → ℝ) :
    ∑ τ : Fin (H + 2) → S, stateRolloutProb M π τ * f (Fin.init τ) =
      ∑ τ : Fin (H + 1) → S, stateRolloutProb M π τ * f τ := by
  rw [← Fintype.sum_equiv (snocEquiv S (H + 1)) _ _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hinit : ∀ s : S, Fin.init (snocEquiv S (H + 1) (τ, s)) = τ := fun s => by
    simp [snocEquiv]
  simp_rw [hinit, stateRolloutProb_snoc_succ]
  calc ∑ s : S, stateRolloutProb M π τ * (M.P (τ (Fin.last H)) (π (τ (Fin.last H)))).prob s * f τ
      = stateRolloutProb M π τ * f τ *
          ∑ s : S, (M.P (τ (Fin.last H)) (π (τ (Fin.last H)))).prob s := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring
    _ = stateRolloutProb M π τ * f τ := by
        rw [(M.P (τ (Fin.last H)) (π (τ (Fin.last H)))).sum_eq_one, mul_one]

lemma stateRolloutProb_sum_eq_one {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (π : S → A) :
    ∀ H : ℕ, ∑ τ : Fin H → S, stateRolloutProb M π τ = 1
  | 0 => by simp [stateRolloutProb]
  | 1 => by
    rw [← Fintype.sum_equiv (snocEquiv S 0) _ _ (fun _ => rfl), Fintype.sum_prod_type]
    simp [stateRolloutProb_snoc_zero, M.P0.sum_eq_one]
  | H + 2 => by
    have h := stateRolloutProb_sum_peel M π (H := H) (fun _ => (1 : ℝ))
    simp only [mul_one] at h
    rw [h, stateRolloutProb_sum_eq_one M π (H + 1)]

lemma stateRolloutProb_marginal_step {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (π : S → A) :
    ∀ {H : ℕ} (h : Fin H) (f : S → ℝ),
      ∑ τ : Fin H → S, stateRolloutProb M π τ * f (τ h) =
        ∑ s : S, stateOccDet M π h.1 s * f s
  | 0, h, _ => Fin.elim0 h
  | 1, h, f => by
    have hh : h = 0 := Subsingleton.elim h 0
    subst hh
    rw [← Fintype.sum_equiv (snocEquiv S 0) _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have h0 : ∀ (p : (Fin 0 → S) × S), snocEquiv S 0 p 0 = p.2 := fun p => by
      simpa [Fin.last] using snocEquiv_last p
    simp [stateRolloutProb_snoc_zero, h0, stateOccDet]
  | H + 2, h, f => by
    refine Fin.lastCases ?_ ?_ h
    · rw [← Fintype.sum_equiv (snocEquiv S (H + 1)) _ _ (fun _ => rfl), Fintype.sum_prod_type]
      simp_rw [stateRolloutProb_snoc_succ, snocEquiv_last]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s' _ => ?_
      have hterm : ∑ τ : Fin (H + 1) → S,
            stateRolloutProb M π τ * (M.P (τ (Fin.last H)) (π (τ (Fin.last H)))).prob s' * f s' =
          (∑ τ : Fin (H + 1) → S,
            stateRolloutProb M π τ * (M.P (τ (Fin.last H)) (π (τ (Fin.last H)))).prob s') * f s' :=
        (Finset.sum_mul _ _ _).symm
      rw [hterm, stateRolloutProb_marginal_step M π (Fin.last H) (fun s => (M.P s (π s)).prob s')]
      rfl
    · intro h'
      have hpeel := stateRolloutProb_sum_peel M π (H := H) (fun τ => f (τ h'))
      have hcast : ∀ τ : Fin (H + 2) → S, f (Fin.init τ h') = f (τ h'.castSucc) := fun _ => rfl
      simp_rw [hcast] at hpeel
      rw [hpeel, stateRolloutProb_marginal_step M π h' f]
      rfl

-- One-step conditional expectation along a finite rollout for adapted functions.
lemma stateRolloutProb_cond_exp {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (π : S → A) :
    ∀ {H : ℕ} (h : Fin H) (hh : h.1 + 1 < H)
      (f : (Fin H → S) → ℝ)
      (_hf : ∀ τ₁ τ₂ : Fin H → S, (∀ j : Fin H, j.1 ≤ h.1 → τ₁ j = τ₂ j) → f τ₁ = f τ₂)
      (g : S → ℝ),
      ∑ τ : Fin H → S, stateRolloutProb M π τ * (f τ * g (τ ⟨h.1 + 1, hh⟩)) =
        ∑ τ : Fin H → S, stateRolloutProb M π τ *
          (f τ * ∑ s' : S, (M.P (τ h) (π (τ h))).prob s' * g s')
  | 0, h, _, _, _, _ => Fin.elim0 h
  | 1, h, hh, _, _, _ => by omega
  | H + 2, h, hh, f, hf, g => by
    by_cases hlast : h.1 = H
    · have h_eq : h = (Fin.last H).castSucc := Fin.ext hlast
      have h_succ : (⟨h.1 + 1, hh⟩ : Fin (H + 2)) = Fin.last (H + 1) := Fin.ext (by simp [hlast])
      rw [h_succ]
      rw [← Fintype.sum_equiv (snocEquiv S (H + 1)) _ _ (fun _ => rfl), Fintype.sum_prod_type]
      rw [← Fintype.sum_equiv (snocEquiv S (H + 1)) _ _ (fun _ => rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun τ _ => ?_
      have hconst : ∀ s₁ s₂ : S, f (snocEquiv S (H + 1) (τ, s₁)) = f (snocEquiv S (H + 1) (τ, s₂)) := by
        intro s₁ s₂
        refine hf _ _ fun j hj => ?_
        have hj' : j.1 < H + 1 := by omega
        have hj_eq : j = (⟨j.1, hj'⟩ : Fin (H + 1)).castSucc := Fin.ext rfl
        rw [hj_eq, snocEquiv_castSucc, snocEquiv_castSucc]
      haveI : Nonempty S := M.P0.nonempty
      let s0 : S := Classical.arbitrary S
      have hf0 : ∀ s : S, f (snocEquiv S (H + 1) (τ, s)) = f (snocEquiv S (H + 1) (τ, s0)) :=
        fun s => hconst s s0
      have hval : ∀ s : S, snocEquiv S (H + 1) (τ, s) h = τ (Fin.last H) := fun s => by
        rw [h_eq, snocEquiv_castSucc]
      simp_rw [stateRolloutProb_snoc_succ, snocEquiv_last, hf0, hval]
      set c := f (snocEquiv S (H + 1) (τ, s0))
      set p0 := stateRolloutProb M π τ
      set d := M.P (τ (Fin.last H)) (π (τ (Fin.last H)))
      calc ∑ s : S, p0 * d.prob s * (c * g s)
          = p0 * (c * ∑ s' : S, d.prob s' * g s') := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => by ring
        _ = (p0 * (c * ∑ s' : S, d.prob s' * g s')) * ∑ s : S, d.prob s := by
            rw [d.sum_eq_one, mul_one]
        _ = ∑ s : S, p0 * d.prob s * (c * ∑ s' : S, d.prob s' * g s') := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => by ring
    · have hh' : h.1 + 1 < H + 1 := by omega
      haveI : Nonempty S := M.P0.nonempty
      let s0 : S := Classical.arbitrary S
      let f' : (Fin (H + 1) → S) → ℝ := fun τ => f (snocEquiv S (H + 1) (τ, s0))
      have hfeq : ∀ τ : Fin (H + 2) → S, f τ = f' (Fin.init τ) := fun τ => by
        refine hf _ _ fun j hj => ?_
        have hj' : j.1 < H + 1 := by omega
        have hj_eq : j = (⟨j.1, hj'⟩ : Fin (H + 1)).castSucc := Fin.ext rfl
        rw [hj_eq, snocEquiv_castSucc]
        rfl
      have hsucc : ∀ τ : Fin (H + 2) → S, τ ⟨h.1 + 1, hh⟩ = Fin.init τ ⟨h.1 + 1, hh'⟩ :=
        fun _ => rfl
      have hcur : ∀ τ : Fin (H + 2) → S, τ h = Fin.init τ ⟨h.1, by omega⟩ := fun _ => rfl
      simp_rw [hfeq, hsucc, hcur]
      rw [stateRolloutProb_sum_peel M π (H := H) (fun τ => f' τ * g (τ ⟨h.1 + 1, hh'⟩))]
      rw [stateRolloutProb_sum_peel M π (H := H) (fun τ =>
        f' τ * ∑ s' : S, (M.P (τ ⟨h.1, by omega⟩) (π (τ ⟨h.1, by omega⟩))).prob s' * g s')]
      refine stateRolloutProb_cond_exp M π ⟨h.1, by omega⟩ hh' f' ?_ g
      intro τ₁ τ₂ hagree
      refine hf _ _ fun j hj => ?_
      have hj' : j.1 < H + 1 := by omega
      have hj_eq : j = (⟨j.1, hj'⟩ : Fin (H + 1)).castSucc := Fin.ext rfl
      rw [hj_eq, snocEquiv_castSucc, snocEquiv_castSucc]
      exact hagree ⟨j.1, hj'⟩ hj

def IsStoppingTime {S : Type*} {H : ℕ} (σ : (Fin H → S) → ℕ) : Prop :=
  ∀ (h : Fin H) (τ₁ τ₂ : Fin H → S),
    (∀ j : Fin H, j.1 ≤ h.1 → τ₁ j = τ₂ j) → (h.1 < σ τ₁ ↔ h.1 < σ τ₂)

-- Potential process W_k along a trajectory τ for stopping-time telescoping.
def stopPotential {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (π πE : S → A) {H : ℕ} (τ : Fin H → S) (k : ℕ) : ℝ :=
  (∑ j : Fin H, if j.1 < k then M.r (τ j) (π (τ j)) else 0) +
    if hk : k < H then VExpert M πE (H - k) (τ ⟨k, hk⟩) else 0

lemma stopPotential_telescope {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (π πE : S → A) {H : ℕ} (τ : Fin H → S) :
    ∀ (m : ℕ), m ≤ H →
      stopPotential M π πE τ 0 - stopPotential M π πE τ m =
        ∑ h : Fin H, if h.1 < m then
          stopPotential M π πE τ h.1 - stopPotential M π πE τ (h.1 + 1)
        else 0
  | 0, _ => by simp
  | m + 1, hm => by
    have ih := stopPotential_telescope M π πE τ m (Nat.le_of_succ_le hm)
    have hsplit : ∑ h : Fin H, (if h.1 < m + 1 then
          stopPotential M π πE τ h.1 - stopPotential M π πE τ (h.1 + 1) else 0) =
        (∑ h : Fin H, if h.1 < m then
          stopPotential M π πE τ h.1 - stopPotential M π πE τ (h.1 + 1) else 0) +
        (stopPotential M π πE τ m - stopPotential M π πE τ (m + 1)) := by
      have hterm : ∀ h : Fin H,
          (if h.1 < m + 1 then
            stopPotential M π πE τ h.1 - stopPotential M π πE τ (h.1 + 1) else 0) =
          (if h.1 < m then
            stopPotential M π πE τ h.1 - stopPotential M π πE τ (h.1 + 1) else 0) +
          (if h = ⟨m, hm⟩ then
            stopPotential M π πE τ h.1 - stopPotential M π πE τ (h.1 + 1) else 0) := by
        intro h
        by_cases h1 : h.1 = m
        · have he : h = ⟨m, hm⟩ := Fin.ext h1
          have h2 : h.1 < m + 1 := by omega
          have h3 : ¬ h.1 < m := by omega
          rw [if_pos h2, if_neg h3, if_pos he, zero_add]
        · have he : h ≠ ⟨m, hm⟩ := fun hc => h1 (congrArg Fin.val hc)
          have hiff : h.1 < m + 1 ↔ h.1 < m := by omega
          by_cases h2 : h.1 < m
          · simp [he, hiff.mpr h2, h2]
          · simp [he, show ¬ h.1 < m + 1 from mt hiff.mp h2, h2]
      simp_rw [hterm, Finset.sum_add_distrib]
      simp
    rw [hsplit, ← ih]
    ring

lemma stopPotential_step_diff {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (π πE : S → A) {H : ℕ} (τ : Fin H → S) (h : Fin H) :
    stopPotential M π πE τ h.1 - stopPotential M π πE τ (h.1 + 1) =
      VExpert M πE (H - h.1) (τ h) - M.r (τ h) (π (τ h)) -
        if hh : h.1 + 1 < H then VExpert M πE (H - (h.1 + 1)) (τ ⟨h.1 + 1, hh⟩) else 0 := by
  unfold stopPotential
  rw [dif_pos h.2]
  have hsum : (∑ j : Fin H, if j.1 < h.1 + 1 then M.r (τ j) (π (τ j)) else 0) -
      (∑ j : Fin H, if j.1 < h.1 then M.r (τ j) (π (τ j)) else 0) = M.r (τ h) (π (τ h)) := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ j : Fin H,
        (if j.1 < h.1 + 1 then M.r (τ j) (π (τ j)) else 0) -
        (if j.1 < h.1 then M.r (τ j) (π (τ j)) else 0) =
        if j = h then M.r (τ j) (π (τ j)) else 0 := by
      intro j
      by_cases h1 : j = h
      · subst h1; simp
      · have hne : j.1 ≠ h.1 := fun hc => h1 (Fin.ext hc)
        have hiff : j.1 < h.1 + 1 ↔ j.1 < h.1 := by omega
        by_cases h2 : j.1 < h.1
        · simp [h1, hiff.mpr h2, h2]
        · simp [h1, show ¬ j.1 < h.1 + 1 from mt hiff.mp h2, h2]
    simp_rw [hterm]
    simp
  linarith

-- Lemma 1 (Stopping-Time Performance-Difference Lemma): exact identity + inequality.
theorem stopping_pdl_exact {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A]
    (M : FiniteMDP S A) (H : ℕ) (π πE : S → A)
    (σ : (Fin H → S) → ℕ) (hσ : IsStoppingTime σ) :
    JDet M H πE - JDet M H π =
      (∑ τ : Fin H → S, stateRolloutProb M π τ *
        ∑ h : Fin H, if h.1 < σ τ then
          VExpert M πE (H - h.1) (τ h) - QExpert M πE (H - h.1 - 1) (τ h) (π (τ h))
        else 0) +
      (∑ τ : Fin H → S, stateRolloutProb M π τ *
        (stopPotential M π πE τ (min (σ τ) H) - stopPotential M π πE τ H)) := by
  cases H with
  | zero =>
    simp [JDet, JMarkov, stopPotential]
  | succ H =>
    have hJE : JDet M (H + 1) πE =
        ∑ τ : Fin (H + 1) → S, stateRolloutProb M π τ * stopPotential M π πE τ 0 := by
      rw [JDet_eq_init_VExpert]
      have h0 : ∀ τ : Fin (H + 1) → S,
          stopPotential M π πE τ 0 = VExpert M πE (H + 1) (τ 0) := fun τ => by
        simp [stopPotential]
      simp_rw [h0]
      rw [stateRolloutProb_marginal_step M π 0 (VExpert M πE (H + 1))]
      rfl
    have hJπ : JDet M (H + 1) π =
        ∑ τ : Fin (H + 1) → S, stateRolloutProb M π τ * stopPotential M π πE τ (H + 1) := by
      rw [JDet_eq_sum_stateOccDet]
      have hlast : ∀ τ : Fin (H + 1) → S,
          stopPotential M π πE τ (H + 1) = ∑ j : Fin (H + 1), M.r (τ j) (π (τ j)) := fun τ => by
        unfold stopPotential
        simp [Fin.is_lt]
      calc ∑ j : Fin (H + 1), ∑ s : S, stateOccDet M π j.1 s * M.r s (π s)
          = ∑ j : Fin (H + 1), ∑ τ : Fin (H + 1) → S,
              stateRolloutProb M π τ * M.r (τ j) (π (τ j)) :=
            Finset.sum_congr rfl fun j _ =>
              (stateRolloutProb_marginal_step M π j (fun s => M.r s (π s))).symm
        _ = ∑ τ : Fin (H + 1) → S, ∑ j : Fin (H + 1),
              stateRolloutProb M π τ * M.r (τ j) (π (τ j)) := Finset.sum_comm
        _ = ∑ τ : Fin (H + 1) → S, stateRolloutProb M π τ * stopPotential M π πE τ (H + 1) :=
            Finset.sum_congr rfl fun τ _ => by rw [← Finset.mul_sum, ← hlast τ]
    rw [hJE, hJπ, ← Finset.sum_sub_distrib]
    have hsplit : ∀ τ : Fin (H + 1) → S,
        stateRolloutProb M π τ * stopPotential M π πE τ 0 -
        stateRolloutProb M π τ * stopPotential M π πE τ (H + 1) =
        stateRolloutProb M π τ *
          (∑ h : Fin (H + 1), if h.1 < σ τ then
            stopPotential M π πE τ h.1 - stopPotential M π πE τ (h.1 + 1) else 0) +
        stateRolloutProb M π τ *
          (stopPotential M π πE τ (min (σ τ) (H + 1)) - stopPotential M π πE τ (H + 1)) := by
      intro τ
      have htel := stopPotential_telescope M π πE τ (min (σ τ) (H + 1)) (min_le_right _ _)
      have hcond : ∀ h : Fin (H + 1), (h.1 < min (σ τ) (H + 1)) ↔ h.1 < σ τ := fun h =>
        ⟨fun hm => (lt_min_iff.mp hm).1, fun hs => lt_min hs h.2⟩
      simp_rw [hcond] at htel
      rw [← htel]
      ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    symm
    rw [Finset.sum_comm]
    symm
    refine Finset.sum_congr rfl fun h _ => ?_
    have hite : ∀ τ : Fin (H + 1) → S,
        stateRolloutProb M π τ * (if h.1 < σ τ then
          stopPotential M π πE τ h.1 - stopPotential M π πE τ (h.1 + 1) else 0) =
        stateRolloutProb M π τ * ((if h.1 < σ τ then (1 : ℝ) else 0) *
          (VExpert M πE (H + 1 - h.1) (τ h) - M.r (τ h) (π (τ h)))) -
        stateRolloutProb M π τ * ((if h.1 < σ τ then (1 : ℝ) else 0) *
          if hh : h.1 + 1 < H + 1 then VExpert M πE (H + 1 - (h.1 + 1)) (τ ⟨h.1 + 1, hh⟩) else 0) := by
      intro τ
      rw [stopPotential_step_diff]
      split_ifs <;> ring
    simp_rw [hite, Finset.sum_sub_distrib]
    by_cases hh : h.1 + 1 < H + 1
    · simp_rw [dif_pos hh]
      have hce := stateRolloutProb_cond_exp M π h hh
        (fun τ => if h.1 < σ τ then (1 : ℝ) else 0)
        (fun τ₁ τ₂ hagree => by dsimp only; simp only [hσ h τ₁ τ₂ hagree])
        (VExpert M πE (H + 1 - (h.1 + 1)))
      rw [hce, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun τ _ => ?_
      have hsub : H + 1 - (h.1 + 1) = H + 1 - h.1 - 1 := by omega
      rw [hsub]
      unfold QExpert
      split_ifs <;> ring
    · simp_rw [dif_neg hh, mul_zero, Finset.sum_const_zero, sub_zero]
      refine Finset.sum_congr rfl fun τ _ => ?_
      have hsub : H + 1 - h.1 - 1 = 0 := by omega
      rw [hsub]
      unfold QExpert
      simp only [VExpert, mul_zero, Finset.sum_const_zero, add_zero]
      split_ifs <;> ring

theorem stopping_pdl_bound {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A]
    (M : FiniteMDP S A) (H : ℕ) (π πE : S → A) (μ : ℝ)
    (hRec : Recoverable M H πE μ)
    (σ : (Fin H → S) → ℕ) (hσ : IsStoppingTime σ) :
    JDet M H πE - JDet M H π ≤
      μ * (∑ τ : Fin H → S, stateRolloutProb M π τ *
            ∑ h : Fin H, if h.1 < σ τ ∧ π (τ h) ≠ πE (τ h) then (1 : ℝ) else 0) +
      (H : ℝ) * (∑ τ : Fin H → S, if σ τ < H then stateRolloutProb M π τ else 0) := by
  rw [stopping_pdl_exact M H π πE σ hσ]
  apply add_le_add
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun τ _ => ?_
    have hprob := stateRolloutProb_nonneg M π τ
    calc stateRolloutProb M π τ *
          ∑ h : Fin H, (if h.1 < σ τ then
            VExpert M πE (H - h.1) (τ h) - QExpert M πE (H - h.1 - 1) (τ h) (π (τ h)) else 0)
        ≤ stateRolloutProb M π τ *
          ∑ h : Fin H, (if h.1 < σ τ ∧ π (τ h) ≠ πE (τ h) then μ else 0) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ => ?_) hprob
          by_cases hlt : h.1 < σ τ
          · by_cases hne : π (τ h) ≠ πE (τ h)
            · rw [if_pos hlt, if_pos ⟨hlt, hne⟩]
              exact hRec h (τ h) (π (τ h))
            · push_neg at hne
              rw [if_pos hlt, if_neg (by intro hc; exact hc.2 hne)]
              have hsub : H - h.1 = (H - h.1 - 1) + 1 := by omega
              rw [hne, hsub, VExpert_succ, Nat.add_sub_cancel, sub_self]
          · rw [if_neg hlt, if_neg (by intro hc; exact hlt hc.1)]
      _ = μ * (stateRolloutProb M π τ *
            ∑ h : Fin H, if h.1 < σ τ ∧ π (τ h) ≠ πE (τ h) then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ => ?_
          split_ifs <;> ring
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun τ _ => ?_
    have hprob := stateRolloutProb_nonneg M π τ
    by_cases hlt : σ τ < H
    · rw [if_pos hlt, min_eq_left (Nat.le_of_lt hlt)]
      have hterm : stopPotential M π πE τ (σ τ) - stopPotential M π πE τ H ≤ (H : ℝ) := by
        unfold stopPotential
        rw [dif_pos hlt, dif_neg (lt_irrefl H), add_zero]
        have hV : VExpert M πE (H - σ τ) (τ ⟨σ τ, hlt⟩) ≤ (H : ℝ) := by
          calc VExpert M πE (H - σ τ) (τ ⟨σ τ, hlt⟩)
              ≤ ((H - σ τ : ℕ) : ℝ) := VExpert_le M πE _ _
            _ ≤ (H : ℝ) := by exact_mod_cast Nat.sub_le H (σ τ)
        have hsum : ∑ j : Fin H, (if j.1 < σ τ then M.r (τ j) (π (τ j)) else 0) ≤
            ∑ j : Fin H, (if j.1 < H then M.r (τ j) (π (τ j)) else 0) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [if_pos j.2]
          split_ifs
          · exact le_refl _
          · exact M.r_nonneg (τ j) (π (τ j))
        linarith
      calc stateRolloutProb M π τ * (stopPotential M π πE τ (σ τ) - stopPotential M π πE τ H)
          ≤ stateRolloutProb M π τ * (H : ℝ) := mul_le_mul_of_nonneg_left hterm hprob
        _ = (H : ℝ) * stateRolloutProb M π τ := mul_comm _ _
    · rw [if_neg hlt, mul_zero, min_eq_right (Nat.le_of_not_lt hlt), sub_self, mul_zero]

-- Helper: first hitting time of a state predicate P along a trajectory.
def firstHit {S : Type*} {H : ℕ} (P : S → Prop) [DecidablePred P] (τ : Fin H → S) : ℕ :=
  if hex : ∃ h : Fin H, P (τ h) then
    ((Finset.univ.filter fun h : Fin H => P (τ h)).min'
      (by obtain ⟨h, hh⟩ := hex; exact ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ h, hh⟩⟩)).1
  else H

lemma firstHit_lt_iff {S : Type*} {H : ℕ} (P : S → Prop) [DecidablePred P] (τ : Fin H → S) :
    firstHit P τ < H ↔ ∃ h : Fin H, P (τ h) := by
  unfold firstHit
  split_ifs with hex
  · exact ⟨fun _ => hex, fun _ => Fin.is_lt _⟩
  · exact ⟨fun h => absurd h (lt_irrefl H), fun h => absurd h hex⟩

lemma lt_firstHit_iff {S : Type*} {H : ℕ} (P : S → Prop) [DecidablePred P]
    (τ : Fin H → S) (h : Fin H) :
    h.1 < firstHit P τ ↔ ∀ j : Fin H, j.1 ≤ h.1 → ¬ P (τ j) := by
  unfold firstHit
  split_ifs with hex
  · set S_hit := Finset.univ.filter fun j : Fin H => P (τ j)
    have hne : S_hit.Nonempty := by
      obtain ⟨j, hj⟩ := hex
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    set m := S_hit.min' hne
    constructor
    · intro hlt j hj hPj
      have hmem : j ∈ S_hit := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hPj⟩
      have hle : m ≤ j := Finset.min'_le S_hit j hmem
      exact not_lt_of_ge (le_trans hle hj) hlt
    · intro hall
      have hmem : m ∈ S_hit := Finset.min'_mem S_hit hne
      have hPm : P (τ m) := (Finset.mem_filter.mp hmem).2
      by_contra hle
      exact hall m (Nat.le_of_not_lt hle) hPm
  · constructor
    · intro _ j _ hPj
      exact hex ⟨j, hPj⟩
    · intro _
      exact h.2

lemma isStoppingTime_firstHit {S : Type*} {H : ℕ} (P : S → Prop) [DecidablePred P] :
    IsStoppingTime (firstHit (H := H) P) := by
  intro h τ₁ τ₂ hagree
  rw [lt_firstHit_iff, lt_firstHit_iff]
  constructor <;> intro hall j hj
  · rw [← hagree j hj]; exact hall j hj
  · rw [hagree j hj]; exact hall j hj

-- Corollary 1 of Lemma 1: First-disagreement bound.
theorem pdl_first_disagreement {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A]
    (M : FiniteMDP S A) (H : ℕ) (π πE : S → A) (μ : ℝ)
    (hRec : Recoverable M H πE μ) :
    JDet M H πE - JDet M H π ≤
      (H : ℝ) * (∑ τ : Fin H → S,
        if ∃ h : Fin H, π (τ h) ≠ πE (τ h) then stateRolloutProb M π τ else 0) := by
  let P : S → Prop := fun s => π s ≠ πE s
  have h := stopping_pdl_bound M H π πE μ hRec (firstHit P) (isStoppingTime_firstHit P)
  have hzero : ∑ τ : Fin H → S, stateRolloutProb M π τ *
      ∑ h : Fin H, (if h.1 < firstHit P τ ∧ π (τ h) ≠ πE (τ h) then (1 : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun τ _ => ?_
    have hin : ∑ h : Fin H, (if h.1 < firstHit P τ ∧ π (τ h) ≠ πE (τ h) then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun h _ => ?_
      rw [if_neg]
      rintro ⟨hlt, hne⟩
      exact (lt_firstHit_iff P τ h).mp hlt h le_rfl hne
    rw [hin, mul_zero]
  rw [hzero, mul_zero, zero_add] at h
  have hiff : ∀ τ : Fin H → S,
      (if firstHit P τ < H then stateRolloutProb M π τ else 0) =
      (if ∃ h : Fin H, π (τ h) ≠ πE (τ h) then stateRolloutProb M π τ else 0) := by
    intro τ
    by_cases hex : ∃ h : Fin H, π (τ h) ≠ πE (τ h)
    · rw [if_pos ((firstHit_lt_iff P τ).mpr hex), if_pos hex]
    · rw [if_neg (mt (firstHit_lt_iff P τ).mp hex), if_neg hex]
  simp_rw [hiff] at h
  exact h

-- Corollary 2 of Lemma 1: Standard performance-difference bound.
theorem pdl_standard {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A]
    (M : FiniteMDP S A) (H : ℕ) (π πE : S → A) (μ : ℝ)
    (hRec : Recoverable M H πE μ) :
    JDet M H πE - JDet M H π ≤
      μ * (∑ τ : Fin H → S, stateRolloutProb M π τ *
            ∑ h : Fin H, if π (τ h) ≠ πE (τ h) then (1 : ℝ) else 0) := by
  have h := stopping_pdl_bound M H π πE μ hRec (fun _ => H) (fun _ _ _ _ => Iff.rfl)
  simp only [lt_irrefl, ↓reduceIte, Finset.sum_const_zero, mul_zero, add_zero] at h
  have h1 : ∀ (τ : Fin H → S) (h : Fin H),
      (if h.1 < H ∧ π (τ h) ≠ πE (τ h) then (1 : ℝ) else 0) =
      (if π (τ h) ≠ πE (τ h) then (1 : ℝ) else 0) := fun _ h => by
    simp [h.2]
  simp_rw [h1] at h
  exact h

-- Section 3: Interactive imitation learning protocol, history-dependent learners,
-- transcript probabilities, minimax risk, and the master potential lemma.

abbrev Rollout (S A : Type*) (H : ℕ) := Fin H → S × A
abbrev RoundObs (S A : Type*) (H : ℕ) := Rollout S A H × Fin H × A
abbrev Transcript (S A : Type*) (H t : ℕ) := Fin t → RoundObs S A H
abbrev EpisodePrefix (S A : Type*) (h : ℕ) := (Fin h → S × A) × S

def rolloutPrefix {S A : Type*} {H : ℕ} (z : Rollout S A H) (h : Fin H) :
    EpisodePrefix S A h.1 :=
  (fun j : Fin h.1 => z ⟨j.1, lt_trans j.2 h.2⟩, (z h).1)

structure HistoryPolicy (S A : Type*) [Fintype A] (H : ℕ) where
  act : (h : Fin H) → EpisodePrefix S A h.1 → FinDist A

def HistoryPolicy.ofDet {S A : Type*} [Fintype A] [DecidableEq A]
    (H : ℕ) (π : S → A) : HistoryPolicy S A H where
  act _ pref := FinDist.point (π pref.2)

def HistoryPolicy.init {S A : Type*} [Fintype A] {H : ℕ}
    (π : HistoryPolicy S A (H + 1)) : HistoryPolicy S A H where
  act h pref := π.act h.castSucc pref

def rolloutProb {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) : ∀ {H : ℕ}, HistoryPolicy S A H → Rollout S A H → ℝ
  | 0, _, _ => 1
  | H + 1, π, z =>
      M.P0.prob (z 0).1 *
        (∏ h : Fin (H + 1), (π.act h (rolloutPrefix z h)).prob (z h).2) *
        (∏ h : Fin H, (M.P (z h.castSucc).1 (z h.castSucc).2).prob (z h.succ).1)

lemma rolloutProb_nonneg {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) : ∀ {H : ℕ} (π : HistoryPolicy S A H) (z : Rollout S A H),
      0 ≤ rolloutProb M π z
  | 0, _, _ => by simp [rolloutProb]
  | _ + 1, π, z =>
    mul_nonneg
      (mul_nonneg (M.P0.nonneg (z 0).1)
        (Finset.prod_nonneg fun h _ => (π.act h (rolloutPrefix z h)).nonneg (z h).2))
      (Finset.prod_nonneg fun h _ =>
        (M.P (z h.castSucc).1 (z h.castSucc).2).nonneg (z h.succ).1)

lemma rolloutPrefix_snoc_castSucc {S A : Type*} {H : ℕ}
    (p : (Fin H → S × A) × (S × A)) (h : Fin H) :
    rolloutPrefix (snocEquiv (S × A) H p) h.castSucc = rolloutPrefix p.1 h := by
  unfold rolloutPrefix
  refine Prod.ext (funext fun j => ?_) ?_
  · dsimp only
    have hj : (⟨j.1, lt_trans j.2 h.castSucc.2⟩ : Fin (H + 1)) =
        (⟨j.1, lt_trans j.2 h.2⟩ : Fin H).castSucc := rfl
    rw [hj, snocEquiv_castSucc]
  · dsimp only
    rw [snocEquiv_castSucc]

lemma rolloutPrefix_snoc_last {S A : Type*} {H : ℕ}
    (p : (Fin H → S × A) × (S × A)) :
    rolloutPrefix (snocEquiv (S × A) H p) (Fin.last H) = (p.1, p.2.1) := by
  unfold rolloutPrefix
  refine Prod.ext (funext fun j => ?_) ?_
  · dsimp only
    have hj : (⟨j.1, lt_trans j.2 (Fin.last H).2⟩ : Fin (H + 1)) = j.castSucc := rfl
    rw [hj, snocEquiv_castSucc]
  · dsimp only
    rw [snocEquiv_last]

lemma rolloutProb_snoc_zero {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (π : HistoryPolicy S A 1) (p : (Fin 0 → S × A) × (S × A)) :
    rolloutProb M π (snocEquiv (S × A) 0 p) =
      M.P0.prob p.2.1 * (π.act 0 (p.1, p.2.1)).prob p.2.2 := by
  simp only [rolloutProb, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  rw [Fin.prod_univ_one]
  have hval : snocEquiv (S × A) 0 p 0 = p.2 := snocEquiv_last p
  have hpref : rolloutPrefix (snocEquiv (S × A) 0 p) 0 = (p.1, p.2.1) :=
    rolloutPrefix_snoc_last p
  rw [hval, hpref]

lemma rolloutProb_snoc_succ {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) {H : ℕ} (π : HistoryPolicy S A (H + 2))
    (p : (Fin (H + 1) → S × A) × (S × A)) :
    rolloutProb M π (snocEquiv (S × A) (H + 1) p) =
      rolloutProb M (HistoryPolicy.init π) p.1 *
        (M.P (p.1 (Fin.last H)).1 (p.1 (Fin.last H)).2).prob p.2.1 *
        (π.act (Fin.last (H + 1)) (p.1, p.2.1)).prob p.2.2 := by
  simp only [rolloutProb]
  conv_lhs =>
    arg 1
    arg 2
    rw [Fin.prod_univ_castSucc]
  conv_lhs =>
    arg 2
    rw [Fin.prod_univ_castSucc]
  have h0 : snocEquiv (S × A) (H + 1) p 0 = p.1 0 := by
    simpa using snocEquiv_castSucc p 0
  have hact_last : (π.act (Fin.last (H + 1))
        (rolloutPrefix (snocEquiv (S × A) (H + 1) p) (Fin.last (H + 1)))).prob
        (snocEquiv (S × A) (H + 1) p (Fin.last (H + 1))).2 =
      (π.act (Fin.last (H + 1)) (p.1, p.2.1)).prob p.2.2 := by
    rw [rolloutPrefix_snoc_last, snocEquiv_last]
  have hact_prod : ∏ h : Fin (H + 1),
        (π.act h.castSucc (rolloutPrefix (snocEquiv (S × A) (H + 1) p) h.castSucc)).prob
          (snocEquiv (S × A) (H + 1) p h.castSucc).2 =
      ∏ h : Fin (H + 1), ((HistoryPolicy.init π).act h (rolloutPrefix p.1 h)).prob (p.1 h).2 := by
    refine Finset.prod_congr rfl fun h _ => ?_
    rw [rolloutPrefix_snoc_castSucc, snocEquiv_castSucc]
    rfl
  have htrans_last : (M.P (snocEquiv (S × A) (H + 1) p (Fin.last H).castSucc).1
        (snocEquiv (S × A) (H + 1) p (Fin.last H).castSucc).2).prob
        (snocEquiv (S × A) (H + 1) p (Fin.last H).succ).1 =
      (M.P (p.1 (Fin.last H)).1 (p.1 (Fin.last H)).2).prob p.2.1 := by
    rw [snocEquiv_castSucc]
    have hsucc : (Fin.last H).succ = Fin.last (H + 1) := rfl
    rw [hsucc, snocEquiv_last]
  have htrans_prod : ∏ h : Fin H,
        (M.P (snocEquiv (S × A) (H + 1) p h.castSucc.castSucc).1
          (snocEquiv (S × A) (H + 1) p h.castSucc.castSucc).2).prob
          (snocEquiv (S × A) (H + 1) p h.castSucc.succ).1 =
      ∏ h : Fin H, (M.P (p.1 h.castSucc).1 (p.1 h.castSucc).2).prob (p.1 h.succ).1 := by
    refine Finset.prod_congr rfl fun h _ => ?_
    have h1 : snocEquiv (S × A) (H + 1) p h.castSucc.castSucc = p.1 h.castSucc :=
      snocEquiv_castSucc p h.castSucc
    have h2 : snocEquiv (S × A) (H + 1) p h.castSucc.succ = p.1 h.succ := by
      have : h.castSucc.succ = h.succ.castSucc := rfl
      rw [this]
      exact snocEquiv_castSucc p h.succ
    rw [h1, h2]
  rw [h0, hact_last, hact_prod, htrans_last, htrans_prod]
  ring

lemma rolloutProb_sum_peel {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) {H : ℕ} (π : HistoryPolicy S A (H + 2))
    (f : Rollout S A (H + 1) → ℝ) :
    ∑ z : Rollout S A (H + 2), rolloutProb M π z * f (Fin.init z) =
      ∑ z : Rollout S A (H + 1), rolloutProb M (HistoryPolicy.init π) z * f z := by
  rw [← Fintype.sum_equiv (snocEquiv (S × A) (H + 1)) _ _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hinit : ∀ sa : S × A, Fin.init (snocEquiv (S × A) (H + 1) (z, sa)) = z := fun sa => by
    simp [snocEquiv]
  simp_rw [hinit, rolloutProb_snoc_succ]
  rw [Fintype.sum_prod_type]
  calc ∑ s : S, ∑ a : A,
        rolloutProb M (HistoryPolicy.init π) z *
          (M.P (z (Fin.last H)).1 (z (Fin.last H)).2).prob s *
          (π.act (Fin.last (H + 1)) (z, s)).prob a * f z
      = ∑ s : S,
          rolloutProb M (HistoryPolicy.init π) z *
            (M.P (z (Fin.last H)).1 (z (Fin.last H)).2).prob s * f z *
            ∑ a : A, (π.act (Fin.last (H + 1)) (z, s)).prob a := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ s : S,
          rolloutProb M (HistoryPolicy.init π) z * f z *
            (M.P (z (Fin.last H)).1 (z (Fin.last H)).2).prob s := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [(π.act (Fin.last (H + 1)) (z, s)).sum_eq_one, mul_one]
        ring
    _ = rolloutProb M (HistoryPolicy.init π) z * f z := by
        rw [← Finset.mul_sum, (M.P (z (Fin.last H)).1 (z (Fin.last H)).2).sum_eq_one, mul_one]

lemma rolloutProb_sum_eq_one {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) : ∀ {H : ℕ} (π : HistoryPolicy S A H),
      ∑ z : Rollout S A H, rolloutProb M π z = 1
  | 0, _ => by simp [rolloutProb]
  | 1, π => by
    rw [← Fintype.sum_equiv (snocEquiv (S × A) 0) _ _ (fun _ => rfl), Fintype.sum_prod_type]
    simp_rw [rolloutProb_snoc_zero, Fintype.sum_prod_type]
    have huniq : ∀ x : Fin 0 → S × A,
        ∑ s : S, ∑ a : A, M.P0.prob s * (π.act 0 (x, s)).prob a = 1 := by
      intro x
      calc ∑ s : S, ∑ a : A, M.P0.prob s * (π.act 0 (x, s)).prob a
          = ∑ s : S, M.P0.prob s * ∑ a : A, (π.act 0 (x, s)).prob a :=
            Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ s : S, M.P0.prob s :=
            Finset.sum_congr rfl fun s _ => by rw [(π.act 0 (x, s)).sum_eq_one, mul_one]
        _ = 1 := M.P0.sum_eq_one
    simp [huniq]
  | H + 2, π => by
    have h := rolloutProb_sum_peel M π (fun _ => (1 : ℝ))
    simp only [mul_one] at h
    rw [h, rolloutProb_sum_eq_one M (HistoryPolicy.init π)]

lemma rolloutProb_init_marginal {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) : ∀ {H : ℕ} (π : HistoryPolicy S A (H + 1)) (f : S → ℝ),
      ∑ z : Rollout S A (H + 1), rolloutProb M π z * f (z 0).1 =
        ∑ s : S, M.P0.prob s * f s
  | 0, π, f => by
    rw [← Fintype.sum_equiv (snocEquiv (S × A) 0) _ _ (fun _ => rfl), Fintype.sum_prod_type]
    simp_rw [rolloutProb_snoc_zero, Fintype.sum_prod_type]
    have h0 : ∀ (x : Fin 0 → S × A) (s : S) (a : A),
        (snocEquiv (S × A) 0 (x, (s, a)) 0).1 = s := fun x s a => by
      have : snocEquiv (S × A) 0 (x, (s, a)) (Fin.last 0) = (s, a) := snocEquiv_last (x, (s, a))
      simpa [Fin.last] using congrArg Prod.fst this
    simp_rw [h0]
    have huniq : ∀ x : Fin 0 → S × A,
        ∑ s : S, ∑ a : A, M.P0.prob s * (π.act 0 (x, s)).prob a * f s =
          ∑ s : S, M.P0.prob s * f s := by
      intro x
      refine Finset.sum_congr rfl fun s _ => ?_
      calc ∑ a : A, M.P0.prob s * (π.act 0 (x, s)).prob a * f s
          = M.P0.prob s * f s * ∑ a : A, (π.act 0 (x, s)).prob a := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by ring
        _ = M.P0.prob s * f s := by rw [(π.act 0 (x, s)).sum_eq_one, mul_one]
    simp [huniq]
  | H + 1, π, f => by
    have hpeel := rolloutProb_sum_peel M π (fun z => f (z 0).1)
    have h0 : ∀ z : Rollout S A (H + 2), (Fin.init z 0).1 = (z 0).1 := fun _ => rfl
    simp_rw [h0] at hpeel
    rw [hpeel, rolloutProb_init_marginal M (HistoryPolicy.init π) f]

lemma rolloutProb_ofDet {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A]
    (M : FiniteMDP S A) (π : S → A) :
    ∀ {H : ℕ} (z : Rollout S A H),
      rolloutProb M (HistoryPolicy.ofDet H π) z =
        if ∀ h : Fin H, (z h).2 = π (z h).1 then
          stateRolloutProb M π (fun h => (z h).1)
        else 0
  | 0, _ => by simp [rolloutProb, stateRolloutProb]
  | H + 1, z => by
    simp only [rolloutProb, stateRolloutProb, HistoryPolicy.ofDet, rolloutPrefix]
    by_cases hall : ∀ h : Fin (H + 1), (z h).2 = π (z h).1
    · rw [if_pos hall]
      have hact : ∏ h : Fin (H + 1), (FinDist.point (π (z h).1)).prob (z h).2 = 1 :=
        Finset.prod_eq_one fun h _ => by simp [FinDist.point, hall h]
      have htr : ∏ h : Fin H, (M.P (z h.castSucc).1 (z h.castSucc).2).prob (z h.succ).1 =
          ∏ h : Fin H, (M.P (z h.castSucc).1 (π (z h.castSucc).1)).prob (z h.succ).1 :=
        Finset.prod_congr rfl fun h _ => by rw [hall h.castSucc]
      rw [hact, mul_one, htr]
    · rw [if_neg hall]
      push_neg at hall
      obtain ⟨h0, hh0⟩ := hall
      have hact : ∏ h : Fin (H + 1), (FinDist.point (π (z h).1)).prob (z h).2 = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ h0) ?_
        simp [FinDist.point, hh0]
      rw [hact, mul_zero, zero_mul]

lemma rolloutProb_ofDet_sum {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A]
    (M : FiniteMDP S A) (π : S → A) {H : ℕ} (f : (Fin H → S) → ℝ) :
    ∑ z : Rollout S A H, rolloutProb M (HistoryPolicy.ofDet H π) z * f (fun h => (z h).1) =
      ∑ τ : Fin H → S, stateRolloutProb M π τ * f τ := by
  let e : (Fin H → S) × (Fin H → A) ≃ Rollout S A H :=
    { toFun := fun p h => (p.1 h, p.2 h)
      invFun := fun z => (fun h => (z h).1, fun h => (z h).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have h1 : ∀ α : Fin H → A,
      rolloutProb M (HistoryPolicy.ofDet H π) (e (τ, α)) * f (fun h => (e (τ, α) h).1) =
      if α = (fun h => π (τ h)) then stateRolloutProb M π τ * f τ else 0 := by
    intro α
    rw [rolloutProb_ofDet]
    have he1 : (fun h => (e (τ, α) h).1) = τ := rfl
    have he2 : (∀ h : Fin H, (e (τ, α) h).2 = π (e (τ, α) h).1) ↔ α = (fun h => π (τ h)) :=
      ⟨fun h => funext h, fun h x => congrFun h x⟩
    by_cases h : α = (fun h => π (τ h))
    · rw [if_pos (he2.mpr h), if_pos h, he1]
    · rw [if_neg (mt he2.mp h), if_neg h, zero_mul]
  simp_rw [h1]
  simp

-- Closed-set invariance under transitions along any positive-probability rollout.
lemma rolloutProb_closed_set {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (E : S → Prop)
    (hClosed : ∀ s a s', ¬ E s → E s' → (M.P s a).prob s' = 0)
    {H : ℕ} (π : HistoryPolicy S A (H + 1)) (z : Rollout S A (H + 1))
    (hpos : rolloutProb M π z ≠ 0) (h0 : ¬ E (z 0).1) :
    ∀ h : Fin (H + 1), ¬ E (z h).1 := by
  intro h
  obtain ⟨k, hk⟩ := h
  induction k with
  | zero => exact h0
  | succ k ih =>
    intro hEk
    have hk' : k < H := Nat.lt_of_succ_lt_succ hk
    have hprev : ¬ E (z ⟨k, Nat.lt_of_succ_lt hk⟩).1 := ih (Nat.lt_of_succ_lt hk)
    have hzero : (M.P (z (⟨k, hk'⟩ : Fin H).castSucc).1
        (z (⟨k, hk'⟩ : Fin H).castSucc).2).prob (z (⟨k, hk'⟩ : Fin H).succ).1 = 0 :=
      hClosed _ _ _ hprev hEk
    have hprod : ∏ j : Fin H, (M.P (z j.castSucc).1 (z j.castSucc).2).prob (z j.succ).1 = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ⟨k, hk'⟩) hzero
    apply hpos
    simp [rolloutProb, hprod]

-- Interactive learners: general randomized history-dependent behavioral learners
-- and finite-mixture protocol learners (allowing correlated cross-round seeds).
structure BehavLearner (S A : Type*) [Fintype A] (H N : ℕ) where
  behavior : (t : Fin N) → Transcript S A H t.1 → HistoryPolicy S A H
  query : (t : Fin N) → Transcript S A H t.1 → Rollout S A H → FinDist (Fin H)
  output : Transcript S A H N → DeployPolicy S A H

structure ProtocolLearner (S A : Type*) [Fintype A] (H N : ℕ) where
  nSeed : ℕ
  seedDist : FinDist (Fin nSeed)
  learner : Fin nSeed → BehavLearner S A H N

def ProtocolLearner.ofBehav {S A : Type*} [Fintype A] {H N : ℕ}
    (L : BehavLearner S A H N) : ProtocolLearner S A H N where
  nSeed := 1
  seedDist := FinDist.point 0
  learner _ := L

def prefixTranscript {S A : Type*} {H N : ℕ}
    (w : Transcript S A H N) (k : ℕ) (hk : k ≤ N) : Transcript S A H k :=
  fun i => w ⟨i.1, lt_of_lt_of_le i.2 hk⟩

def roundProb {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A] {H N : ℕ}
    (L : BehavLearner S A H N) (M : FiniteMDP S A) (πE : S → A)
    (t : Fin N) (w : Transcript S A H t.1) (obs : RoundObs S A H) : ℝ :=
  rolloutProb M (L.behavior t w) obs.1 *
    (L.query t w obs.1).prob obs.2.1 *
    if obs.2.2 = πE (obs.1 obs.2.1).1 then 1 else 0

def transcriptProbAux {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A] {H N : ℕ}
    (L : BehavLearner S A H N) (M : FiniteMDP S A) (πE : S → A) :
    ∀ (k : ℕ), k ≤ N → Transcript S A H k → ℝ
  | 0, _, _ => 1
  | k + 1, hk, w =>
      transcriptProbAux L M πE k (Nat.le_of_succ_le hk) (Fin.init w) *
        roundProb L M πE ⟨k, hk⟩ (Fin.init w) (w (Fin.last k))

def transcriptProb {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A] {H N : ℕ}
    (L : BehavLearner S A H N) (M : FiniteMDP S A) (πE : S → A)
    (w : Transcript S A H N) : ℝ :=
  transcriptProbAux L M πE N le_rfl w

lemma roundProb_nonneg {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A] {H N : ℕ}
    (L : BehavLearner S A H N) (M : FiniteMDP S A) (πE : S → A)
    (t : Fin N) (w : Transcript S A H t.1) (obs : RoundObs S A H) :
    0 ≤ roundProb L M πE t w obs := by
  unfold roundProb
  apply mul_nonneg (mul_nonneg (rolloutProb_nonneg M _ _) ((L.query t w obs.1).nonneg _))
  split_ifs <;> norm_num

lemma roundProb_sum_eq_one {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A] {H N : ℕ}
    (L : BehavLearner S A H N) (M : FiniteMDP S A) (πE : S → A)
    (t : Fin N) (w : Transcript S A H t.1) :
    ∑ obs : RoundObs S A H, roundProb L M πE t w obs = 1 := by
  rw [Fintype.sum_prod_type]
  calc ∑ z : Rollout S A H, ∑ hy : Fin H × A, roundProb L M πE t w (z, hy)
      = ∑ z : Rollout S A H, ∑ h : Fin H, ∑ y : A,
          rolloutProb M (L.behavior t w) z * (L.query t w z).prob h *
            (if y = πE (z h).1 then 1 else 0) :=
        Finset.sum_congr rfl fun z _ => Fintype.sum_prod_type _
    _ = ∑ z : Rollout S A H, ∑ h : Fin H,
          rolloutProb M (L.behavior t w) z * (L.query t w z).prob h := by
        refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun h _ => ?_
        rw [← Finset.mul_sum]
        simp
    _ = ∑ z : Rollout S A H, rolloutProb M (L.behavior t w) z := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← Finset.mul_sum, (L.query t w z).sum_eq_one, mul_one]
    _ = 1 := rolloutProb_sum_eq_one M (L.behavior t w)

lemma transcriptProbAux_nonneg {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A] {H N : ℕ}
    (L : BehavLearner S A H N) (M : FiniteMDP S A) (πE : S → A) :
    ∀ (k : ℕ) (hk : k ≤ N) (w : Transcript S A H k), 0 ≤ transcriptProbAux L M πE k hk w
  | 0, _, _ => by simp [transcriptProbAux]
  | k + 1, hk, w =>
    mul_nonneg (transcriptProbAux_nonneg L M πE k (Nat.le_of_succ_le hk) (Fin.init w))
      (roundProb_nonneg L M πE ⟨k, hk⟩ (Fin.init w) (w (Fin.last k)))

lemma transcriptProbAux_snoc {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A] {H N : ℕ}
    (L : BehavLearner S A H N) (M : FiniteMDP S A) (πE : S → A)
    {k : ℕ} (hk : k + 1 ≤ N) (p : Transcript S A H k × RoundObs S A H) :
    transcriptProbAux L M πE (k + 1) hk (snocEquiv (RoundObs S A H) k p) =
      transcriptProbAux L M πE k (Nat.le_of_succ_le hk) p.1 *
        roundProb L M πE ⟨k, hk⟩ p.1 p.2 := by
  simp only [transcriptProbAux]
  have h1 : Fin.init (snocEquiv (RoundObs S A H) k p) = p.1 := by simp [snocEquiv]
  have h2 : snocEquiv (RoundObs S A H) k p (Fin.last k) = p.2 := snocEquiv_last p
  rw [h1, h2]

lemma transcriptProbAux_sum_peel {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A] {H N : ℕ}
    (L : BehavLearner S A H N) (M : FiniteMDP S A) (πE : S → A)
    {k : ℕ} (hk : k + 1 ≤ N) (f : Transcript S A H k → ℝ) :
    ∑ w : Transcript S A H (k + 1), transcriptProbAux L M πE (k + 1) hk w * f (Fin.init w) =
      ∑ w : Transcript S A H k, transcriptProbAux L M πE k (Nat.le_of_succ_le hk) w * f w := by
  rw [← Fintype.sum_equiv (snocEquiv (RoundObs S A H) k) _ _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hinit : ∀ obs : RoundObs S A H, Fin.init (snocEquiv (RoundObs S A H) k (w, obs)) = w :=
    fun obs => by simp [snocEquiv]
  simp_rw [hinit, transcriptProbAux_snoc]
  calc ∑ obs : RoundObs S A H,
        transcriptProbAux L M πE k (Nat.le_of_succ_le hk) w *
          roundProb L M πE ⟨k, hk⟩ w obs * f w
      = transcriptProbAux L M πE k (Nat.le_of_succ_le hk) w * f w *
          ∑ obs : RoundObs S A H, roundProb L M πE ⟨k, hk⟩ w obs := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun obs _ => by ring
    _ = transcriptProbAux L M πE k (Nat.le_of_succ_le hk) w * f w := by
        rw [roundProb_sum_eq_one, mul_one]

lemma transcriptProbAux_sum_eq_one {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A] {H N : ℕ}
    (L : BehavLearner S A H N) (M : FiniteMDP S A) (πE : S → A) :
    ∀ (k : ℕ) (hk : k ≤ N), ∑ w : Transcript S A H k, transcriptProbAux L M πE k hk w = 1
  | 0, _ => by simp [transcriptProbAux]
  | k + 1, hk => by
    have h := transcriptProbAux_sum_peel L M πE hk (fun _ => (1 : ℝ))
    simp only [mul_one] at h
    rw [h, transcriptProbAux_sum_eq_one L M πE k (Nat.le_of_succ_le hk)]

lemma transcriptProb_sum_eq_one {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A] {H N : ℕ}
    (L : BehavLearner S A H N) (M : FiniteMDP S A) (πE : S → A) :
    ∑ w : Transcript S A H N, transcriptProb L M πE w = 1 :=
  transcriptProbAux_sum_eq_one L M πE N le_rfl

lemma transcriptProbAux_consistent {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A] {H N : ℕ}
    (L : BehavLearner S A H N) (M : FiniteMDP S A) (πE : S → A) :
    ∀ (k : ℕ) (hk : k ≤ N) (w : Transcript S A H k),
      transcriptProbAux L M πE k hk w ≠ 0 →
      ∀ r : Fin k, (w r).2.2 = πE ((w r).1 (w r).2.1).1
  | 0, _, _, _, r => Fin.elim0 r
  | k + 1, hk, w, hne, r => by
    unfold transcriptProbAux at hne
    have h1 : transcriptProbAux L M πE k (Nat.le_of_succ_le hk) (Fin.init w) ≠ 0 :=
      left_ne_zero_of_mul hne
    have h2 : roundProb L M πE ⟨k, hk⟩ (Fin.init w) (w (Fin.last k)) ≠ 0 :=
      right_ne_zero_of_mul hne
    refine Fin.lastCases ?_ ?_ r
    · by_contra hneq
      apply h2
      simp [roundProb, hneq]
    · intro r'
      exact transcriptProbAux_consistent L M πE k (Nat.le_of_succ_le hk) (Fin.init w) h1 r'

lemma transcriptProbAux_prefix_marginal {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A]
    {H N : ℕ} (L : BehavLearner S A H N) (M : FiniteMDP S A) (πE : S → A)
    (k : ℕ) (hk : k ≤ N) (f : Transcript S A H k → ℝ) :
    ∀ (m : ℕ) (hm : m ≤ N) (hkm : k ≤ m),
      ∑ w : Transcript S A H m,
        transcriptProbAux L M πE m hm w * f (prefixTranscript w k hkm) =
      ∑ w_k : Transcript S A H k, transcriptProbAux L M πE k hk w_k * f w_k
  | 0, _, hkm => by
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkm
    subst hk0
    rfl
  | m + 1, hm, hkm => by
    by_cases heq : k = m + 1
    · subst heq
      rfl
    · have hkm' : k ≤ m := by omega
      have hpref : ∀ w : Transcript S A H (m + 1),
          prefixTranscript w k hkm = prefixTranscript (Fin.init w) k hkm' := fun _ => rfl
      simp_rw [hpref]
      rw [transcriptProbAux_sum_peel L M πE hm (fun w => f (prefixTranscript w k hkm'))]
      exact transcriptProbAux_prefix_marginal L M πE k hk f m (Nat.le_of_succ_le hm) hkm'

lemma transcriptProb_prefix_marginal {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A]
    {H N : ℕ} (L : BehavLearner S A H N) (M : FiniteMDP S A) (πE : S → A)
    (k : ℕ) (hk : k ≤ N) (f : Transcript S A H k → ℝ) :
    ∑ w : Transcript S A H N, transcriptProb L M πE w * f (prefixTranscript w k hk) =
      ∑ w_k : Transcript S A H k, transcriptProbAux L M πE k hk w_k * f w_k :=
  transcriptProbAux_prefix_marginal L M πE k hk f N le_rfl hk

lemma transcriptProb_init_marginal {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A]
    {H N : ℕ} (L : BehavLearner S A (H + 1) N) (M : FiniteMDP S A) (πE : S → A)
    (t : Fin N) (f : S → ℝ) :
    ∑ w : Transcript S A (H + 1) N, transcriptProb L M πE w * f ((w t).1 0).1 =
      ∑ s : S, M.P0.prob s * f s := by
  have h1 : ∀ w : Transcript S A (H + 1) N,
      f ((w t).1 0).1 = f ((prefixTranscript w (t.1 + 1) t.2 (Fin.last t.1)).1 0).1 := fun _ => rfl
  simp_rw [h1]
  rw [transcriptProb_prefix_marginal L M πE (t.1 + 1) t.2
    (fun w' => f ((w' (Fin.last t.1)).1 0).1)]
  rw [← Fintype.sum_equiv (snocEquiv (RoundObs S A (H + 1)) t.1) _ _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  simp_rw [transcriptProbAux_snoc, snocEquiv_last]
  have hround : ∀ w_t : Transcript S A (H + 1) t.1,
      ∑ obs : RoundObs S A (H + 1), roundProb L M πE t w_t obs * f (obs.1 0).1 =
        ∑ s : S, M.P0.prob s * f s := by
    intro w_t
    rw [Fintype.sum_prod_type]
    calc ∑ z : Rollout S A (H + 1), ∑ hy : Fin (H + 1) × A,
            roundProb L M πE t w_t (z, hy) * f (z 0).1
        = ∑ z : Rollout S A (H + 1), ∑ h : Fin (H + 1), ∑ y : A,
            rolloutProb M (L.behavior t w_t) z * (L.query t w_t z).prob h *
              (if y = πE (z h).1 then 1 else 0) * f (z 0).1 :=
          Finset.sum_congr rfl fun z _ => Fintype.sum_prod_type _
      _ = ∑ z : Rollout S A (H + 1), ∑ h : Fin (H + 1),
            rolloutProb M (L.behavior t w_t) z * (L.query t w_t z).prob h * f (z 0).1 := by
          refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun h _ => ?_
          have h2 : ∀ y : A,
              rolloutProb M (L.behavior t w_t) z * (L.query t w_t z).prob h *
                (if y = πE (z h).1 then 1 else 0) * f (z 0).1 =
              (rolloutProb M (L.behavior t w_t) z * (L.query t w_t z).prob h * f (z 0).1) *
                (if y = πE (z h).1 then 1 else 0) := fun y => by ring
          simp_rw [h2]
          rw [← Finset.mul_sum]
          simp
      _ = ∑ z : Rollout S A (H + 1), rolloutProb M (L.behavior t w_t) z * f (z 0).1 := by
          refine Finset.sum_congr rfl fun z _ => ?_
          have h2 : ∀ h : Fin (H + 1),
              rolloutProb M (L.behavior t w_t) z * (L.query t w_t z).prob h * f (z 0).1 =
              (rolloutProb M (L.behavior t w_t) z * f (z 0).1) * (L.query t w_t z).prob h :=
            fun h => by ring
          simp_rw [h2]
          rw [← Finset.mul_sum, (L.query t w_t z).sum_eq_one, mul_one]
      _ = ∑ s : S, M.P0.prob s * f s := rolloutProb_init_marginal M (L.behavior t w_t) f
  calc ∑ w_t : Transcript S A (H + 1) t.1, ∑ obs : RoundObs S A (H + 1),
        transcriptProbAux L M πE t.1 (Nat.le_of_succ_le t.2) w_t *
          roundProb L M πE ⟨t.1, t.2⟩ w_t obs * f (obs.1 0).1
      = ∑ w_t : Transcript S A (H + 1) t.1,
          transcriptProbAux L M πE t.1 (Nat.le_of_succ_le t.2) w_t *
            ∑ obs : RoundObs S A (H + 1), roundProb L M πE t w_t obs * f (obs.1 0).1 := by
        refine Finset.sum_congr rfl fun w_t _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun obs _ => by ring
    _ = (∑ w_t : Transcript S A (H + 1) t.1,
          transcriptProbAux L M πE t.1 (Nat.le_of_succ_le t.2) w_t) *
          ∑ s : S, M.P0.prob s * f s := by
        simp_rw [hround]
        rw [← Finset.sum_mul]
    _ = ∑ s : S, M.P0.prob s * f s := by
        rw [transcriptProbAux_sum_eq_one, one_mul]

-- Expected imitation gap for behavioral and general protocol learners.
def behavExpectedGap {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A] {H N : ℕ}
    (L : BehavLearner S A H N) (M : FiniteMDP S A) (πE : S → A) : ℝ :=
  ∑ w : Transcript S A H N,
    transcriptProb L M πE w * (JDet M H πE - JDeploy M H (L.output w))

def expectedGap {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A] {H N : ℕ}
    (L : ProtocolLearner S A H N) (M : FiniteMDP S A) (πE : S → A) : ℝ :=
  ∑ i : Fin L.nSeed, L.seedDist.prob i * behavExpectedGap (L.learner i) M πE

lemma expectedGap_ofBehav {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A] {H N : ℕ}
    (L : BehavLearner S A H N) (M : FiniteMDP S A) (πE : S → A) :
    expectedGap (ProtocolLearner.ofBehav L) M πE = behavExpectedGap L M πE := by
  simp [expectedGap, ProtocolLearner.ofBehav, FinDist.point]

lemma behavExpectedGap_le_H {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A] {H N : ℕ}
    (L : BehavLearner S A H N) (M : FiniteMDP S A) (πE : S → A) :
    behavExpectedGap L M πE ≤ (H : ℝ) := by
  calc behavExpectedGap L M πE
      ≤ ∑ w : Transcript S A H N, transcriptProb L M πE w * (H : ℝ) := by
        refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_
          (transcriptProbAux_nonneg L M πE N le_rfl w)
        unfold JDet
        linarith [JMarkov_le_H M H (MarkovPolicy.ofDet H πE), JDeploy_nonneg M H (L.output w)]
    _ = (∑ w : Transcript S A H N, transcriptProb L M πE w) * (H : ℝ) := (Finset.sum_mul _ _ _).symm
    _ = (H : ℝ) := by rw [transcriptProb_sum_eq_one, one_mul]

lemma neg_H_le_behavExpectedGap {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A] {H N : ℕ}
    (L : BehavLearner S A H N) (M : FiniteMDP S A) (πE : S → A) :
    -(H : ℝ) ≤ behavExpectedGap L M πE := by
  calc -(H : ℝ)
      = (∑ w : Transcript S A H N, transcriptProb L M πE w) * (-(H : ℝ)) := by
        rw [transcriptProb_sum_eq_one, one_mul]
    _ = ∑ w : Transcript S A H N, transcriptProb L M πE w * (-(H : ℝ)) := Finset.sum_mul _ _ _
    _ ≤ behavExpectedGap L M πE := by
        refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_
          (transcriptProbAux_nonneg L M πE N le_rfl w)
        unfold JDet
        linarith [JMarkov_nonneg M H (MarkovPolicy.ofDet H πE), JDeploy_le_H M H (L.output w)]

lemma expectedGap_le_H {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A] {H N : ℕ}
    (L : ProtocolLearner S A H N) (M : FiniteMDP S A) (πE : S → A) :
    expectedGap L M πE ≤ (H : ℝ) := by
  calc expectedGap L M πE
      ≤ ∑ i : Fin L.nSeed, L.seedDist.prob i * (H : ℝ) :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (behavExpectedGap_le_H (L.learner i) M πE) (L.seedDist.nonneg i)
    _ = (∑ i : Fin L.nSeed, L.seedDist.prob i) * (H : ℝ) := (Finset.sum_mul _ _ _).symm
    _ = (H : ℝ) := by rw [L.seedDist.sum_eq_one, one_mul]

lemma neg_H_le_expectedGap {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A] {H N : ℕ}
    (L : ProtocolLearner S A H N) (M : FiniteMDP S A) (πE : S → A) :
    -(H : ℝ) ≤ expectedGap L M πE := by
  calc -(H : ℝ)
      = (∑ i : Fin L.nSeed, L.seedDist.prob i) * (-(H : ℝ)) := by
        rw [L.seedDist.sum_eq_one, one_mul]
    _ = ∑ i : Fin L.nSeed, L.seedDist.prob i * (-(H : ℝ)) := Finset.sum_mul _ _ _
    _ ≤ expectedGap L M πE :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (neg_H_le_behavExpectedGap (L.learner i) M πE)
            (L.seedDist.nonneg i)

-- Admissible instances, global learners receiving (nS, nA, ℬ), and minimax risk.
structure AdmissibleInstance (H B : ℕ) (μ : ℝ) where
  nS : ℕ
  nA : ℕ
  M : FiniteMDP (Fin nS) (Fin nA)
  ℬ : Finset (Fin nS → Fin nA)
  πE : Fin nS → Fin nA
  hCard : ℬ.card = B
  hMem : πE ∈ ℬ
  hRec : Recoverable M H πE μ

abbrev GlobalLearner (N H B : ℕ) :=
  ∀ (nS nA : ℕ) (ℬ : Finset (Fin nS → Fin nA)), ℬ.card = B →
    ProtocolLearner (Fin nS) (Fin nA) H N

def worstCaseRisk (N H B : ℕ) (μ : ℝ) (Alg : GlobalLearner N H B) : ℝ :=
  sSup { r : ℝ | ∃ inst : AdmissibleInstance H B μ,
    r = expectedGap (Alg inst.nS inst.nA inst.ℬ inst.hCard) inst.M inst.πE }

def minimaxRisk (N H B : ℕ) (μ : ℝ) : ℝ :=
  sInf { R : ℝ | ∃ Alg : GlobalLearner N H B, R = worstCaseRisk N H B μ Alg }

-- Master tower-expectation potential lemma unifying Propositions 1, 2, and 3.
theorem version_space_potential_bound {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A]
    {H N : ℕ} (hN : 0 < N)
    (L : BehavLearner S A H N) (M : FiniteMDP S A) (πE : S → A)
    (pol : (t : Fin N) → Transcript S A H t.1 → (S → A))
    (hout : ∀ w : Transcript S A H N,
      L.output w = DeployPolicy.uniformOfDet H N hN (fun t => pol t (prefixTranscript w t.1 (Nat.le_of_lt t.2))))
    (δ : (t : Fin N) → Transcript S A H (t.1 + 1) → ℝ)
    (C K : ℝ) (hC : 0 ≤ C)
    (hstep : ∀ (t : Fin N) (w_t : Transcript S A H t.1),
      (∀ r : Fin t.1, (w_t r).2.2 = πE ((w_t r).1 (w_t r).2.1).1) →
      JDet M H πE - JDet M H (pol t w_t) ≤
        C * ∑ obs : RoundObs S A H,
          roundProb L M πE t w_t obs * δ t (snocEquiv (RoundObs S A H) t.1 (w_t, obs)))
    (hbudget : ∀ w : Transcript S A H N,
      (∀ r : Fin N, (w r).2.2 = πE ((w r).1 (w r).2.1).1) →
      ∑ t : Fin N, δ t (prefixTranscript w (t.1 + 1) t.2) ≤ K) :
    behavExpectedGap L M πE ≤ C * K / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hgap_eq : behavExpectedGap L M πE =
      (1 / (N : ℝ)) * ∑ t : Fin N,
        ∑ w_t : Transcript S A H t.1,
          transcriptProbAux L M πE t.1 (Nat.le_of_lt t.2) w_t *
            (JDet M H πE - JDet M H (pol t w_t)) := by
    unfold behavExpectedGap
    have hout_gap : ∀ w : Transcript S A H N,
        JDet M H πE - JDeploy M H (L.output w) =
          (1 / (N : ℝ)) * ∑ t : Fin N,
            (JDet M H πE - JDet M H (pol t (prefixTranscript w t.1 (Nat.le_of_lt t.2)))) := by
      intro w
      rw [hout w, JDeploy_uniformOfDet, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hNpos.ne']
    simp_rw [hout_gap]
    calc ∑ w : Transcript S A H N,
          transcriptProb L M πE w *
            ((1 / (N : ℝ)) * ∑ t : Fin N,
              (JDet M H πE - JDet M H (pol t (prefixTranscript w t.1 (Nat.le_of_lt t.2)))))
        = (1 / (N : ℝ)) * ∑ w : Transcript S A H N, ∑ t : Fin N,
            transcriptProb L M πE w *
              (JDet M H πE - JDet M H (pol t (prefixTranscript w t.1 (Nat.le_of_lt t.2)))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          calc transcriptProb L M πE w * ((1 / (N : ℝ)) * ∑ t : Fin N,
                  (JDet M H πE - JDet M H (pol t (prefixTranscript w t.1 (Nat.le_of_lt t.2)))))
              = (1 / (N : ℝ)) * (transcriptProb L M πE w * ∑ t : Fin N,
                  (JDet M H πE - JDet M H (pol t (prefixTranscript w t.1 (Nat.le_of_lt t.2))))) := by
                ring
            _ = (1 / (N : ℝ)) * ∑ t : Fin N, transcriptProb L M πE w *
                  (JDet M H πE - JDet M H (pol t (prefixTranscript w t.1 (Nat.le_of_lt t.2)))) := by
                rw [Finset.mul_sum]
      _ = (1 / (N : ℝ)) * ∑ t : Fin N, ∑ w : Transcript S A H N,
            transcriptProb L M πE w *
              (JDet M H πE - JDet M H (pol t (prefixTranscript w t.1 (Nat.le_of_lt t.2)))) := by
          rw [Finset.sum_comm]
      _ = (1 / (N : ℝ)) * ∑ t : Fin N, ∑ w_t : Transcript S A H t.1,
            transcriptProbAux L M πE t.1 (Nat.le_of_lt t.2) w_t *
              (JDet M H πE - JDet M H (pol t w_t)) := by
          congr 1
          refine Finset.sum_congr rfl fun t _ => ?_
          exact transcriptProb_prefix_marginal L M πE t.1 (Nat.le_of_lt t.2)
            (fun w_t => JDet M H πE - JDet M H (pol t w_t))
  rw [hgap_eq]
  have hround_le : ∀ t : Fin N,
      ∑ w_t : Transcript S A H t.1,
        transcriptProbAux L M πE t.1 (Nat.le_of_lt t.2) w_t *
          (JDet M H πE - JDet M H (pol t w_t)) ≤
      C * ∑ w : Transcript S A H N,
        transcriptProb L M πE w * δ t (prefixTranscript w (t.1 + 1) t.2) := by
    intro t
    calc ∑ w_t : Transcript S A H t.1,
          transcriptProbAux L M πE t.1 (Nat.le_of_lt t.2) w_t *
            (JDet M H πE - JDet M H (pol t w_t))
        ≤ ∑ w_t : Transcript S A H t.1,
            transcriptProbAux L M πE t.1 (Nat.le_of_lt t.2) w_t *
              (C * ∑ obs : RoundObs S A H,
                roundProb L M πE t w_t obs * δ t (snocEquiv (RoundObs S A H) t.1 (w_t, obs))) := by
          refine Finset.sum_le_sum fun w_t _ => ?_
          by_cases h0 : transcriptProbAux L M πE t.1 (Nat.le_of_lt t.2) w_t = 0
          · simp [h0]
          · refine mul_le_mul_of_nonneg_left ?_
              (transcriptProbAux_nonneg L M πE t.1 (Nat.le_of_lt t.2) w_t)
            exact hstep t w_t (transcriptProbAux_consistent L M πE t.1 (Nat.le_of_lt t.2) w_t h0)
      _ = C * ∑ w_t : Transcript S A H t.1, ∑ obs : RoundObs S A H,
            transcriptProbAux L M πE (t.1 + 1) t.2 (snocEquiv (RoundObs S A H) t.1 (w_t, obs)) *
              δ t (snocEquiv (RoundObs S A H) t.1 (w_t, obs)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w_t _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun obs _ => ?_
          rw [transcriptProbAux_snoc L M πE t.2 (w_t, obs)]
          ring
      _ = C * ∑ w1 : Transcript S A H (t.1 + 1),
            transcriptProbAux L M πE (t.1 + 1) t.2 w1 * δ t w1 := by
          congr 1
          rw [← Fintype.sum_prod_type (f := fun p : Transcript S A H t.1 × RoundObs S A H =>
            transcriptProbAux L M πE (t.1 + 1) t.2 (snocEquiv (RoundObs S A H) t.1 p) *
              δ t (snocEquiv (RoundObs S A H) t.1 p))]
          exact Fintype.sum_equiv (snocEquiv (RoundObs S A H) t.1) _ _ (fun _ => rfl)
      _ = C * ∑ w : Transcript S A H N,
            transcriptProb L M πE w * δ t (prefixTranscript w (t.1 + 1) t.2) := by
          congr 1
          exact (transcriptProb_prefix_marginal L M πE (t.1 + 1) t.2 (δ t)).symm
  have hsum_le : ∑ t : Fin N,
      ∑ w_t : Transcript S A H t.1,
        transcriptProbAux L M πE t.1 (Nat.le_of_lt t.2) w_t *
          (JDet M H πE - JDet M H (pol t w_t)) ≤ C * K := by
    calc ∑ t : Fin N,
          ∑ w_t : Transcript S A H t.1,
            transcriptProbAux L M πE t.1 (Nat.le_of_lt t.2) w_t *
              (JDet M H πE - JDet M H (pol t w_t))
        ≤ ∑ t : Fin N, C * ∑ w : Transcript S A H N,
            transcriptProb L M πE w * δ t (prefixTranscript w (t.1 + 1) t.2) :=
          Finset.sum_le_sum fun t _ => hround_le t
      _ = C * ∑ w : Transcript S A H N, transcriptProb L M πE w *
            ∑ t : Fin N, δ t (prefixTranscript w (t.1 + 1) t.2) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun w _ => (Finset.mul_sum _ _ _).symm
      _ ≤ C * ∑ w : Transcript S A H N, transcriptProb L M πE w * K := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => ?_) hC
          by_cases h0 : transcriptProb L M πE w = 0
          · simp [h0]
          · refine mul_le_mul_of_nonneg_left ?_ (transcriptProbAux_nonneg L M πE N le_rfl w)
            exact hbudget w (transcriptProbAux_consistent L M πE N le_rfl w h0)
      _ = C * K := by
          rw [← Finset.sum_mul, transcriptProb_sum_eq_one, one_mul]
  calc (1 / (N : ℝ)) * ∑ t : Fin N,
        ∑ w_t : Transcript S A H t.1,
          transcriptProbAux L M πE t.1 (Nat.le_of_lt t.2) w_t *
            (JDet M H πE - JDet M H (pol t w_t))
      ≤ (1 / (N : ℝ)) * (C * K) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = C * K / (N : ℝ) := by ring

-- Section 4: Version space, majority vote properties (P1)-(P3),
-- Algorithms 1, 2, 3, elementary real inequalities, and upper bound <= 4 * Psi.

lemma nonempty_of_card_ge_two {nS nA B : ℕ}
    (ℬ : Finset (Fin nS → Fin nA)) (hCard : ℬ.card = B) (hB : 2 ≤ B) :
    0 < nS ∧ 0 < nA := by
  have hle : B ≤ Fintype.card (Fin nS → Fin nA) := by
    rw [← hCard]
    exact Finset.card_le_univ ℬ
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hle
  constructor
  · by_contra h0
    have hnS : nS = 0 := by omega
    subst hnS
    simp at hle
    omega
  · by_contra h0
    have hnA : nA = 0 := by omega
    subst hnA
    by_cases hnS : nS = 0
    · subst hnS; simp at hle; omega
    · rw [zero_pow hnS] at hle; omega

def versionSpace {S A : Type*} [DecidableEq A] {H t : ℕ}
    (ℬ : Finset (S → A)) (w : Transcript S A H t) : Finset (S → A) :=
  ℬ.filter fun π => ∀ r : Fin t, π ((w r).1 (w r).2.1).1 = (w r).2.2

lemma versionSpace_zero {S A : Type*} [DecidableEq A] {H : ℕ}
    (ℬ : Finset (S → A)) (w : Transcript S A H 0) :
    versionSpace ℬ w = ℬ := by
  ext π
  simp [versionSpace]

lemma versionSpace_snoc {S A : Type*} [DecidableEq A] {H t : ℕ}
    (ℬ : Finset (S → A)) (w : Transcript S A H t) (obs : RoundObs S A H) :
    versionSpace ℬ (snocEquiv (RoundObs S A H) t (w, obs)) =
      (versionSpace ℬ w).filter fun π => π (obs.1 obs.2.1).1 = obs.2.2 := by
  ext π
  simp only [versionSpace, Finset.mem_filter]
  constructor
  · rintro ⟨hmem, hall⟩
    refine ⟨⟨hmem, fun r => ?_⟩, ?_⟩
    · have h := hall r.castSucc
      rwa [snocEquiv_castSucc] at h
    · have h := hall (Fin.last t)
      rwa [snocEquiv_last] at h
  · rintro ⟨⟨hmem, hall⟩, hlast⟩
    refine ⟨hmem, fun r => ?_⟩
    refine Fin.lastCases ?_ ?_ r
    · rw [snocEquiv_last]; exact hlast
    · intro r'; rw [snocEquiv_castSucc]; exact hall r'

lemma prefixTranscript_succ_eq_snoc {S A : Type*} {H N : ℕ}
    (w : Transcript S A H N) (t : Fin N) :
    prefixTranscript w (t.1 + 1) t.2 =
      snocEquiv (RoundObs S A H) t.1 (prefixTranscript w t.1 (Nat.le_of_lt t.2), w t) := by
  funext r
  refine Fin.lastCases ?_ ?_ r
  · rw [snocEquiv_last]; rfl
  · intro r'; rw [snocEquiv_castSucc]; rfl

lemma mem_versionSpace_of_consistent {S A : Type*} [DecidableEq A] {H t : ℕ}
    (ℬ : Finset (S → A)) (πE : S → A) (hMem : πE ∈ ℬ)
    (w : Transcript S A H t)
    (hcons : ∀ r : Fin t, (w r).2.2 = πE ((w r).1 (w r).2.1).1) :
    πE ∈ versionSpace ℬ w := by
  simp only [versionSpace, Finset.mem_filter]
  exact ⟨hMem, fun r => (hcons r).symm⟩

lemma telescope_fin_sum (N : ℕ) (f : ℕ → ℝ) :
    ∑ t : Fin N, (f t.1 - f (t.1 + 1)) = f 0 - f N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last]
    rw [ih]
    ring

-- Algorithm 1: First-disagreement version-space elimination.
def pickPolicy {S A : Type*} (ℬ V : Finset (S → A)) (hℬ : ℬ.Nonempty) : S → A :=
  if hV : V.Nonempty then Classical.choose hV else Classical.choose hℬ

lemma pickPolicy_mem {S A : Type*} (ℬ V : Finset (S → A)) (hℬ : ℬ.Nonempty) (hV : V.Nonempty) :
    pickPolicy ℬ V hℬ ∈ V := by
  unfold pickPolicy
  rw [dif_pos hV]
  exact Classical.choose_spec hV

abbrev disagreePred {S A : Type*} (V : Finset (S → A)) (s : S) : Prop :=
  ∃ π ∈ V, ∃ π' ∈ V, π s ≠ π' s

def alg1Query {S A : Type*} [DecidableEq A] (H : ℕ) (hH : 0 < H)
    (V : Finset (S → A)) (z : Rollout S A H) : Fin H :=
  if hex : ∃ h : Fin H, disagreePred V (z h).1 then
    (Finset.univ.filter fun h : Fin H => disagreePred V (z h).1).min'
      (by obtain ⟨h, hh⟩ := hex; exact ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ h, hh⟩⟩)
  else ⟨0, hH⟩

lemma alg1Query_disagree_iff {S A : Type*} [DecidableEq A] {H : ℕ} (hH : 0 < H)
    (V : Finset (S → A)) (z : Rollout S A H) :
    disagreePred V (z (alg1Query H hH V z)).1 ↔ ∃ h : Fin H, disagreePred V (z h).1 := by
  constructor
  · intro h; exact ⟨alg1Query H hH V z, h⟩
  · intro hex
    unfold alg1Query
    rw [dif_pos hex]
    have hmem := Finset.min'_mem (Finset.univ.filter fun h : Fin H => disagreePred V (z h).1)
      (by obtain ⟨h, hh⟩ := hex; exact ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ h, hh⟩⟩)
    exact (Finset.mem_filter.mp hmem).2

def alg1Behav {S A : Type*} [Fintype A] [DecidableEq A]
    (H N : ℕ) (hH : 0 < H) (hN : 0 < N)
    (ℬ : Finset (S → A)) (hℬ : ℬ.Nonempty) : BehavLearner S A H N where
  behavior _ w_t := HistoryPolicy.ofDet H (pickPolicy ℬ (versionSpace ℬ w_t) hℬ)
  query _ w_t z := FinDist.point (alg1Query H hH (versionSpace ℬ w_t) z)
  output w := DeployPolicy.uniformOfDet H N hN
    (fun t => pickPolicy ℬ (versionSpace ℬ (prefixTranscript w t.1 (Nat.le_of_lt t.2))) hℬ)

theorem prop1_alg1_bound {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A]
    (M : FiniteMDP S A) (H N B : ℕ) (μ : ℝ)
    (hH : 0 < H) (hN : 0 < N) (ℬ : Finset (S → A)) (πE : S → A)
    (hCard : ℬ.card = B) (hMem : πE ∈ ℬ) (hRec : Recoverable M H πE μ) :
    behavExpectedGap (alg1Behav H N hH hN ℬ ⟨πE, hMem⟩) M πE ≤
      min (H : ℝ) ((H : ℝ) * ((B : ℝ) - 1) / (N : ℝ)) := by
  have hℬ : ℬ.Nonempty := ⟨πE, hMem⟩
  apply le_min (behavExpectedGap_le_H _ M πE)
  let L := alg1Behav H N hH hN ℬ hℬ
  let pol : (t : Fin N) → Transcript S A H t.1 → (S → A) :=
    fun _ w_t => pickPolicy ℬ (versionSpace ℬ w_t) hℬ
  let δ : (t : Fin N) → Transcript S A H (t.1 + 1) → ℝ :=
    fun t w1 =>
      if disagreePred (versionSpace ℬ (Fin.init w1))
          ((w1 (Fin.last t.1)).1 (w1 (Fin.last t.1)).2.1).1
      then 1 else 0
  refine version_space_potential_bound hN L M πE pol (fun _ => rfl) δ (H : ℝ) ((B : ℝ) - 1)
    (Nat.cast_nonneg H) ?_ ?_
  · intro t w_t hcons
    set V := versionSpace ℬ w_t
    have hπE : πE ∈ V := mem_versionSpace_of_consistent ℬ πE hMem w_t hcons
    have hπt : pol t w_t ∈ V := pickPolicy_mem ℬ V hℬ ⟨πE, hπE⟩
    have hpdl := pdl_first_disagreement M H (pol t w_t) πE μ hRec
    have hrhs : ∑ obs : RoundObs S A H,
          roundProb L M πE t w_t obs * δ t (snocEquiv (RoundObs S A H) t.1 (w_t, obs)) =
        ∑ τ : Fin H → S, stateRolloutProb M (pol t w_t) τ *
          if ∃ h : Fin H, disagreePred V (τ h) then (1 : ℝ) else 0 := by
      have hδ : ∀ obs : RoundObs S A H,
          δ t (snocEquiv (RoundObs S A H) t.1 (w_t, obs)) =
            if disagreePred V (obs.1 obs.2.1).1 then (1 : ℝ) else 0 := fun obs => by
        dsimp only [δ]
        have h1 : Fin.init (snocEquiv (RoundObs S A H) t.1 (w_t, obs)) = w_t := by simp [snocEquiv]
        have h2 : snocEquiv (RoundObs S A H) t.1 (w_t, obs) (Fin.last t.1) = obs :=
          snocEquiv_last (w_t, obs)
        rw [h1, h2]
      simp_rw [hδ]
      rw [Fintype.sum_prod_type]
      calc ∑ z : Rollout S A H, ∑ hy : Fin H × A,
            roundProb L M πE t w_t (z, hy) *
              (if disagreePred V (z hy.1).1 then (1 : ℝ) else 0)
          = ∑ z : Rollout S A H, ∑ h : Fin H, ∑ y : A,
              rolloutProb M (HistoryPolicy.ofDet H (pol t w_t)) z *
                (FinDist.point (alg1Query H hH V z)).prob h *
                (if y = πE (z h).1 then (1 : ℝ) else 0) *
                (if disagreePred V (z h).1 then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun z _ => Fintype.sum_prod_type _
        _ = ∑ z : Rollout S A H, ∑ h : Fin H,
              rolloutProb M (HistoryPolicy.ofDet H (pol t w_t)) z *
                (FinDist.point (alg1Query H hH V z)).prob h *
                (if disagreePred V (z h).1 then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun h _ => ?_
            have h3 : ∀ y : A,
                rolloutProb M (HistoryPolicy.ofDet H (pol t w_t)) z *
                  (FinDist.point (alg1Query H hH V z)).prob h *
                  (if y = πE (z h).1 then (1 : ℝ) else 0) *
                  (if disagreePred V (z h).1 then (1 : ℝ) else 0) =
                (rolloutProb M (HistoryPolicy.ofDet H (pol t w_t)) z *
                  (FinDist.point (alg1Query H hH V z)).prob h *
                  (if disagreePred V (z h).1 then (1 : ℝ) else 0)) *
                  (if y = πE (z h).1 then (1 : ℝ) else 0) := fun _ => by ring
            simp_rw [h3]
            rw [← Finset.mul_sum]
            simp
        _ = ∑ z : Rollout S A H,
              rolloutProb M (HistoryPolicy.ofDet H (pol t w_t)) z *
                (if ∃ h' : Fin H, disagreePred V (z h').1 then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun z _ => ?_
            have h3 : ∀ h : Fin H,
                rolloutProb M (HistoryPolicy.ofDet H (pol t w_t)) z *
                  (FinDist.point (alg1Query H hH V z)).prob h *
                  (if disagreePred V (z h).1 then (1 : ℝ) else 0) =
                (FinDist.point (alg1Query H hH V z)).prob h *
                  (rolloutProb M (HistoryPolicy.ofDet H (pol t w_t)) z *
                    (if disagreePred V (z h).1 then (1 : ℝ) else 0)) := fun _ => by ring
            simp_rw [h3]
            rw [FinDist.sum_point_mul]
            congr 1
            simp only [alg1Query_disagree_iff hH V z]
        _ = ∑ τ : Fin H → S, stateRolloutProb M (pol t w_t) τ *
              if ∃ h : Fin H, disagreePred V (τ h) then (1 : ℝ) else 0 :=
            rolloutProb_ofDet_sum M (pol t w_t)
              (fun τ => if ∃ h : Fin H, disagreePred V (τ h) then (1 : ℝ) else 0)
    rw [hrhs]
    refine le_trans hpdl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ _ => ?_)
      (Nat.cast_nonneg H))
    have hp := stateRolloutProb_nonneg M (pol t w_t) τ
    by_cases hex1 : ∃ h : Fin H, pol t w_t (τ h) ≠ πE (τ h)
    · have hex2 : ∃ h : Fin H, disagreePred V (τ h) := by
        obtain ⟨h, hh⟩ := hex1
        exact ⟨h, pol t w_t, hπt, πE, hπE, hh⟩
      rw [if_pos hex1, if_pos hex2, mul_one]
    · rw [if_neg hex1]
      split_ifs
      · linarith
      · simp
  · intro w hcons
    let f : ℕ → ℝ := fun k =>
      if hk : k ≤ N then ((versionSpace ℬ (prefixTranscript w k hk)).card : ℝ) else 0
    have hstep_dec : ∀ t : Fin N, δ t (prefixTranscript w (t.1 + 1) t.2) ≤ f t.1 - f (t.1 + 1) := by
      intro t
      have ht0 : t.1 ≤ N := Nat.le_of_lt t.2
      have ht1 : t.1 + 1 ≤ N := t.2
      have hVeq : versionSpace ℬ (prefixTranscript w (t.1 + 1) ht1) =
          (versionSpace ℬ (prefixTranscript w t.1 ht0)).filter
            (fun π => π ((w t).1 (w t).2.1).1 = (w t).2.2) := by
        rw [prefixTranscript_succ_eq_snoc, versionSpace_snoc]
      have hcard_le : (versionSpace ℬ (prefixTranscript w (t.1 + 1) ht1)).card ≤
          (versionSpace ℬ (prefixTranscript w t.1 ht0)).card := by
        rw [hVeq]
        exact Finset.card_filter_le _ _
      simp only [f, dif_pos ht0, dif_pos ht1]
      dsimp only [δ]
      have hinit : Fin.init (prefixTranscript w (t.1 + 1) t.2) = prefixTranscript w t.1 ht0 := rfl
      have hlast : prefixTranscript w (t.1 + 1) t.2 (Fin.last t.1) = w t := rfl
      rw [hinit, hlast]
      by_cases hdis : disagreePred (versionSpace ℬ (prefixTranscript w t.1 ht0)) ((w t).1 (w t).2.1).1
      · rw [if_pos hdis]
        obtain ⟨π₁, hπ₁, π₂, hπ₂, hne⟩ := hdis
        have hlt_card : (versionSpace ℬ (prefixTranscript w (t.1 + 1) ht1)).card <
            (versionSpace ℬ (prefixTranscript w t.1 ht0)).card := by
          rw [hVeq]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
          have h1 : π₁ ((w t).1 (w t).2.1).1 = (w t).2.2 := by
            have hm : π₁ ∈ (versionSpace ℬ (prefixTranscript w t.1 ht0)).filter
                (fun π => π ((w t).1 (w t).2.1).1 = (w t).2.2) := by rwa [heq]
            exact (Finset.mem_filter.mp hm).2
          have h2 : π₂ ((w t).1 (w t).2.1).1 = (w t).2.2 := by
            have hm : π₂ ∈ (versionSpace ℬ (prefixTranscript w t.1 ht0)).filter
                (fun π => π ((w t).1 (w t).2.1).1 = (w t).2.2) := by rwa [heq]
            exact (Finset.mem_filter.mp hm).2
          exact hne (h1.trans h2.symm)
        have hnat : (versionSpace ℬ (prefixTranscript w (t.1 + 1) ht1)).card + 1 ≤
            (versionSpace ℬ (prefixTranscript w t.1 ht0)).card := hlt_card
        have hreal : ((versionSpace ℬ (prefixTranscript w (t.1 + 1) ht1)).card : ℝ) + 1 ≤
            ((versionSpace ℬ (prefixTranscript w t.1 ht0)).card : ℝ) := by exact_mod_cast hnat
        linarith
      · rw [if_neg hdis]
        have : ((versionSpace ℬ (prefixTranscript w (t.1 + 1) ht1)).card : ℝ) ≤
            ((versionSpace ℬ (prefixTranscript w t.1 ht0)).card : ℝ) := by exact_mod_cast hcard_le
        linarith
    calc ∑ t : Fin N, δ t (prefixTranscript w (t.1 + 1) t.2)
        ≤ ∑ t : Fin N, (f t.1 - f (t.1 + 1)) := Finset.sum_le_sum fun t _ => hstep_dec t
      _ = f 0 - f N := telescope_fin_sum N f
      _ ≤ (B : ℝ) - 1 := by
        simp only [f, dif_pos (Nat.zero_le N), dif_pos le_rfl]
        have h0 : (versionSpace ℬ (prefixTranscript w 0 (Nat.zero_le N))).card = B := by
          rw [versionSpace_zero, hCard]
        have hN1 : 1 ≤ (versionSpace ℬ (prefixTranscript w N le_rfl)).card := by
          have hmem : πE ∈ versionSpace ℬ (prefixTranscript w N le_rfl) :=
            mem_versionSpace_of_consistent ℬ πE hMem _ hcons
          exact Finset.one_le_card.mpr ⟨πE, hmem⟩
        have hN1r : (1 : ℝ) ≤ ((versionSpace ℬ (prefixTranscript w N le_rfl)).card : ℝ) := by
          exact_mod_cast hN1
        rw [h0]
        linarith

-- Majority-vote policy and disagreement fraction properties (P1)-(P3).
def voteCount {S A : Type*} [DecidableEq A] (V : Finset (S → A)) (s : S) (a : A) : ℕ :=
  (V.filter fun π => π s = a).card

def majorityVote {S A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (V : Finset (S → A)) (s : S) : A :=
  Classical.choose (Finset.exists_max_image Finset.univ (voteCount V s) Finset.univ_nonempty)

lemma voteCount_le_majorityVote {S A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (V : Finset (S → A)) (s : S) (a : A) :
    voteCount V s a ≤ voteCount V s (majorityVote V s) :=
  (Classical.choose_spec
    (Finset.exists_max_image Finset.univ (voteCount V s) Finset.univ_nonempty)).2 a (Finset.mem_univ a)

def disagreeFrac {S A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (V : Finset (S → A)) (s : S) : ℝ :=
  1 - (voteCount V s (majorityVote V s) : ℝ) / (V.card : ℝ)

lemma voteCount_add_le_card {S A : Type*} [DecidableEq A]
    (V : Finset (S → A)) (s : S) {a₁ a₂ : A} (hne : a₁ ≠ a₂) :
    voteCount V s a₁ + voteCount V s a₂ ≤ V.card := by
  classical
  unfold voteCount
  have hdisj : Disjoint (V.filter fun π => π s = a₁) (V.filter fun π => π s = a₂) := by
    rw [Finset.disjoint_left]
    intro π h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [← Finset.card_union_of_disjoint hdisj]
  exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))

-- (P1) Unconditional shrinkage: q_t(s) <= ln |V_t| - ln |V_{t+1}|.
lemma majority_P1 {S A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (V : Finset (S → A)) (πE : S → A) (hMem : πE ∈ V) (s : S) :
    disagreeFrac V s ≤
      Real.log (V.card : ℝ) - Real.log ((V.filter fun π => π s = πE s).card : ℝ) := by
  have hVpos : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨πE, hMem⟩)
  have hnext_pos : (0 : ℝ) < ((V.filter fun π => π s = πE s).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨πE, Finset.mem_filter.mpr ⟨hMem, rfl⟩⟩)
  have hle_nat : (V.filter fun π => π s = πE s).card ≤ voteCount V s (majorityVote V s) :=
    voteCount_le_majorityVote V s (πE s)
  have hle : ((V.filter fun π => π s = πE s).card : ℝ) ≤
      (1 - disagreeFrac V s) * (V.card : ℝ) := by
    unfold disagreeFrac
    have : (1 - (1 - (voteCount V s (majorityVote V s) : ℝ) / (V.card : ℝ))) * (V.card : ℝ) =
        (voteCount V s (majorityVote V s) : ℝ) := by
      field_simp [hVpos.ne']
      ring
    rw [this]
    exact_mod_cast hle_nat
  have h1q_pos : 0 < 1 - disagreeFrac V s := by
    have : 0 < (1 - disagreeFrac V s) * (V.card : ℝ) := lt_of_lt_of_le hnext_pos hle
    exact pos_of_mul_pos_left this hVpos.le
  have hlog : Real.log ((V.filter fun π => π s = πE s).card : ℝ) ≤
      Real.log (1 - disagreeFrac V s) + Real.log (V.card : ℝ) := by
    rw [← Real.log_mul h1q_pos.ne' hVpos.ne']
    exact Real.log_le_log hnext_pos hle
  have hlog_sub : Real.log (1 - disagreeFrac V s) ≤ -disagreeFrac V s := by
    linarith [Real.log_le_sub_one_of_pos h1q_pos]
  linarith

-- (P2) Disagreement-weighted mistake shrinkage: if maj != πE, q > 0 and ln(1/q) <= Δ.
lemma majority_P2 {S A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (V : Finset (S → A)) (πE : S → A) (hMem : πE ∈ V) (s : S)
    (hne : majorityVote V s ≠ πE s) :
    0 < disagreeFrac V s ∧
      Real.log (1 / disagreeFrac V s) ≤
        Real.log (V.card : ℝ) - Real.log ((V.filter fun π => π s = πE s).card : ℝ) := by
  have hVpos : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨πE, hMem⟩)
  have hnext_pos : (0 : ℝ) < ((V.filter fun π => π s = πE s).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨πE, Finset.mem_filter.mpr ⟨hMem, rfl⟩⟩)
  have hsum_le : voteCount V s (majorityVote V s) + (V.filter fun π => π s = πE s).card ≤ V.card :=
    voteCount_add_le_card V s hne
  have hle : ((V.filter fun π => π s = πE s).card : ℝ) ≤ disagreeFrac V s * (V.card : ℝ) := by
    unfold disagreeFrac
    have hcast : (voteCount V s (majorityVote V s) : ℝ) +
        ((V.filter fun π => π s = πE s).card : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hsum_le
    have hmul : (1 - (voteCount V s (majorityVote V s) : ℝ) / (V.card : ℝ)) * (V.card : ℝ) =
        (V.card : ℝ) - (voteCount V s (majorityVote V s) : ℝ) := by field_simp [hVpos.ne']
    rw [hmul]
    linarith
  have hqpos : 0 < disagreeFrac V s := by
    have : 0 < disagreeFrac V s * (V.card : ℝ) := lt_of_lt_of_le hnext_pos hle
    exact pos_of_mul_pos_left this hVpos.le
  refine ⟨hqpos, ?_⟩
  have hlog : Real.log ((V.filter fun π => π s = πE s).card : ℝ) ≤
      Real.log (disagreeFrac V s) + Real.log (V.card : ℝ) := by
    rw [← Real.log_mul hqpos.ne' hVpos.ne']
    exact Real.log_le_log hnext_pos hle
  rw [one_div, Real.log_inv]
  linarith

-- (P3) Halving on mistake: if maj != πE, 2 * |V_{t+1}| <= |V_t|.
lemma majority_P3 {S A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (V : Finset (S → A)) (πE : S → A) (s : S)
    (hne : majorityVote V s ≠ πE s) :
    2 * (V.filter fun π => π s = πE s).card ≤ V.card := by
  have h1 : (V.filter fun π => π s = πE s).card ≤ voteCount V s (majorityVote V s) :=
    voteCount_le_majorityVote V s (πE s)
  have h2 : voteCount V s (majorityVote V s) + (V.filter fun π => π s = πE s).card ≤ V.card :=
    voteCount_add_le_card V s hne
  omega

-- Algorithm 2: Majority vote + uniform time query.
def alg2Behav {S A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (H N : ℕ) (hH : 0 < H) (hN : 0 < N)
    (ℬ : Finset (S → A)) : BehavLearner S A H N where
  behavior _ w_t := HistoryPolicy.ofDet H (majorityVote (versionSpace ℬ w_t))
  query _ _ _ :=
    letI : Nonempty (Fin H) := ⟨⟨0, hH⟩⟩
    FinDist.uniform (Fin H)
  output w := DeployPolicy.uniformOfDet H N hN
    (fun t => majorityVote (versionSpace ℬ (prefixTranscript w t.1 (Nat.le_of_lt t.2))))

theorem prop2_alg2_bound {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A] [Nonempty A]
    (M : FiniteMDP S A) (H N B : ℕ) (μ : ℝ)
    (hH : 0 < H) (hN : 0 < N) (hμ0 : 0 ≤ μ)
    (ℬ : Finset (S → A)) (πE : S → A)
    (hCard : ℬ.card = B) (hMem : πE ∈ ℬ) (hRec : Recoverable M H πE μ) :
    behavExpectedGap (alg2Behav H N hH hN ℬ) M πE ≤
      min (H : ℝ) (μ * (H : ℝ) * (Nat.log 2 B : ℝ) / (N : ℝ)) := by
  apply le_min (behavExpectedGap_le_H _ M πE)
  let L := alg2Behav H N hH hN ℬ
  let pol : (t : Fin N) → Transcript S A H t.1 → (S → A) :=
    fun _ w_t => majorityVote (versionSpace ℬ w_t)
  let δ : (t : Fin N) → Transcript S A H (t.1 + 1) → ℝ :=
    fun t w1 =>
      if majorityVote (versionSpace ℬ (Fin.init w1))
          ((w1 (Fin.last t.1)).1 (w1 (Fin.last t.1)).2.1).1 ≠ (w1 (Fin.last t.1)).2.2
      then 1 else 0
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  refine version_space_potential_bound hN L M πE pol (fun _ => rfl) δ (μ * (H : ℝ))
    (Nat.log 2 B : ℝ) (mul_nonneg hμ0 hHpos.le) ?_ ?_
  · intro t w_t _
    set V := versionSpace ℬ w_t
    have hpdl := pdl_standard M H (pol t w_t) πE μ hRec
    have hrhs : ∑ obs : RoundObs S A H,
          roundProb L M πE t w_t obs * δ t (snocEquiv (RoundObs S A H) t.1 (w_t, obs)) =
        (1 / (H : ℝ)) * ∑ τ : Fin H → S, stateRolloutProb M (pol t w_t) τ *
          ∑ h : Fin H, if pol t w_t (τ h) ≠ πE (τ h) then (1 : ℝ) else 0 := by
      have hδ : ∀ obs : RoundObs S A H,
          δ t (snocEquiv (RoundObs S A H) t.1 (w_t, obs)) =
            if pol t w_t (obs.1 obs.2.1).1 ≠ obs.2.2 then (1 : ℝ) else 0 := fun obs => by
        dsimp only [δ, pol]
        have h1 : Fin.init (snocEquiv (RoundObs S A H) t.1 (w_t, obs)) = w_t := by simp [snocEquiv]
        have h2 : snocEquiv (RoundObs S A H) t.1 (w_t, obs) (Fin.last t.1) = obs :=
          snocEquiv_last (w_t, obs)
        rw [h1, h2]
      simp_rw [hδ]
      rw [Fintype.sum_prod_type]
      calc ∑ z : Rollout S A H, ∑ hy : Fin H × A,
            roundProb L M πE t w_t (z, hy) *
              (if pol t w_t (z hy.1).1 ≠ hy.2 then (1 : ℝ) else 0)
          = ∑ z : Rollout S A H, ∑ h : Fin H, ∑ y : A,
              rolloutProb M (HistoryPolicy.ofDet H (pol t w_t)) z * (1 / (H : ℝ)) *
                (if y = πE (z h).1 then (1 : ℝ) else 0) *
                (if pol t w_t (z h).1 ≠ y then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun z _ => by
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun y _ => ?_
              simp [roundProb, L, alg2Behav, FinDist.uniform, pol]
        _ = ∑ z : Rollout S A H, ∑ h : Fin H,
              rolloutProb M (HistoryPolicy.ofDet H (pol t w_t)) z * (1 / (H : ℝ)) *
                (if pol t w_t (z h).1 ≠ πE (z h).1 then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun h _ => ?_
            have h3 : ∀ y : A,
                rolloutProb M (HistoryPolicy.ofDet H (pol t w_t)) z * (1 / (H : ℝ)) *
                  (if y = πE (z h).1 then (1 : ℝ) else 0) *
                  (if pol t w_t (z h).1 ≠ y then (1 : ℝ) else 0) =
                if y = πE (z h).1 then
                  rolloutProb M (HistoryPolicy.ofDet H (pol t w_t)) z * (1 / (H : ℝ)) *
                    (if pol t w_t (z h).1 ≠ πE (z h).1 then (1 : ℝ) else 0)
                else 0 := fun y => by
              by_cases hy : y = πE (z h).1
              · subst hy; simp
              · simp [hy]
            simp_rw [h3]
            simp
        _ = (1 / (H : ℝ)) * ∑ z : Rollout S A H,
              rolloutProb M (HistoryPolicy.ofDet H (pol t w_t)) z *
                ∑ h : Fin H, if pol t w_t (z h).1 ≠ πE (z h).1 then (1 : ℝ) else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun h _ => by ring
        _ = (1 / (H : ℝ)) * ∑ τ : Fin H → S, stateRolloutProb M (pol t w_t) τ *
              ∑ h : Fin H, if pol t w_t (τ h) ≠ πE (τ h) then (1 : ℝ) else 0 := by
            congr 1
            exact rolloutProb_ofDet_sum M (pol t w_t)
              (fun τ => ∑ h : Fin H, if pol t w_t (τ h) ≠ πE (τ h) then (1 : ℝ) else 0)
    rw [hrhs]
    have hcancel : μ * (H : ℝ) * ((1 / (H : ℝ)) * ∑ τ : Fin H → S, stateRolloutProb M (pol t w_t) τ *
          ∑ h : Fin H, if pol t w_t (τ h) ≠ πE (τ h) then (1 : ℝ) else 0) =
        μ * ∑ τ : Fin H → S, stateRolloutProb M (pol t w_t) τ *
          ∑ h : Fin H, if pol t w_t (τ h) ≠ πE (τ h) then (1 : ℝ) else 0 := by
      field_simp [hHpos.ne']
    rw [hcancel]
    exact hpdl
  · intro w hcons
    let ind : Fin N → ℕ := fun t =>
      if majorityVote (versionSpace ℬ (prefixTranscript w t.1 (Nat.le_of_lt t.2)))
          ((w t).1 (w t).2.1).1 ≠ (w t).2.2
      then 1 else 0
    have hind_cast : ∑ t : Fin N, δ t (prefixTranscript w (t.1 + 1) t.2) =
        ((∑ t : Fin N, ind t : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      dsimp only [δ, ind]
      have hinit : Fin.init (prefixTranscript w (t.1 + 1) t.2) =
          prefixTranscript w t.1 (Nat.le_of_lt t.2) := rfl
      have hlast : prefixTranscript w (t.1 + 1) t.2 (Fin.last t.1) = w t := rfl
      rw [hinit, hlast]
      split_ifs <;> simp
    rw [hind_cast]
    have hpow : ∀ (k : ℕ) (hk : k ≤ N),
        2 ^ (∑ r : Fin k, ind ⟨r.1, lt_of_lt_of_le r.2 hk⟩) *
          (versionSpace ℬ (prefixTranscript w k hk)).card ≤ B := by
      intro k
      induction k with
      | zero =>
        intro hk
        simp [versionSpace_zero, hCard]
      | succ k ih =>
        intro hk
        have hk0 : k ≤ N := Nat.le_of_succ_le hk
        have hsum_split : ∑ r : Fin (k + 1), ind ⟨r.1, lt_of_lt_of_le r.2 hk⟩ =
            (∑ r : Fin k, ind ⟨r.1, lt_of_lt_of_le r.2 hk0⟩) + ind ⟨k, hk⟩ := by
          rw [Fin.sum_univ_castSucc]
          rfl
        rw [hsum_split, pow_add]
        have hVeq : versionSpace ℬ (prefixTranscript w (k + 1) hk) =
            (versionSpace ℬ (prefixTranscript w k hk0)).filter
              (fun π => π ((w ⟨k, hk⟩).1 (w ⟨k, hk⟩).2.1).1 = (w ⟨k, hk⟩).2.2) := by
          have := prefixTranscript_succ_eq_snoc w ⟨k, hk⟩
          rw [this, versionSpace_snoc]
        have hstep_nat : 2 ^ ind ⟨k, hk⟩ * (versionSpace ℬ (prefixTranscript w (k + 1) hk)).card ≤
            (versionSpace ℬ (prefixTranscript w k hk0)).card := by
          rw [hVeq]
          dsimp only [ind]
          by_cases hne : majorityVote (versionSpace ℬ (prefixTranscript w k hk0))
              ((w ⟨k, hk⟩).1 (w ⟨k, hk⟩).2.1).1 ≠ (w ⟨k, hk⟩).2.2
          · rw [if_pos hne, pow_one, hcons ⟨k, hk⟩]
            exact majority_P3 _ πE _ (by rwa [← hcons ⟨k, hk⟩])
          · rw [if_neg hne, pow_zero, one_mul]
            exact Finset.card_filter_le _ _
        calc 2 ^ (∑ r : Fin k, ind ⟨r.1, lt_of_lt_of_le r.2 hk0⟩) * 2 ^ ind ⟨k, hk⟩ *
              (versionSpace ℬ (prefixTranscript w (k + 1) hk)).card
            = 2 ^ (∑ r : Fin k, ind ⟨r.1, lt_of_lt_of_le r.2 hk0⟩) *
              (2 ^ ind ⟨k, hk⟩ * (versionSpace ℬ (prefixTranscript w (k + 1) hk)).card) := by ring
          _ ≤ 2 ^ (∑ r : Fin k, ind ⟨r.1, lt_of_lt_of_le r.2 hk0⟩) *
              (versionSpace ℬ (prefixTranscript w k hk0)).card :=
              Nat.mul_le_mul_left _ hstep_nat
          _ ≤ B := ih hk0
    have hNpow := hpow N le_rfl
    have hV1 : 1 ≤ (versionSpace ℬ (prefixTranscript w N le_rfl)).card :=
      Finset.one_le_card.mpr ⟨πE, mem_versionSpace_of_consistent ℬ πE hMem _ hcons⟩
    have h2le : 2 ^ (∑ t : Fin N, ind t) ≤ B := by
      calc 2 ^ (∑ t : Fin N, ind t)
          = 2 ^ (∑ t : Fin N, ind t) * 1 := (mul_one _).symm
        _ ≤ 2 ^ (∑ t : Fin N, ind t) * (versionSpace ℬ (prefixTranscript w N le_rfl)).card :=
            Nat.mul_le_mul_left _ hV1
        _ ≤ B := hNpow
    have hlog : ∑ t : Fin N, ind t ≤ Nat.log 2 B := Nat.le_log_of_pow_le (by norm_num) h2le
    exact_mod_cast hlog

-- Elementary bounds on Real.exp 1 and Algorithm 3 constants.
lemma exp_one_gt_five_halves : (5 : ℝ) / 2 < Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num) 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h
  linarith

lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have h := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h
  linarith [(abs_le.mp h).2]

def alg3Alpha (μ : ℝ) : ℝ := Real.log μ / μ

lemma alg3Alpha_pos {μ : ℝ} (hμ : Real.exp 1 ≤ μ) : 0 < alg3Alpha μ := by
  have hμpos : 0 < μ := lt_of_lt_of_le (Real.exp_pos 1) hμ
  have hlog : 1 ≤ Real.log μ := by
    have := Real.log_le_log (Real.exp_pos 1) hμ
    rwa [Real.log_exp] at this
  exact div_pos (by linarith) hμpos

lemma log_one_div_alg3Alpha_ge {μ : ℝ} (hμ : Real.exp 1 ≤ μ) :
    ((Real.exp 1 - 1) / Real.exp 1) * Real.log μ ≤ Real.log (1 / alg3Alpha μ) := by
  have hμpos : 0 < μ := lt_of_lt_of_le (Real.exp_pos 1) hμ
  have hlog_ge : 1 ≤ Real.log μ := by
    have := Real.log_le_log (Real.exp_pos 1) hμ
    rwa [Real.log_exp] at this
  have hlog_pos : 0 < Real.log μ := by linarith
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  have hu : 0 < Real.log μ / Real.exp 1 := div_pos hlog_pos hepos
  have hsub := Real.log_le_sub_one_of_pos hu
  rw [Real.log_div hlog_pos.ne' hepos.ne', Real.log_exp] at hsub
  have hloglog : Real.log (Real.log μ) ≤ Real.log μ / Real.exp 1 := by linarith
  have heq : Real.log (1 / alg3Alpha μ) = Real.log μ - Real.log (Real.log μ) := by
    unfold alg3Alpha
    rw [one_div_div, Real.log_div hμpos.ne' hlog_pos.ne']
  rw [heq]
  have hlin : ((Real.exp 1 - 1) / Real.exp 1) * Real.log μ =
      Real.log μ - Real.log μ / Real.exp 1 := by
    field_simp [hepos.ne']
  linarith

lemma log_one_div_alg3Alpha_pos {μ : ℝ} (hμ : Real.exp 1 ≤ μ) :
    0 < Real.log (1 / alg3Alpha μ) := by
  have h1 := log_one_div_alg3Alpha_ge hμ
  have hlog : 1 ≤ Real.log μ := by
    have := Real.log_le_log (Real.exp_pos 1) hμ
    rwa [Real.log_exp] at this
  have he1 : 1 < Real.exp 1 := by linarith [exp_one_gt_five_halves]
  have hpos : 0 < ((Real.exp 1 - 1) / Real.exp 1) * Real.log μ :=
    mul_pos (div_pos (by linarith) (Real.exp_pos 1)) (by linarith)
  linarith

def alg3Coin (μ : ℝ) : ℝ :=
  (1 / alg3Alpha μ) / (1 / alg3Alpha μ + μ / Real.log (1 / alg3Alpha μ))

def alg3Const (H : ℕ) (μ : ℝ) : ℝ :=
  (H : ℝ) * (1 / alg3Alpha μ + μ / Real.log (1 / alg3Alpha μ))

lemma alg3Coin_bounds {μ : ℝ} (hμ : Real.exp 1 ≤ μ) :
    0 ≤ alg3Coin μ ∧ alg3Coin μ ≤ 1 := by
  have hα : 0 < alg3Alpha μ := alg3Alpha_pos hμ
  have hl : 0 < Real.log (1 / alg3Alpha μ) := log_one_div_alg3Alpha_pos hμ
  have hμpos : 0 < μ := lt_of_lt_of_le (Real.exp_pos 1) hμ
  have ha : 0 < 1 / alg3Alpha μ := by positivity
  have hb : 0 < μ / Real.log (1 / alg3Alpha μ) := by positivity
  unfold alg3Coin
  constructor
  · exact div_nonneg ha.le (add_pos ha hb).le
  · rw [div_le_one (add_pos ha hb)]
    linarith

lemma alg3Const_upper {H : ℕ} {μ : ℝ} (hμ : Real.exp 1 ≤ μ) :
    alg3Const H μ ≤ ((2 * Real.exp 1 - 1) / (Real.exp 1 - 1)) * (μ * (H : ℝ) / Real.log μ) := by
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  have he1 : 0 < Real.exp 1 - 1 := by linarith [exp_one_gt_five_halves]
  have hlog : 1 ≤ Real.log μ := by
    have := Real.log_le_log (Real.exp_pos 1) hμ
    rwa [Real.log_exp] at this
  have hlog_pos : 0 < Real.log μ := by linarith
  have hμpos : 0 < μ := lt_of_lt_of_le hepos hμ
  have hge := log_one_div_alg3Alpha_ge hμ
  have hden_pos : 0 < ((Real.exp 1 - 1) / Real.exp 1) * Real.log μ :=
    mul_pos (div_pos he1 hepos) hlog_pos
  have hterm2 : μ / Real.log (1 / alg3Alpha μ) ≤
      (Real.exp 1 / (Real.exp 1 - 1)) * (μ / Real.log μ) := by
    calc μ / Real.log (1 / alg3Alpha μ)
        ≤ μ / (((Real.exp 1 - 1) / Real.exp 1) * Real.log μ) :=
          div_le_div_of_nonneg_left hμpos.le hden_pos hge
      _ = (Real.exp 1 / (Real.exp 1 - 1)) * (μ / Real.log μ) := by
          field_simp [hepos.ne', he1.ne', hlog_pos.ne']
  have hinv : 1 / alg3Alpha μ = μ / Real.log μ := by
    unfold alg3Alpha
    exact one_div_div (Real.log μ) μ
  have hsum : 1 / alg3Alpha μ + μ / Real.log (1 / alg3Alpha μ) ≤
      ((2 * Real.exp 1 - 1) / (Real.exp 1 - 1)) * (μ / Real.log μ) := by
    have halg : (1 + Real.exp 1 / (Real.exp 1 - 1)) * (μ / Real.log μ) =
        ((2 * Real.exp 1 - 1) / (Real.exp 1 - 1)) * (μ / Real.log μ) := by
      field_simp [he1.ne', hlog_pos.ne']
      ring
    linarith [hterm2, hinv]
  unfold alg3Const
  calc (H : ℝ) * (1 / alg3Alpha μ + μ / Real.log (1 / alg3Alpha μ))
      ≤ (H : ℝ) * (((2 * Real.exp 1 - 1) / (Real.exp 1 - 1)) * (μ / Real.log μ)) :=
        mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg H)
    _ = ((2 * Real.exp 1 - 1) / (Real.exp 1 - 1)) * (μ * (H : ℝ) / Real.log μ) := by ring

lemma alg3_const_le_four {μ : ℝ} (hμ : Real.exp 1 ≤ μ) :
    ((2 * Real.exp 1 - 1) / (Real.exp 1 - 1)) / Real.log μ ≤ 4 / Real.log (μ + 1) := by
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  have he52 : (5 : ℝ) / 2 < Real.exp 1 := exp_one_gt_five_halves
  have he1 : 0 < Real.exp 1 - 1 := by linarith
  have hμpos : 0 < μ := lt_of_lt_of_le hepos hμ
  have hlog : 1 ≤ Real.log μ := by
    have := Real.log_le_log hepos hμ
    rwa [Real.log_exp] at this
  have hlog_pos : 0 < Real.log μ := by linarith
  have hlog1_pos : 0 < Real.log (μ + 1) := Real.log_pos (by linarith)
  have hratio : Real.log (μ + 1) ≤ ((Real.exp 1 + 1) / Real.exp 1) * Real.log μ := by
    have hsplit : Real.log (μ + 1) = Real.log μ + Real.log (1 + 1 / μ) := by
      have h1 : μ + 1 = μ * (1 + 1 / μ) := by field_simp [hμpos.ne']
      rw [h1, Real.log_mul hμpos.ne' (by positivity)]
    have hle1 : Real.log (1 + 1 / μ) ≤ 1 / μ := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / μ by positivity)]
    have hle2 : 1 / μ ≤ 1 / Real.exp 1 :=
      div_le_div_of_nonneg_left (by norm_num) hepos hμ
    have hle3 : 1 / Real.exp 1 ≤ (1 / Real.exp 1) * Real.log μ := by
      nlinarith [div_pos (show (0 : ℝ) < 1 by norm_num) hepos]
    have halg : Real.log μ + (1 / Real.exp 1) * Real.log μ =
        ((Real.exp 1 + 1) / Real.exp 1) * Real.log μ := by
      field_simp [hepos.ne']
    linarith
  have hpoly : (2 * Real.exp 1 - 1) * (Real.exp 1 + 1) < 4 * (Real.exp 1 - 1) * Real.exp 1 := by
    nlinarith
  have hcoef : ((2 * Real.exp 1 - 1) / (Real.exp 1 - 1)) * ((Real.exp 1 + 1) / Real.exp 1) ≤ 4 := by
    rw [div_mul_div_comm, div_le_iff₀ (mul_pos he1 hepos)]
    linarith
  rw [div_le_div_iff₀ hlog_pos hlog1_pos]
  calc ((2 * Real.exp 1 - 1) / (Real.exp 1 - 1)) * Real.log (μ + 1)
      ≤ ((2 * Real.exp 1 - 1) / (Real.exp 1 - 1)) *
          (((Real.exp 1 + 1) / Real.exp 1) * Real.log μ) :=
        mul_le_mul_of_nonneg_left hratio (div_nonneg (by linarith) he1.le)
    _ = (((2 * Real.exp 1 - 1) / (Real.exp 1 - 1)) * ((Real.exp 1 + 1) / Real.exp 1)) *
          Real.log μ := by ring
    _ ≤ 4 * Real.log μ := mul_le_mul_of_nonneg_right hcoef hlog_pos.le

lemma alg2_const_le_four {μ : ℝ} (hμ1 : 1 ≤ μ) (hμe : μ < Real.exp 1) :
    1 / Real.log 2 ≤ 4 / Real.log (μ + 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog1 : 0 < Real.log (μ + 1) := Real.log_pos (by linarith)
  have hlt : μ + 1 < (2 : ℝ) ^ 2 := by
    have := exp_one_lt_three
    norm_num
    linarith
  have hlog_lt : Real.log (μ + 1) < 2 * Real.log 2 := by
    have := Real.log_lt_log (by linarith) hlt
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  rw [div_le_div_iff₀ hlog2 hlog1]
  linarith

-- Algorithm 3: Thresholded stopping-time / uniform randomized query (for mu >= e).
def alg3Stop {S A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (H : ℕ) (μ : ℝ) (V : Finset (S → A)) (τ : Fin H → S) : ℕ :=
  firstHit (fun s => alg3Alpha μ ≤ disagreeFrac V s) τ

def alg3Query {S A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (H : ℕ) (hH : 0 < H) (μ : ℝ) (hμ : Real.exp 1 ≤ μ)
    (V : Finset (S → A)) (z : Rollout S A H) : FinDist (Fin H) :=
  letI : Nonempty (Fin H) := ⟨⟨0, hH⟩⟩
  let σ := alg3Stop H μ V (fun h => (z h).1)
  if hlt : σ < H then
    FinDist.mix (alg3Coin μ) (alg3Coin_bounds hμ).1 (alg3Coin_bounds hμ).2
      (FinDist.point ⟨σ, hlt⟩) (FinDist.uniform (Fin H))
  else
    FinDist.uniform (Fin H)

def alg3Behav {S A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (H N : ℕ) (hH : 0 < H) (hN : 0 < N) (μ : ℝ) (hμ : Real.exp 1 ≤ μ)
    (ℬ : Finset (S → A)) : BehavLearner S A H N where
  behavior _ w_t := HistoryPolicy.ofDet H (majorityVote (versionSpace ℬ w_t))
  query _ w_t z := alg3Query H hH μ hμ (versionSpace ℬ w_t) z
  output w := DeployPolicy.uniformOfDet H N hN
    (fun t => majorityVote (versionSpace ℬ (prefixTranscript w t.1 (Nat.le_of_lt t.2))))

lemma firstHit_spec {S : Type*} {H : ℕ} (P : S → Prop) [DecidablePred P]
    (τ : Fin H → S) (hlt : firstHit P τ < H) :
    P (τ ⟨firstHit P τ, hlt⟩) := by
  have hex : ∃ h : Fin H, P (τ h) := (firstHit_lt_iff P τ).mp hlt
  set S_hit := Finset.univ.filter fun h : Fin H => P (τ h)
  have hne : S_hit.Nonempty := by
    obtain ⟨h, hh⟩ := hex
    exact ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ h, hh⟩⟩
  have hval : (⟨firstHit P τ, hlt⟩ : Fin H) = S_hit.min' hne :=
    Fin.ext (by dsimp only; unfold firstHit; rw [dif_pos hex])
  rw [hval]
  exact (Finset.mem_filter.mp (Finset.min'_mem S_hit hne)).2

theorem prop3_alg3_bound {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A] [Nonempty A]
    (M : FiniteMDP S A) (H N B : ℕ) (μ : ℝ)
    (hH : 0 < H) (hN : 0 < N) (hμ : Real.exp 1 ≤ μ)
    (ℬ : Finset (S → A)) (πE : S → A)
    (hCard : ℬ.card = B) (hMem : πE ∈ ℬ) (hRec : Recoverable M H πE μ) :
    behavExpectedGap (alg3Behav H N hH hN μ hμ ℬ) M πE ≤
      min (H : ℝ) (((2 * Real.exp 1 - 1) / (Real.exp 1 - 1)) *
        (μ * (H : ℝ) * Real.log (B : ℝ) / ((N : ℝ) * Real.log μ))) := by
  apply le_min (behavExpectedGap_le_H _ M πE)
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hα : 0 < alg3Alpha μ := alg3Alpha_pos hμ
  have hl : 0 < Real.log (1 / alg3Alpha μ) := log_one_div_alg3Alpha_pos hμ
  have hμpos : 0 < μ := lt_of_lt_of_le (Real.exp_pos 1) hμ
  have hCpos : 0 ≤ alg3Const H μ := by
    unfold alg3Const
    positivity
  have hB1 : 1 ≤ B := by rw [← hCard]; exact Finset.one_le_card.mpr ⟨πE, hMem⟩
  have hlogB_nonneg : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by exact_mod_cast hB1)
  have hbound : behavExpectedGap (alg3Behav H N hH hN μ hμ ℬ) M πE ≤
      alg3Const H μ * Real.log (B : ℝ) / (N : ℝ) := by
    let L := alg3Behav H N hH hN μ hμ ℬ
    let pol : (t : Fin N) → Transcript S A H t.1 → (S → A) :=
      fun _ w_t => majorityVote (versionSpace ℬ w_t)
    let δ : (t : Fin N) → Transcript S A H (t.1 + 1) → ℝ :=
      fun _ w1 =>
        Real.log ((versionSpace ℬ (Fin.init w1)).card : ℝ) -
          Real.log ((versionSpace ℬ w1).card : ℝ)
    refine version_space_potential_bound hN L M πE pol (fun _ => rfl) δ (alg3Const H μ)
      (Real.log (B : ℝ)) hCpos ?_ ?_
    · intro t w_t hcons
      set V := versionSpace ℬ w_t
      have hπE : πE ∈ V := mem_versionSpace_of_consistent ℬ πE hMem w_t hcons
      have hVpos : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨πE, hπE⟩)
      let Δs : S → ℝ := fun s =>
        Real.log (V.card : ℝ) - Real.log ((V.filter fun π => π s = πE s).card : ℝ)
      have hΔ_nonneg : ∀ s : S, 0 ≤ Δs s := fun s => by
        have hpos : (0 : ℝ) < ((V.filter fun π => π s = πE s).card : ℝ) :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨πE, Finset.mem_filter.mpr ⟨hπE, rfl⟩⟩)
        have hle : ((V.filter fun π => π s = πE s).card : ℝ) ≤ (V.card : ℝ) := by
          exact_mod_cast Finset.card_filter_le V _
        linarith [Real.log_le_log hpos hle]
      -- Simplify expected Δ on round t conditioned on w_t.
      have hround_eq : ∑ obs : RoundObs S A H,
            roundProb L M πE t w_t obs * δ t (snocEquiv (RoundObs S A H) t.1 (w_t, obs)) =
          ∑ τ : Fin H → S, stateRolloutProb M (pol t w_t) τ *
            ∑ h : Fin H, (alg3Query H hH μ hμ V (fun j => (τ j, pol t w_t (τ j)))).prob h *
              Δs (τ h) := by
        have hδ : ∀ obs : RoundObs S A H,
            δ t (snocEquiv (RoundObs S A H) t.1 (w_t, obs)) =
              Real.log (V.card : ℝ) -
                Real.log ((V.filter fun π => π (obs.1 obs.2.1).1 = obs.2.2).card : ℝ) := fun obs => by
          dsimp only [δ]
          have h1 : Fin.init (snocEquiv (RoundObs S A H) t.1 (w_t, obs)) = w_t := by simp [snocEquiv]
          rw [h1, versionSpace_snoc]
        simp_rw [hδ]
        rw [Fintype.sum_prod_type]
        calc ∑ z : Rollout S A H, ∑ hy : Fin H × A,
              roundProb L M πE t w_t (z, hy) *
                (Real.log (V.card : ℝ) -
                  Real.log ((V.filter fun π => π (z hy.1).1 = hy.2).card : ℝ))
            = ∑ z : Rollout S A H, ∑ h : Fin H, ∑ y : A,
                rolloutProb M (HistoryPolicy.ofDet H (pol t w_t)) z *
                  (alg3Query H hH μ hμ V z).prob h *
                  (if y = πE (z h).1 then (1 : ℝ) else 0) *
                  (Real.log (V.card : ℝ) -
                    Real.log ((V.filter fun π => π (z h).1 = y).card : ℝ)) :=
              Finset.sum_congr rfl fun z _ => Fintype.sum_prod_type _
          _ = ∑ z : Rollout S A H, ∑ h : Fin H,
                rolloutProb M (HistoryPolicy.ofDet H (pol t w_t)) z *
                  (alg3Query H hH μ hμ V z).prob h * Δs (z h).1 := by
              refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun h _ => ?_
              have h3 : ∀ y : A,
                  rolloutProb M (HistoryPolicy.ofDet H (pol t w_t)) z *
                    (alg3Query H hH μ hμ V z).prob h *
                    (if y = πE (z h).1 then (1 : ℝ) else 0) *
                    (Real.log (V.card : ℝ) -
                      Real.log ((V.filter fun π => π (z h).1 = y).card : ℝ)) =
                  if y = πE (z h).1 then
                    rolloutProb M (HistoryPolicy.ofDet H (pol t w_t)) z *
                      (alg3Query H hH μ hμ V z).prob h * Δs (z h).1
                  else 0 := fun y => by
                by_cases hy : y = πE (z h).1
                · subst hy; simp [Δs]
                · simp [hy]
              simp_rw [h3]
              simp
          _ = ∑ z : Rollout S A H,
                rolloutProb M (HistoryPolicy.ofDet H (pol t w_t)) z *
                  ∑ h : Fin H, (alg3Query H hH μ hμ V (fun j => ((z j).1, pol t w_t (z j).1))).prob h *
                    Δs (z h).1 := by
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun h _ => ?_
              have hq : alg3Query H hH μ hμ V z =
                  alg3Query H hH μ hμ V (fun j => ((z j).1, pol t w_t (z j).1)) := rfl
              rw [hq]
              ring
          _ = ∑ τ : Fin H → S, stateRolloutProb M (pol t w_t) τ *
                ∑ h : Fin H, (alg3Query H hH μ hμ V (fun j => (τ j, pol t w_t (τ j)))).prob h *
                  Δs (τ h) :=
              rolloutProb_ofDet_sum M (pol t w_t)
                (fun τ => ∑ h : Fin H,
                  (alg3Query H hH μ hμ V (fun j => (τ j, pol t w_t (τ j)))).prob h * Δs (τ h))
      -- Pointwise lower bound on expected Δ for each trajectory τ.
      have hpoint : ∀ τ : Fin H → S,
          alg3Coin μ * alg3Alpha μ * (if alg3Stop H μ V τ < H then (1 : ℝ) else 0) +
          (1 - alg3Coin μ) * (Real.log (1 / alg3Alpha μ) / (H : ℝ)) *
            (∑ h : Fin H, if h.1 < alg3Stop H μ V τ ∧ pol t w_t (τ h) ≠ πE (τ h) then (1 : ℝ) else 0) ≤
          ∑ h : Fin H, (alg3Query H hH μ hμ V (fun j => (τ j, pol t w_t (τ j)))).prob h * Δs (τ h) := by
        intro τ
        have hcoin := alg3Coin_bounds hμ
        have hunif_lb :
            (Real.log (1 / alg3Alpha μ) / (H : ℝ)) *
              (∑ h : Fin H, if h.1 < alg3Stop H μ V τ ∧ pol t w_t (τ h) ≠ πE (τ h) then (1 : ℝ) else 0) ≤
            ∑ h : Fin H, (1 / (H : ℝ)) * Δs (τ h) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun h _ => ?_
          by_cases hcond : h.1 < alg3Stop H μ V τ ∧ pol t w_t (τ h) ≠ πE (τ h)
          · rw [if_pos hcond, mul_one]
            have hq_lt : disagreeFrac V (τ h) < alg3Alpha μ := by
              have hnot := (lt_firstHit_iff (fun s => alg3Alpha μ ≤ disagreeFrac V s) τ h).mp hcond.1 h le_rfl
              exact lt_of_not_ge hnot
            obtain ⟨hqpos, hP2⟩ := majority_P2 V πE hπE (τ h) hcond.2
            have hlog_le : Real.log (1 / alg3Alpha μ) ≤ Real.log (1 / disagreeFrac V (τ h)) :=
              Real.log_le_log (by positivity) (one_div_le_one_div_of_le hqpos hq_lt.le)
            have hle : Real.log (1 / alg3Alpha μ) ≤ Δs (τ h) := le_trans hlog_le hP2
            have : Real.log (1 / alg3Alpha μ) / (H : ℝ) = (1 / (H : ℝ)) * Real.log (1 / alg3Alpha μ) := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_left hle (by positivity)
          · rw [if_neg hcond, mul_zero]
            exact mul_nonneg (by positivity) (hΔ_nonneg (τ h))
        unfold alg3Query
        dsimp only
        by_cases hlt : alg3Stop H μ V τ < H
        · rw [dif_pos hlt, if_pos hlt, mul_one]
          simp only [FinDist.mix, FinDist.uniform, Fintype.card_fin]
          have hsplit : ∑ h : Fin H,
                (alg3Coin μ * (FinDist.point ⟨alg3Stop H μ V τ, hlt⟩).prob h +
                  (1 - alg3Coin μ) * (1 / (H : ℝ))) * Δs (τ h) =
              alg3Coin μ * Δs (τ ⟨alg3Stop H μ V τ, hlt⟩) +
              (1 - alg3Coin μ) * ∑ h : Fin H, (1 / (H : ℝ)) * Δs (τ h) := by
            simp_rw [add_mul, Finset.sum_add_distrib]
            congr 1
            · calc ∑ h : Fin H, alg3Coin μ * (FinDist.point ⟨alg3Stop H μ V τ, hlt⟩).prob h * Δs (τ h)
                  = alg3Coin μ * ∑ h : Fin H,
                      (FinDist.point ⟨alg3Stop H μ V τ, hlt⟩).prob h * Δs (τ h) := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun h _ => by ring
                _ = alg3Coin μ * Δs (τ ⟨alg3Stop H μ V τ, hlt⟩) := by
                    rw [FinDist.sum_point_mul]
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun h _ => by ring
          rw [hsplit]
          apply add_le_add
          · have hq_ge : alg3Alpha μ ≤ disagreeFrac V (τ ⟨alg3Stop H μ V τ, hlt⟩) :=
              firstHit_spec (fun s => alg3Alpha μ ≤ disagreeFrac V s) τ hlt
            have hP1 : disagreeFrac V (τ ⟨alg3Stop H μ V τ, hlt⟩) ≤ Δs (τ ⟨alg3Stop H μ V τ, hlt⟩) :=
              majority_P1 V πE hπE _
            exact mul_le_mul_of_nonneg_left (le_trans hq_ge hP1) hcoin.1
          · rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left hunif_lb (sub_nonneg.mpr hcoin.2)
        · rw [dif_neg hlt, if_neg hlt, mul_zero, zero_add]
          simp only [FinDist.uniform, Fintype.card_fin]
          have hsum_nonneg : 0 ≤ ∑ h : Fin H, (1 / (H : ℝ)) * Δs (τ h) :=
            Finset.sum_nonneg fun h _ => mul_nonneg (by positivity) (hΔ_nonneg (τ h))
          rw [mul_assoc]
          calc (1 - alg3Coin μ) * ((Real.log (1 / alg3Alpha μ) / (H : ℝ)) *
                ∑ h : Fin H, if h.1 < alg3Stop H μ V τ ∧ pol t w_t (τ h) ≠ πE (τ h) then (1 : ℝ) else 0)
              ≤ (1 - alg3Coin μ) * ∑ h : Fin H, (1 / (H : ℝ)) * Δs (τ h) :=
                mul_le_mul_of_nonneg_left hunif_lb (sub_nonneg.mpr hcoin.2)
            _ ≤ 1 * ∑ h : Fin H, (1 / (H : ℝ)) * Δs (τ h) :=
                mul_le_mul_of_nonneg_right (by linarith [hcoin.1]) hsum_nonneg
            _ = ∑ h : Fin H, (1 / (H : ℝ)) * Δs (τ h) := one_mul _
      -- Combine with Lemma 1 (stopping_pdl_bound).
      have hden_pos : 0 < 1 / alg3Alpha μ + μ / Real.log (1 / alg3Alpha μ) := by positivity
      have hc1 : alg3Const H μ * (alg3Coin μ * alg3Alpha μ) = (H : ℝ) := by
        unfold alg3Const alg3Coin
        field_simp [hα.ne', hden_pos.ne']
      have hc2 : alg3Const H μ * ((1 - alg3Coin μ) * (Real.log (1 / alg3Alpha μ) / (H : ℝ))) = μ := by
        unfold alg3Const alg3Coin
        field_simp [hα.ne', hl.ne', hHpos.ne', hden_pos.ne']
        ring
      have hpdl := stopping_pdl_bound M H (pol t w_t) πE μ hRec
        (alg3Stop H μ V) (isStoppingTime_firstHit _)
      have halg_eq : alg3Const H μ * ∑ τ : Fin H → S, stateRolloutProb M (pol t w_t) τ *
            (alg3Coin μ * alg3Alpha μ * (if alg3Stop H μ V τ < H then (1 : ℝ) else 0) +
              (1 - alg3Coin μ) * (Real.log (1 / alg3Alpha μ) / (H : ℝ)) *
                ∑ h : Fin H, if h.1 < alg3Stop H μ V τ ∧ pol t w_t (τ h) ≠ πE (τ h) then (1 : ℝ) else 0) =
          μ * (∑ τ : Fin H → S, stateRolloutProb M (pol t w_t) τ *
            ∑ h : Fin H, if h.1 < alg3Stop H μ V τ ∧ pol t w_t (τ h) ≠ πE (τ h) then (1 : ℝ) else 0) +
          (H : ℝ) * (∑ τ : Fin H → S, if alg3Stop H μ V τ < H then stateRolloutProb M (pol t w_t) τ else 0) := by
        simp_rw [mul_add, Finset.sum_add_distrib, mul_add]
        rw [add_comm]
        congr 1
        · rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ _ => ?_
          calc alg3Const H μ * (stateRolloutProb M (pol t w_t) τ *
                  ((1 - alg3Coin μ) * (Real.log (1 / alg3Alpha μ) / (H : ℝ)) *
                    ∑ h : Fin H, if h.1 < alg3Stop H μ V τ ∧ pol t w_t (τ h) ≠ πE (τ h) then (1 : ℝ) else 0))
              = (alg3Const H μ * ((1 - alg3Coin μ) * (Real.log (1 / alg3Alpha μ) / (H : ℝ)))) *
                  (stateRolloutProb M (pol t w_t) τ *
                    ∑ h : Fin H, if h.1 < alg3Stop H μ V τ ∧ pol t w_t (τ h) ≠ πE (τ h) then (1 : ℝ) else 0) := by ring
            _ = μ * (stateRolloutProb M (pol t w_t) τ *
                    ∑ h : Fin H, if h.1 < alg3Stop H μ V τ ∧ pol t w_t (τ h) ≠ πE (τ h) then (1 : ℝ) else 0) := by
                  rw [hc2]
        · rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ _ => ?_
          by_cases hlt : alg3Stop H μ V τ < H
          · rw [if_pos hlt, if_pos hlt, mul_one]
            calc alg3Const H μ * (stateRolloutProb M (pol t w_t) τ * (alg3Coin μ * alg3Alpha μ))
                = (alg3Const H μ * (alg3Coin μ * alg3Alpha μ)) * stateRolloutProb M (pol t w_t) τ := by ring
              _ = (H : ℝ) * stateRolloutProb M (pol t w_t) τ := by rw [hc1]
          · rw [if_neg hlt, if_neg hlt, mul_zero, mul_zero, mul_zero, mul_zero]
      rw [hround_eq]
      calc JDet M H πE - JDet M H (pol t w_t)
          ≤ μ * (∑ τ : Fin H → S, stateRolloutProb M (pol t w_t) τ *
              ∑ h : Fin H, if h.1 < alg3Stop H μ V τ ∧ pol t w_t (τ h) ≠ πE (τ h) then (1 : ℝ) else 0) +
            (H : ℝ) * (∑ τ : Fin H → S, if alg3Stop H μ V τ < H then stateRolloutProb M (pol t w_t) τ else 0) :=
            hpdl
        _ = alg3Const H μ * ∑ τ : Fin H → S, stateRolloutProb M (pol t w_t) τ *
              (alg3Coin μ * alg3Alpha μ * (if alg3Stop H μ V τ < H then (1 : ℝ) else 0) +
                (1 - alg3Coin μ) * (Real.log (1 / alg3Alpha μ) / (H : ℝ)) *
                  ∑ h : Fin H, if h.1 < alg3Stop H μ V τ ∧ pol t w_t (τ h) ≠ πE (τ h) then (1 : ℝ) else 0) :=
            halg_eq.symm
        _ ≤ alg3Const H μ * ∑ τ : Fin H → S, stateRolloutProb M (pol t w_t) τ *
              ∑ h : Fin H, (alg3Query H hH μ hμ V (fun j => (τ j, pol t w_t (τ j)))).prob h * Δs (τ h) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun τ _ =>
                mul_le_mul_of_nonneg_left (hpoint τ) (stateRolloutProb_nonneg M (pol t w_t) τ))
              hCpos
    · intro w hcons
      let f : ℕ → ℝ := fun k =>
        if hk : k ≤ N then Real.log ((versionSpace ℬ (prefixTranscript w k hk)).card : ℝ) else 0
      have hterm : ∀ t : Fin N, δ t (prefixTranscript w (t.1 + 1) t.2) = f t.1 - f (t.1 + 1) := by
        intro t
        have ht0 : t.1 ≤ N := Nat.le_of_lt t.2
        have ht1 : t.1 + 1 ≤ N := t.2
        simp only [f, dif_pos ht0, dif_pos ht1]
        rfl
      simp_rw [hterm]
      rw [telescope_fin_sum N f]
      simp only [f, dif_pos (Nat.zero_le N), dif_pos le_rfl]
      have h0 : (versionSpace ℬ (prefixTranscript w 0 (Nat.zero_le N))).card = B := by
        rw [versionSpace_zero, hCard]
      have hN1 : 1 ≤ (versionSpace ℬ (prefixTranscript w N le_rfl)).card :=
        Finset.one_le_card.mpr ⟨πE, mem_versionSpace_of_consistent ℬ πE hMem _ hcons⟩
      have hlogN : 0 ≤ Real.log ((versionSpace ℬ (prefixTranscript w N le_rfl)).card : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hN1)
      rw [h0]
      linarith
  calc behavExpectedGap (alg3Behav H N hH hN μ hμ ℬ) M πE
      ≤ alg3Const H μ * Real.log (B : ℝ) / (N : ℝ) := hbound
    _ ≤ (((2 * Real.exp 1 - 1) / (Real.exp 1 - 1)) * (μ * (H : ℝ) / Real.log μ)) *
          Real.log (B : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (alg3Const_upper hμ) hlogB_nonneg) hNpos.le
    _ = ((2 * Real.exp 1 - 1) / (Real.exp 1 - 1)) *
          (μ * (H : ℝ) * Real.log (B : ℝ) / ((N : ℝ) * Real.log μ)) := by ring

-- Combined selector achieving <= 4 * Psi(N, H, B, mu) for all admissible parameters.
def combinedLearner (N H B : ℕ) (μ : ℝ)
    (hN : 1 ≤ N) (hH : 1 ≤ H) (hB : 2 ≤ B) : GlobalLearner N H B :=
  fun _ _ ℬ hCard =>
    have hne := nonempty_of_card_ge_two ℬ hCard hB
    letI : Nonempty (Fin _) := ⟨⟨0, hne.2⟩⟩
    have hℬ : ℬ.Nonempty := Finset.card_pos.mp (by omega)
    if (B : ℝ) - 1 ≤ 4 * μ * Real.log (B : ℝ) / Real.log (μ + 1) then
      ProtocolLearner.ofBehav (alg1Behav H N hH hN ℬ hℬ)
    else if hμe : Real.exp 1 ≤ μ then
      ProtocolLearner.ofBehav (alg3Behav H N hH hN μ hμe ℬ)
    else
      ProtocolLearner.ofBehav (alg2Behav H N hH hN ℬ)

theorem upper_bound_combined (N H B : ℕ) (μ : ℝ)
    (hN : 1 ≤ N) (hH : 1 ≤ H) (hB : 2 ≤ B) (hμ1 : 1 ≤ μ) :
    ∀ inst : AdmissibleInstance H B μ,
      expectedGap (combinedLearner N H B μ hN hH hB inst.nS inst.nA inst.ℬ inst.hCard)
        inst.M inst.πE ≤ 4 * Psi N H B μ := by
  intro inst
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hB2 : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hlogB : 0 < Real.log (B : ℝ) := Real.log_pos (by linarith)
  have hlogμ1 : 0 < Real.log (μ + 1) := Real.log_pos (by linarith)
  have hPsi_4 : 4 * Psi N H B μ =
      min (4 * (H : ℝ))
        (min (4 * ((H : ℝ) * (B : ℝ) / (N : ℝ)))
          (4 * (μ * (H : ℝ) * Real.log (B : ℝ) / ((N : ℝ) * Real.log (μ + 1))))) := by
    unfold Psi
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4),
      mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4)]
  rw [hPsi_4]
  unfold combinedLearner
  dsimp only
  split_ifs with h1 hμe
  · rw [expectedGap_ofBehav]
    have hAlg1 := prop1_alg1_bound inst.M H N B μ hH hN inst.ℬ inst.πE inst.hCard inst.hMem inst.hRec
    have hHB : (H : ℝ) * ((B : ℝ) - 1) / (N : ℝ) ≤ 4 * ((H : ℝ) * (B : ℝ) / (N : ℝ)) := by
      have : (H : ℝ) * ((B : ℝ) - 1) ≤ 4 * ((H : ℝ) * (B : ℝ)) := by nlinarith
      rw [show 4 * ((H : ℝ) * (B : ℝ) / (N : ℝ)) = (4 * ((H : ℝ) * (B : ℝ))) / (N : ℝ) by ring]
      exact div_le_div_of_nonneg_right this hNpos.le
    have hLog : (H : ℝ) * ((B : ℝ) - 1) / (N : ℝ) ≤
        4 * (μ * (H : ℝ) * Real.log (B : ℝ) / ((N : ℝ) * Real.log (μ + 1))) := by
      have hm := mul_le_mul_of_nonneg_left h1 hHpos.le
      have hd := div_le_div_of_nonneg_right hm hNpos.le
      calc (H : ℝ) * ((B : ℝ) - 1) / (N : ℝ)
          ≤ (H : ℝ) * (4 * μ * Real.log (B : ℝ) / Real.log (μ + 1)) / (N : ℝ) := hd
        _ = 4 * (μ * (H : ℝ) * Real.log (B : ℝ) / ((N : ℝ) * Real.log (μ + 1))) := by ring
    refine le_min (le_trans (le_trans hAlg1 (min_le_left _ _)) (by linarith)) ?_
    exact le_min (le_trans (le_trans hAlg1 (min_le_right _ _)) hHB)
      (le_trans (le_trans hAlg1 (min_le_right _ _)) hLog)
  · rw [expectedGap_ofBehav]
    letI : Nonempty (Fin inst.nA) := ⟨⟨0, (nonempty_of_card_ge_two inst.ℬ inst.hCard hB).2⟩⟩
    have hAlg3 := prop3_alg3_bound inst.M H N B μ hH hN hμe inst.ℬ inst.πE inst.hCard inst.hMem inst.hRec
    have hc4 := alg3_const_le_four hμe
    have hLog : ((2 * Real.exp 1 - 1) / (Real.exp 1 - 1)) *
          (μ * (H : ℝ) * Real.log (B : ℝ) / ((N : ℝ) * Real.log μ)) ≤
        4 * (μ * (H : ℝ) * Real.log (B : ℝ) / ((N : ℝ) * Real.log (μ + 1))) := by
      have hfactor : 0 ≤ μ * (H : ℝ) * Real.log (B : ℝ) / (N : ℝ) := by positivity
      calc ((2 * Real.exp 1 - 1) / (Real.exp 1 - 1)) *
            (μ * (H : ℝ) * Real.log (B : ℝ) / ((N : ℝ) * Real.log μ))
          = (((2 * Real.exp 1 - 1) / (Real.exp 1 - 1)) / Real.log μ) *
              (μ * (H : ℝ) * Real.log (B : ℝ) / (N : ℝ)) := by ring
        _ ≤ (4 / Real.log (μ + 1)) * (μ * (H : ℝ) * Real.log (B : ℝ) / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hc4 hfactor
        _ = 4 * (μ * (H : ℝ) * Real.log (B : ℝ) / ((N : ℝ) * Real.log (μ + 1))) := by ring
    have hB_lt : 4 * (μ * (H : ℝ) * Real.log (B : ℝ) / ((N : ℝ) * Real.log (μ + 1))) ≤
        4 * ((H : ℝ) * (B : ℝ) / (N : ℝ)) := by
      have hlt : 4 * μ * Real.log (B : ℝ) / Real.log (μ + 1) < (B : ℝ) - 1 := lt_of_not_ge h1
      have hm : (H : ℝ) * (4 * μ * Real.log (B : ℝ) / Real.log (μ + 1)) ≤
          4 * ((H : ℝ) * (B : ℝ)) := by nlinarith
      have hd := div_le_div_of_nonneg_right hm hNpos.le
      calc 4 * (μ * (H : ℝ) * Real.log (B : ℝ) / ((N : ℝ) * Real.log (μ + 1)))
          = (H : ℝ) * (4 * μ * Real.log (B : ℝ) / Real.log (μ + 1)) / (N : ℝ) := by ring
        _ ≤ 4 * ((H : ℝ) * (B : ℝ)) / (N : ℝ) := hd
        _ = 4 * ((H : ℝ) * (B : ℝ) / (N : ℝ)) := by ring
    refine le_min (le_trans (le_trans hAlg3 (min_le_left _ _)) (by linarith)) ?_
    exact le_min (le_trans (le_trans hAlg3 (min_le_right _ _)) (le_trans hLog hB_lt))
      (le_trans (le_trans hAlg3 (min_le_right _ _)) hLog)
  · rw [expectedGap_ofBehav]
    letI : Nonempty (Fin inst.nA) := ⟨⟨0, (nonempty_of_card_ge_two inst.ℬ inst.hCard hB).2⟩⟩
    have hAlg2 := prop2_alg2_bound inst.M H N B μ hH hN (by linarith)
      inst.ℬ inst.πE inst.hCard inst.hMem inst.hRec
    have hlog2 : (Nat.log 2 B : ℝ) ≤ Real.log (B : ℝ) / Real.log 2 := by
      have hpow : (2 : ℝ) ^ Nat.log 2 B ≤ (B : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hlogp : Real.log ((2 : ℝ) ^ Nat.log 2 B) ≤ Real.log (B : ℝ) :=
        Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at hlogp
      exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr hlogp
    have hc2 := alg2_const_le_four hμ1 (lt_of_not_ge hμe)
    have hLog : μ * (H : ℝ) * (Nat.log 2 B : ℝ) / (N : ℝ) ≤
        4 * (μ * (H : ℝ) * Real.log (B : ℝ) / ((N : ℝ) * Real.log (μ + 1))) := by
      have hfactor : 0 ≤ μ * (H : ℝ) * Real.log (B : ℝ) / (N : ℝ) := by positivity
      calc μ * (H : ℝ) * (Nat.log 2 B : ℝ) / (N : ℝ)
          ≤ μ * (H : ℝ) * (Real.log (B : ℝ) / Real.log 2) / (N : ℝ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlog2 (by positivity)) hNpos.le
        _ = (1 / Real.log 2) * (μ * (H : ℝ) * Real.log (B : ℝ) / (N : ℝ)) := by ring
        _ ≤ (4 / Real.log (μ + 1)) * (μ * (H : ℝ) * Real.log (B : ℝ) / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hc2 hfactor
        _ = 4 * (μ * (H : ℝ) * Real.log (B : ℝ) / ((N : ℝ) * Real.log (μ + 1))) := by ring
    have hB_lt : 4 * (μ * (H : ℝ) * Real.log (B : ℝ) / ((N : ℝ) * Real.log (μ + 1))) ≤
        4 * ((H : ℝ) * (B : ℝ) / (N : ℝ)) := by
      have hlt : 4 * μ * Real.log (B : ℝ) / Real.log (μ + 1) < (B : ℝ) - 1 := lt_of_not_ge h1
      have hm : (H : ℝ) * (4 * μ * Real.log (B : ℝ) / Real.log (μ + 1)) ≤
          4 * ((H : ℝ) * (B : ℝ)) := by nlinarith
      have hd := div_le_div_of_nonneg_right hm hNpos.le
      calc 4 * (μ * (H : ℝ) * Real.log (B : ℝ) / ((N : ℝ) * Real.log (μ + 1)))
          = (H : ℝ) * (4 * μ * Real.log (B : ℝ) / Real.log (μ + 1)) / (N : ℝ) := by ring
        _ ≤ 4 * ((H : ℝ) * (B : ℝ)) / (N : ℝ) := hd
        _ = 4 * ((H : ℝ) * (B : ℝ) / (N : ℝ)) := by ring
    refine le_min (le_trans (le_trans hAlg2 (min_le_left _ _)) (by linarith)) ?_
    exact le_min (le_trans (le_trans hAlg2 (min_le_right _ _)) (le_trans hLog hB_lt))
      (le_trans (le_trans hAlg2 (min_le_right _ _)) hLog)

-- Section 5: Lower-bound toolkit, Bellman optimality, Construction II, and Construction I.

lemma rolloutProb_congr_MDP {S A : Type*} [Fintype S] [Fintype A]
    (M₁ M₂ : FiniteMDP S A) (hP0 : M₁.P0 = M₂.P0) (hP : M₁.P = M₂.P) :
    ∀ {H : ℕ} (π : HistoryPolicy S A H) (z : Rollout S A H),
      rolloutProb M₁ π z = rolloutProb M₂ π z
  | 0, _, _ => rfl
  | _ + 1, π, z => by simp only [rolloutProb, hP0, hP]

lemma stateOccAux_congr_MDP {S A : Type*} [Fintype S] [Fintype A]
    (M₁ M₂ : FiniteMDP S A) (hP0 : M₁.P0 = M₂.P0) (hP : M₁.P = M₂.P)
    {H : ℕ} (π : MarkovPolicy S A H) :
    ∀ (h : ℕ) (hh : h < H) (s : S), stateOccAux M₁ π h hh s = stateOccAux M₂ π h hh s
  | 0, _, s => by simp only [stateOccAux, hP0]
  | h + 1, hh, s' => by
    simp only [stateOccAux, hP]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => ?_
    rw [stateOccAux_congr_MDP M₁ M₂ hP0 hP π h (Nat.lt_of_succ_lt hh) s]

lemma transcriptProbAux_congr_expert {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A]
    {H N : ℕ} (L : BehavLearner S A H N) (M₁ M₂ : FiniteMDP S A)
    (hP0 : M₁.P0 = M₂.P0) (hP : M₁.P = M₂.P) (π₁ π₂ : S → A) :
    ∀ (k : ℕ) (hk : k ≤ N) (w : Transcript S A H k),
      (∀ r : Fin k, π₁ ((w r).1 (w r).2.1).1 = π₂ ((w r).1 (w r).2.1).1) →
      transcriptProbAux L M₁ π₁ k hk w = transcriptProbAux L M₂ π₂ k hk w
  | 0, _, _, _ => rfl
  | k + 1, hk, w, hagree => by
    simp only [transcriptProbAux]
    congr 1
    · exact transcriptProbAux_congr_expert L M₁ M₂ hP0 hP π₁ π₂ k (Nat.le_of_succ_le hk)
        (Fin.init w) (fun r => hagree r.castSucc)
    · unfold roundProb
      rw [rolloutProb_congr_MDP M₁ M₂ hP0 hP, hagree (Fin.last k)]

lemma transcriptProb_congr_expert {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A]
    {H N : ℕ} (L : BehavLearner S A H N) (M₁ M₂ : FiniteMDP S A)
    (hP0 : M₁.P0 = M₂.P0) (hP : M₁.P = M₂.P) (π₁ π₂ : S → A)
    (w : Transcript S A H N)
    (hagree : ∀ r : Fin N, π₁ ((w r).1 (w r).2.1).1 = π₂ ((w r).1 (w r).2.1).1) :
    transcriptProb L M₁ π₁ w = transcriptProb L M₂ π₂ w :=
  transcriptProbAux_congr_expert L M₁ M₂ hP0 hP π₁ π₂ N le_rfl w hagree

lemma transcriptProbAux_rollout_ne_zero {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A]
    {H N : ℕ} (L : BehavLearner S A H N) (M : FiniteMDP S A) (πE : S → A) :
    ∀ (k : ℕ) (hk : k ≤ N) (w : Transcript S A H k),
      transcriptProbAux L M πE k hk w ≠ 0 →
      ∀ r : Fin k, rolloutProb M (L.behavior ⟨r.1, lt_of_lt_of_le r.2 hk⟩
        (prefixTranscript w r.1 (Nat.le_of_lt r.2))) (w r).1 ≠ 0
  | 0, _, _, _, r => Fin.elim0 r
  | k + 1, hk, w, hne, r => by
    simp only [transcriptProbAux] at hne
    have h1 := left_ne_zero_of_mul hne
    have h2 := right_ne_zero_of_mul hne
    refine Fin.lastCases ?_ ?_ r
    · unfold roundProb at h2
      have h3 := left_ne_zero_of_mul (left_ne_zero_of_mul h2)
      exact h3
    · intro r'
      exact transcriptProbAux_rollout_ne_zero L M πE k (Nat.le_of_succ_le hk) (Fin.init w) h1 r'

-- Markov bound on the count of rounds whose initial state satisfies E.
def initCount {S A : Type*} {H N : ℕ} (E : S → Prop) [DecidablePred E]
    (w : Transcript S A (H + 1) N) : ℕ :=
  (Finset.univ.filter fun t : Fin N => E ((w t).1 0).1).card

lemma transcriptProb_initCount_expectation {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A]
    {H N : ℕ} (L : BehavLearner S A (H + 1) N) (M : FiniteMDP S A) (πE : S → A)
    (E : S → Prop) [DecidablePred E] :
    ∑ w : Transcript S A (H + 1) N, transcriptProb L M πE w * (initCount E w : ℝ) =
      (N : ℝ) * ∑ s : S, if E s then M.P0.prob s else 0 := by
  have hcast : ∀ w : Transcript S A (H + 1) N,
      (initCount E w : ℝ) = ∑ t : Fin N, if E ((w t).1 0).1 then (1 : ℝ) else 0 := fun w => by
    unfold initCount
    rw [Finset.sum_boole]
  conv_lhs =>
    arg 2
    ext w
    rw [hcast w, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ t : Fin N,
      ∑ w : Transcript S A (H + 1) N,
        transcriptProb L M πE w * (if E ((w t).1 0).1 then (1 : ℝ) else 0) =
      ∑ s : S, if E s then M.P0.prob s else 0 := fun t => by
    rw [transcriptProb_init_marginal L M πE t (fun s => if E s then (1 : ℝ) else 0)]
    refine Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma transcriptProb_initCount_markov {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A]
    {H N : ℕ} (L : BehavLearner S A (H + 1) N) (M : FiniteMDP S A) (πE : S → A)
    (E : S → Prop) [DecidablePred E] (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) * (∑ w : Transcript S A (H + 1) N,
        if m < initCount E w then transcriptProb L M πE w else 0) ≤
      (N : ℝ) * ∑ s : S, if E s then M.P0.prob s else 0 := by
  rw [← transcriptProb_initCount_expectation L M πE E, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  have hp := transcriptProbAux_nonneg L M πE N le_rfl w
  by_cases hgt : m < initCount E w
  · rw [if_pos hgt]
    have hle : ((m + 1 : ℕ) : ℝ) ≤ (initCount E w : ℝ) := by exact_mod_cast hgt
    calc ((m + 1 : ℕ) : ℝ) * transcriptProb L M πE w
        = transcriptProb L M πE w * ((m + 1 : ℕ) : ℝ) := mul_comm _ _
      _ ≤ transcriptProb L M πE w * (initCount E w : ℝ) := mul_le_mul_of_nonneg_left hle hp
  · rw [if_neg hgt, mul_zero]
    exact mul_nonneg hp (Nat.cast_nonneg _)

-- Coordinate-update involution averaging identity (eliminates θ_{-i} types).
lemma sum_fun_update_eq {α : Type*} [Fintype α] [DecidableEq α] {K : ℕ}
    (i : Fin K) (f : (Fin K → α) → ℝ) :
    ∑ θ : Fin K → α, ∑ j : α, f (Function.update θ i j) =
      (Fintype.card α : ℝ) * ∑ θ : Fin K → α, f θ := by
  let e : (Fin K → α) × α ≃ (Fin K → α) × α :=
    { toFun := fun p => (Function.update p.1 i p.2, p.1 i)
      invFun := fun p => (Function.update p.1 i p.2, p.1 i)
      left_inv := fun p => by
        refine Prod.ext ?_ (by simp)
        ext k
        by_cases hk : k = i
        · subst hk; simp
        · simp [hk]
      right_inv := fun p => by
        refine Prod.ext ?_ (by simp)
        ext k
        by_cases hk : k = i
        · subst hk; simp
        · simp [hk] }
  rw [← Fintype.sum_prod_type (f := fun p : (Fin K → α) × α => f (Function.update p.1 i p.2))]
  have heq : ∑ p : (Fin K → α) × α, f (Function.update p.1 i p.2) =
      ∑ p : (Fin K → α) × α, f p.1 :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [heq, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum]

-- Average-to-exists pigeonhole and lifting from BehavLearner to ProtocolLearner.
lemma exists_ge_of_avg_ge {Θ : Type*} [Fintype Θ] [Nonempty Θ]
    (f : Θ → ℝ) (c : ℝ)
    (havg : c ≤ (1 / (Fintype.card Θ : ℝ)) * ∑ θ : Θ, f θ) :
    ∃ θ : Θ, c ≤ f θ := by
  by_contra hall
  push_neg at hall
  have hpos : (0 : ℝ) < (Fintype.card Θ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlt : ∑ θ : Θ, f θ < ∑ _θ : Θ, c :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun θ _ => hall θ)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
  have hlt2 : (1 / (Fintype.card Θ : ℝ)) * ∑ θ : Θ, f θ < c := by
    calc (1 / (Fintype.card Θ : ℝ)) * ∑ θ : Θ, f θ
        < (1 / (Fintype.card Θ : ℝ)) * ((Fintype.card Θ : ℝ) * c) :=
          mul_lt_mul_of_pos_left hlt (by positivity)
      _ = c := by field_simp [hpos.ne']
  linarith

lemma protocol_exists_ge_of_behav_avg {S A Θ : Type*}
    [Fintype S] [Fintype A] [DecidableEq A] [Fintype Θ] [Nonempty Θ]
    {H N : ℕ} (P : ProtocolLearner S A H N)
    (M : Θ → FiniteMDP S A) (πE : Θ → S → A) (c : ℝ)
    (hbehav : ∀ L : BehavLearner S A H N,
      c ≤ (1 / (Fintype.card Θ : ℝ)) * ∑ θ : Θ, behavExpectedGap L (M θ) (πE θ)) :
    ∃ θ : Θ, c ≤ expectedGap P (M θ) (πE θ) := by
  refine exists_ge_of_avg_ge (fun θ => expectedGap P (M θ) (πE θ)) c ?_
  unfold expectedGap
  calc c = (∑ i : Fin P.nSeed, P.seedDist.prob i) * c := by rw [P.seedDist.sum_eq_one, one_mul]
    _ = ∑ i : Fin P.nSeed, P.seedDist.prob i * c := Finset.sum_mul _ _ _
    _ ≤ ∑ i : Fin P.nSeed, P.seedDist.prob i *
          ((1 / (Fintype.card Θ : ℝ)) * ∑ θ : Θ, behavExpectedGap (P.learner i) (M θ) (πE θ)) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hbehav (P.learner i)) (P.seedDist.nonneg i)
    _ = (1 / (Fintype.card Θ : ℝ)) * ∑ θ : Θ,
          ∑ i : Fin P.nSeed, P.seedDist.prob i * behavExpectedGap (P.learner i) (M θ) (πE θ) := by
        calc ∑ i : Fin P.nSeed, P.seedDist.prob i *
              ((1 / (Fintype.card Θ : ℝ)) * ∑ θ : Θ, behavExpectedGap (P.learner i) (M θ) (πE θ))
            = ∑ i : Fin P.nSeed, ∑ θ : Θ,
                (1 / (Fintype.card Θ : ℝ)) * (P.seedDist.prob i * behavExpectedGap (P.learner i) (M θ) (πE θ)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun θ _ => by ring
          _ = ∑ θ : Θ, ∑ i : Fin P.nSeed,
                (1 / (Fintype.card Θ : ℝ)) * (P.seedDist.prob i * behavExpectedGap (P.learner i) (M θ) (πE θ)) :=
              Finset.sum_comm
          _ = (1 / (Fintype.card Θ : ℝ)) * ∑ θ : Θ,
                ∑ i : Fin P.nSeed, P.seedDist.prob i * behavExpectedGap (P.learner i) (M θ) (πE θ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun θ _ => (Finset.mul_sum _ _ _).symm

-- Bellman optimality lemma: if V^E >= Q^E everywhere, then JMarkov <= JDet πE.
lemma JMarkov_tail_le_VExpert {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (H : ℕ) (π : MarkovPolicy S A H) (πE : S → A)
    (hOpt : ∀ (k : ℕ) (s : S) (a : A), QExpert M πE k s a ≤ VExpert M πE (k + 1) s) :
    ∀ (m : ℕ), m ≤ H →
      (∑ h : Fin H, if H - m ≤ h.1 then
        ∑ s : S, ∑ a : A, saOcc M π h s a * M.r s a else 0) ≤
      if hlt : H - m < H then
        ∑ s : S, stateOccAux M π (H - m) hlt s * VExpert M πE m s
      else 0
  | 0, _ => by
    simp only [Nat.sub_zero, lt_irrefl, ↓reduceDIte]
    have h0 : ∑ h : Fin H, (if H ≤ h.1 then ∑ s : S, ∑ a : A, saOcc M π h s a * M.r s a else 0) = 0 :=
      Finset.sum_eq_zero fun h _ => if_neg (not_le.mpr h.2)
    rw [h0]
  | m + 1, hm => by
    have hlt : H - (m + 1) < H := by omega
    rw [dif_pos hlt]
    have ih := JMarkov_tail_le_VExpert M H π πE hOpt m (Nat.le_of_succ_le hm)
    have hfin : ∑ h : Fin H, (if H - (m + 1) ≤ h.1 then
          ∑ s : S, ∑ a : A, saOcc M π h s a * M.r s a else 0) =
        (∑ s : S, ∑ a : A, saOcc M π ⟨H - (m + 1), hlt⟩ s a * M.r s a) +
        ∑ h : Fin H, (if H - m ≤ h.1 then
          ∑ s : S, ∑ a : A, saOcc M π h s a * M.r s a else 0) := by
      have hterm : ∀ h : Fin H,
          (if H - (m + 1) ≤ h.1 then
            ∑ s : S, ∑ a : A, saOcc M π h s a * M.r s a else 0) =
          (if h = ⟨H - (m + 1), hlt⟩ then
            ∑ s : S, ∑ a : A, saOcc M π h s a * M.r s a else 0) +
          (if H - m ≤ h.1 then
            ∑ s : S, ∑ a : A, saOcc M π h s a * M.r s a else 0) := by
        intro h
        by_cases h1 : h.1 = H - (m + 1)
        · have he : h = ⟨H - (m + 1), hlt⟩ := Fin.ext h1
          have h2 : H - (m + 1) ≤ h.1 := by omega
          have h3 : ¬ (H - m ≤ h.1) := by omega
          rw [if_pos h2, if_pos he, if_neg h3, add_zero]
        · have he : h ≠ ⟨H - (m + 1), hlt⟩ := fun hc => h1 (congrArg Fin.val hc)
          have hiff : H - (m + 1) ≤ h.1 ↔ H - m ≤ h.1 := by omega
          by_cases h2 : H - m ≤ h.1
          · rw [if_pos (hiff.mpr h2), if_neg he, if_pos h2, zero_add]
          · rw [if_neg (mt hiff.mp h2), if_neg he, if_neg h2, add_zero]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]
      simp
    have hstep : (∑ s : S, ∑ a : A, saOcc M π ⟨H - (m + 1), hlt⟩ s a * M.r s a) +
        (if hlt2 : H - m < H then
          ∑ s' : S, stateOccAux M π (H - m) hlt2 s' * VExpert M πE m s' else 0) =
        ∑ s : S, ∑ a : A, saOcc M π ⟨H - (m + 1), hlt⟩ s a * QExpert M πE m s a := by
      have hnext : (if hlt2 : H - m < H then
            ∑ s' : S, stateOccAux M π (H - m) hlt2 s' * VExpert M πE m s' else 0) =
          ∑ s : S, ∑ a : A, saOcc M π ⟨H - (m + 1), hlt⟩ s a *
            ∑ s' : S, (M.P s a).prob s' * VExpert M πE m s' := by
        by_cases hlt2 : H - m < H
        · rw [dif_pos hlt2]
          have heq : H - m = H - (m + 1) + 1 := by omega
          have hocc_eq : ∀ s' : S,
              stateOccAux M π (H - m) hlt2 s' =
                ∑ s : S, ∑ a : A, saOcc M π ⟨H - (m + 1), hlt⟩ s a * (M.P s a).prob s' := by
            intro s'
            have hstep' : stateOccAux M π (H - (m + 1) + 1) (by omega) s' =
                ∑ s : S, ∑ a : A, saOcc M π ⟨H - (m + 1), hlt⟩ s a * (M.P s a).prob s' := rfl
            rw [← hstep']
            congr 1
          simp_rw [hocc_eq, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s' _ => by ring
        · rw [dif_neg hlt2]
          have hm0 : m = 0 := by omega
          subst hm0
          simp [VExpert]
      rw [hnext, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      unfold QExpert
      ring
    calc ∑ h : Fin H, (if H - (m + 1) ≤ h.1 then
            ∑ s : S, ∑ a : A, saOcc M π h s a * M.r s a else 0)
        ≤ (∑ s : S, ∑ a : A, saOcc M π ⟨H - (m + 1), hlt⟩ s a * M.r s a) +
          (if hlt2 : H - m < H then
            ∑ s' : S, stateOccAux M π (H - m) hlt2 s' * VExpert M πE m s' else 0) := by
          rw [hfin]; linarith [ih]
      _ = ∑ s : S, ∑ a : A, saOcc M π ⟨H - (m + 1), hlt⟩ s a * QExpert M πE m s a := hstep
      _ ≤ ∑ s : S, ∑ a : A, saOcc M π ⟨H - (m + 1), hlt⟩ s a * VExpert M πE (m + 1) s :=
          Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_left (hOpt m s a) (saOcc_nonneg M π ⟨H - (m + 1), hlt⟩ s a)
      _ = ∑ s : S, stateOccAux M π (H - (m + 1)) hlt s * VExpert M πE (m + 1) s := by
          refine Finset.sum_congr rfl fun s _ => ?_
          calc ∑ a : A, stateOcc M π ⟨H - (m + 1), hlt⟩ s * (π.act ⟨H - (m + 1), hlt⟩ s).prob a *
                VExpert M πE (m + 1) s
              = stateOcc M π ⟨H - (m + 1), hlt⟩ s * VExpert M πE (m + 1) s *
                  ∑ a : A, (π.act ⟨H - (m + 1), hlt⟩ s).prob a := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun a _ => by ring
            _ = stateOccAux M π (H - (m + 1)) hlt s * VExpert M πE (m + 1) s := by
                rw [(π.act ⟨H - (m + 1), hlt⟩ s).sum_eq_one, mul_one]; rfl

lemma JMarkov_le_VExpert_of_bellman {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (H : ℕ) (π : MarkovPolicy S A H) (πE : S → A)
    (hOpt : ∀ (k : ℕ) (s : S) (a : A), QExpert M πE k s a ≤ VExpert M πE (k + 1) s) :
    JMarkov M H π ≤ ∑ s : S, M.P0.prob s * VExpert M πE H s := by
  cases H with
  | zero => simp [JMarkov, VExpert]
  | succ H =>
    have h := JMarkov_tail_le_VExpert M (H + 1) π πE hOpt (H + 1) le_rfl
    simp only [Nat.sub_self, Nat.zero_le, ↓reduceIte, Nat.zero_lt_succ, ↓reduceDIte] at h
    exact h

-- Section 5B: Construction II (K = floor(log2 B) disjoint absorbing states).

def c2Size (B : ℕ) : ℕ := Nat.log 2 B + 1 + (B - 2 ^ Nat.log 2 B)

def c2Prob (N B : ℕ) : ℝ :=
  min (1 / (Nat.log 2 B : ℝ)) (1 / (2 * (N : ℝ)))

lemma c2Prob_props {N B : ℕ} (hN : 1 ≤ N) (hB : 2 ≤ B) :
    1 ≤ Nat.log 2 B ∧ 2 ^ Nat.log 2 B ≤ B ∧
    0 < c2Prob N B ∧ (Nat.log 2 B : ℝ) * c2Prob N B ≤ 1 ∧
    (N : ℝ) * c2Prob N B ≤ 1 / 2 := by
  have hK : 1 ≤ Nat.log 2 B := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hpow : 2 ^ Nat.log 2 B ≤ B := Nat.pow_log_le_self 2 (by omega)
  have hKpos : (0 : ℝ) < (Nat.log 2 B : ℝ) := Nat.cast_pos.mpr hK
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine ⟨hK, hpow, lt_min (by positivity) (by positivity), ?_, ?_⟩
  · calc (Nat.log 2 B : ℝ) * c2Prob N B
        ≤ (Nat.log 2 B : ℝ) * (1 / (Nat.log 2 B : ℝ)) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) hKpos.le
      _ = 1 := by field_simp [hKpos.ne']
  · calc (N : ℝ) * c2Prob N B
        ≤ (N : ℝ) * (1 / (2 * (N : ℝ))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hNpos.le
      _ = 1 / 2 := by field_simp [hNpos.ne']

def c2P0 (N B : ℕ) (hN : 1 ≤ N) (hB : 2 ≤ B) : FinDist (Fin (c2Size B)) where
  prob s :=
    if s.1 < Nat.log 2 B then c2Prob N B
    else if s.1 = Nat.log 2 B then 1 - (Nat.log 2 B : ℝ) * c2Prob N B
    else 0
  nonneg s := by
    have hp := c2Prob_props hN hB
    split_ifs <;> linarith [hp.2.2.1, hp.2.2.2.1]
  sum_eq_one := by
    set K := Nat.log 2 B
    have hKlt : K < c2Size B := by unfold c2Size; omega
    have hterm : ∀ s : Fin (c2Size B),
        (if s.1 < K then c2Prob N B else if s.1 = K then 1 - (K : ℝ) * c2Prob N B else 0) =
        (if s.1 < K then c2Prob N B else 0) +
        (if s = ⟨K, hKlt⟩ then 1 - (K : ℝ) * c2Prob N B else 0) := by
      intro s
      by_cases h1 : s.1 < K
      · have hne : s ≠ ⟨K, hKlt⟩ := fun hc => by
          have : s.1 = K := congrArg Fin.val hc
          omega
        rw [if_pos h1, if_pos h1, if_neg hne, add_zero]
      · by_cases h2 : s.1 = K
        · have heq : s = ⟨K, hKlt⟩ := Fin.ext h2
          rw [if_neg h1, if_pos h2, if_neg h1, if_pos heq, zero_add]
        · have hne : s ≠ ⟨K, hKlt⟩ := fun hc => h2 (congrArg Fin.val hc)
          rw [if_neg h1, if_neg h2, if_neg h1, if_neg hne, add_zero]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hcount : (Finset.univ.filter fun s : Fin (c2Size B) => s.1 < K).card = K := by
      let f : Fin K → Fin (c2Size B) := fun i => ⟨i.1, by omega⟩
      have hcard := Finset.card_image_of_injective (s := Finset.univ)
        (f := f) (fun a b h => Fin.ext (by simpa [f] using congrArg Fin.val h))
      have himg : Finset.univ.image f = Finset.univ.filter (fun s : Fin (c2Size B) => s.1 < K) := by
        ext s
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, f]
        constructor
        · rintro ⟨i, rfl⟩; exact i.2
        · intro hs; exact ⟨⟨s.1, hs⟩, Fin.ext rfl⟩
      rw [← himg, hcard, Finset.card_univ, Fintype.card_fin]
    have hsum1 : ∑ s : Fin (c2Size B), (if s.1 < K then c2Prob N B else 0) =
        (K : ℝ) * c2Prob N B := by
      rw [← Finset.sum_filter, Finset.sum_const, hcount, nsmul_eq_mul]
    rw [hsum1]
    simp

def c2MDP (N B : ℕ) (hN : 1 ≤ N) (hB : 2 ≤ B) (x : Fin (Nat.log 2 B) → Fin 2) :
    FiniteMDP (Fin (c2Size B)) (Fin 2) where
  P0 := c2P0 N B hN hB
  P s _ := FinDist.point s
  r s a := if hs : s.1 < Nat.log 2 B then (if a = x ⟨s.1, hs⟩ then 1 else 0) else 0
  r_nonneg s a := by split_ifs <;> norm_num
  r_le_one s a := by split_ifs <;> norm_num

def c2Expert (B : ℕ) (x : Fin (Nat.log 2 B) → Fin 2) : Fin (c2Size B) → Fin 2 :=
  fun s => if hs : s.1 < Nat.log 2 B then x ⟨s.1, hs⟩ else 0

def c2PadPol (B : ℕ) (k : Fin (B - 2 ^ Nat.log 2 B)) : Fin (c2Size B) → Fin 2 :=
  fun s => if s.1 = Nat.log 2 B + 1 + k.1 then 1 else 0

def c2Class (B : ℕ) : Finset (Fin (c2Size B) → Fin 2) :=
  (Finset.univ.image (c2Expert B)) ∪ (Finset.univ.image (c2PadPol B))

lemma c2Class_card {B : ℕ} (hB : 2 ≤ B) : (c2Class B).card = B := by
  have hpow : 2 ^ Nat.log 2 B ≤ B := Nat.pow_log_le_self 2 (by omega)
  have hinj1 : Function.Injective (c2Expert B) := by
    intro x₁ x₂ heq
    funext i
    have h := congrFun heq ⟨i.1, by unfold c2Size; omega⟩
    simpa [c2Expert, i.2] using h
  have hinj2 : Function.Injective (c2PadPol B) := by
    intro k₁ k₂ heq
    have h := congrFun heq ⟨Nat.log 2 B + 1 + k₁.1, by unfold c2Size; omega⟩
    simp only [c2PadPol, ↓reduceIte] at h
    by_cases hEq : Nat.log 2 B + 1 + k₁.1 = Nat.log 2 B + 1 + k₂.1
    · exact Fin.ext (by omega)
    · rw [if_neg hEq] at h
      exact absurd h (by decide)
  have hdisj : Disjoint (Finset.univ.image (c2Expert B)) (Finset.univ.image (c2PadPol B)) := by
    rw [Finset.disjoint_left]
    intro π h1 h2
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨k, _, heq⟩ := Finset.mem_image.mp h2
    have h := congrFun heq ⟨Nat.log 2 B + 1 + k.1, by unfold c2Size; omega⟩
    have hge : ¬ (Nat.log 2 B + 1 + k.1 < Nat.log 2 B) := by omega
    simp [c2Expert, c2PadPol, hge] at h
  unfold c2Class
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj1,
    Finset.card_image_of_injective _ hinj2, Finset.card_univ, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  omega

lemma c2_VExpert {N B : ℕ} (hN : 1 ≤ N) (hB : 2 ≤ B)
    (x : Fin (Nat.log 2 B) → Fin 2) :
    ∀ (k : ℕ) (s : Fin (c2Size B)),
      VExpert (c2MDP N B hN hB x) (c2Expert B x) k s =
        if s.1 < Nat.log 2 B then (k : ℝ) else 0
  | 0, s => by simp [VExpert]
  | k + 1, s => by
    rw [VExpert]
    have hP : ∑ s' : Fin (c2Size B), ((c2MDP N B hN hB x).P s (c2Expert B x s)).prob s' *
        VExpert (c2MDP N B hN hB x) (c2Expert B x) k s' =
        VExpert (c2MDP N B hN hB x) (c2Expert B x) k s := FinDist.sum_point_mul s _
    rw [hP, c2_VExpert hN hB x k s]
    by_cases hs : s.1 < Nat.log 2 B
    · simp only [c2MDP, c2Expert, dif_pos hs, if_pos hs, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      ring
    · simp [c2MDP, hs]

lemma c2_recoverable {N H B : ℕ} {μ : ℝ} (hN : 1 ≤ N) (hB : 2 ≤ B) (hμ1 : 1 ≤ μ)
    (x : Fin (Nat.log 2 B) → Fin 2) :
    Recoverable (c2MDP N B hN hB x) H (c2Expert B x) μ := by
  intro h s a
  rw [c2_VExpert hN hB x (H - h.1) s]
  unfold QExpert
  have hP : ∑ s' : Fin (c2Size B), ((c2MDP N B hN hB x).P s a).prob s' *
      VExpert (c2MDP N B hN hB x) (c2Expert B x) (H - h.1 - 1) s' =
      VExpert (c2MDP N B hN hB x) (c2Expert B x) (H - h.1 - 1) s := FinDist.sum_point_mul s _
  rw [hP, c2_VExpert hN hB x (H - h.1 - 1) s]
  by_cases hs : s.1 < Nat.log 2 B
  · simp only [c2MDP, dif_pos hs, if_pos hs]
    have hsub : ((H - h.1 : ℕ) : ℝ) - ((H - h.1 - 1 : ℕ) : ℝ) = 1 := by
      have : H - h.1 = (H - h.1 - 1) + 1 := by omega
      rw [this]; push_cast; ring
    split_ifs <;> linarith
  · simp only [c2MDP, dif_neg hs, if_neg hs, add_zero, sub_self]
    linarith

def c2Instance (N H B : ℕ) (μ : ℝ) (hN : 1 ≤ N) (hB : 2 ≤ B) (hμ1 : 1 ≤ μ)
    (x : Fin (Nat.log 2 B) → Fin 2) : AdmissibleInstance H B μ where
  nS := c2Size B
  nA := 2
  M := c2MDP N B hN hB x
  ℬ := c2Class B
  πE := c2Expert B x
  hCard := c2Class_card hB
  hMem := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩)
  hRec := c2_recoverable hN hB hμ1 x

lemma c2_stateOcc {N H B : ℕ} (hN : 1 ≤ N) (hB : 2 ≤ B)
    (x : Fin (Nat.log 2 B) → Fin 2) (π : MarkovPolicy (Fin (c2Size B)) (Fin 2) H) :
    ∀ (h : ℕ) (hh : h < H) (s : Fin (c2Size B)),
      stateOccAux (c2MDP N B hN hB x) π h hh s = (c2P0 N B hN hB).prob s
  | 0, _, _ => rfl
  | h + 1, hh, s' => by
    dsimp only [stateOccAux]
    have hterm : ∀ s : Fin (c2Size B),
        ∑ a : Fin 2, stateOccAux (c2MDP N B hN hB x) π h (Nat.lt_of_succ_lt hh) s *
          (π.act ⟨h, Nat.lt_of_succ_lt hh⟩ s).prob a * ((c2MDP N B hN hB x).P s a).prob s' =
        if s = s' then (c2P0 N B hN hB).prob s' else 0 := by
      intro s
      rw [c2_stateOcc hN hB x π h (Nat.lt_of_succ_lt hh) s]
      by_cases hEq : s = s'
      · subst hEq
        have hp : ∀ a : Fin 2, ((c2MDP N B hN hB x).P s a).prob s = 1 := fun _ => by
          simp [c2MDP, FinDist.point]
        simp_rw [hp, mul_one, ← Finset.mul_sum]
        rw [(π.act ⟨h, Nat.lt_of_succ_lt hh⟩ s).sum_eq_one, mul_one]
        simp only [↓reduceIte]
      · have hp : ∀ a : Fin 2, ((c2MDP N B hN hB x).P s a).prob s' = 0 := fun _ => by
          simp [c2MDP, FinDist.point, Ne.symm hEq]
        simp_rw [hp, mul_zero, Finset.sum_const_zero, if_neg hEq]
    simp_rw [hterm]
    simp

def c2Weight (N H B : ℕ) (d : DeployPolicy (Fin (c2Size B)) (Fin 2) H)
    (i : Fin (Nat.log 2 B)) (a : Fin 2) : ℝ :=
  ∑ m : Fin d.nMix, d.weights.prob m *
    ∑ h : Fin H, c2Prob N B * ((d.policies m).act h ⟨i.1, by unfold c2Size; omega⟩).prob a

lemma c2Weight_sum {N H B : ℕ} (d : DeployPolicy (Fin (c2Size B)) (Fin 2) H)
    (i : Fin (Nat.log 2 B)) :
    c2Weight N H B d i 0 + c2Weight N H B d i 1 = c2Prob N B * (H : ℝ) := by
  unfold c2Weight
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ m : Fin d.nMix,
      d.weights.prob m * (∑ h : Fin H, c2Prob N B * ((d.policies m).act h ⟨i.1, by unfold c2Size; omega⟩).prob 0) +
      d.weights.prob m * (∑ h : Fin H, c2Prob N B * ((d.policies m).act h ⟨i.1, by unfold c2Size; omega⟩).prob 1) =
      d.weights.prob m * (c2Prob N B * (H : ℝ)) := by
    intro m
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    have hh : ∀ h : Fin H,
        c2Prob N B * ((d.policies m).act h ⟨i.1, by unfold c2Size; omega⟩).prob 0 +
        c2Prob N B * ((d.policies m).act h ⟨i.1, by unfold c2Size; omega⟩).prob 1 = c2Prob N B := by
      intro h
      rw [← mul_add]
      have hs := ((d.policies m).act h ⟨i.1, by unfold c2Size; omega⟩).sum_eq_one
      rw [Fin.sum_univ_two] at hs
      rw [hs, mul_one]
    simp_rw [hh]
    simp [mul_comm]
  simp_rw [hterm, ← Finset.sum_mul, d.weights.sum_eq_one, one_mul]

lemma c2Weight_le {N H B : ℕ} (hN : 1 ≤ N) (hB : 2 ≤ B)
    (d : DeployPolicy (Fin (c2Size B)) (Fin 2) H) (i : Fin (Nat.log 2 B)) (a : Fin 2) :
    c2Weight N H B d i a ≤ c2Prob N B * (H : ℝ) := by
  have hp := (c2Prob_props hN hB).2.2.1.le
  have hnonneg : ∀ a' : Fin 2, 0 ≤ c2Weight N H B d i a' := fun a' =>
    Finset.sum_nonneg fun m _ => mul_nonneg (d.weights.nonneg m)
      (Finset.sum_nonneg fun h _ => mul_nonneg hp (((d.policies m).act h _).nonneg a'))
  have hsum := c2Weight_sum (N := N) d i
  fin_cases a
  · change c2Weight N H B d i 0 ≤ c2Prob N B * (H : ℝ)
    linarith [hnonneg 1]
  · change c2Weight N H B d i 1 ≤ c2Prob N B * (H : ℝ)
    linarith [hnonneg 0]

lemma c2_gap_decomp {N H B : ℕ} (hN : 1 ≤ N) (hB : 2 ≤ B)
    (x : Fin (Nat.log 2 B) → Fin 2) (d : DeployPolicy (Fin (c2Size B)) (Fin 2) H) :
    JDet (c2MDP N B hN hB x) H (c2Expert B x) - JDeploy (c2MDP N B hN hB x) H d =
      ∑ i : Fin (Nat.log 2 B), (c2Prob N B * (H : ℝ) - c2Weight N H B d i (x i)) := by
  have hJE : JDet (c2MDP N B hN hB x) H (c2Expert B x) =
      ∑ _i : Fin (Nat.log 2 B), c2Prob N B * (H : ℝ) := by
    rw [JDet_eq_init_VExpert]
    simp_rw [c2_VExpert hN hB x H]
    let f : Fin (Nat.log 2 B) → Fin (c2Size B) := fun i => ⟨i.1, by unfold c2Size; omega⟩
    have hinj : Function.Injective f := fun a b h => Fin.ext (by simpa [f] using congrArg Fin.val h)
    have hsplit : ∑ s : Fin (c2Size B),
          (c2MDP N B hN hB x).P0.prob s * (if s.1 < Nat.log 2 B then (H : ℝ) else 0) =
        ∑ s ∈ Finset.univ.image f, (c2MDP N B hN hB x).P0.prob s * (H : ℝ) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
      · refine Finset.sum_congr rfl fun s hs => ?_
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
        simp [f, i.2]
      · intro s _ hnot
        have hge : ¬ s.1 < Nat.log 2 B := fun hlt =>
          hnot (Finset.mem_image.mpr ⟨⟨s.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [hge]
    rw [hsplit, Finset.sum_image (fun a _ b _ h => hinj h)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [c2MDP, c2P0, f, if_pos i.2]
  have hJD : JDeploy (c2MDP N B hN hB x) H d =
      ∑ i : Fin (Nat.log 2 B), c2Weight N H B d i (x i) := by
    unfold JDeploy JMarkov saOcc stateOcc c2Weight
    have hpol : ∀ m : Fin d.nMix,
        ∑ h : Fin H, ∑ s : Fin (c2Size B), ∑ a : Fin 2,
            stateOccAux (c2MDP N B hN hB x) (d.policies m) h.1 h.2 s *
              ((d.policies m).act h s).prob a * (c2MDP N B hN hB x).r s a =
        ∑ i : Fin (Nat.log 2 B), ∑ h : Fin H,
            c2Prob N B * ((d.policies m).act h ⟨i.1, by unfold c2Size; omega⟩).prob (x i) := by
      intro m
      rw [Finset.sum_comm]
      let f : Fin (Nat.log 2 B) → Fin (c2Size B) := fun i => ⟨i.1, by unfold c2Size; omega⟩
      have hinj : Function.Injective f := fun a b h => Fin.ext (by simpa [f] using congrArg Fin.val h)
      have hsplit : ∑ s : Fin (c2Size B), ∑ h : Fin H, ∑ a : Fin 2,
            stateOccAux (c2MDP N B hN hB x) (d.policies m) h.1 h.2 s *
              ((d.policies m).act h s).prob a * (c2MDP N B hN hB x).r s a =
          ∑ s ∈ Finset.univ.image f, ∑ h : Fin H, ∑ a : Fin 2,
            stateOccAux (c2MDP N B hN hB x) (d.policies m) h.1 h.2 s *
              ((d.policies m).act h s).prob a * (c2MDP N B hN hB x).r s a := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun s _ hnot => ?_
        have hge : ¬ s.1 < Nat.log 2 B := fun hlt =>
          hnot (Finset.mem_image.mpr ⟨⟨s.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        refine Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun a _ => ?_
        simp only [c2MDP, dif_neg hge, mul_zero]
      rw [hsplit, Finset.sum_image (fun a _ b _ h => hinj h)]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun h _ => ?_
      rw [c2_stateOcc hN hB x (d.policies m) h.1 h.2 (f i)]
      have hp0 : (c2P0 N B hN hB).prob (f i) = c2Prob N B := by simp only [c2P0, f, if_pos i.2]
      rw [hp0]
      have hr : ∀ a : Fin 2,
          c2Prob N B * ((d.policies m).act h (f i)).prob a * (c2MDP N B hN hB x).r (f i) a =
          if a = x i then c2Prob N B * ((d.policies m).act h (f i)).prob (x i) else 0 := by
        intro a
        by_cases ha : a = x i
        · subst ha
          have hri : (c2MDP N B hN hB x).r (f i) (x i) = 1 := by
            simp only [c2MDP, f, dif_pos i.2, ↓reduceIte]
          rw [hri, mul_one, if_pos rfl]
        · have hri : (c2MDP N B hN hB x).r (f i) a = 0 := by
            simp only [c2MDP, f, dif_pos i.2, if_neg ha]
          rw [hri, mul_zero, if_neg ha]
      simp_rw [hr]
      simp [f]
    simp_rw [hpol, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hJE, hJD, Finset.sum_sub_distrib]

-- Proposition 5: Construction II lower bound.
theorem prop5_constructionII {N H B : ℕ} {μ : ℝ}
    (hN : 1 ≤ N) (hH : 1 ≤ H) (hB : 2 ≤ B) (hμ1 : 1 ≤ μ)
    (Alg : GlobalLearner N H B) :
    ∃ inst : AdmissibleInstance H B μ,
      min ((H : ℝ) / 4) ((H : ℝ) * (Nat.log 2 B : ℝ) / (8 * (N : ℝ))) ≤
        expectedGap (Alg inst.nS inst.nA inst.ℬ inst.hCard) inst.M inst.πE := by
  cases H with
  | zero => omega
  | succ H =>
    set K := Nat.log 2 B
    have hp := c2Prob_props hN hB
    have hKpos : 0 < K := hp.1
    let P := Alg (c2Size B) 2 (c2Class B) (c2Class_card hB)
    have hex : ∃ x : Fin K → Fin 2,
        min (((H + 1 : ℕ) : ℝ) / 4) (((H + 1 : ℕ) : ℝ) * (K : ℝ) / (8 * (N : ℝ))) ≤
          expectedGap P (c2MDP N B hN hB x) (c2Expert B x) := by
      refine protocol_exists_ge_of_behav_avg P (c2MDP N B hN hB) (c2Expert B) _ ?_
      intro L
      have hcard_pos : (0 : ℝ) < (Fintype.card (Fin K → Fin 2) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      have hcoord : ∀ (x : Fin K → Fin 2) (i : Fin K),
          c2Prob N B * ((H + 1 : ℕ) : ℝ) / 4 ≤
            (1 / 2 : ℝ) * ∑ a : Fin 2,
              ∑ w : Transcript (Fin (c2Size B)) (Fin 2) (H + 1) N,
                transcriptProb L (c2MDP N B hN hB (Function.update x i a))
                  (c2Expert B (Function.update x i a)) w *
                  (c2Prob N B * ((H + 1 : ℕ) : ℝ) - c2Weight N (H + 1) B (L.output w) i a) := by
        intro x i
        let E : Fin (c2Size B) → Prop := fun s => s.1 = i.1
        -- On {initCount E w = 0}, transcriptProb is identical for a = 0 and a = 1.
        have hinv : ∀ (w : Transcript (Fin (c2Size B)) (Fin 2) (H + 1) N) (a : Fin 2),
            initCount E w = 0 →
            transcriptProb L (c2MDP N B hN hB (Function.update x i a))
              (c2Expert B (Function.update x i a)) w =
            transcriptProb L (c2MDP N B hN hB (Function.update x i 0))
              (c2Expert B (Function.update x i 0)) w := by
          intro w a hcnt0
          have hno0 : ∀ t : Fin N, ¬ E ((w t).1 0).1 := by
            intro t hEt
            have hmem : t ∈ Finset.univ.filter (fun r : Fin N => E ((w r).1 0).1) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ t, hEt⟩
            have hpos := Finset.card_pos.mpr ⟨t, hmem⟩
            exact (ne_of_gt hpos) hcnt0
          have hclosed : ∀ (a' : Fin 2) (s : Fin (c2Size B)) (act : Fin 2) (s' : Fin (c2Size B)),
              ¬ E s → E s' → ((c2MDP N B hN hB (Function.update x i a')).P s act).prob s' = 0 := by
            intro a' s act s' hns hs'
            have hne : s' ≠ s := fun hc => hns (hc ▸ hs')
            simp [c2MDP, FinDist.point, hne]
          by_cases hza : transcriptProb L (c2MDP N B hN hB (Function.update x i a))
              (c2Expert B (Function.update x i a)) w = 0
          · by_cases hz0 : transcriptProb L (c2MDP N B hN hB (Function.update x i 0))
                (c2Expert B (Function.update x i 0)) w = 0
            · rw [hza, hz0]
            · exfalso
              have heq := transcriptProb_congr_expert L
                (c2MDP N B hN hB (Function.update x i a))
                (c2MDP N B hN hB (Function.update x i 0)) rfl rfl
                (c2Expert B (Function.update x i a))
                (c2Expert B (Function.update x i 0)) w (fun r => by
                  have hnz := transcriptProbAux_rollout_ne_zero L _ _ N le_rfl w hz0 r
                  have hnever := rolloutProb_closed_set _ E (hclosed 0) _ _ hnz (hno0 r) (w r).2.1
                  unfold c2Expert
                  by_cases hs : ((w r).1 (w r).2.1).1.1 < Nat.log 2 B
                  · rw [dif_pos hs, dif_pos hs]
                    have hne : (⟨((w r).1 (w r).2.1).1.1, hs⟩ : Fin (Nat.log 2 B)) ≠ i :=
                      fun hc => hnever (congrArg Fin.val hc)
                    simp [Function.update_of_ne hne]
                  · rw [dif_neg hs, dif_neg hs])
              exact hz0 (heq.symm.trans hza)
          · refine transcriptProb_congr_expert L
              (c2MDP N B hN hB (Function.update x i a))
              (c2MDP N B hN hB (Function.update x i 0)) rfl rfl
              (c2Expert B (Function.update x i a))
              (c2Expert B (Function.update x i 0)) w fun r => ?_
            have hnz := transcriptProbAux_rollout_ne_zero L _ _ N le_rfl w hza r
            have hnever := rolloutProb_closed_set _ E (hclosed a) _ _ hnz (hno0 r) (w r).2.1
            unfold c2Expert
            by_cases hs : ((w r).1 (w r).2.1).1.1 < Nat.log 2 B
            · rw [dif_pos hs, dif_pos hs]
              have hne : (⟨((w r).1 (w r).2.1).1.1, hs⟩ : Fin (Nat.log 2 B)) ≠ i :=
                fun hc => hnever (congrArg Fin.val hc)
              simp [Function.update_of_ne hne]
            · rw [dif_neg hs, dif_neg hs]
        -- Markov bound gives Pr(initCount E w = 0) >= 1 / 2.
        have hmarkov := transcriptProb_initCount_markov L
          (c2MDP N B hN hB (Function.update x i 0)) (c2Expert B (Function.update x i 0)) E 0
        have hP0E : ∑ s : Fin (c2Size B), (if E s then (c2MDP N B hN hB (Function.update x i 0)).P0.prob s else 0) =
            c2Prob N B := by
          have hi : i.1 < Nat.log 2 B := i.2
          have hite : ∀ s : Fin (c2Size B),
              (if E s then (c2MDP N B hN hB (Function.update x i 0)).P0.prob s else 0) =
              if s = ⟨i.1, by unfold c2Size; omega⟩ then c2Prob N B else 0 := by
            intro s
            by_cases hs : s = ⟨i.1, by unfold c2Size; omega⟩
            · subst hs
              simp only [E, c2MDP, c2P0, if_pos hi, ↓reduceIte]
            · have hns : ¬ E s := fun hE => hs (Fin.ext hE)
              rw [if_neg hns, if_neg hs]
          simp_rw [hite]
          simp
        rw [hP0E] at hmarkov
        simp only [Nat.zero_add, Nat.cast_one, one_mul] at hmarkov
        have hprob_zero : (1 / 2 : ℝ) ≤
            ∑ w : Transcript (Fin (c2Size B)) (Fin 2) (H + 1) N,
              if initCount E w = 0 then
                transcriptProb L (c2MDP N B hN hB (Function.update x i 0))
                  (c2Expert B (Function.update x i 0)) w
              else 0 := by
          have hsplit : ∑ w : Transcript (Fin (c2Size B)) (Fin 2) (H + 1) N,
                transcriptProb L (c2MDP N B hN hB (Function.update x i 0))
                  (c2Expert B (Function.update x i 0)) w =
              (∑ w : Transcript (Fin (c2Size B)) (Fin 2) (H + 1) N,
                if initCount E w = 0 then
                  transcriptProb L (c2MDP N B hN hB (Function.update x i 0))
                    (c2Expert B (Function.update x i 0)) w else 0) +
              (∑ w : Transcript (Fin (c2Size B)) (Fin 2) (H + 1) N,
                if 0 < initCount E w then
                  transcriptProb L (c2MDP N B hN hB (Function.update x i 0))
                    (c2Expert B (Function.update x i 0)) w else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun w _ => ?_
            by_cases h0 : initCount E w = 0
            · rw [if_pos h0, if_neg (by omega), add_zero]
            · rw [if_neg h0, if_pos (by omega), zero_add]
          rw [transcriptProb_sum_eq_one] at hsplit
          linarith [hp.2.2.2.2]
        -- Combine event restriction, likelihood invariance, and weight identity.
        calc c2Prob N B * ((H + 1 : ℕ) : ℝ) / 4
            = (1 / 2 : ℝ) * (c2Prob N B * ((H + 1 : ℕ) : ℝ) / 2) := by ring
          _ ≤ (∑ w : Transcript (Fin (c2Size B)) (Fin 2) (H + 1) N,
                if initCount E w = 0 then
                  transcriptProb L (c2MDP N B hN hB (Function.update x i 0))
                    (c2Expert B (Function.update x i 0)) w else 0) *
                (c2Prob N B * ((H + 1 : ℕ) : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right hprob_zero (by have := hp.2.2.1; positivity)
          _ = (1 / 2 : ℝ) * ∑ w : Transcript (Fin (c2Size B)) (Fin 2) (H + 1) N,
                if initCount E w = 0 then
                  ∑ a : Fin 2,
                    transcriptProb L (c2MDP N B hN hB (Function.update x i a))
                      (c2Expert B (Function.update x i a)) w *
                      (c2Prob N B * ((H + 1 : ℕ) : ℝ) - c2Weight N (H + 1) B (L.output w) i a)
                else 0 := by
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun w _ => ?_
              by_cases h0 : initCount E w = 0
              · rw [if_pos h0, if_pos h0, Fin.sum_univ_two, hinv w 0 h0, hinv w 1 h0]
                have hw := c2Weight_sum (N := N) (H := H + 1) (B := B) (L.output w) i
                set q := transcriptProb L (c2MDP N B hN hB (Function.update x i 0))
                  (c2Expert B (Function.update x i 0)) w
                calc q * (c2Prob N B * ((H + 1 : ℕ) : ℝ) / 2)
                    = (1 / 2 : ℝ) * (q * (2 * (c2Prob N B * ((H + 1 : ℕ) : ℝ)) -
                        (c2Weight N (H + 1) B (L.output w) i 0 + c2Weight N (H + 1) B (L.output w) i 1))) := by
                      rw [hw]; ring
                  _ = (1 / 2 : ℝ) * (q * (c2Prob N B * ((H + 1 : ℕ) : ℝ) - c2Weight N (H + 1) B (L.output w) i 0) +
                        q * (c2Prob N B * ((H + 1 : ℕ) : ℝ) - c2Weight N (H + 1) B (L.output w) i 1)) := by ring
              · rw [if_neg h0, if_neg h0, zero_mul, mul_zero]
          _ ≤ (1 / 2 : ℝ) * ∑ w : Transcript (Fin (c2Size B)) (Fin 2) (H + 1) N,
                ∑ a : Fin 2,
                  transcriptProb L (c2MDP N B hN hB (Function.update x i a))
                    (c2Expert B (Function.update x i a)) w *
                    (c2Prob N B * ((H + 1 : ℕ) : ℝ) - c2Weight N (H + 1) B (L.output w) i a) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => ?_) (by norm_num)
              split_ifs
              · exact le_refl _
              · exact Finset.sum_nonneg fun a _ => mul_nonneg
                  (transcriptProbAux_nonneg L _ _ N le_rfl w)
                  (sub_nonneg.mpr (c2Weight_le hN hB (L.output w) i a))
          _ = (1 / 2 : ℝ) * ∑ a : Fin 2,
                ∑ w : Transcript (Fin (c2Size B)) (Fin 2) (H + 1) N,
                  transcriptProb L (c2MDP N B hN hB (Function.update x i a))
                    (c2Expert B (Function.update x i a)) w *
                    (c2Prob N B * ((H + 1 : ℕ) : ℝ) - c2Weight N (H + 1) B (L.output w) i a) := by
              rw [Finset.sum_comm]
      -- Sum over i : Fin K and average over x : Fin K -> Fin 2.
      have hdecomp : ∀ x : Fin K → Fin 2,
          behavExpectedGap L (c2MDP N B hN hB x) (c2Expert B x) =
            ∑ i : Fin K, ∑ w : Transcript (Fin (c2Size B)) (Fin 2) (H + 1) N,
              transcriptProb L (c2MDP N B hN hB x) (c2Expert B x) w *
                (c2Prob N B * ((H + 1 : ℕ) : ℝ) - c2Weight N (H + 1) B (L.output w) i (x i)) := by
        intro x
        unfold behavExpectedGap
        simp_rw [c2_gap_decomp hN hB x, Finset.mul_sum]
        rw [Finset.sum_comm]
      have havg_ge : (K : ℝ) * (c2Prob N B * ((H + 1 : ℕ) : ℝ) / 4) ≤
          (1 / (Fintype.card (Fin K → Fin 2) : ℝ)) *
            ∑ x : Fin K → Fin 2, behavExpectedGap L (c2MDP N B hN hB x) (c2Expert B x) := by
        simp_rw [hdecomp]
        rw [Finset.sum_comm]
        have hper_i : ∀ i : Fin K,
            (Fintype.card (Fin K → Fin 2) : ℝ) * (c2Prob N B * ((H + 1 : ℕ) : ℝ) / 4) ≤
              ∑ x : Fin K → Fin 2, ∑ w : Transcript (Fin (c2Size B)) (Fin 2) (H + 1) N,
                transcriptProb L (c2MDP N B hN hB x) (c2Expert B x) w *
                  (c2Prob N B * ((H + 1 : ℕ) : ℝ) - c2Weight N (H + 1) B (L.output w) i (x i)) := by
          intro i
          have hinv := sum_fun_update_eq (α := Fin 2) i (fun x =>
            ∑ w : Transcript (Fin (c2Size B)) (Fin 2) (H + 1) N,
              transcriptProb L (c2MDP N B hN hB x) (c2Expert B x) w *
                (c2Prob N B * ((H + 1 : ℕ) : ℝ) - c2Weight N (H + 1) B (L.output w) i (x i)))
          rw [Fintype.card_fin, Nat.cast_ofNat] at hinv
          have hsum_ge : ∑ _x : Fin K → Fin 2, (c2Prob N B * ((H + 1 : ℕ) : ℝ) / 4) ≤
              ∑ x : Fin K → Fin 2, (1 / 2 : ℝ) * ∑ a : Fin 2,
                ∑ w : Transcript (Fin (c2Size B)) (Fin 2) (H + 1) N,
                  transcriptProb L (c2MDP N B hN hB (Function.update x i a))
                    (c2Expert B (Function.update x i a)) w *
                    (c2Prob N B * ((H + 1 : ℕ) : ℝ) - c2Weight N (H + 1) B (L.output w) i a) :=
            Finset.sum_le_sum fun x _ => by
              simpa [Function.update_self] using hcoord x i
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at hsum_ge
          have hupd : ∑ x : Fin K → Fin 2, ∑ a : Fin 2,
                ∑ w : Transcript (Fin (c2Size B)) (Fin 2) (H + 1) N,
                  transcriptProb L (c2MDP N B hN hB (Function.update x i a))
                    (c2Expert B (Function.update x i a)) w *
                    (c2Prob N B * ((H + 1 : ℕ) : ℝ) - c2Weight N (H + 1) B (L.output w) i a) =
              2 * ∑ x : Fin K → Fin 2, ∑ w : Transcript (Fin (c2Size B)) (Fin 2) (H + 1) N,
                transcriptProb L (c2MDP N B hN hB x) (c2Expert B x) w *
                  (c2Prob N B * ((H + 1 : ℕ) : ℝ) - c2Weight N (H + 1) B (L.output w) i (x i)) := by
            convert hinv using 3 with x a
            simp [Function.update_self]
          rw [hupd] at hsum_ge
          linarith
        have htot : (Fintype.card (Fin K → Fin 2) : ℝ) *
              ((K : ℝ) * (c2Prob N B * ((H + 1 : ℕ) : ℝ) / 4)) ≤
            ∑ i : Fin K, ∑ x : Fin K → Fin 2, ∑ w : Transcript (Fin (c2Size B)) (Fin 2) (H + 1) N,
              transcriptProb L (c2MDP N B hN hB x) (c2Expert B x) w *
                (c2Prob N B * ((H + 1 : ℕ) : ℝ) - c2Weight N (H + 1) B (L.output w) i (x i)) := by
          calc (Fintype.card (Fin K → Fin 2) : ℝ) * ((K : ℝ) * (c2Prob N B * ((H + 1 : ℕ) : ℝ) / 4))
              = ∑ _i : Fin K, (Fintype.card (Fin K → Fin 2) : ℝ) *
                  (c2Prob N B * ((H + 1 : ℕ) : ℝ) / 4) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
            _ ≤ _ := Finset.sum_le_sum fun i _ => hper_i i
        calc (K : ℝ) * (c2Prob N B * ((H + 1 : ℕ) : ℝ) / 4)
            = (1 / (Fintype.card (Fin K → Fin 2) : ℝ)) *
                ((Fintype.card (Fin K → Fin 2) : ℝ) *
                  ((K : ℝ) * (c2Prob N B * ((H + 1 : ℕ) : ℝ) / 4))) := by
              field_simp [hcard_pos.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left htot (by positivity)
      have hmin_eq : min (((H + 1 : ℕ) : ℝ) / 4) (((H + 1 : ℕ) : ℝ) * (K : ℝ) / (8 * (N : ℝ))) =
          (K : ℝ) * (c2Prob N B * ((H + 1 : ℕ) : ℝ) / 4) := by
        have hKposr : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos
        have hNposr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
        unfold c2Prob
        rw [show (K : ℝ) * (min (1 / (K : ℝ)) (1 / (2 * (N : ℝ))) * ((H + 1 : ℕ) : ℝ) / 4) =
              ((K : ℝ) * ((H + 1 : ℕ) : ℝ) / 4) * min (1 / (K : ℝ)) (1 / (2 * (N : ℝ))) by ring]
        rw [mul_min_of_nonneg _ _ (by positivity)]
        congr 1
        · field_simp [hKposr.ne']
        · field_simp [hNposr.ne']
          ring
      rwa [hmin_eq]
    obtain ⟨x, hx⟩ := hex
    exact ⟨c2Instance N (H + 1) B μ hN hB hμ1 x, hx⟩

-- Section 5C: Construction I (K disjoint needle cycles of length L).

def c1Size (B L K : ℕ) : ℕ := K * L + 1 + (B - L ^ K)

def c1Prob (N L K : ℕ) : ℝ :=
  min (1 / (K : ℝ)) (((L / 2 : ℕ) : ℝ) / (2 * (N : ℝ)))

lemma c1Prob_props {N L K : ℕ} (hN : 1 ≤ N) (hL : 4 ≤ L) (hK : 1 ≤ K) :
    2 ≤ L / 2 ∧ 0 < c1Prob N L K ∧
    (K : ℝ) * c1Prob N L K ≤ 1 ∧
    (N : ℝ) * c1Prob N L K ≤ ((L / 2 : ℕ) : ℝ) / 2 := by
  have hm : 2 ≤ L / 2 := by omega
  have hmpos : (0 : ℝ) < ((L / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine ⟨hm, lt_min (by positivity) (by positivity), ?_, ?_⟩
  · calc (K : ℝ) * c1Prob N L K
        ≤ (K : ℝ) * (1 / (K : ℝ)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hKpos.le
      _ = 1 := by field_simp [hKpos.ne']
  · calc (N : ℝ) * c1Prob N L K
        ≤ (N : ℝ) * (((L / 2 : ℕ) : ℝ) / (2 * (N : ℝ))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hNpos.le
      _ = ((L / 2 : ℕ) : ℝ) / 2 := by field_simp [hNpos.ne']

lemma cycle_idx_lt {K L : ℕ} (i : Fin K) (j : Fin L) : i.1 * L + j.1 < K * L := by
  calc i.1 * L + j.1 < i.1 * L + L := Nat.add_lt_add_left j.2 _
    _ = (i.1 + 1) * L := by ring
    _ ≤ K * L := Nat.mul_le_mul_right L i.2

def c1State (B L K : ℕ) (i : Fin K) (j : Fin L) : Fin (c1Size B L K) :=
  ⟨i.1 * L + j.1, by have := cycle_idx_lt i j; unfold c1Size; omega⟩

lemma c1State_lt {B L K : ℕ} (i : Fin K) (j : Fin L) :
    (c1State B L K i j).1 < K * L := cycle_idx_lt i j

lemma c1State_div {B L K : ℕ} (i : Fin K) (j : Fin L) :
    (c1State B L K i j).1 / L = i.1 := by
  have hL : 0 < L := Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
  dsimp only [c1State]
  rw [mul_comm i.1 L, Nat.mul_add_div hL, Nat.div_eq_of_lt j.2, add_zero]

lemma c1State_mod {B L K : ℕ} (i : Fin K) (j : Fin L) :
    (c1State B L K i j).1 % L = j.1 := by
  dsimp only [c1State]
  rw [mul_comm i.1 L, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]

lemma c1State_inj {B L K : ℕ} {i₁ i₂ : Fin K} {j₁ j₂ : Fin L}
    (h : c1State B L K i₁ j₁ = c1State B L K i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hd : i₁.1 = i₂.1 := by
    rw [← c1State_div (B := B) i₁ j₁, ← c1State_div (B := B) i₂ j₂, h]
  have hm : j₁.1 = j₂.1 := by
    rw [← c1State_mod (B := B) i₁ j₁, ← c1State_mod (B := B) i₂ j₂, h]
  exact ⟨Fin.ext hd, Fin.ext hm⟩

lemma div_lt_of_lt_mul {s K L : ℕ} (hs : s < K * L) : s / L < K := by
  by_cases hL : L = 0
  · subst hL; simp at hs
  · exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])

def fwdDist (L j jStar : ℕ) : ℕ := (jStar + L - j) % L

lemma fwdDist_lt {L : ℕ} (hL : 0 < L) (j jStar : ℕ) : fwdDist L j jStar < L :=
  Nat.mod_lt _ hL

lemma fwdDist_self {L j : ℕ} (hj : j < L) : fwdDist L j j = 0 := by
  unfold fwdDist
  have : j + L - j = L := by omega
  rw [this, Nat.mod_self]

lemma fwdDist_succ_self {L j : ℕ} (hL : 1 ≤ L) (hj : j < L) :
    fwdDist L ((j + 1) % L) j = L - 1 := by
  unfold fwdDist
  by_cases hlt : j + 1 < L
  · rw [Nat.mod_eq_of_lt hlt]
    have h1 : j + L - (j + 1) = L - 1 := by omega
    rw [h1, Nat.mod_eq_of_lt (by omega)]
  · have hEq : j + 1 = L := by omega
    rw [hEq, Nat.mod_self, Nat.sub_zero]
    have h1 : j + L = L + (L - 1) := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

lemma fwdDist_succ_ne {L j jStar : ℕ} (hj : j < L) (hjs : jStar < L) (hne : j ≠ jStar) :
    fwdDist L ((j + 1) % L) jStar + 1 = fwdDist L j jStar := by
  unfold fwdDist
  by_cases hlt : j < jStar
  · have h1 : j + 1 < L := by omega
    rw [Nat.mod_eq_of_lt h1]
    have ha : jStar + L - (j + 1) = L + (jStar - (j + 1)) := by omega
    have hb : jStar + L - j = L + (jStar - j) := by omega
    rw [ha, hb, Nat.add_mod_left, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · by_cases h1 : j + 1 < L
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    · have hEq : j + 1 = L := by omega
      rw [hEq, Nat.mod_self, Nat.sub_zero]
      have ha : (jStar + L) % L = jStar := by
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hjs]
      have hb : (jStar + L - j) % L = jStar + 1 := by
        have h1 : jStar + L - j = jStar + 1 := by omega
        rw [h1, Nat.mod_eq_of_lt (by omega)]
      rw [ha, hb]

lemma fwdDist_inv {L a b : ℕ} (ha : a < L) (hb : b < L) :
    (b + L - (b + L - a) % L) % L = a := by
  by_cases h1 : a ≤ b
  · have hmod : (b + L - a) % L = b - a := by
      have : b + L - a = (b - a) + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have : b + L - (b - a) = a + L := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  · have hmod : (b + L - a) % L = b + L - a := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have : b + L - (b + L - a) = a := by omega
    rw [this, Nat.mod_eq_of_lt ha]

def fwdDistEquiv {L : ℕ} (hL : 0 < L) (jStar : Fin L) : Fin L ≃ Fin L where
  toFun j := ⟨fwdDist L j.1 jStar.1, fwdDist_lt hL j.1 jStar.1⟩
  invFun d := ⟨(jStar.1 + L - d.1) % L, Nat.mod_lt _ hL⟩
  left_inv j := Fin.ext (fwdDist_inv j.2 jStar.2)
  right_inv d := Fin.ext (fwdDist_inv d.2 jStar.2)

lemma sum_fin_cast (L : ℕ) :
    ∑ d : Fin L, (d.1 : ℝ) = (L : ℝ) * ((L : ℝ) - 1) / 2 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

def c1P0 (N B L K : ℕ) (hN : 1 ≤ N) (hL : 4 ≤ L) (hK : 1 ≤ K) :
    FinDist (Fin (c1Size B L K)) where
  prob s :=
    if s.1 < K * L then c1Prob N L K / (L : ℝ)
    else if s.1 = K * L then 1 - (K : ℝ) * c1Prob N L K
    else 0
  nonneg s := by
    have hp := c1Prob_props hN hL hK
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    split_ifs
    · exact div_nonneg hp.2.1.le hLpos.le
    · linarith [hp.2.2.1]
    · exact le_refl 0
  sum_eq_one := by
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hKLlt : K * L < c1Size B L K := by unfold c1Size; omega
    have hterm : ∀ s : Fin (c1Size B L K),
        (if s.1 < K * L then c1Prob N L K / (L : ℝ)
          else if s.1 = K * L then 1 - (K : ℝ) * c1Prob N L K else 0) =
        (if s.1 < K * L then c1Prob N L K / (L : ℝ) else 0) +
        (if s = ⟨K * L, hKLlt⟩ then 1 - (K : ℝ) * c1Prob N L K else 0) := by
      intro s
      by_cases h1 : s.1 < K * L
      · have hne : s ≠ ⟨K * L, hKLlt⟩ := fun hc => by
          have : s.1 = K * L := congrArg Fin.val hc; omega
        rw [if_pos h1, if_pos h1, if_neg hne, add_zero]
      · by_cases h2 : s.1 = K * L
        · have heq : s = ⟨K * L, hKLlt⟩ := Fin.ext h2
          rw [if_neg h1, if_pos h2, if_neg h1, if_pos heq, zero_add]
        · have hne : s ≠ ⟨K * L, hKLlt⟩ := fun hc => h2 (congrArg Fin.val hc)
          rw [if_neg h1, if_neg h2, if_neg h1, if_neg hne, add_zero]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hcount : (Finset.univ.filter fun s : Fin (c1Size B L K) => s.1 < K * L).card = K * L := by
      let f : Fin (K * L) → Fin (c1Size B L K) := fun t => ⟨t.1, by unfold c1Size; omega⟩
      have hcard := Finset.card_image_of_injective (s := Finset.univ)
        (f := f) (fun a b h => Fin.ext (by simpa [f] using congrArg Fin.val h))
      have himg : Finset.univ.image f =
          Finset.univ.filter (fun s : Fin (c1Size B L K) => s.1 < K * L) := by
        ext s
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, f]
        constructor
        · rintro ⟨t, rfl⟩; exact t.2
        · intro hs; exact ⟨⟨s.1, hs⟩, Fin.ext rfl⟩
      rw [← himg, hcard, Finset.card_univ, Fintype.card_fin]
    have hsum1 : ∑ s : Fin (c1Size B L K), (if s.1 < K * L then c1Prob N L K / (L : ℝ) else 0) =
        (K : ℝ) * c1Prob N L K := by
      rw [← Finset.sum_filter, Finset.sum_const, hcount, nsmul_eq_mul, Nat.cast_mul]
      field_simp [hLpos.ne']
    rw [hsum1]
    simp

def c1Next (B L K : ℕ) (hL : 0 < L) (s : Fin (c1Size B L K)) (a : Fin 2) : Fin (c1Size B L K) :=
  if hs : s.1 < K * L then
    if a = 0 then
      c1State B L K ⟨s.1 / L, div_lt_of_lt_mul hs⟩ ⟨(s.1 % L + 1) % L, Nat.mod_lt _ hL⟩
    else s
  else s

lemma c1Next_act0_of_lt {B L K : ℕ} (hL : 0 < L) (s : Fin (c1Size B L K)) (hs : s.1 < K * L) :
    c1Next B L K hL s 0 =
      c1State B L K ⟨s.1 / L, div_lt_of_lt_mul hs⟩ ⟨(s.1 % L + 1) % L, Nat.mod_lt _ hL⟩ := by
  unfold c1Next
  rw [dif_pos hs, if_pos rfl]

lemma c1Next_act1 {B L K : ℕ} (hL : 0 < L) (s : Fin (c1Size B L K)) :
    c1Next B L K hL s 1 = s := by
  unfold c1Next
  split_ifs with hs ha
  · exact absurd ha (by decide)
  · rfl
  · rfl

lemma c1Next_mem_cycle_iff {B L K : ℕ} (hL : 0 < L) (i : Fin K)
    (s : Fin (c1Size B L K)) (a : Fin 2) :
    ((c1Next B L K hL s a).1 < K * L ∧ (c1Next B L K hL s a).1 / L = i.1) ↔
      (s.1 < K * L ∧ s.1 / L = i.1) := by
  unfold c1Next
  by_cases hs : s.1 < K * L
  · rw [dif_pos hs]
    by_cases ha : a = 0
    · rw [if_pos ha]
      have h1 : (c1State B L K ⟨s.1 / L, div_lt_of_lt_mul hs⟩
          ⟨(s.1 % L + 1) % L, Nat.mod_lt _ hL⟩).1 < K * L := c1State_lt _ _
      have h2 : (c1State B L K ⟨s.1 / L, div_lt_of_lt_mul hs⟩
          ⟨(s.1 % L + 1) % L, Nat.mod_lt _ hL⟩).1 / L = s.1 / L := c1State_div _ _
      rw [h2]
      exact ⟨fun h => ⟨hs, h.2⟩, fun h => ⟨h1, h.2⟩⟩
    · rw [if_neg ha]
  · rw [dif_neg hs]

def c1BaseMDP (N B L K : ℕ) (hN : 1 ≤ N) (hL : 4 ≤ L) (hK : 1 ≤ K) :
    FiniteMDP (Fin (c1Size B L K)) (Fin 2) where
  P0 := c1P0 N B L K hN hL hK
  P s a := FinDist.point (c1Next B L K (by omega) s a)
  r _ _ := 0
  r_nonneg _ _ := le_refl 0
  r_le_one _ _ := by norm_num

def c1MDP (N B L K : ℕ) (hN : 1 ≤ N) (hL : 4 ≤ L) (hK : 1 ≤ K)
    (θ : Fin K → Fin L) : FiniteMDP (Fin (c1Size B L K)) (Fin 2) where
  P0 := c1P0 N B L K hN hL hK
  P s a := FinDist.point (c1Next B L K (by omega) s a)
  r s a :=
    if hs : s.1 < K * L then
      if s.1 % L = (θ ⟨s.1 / L, div_lt_of_lt_mul hs⟩).1 ∧ a = 1 then 1 else 0
    else 0
  r_nonneg _ _ := by split_ifs <;> norm_num
  r_le_one _ _ := by split_ifs <;> norm_num

def c1CycleMDP (N B L K : ℕ) (hN : 1 ≤ N) (hL : 4 ≤ L) (hK : 1 ≤ K)
    (θ : Fin K → Fin L) (i : Fin K) : FiniteMDP (Fin (c1Size B L K)) (Fin 2) where
  P0 := c1P0 N B L K hN hL hK
  P s a := FinDist.point (c1Next B L K (by omega) s a)
  r s a := if s = c1State B L K i (θ i) ∧ a = 1 then 1 else 0
  r_nonneg _ _ := by split_ifs <;> norm_num
  r_le_one _ _ := by split_ifs <;> norm_num

def c1Expert (B L K : ℕ) (θ : Fin K → Fin L) : Fin (c1Size B L K) → Fin 2 :=
  fun s =>
    if hs : s.1 < K * L then
      if s.1 % L = (θ ⟨s.1 / L, div_lt_of_lt_mul hs⟩).1 then 1 else 0
    else 0

def c1NullExpert (B L K : ℕ) (θ : Fin K → Fin L) (i : Fin K) : Fin (c1Size B L K) → Fin 2 :=
  fun s => if s.1 < K * L ∧ s.1 / L = i.1 then 0 else c1Expert B L K θ s

def c1PadPol (B L K : ℕ) (k : Fin (B - L ^ K)) : Fin (c1Size B L K) → Fin 2 :=
  fun s => if s.1 = K * L + 1 + k.1 then 1 else 0

def c1Class (B L K : ℕ) : Finset (Fin (c1Size B L K) → Fin 2) :=
  (Finset.univ.image (c1Expert B L K)) ∪ (Finset.univ.image (c1PadPol B L K))

lemma c1Class_card {B L K : ℕ} (hpow : L ^ K ≤ B) : (c1Class B L K).card = B := by
  have hinj1 : Function.Injective (c1Expert B L K) := by
    intro θ₁ θ₂ heq
    funext i
    have h := congrFun heq (c1State B L K i (θ₁ i))
    have hlt : (c1State B L K i (θ₁ i)).1 < K * L := cycle_idx_lt i (θ₁ i)
    have hdiv : (⟨(c1State B L K i (θ₁ i)).1 / L, div_lt_of_lt_mul hlt⟩ : Fin K) = i :=
      Fin.ext (c1State_div i (θ₁ i))
    have hmod : (c1State B L K i (θ₁ i)).1 % L = (θ₁ i).1 := c1State_mod i (θ₁ i)
    simp only [c1Expert, dif_pos hlt, hdiv, hmod, ↓reduceIte] at h
    by_cases hEq : (θ₁ i).1 = (θ₂ i).1
    · exact Fin.ext hEq
    · rw [if_neg hEq] at h
      exact absurd h (by decide)
  have hinj2 : Function.Injective (c1PadPol B L K) := by
    intro k₁ k₂ heq
    have h := congrFun heq ⟨K * L + 1 + k₁.1, by unfold c1Size; omega⟩
    simp only [c1PadPol, ↓reduceIte] at h
    by_cases hEq : K * L + 1 + k₁.1 = K * L + 1 + k₂.1
    · exact Fin.ext (by omega)
    · rw [if_neg hEq] at h
      exact absurd h (by decide)
  have hdisj : Disjoint (Finset.univ.image (c1Expert B L K)) (Finset.univ.image (c1PadPol B L K)) := by
    rw [Finset.disjoint_left]
    intro π h1 h2
    obtain ⟨θ, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨k, _, heq⟩ := Finset.mem_image.mp h2
    have h := congrFun heq ⟨K * L + 1 + k.1, by unfold c1Size; omega⟩
    have hge : ¬ (K * L + 1 + k.1 < K * L) := by omega
    simp [c1Expert, c1PadPol, hge] at h
  unfold c1Class
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj1,
    Finset.card_image_of_injective _ hinj2, Finset.card_univ, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  omega

lemma c1_VExpert {N B L K : ℕ} (hN : 1 ≤ N) (hL : 4 ≤ L) (hK : 1 ≤ K)
    (θ : Fin K → Fin L) :
    ∀ (k : ℕ) (s : Fin (c1Size B L K)),
      VExpert (c1MDP N B L K hN hL hK θ) (c1Expert B L K θ) k s =
        if hs : s.1 < K * L then
          max (0 : ℝ) ((k : ℝ) - (fwdDist L (s.1 % L) (θ ⟨s.1 / L, div_lt_of_lt_mul hs⟩).1 : ℝ))
        else 0
  | 0, s => by
    simp only [VExpert]
    split_ifs with hs
    · symm
      have hd : (0 : ℝ) ≤ (fwdDist L (s.1 % L) (θ ⟨s.1 / L, div_lt_of_lt_mul hs⟩).1 : ℝ) :=
        Nat.cast_nonneg _
      exact max_eq_left (by simp only [Nat.cast_zero]; linarith)
    · rfl
  | k + 1, s => by
    rw [VExpert]
    have hP : ∑ s' : Fin (c1Size B L K),
        ((c1MDP N B L K hN hL hK θ).P s (c1Expert B L K θ s)).prob s' *
          VExpert (c1MDP N B L K hN hL hK θ) (c1Expert B L K θ) k s' =
        VExpert (c1MDP N B L K hN hL hK θ) (c1Expert B L K θ) k
          (c1Next B L K (by omega) s (c1Expert B L K θ s)) :=
      FinDist.sum_point_mul _ _
    rw [hP, c1_VExpert hN hL hK θ k _]
    by_cases hs : s.1 < K * L
    · have hi : s.1 / L < K := div_lt_of_lt_mul hs
      have hj : s.1 % L < L := Nat.mod_lt _ (by omega)
      by_cases hstar : s.1 % L = (θ ⟨s.1 / L, hi⟩).1
      · have hexp : c1Expert B L K θ s = 1 := by simp only [c1Expert, dif_pos hs, if_pos hstar]
        have hr : (c1MDP N B L K hN hL hK θ).r s (c1Expert B L K θ s) = 1 := by
          simp only [c1MDP, dif_pos hs, hexp, hstar, and_self, ↓reduceIte]
        have hnx : c1Next B L K (by omega) s (c1Expert B L K θ s) = s := by
          rw [hexp]; exact c1Next_act1 (by omega) s
        rw [hr, hnx, dif_pos hs, dif_pos hs, hstar, fwdDist_self (θ ⟨s.1 / L, hi⟩).2]
        simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
        rw [max_eq_right (Nat.cast_nonneg k), max_eq_right (by positivity)]
        ring
      · have hexp : c1Expert B L K θ s = 0 := by simp only [c1Expert, dif_pos hs, if_neg hstar]
        have hr : (c1MDP N B L K hN hL hK θ).r s (c1Expert B L K θ s) = 0 := by
          simp only [c1MDP, dif_pos hs, hexp, hstar, false_and, ↓reduceIte]
        have hnx : c1Next B L K (by omega) s (c1Expert B L K θ s) =
            c1State B L K ⟨s.1 / L, hi⟩ ⟨(s.1 % L + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
          rw [hexp]; exact c1Next_act0_of_lt (by omega) s hs
        have hnx_lt : (c1Next B L K (by omega) s (c1Expert B L K θ s)).1 < K * L := by
          rw [hnx]; exact c1State_lt _ _
        have hnx_div : (c1Next B L K (by omega) s (c1Expert B L K θ s)).1 / L = s.1 / L := by
          rw [hnx]; exact c1State_div _ _
        have hnx_mod : (c1Next B L K (by omega) s (c1Expert B L K θ s)).1 % L = (s.1 % L + 1) % L := by
          rw [hnx]; exact c1State_mod _ _
        rw [hr, zero_add, dif_pos hnx_lt, dif_pos hs]
        have hfin : (⟨(c1Next B L K (by omega) s (c1Expert B L K θ s)).1 / L,
            div_lt_of_lt_mul hnx_lt⟩ : Fin K) = ⟨s.1 / L, hi⟩ := Fin.ext hnx_div
        rw [hfin, hnx_mod]
        have hd := fwdDist_succ_ne hj (θ ⟨s.1 / L, hi⟩).2 hstar
        have hdr : (fwdDist L ((s.1 % L + 1) % L) (θ ⟨s.1 / L, hi⟩).1 : ℝ) + 1 =
            (fwdDist L (s.1 % L) (θ ⟨s.1 / L, hi⟩).1 : ℝ) := by exact_mod_cast hd
        congr 1
        push_cast
        linarith
    · have hr : (c1MDP N B L K hN hL hK θ).r s (c1Expert B L K θ s) = 0 := by
        simp only [c1MDP, dif_neg hs]
      have hnx : c1Next B L K (by omega) s (c1Expert B L K θ s) = s := by
        simp only [c1Next, dif_neg hs]
      rw [hr, hnx, dif_neg hs, dif_neg hs, add_zero]

lemma fin2_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by
  have := a.2
  by_cases h : a.1 = 0
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext (by omega))

lemma c1_recoverable {N H B L K : ℕ} {μ : ℝ}
    (hN : 1 ≤ N) (hL : 4 ≤ L) (hK : 1 ≤ K) (hLμ : (L : ℝ) ≤ μ)
    (θ : Fin K → Fin L) :
    Recoverable (c1MDP N B L K hN hL hK θ) H (c1Expert B L K θ) μ := by
  intro h s a
  have hsub : H - h.1 = (H - h.1 - 1) + 1 := by omega
  by_cases hEq : a = c1Expert B L K θ s
  · rw [hEq, hsub, VExpert_succ, Nat.add_sub_cancel, sub_self]
    linarith [show (0 : ℝ) ≤ (L : ℝ) from Nat.cast_nonneg L]
  · rw [c1_VExpert hN hL hK θ (H - h.1) s]
    unfold QExpert
    have hP : ∑ s' : Fin (c1Size B L K), ((c1MDP N B L K hN hL hK θ).P s a).prob s' *
        VExpert (c1MDP N B L K hN hL hK θ) (c1Expert B L K θ) (H - h.1 - 1) s' =
        VExpert (c1MDP N B L K hN hL hK θ) (c1Expert B L K θ) (H - h.1 - 1)
          (c1Next B L K (by omega) s a) := FinDist.sum_point_mul _ _
    rw [hP, c1_VExpert hN hL hK θ (H - h.1 - 1) _]
    by_cases hs : s.1 < K * L
    · have hi : s.1 / L < K := div_lt_of_lt_mul hs
      have hj : s.1 % L < L := Nat.mod_lt _ (by omega)
      by_cases hstar : s.1 % L = (θ ⟨s.1 / L, hi⟩).1
      · have hexp : c1Expert B L K θ s = 1 := by simp only [c1Expert, dif_pos hs, if_pos hstar]
        have ha0 : a = 0 := by rcases fin2_eq_zero_or_one a with rfl | rfl; exact rfl; exact absurd hexp.symm hEq
        rw [ha0]
        have hr : (c1MDP N B L K hN hL hK θ).r s 0 = 0 := by simp [c1MDP, hs]
        have hnx : c1Next B L K (by omega) s 0 =
            c1State B L K ⟨s.1 / L, hi⟩ ⟨(s.1 % L + 1) % L, Nat.mod_lt _ (by omega)⟩ :=
          c1Next_act0_of_lt (by omega) s hs
        have hnx_lt : (c1Next B L K (by omega) s 0).1 < K * L := by rw [hnx]; exact c1State_lt _ _
        have hnx_div : (c1Next B L K (by omega) s 0).1 / L = s.1 / L := by rw [hnx]; exact c1State_div _ _
        have hnx_mod : (c1Next B L K (by omega) s 0).1 % L = (s.1 % L + 1) % L := by
          rw [hnx]; exact c1State_mod _ _
        rw [hr, zero_add, dif_pos hs, dif_pos hnx_lt]
        have hfin : (⟨(c1Next B L K (by omega) s 0).1 / L, div_lt_of_lt_mul hnx_lt⟩ : Fin K) =
            ⟨s.1 / L, hi⟩ := Fin.ext hnx_div
        rw [hfin, hnx_mod, hstar, fwdDist_self (θ ⟨s.1 / L, hi⟩).2,
          fwdDist_succ_self (by omega) (θ ⟨s.1 / L, hi⟩).2]
        have hL1 : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
          have : (1 : ℕ) ≤ L := by omega
          rw [Nat.cast_sub this]; simp
        have hH1 : ((H - h.1 : ℕ) : ℝ) = ((H - h.1 - 1 : ℕ) : ℝ) + 1 := by
          rw [hsub]; push_cast; ring
        rw [Nat.cast_zero, sub_zero, max_eq_right (Nat.cast_nonneg _), hL1]
        have hmax : ((H - h.1 - 1 : ℕ) : ℝ) - ((L : ℝ) - 1) ≤
            max (0 : ℝ) (((H - h.1 - 1 : ℕ) : ℝ) - ((L : ℝ) - 1)) := le_max_right _ _
        linarith
      · have hexp : c1Expert B L K θ s = 0 := by simp only [c1Expert, dif_pos hs, if_neg hstar]
        have ha1 : a = 1 := by rcases fin2_eq_zero_or_one a with rfl | rfl; exact absurd hexp.symm hEq; exact rfl
        rw [ha1]
        have hr : (c1MDP N B L K hN hL hK θ).r s 1 = 0 := by simp [c1MDP, hs, hstar]
        have hnx : c1Next B L K (by omega) s 1 = s := c1Next_act1 (by omega) s
        rw [hr, zero_add, hnx, dif_pos hs, dif_pos hs]
        have hH1 : ((H - h.1 : ℕ) : ℝ) = ((H - h.1 - 1 : ℕ) : ℝ) + 1 := by
          rw [hsub]; push_cast; ring
        have h1 : max (0 : ℝ) (((H - h.1 : ℕ) : ℝ) - (fwdDist L (s.1 % L) (θ ⟨s.1 / L, hi⟩).1 : ℝ)) -
            max (0 : ℝ) (((H - h.1 - 1 : ℕ) : ℝ) - (fwdDist L (s.1 % L) (θ ⟨s.1 / L, hi⟩).1 : ℝ)) ≤ 1 := by
          rw [hH1]
          have ha : (0 : ℝ) ≤ max (0 : ℝ) (((H - h.1 - 1 : ℕ) : ℝ) - (fwdDist L (s.1 % L) (θ ⟨s.1 / L, hi⟩).1 : ℝ)) :=
            le_max_left _ _
          have hb : ((H - h.1 - 1 : ℕ) : ℝ) - (fwdDist L (s.1 % L) (θ ⟨s.1 / L, hi⟩).1 : ℝ) ≤
              max (0 : ℝ) (((H - h.1 - 1 : ℕ) : ℝ) - (fwdDist L (s.1 % L) (θ ⟨s.1 / L, hi⟩).1 : ℝ)) :=
            le_max_right _ _
          exact sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))
        have hLge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
        linarith
    · have hr : (c1MDP N B L K hN hL hK θ).r s a = 0 := by simp [c1MDP, hs]
      have hnx : c1Next B L K (by omega) s a = s := by simp [c1Next, hs]
      rw [hr, hnx, dif_neg hs, dif_neg hs, add_zero, sub_self]
      linarith [show (0 : ℝ) ≤ (L : ℝ) from Nat.cast_nonneg L]

def c1Instance (N H B L K : ℕ) (μ : ℝ)
    (hN : 1 ≤ N) (hL : 4 ≤ L) (hK : 1 ≤ K) (hLμ : (L : ℝ) ≤ μ) (hpow : L ^ K ≤ B)
    (θ : Fin K → Fin L) : AdmissibleInstance H B μ where
  nS := c1Size B L K
  nA := 2
  M := c1MDP N B L K hN hL hK θ
  ℬ := c1Class B L K
  πE := c1Expert B L K θ
  hCard := c1Class_card hpow
  hMem := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨θ, Finset.mem_univ θ, rfl⟩)
  hRec := c1_recoverable hN hL hK hLμ θ

-- Per-cycle exact VExpert and Bellman optimality for c1CycleMDP.
lemma c1Cycle_VExpert {N B L K : ℕ} (hN : 1 ≤ N) (hL : 4 ≤ L) (hK : 1 ≤ K)
    (θ : Fin K → Fin L) (i : Fin K) :
    ∀ (k : ℕ) (s : Fin (c1Size B L K)),
      VExpert (c1CycleMDP N B L K hN hL hK θ i) (c1Expert B L K θ) k s =
        if s.1 < K * L ∧ s.1 / L = i.1 then
          max (0 : ℝ) ((k : ℝ) - (fwdDist L (s.1 % L) (θ i).1 : ℝ))
        else 0
  | 0, s => by
    simp only [VExpert]
    split_ifs
    · symm; exact max_eq_left (by simp only [Nat.cast_zero]; linarith [Nat.cast_nonneg (α := ℝ) (fwdDist L (s.1 % L) (θ i).1)])
    · rfl
  | k + 1, s => by
    rw [VExpert]
    have hP : ∑ s' : Fin (c1Size B L K),
        ((c1CycleMDP N B L K hN hL hK θ i).P s (c1Expert B L K θ s)).prob s' *
          VExpert (c1CycleMDP N B L K hN hL hK θ i) (c1Expert B L K θ) k s' =
        VExpert (c1CycleMDP N B L K hN hL hK θ i) (c1Expert B L K θ) k
          (c1Next B L K (by omega) s (c1Expert B L K θ s)) := FinDist.sum_point_mul _ _
    rw [hP, c1Cycle_VExpert hN hL hK θ i k _]
    by_cases hci : s.1 < K * L ∧ s.1 / L = i.1
    · obtain ⟨hs, hdiv⟩ := hci
      have hj : s.1 % L < L := Nat.mod_lt _ (by omega)
      have hs_eq : s = c1State B L K i ⟨s.1 % L, hj⟩ := by
        refine Fin.ext ?_
        dsimp only [c1State]
        have := Nat.div_add_mod s.1 L
        rw [hdiv] at this
        linarith
      have hfin : (⟨s.1 / L, div_lt_of_lt_mul hs⟩ : Fin K) = i := Fin.ext hdiv
      by_cases hstar : s.1 % L = (θ i).1
      · have hexp : c1Expert B L K θ s = 1 := by simp only [c1Expert, dif_pos hs, hfin, if_pos hstar]
        have hst : s = c1State B L K i (θ i) := by rw [hs_eq]; congr 1; exact Fin.ext hstar
        have hr : (c1CycleMDP N B L K hN hL hK θ i).r s (c1Expert B L K θ s) = 1 := by
          rw [hexp, hst]; simp [c1CycleMDP]
        have hnx : c1Next B L K (by omega) s (c1Expert B L K θ s) = s := by
          rw [hexp]; exact c1Next_act1 (by omega) s
        rw [hr, hnx, if_pos ⟨hs, hdiv⟩, if_pos ⟨hs, hdiv⟩, hstar, fwdDist_self (θ i).2]
        simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
        rw [max_eq_right (Nat.cast_nonneg k), max_eq_right (by positivity)]
        ring
      · have hexp : c1Expert B L K θ s = 0 := by simp only [c1Expert, dif_pos hs, hfin, if_neg hstar]
        have hr : (c1CycleMDP N B L K hN hL hK θ i).r s (c1Expert B L K θ s) = 0 := by
          simp only [c1CycleMDP, hexp]
          exact if_neg fun hc => absurd hc.2 (by decide)
        have hnx : c1Next B L K (by omega) s (c1Expert B L K θ s) =
            c1State B L K i ⟨(s.1 % L + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
          rw [hexp, c1Next_act0_of_lt (by omega) s hs]
          congr 1
        have hnx_ci : (c1Next B L K (by omega) s (c1Expert B L K θ s)).1 < K * L ∧
            (c1Next B L K (by omega) s (c1Expert B L K θ s)).1 / L = i.1 := by
          rw [hnx]; exact ⟨c1State_lt _ _, c1State_div _ _⟩
        have hnx_mod : (c1Next B L K (by omega) s (c1Expert B L K θ s)).1 % L = (s.1 % L + 1) % L := by
          rw [hnx]; exact c1State_mod _ _
        rw [hr, zero_add, if_pos hnx_ci, if_pos ⟨hs, hdiv⟩, hnx_mod]
        have hd := fwdDist_succ_ne hj (θ i).2 hstar
        have hdr : (fwdDist L ((s.1 % L + 1) % L) (θ i).1 : ℝ) + 1 =
            (fwdDist L (s.1 % L) (θ i).1 : ℝ) := by exact_mod_cast hd
        congr 1; push_cast; linarith
    · have hne : s ≠ c1State B L K i (θ i) := fun heq =>
        hci ⟨by rw [heq]; exact cycle_idx_lt _ _, by rw [heq]; exact c1State_div _ _⟩
      have hr : (c1CycleMDP N B L K hN hL hK θ i).r s (c1Expert B L K θ s) = 0 := by
        simp [c1CycleMDP, hne]
      have hnx_not : ¬ ((c1Next B L K (by omega) s (c1Expert B L K θ s)).1 < K * L ∧
          (c1Next B L K (by omega) s (c1Expert B L K θ s)).1 / L = i.1) := by
        rwa [c1Next_mem_cycle_iff]
      rw [hr, if_neg hnx_not, if_neg hci, add_zero]

lemma c1Cycle_bellman_opt {N B L K : ℕ} (hN : 1 ≤ N) (hL : 4 ≤ L) (hK : 1 ≤ K)
    (θ : Fin K → Fin L) (i : Fin K) :
    ∀ (k : ℕ) (s : Fin (c1Size B L K)) (a : Fin 2),
      QExpert (c1CycleMDP N B L K hN hL hK θ i) (c1Expert B L K θ) k s a ≤
        VExpert (c1CycleMDP N B L K hN hL hK θ i) (c1Expert B L K θ) (k + 1) s := by
  intro k s a
  unfold QExpert
  have hP : ∑ s' : Fin (c1Size B L K), ((c1CycleMDP N B L K hN hL hK θ i).P s a).prob s' *
      VExpert (c1CycleMDP N B L K hN hL hK θ i) (c1Expert B L K θ) k s' =
      VExpert (c1CycleMDP N B L K hN hL hK θ i) (c1Expert B L K θ) k
        (c1Next B L K (by omega) s a) := FinDist.sum_point_mul _ _
  rw [hP, c1Cycle_VExpert hN hL hK θ i k _, c1Cycle_VExpert hN hL hK θ i (k + 1) s]
  by_cases hci : s.1 < K * L ∧ s.1 / L = i.1
  · obtain ⟨hs, hdiv⟩ := hci
    have hj : s.1 % L < L := Nat.mod_lt _ (by omega)
    have hs_eq : s = c1State B L K i ⟨s.1 % L, hj⟩ := by
      refine Fin.ext ?_; dsimp only [c1State]; have := Nat.div_add_mod s.1 L; rw [hdiv] at this; linarith
    have hnx_ci : (c1Next B L K (by omega) s a).1 < K * L ∧
        (c1Next B L K (by omega) s a).1 / L = i.1 := (c1Next_mem_cycle_iff _ i s a).mpr ⟨hs, hdiv⟩
    rw [if_pos hnx_ci, if_pos ⟨hs, hdiv⟩]
    by_cases hstar : s.1 % L = (θ i).1
    · have hst : s = c1State B L K i (θ i) := by rw [hs_eq]; congr 1; exact Fin.ext hstar
      rw [hstar, fwdDist_self (θ i).2, Nat.cast_zero, sub_zero, max_eq_right (Nat.cast_nonneg (k + 1))]
      rcases fin2_eq_zero_or_one a with rfl | rfl
      · have hr : (c1CycleMDP N B L K hN hL hK θ i).r s 0 = 0 := by simp [c1CycleMDP]
        rw [hr, zero_add]
        have h0 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        have h1 : (k : ℝ) - (fwdDist L ((c1Next B L K (by omega) s 0).1 % L) (θ i).1 : ℝ) ≤
            ((k + 1 : ℕ) : ℝ) := by
          push_cast; linarith [Nat.cast_nonneg (α := ℝ) (fwdDist L ((c1Next B L K (by omega) s 0).1 % L) (θ i).1)]
        exact max_le h0 h1
      · have hr : (c1CycleMDP N B L K hN hL hK θ i).r s 1 = 1 := by simp [c1CycleMDP, hst]
        have hnx : c1Next B L K (by omega) s 1 = s := c1Next_act1 (by omega) s
        rw [hr, hnx, hstar, fwdDist_self (θ i).2, Nat.cast_zero, sub_zero,
          max_eq_right (Nat.cast_nonneg k)]
        push_cast; linarith
    · have hne : s ≠ c1State B L K i (θ i) := fun heq => by
        have := congrArg (fun x : Fin (c1Size B L K) => x.1 % L) heq
        dsimp only at this
        rw [c1State_mod] at this
        exact hstar this
      have hr : (c1CycleMDP N B L K hN hL hK θ i).r s a = 0 := by simp [c1CycleMDP, hne]
      rw [hr, zero_add]
      rcases fin2_eq_zero_or_one a with rfl | rfl
      · have hnx : c1Next B L K (by omega) s 0 =
            c1State B L K i ⟨(s.1 % L + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
          rw [c1Next_act0_of_lt (by omega) s hs]; congr 1; exact Fin.ext hdiv
        have hnx_mod : (c1Next B L K (by omega) s 0).1 % L = (s.1 % L + 1) % L := by
          rw [hnx]; exact c1State_mod _ _
        rw [hnx_mod]
        have hd := fwdDist_succ_ne hj (θ i).2 hstar
        have hdr : (fwdDist L ((s.1 % L + 1) % L) (θ i).1 : ℝ) + 1 =
            (fwdDist L (s.1 % L) (θ i).1 : ℝ) := by exact_mod_cast hd
        have heq : (k : ℝ) - (fwdDist L ((s.1 % L + 1) % L) (θ i).1 : ℝ) =
            ((k + 1 : ℕ) : ℝ) - (fwdDist L (s.1 % L) (θ i).1 : ℝ) := by push_cast; linarith
        rw [heq]
      · have hnx : c1Next B L K (by omega) s 1 = s := c1Next_act1 (by omega) s
        rw [hnx]
        apply max_le (le_max_left _ _)
        refine le_trans ?_ (le_max_right _ _)
        push_cast; linarith
  · have hne : s ≠ c1State B L K i (θ i) := fun heq =>
      hci ⟨by rw [heq]; exact cycle_idx_lt _ _, by rw [heq]; exact c1State_div _ _⟩
    have hr : (c1CycleMDP N B L K hN hL hK θ i).r s a = 0 := by simp [c1CycleMDP, hne]
    have hnx_not : ¬ ((c1Next B L K (by omega) s a).1 < K * L ∧
        (c1Next B L K (by omega) s a).1 / L = i.1) := by rwa [c1Next_mem_cycle_iff]
    rw [hr, if_neg hnx_not, if_neg hci, add_zero]

-- Cycle occupancy mass conservation and deployment action-1 weight.
lemma c1_cycle_mass_eq {N H B L K : ℕ} (hN : 1 ≤ N) (hL : 4 ≤ L) (hK : 1 ≤ K)
    (π : MarkovPolicy (Fin (c1Size B L K)) (Fin 2) H) (i : Fin K) :
    ∀ (h : ℕ) (hh : h < H),
      ∑ j : Fin L, stateOccAux (c1BaseMDP N B L K hN hL hK) π h hh (c1State B L K i j) =
        c1Prob N L K
  | 0, _ => by
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hterm : ∀ j : Fin L,
        stateOccAux (c1BaseMDP N B L K hN hL hK) π 0 (by assumption) (c1State B L K i j) =
        c1Prob N L K / (L : ℝ) := fun j => by
      simp only [stateOccAux, c1BaseMDP, c1P0, if_pos (c1State_lt (B := B) i j)]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hLpos.ne']
  | h + 1, hh => by
    have ih := c1_cycle_mass_eq hN hL hK π i h (Nat.lt_of_succ_lt hh)
    dsimp only [stateOccAux]
    rw [Finset.sum_comm]
    have hinner : ∀ s : Fin (c1Size B L K),
        ∑ j : Fin L, ∑ a : Fin 2,
            stateOccAux (c1BaseMDP N B L K hN hL hK) π h (Nat.lt_of_succ_lt hh) s *
              (π.act ⟨h, Nat.lt_of_succ_lt hh⟩ s).prob a *
              ((c1BaseMDP N B L K hN hL hK).P s a).prob (c1State B L K i j) =
        if s.1 < K * L ∧ s.1 / L = i.1 then
          stateOccAux (c1BaseMDP N B L K hN hL hK) π h (Nat.lt_of_succ_lt hh) s
        else 0 := by
      intro s
      rw [Finset.sum_comm]
      have ha_term : ∀ a : Fin 2,
          ∑ j : Fin L, ((c1BaseMDP N B L K hN hL hK).P s a).prob (c1State B L K i j) =
            if s.1 < K * L ∧ s.1 / L = i.1 then 1 else 0 := by
        intro a
        by_cases hci : s.1 < K * L ∧ s.1 / L = i.1
        · rw [if_pos hci]
          have hnx_ci := (c1Next_mem_cycle_iff (by omega) i s a).mpr hci
          let j0 : Fin L := ⟨(c1Next B L K (by omega) s a).1 % L, Nat.mod_lt _ (by omega)⟩
          have hnx_eq : c1Next B L K (by omega) s a = c1State B L K i j0 := by
            refine Fin.ext ?_
            dsimp only [c1State, j0]
            have := Nat.div_add_mod (c1Next B L K (by omega) s a).1 L
            rw [hnx_ci.2] at this; linarith
          have hpt : ∀ j : Fin L,
              ((c1BaseMDP N B L K hN hL hK).P s a).prob (c1State B L K i j) =
              if j = j0 then 1 else 0 := fun j => by
            simp only [c1BaseMDP, FinDist.point, hnx_eq]
            by_cases hEq : j = j0
            · subst hEq; simp
            · have hne : c1State B L K i j ≠ c1State B L K i j0 := fun hc =>
                hEq (c1State_inj hc).2
              rw [if_neg hne, if_neg hEq]
          simp_rw [hpt]; simp
        · rw [if_neg hci]
          refine Finset.sum_eq_zero fun j _ => ?_
          have hne : c1State B L K i j ≠ c1Next B L K (by omega) s a := fun hc => by
            have h1 : (c1Next B L K (by omega) s a).1 < K * L ∧
                (c1Next B L K (by omega) s a).1 / L = i.1 := by
              rw [← hc]; exact ⟨cycle_idx_lt i j, c1State_div i j⟩
            exact hci ((c1Next_mem_cycle_iff (by omega) i s a).mp h1)
          simp only [c1BaseMDP, FinDist.point, if_neg hne]
      calc ∑ a : Fin 2, ∑ j : Fin L,
            stateOccAux (c1BaseMDP N B L K hN hL hK) π h (Nat.lt_of_succ_lt hh) s *
              (π.act ⟨h, Nat.lt_of_succ_lt hh⟩ s).prob a *
              ((c1BaseMDP N B L K hN hL hK).P s a).prob (c1State B L K i j)
          = ∑ a : Fin 2,
              stateOccAux (c1BaseMDP N B L K hN hL hK) π h (Nat.lt_of_succ_lt hh) s *
                (π.act ⟨h, Nat.lt_of_succ_lt hh⟩ s).prob a *
                (if s.1 < K * L ∧ s.1 / L = i.1 then 1 else 0) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.mul_sum, ha_term a]
        _ = if s.1 < K * L ∧ s.1 / L = i.1 then
              stateOccAux (c1BaseMDP N B L K hN hL hK) π h (Nat.lt_of_succ_lt hh) s
            else 0 := by
            by_cases hci : s.1 < K * L ∧ s.1 / L = i.1
            · rw [if_pos hci]
              simp_rw [if_pos hci, mul_one]
              rw [← Finset.mul_sum, (π.act ⟨h, Nat.lt_of_succ_lt hh⟩ s).sum_eq_one, mul_one]
            · simp [hci]
    simp_rw [hinner]
    have himg : ∑ s : Fin (c1Size B L K),
          (if s.1 < K * L ∧ s.1 / L = i.1 then
            stateOccAux (c1BaseMDP N B L K hN hL hK) π h (Nat.lt_of_succ_lt hh) s else 0) =
        ∑ j : Fin L,
          stateOccAux (c1BaseMDP N B L K hN hL hK) π h (Nat.lt_of_succ_lt hh) (c1State B L K i j) := by
      have hinj : Function.Injective (c1State B L K i) := fun a b h => (c1State_inj h).2
      rw [← Finset.sum_image (f := fun s => stateOccAux (c1BaseMDP N B L K hN hL hK) π h
        (Nat.lt_of_succ_lt hh) s) (g := c1State B L K i) (fun a _ b _ h => hinj h)]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (c1State B L K i)))]
      · refine Finset.sum_congr rfl fun s hs => ?_
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs
        rw [if_pos ⟨cycle_idx_lt i j, c1State_div i j⟩]
      · intro s _ hnot
        have hnotci : ¬ (s.1 < K * L ∧ s.1 / L = i.1) := by
          rintro ⟨hlt, hdiv⟩
          apply hnot
          refine Finset.mem_image.mpr ⟨⟨s.1 % L, Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _, ?_⟩
          refine Fin.ext ?_
          dsimp only [c1State]
          have := Nat.div_add_mod s.1 L; rw [hdiv] at this; linarith
        rw [if_neg hnotci]
    rw [himg, ih]

def c1CycleWeight (N H B L K : ℕ) (hN : 1 ≤ N) (hL : 4 ≤ L) (hK : 1 ≤ K)
    (d : DeployPolicy (Fin (c1Size B L K)) (Fin 2) H) (i : Fin K) (j : Fin L) : ℝ :=
  ∑ m : Fin d.nMix, d.weights.prob m *
    ∑ h : Fin H, saOcc (c1BaseMDP N B L K hN hL hK) (d.policies m) h (c1State B L K i j) 1

lemma c1CycleWeight_sum_le {N H B L K : ℕ} (hN : 1 ≤ N) (hL : 4 ≤ L) (hK : 1 ≤ K)
    (d : DeployPolicy (Fin (c1Size B L K)) (Fin 2) H) (i : Fin K) :
    ∑ j : Fin L, c1CycleWeight N H B L K hN hL hK d i j ≤ c1Prob N L K * (H : ℝ) := by
  unfold c1CycleWeight
  rw [Finset.sum_comm]
  calc ∑ m : Fin d.nMix, ∑ j : Fin L, d.weights.prob m *
          ∑ h : Fin H, saOcc (c1BaseMDP N B L K hN hL hK) (d.policies m) h (c1State B L K i j) 1
      = ∑ m : Fin d.nMix, d.weights.prob m *
          ∑ h : Fin H, ∑ j : Fin L,
            saOcc (c1BaseMDP N B L K hN hL hK) (d.policies m) h (c1State B L K i j) 1 := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ ∑ m : Fin d.nMix, d.weights.prob m * (c1Prob N L K * (H : ℝ)) := by
        refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ (d.weights.nonneg m)
        calc ∑ h : Fin H, ∑ j : Fin L,
              saOcc (c1BaseMDP N B L K hN hL hK) (d.policies m) h (c1State B L K i j) 1
            ≤ ∑ h : Fin H, ∑ j : Fin L,
                stateOcc (c1BaseMDP N B L K hN hL hK) (d.policies m) h (c1State B L K i j) := by
              refine Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun j _ => ?_
              unfold saOcc
              have hle1 := ((d.policies m).act h (c1State B L K i j)).prob_le_one 1
              have hnn := stateOccAux_nonneg (c1BaseMDP N B L K hN hL hK) (d.policies m) h.1 h.2
                (c1State B L K i j)
              calc stateOcc (c1BaseMDP N B L K hN hL hK) (d.policies m) h (c1State B L K i j) *
                    ((d.policies m).act h (c1State B L K i j)).prob 1
                  ≤ stateOcc (c1BaseMDP N B L K hN hL hK) (d.policies m) h (c1State B L K i j) * 1 :=
                    mul_le_mul_of_nonneg_left hle1 hnn
                _ = _ := mul_one _
          _ = ∑ _h : Fin H, c1Prob N L K :=
              Finset.sum_congr rfl fun h _ => c1_cycle_mass_eq hN hL hK (d.policies m) i h.1 h.2
          _ = c1Prob N L K * (H : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    _ = c1Prob N L K * (H : ℝ) := by
        rw [← Finset.sum_mul, d.weights.sum_eq_one, one_mul]

lemma c1Cycle_expert_val {N H B L K : ℕ} (hN : 1 ≤ N) (hL : 4 ≤ L) (hK : 1 ≤ K) (hLH : L ≤ H)
    (θ : Fin K → Fin L) (i : Fin K) :
    ∑ s : Fin (c1Size B L K), (c1CycleMDP N B L K hN hL hK θ i).P0.prob s *
        VExpert (c1CycleMDP N B L K hN hL hK θ i) (c1Expert B L K θ) H s =
      c1Prob N L K * ((H : ℝ) - ((L : ℝ) - 1) / 2) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  simp_rw [c1Cycle_VExpert hN hL hK θ i H]
  have hinj : Function.Injective (c1State B L K i) := fun a b h => (c1State_inj h).2
  have himg : ∑ s : Fin (c1Size B L K), (c1CycleMDP N B L K hN hL hK θ i).P0.prob s *
        (if s.1 < K * L ∧ s.1 / L = i.1 then max (0 : ℝ) ((H : ℝ) - (fwdDist L (s.1 % L) (θ i).1 : ℝ)) else 0) =
      ∑ j : Fin L, (c1Prob N L K / (L : ℝ)) * ((H : ℝ) - (fwdDist L j.1 (θ i).1 : ℝ)) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (c1State B L K i)))]
    · rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hlt := c1State_lt (B := B) i j
      have hdiv := c1State_div (B := B) i j
      have hmod := c1State_mod (B := B) i j
      have hd_lt : fwdDist L j.1 (θ i).1 < L := fwdDist_lt (by omega) j.1 (θ i).1
      have hge0 : 0 ≤ (H : ℝ) - (fwdDist L j.1 (θ i).1 : ℝ) := by
        have : fwdDist L j.1 (θ i).1 ≤ H := by omega
        have : (fwdDist L j.1 (θ i).1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast this
        linarith
      simp only [c1CycleMDP, c1P0, if_pos hlt, if_pos (And.intro hlt hdiv), hmod, max_eq_right hge0]
    · intro s _ hnot
      have hnotci : ¬ (s.1 < K * L ∧ s.1 / L = i.1) := by
        rintro ⟨hlt, hdiv⟩
        apply hnot
        refine Finset.mem_image.mpr ⟨⟨s.1 % L, Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _, ?_⟩
        refine Fin.ext ?_; dsimp only [c1State]; have := Nat.div_add_mod s.1 L; rw [hdiv] at this; linarith
      rw [if_neg hnotci, mul_zero]
  rw [himg, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hbij : ∑ j : Fin L, (fwdDist L j.1 (θ i).1 : ℝ) = ∑ d : Fin L, (d.1 : ℝ) :=
    Fintype.sum_equiv (fwdDistEquiv (by omega) (θ i)) _ _ (fun _ => rfl)
  rw [hbij, sum_fin_cast L]
  field_simp [hLpos.ne']

lemma c1CycleWeight_le_expert {N H B L K : ℕ} (hN : 1 ≤ N) (hL : 4 ≤ L) (hK : 1 ≤ K) (hLH : L ≤ H)
    (θ : Fin K → Fin L) (i : Fin K) (d : DeployPolicy (Fin (c1Size B L K)) (Fin 2) H) :
    c1CycleWeight N H B L K hN hL hK d i (θ i) ≤ c1Prob N L K * ((H : ℝ) - ((L : ℝ) - 1) / 2) := by
  have heq : c1CycleWeight N H B L K hN hL hK d i (θ i) =
      JDeploy (c1CycleMDP N B L K hN hL hK θ i) H d := by
    unfold c1CycleWeight JDeploy JMarkov saOcc stateOcc
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    have hcongr : ∀ s : Fin (c1Size B L K),
        stateOccAux (c1CycleMDP N B L K hN hL hK θ i) (d.policies m) h.1 h.2 s =
        stateOccAux (c1BaseMDP N B L K hN hL hK) (d.policies m) h.1 h.2 s := fun s =>
      stateOccAux_congr_MDP (c1CycleMDP N B L K hN hL hK θ i)
        (c1BaseMDP N B L K hN hL hK) rfl rfl (d.policies m) h.1 h.2 s
    have hterm : ∀ s : Fin (c1Size B L K),
        ∑ a : Fin 2, stateOccAux (c1CycleMDP N B L K hN hL hK θ i) (d.policies m) h.1 h.2 s *
          ((d.policies m).act h s).prob a * (c1CycleMDP N B L K hN hL hK θ i).r s a =
        if s = c1State B L K i (θ i) then
          stateOccAux (c1BaseMDP N B L K hN hL hK) (d.policies m) h.1 h.2 (c1State B L K i (θ i)) *
            ((d.policies m).act h (c1State B L K i (θ i))).prob 1
        else 0 := by
      intro s
      rw [hcongr s]
      by_cases hs : s = c1State B L K i (θ i)
      · subst hs
        rw [if_pos rfl, Fin.sum_univ_two]
        simp [c1CycleMDP]
      · rw [if_neg hs]
        exact Finset.sum_eq_zero fun a _ => by simp [c1CycleMDP, hs]
    simp_rw [hterm]
    simp
  rw [heq]
  unfold JDeploy
  calc ∑ m : Fin d.nMix, d.weights.prob m * JMarkov (c1CycleMDP N B L K hN hL hK θ i) H (d.policies m)
      ≤ ∑ m : Fin d.nMix, d.weights.prob m *
          (c1Prob N L K * ((H : ℝ) - ((L : ℝ) - 1) / 2)) := by
        refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ (d.weights.nonneg m)
        rw [← c1Cycle_expert_val hN hL hK hLH θ i]
        exact JMarkov_le_VExpert_of_bellman _ H (d.policies m) (c1Expert B L K θ)
          (c1Cycle_bellman_opt hN hL hK θ i)
    _ = c1Prob N L K * ((H : ℝ) - ((L : ℝ) - 1) / 2) := by
        rw [← Finset.sum_mul, d.weights.sum_eq_one, one_mul]

lemma c1_gap_decomp {N H B L K : ℕ} (hN : 1 ≤ N) (hL : 4 ≤ L) (hK : 1 ≤ K) (hLH : L ≤ H)
    (θ : Fin K → Fin L) (d : DeployPolicy (Fin (c1Size B L K)) (Fin 2) H) :
    JDet (c1MDP N B L K hN hL hK θ) H (c1Expert B L K θ) -
      JDeploy (c1MDP N B L K hN hL hK θ) H d =
      ∑ i : Fin K, (c1Prob N L K * ((H : ℝ) - ((L : ℝ) - 1) / 2) -
        c1CycleWeight N H B L K hN hL hK d i (θ i)) := by
  have hr_sum : ∀ (s : Fin (c1Size B L K)) (a : Fin 2),
      (c1MDP N B L K hN hL hK θ).r s a =
        ∑ i : Fin K, (c1CycleMDP N B L K hN hL hK θ i).r s a := by
    intro s a
    by_cases hs : s.1 < K * L
    · have hi : s.1 / L < K := div_lt_of_lt_mul hs
      have hterm : ∀ i : Fin K,
          (c1CycleMDP N B L K hN hL hK θ i).r s a =
          if i = ⟨s.1 / L, hi⟩ then (c1MDP N B L K hN hL hK θ).r s a else 0 := by
        intro i
        by_cases hEq : i = ⟨s.1 / L, hi⟩
        · subst hEq
          rw [if_pos rfl]
          have hs_iff : s = c1State B L K ⟨s.1 / L, hi⟩ (θ ⟨s.1 / L, hi⟩) ↔
              s.1 % L = (θ ⟨s.1 / L, hi⟩).1 := by
            constructor
            · intro h
              have hm := congrArg (fun x : Fin (c1Size B L K) => x.1 % L) h
              dsimp only at hm
              rw [c1State_mod] at hm
              exact hm
            · intro hm
              refine Fin.ext ?_; dsimp only [c1State]; have := Nat.div_add_mod s.1 L; linarith
          simp only [c1CycleMDP, c1MDP, dif_pos hs, hs_iff]
        · rw [if_neg hEq]
          have hne : s ≠ c1State B L K i (θ i) := fun h => by
            apply hEq
            refine Fin.ext ?_
            have hd := congrArg (fun x : Fin (c1Size B L K) => x.1 / L) h
            dsimp only at hd
            rw [c1State_div] at hd
            exact hd.symm
          simp [c1CycleMDP, hne]
      simp_rw [hterm]; simp
    · simp only [c1MDP, dif_neg hs]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : s ≠ c1State B L K i (θ i) := fun h => hs (by rw [h]; exact cycle_idx_lt _ _)
      simp [c1CycleMDP, hne]
  have hJE : JDet (c1MDP N B L K hN hL hK θ) H (c1Expert B L K θ) =
      ∑ _i : Fin K, c1Prob N L K * ((H : ℝ) - ((L : ℝ) - 1) / 2) := by
    have hVsum : ∀ s : Fin (c1Size B L K),
        VExpert (c1MDP N B L K hN hL hK θ) (c1Expert B L K θ) H s =
        ∑ i : Fin K, VExpert (c1CycleMDP N B L K hN hL hK θ i) (c1Expert B L K θ) H s := by
      intro s
      rw [c1_VExpert hN hL hK θ H s]
      simp_rw [c1Cycle_VExpert hN hL hK θ _ H s]
      by_cases hs : s.1 < K * L
      · rw [dif_pos hs]
        have hi : s.1 / L < K := div_lt_of_lt_mul hs
        have hterm : ∀ i : Fin K,
            (if s.1 < K * L ∧ s.1 / L = i.1 then
              max (0 : ℝ) ((H : ℝ) - (fwdDist L (s.1 % L) (θ i).1 : ℝ)) else 0) =
            if i = ⟨s.1 / L, hi⟩ then
              max (0 : ℝ) ((H : ℝ) - (fwdDist L (s.1 % L) (θ ⟨s.1 / L, hi⟩).1 : ℝ)) else 0 := by
          intro i
          by_cases hEq : i = ⟨s.1 / L, hi⟩
          · subst hEq; simp [hs]
          · have hne : s.1 / L ≠ i.1 := fun h => hEq (Fin.ext h.symm)
            simp [hs, hEq, hne]
        simp_rw [hterm]; simp
      · rw [dif_neg hs]
        symm
        exact Finset.sum_eq_zero fun i _ => by simp [hs]
    rw [JDet_eq_init_VExpert]
    simp_rw [hVsum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact c1Cycle_expert_val hN hL hK hLH θ i
  have hJD : JDeploy (c1MDP N B L K hN hL hK θ) H d =
      ∑ i : Fin K, c1CycleWeight N H B L K hN hL hK d i (θ i) := by
    have hD_eq : ∀ i : Fin K,
        c1CycleWeight N H B L K hN hL hK d i (θ i) =
        JDeploy (c1CycleMDP N B L K hN hL hK θ i) H d := by
      intro i
      unfold c1CycleWeight JDeploy JMarkov saOcc stateOcc
      refine Finset.sum_congr rfl fun m _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun h _ => ?_
      have hcongr : ∀ s : Fin (c1Size B L K),
          stateOccAux (c1CycleMDP N B L K hN hL hK θ i) (d.policies m) h.1 h.2 s =
          stateOccAux (c1BaseMDP N B L K hN hL hK) (d.policies m) h.1 h.2 s := fun s =>
        stateOccAux_congr_MDP (c1CycleMDP N B L K hN hL hK θ i)
          (c1BaseMDP N B L K hN hL hK) rfl rfl (d.policies m) h.1 h.2 s
      have hterm : ∀ s : Fin (c1Size B L K),
          ∑ a : Fin 2, stateOccAux (c1CycleMDP N B L K hN hL hK θ i) (d.policies m) h.1 h.2 s *
            ((d.policies m).act h s).prob a * (c1CycleMDP N B L K hN hL hK θ i).r s a =
          if s = c1State B L K i (θ i) then
            stateOccAux (c1BaseMDP N B L K hN hL hK) (d.policies m) h.1 h.2 (c1State B L K i (θ i)) *
              ((d.policies m).act h (c1State B L K i (θ i))).prob 1
          else 0 := by
        intro s
        rw [hcongr s]
        by_cases hs : s = c1State B L K i (θ i)
        · subst hs; rw [if_pos rfl, Fin.sum_univ_two]; simp [c1CycleMDP]
        · rw [if_neg hs]; exact Finset.sum_eq_zero fun a _ => by simp [c1CycleMDP, hs]
      simp_rw [hterm]; simp
    simp_rw [hD_eq]
    unfold JDeploy JMarkov saOcc stateOcc
    have hcongr : ∀ (i : Fin K) (m : Fin d.nMix) (h : Fin H) (s : Fin (c1Size B L K)),
        stateOccAux (c1CycleMDP N B L K hN hL hK θ i) (d.policies m) h.1 h.2 s =
        stateOccAux (c1MDP N B L K hN hL hK θ) (d.policies m) h.1 h.2 s := fun i m h s =>
      stateOccAux_congr_MDP (c1CycleMDP N B L K hN hL hK θ i)
        (c1MDP N B L K hN hL hK θ) rfl rfl (d.policies m) h.1 h.2 s
    simp_rw [hcongr]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_sum, ← hr_sum s a]
  rw [hJE, hJD, Finset.sum_sub_distrib]

-- Elementary algebraic helpers for Construction I.
lemma cond_gap_ge_H_div_eight {L H : ℕ} (hL : 4 ≤ L) (hLH : L ≤ H) :
    (H : ℝ) / 8 ≤ (H : ℝ) - ((L : ℝ) - 1) / 2 - (H : ℝ) / ((L - L / 2 : ℕ) : ℝ) := by
  have hHr : (L : ℝ) ≤ (H : ℝ) := by exact_mod_cast hLH
  by_cases hL4 : L = 4
  · subst hL4
    have hH4 : (4 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hLH
    norm_num
    linarith
  · have hge3 : (3 : ℝ) ≤ ((L - L / 2 : ℕ) : ℝ) := by
      have : 3 ≤ L - L / 2 := by omega
      exact_mod_cast this
    have hdiv : (H : ℝ) / ((L - L / 2 : ℕ) : ℝ) ≤ (H : ℝ) / 3 :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg H) (by norm_num) hge3
    linarith

lemma floor_half_ge_two_fifths {L : ℕ} (hL : 4 ≤ L) :
    (2 / 5 : ℝ) * (L : ℝ) ≤ ((L / 2 : ℕ) : ℝ) := by
  have hnat : 2 * L ≤ 5 * (L / 2) := by omega
  have hreal : (2 : ℝ) * (L : ℝ) ≤ 5 * ((L / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
  linarith

-- Standalone coordinate lower bound for Construction I (keeps heartbeat usage small).
lemma c1_coord_lower {N H B L K : ℕ}
    (hN : 1 ≤ N) (hL : 4 ≤ L) (hK : 1 ≤ K) (hLH : L ≤ H + 1)
    (L_alg : BehavLearner (Fin (c1Size B L K)) (Fin 2) (H + 1) N)
    (θ : Fin K → Fin L) (i : Fin K) :
    c1Prob N L K * ((H + 1 : ℕ) : ℝ) / 32 ≤
      (1 / (L : ℝ)) * ∑ j : Fin L,
        ∑ w : Transcript (Fin (c1Size B L K)) (Fin 2) (H + 1) N,
          transcriptProb L_alg (c1MDP N B L K hN hL hK (Function.update θ i j))
            (c1Expert B L K (Function.update θ i j)) w *
            (c1Prob N L K * (((H + 1 : ℕ) : ℝ) - ((L : ℝ) - 1) / 2) -
              c1CycleWeight N (H + 1) B L K hN hL hK (L_alg.output w) i j) := by
  have hp := c1Prob_props hN hL hK
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  let E : Fin (c1Size B L K) → Prop := fun s => s.1 < K * L ∧ s.1 / L = i.1
  let Qset : Transcript (Fin (c1Size B L K)) (Fin 2) (H + 1) N → Finset (Fin L) :=
    fun w => Finset.univ.filter fun j : Fin L =>
      ∃ t : Fin N, ((w t).1 (w t).2.1).1 = c1State B L K i j
  let Uset : Transcript (Fin (c1Size B L K)) (Fin 2) (H + 1) N → Finset (Fin L) :=
    fun w => Finset.univ \ Qset w
  let nullExp := c1NullExpert B L K θ i
  let baseM := c1BaseMDP N B L K hN hL hK
  have hclosed : ∀ s a s', ¬ E s → E s' → (baseM.P s a).prob s' = 0 := by
    intro s a s' hns hs'
    have hne : s' ≠ c1Next B L K (by omega) s a := fun hc =>
      hns ((c1Next_mem_cycle_iff (by omega) i s a).mp (hc ▸ hs'))
    simp [baseM, c1BaseMDP, FinDist.point, hne]
  have hQ_le : ∀ w : Transcript (Fin (c1Size B L K)) (Fin 2) (H + 1) N,
      transcriptProb L_alg baseM nullExp w ≠ 0 → (Qset w).card ≤ initCount E w := by
    intro w hnz
    let startIn : Finset (Fin N) := Finset.univ.filter fun t : Fin N => E ((w t).1 0).1
    change (Qset w).card ≤ startIn.card
    let pickT : Fin L → Fin N := fun j =>
      if h : j ∈ Qset w then Classical.choose (Finset.mem_filter.mp h).2 else ⟨0, hN⟩
    have hpick_spec : ∀ j : Fin L, j ∈ Qset w →
        ((w (pickT j)).1 (w (pickT j)).2.1).1 = c1State B L K i j := by
      intro j hj
      dsimp only [pickT]
      rw [dif_pos hj]
      exact Classical.choose_spec (Finset.mem_filter.mp hj).2
    refine Finset.card_le_card_of_injOn pickT ?_ ?_
    · intro j hj
      have hj' : j ∈ Qset w := hj
      have hspec := hpick_spec j hj'
      have hEq : E ((w (pickT j)).1 (w (pickT j)).2.1).1 := by
        rw [hspec]; exact ⟨c1State_lt i j, c1State_div i j⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hnot0
      have hrnz := transcriptProbAux_rollout_ne_zero L_alg baseM nullExp N le_rfl w hnz (pickT j)
      exact rolloutProb_closed_set baseM E hclosed _ _ hrnz hnot0 (w (pickT j)).2.1 hEq
    · intro j₁ hj₁ j₂ hj₂ heq
      have hs1 := hpick_spec j₁ hj₁
      have hs2 := hpick_spec j₂ hj₂
      rw [heq] at hs1
      exact (c1State_inj (hs1.symm.trans hs2)).2
  have hlike : ∀ (w : Transcript (Fin (c1Size B L K)) (Fin 2) (H + 1) N) (j : Fin L),
      j ∈ Uset w →
      transcriptProb L_alg (c1MDP N B L K hN hL hK (Function.update θ i j))
        (c1Expert B L K (Function.update θ i j)) w =
      transcriptProb L_alg baseM nullExp w := by
    intro w j hjU
    have hnotQ : ¬ ∃ t : Fin N, ((w t).1 (w t).2.1).1 = c1State B L K i j := by
      have hmem := (Finset.mem_sdiff.mp hjU).2
      intro hex
      exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hex⟩)
    refine transcriptProb_congr_expert L_alg
      (c1MDP N B L K hN hL hK (Function.update θ i j)) baseM rfl rfl
      (c1Expert B L K (Function.update θ i j)) nullExp w fun r => ?_
    set s := ((w r).1 (w r).2.1).1
    by_cases hci : s.1 < K * L ∧ s.1 / L = i.1
    · have hfin : (⟨s.1 / L, div_lt_of_lt_mul hci.1⟩ : Fin K) = i := Fin.ext hci.2
      have hne_mod : s.1 % L ≠ j.1 := by
        intro hmod
        apply hnotQ
        refine ⟨r, Fin.ext ?_⟩
        dsimp only [c1State]
        have := Nat.div_add_mod s.1 L
        rw [hci.2, hmod] at this
        linarith
      simp only [c1Expert, nullExp, c1NullExpert, dif_pos hci.1, if_pos hci]
      rw [hfin, Function.update_self, if_neg hne_mod]
    · simp only [nullExp, c1NullExpert, if_neg hci]
      by_cases hs : s.1 < K * L
      · have hne_i : (⟨s.1 / L, div_lt_of_lt_mul hs⟩ : Fin K) ≠ i := fun hc =>
          hci ⟨hs, congrArg Fin.val hc⟩
        simp only [c1Expert, dif_pos hs, Function.update_of_ne hne_i]
      · simp only [c1Expert, dif_neg hs]
  set m := L / 2
  have hmarkov := transcriptProb_initCount_markov L_alg baseM nullExp E m
  have hP0E : ∑ s : Fin (c1Size B L K), (if E s then baseM.P0.prob s else 0) =
      c1Prob N L K := by
    have hinj : Function.Injective (c1State B L K i) := fun a b h => (c1State_inj h).2
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (c1State B L K i)))]
    · rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      have hterm : ∀ j : Fin L,
          (if E (c1State B L K i j) then baseM.P0.prob (c1State B L K i j) else 0) =
          c1Prob N L K / (L : ℝ) := fun j => by
        have hlt : (c1State B L K i j).1 < K * L := c1State_lt i j
        have hdiv : (c1State B L K i j).1 / L = i.1 := c1State_div i j
        have hE : E (c1State B L K i j) := ⟨hlt, hdiv⟩
        rw [if_pos hE]
        simp only [baseM, c1BaseMDP, c1P0, if_pos hlt]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hLpos.ne']
    · intro s _ hnot
      have hnotci : ¬ E s := by
        rintro ⟨hlt, hdiv⟩
        apply hnot
        refine Finset.mem_image.mpr ⟨⟨s.1 % L, Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _, ?_⟩
        refine Fin.ext ?_; dsimp only [c1State]; have := Nat.div_add_mod s.1 L; rw [hdiv] at this; linarith
      rw [if_neg hnotci]
  rw [hP0E] at hmarkov
  have hprob_le_m : (1 / 2 : ℝ) ≤
      ∑ w : Transcript (Fin (c1Size B L K)) (Fin 2) (H + 1) N,
        if initCount E w ≤ m then transcriptProb L_alg baseM nullExp w else 0 := by
    have hgt_lt : ∑ w : Transcript (Fin (c1Size B L K)) (Fin 2) (H + 1) N,
          (if m < initCount E w then transcriptProb L_alg baseM nullExp w else 0) ≤ 1 / 2 := by
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
      have hle_m2 : (N : ℝ) * c1Prob N L K ≤ ((m + 1 : ℕ) : ℝ) / 2 := by
        have := hp.2.2.2
        push_cast
        linarith
      have hle2 : ((m + 1 : ℕ) : ℝ) * ∑ w : Transcript (Fin (c1Size B L K)) (Fin 2) (H + 1) N,
          (if m < initCount E w then transcriptProb L_alg baseM nullExp w else 0) ≤
          ((m + 1 : ℕ) : ℝ) * (1 / 2) := by linarith
      exact le_of_mul_le_mul_left hle2 hm1_pos
    have hsplit : ∑ w : Transcript (Fin (c1Size B L K)) (Fin 2) (H + 1) N,
          transcriptProb L_alg baseM nullExp w =
        (∑ w : Transcript (Fin (c1Size B L K)) (Fin 2) (H + 1) N,
          if initCount E w ≤ m then transcriptProb L_alg baseM nullExp w else 0) +
        (∑ w : Transcript (Fin (c1Size B L K)) (Fin 2) (H + 1) N,
          if m < initCount E w then transcriptProb L_alg baseM nullExp w else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hle : initCount E w ≤ m
      · rw [if_pos hle, if_neg (not_lt_of_ge hle), add_zero]
      · rw [if_neg hle, if_pos (lt_of_not_ge hle), zero_add]
    rw [transcriptProb_sum_eq_one] at hsplit
    linarith
  have hper_w : ∀ w : Transcript (Fin (c1Size B L K)) (Fin 2) (H + 1) N,
      (if initCount E w ≤ m then transcriptProb L_alg baseM nullExp w else 0) *
        (c1Prob N L K * ((H + 1 : ℕ) : ℝ) / 16) ≤
      (1 / (L : ℝ)) * ∑ j : Fin L,
        transcriptProb L_alg (c1MDP N B L K hN hL hK (Function.update θ i j))
          (c1Expert B L K (Function.update θ i j)) w *
          (c1Prob N L K * (((H + 1 : ℕ) : ℝ) - ((L : ℝ) - 1) / 2) -
            c1CycleWeight N (H + 1) B L K hN hL hK (L_alg.output w) i j) := by
    intro w
    have hterm_nonneg : ∀ j : Fin L,
        0 ≤ transcriptProb L_alg (c1MDP N B L K hN hL hK (Function.update θ i j))
          (c1Expert B L K (Function.update θ i j)) w *
          (c1Prob N L K * (((H + 1 : ℕ) : ℝ) - ((L : ℝ) - 1) / 2) -
            c1CycleWeight N (H + 1) B L K hN hL hK (L_alg.output w) i j) := by
      intro j
      refine mul_nonneg (transcriptProbAux_nonneg L_alg _ _ N le_rfl w) ?_
      have hopt := c1CycleWeight_le_expert hN hL hK hLH (Function.update θ i j) i (L_alg.output w)
      rw [Function.update_self] at hopt
      linarith
    by_cases hle : initCount E w ≤ m
    · rw [if_pos hle]
      by_cases hz : transcriptProb L_alg baseM nullExp w = 0
      · rw [hz, zero_mul]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => hterm_nonneg j)
      · have hq_le : (Qset w).card ≤ m := le_trans (hQ_le w hz) hle
        have hu_ge : L - m ≤ (Uset w).card := by
          have hcard_sdiff : (Uset w).card = L - (Qset w).card := by
            unfold Uset
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
          omega
        have hu_pos : (0 : ℝ) < ((Uset w).card : ℝ) := by
          have : 0 < (Uset w).card := by omega
          exact Nat.cast_pos.mpr this
        have hu_ge_r : ((L - m : ℕ) : ℝ) ≤ ((Uset w).card : ℝ) := by exact_mod_cast hu_ge
        have hu_ge_half : (L : ℝ) / 2 ≤ ((Uset w).card : ℝ) := by
          have : L ≤ 2 * (L - m) := by omega
          have h2 : (L : ℝ) ≤ 2 * ((L - m : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        have hLm_pos : (0 : ℝ) < ((L - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hW_sum : ∑ j ∈ Uset w, c1CycleWeight N (H + 1) B L K hN hL hK (L_alg.output w) i j ≤
            c1Prob N L K * ((H + 1 : ℕ) : ℝ) := by
          calc ∑ j ∈ Uset w, c1CycleWeight N (H + 1) B L K hN hL hK (L_alg.output w) i j
              ≤ ∑ j : Fin L, c1CycleWeight N (H + 1) B L K hN hL hK (L_alg.output w) i j :=
                Finset.sum_le_univ_sum_of_nonneg fun j =>
                  Finset.sum_nonneg fun m' _ => mul_nonneg ((L_alg.output w).weights.nonneg m')
                    (Finset.sum_nonneg fun h _ => saOcc_nonneg _ _ h _ _)
            _ ≤ c1Prob N L K * ((H + 1 : ℕ) : ℝ) := c1CycleWeight_sum_le hN hL hK (L_alg.output w) i
        have hgap_inner : ((Uset w).card : ℝ) * (c1Prob N L K * (((H + 1 : ℕ) : ℝ) / 8)) ≤
            ∑ j ∈ Uset w,
              (c1Prob N L K * (((H + 1 : ℕ) : ℝ) - ((L : ℝ) - 1) / 2) -
                c1CycleWeight N (H + 1) B L K hN hL hK (L_alg.output w) i j) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
          have hdiv : ((H + 1 : ℕ) : ℝ) / ((Uset w).card : ℝ) ≤
              ((H + 1 : ℕ) : ℝ) / ((L - m : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) hLm_pos hu_ge_r
          have h8 := cond_gap_ge_H_div_eight hL hLH
          have h8' : ((H + 1 : ℕ) : ℝ) / 8 ≤
              ((H + 1 : ℕ) : ℝ) - ((L : ℝ) - 1) / 2 - ((H + 1 : ℕ) : ℝ) / ((Uset w).card : ℝ) := by
            linarith
          have hmul := mul_le_mul_of_nonneg_left h8' (mul_nonneg hu_pos.le hp.2.1.le)
          have hsimp : ((Uset w).card : ℝ) * c1Prob N L K *
                (((H + 1 : ℕ) : ℝ) - ((L : ℝ) - 1) / 2 - ((H + 1 : ℕ) : ℝ) / ((Uset w).card : ℝ)) =
              ((Uset w).card : ℝ) * (c1Prob N L K * (((H + 1 : ℕ) : ℝ) - ((L : ℝ) - 1) / 2)) -
                c1Prob N L K * ((H + 1 : ℕ) : ℝ) := by
            field_simp [hu_pos.ne']
          linarith
        have hdivL : c1Prob N L K * ((H + 1 : ℕ) : ℝ) / 16 ≤
            (1 / (L : ℝ)) * ∑ j ∈ Uset w,
              (c1Prob N L K * (((H + 1 : ℕ) : ℝ) - ((L : ℝ) - 1) / 2) -
                c1CycleWeight N (H + 1) B L K hN hL hK (L_alg.output w) i j) := by
          have hhalf : (L : ℝ) * (c1Prob N L K * ((H + 1 : ℕ) : ℝ) / 16) ≤
              ((Uset w).card : ℝ) * (c1Prob N L K * (((H + 1 : ℕ) : ℝ) / 8)) := by
            have hnn : 0 ≤ c1Prob N L K * (((H + 1 : ℕ) : ℝ) / 8) := by
              have := hp.2.1; positivity
            calc (L : ℝ) * (c1Prob N L K * ((H + 1 : ℕ) : ℝ) / 16)
                = ((L : ℝ) / 2) * (c1Prob N L K * (((H + 1 : ℕ) : ℝ) / 8)) := by ring
              _ ≤ ((Uset w).card : ℝ) * (c1Prob N L K * (((H + 1 : ℕ) : ℝ) / 8)) :=
                  mul_le_mul_of_nonneg_right hu_ge_half hnn
          have hcomb := le_trans hhalf hgap_inner
          calc c1Prob N L K * ((H + 1 : ℕ) : ℝ) / 16
              = (1 / (L : ℝ)) * ((L : ℝ) * (c1Prob N L K * ((H + 1 : ℕ) : ℝ) / 16)) := by
                field_simp [hLpos.ne']
            _ ≤ _ := mul_le_mul_of_nonneg_left hcomb (by positivity)
        have hprob_nn := transcriptProbAux_nonneg L_alg baseM nullExp N le_rfl w
        set S_U : ℝ := ∑ j ∈ Uset w,
          (c1Prob N L K * (((H + 1 : ℕ) : ℝ) - ((L : ℝ) - 1) / 2) -
            c1CycleWeight N (H + 1) B L K hN hL hK (L_alg.output w) i j)
        calc transcriptProb L_alg baseM nullExp w * (c1Prob N L K * ((H + 1 : ℕ) : ℝ) / 16)
            ≤ transcriptProb L_alg baseM nullExp w * ((1 / (L : ℝ)) * S_U) :=
              mul_le_mul_of_nonneg_left hdivL hprob_nn
          _ = (1 / (L : ℝ)) * (transcriptProb L_alg baseM nullExp w * S_U) := by ring
          _ = (1 / (L : ℝ)) * ∑ j ∈ Uset w,
                transcriptProb L_alg (c1MDP N B L K hN hL hK (Function.update θ i j))
                  (c1Expert B L K (Function.update θ i j)) w *
                  (c1Prob N L K * (((H + 1 : ℕ) : ℝ) - ((L : ℝ) - 1) / 2) -
                    c1CycleWeight N (H + 1) B L K hN hL hK (L_alg.output w) i j) := by
              congr 1
              dsimp only [S_U]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j hj => by rw [hlike w j hj]
          _ ≤ (1 / (L : ℝ)) * ∑ j : Fin L,
                transcriptProb L_alg (c1MDP N B L K hN hL hK (Function.update θ i j))
                  (c1Expert B L K (Function.update θ i j)) w *
                  (c1Prob N L K * (((H + 1 : ℕ) : ℝ) - ((L : ℝ) - 1) / 2) -
                    c1CycleWeight N (H + 1) B L K hN hL hK (L_alg.output w) i j) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_univ_sum_of_nonneg hterm_nonneg) (by positivity)
    · rw [if_neg hle, zero_mul]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => hterm_nonneg j)
  calc c1Prob N L K * ((H + 1 : ℕ) : ℝ) / 32
      = (1 / 2 : ℝ) * (c1Prob N L K * ((H + 1 : ℕ) : ℝ) / 16) := by ring
    _ ≤ (∑ w : Transcript (Fin (c1Size B L K)) (Fin 2) (H + 1) N,
          if initCount E w ≤ m then transcriptProb L_alg baseM nullExp w else 0) *
          (c1Prob N L K * ((H + 1 : ℕ) : ℝ) / 16) :=
        mul_le_mul_of_nonneg_right hprob_le_m (by have := hp.2.1; positivity)
    _ = ∑ w : Transcript (Fin (c1Size B L K)) (Fin 2) (H + 1) N,
          (if initCount E w ≤ m then transcriptProb L_alg baseM nullExp w else 0) *
            (c1Prob N L K * ((H + 1 : ℕ) : ℝ) / 16) := Finset.sum_mul _ _ _
    _ ≤ ∑ w : Transcript (Fin (c1Size B L K)) (Fin 2) (H + 1) N,
          (1 / (L : ℝ)) * ∑ j : Fin L,
            transcriptProb L_alg (c1MDP N B L K hN hL hK (Function.update θ i j))
              (c1Expert B L K (Function.update θ i j)) w *
              (c1Prob N L K * (((H + 1 : ℕ) : ℝ) - ((L : ℝ) - 1) / 2) -
                c1CycleWeight N (H + 1) B L K hN hL hK (L_alg.output w) i j) :=
        Finset.sum_le_sum fun w _ => hper_w w
    _ = (1 / (L : ℝ)) * ∑ j : Fin L,
          ∑ w : Transcript (Fin (c1Size B L K)) (Fin 2) (H + 1) N,
            transcriptProb L_alg (c1MDP N B L K hN hL hK (Function.update θ i j))
              (c1Expert B L K (Function.update θ i j)) w *
              (c1Prob N L K * (((H + 1 : ℕ) : ℝ) - ((L : ℝ) - 1) / 2) -
                c1CycleWeight N (H + 1) B L K hN hL hK (L_alg.output w) i j) := by
        rw [← Finset.mul_sum, Finset.sum_comm]

-- Proposition 4: Construction I lower bound.
theorem prop4_constructionI {N H B L K : ℕ} {μ : ℝ}
    (hN : 1 ≤ N) (hL : 4 ≤ L) (hK : 1 ≤ K)
    (hLμ : (L : ℝ) ≤ μ) (hμH : μ ≤ (H : ℝ)) (hpow : L ^ K ≤ B)
    (Alg : GlobalLearner N H B) :
    ∃ inst : AdmissibleInstance H B μ,
      min ((H : ℝ) / 32) ((K : ℝ) * (L : ℝ) * (H : ℝ) / (160 * (N : ℝ))) ≤
        expectedGap (Alg inst.nS inst.nA inst.ℬ inst.hCard) inst.M inst.πE := by
  have hLH : L ≤ H := Nat.cast_le.mp (le_trans hLμ hμH)
  cases H with
  | zero => omega
  | succ H =>
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    letI : Nonempty (Fin L) := ⟨⟨0, by omega⟩⟩
    let P := Alg (c1Size B L K) 2 (c1Class B L K) (c1Class_card hpow)
    have hex : ∃ θ : Fin K → Fin L,
        min (((H + 1 : ℕ) : ℝ) / 32) ((K : ℝ) * (L : ℝ) * ((H + 1 : ℕ) : ℝ) / (160 * (N : ℝ))) ≤
          expectedGap P (c1MDP N B L K hN hL hK θ) (c1Expert B L K θ) := by
      refine protocol_exists_ge_of_behav_avg P (c1MDP N B L K hN hL hK) (c1Expert B L K) _ ?_
      intro L_alg
      have hcard_pos : (0 : ℝ) < (Fintype.card (Fin K → Fin L) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      have hdecomp : ∀ θ : Fin K → Fin L,
          behavExpectedGap L_alg (c1MDP N B L K hN hL hK θ) (c1Expert B L K θ) =
            ∑ i : Fin K, ∑ w : Transcript (Fin (c1Size B L K)) (Fin 2) (H + 1) N,
              transcriptProb L_alg (c1MDP N B L K hN hL hK θ) (c1Expert B L K θ) w *
                (c1Prob N L K * (((H + 1 : ℕ) : ℝ) - ((L : ℝ) - 1) / 2) -
                  c1CycleWeight N (H + 1) B L K hN hL hK (L_alg.output w) i (θ i)) := by
        intro θ
        unfold behavExpectedGap
        simp_rw [c1_gap_decomp hN hL hK hLH θ, Finset.mul_sum]
        rw [Finset.sum_comm]
      have hper_i : ∀ i : Fin K,
          (Fintype.card (Fin K → Fin L) : ℝ) * (c1Prob N L K * ((H + 1 : ℕ) : ℝ) / 32) ≤
            ∑ θ : Fin K → Fin L, ∑ w : Transcript (Fin (c1Size B L K)) (Fin 2) (H + 1) N,
              transcriptProb L_alg (c1MDP N B L K hN hL hK θ) (c1Expert B L K θ) w *
                (c1Prob N L K * (((H + 1 : ℕ) : ℝ) - ((L : ℝ) - 1) / 2) -
                  c1CycleWeight N (H + 1) B L K hN hL hK (L_alg.output w) i (θ i)) := by
        intro i
        let g : (Fin K → Fin L) → ℝ := fun θ =>
          ∑ w : Transcript (Fin (c1Size B L K)) (Fin 2) (H + 1) N,
            transcriptProb L_alg (c1MDP N B L K hN hL hK θ) (c1Expert B L K θ) w *
              (c1Prob N L K * (((H + 1 : ℕ) : ℝ) - ((L : ℝ) - 1) / 2) -
                c1CycleWeight N (H + 1) B L K hN hL hK (L_alg.output w) i (θ i))
        change _ ≤ ∑ θ : Fin K → Fin L, g θ
        have hinv := sum_fun_update_eq (α := Fin L) i g
        rw [Fintype.card_fin] at hinv
        have hcoord_g : ∀ θ : Fin K → Fin L,
            c1Prob N L K * ((H + 1 : ℕ) : ℝ) / 32 ≤ (1 / (L : ℝ)) * ∑ j : Fin L, g (Function.update θ i j) := by
          intro θ
          have hc := c1_coord_lower hN hL hK hLH L_alg θ i
          have heq : ∑ j : Fin L, g (Function.update θ i j) =
              ∑ j : Fin L, ∑ w : Transcript (Fin (c1Size B L K)) (Fin 2) (H + 1) N,
                transcriptProb L_alg (c1MDP N B L K hN hL hK (Function.update θ i j))
                  (c1Expert B L K (Function.update θ i j)) w *
                  (c1Prob N L K * (((H + 1 : ℕ) : ℝ) - ((L : ℝ) - 1) / 2) -
                    c1CycleWeight N (H + 1) B L K hN hL hK (L_alg.output w) i j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            dsimp only [g]
            simp only [Function.update_self]
          rw [heq]
          exact hc
        have hsum_ge : ∑ _θ : Fin K → Fin L, (c1Prob N L K * ((H + 1 : ℕ) : ℝ) / 32) ≤
            ∑ θ : Fin K → Fin L, (1 / (L : ℝ)) * ∑ j : Fin L, g (Function.update θ i j) :=
          Finset.sum_le_sum fun θ _ => hcoord_g θ
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, hinv] at hsum_ge
        have hcancel : (1 / (L : ℝ)) * ((L : ℝ) * ∑ θ : Fin K → Fin L, g θ) =
            ∑ θ : Fin K → Fin L, g θ := by field_simp [hLpos.ne']
        linarith
      have havg_ge : (K : ℝ) * (c1Prob N L K * ((H + 1 : ℕ) : ℝ) / 32) ≤
          (1 / (Fintype.card (Fin K → Fin L) : ℝ)) *
            ∑ θ : Fin K → Fin L,
              behavExpectedGap L_alg (c1MDP N B L K hN hL hK θ) (c1Expert B L K θ) := by
        simp_rw [hdecomp]
        rw [Finset.sum_comm]
        have htot : (Fintype.card (Fin K → Fin L) : ℝ) *
              ((K : ℝ) * (c1Prob N L K * ((H + 1 : ℕ) : ℝ) / 32)) ≤
            ∑ i : Fin K, ∑ θ : Fin K → Fin L, ∑ w : Transcript (Fin (c1Size B L K)) (Fin 2) (H + 1) N,
              transcriptProb L_alg (c1MDP N B L K hN hL hK θ) (c1Expert B L K θ) w *
                (c1Prob N L K * (((H + 1 : ℕ) : ℝ) - ((L : ℝ) - 1) / 2) -
                  c1CycleWeight N (H + 1) B L K hN hL hK (L_alg.output w) i (θ i)) := by
          calc (Fintype.card (Fin K → Fin L) : ℝ) * ((K : ℝ) * (c1Prob N L K * ((H + 1 : ℕ) : ℝ) / 32))
              = ∑ _i : Fin K, (Fintype.card (Fin K → Fin L) : ℝ) *
                  (c1Prob N L K * ((H + 1 : ℕ) : ℝ) / 32) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
            _ ≤ _ := Finset.sum_le_sum fun i _ => hper_i i
        calc (K : ℝ) * (c1Prob N L K * ((H + 1 : ℕ) : ℝ) / 32)
            = (1 / (Fintype.card (Fin K → Fin L) : ℝ)) *
                ((Fintype.card (Fin K → Fin L) : ℝ) *
                  ((K : ℝ) * (c1Prob N L K * ((H + 1 : ℕ) : ℝ) / 32))) := by
              field_simp [hcard_pos.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left htot (by positivity)
      have hmin_le : min (((H + 1 : ℕ) : ℝ) / 32)
            ((K : ℝ) * (L : ℝ) * ((H + 1 : ℕ) : ℝ) / (160 * (N : ℝ))) ≤
          (K : ℝ) * (c1Prob N L K * ((H + 1 : ℕ) : ℝ) / 32) := by
        unfold c1Prob
        rw [show (K : ℝ) * (min (1 / (K : ℝ)) (((L / 2 : ℕ) : ℝ) / (2 * (N : ℝ))) *
              ((H + 1 : ℕ) : ℝ) / 32) =
            ((K : ℝ) * ((H + 1 : ℕ) : ℝ) / 32) *
              min (1 / (K : ℝ)) (((L / 2 : ℕ) : ℝ) / (2 * (N : ℝ))) by ring]
        rw [mul_min_of_nonneg _ _ (by positivity)]
        refine le_min ?_ ?_
        · refine le_trans (min_le_left _ _) (le_of_eq ?_)
          field_simp [hKpos.ne']
        · refine le_trans (min_le_right _ _) ?_
          have h25 := floor_half_ge_two_fifths hL
          have hmul : (K : ℝ) * ((H + 1 : ℕ) : ℝ) * ((2 / 5 : ℝ) * (L : ℝ)) ≤
              (K : ℝ) * ((H + 1 : ℕ) : ℝ) * ((L / 2 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left h25 (by positivity)
          have hdiv := div_le_div_of_nonneg_right hmul (show (0 : ℝ) ≤ 64 * (N : ℝ) by positivity)
          calc (K : ℝ) * (L : ℝ) * ((H + 1 : ℕ) : ℝ) / (160 * (N : ℝ))
              = (K : ℝ) * ((H + 1 : ℕ) : ℝ) * ((2 / 5 : ℝ) * (L : ℝ)) / (64 * (N : ℝ)) := by ring
            _ ≤ (K : ℝ) * ((H + 1 : ℕ) : ℝ) * ((L / 2 : ℕ) : ℝ) / (64 * (N : ℝ)) := hdiv
            _ = (K : ℝ) * ((H + 1 : ℕ) : ℝ) / 32 * (((L / 2 : ℕ) : ℝ) / (2 * (N : ℝ))) := by ring
      exact le_trans hmin_le havg_ge
    obtain ⟨θ, hθ⟩ := hex
    exact ⟨c1Instance N (H + 1) B L K μ hN hL hK hLμ hpow θ, hθ⟩

-- Section 6: Exhaustive case synthesis, Theorem 1 (minimax rate), and sample complexity.

def MRate (H B : ℕ) (μ : ℝ) : ℝ :=
  (H : ℝ) * min (B : ℝ) (μ * Real.log (B : ℝ) / Real.log (μ + 1))

lemma MRate_div_eq (N H B : ℕ) (μ : ℝ) :
    MRate H B μ / (N : ℝ) =
      min ((H : ℝ) * (B : ℝ) / (N : ℝ))
        (μ * (H : ℝ) * Real.log (B : ℝ) / ((N : ℝ) * Real.log (μ + 1))) := by
  unfold MRate
  have hH : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
  have hNinv : (0 : ℝ) ≤ ((N : ℝ))⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
  rw [mul_min_of_nonneg _ _ hH, div_eq_inv_mul, mul_min_of_nonneg _ _ hNinv]
  congr 1 <;> ring

lemma Psi_eq_min_MRate (N H B : ℕ) (μ : ℝ) :
    Psi N H B μ = min (H : ℝ) (MRate H B μ / (N : ℝ)) := by
  unfold Psi
  rw [MRate_div_eq]

lemma div_log_add_one_le_four_div_log_five {μ : ℝ} (hμ1 : 1 ≤ μ) (hμ4 : μ ≤ 4) :
    μ / Real.log (μ + 1) ≤ 4 / Real.log 5 := by
  have hconc := strictConcaveOn_log_Ioi.concaveOn
  have hmem1 : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
  have hmem5 : (5 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
  have ha : 0 ≤ 1 - μ / 4 := by linarith
  have hb : 0 ≤ μ / 4 := by linarith
  have hab : (1 - μ / 4) + μ / 4 = 1 := by ring
  have hineq := hconc.2 hmem1 hmem5 ha hb hab
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at hineq
  have harg : (1 - μ / 4) * 1 + μ / 4 * 5 = μ + 1 := by ring
  rw [harg] at hineq
  have hlogμ1 : 0 < Real.log (μ + 1) := Real.log_pos (by linarith)
  have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  rw [div_le_div_iff₀ hlogμ1 hlog5]
  linarith

lemma log2_const_caseA :
    (1 / 28 : ℝ) * (4 / Real.log 5) ≤ 1 / (16 * Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hpow : (2 : ℝ) ^ (64 : ℕ) ≤ (5 : ℝ) ^ (28 : ℕ) := by norm_num
  have hlog : Real.log ((2 : ℝ) ^ (64 : ℕ)) ≤ Real.log ((5 : ℝ) ^ (28 : ℕ)) :=
    Real.log_le_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  rw [show (1 / 28 : ℝ) * (4 / Real.log 5) = 1 / (7 * Real.log 5) by ring]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

lemma log_div_two_log_le_nat_log {b B : ℕ} (hb : 2 ≤ b) (hbB : b ≤ B) :
    Real.log (B : ℝ) / (2 * Real.log (b : ℝ)) ≤ (Nat.log b B : ℝ) := by
  have hb1 : 1 < b := by omega
  have hlog_pos : 1 ≤ Nat.log b B := Nat.le_log_of_pow_le hb1 (by simpa using hbB)
  have hlt : B < b ^ (Nat.log b B + 1) := Nat.lt_pow_succ_log_self hb1 B
  have hpow_le : b ^ (Nat.log b B + 1) ≤ b ^ (2 * Nat.log b B) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hBle : (B : ℝ) ≤ (b : ℝ) ^ (2 * Nat.log b B) := by
    exact_mod_cast le_trans (le_of_lt hlt) hpow_le
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast hb1)
  have hlog_le : Real.log (B : ℝ) ≤ Real.log ((b : ℝ) ^ (2 * Nat.log b B)) :=
    Real.log_le_log hBpos hBle
  rw [Real.log_pow] at hlog_le
  rw [div_le_iff₀ (by positivity)]
  push_cast at hlog_le
  linarith

theorem lower_bound_strong_floor (N H B : ℕ) (μ : ℝ)
    (hN : 1 ≤ N) (hH : 1 ≤ H) (hB : 2 ≤ B) (hμ1 : 1 ≤ μ) (hμH : μ ≤ (H : ℝ))
    (Alg : GlobalLearner N H B) :
    ∃ inst : AdmissibleInstance H B μ,
      min ((H : ℝ) / 32) ((1 / 427 : ℝ) * (MRate H B μ / (N : ℝ))) ≤
        expectedGap (Alg inst.nS inst.nA inst.ℬ inst.hCard) inst.M inst.πE := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hB2 : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hlogB : 0 < Real.log (B : ℝ) := Real.log_pos (by linarith)
  have hlogμ1 : 0 < Real.log (μ + 1) := Real.log_pos (by linarith)
  have hM_le_HB : MRate H B μ / (N : ℝ) ≤ (H : ℝ) * (B : ℝ) / (N : ℝ) := by
    rw [MRate_div_eq]; exact min_le_left _ _
  have hM_le_Log : MRate H B μ / (N : ℝ) ≤
      μ * (H : ℝ) * Real.log (B : ℝ) / ((N : ℝ) * Real.log (μ + 1)) := by
    rw [MRate_div_eq]; exact min_le_right _ _
  by_cases hμ4 : μ < 4
  · -- Case A: 1 <= mu < 4 (includes H in {1, 2, 3}).
    obtain ⟨inst, hinst⟩ := prop5_constructionII (μ := μ) hN hH hB hμ1 Alg
    refine ⟨inst, le_trans ?_ hinst⟩
    refine le_min (le_trans (min_le_left _ _) (by linarith)) ?_
    refine le_trans (min_le_right _ _) ?_
    have hmono := div_log_add_one_le_four_div_log_five hμ1 (le_of_lt hμ4)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hnatlog := log_div_two_log_le_nat_log (b := 2) (B := B) (le_refl 2) hB
    have hfac : 0 ≤ (H : ℝ) * Real.log (B : ℝ) / (N : ℝ) := by positivity
    have hlog5_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
    calc (1 / 427 : ℝ) * (MRate H B μ / (N : ℝ))
        ≤ (1 / 427 : ℝ) * (μ * (H : ℝ) * Real.log (B : ℝ) / ((N : ℝ) * Real.log (μ + 1))) :=
          mul_le_mul_of_nonneg_left hM_le_Log (by norm_num)
      _ = (1 / 427 : ℝ) * ((μ / Real.log (μ + 1)) * ((H : ℝ) * Real.log (B : ℝ) / (N : ℝ))) := by ring
      _ ≤ (1 / 28 : ℝ) * ((4 / Real.log 5) * ((H : ℝ) * Real.log (B : ℝ) / (N : ℝ))) := by
          have h1 : (μ / Real.log (μ + 1)) * ((H : ℝ) * Real.log (B : ℝ) / (N : ℝ)) ≤
              (4 / Real.log 5) * ((H : ℝ) * Real.log (B : ℝ) / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hmono hfac
          have hnn : 0 ≤ (4 / Real.log 5) * ((H : ℝ) * Real.log (B : ℝ) / (N : ℝ)) := by positivity
          calc (1 / 427 : ℝ) * ((μ / Real.log (μ + 1)) * ((H : ℝ) * Real.log (B : ℝ) / (N : ℝ)))
              ≤ (1 / 427 : ℝ) * ((4 / Real.log 5) * ((H : ℝ) * Real.log (B : ℝ) / (N : ℝ))) :=
                mul_le_mul_of_nonneg_left h1 (by norm_num)
            _ ≤ (1 / 28 : ℝ) * ((4 / Real.log 5) * ((H : ℝ) * Real.log (B : ℝ) / (N : ℝ))) :=
                mul_le_mul_of_nonneg_right (by norm_num) hnn
      _ = ((1 / 28 : ℝ) * (4 / Real.log 5)) * ((H : ℝ) * Real.log (B : ℝ) / (N : ℝ)) := by ring
      _ ≤ (1 / (16 * Real.log 2)) * ((H : ℝ) * Real.log (B : ℝ) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right log2_const_caseA hfac
      _ = (H : ℝ) * (Real.log (B : ℝ) / (2 * Real.log 2)) / (8 * (N : ℝ)) := by
          field_simp [hlog2_pos.ne', hNpos.ne']; ring
      _ ≤ (H : ℝ) * (Nat.log 2 B : ℝ) / (8 * (N : ℝ)) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left (by simpa using hnatlog) hHpos.le
  · push_neg at hμ4
    by_cases hB4 : B < 4
    · -- Case B: mu >= 4 and B in {2, 3}.
      obtain ⟨inst, hinst⟩ := prop5_constructionII (μ := μ) hN hH hB hμ1 Alg
      refine ⟨inst, le_trans ?_ hinst⟩
      refine le_min (le_trans (min_le_left _ _) (by linarith)) ?_
      refine le_trans (min_le_right _ _) ?_
      have hB3 : (B : ℝ) ≤ 3 := by exact_mod_cast (show B ≤ 3 by omega)
      have hlog1 : (1 : ℝ) ≤ (Nat.log 2 B : ℝ) := by
        exact_mod_cast Nat.le_log_of_pow_le (by omega : 1 < 2) (by omega : 2 ^ 1 ≤ B)
      calc (1 / 427 : ℝ) * (MRate H B μ / (N : ℝ))
          ≤ (1 / 427 : ℝ) * ((H : ℝ) * (B : ℝ) / (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hM_le_HB (by norm_num)
        _ ≤ (1 / 427 : ℝ) * ((H : ℝ) * 3 / (N : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB3 hHpos.le) hNpos.le
        _ ≤ (H : ℝ) * 1 / (8 * (N : ℝ)) := by
            rw [show (1 / 427 : ℝ) * ((H : ℝ) * 3 / (N : ℝ)) = (3 / 427 : ℝ) * ((H : ℝ) / (N : ℝ)) by ring]
            rw [show (H : ℝ) * 1 / (8 * (N : ℝ)) = (1 / 8 : ℝ) * ((H : ℝ) / (N : ℝ)) by ring]
            exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ ≤ (H : ℝ) * (Nat.log 2 B : ℝ) / (8 * (N : ℝ)) := by
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog1 hHpos.le) (by positivity)
    · push_neg at hB4
      by_cases hBfl : B ≤ Nat.floor μ
      · -- Case C: mu >= 4 and 4 <= B <= floor(mu).
        have hBμ : (B : ℝ) ≤ μ :=
          le_trans (by exact_mod_cast hBfl : (B : ℝ) ≤ (Nat.floor μ : ℝ)) (Nat.floor_le (by linarith))
        obtain ⟨inst, hinst⟩ := prop4_constructionI (L := B) (K := 1) (μ := μ)
          hN hB4 (le_refl 1) hBμ hμH (by simp) Alg
        refine ⟨inst, le_trans ?_ hinst⟩
        refine le_min (min_le_left _ _) ?_
        refine le_trans (min_le_right _ _) ?_
        calc (1 / 427 : ℝ) * (MRate H B μ / (N : ℝ))
            ≤ (1 / 427 : ℝ) * ((H : ℝ) * (B : ℝ) / (N : ℝ)) :=
              mul_le_mul_of_nonneg_left hM_le_HB (by norm_num)
          _ ≤ (1 / 160 : ℝ) * ((H : ℝ) * (B : ℝ) / (N : ℝ)) :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = ((1 : ℕ) : ℝ) * (B : ℝ) * (H : ℝ) / (160 * (N : ℝ)) := by push_cast; ring
      · -- Case D: mu >= 4 and B > floor(mu).
        push_neg at hBfl
        set L := Nat.floor μ
        set K := Nat.log L B
        have hL4 : 4 ≤ L := Nat.le_floor (by exact_mod_cast hμ4)
        have hLμ : (L : ℝ) ≤ μ := Nat.floor_le (by linarith)
        have hLB : L ≤ B := le_of_lt hBfl
        have hK1 : 1 ≤ K := Nat.le_log_of_pow_le (by omega) (by simpa using hLB)
        have hpow : L ^ K ≤ B := Nat.pow_log_le_self L (by omega)
        obtain ⟨inst, hinst⟩ := prop4_constructionI (L := L) (K := K) (μ := μ)
          hN hL4 hK1 hLμ hμH hpow Alg
        refine ⟨inst, le_trans ?_ hinst⟩
        refine le_min (min_le_left _ _) ?_
        refine le_trans (min_le_right _ _) ?_
        have hLgt : (3 / 4 : ℝ) * μ ≤ (L : ℝ) := by
          have hlt := Nat.lt_floor_add_one μ
          linarith
        have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
        have hlogL_pos : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
        have hlogL_le : Real.log (L : ℝ) ≤ Real.log (μ + 1) :=
          Real.log_le_log hLpos (by linarith)
        have hK_ge : Real.log (B : ℝ) / (2 * Real.log (μ + 1)) ≤ (K : ℝ) := by
          have h1 : Real.log (B : ℝ) / (2 * Real.log (μ + 1)) ≤
              Real.log (B : ℝ) / (2 * Real.log (L : ℝ)) :=
            div_le_div_of_nonneg_left hlogB.le (by positivity) (by linarith)
          exact le_trans h1 (log_div_two_log_le_nat_log (by omega) hLB)
        have hKL_ge : (3 / 8 : ℝ) * (μ * Real.log (B : ℝ) / Real.log (μ + 1)) ≤
            (K : ℝ) * (L : ℝ) := by
          have hmul := mul_le_mul hK_ge hLgt (by positivity) (Nat.cast_nonneg K)
          calc (3 / 8 : ℝ) * (μ * Real.log (B : ℝ) / Real.log (μ + 1))
              = (Real.log (B : ℝ) / (2 * Real.log (μ + 1))) * ((3 / 4 : ℝ) * μ) := by ring
            _ ≤ (K : ℝ) * (L : ℝ) := hmul
        have hfactor_nn : 0 ≤ μ * (H : ℝ) * Real.log (B : ℝ) / ((N : ℝ) * Real.log (μ + 1)) := by
          positivity
        calc (1 / 427 : ℝ) * (MRate H B μ / (N : ℝ))
            ≤ (1 / 427 : ℝ) * (μ * (H : ℝ) * Real.log (B : ℝ) / ((N : ℝ) * Real.log (μ + 1))) :=
              mul_le_mul_of_nonneg_left hM_le_Log (by norm_num)
          _ ≤ (3 / 1280 : ℝ) * (μ * (H : ℝ) * Real.log (B : ℝ) / ((N : ℝ) * Real.log (μ + 1))) :=
              mul_le_mul_of_nonneg_right (by norm_num) hfactor_nn
          _ = ((3 / 8 : ℝ) * (μ * Real.log (B : ℝ) / Real.log (μ + 1))) * (H : ℝ) / (160 * (N : ℝ)) := by
              ring
          _ ≤ (K : ℝ) * (L : ℝ) * (H : ℝ) / (160 * (N : ℝ)) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKL_ge hHpos.le) (by positivity)

theorem lower_bound_universal (N H B : ℕ) (μ : ℝ)
    (hN : 1 ≤ N) (hH : 1 ≤ H) (hB : 2 ≤ B) (hμ1 : 1 ≤ μ) (hμH : μ ≤ (H : ℝ))
    (Alg : GlobalLearner N H B) :
    ∃ inst : AdmissibleInstance H B μ,
      (1 / 427 : ℝ) * Psi N H B μ ≤
        expectedGap (Alg inst.nS inst.nA inst.ℬ inst.hCard) inst.M inst.πE := by
  obtain ⟨inst, hinst⟩ := lower_bound_strong_floor N H B μ hN hH hB hμ1 hμH Alg
  refine ⟨inst, le_trans ?_ hinst⟩
  rw [Psi_eq_min_MRate, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 427)]
  have hHnn : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
  exact le_min (le_trans (min_le_left _ _) (by linarith)) (min_le_right _ _)

lemma worstCaseRisk_bddAbove (N H B : ℕ) (μ : ℝ) (Alg : GlobalLearner N H B) :
    BddAbove { r : ℝ | ∃ inst : AdmissibleInstance H B μ,
      r = expectedGap (Alg inst.nS inst.nA inst.ℬ inst.hCard) inst.M inst.πE } := by
  refine ⟨(H : ℝ), ?_⟩
  rintro r ⟨inst, rfl⟩
  exact expectedGap_le_H _ inst.M inst.πE

lemma worstCaseRisk_nonempty (N H B : ℕ) (μ : ℝ)
    (hN : 1 ≤ N) (hB : 2 ≤ B) (hμ1 : 1 ≤ μ) (Alg : GlobalLearner N H B) :
    { r : ℝ | ∃ inst : AdmissibleInstance H B μ,
      r = expectedGap (Alg inst.nS inst.nA inst.ℬ inst.hCard) inst.M inst.πE }.Nonempty := by
  let inst0 := c2Instance N H B μ hN hB hμ1 (fun _ => 0)
  exact ⟨expectedGap (Alg inst0.nS inst0.nA inst0.ℬ inst0.hCard) inst0.M inst0.πE, inst0, rfl⟩

theorem minimax_strong_floor (N H B : ℕ) (μ : ℝ)
    (hN : 1 ≤ N) (hH : 1 ≤ H) (hB : 2 ≤ B) (hμ1 : 1 ≤ μ) (hμH : μ ≤ (H : ℝ)) :
    min ((H : ℝ) / 32) ((1 / 427 : ℝ) * (MRate H B μ / (N : ℝ))) ≤ minimaxRisk N H B μ := by
  unfold minimaxRisk
  refine le_csInf ?_ ?_
  · exact ⟨worstCaseRisk N H B μ (combinedLearner N H B μ hN hH hB),
      combinedLearner N H B μ hN hH hB, rfl⟩
  · rintro R ⟨Alg, rfl⟩
    obtain ⟨inst, hinst⟩ := lower_bound_strong_floor N H B μ hN hH hB hμ1 hμH Alg
    exact le_trans hinst (le_csSup (worstCaseRisk_bddAbove N H B μ Alg) ⟨inst, rfl⟩)

theorem minimax_rate (N H B : ℕ) (μ : ℝ)
    (hN : 1 ≤ N) (hH : 1 ≤ H) (hB : 2 ≤ B) (hμ1 : 1 ≤ μ) (hμH : μ ≤ (H : ℝ)) :
    (1 / 427 : ℝ) * Psi N H B μ ≤ minimaxRisk N H B μ ∧
      minimaxRisk N H B μ ≤ 4 * Psi N H B μ := by
  have hfloor := minimax_strong_floor N H B μ hN hH hB hμ1 hμH
  have hlow : (1 / 427 : ℝ) * Psi N H B μ ≤ minimaxRisk N H B μ := by
    refine le_trans ?_ hfloor
    rw [Psi_eq_min_MRate, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 427)]
    have hHnn : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
    exact le_min (le_trans (min_le_left _ _) (by linarith)) (min_le_right _ _)
  have hbdd : BddBelow { R : ℝ | ∃ Alg : GlobalLearner N H B, R = worstCaseRisk N H B μ Alg } := by
    refine ⟨min ((H : ℝ) / 32) ((1 / 427 : ℝ) * (MRate H B μ / (N : ℝ))), ?_⟩
    rintro R ⟨Alg, rfl⟩
    obtain ⟨inst, hinst⟩ := lower_bound_strong_floor N H B μ hN hH hB hμ1 hμH Alg
    exact le_trans hinst (le_csSup (worstCaseRisk_bddAbove N H B μ Alg) ⟨inst, rfl⟩)
  have hup_worst : worstCaseRisk N H B μ (combinedLearner N H B μ hN hH hB) ≤ 4 * Psi N H B μ := by
    unfold worstCaseRisk
    refine csSup_le (worstCaseRisk_nonempty N H B μ hN hB hμ1 _) ?_
    rintro r ⟨inst, rfl⟩
    exact upper_bound_combined N H B μ hN hH hB hμ1 inst
  have hup : minimaxRisk N H B μ ≤ 4 * Psi N H B μ :=
    le_trans (csInf_le hbdd ⟨combinedLearner N H B μ hN hH hB, rfl⟩) hup_worst
  exact ⟨hlow, hup⟩

theorem sample_complexity_bounds (N H B : ℕ) (μ ε : ℝ)
    (hN : 1 ≤ N) (hH : 1 ≤ H) (hB : 2 ≤ B) (hμ1 : 1 ≤ μ) (hμH : μ ≤ (H : ℝ))
    (hε0 : 0 < ε) (hεH : ε ≤ (H : ℝ) / 427) :
    ((N : ℝ) < (1 / 427 : ℝ) * MRate H B μ / ε → ε < minimaxRisk N H B μ) ∧
      (4 * MRate H B μ / ε ≤ (N : ℝ) → minimaxRisk N H B μ ≤ ε) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  constructor
  · intro hNlt
    have hfloor := minimax_strong_floor N H B μ hN hH hB hμ1 hμH
    have h1 : ε < (H : ℝ) / 32 := by linarith
    have h2 : ε < (1 / 427 : ℝ) * (MRate H B μ / (N : ℝ)) := by
      have hmul : (N : ℝ) * ε < (1 / 427 : ℝ) * MRate H B μ := (lt_div_iff₀ hε0).mp hNlt
      rw [show (1 / 427 : ℝ) * (MRate H B μ / (N : ℝ)) = ((1 / 427 : ℝ) * MRate H B μ) / (N : ℝ) by ring]
      exact (lt_div_iff₀ hNpos).mpr (by linarith)
    exact lt_of_lt_of_le (lt_min h1 h2) hfloor
  · intro hNge
    have hup := (minimax_rate N H B μ hN hH hB hμ1 hμH).2
    have hle1 : 4 * Psi N H B μ ≤ 4 * (MRate H B μ / (N : ℝ)) := by
      rw [Psi_eq_min_MRate]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
    have hle2 : 4 * (MRate H B μ / (N : ℝ)) ≤ ε := by
      have hmul : 4 * MRate H B μ ≤ (N : ℝ) * ε := (div_le_iff₀ hε0).mp hNge
      rw [show 4 * (MRate H B μ / (N : ℝ)) = (4 * MRate H B μ) / (N : ℝ) by ring]
      exact (div_le_iff₀ hNpos).mpr (by linarith)
    exact le_trans hup (le_trans hle1 hle2)

end

end FrontierRL.Imitation495

namespace FrontierRL.Imitation495.Certificate

open FrontierRL.Imitation495

def stoppingPDL : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] [DecidableEq A]
    (M : FiniteMDP S A) (H : ℕ) (π πE : S → A) (μ : ℝ),
    Recoverable M H πE μ →
    ∀ (σ : (Fin H → S) → ℕ), IsStoppingTime σ →
      JDet M H πE - JDet M H π ≤
        μ * (∑ τ : Fin H → S, stateRolloutProb M π τ *
              ∑ h : Fin H, if h.1 < σ τ ∧ π (τ h) ≠ πE (τ h) then (1 : ℝ) else 0) +
        (H : ℝ) * (∑ τ : Fin H → S, if σ τ < H then stateRolloutProb M π τ else 0)

theorem checkedStoppingPDL : stoppingPDL :=
  fun _ _ _ _ _ M H π πE μ hRec σ hσ => stopping_pdl_bound M H π πE μ hRec σ hσ

def alg1Bound : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] [DecidableEq A]
    (M : FiniteMDP S A) (H N B : ℕ) (μ : ℝ)
    (hH : 0 < H) (hN : 0 < N) (ℬ : Finset (S → A)) (πE : S → A),
    ℬ.card = B → ∀ (hMem : πE ∈ ℬ), Recoverable M H πE μ →
      behavExpectedGap (alg1Behav H N hH hN ℬ ⟨πE, hMem⟩) M πE ≤
        min (H : ℝ) ((H : ℝ) * ((B : ℝ) - 1) / (N : ℝ))

theorem checkedAlg1 : alg1Bound :=
  fun _ _ _ _ _ M H N B μ hH hN ℬ πE hCard hMem hRec =>
    prop1_alg1_bound M H N B μ hH hN ℬ πE hCard hMem hRec

def alg2Bound : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] [DecidableEq A] [Nonempty A]
    (M : FiniteMDP S A) (H N B : ℕ) (μ : ℝ)
    (hH : 0 < H) (hN : 0 < N), 0 ≤ μ →
    ∀ (ℬ : Finset (S → A)) (πE : S → A),
      ℬ.card = B → πE ∈ ℬ → Recoverable M H πE μ →
        behavExpectedGap (alg2Behav H N hH hN ℬ) M πE ≤
          min (H : ℝ) (μ * (H : ℝ) * (Nat.log 2 B : ℝ) / (N : ℝ))

theorem checkedAlg2 : alg2Bound :=
  fun _ _ _ _ _ _ M H N B μ hH hN hμ0 ℬ πE hCard hMem hRec =>
    prop2_alg2_bound M H N B μ hH hN hμ0 ℬ πE hCard hMem hRec

def alg3Bound : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] [DecidableEq A] [Nonempty A]
    (M : FiniteMDP S A) (H N B : ℕ) (μ : ℝ)
    (hH : 0 < H) (hN : 0 < N) (hμ : Real.exp 1 ≤ μ)
    (ℬ : Finset (S → A)) (πE : S → A),
    ℬ.card = B → πE ∈ ℬ → Recoverable M H πE μ →
      behavExpectedGap (alg3Behav H N hH hN μ hμ ℬ) M πE ≤
        min (H : ℝ) (((2 * Real.exp 1 - 1) / (Real.exp 1 - 1)) *
          (μ * (H : ℝ) * Real.log (B : ℝ) / ((N : ℝ) * Real.log μ)))

theorem checkedAlg3 : alg3Bound :=
  fun _ _ _ _ _ _ M H N B μ hH hN hμ ℬ πE hCard hMem hRec =>
    prop3_alg3_bound M H N B μ hH hN hμ ℬ πE hCard hMem hRec

def upperBound : Prop :=
  ∀ (N H B : ℕ) (μ : ℝ) (hN : 1 ≤ N) (hH : 1 ≤ H) (hB : 2 ≤ B), 1 ≤ μ →
    ∀ inst : AdmissibleInstance H B μ,
      expectedGap (combinedLearner N H B μ hN hH hB inst.nS inst.nA inst.ℬ inst.hCard)
        inst.M inst.πE ≤ 4 * Psi N H B μ

theorem checkedUpper : upperBound := upper_bound_combined

def constructionI : Prop :=
  ∀ (N H B L K : ℕ) (μ : ℝ),
    1 ≤ N → 4 ≤ L → 1 ≤ K → (L : ℝ) ≤ μ → μ ≤ (H : ℝ) → L ^ K ≤ B →
    ∀ Alg : GlobalLearner N H B,
      ∃ inst : AdmissibleInstance H B μ,
        min ((H : ℝ) / 32) ((K : ℝ) * (L : ℝ) * (H : ℝ) / (160 * (N : ℝ))) ≤
          expectedGap (Alg inst.nS inst.nA inst.ℬ inst.hCard) inst.M inst.πE

theorem checkedConstructionI : constructionI :=
  fun _ _ _ _ _ _ hN hL hK hLμ hμH hpow Alg =>
    prop4_constructionI hN hL hK hLμ hμH hpow Alg

def constructionII : Prop :=
  ∀ (N H B : ℕ) (μ : ℝ),
    1 ≤ N → 1 ≤ H → 2 ≤ B → 1 ≤ μ →
    ∀ Alg : GlobalLearner N H B,
      ∃ inst : AdmissibleInstance H B μ,
        min ((H : ℝ) / 4) ((H : ℝ) * (Nat.log 2 B : ℝ) / (8 * (N : ℝ))) ≤
          expectedGap (Alg inst.nS inst.nA inst.ℬ inst.hCard) inst.M inst.πE

theorem checkedConstructionII : constructionII :=
  fun _ _ _ _ hN hH hB hμ1 Alg => prop5_constructionII hN hH hB hμ1 Alg

def universalLower : Prop :=
  ∀ (N H B : ℕ) (μ : ℝ),
    1 ≤ N → 1 ≤ H → 2 ≤ B → 1 ≤ μ → μ ≤ (H : ℝ) →
    ∀ Alg : GlobalLearner N H B,
      ∃ inst : AdmissibleInstance H B μ,
        (1 / 427 : ℝ) * Psi N H B μ ≤
          expectedGap (Alg inst.nS inst.nA inst.ℬ inst.hCard) inst.M inst.πE

theorem checkedLower : universalLower := lower_bound_universal

def minimaxRate : Prop :=
  ∀ (N H B : ℕ) (μ : ℝ),
    1 ≤ N → 1 ≤ H → 2 ≤ B → 1 ≤ μ → μ ≤ (H : ℝ) →
    (1 / 427 : ℝ) * Psi N H B μ ≤ minimaxRisk N H B μ ∧
      minimaxRisk N H B μ ≤ 4 * Psi N H B μ

theorem checkedMinimaxRate : minimaxRate := minimax_rate

def sampleComplexity : Prop :=
  ∀ (N H B : ℕ) (μ ε : ℝ),
    1 ≤ N → 1 ≤ H → 2 ≤ B → 1 ≤ μ → μ ≤ (H : ℝ) →
    0 < ε → ε ≤ (H : ℝ) / 427 →
    ((N : ℝ) < (1 / 427 : ℝ) * MRate H B μ / ε → ε < minimaxRisk N H B μ) ∧
      (4 * MRate H B μ / ε ≤ (N : ℝ) → minimaxRisk N H B μ ≤ ε)

theorem checkedSampleComplexity : sampleComplexity := sample_complexity_bounds

end FrontierRL.Imitation495.Certificate

-- Public target comparisons and axiom reports.
example : FrontierRL.Imitation495.Certificate.stoppingPDL := FrontierRL.Imitation495.Certificate.checkedStoppingPDL
#print axioms FrontierRL.Imitation495.Certificate.checkedStoppingPDL
example : FrontierRL.Imitation495.Certificate.alg1Bound := FrontierRL.Imitation495.Certificate.checkedAlg1
#print axioms FrontierRL.Imitation495.Certificate.checkedAlg1
example : FrontierRL.Imitation495.Certificate.alg2Bound := FrontierRL.Imitation495.Certificate.checkedAlg2
#print axioms FrontierRL.Imitation495.Certificate.checkedAlg2
example : FrontierRL.Imitation495.Certificate.alg3Bound := FrontierRL.Imitation495.Certificate.checkedAlg3
#print axioms FrontierRL.Imitation495.Certificate.checkedAlg3
example : FrontierRL.Imitation495.Certificate.upperBound := FrontierRL.Imitation495.Certificate.checkedUpper
#print axioms FrontierRL.Imitation495.Certificate.checkedUpper
example : FrontierRL.Imitation495.Certificate.constructionI := FrontierRL.Imitation495.Certificate.checkedConstructionI
#print axioms FrontierRL.Imitation495.Certificate.checkedConstructionI
example : FrontierRL.Imitation495.Certificate.constructionII := FrontierRL.Imitation495.Certificate.checkedConstructionII
#print axioms FrontierRL.Imitation495.Certificate.checkedConstructionII
example : FrontierRL.Imitation495.Certificate.universalLower := FrontierRL.Imitation495.Certificate.checkedLower
#print axioms FrontierRL.Imitation495.Certificate.checkedLower
example : FrontierRL.Imitation495.Certificate.minimaxRate := FrontierRL.Imitation495.Certificate.checkedMinimaxRate
#print axioms FrontierRL.Imitation495.Certificate.checkedMinimaxRate
example : FrontierRL.Imitation495.Certificate.sampleComplexity := FrontierRL.Imitation495.Certificate.checkedSampleComplexity
#print axioms FrontierRL.Imitation495.Certificate.checkedSampleComplexity


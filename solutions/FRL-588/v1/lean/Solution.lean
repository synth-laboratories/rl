import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace FrontierRL.GapHiddenReward588

open Finset BigOperators

noncomputable section

-- Section 1: Elementary Finite-Maximum Helpers and Backward Induction

def maxA {A : Type} [Fintype A] [Nonempty A] (f : A → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty f

def argmaxA {A : Type} [Fintype A] [Nonempty A] (f : A → ℝ) : A :=
  Classical.choose (Finset.exists_mem_eq_sup' Finset.univ_nonempty f)

lemma le_maxA {A : Type} [Fintype A] [Nonempty A] (f : A → ℝ) (a : A) :
    f a ≤ maxA f :=
  Finset.le_sup' f (Finset.mem_univ a)

lemma maxA_le_iff {A : Type} [Fintype A] [Nonempty A] (f : A → ℝ) (c : ℝ) :
    maxA f ≤ c ↔ ∀ a : A, f a ≤ c := by
  simp [maxA, Finset.sup'_le_iff]

lemma maxA_le {A : Type} [Fintype A] [Nonempty A] {f : A → ℝ} {c : ℝ}
    (h : ∀ a : A, f a ≤ c) : maxA f ≤ c :=
  (maxA_le_iff f c).2 h

lemma maxA_mono {A : Type} [Fintype A] [Nonempty A] {f g : A → ℝ}
    (h : ∀ a : A, f a ≤ g a) : maxA f ≤ maxA g :=
  maxA_le fun a => (h a).trans (le_maxA g a)

lemma eval_argmaxA {A : Type} [Fintype A] [Nonempty A] (f : A → ℝ) :
    f (argmaxA f) = maxA f := by
  have hspec := Classical.choose_spec (Finset.exists_mem_eq_sup' Finset.univ_nonempty f)
  exact hspec.2.symm

lemma nat_backward_induction (H : ℕ) (P : ℕ → Prop)
    (hbase : P H) (hstep : ∀ h, h < H → P (h + 1) → P h) :
    ∀ h ≤ H, P h := by
  suffices ∀ d ≤ H, P (H - d) by
    intro h hh
    have hd : H - h ≤ H := Nat.sub_le H h
    have heq : H - (H - h) = h := Nat.sub_sub_self hh
    simpa [heq] using this (H - h) hd
  intro d
  induction d with
  | zero =>
    intro _
    simpa using hbase
  | succ d ih =>
    intro hd
    have hlt : H - (d + 1) < H := by omega
    have hprev : H - (d + 1) + 1 = H - d := by omega
    apply hstep (H - (d + 1)) hlt
    rw [hprev]
    exact ih (by omega)

-- Section 2: Episodic Tabular MDP Setup (matching FRL-588/v1/question.json verbatim)

structure Kernel (S A : Type) [Fintype S] where
  prob : S → A → S → ℝ
  nonneg : ∀ s a s', 0 ≤ prob s a s'
  sum_one : ∀ s a, ∑ s' : S, prob s a s' = 1

structure Reward (S A : Type) (H : ℕ) where
  val : Fin H → S → A → ℝ
  nonneg : ∀ h s a, 0 ≤ val h s a
  le_one : ∀ h s a, val h s a ≤ 1

abbrev Policy (S A : Type) (H : ℕ) := Fin H → S → A

structure Episode (S A : Type) (H : ℕ) where
  states : Fin H → S
  actions : Fin H → A

instance instFintypeEpisode (S A : Type) (H : ℕ) [Fintype S] [Fintype A] :
    Fintype (Episode S A H) :=
  Fintype.ofEquiv ((Fin H → S) × (Fin H → A))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun e => (e.states, e.actions)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

instance instDecidableEqEpisode (S A : Type) (H : ℕ) [DecidableEq S] [DecidableEq A] :
    DecidableEq (Episode S A H) := fun e1 e2 =>
  if h : e1.states = e2.states ∧ e1.actions = e2.actions then
    isTrue (by cases e1; cases e2; simp_all)
  else
    isFalse (by intro heq; apply h; cases heq; exact ⟨rfl, rfl⟩)

-- Public parameters matching FRL-588/v1/question.json verbatim.
structure ValidParams (S A : Type) [Fintype S] [Fintype A] where
  H : ℕ
  x1 : S
  ρ : ℝ
  ε : ℝ
  δ : ℝ
  hS : 5 ≤ Fintype.card S
  hA : 2 ≤ Fintype.card A
  hH : 2 + Nat.ceil (Real.logb (Fintype.card A : ℝ) (Fintype.card S : ℝ)) ≤ H
  hρ_pos : 0 < ρ
  hρ_le : ρ ≤ 1 / ((H : ℝ) * (Fintype.card S : ℝ))
  hε_pos : 0 < ε
  hε_lt : ε < ρ
  hδ_pos : 0 < δ
  hδ_le : δ ≤ 1 / 4

lemma ValidParams.nonemptyS {S A : Type} [Fintype S] [Fintype A] (p : ValidParams S A) :
    Nonempty S := ⟨p.x1⟩

lemma ValidParams.nonemptyA {S A : Type} [Fintype S] [Fintype A] (p : ValidParams S A) :
    Nonempty A := Fintype.card_pos_iff.mp (by have := p.hA; omega)

lemma ValidParams.three_le_H {S A : Type} [Fintype S] [Fintype A] (p : ValidParams S A) :
    3 ≤ p.H := by
  have hS1 : (1 : ℝ) < (Fintype.card S : ℝ) := by
    have := p.hS
    exact_mod_cast (by omega : 1 < Fintype.card S)
  have hA1 : (1 : ℝ) < (Fintype.card A : ℝ) := by
    have := p.hA
    exact_mod_cast (by omega : 1 < Fintype.card A)
  have hlogS : 0 < Real.log (Fintype.card S : ℝ) := Real.log_pos hS1
  have hlogA : 0 < Real.log (Fintype.card A : ℝ) := Real.log_pos hA1
  have hlogb : 0 < Real.logb (Fintype.card A : ℝ) (Fintype.card S : ℝ) := by
    rw [Real.logb]
    exact div_pos hlogS hlogA
  have hceil : 1 ≤ Nat.ceil (Real.logb (Fintype.card A : ℝ) (Fintype.card S : ℝ)) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hlogb).ne'
  have := p.hH
  omega

lemma ValidParams.H_pos {S A : Type} [Fintype S] [Fintype A] (p : ValidParams S A) :
    0 < p.H := by
  have := p.three_le_H; omega

lemma ValidParams.two_le_Hpred {S A : Type} [Fintype S] [Fintype A] (p : ValidParams S A) :
    2 ≤ p.H - 1 := by
  have := p.three_le_H; omega

-- Section 3: Bellman Operators, Value Functions, and Occupancy Measures

def kernelApply {S A : Type} [Fintype S] (P : Kernel S A) (f : S → ℝ) (s : S) (a : A) : ℝ :=
  ∑ s' : S, P.prob s a s' * f s'

def kernelVar {S A : Type} [Fintype S] (P : Kernel S A) (f : S → ℝ) (s : S) (a : A) : ℝ :=
  ∑ s' : S, P.prob s a s' * (f s' - kernelApply P f s a) ^ 2

lemma kernelApply_nonneg {S A : Type} [Fintype S] (P : Kernel S A) {f : S → ℝ}
    (hf : ∀ s', 0 ≤ f s') (s : S) (a : A) : 0 ≤ kernelApply P f s a :=
  Finset.sum_nonneg fun s' _ => mul_nonneg (P.nonneg s a s') (hf s')

lemma kernelApply_mono {S A : Type} [Fintype S] (P : Kernel S A) {f g : S → ℝ}
    (hfg : ∀ s', f s' ≤ g s') (s : S) (a : A) :
    kernelApply P f s a ≤ kernelApply P g s a :=
  Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (hfg s') (P.nonneg s a s')

lemma kernelApply_const {S A : Type} [Fintype S] (P : Kernel S A) (c : ℝ) (s : S) (a : A) :
    kernelApply P (fun _ => c) s a = c := by
  simp [kernelApply, ← Finset.sum_mul, P.sum_one]

lemma kernelApply_le_const {S A : Type} [Fintype S] (P : Kernel S A) {f : S → ℝ} {c : ℝ}
    (hf : ∀ s', f s' ≤ c) (s : S) (a : A) : kernelApply P f s a ≤ c := by
  calc kernelApply P f s a ≤ kernelApply P (fun _ => c) s a := kernelApply_mono P hf s a
    _ = c := kernelApply_const P c s a

lemma kernelApply_add {S A : Type} [Fintype S] (P : Kernel S A) (f g : S → ℝ) (s : S) (a : A) :
    kernelApply P (fun s' => f s' + g s') s a = kernelApply P f s a + kernelApply P g s a := by
  simp [kernelApply, mul_add, Finset.sum_add_distrib]

lemma kernelApply_sub {S A : Type} [Fintype S] (P : Kernel S A) (f g : S → ℝ) (s : S) (a : A) :
    kernelApply P (fun s' => f s' - g s') s a = kernelApply P f s a - kernelApply P g s a := by
  simp [kernelApply, mul_sub, Finset.sum_sub_distrib]

lemma kernelApply_smul {S A : Type} [Fintype S] (P : Kernel S A) (c : ℝ) (f : S → ℝ) (s : S) (a : A) :
    kernelApply P (fun s' => c * f s') s a = c * kernelApply P f s a := by
  simp [kernelApply, Finset.mul_sum, mul_left_comm]

lemma kernelVar_nonneg {S A : Type} [Fintype S] (P : Kernel S A) (f : S → ℝ) (s : S) (a : A) :
    0 ≤ kernelVar P f s a :=
  Finset.sum_nonneg fun s' _ => mul_nonneg (P.nonneg s a s') (sq_nonneg _)

lemma kernelVar_eq_second_moment_sub_sq {S A : Type} [Fintype S]
    (P : Kernel S A) (f : S → ℝ) (s : S) (a : A) :
    kernelVar P f s a = kernelApply P (fun s' => (f s') ^ 2) s a - (kernelApply P f s a) ^ 2 := by
  set μ := kernelApply P f s a
  have h1 : ∀ s' : S, P.prob s a s' * (f s' - μ) ^ 2 =
      P.prob s a s' * (f s') ^ 2 - 2 * μ * (P.prob s a s' * f s') + μ ^ 2 * P.prob s a s' := by
    intro s'; ring
  calc kernelVar P f s a
      = ∑ s' : S, (P.prob s a s' * (f s') ^ 2 - 2 * μ * (P.prob s a s' * f s') +
          μ ^ 2 * P.prob s a s') := Finset.sum_congr rfl fun s' _ => h1 s'
    _ = (∑ s' : S, P.prob s a s' * (f s') ^ 2) -
          2 * μ * (∑ s' : S, P.prob s a s' * f s') +
          μ ^ 2 * (∑ s' : S, P.prob s a s') := by
        simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = kernelApply P (fun s' => (f s') ^ 2) s a - 2 * μ * μ + μ ^ 2 * 1 := by
        rw [P.sum_one]; rfl
    _ = kernelApply P (fun s' => (f s') ^ 2) s a - μ ^ 2 := by ring

lemma kernelVar_shift {S A : Type} [Fintype S] (P : Kernel S A) (f : S → ℝ) (c : ℝ)
    (s : S) (a : A) :
    kernelVar P f s a =
      kernelApply P (fun s' => (f s' - c) ^ 2) s a - (kernelApply P f s a - c) ^ 2 := by
  have h2 : kernelApply P (fun s' => (f s' - c) ^ 2) s a =
      kernelApply P (fun s' => (f s') ^ 2) s a - 2 * c * kernelApply P f s a + c ^ 2 := by
    have hfun : ∀ s' : S, P.prob s a s' * (f s' - c) ^ 2 =
        P.prob s a s' * (f s') ^ 2 - 2 * c * (P.prob s a s' * f s') + c ^ 2 * P.prob s a s' := by
      intro s'; ring
    calc kernelApply P (fun s' => (f s' - c) ^ 2) s a
        = ∑ s' : S, (P.prob s a s' * (f s') ^ 2 - 2 * c * (P.prob s a s' * f s') +
            c ^ 2 * P.prob s a s') := Finset.sum_congr rfl fun s' _ => hfun s'
      _ = kernelApply P (fun s' => (f s') ^ 2) s a - 2 * c * kernelApply P f s a +
            c ^ 2 * (∑ s' : S, P.prob s a s') := by
          simp [kernelApply, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = kernelApply P (fun s' => (f s') ^ 2) s a - 2 * c * kernelApply P f s a + c ^ 2 := by
          rw [P.sum_one, mul_one]
  rw [kernelVar_eq_second_moment_sub_sq, h2]
  ring

-- Policy value functions V_h^π and Q_h^π (0-indexed stages h = 0, ..., H - 1; V_H^π = 0).
def Vpolicy {S A : Type} [Fintype S] {H : ℕ}
    (P : Kernel S A) (r : Reward S A H) (π : Policy S A H) (h : ℕ) (s : S) : ℝ :=
  if hh : h < H then
    r.val ⟨h, hh⟩ s (π ⟨h, hh⟩ s) + kernelApply P (Vpolicy P r π (h + 1)) s (π ⟨h, hh⟩ s)
  else 0
termination_by H - h

def Qpolicy {S A : Type} [Fintype S] {H : ℕ}
    (P : Kernel S A) (r : Reward S A H) (π : Policy S A H) (h : ℕ) (s : S) (a : A) : ℝ :=
  if hh : h < H then
    r.val ⟨h, hh⟩ s a + kernelApply P (Vpolicy P r π (h + 1)) s a
  else 0

lemma Vpolicy_of_lt {S A : Type} [Fintype S] {H : ℕ}
    (P : Kernel S A) (r : Reward S A H) (π : Policy S A H) {h : ℕ} (hh : h < H) (s : S) :
    Vpolicy P r π h s =
      r.val ⟨h, hh⟩ s (π ⟨h, hh⟩ s) + kernelApply P (Vpolicy P r π (h + 1)) s (π ⟨h, hh⟩ s) := by
  rw [Vpolicy]
  simp [hh]

lemma Vpolicy_of_ge {S A : Type} [Fintype S] {H : ℕ}
    (P : Kernel S A) (r : Reward S A H) (π : Policy S A H) {h : ℕ} (hh : H ≤ h) (s : S) :
    Vpolicy P r π h s = 0 := by
  rw [Vpolicy]
  simp [Nat.not_lt.mpr hh]

lemma Vpolicy_eq_Qpolicy {S A : Type} [Fintype S] {H : ℕ}
    (P : Kernel S A) (r : Reward S A H) (π : Policy S A H) {h : ℕ} (hh : h < H) (s : S) :
    Vpolicy P r π h s = Qpolicy P r π h s (π ⟨h, hh⟩ s) := by
  rw [Vpolicy_of_lt P r π hh, Qpolicy]
  simp [hh]

-- Optimal value functions V_h^* and Q_h^*.
def Vstar {S A : Type} [Fintype S] [Fintype A] [Nonempty A] {H : ℕ}
    (P : Kernel S A) (r : Reward S A H) (h : ℕ) (s : S) : ℝ :=
  if hh : h < H then
    maxA fun a : A => r.val ⟨h, hh⟩ s a + kernelApply P (Vstar P r (h + 1)) s a
  else 0
termination_by H - h

def Qstar {S A : Type} [Fintype S] [Fintype A] [Nonempty A] {H : ℕ}
    (P : Kernel S A) (r : Reward S A H) (h : ℕ) (s : S) (a : A) : ℝ :=
  if hh : h < H then
    r.val ⟨h, hh⟩ s a + kernelApply P (Vstar P r (h + 1)) s a
  else 0

lemma Vstar_of_lt {S A : Type} [Fintype S] [Fintype A] [Nonempty A] {H : ℕ}
    (P : Kernel S A) (r : Reward S A H) {h : ℕ} (hh : h < H) (s : S) :
    Vstar P r h s = maxA (Qstar P r h s) := by
  rw [Vstar]
  simp only [dif_pos hh]
  congr 1
  ext a
  simp [Qstar, hh]

lemma Vstar_of_ge {S A : Type} [Fintype S] [Fintype A] [Nonempty A] {H : ℕ}
    (P : Kernel S A) (r : Reward S A H) {h : ℕ} (hh : H ≤ h) (s : S) :
    Vstar P r h s = 0 := by
  rw [Vstar]
  simp [Nat.not_lt.mpr hh]

lemma Qstar_of_lt {S A : Type} [Fintype S] [Fintype A] [Nonempty A] {H : ℕ}
    (P : Kernel S A) (r : Reward S A H) {h : ℕ} (hh : h < H) (s : S) (a : A) :
    Qstar P r h s a = r.val ⟨h, hh⟩ s a + kernelApply P (Vstar P r (h + 1)) s a := by
  simp [Qstar, hh]

lemma Qstar_le_Vstar {S A : Type} [Fintype S] [Fintype A] [Nonempty A] {H : ℕ}
    (P : Kernel S A) (r : Reward S A H) (h : ℕ) (s : S) (a : A) :
    Qstar P r h s a ≤ Vstar P r h s := by
  by_cases hh : h < H
  · rw [Vstar_of_lt P r hh]
    exact le_maxA (Qstar P r h s) a
  · simp [Qstar, Vstar_of_ge P r (Nat.not_lt.mp hh), hh]

def actionGap {S A : Type} [Fintype S] [Fintype A] [Nonempty A] {H : ℕ}
    (P : Kernel S A) (r : Reward S A H) (h : Fin H) (s : S) (a : A) : ℝ :=
  Vstar P r h.1 s - Qstar P r h.1 s a

lemma actionGap_nonneg {S A : Type} [Fintype S] [Fintype A] [Nonempty A] {H : ℕ}
    (P : Kernel S A) (r : Reward S A H) (h : Fin H) (s : S) (a : A) :
    0 ≤ actionGap P r h s a :=
  sub_nonneg.mpr (Qstar_le_Vstar P r h.1 s a)

-- Gap condition at every stage, state (including unreachable states), and action.
def HasGapBound {S A : Type} [Fintype S] [Fintype A] [Nonempty A] {H : ℕ}
    (P : Kernel S A) (r : Reward S A H) (ρ : ℝ) : Prop :=
  ∀ (h : Fin H) (s : S) (a : A),
    actionGap P r h s a = 0 ∨ ρ ≤ actionGap P r h s a

lemma Vpolicy_nonneg {S A : Type} [Fintype S] {H : ℕ}
    (P : Kernel S A) (r : Reward S A H) (π : Policy S A H) :
    ∀ h ≤ H, ∀ s : S, 0 ≤ Vpolicy P r π h s := by
  refine nat_backward_induction H _ ?_ ?_
  · intro s; rw [Vpolicy_of_ge P r π le_rfl]
  · intro h hh ih s
    rw [Vpolicy_of_lt P r π hh]
    exact add_nonneg (r.nonneg ⟨h, hh⟩ s _) (kernelApply_nonneg P ih s _)

lemma Vpolicy_le_Vstar {S A : Type} [Fintype S] [Fintype A] [Nonempty A] {H : ℕ}
    (P : Kernel S A) (r : Reward S A H) (π : Policy S A H) :
    ∀ h ≤ H, ∀ s : S, Vpolicy P r π h s ≤ Vstar P r h s := by
  refine nat_backward_induction H _ ?_ ?_
  · intro s
    rw [Vpolicy_of_ge P r π le_rfl, Vstar_of_ge P r le_rfl]
  · intro h hh ih s
    rw [Vpolicy_of_lt P r π hh, Vstar_of_lt P r hh]
    refine le_trans ?_ (le_maxA (Qstar P r h s) (π ⟨h, hh⟩ s))
    rw [Qstar_of_lt P r hh]
    exact add_le_add_left (kernelApply_mono P ih s _) _

lemma Vstar_nonneg {S A : Type} [Fintype S] [Fintype A] [Nonempty A] {H : ℕ}
    (P : Kernel S A) (r : Reward S A H) (h : ℕ) (s : S) :
    0 ≤ Vstar P r h s := by
  by_cases hh : h ≤ H
  · let π0 : Policy S A H := fun _ _ => Classical.arbitrary A
    exact (Vpolicy_nonneg P r π0 h hh s).trans (Vpolicy_le_Vstar P r π0 h hh s)
  · rw [Vstar_of_ge P r (by omega)]

lemma Vstar_le_rem {S A : Type} [Fintype S] [Fintype A] [Nonempty A] {H : ℕ}
    (P : Kernel S A) (r : Reward S A H) :
    ∀ h ≤ H, ∀ s : S, Vstar P r h s ≤ ((H - h : ℕ) : ℝ) := by
  refine nat_backward_induction H _ ?_ ?_
  · intro s
    rw [Vstar_of_ge P r le_rfl]
    simp
  · intro h hh ih s
    rw [Vstar_of_lt P r hh]
    apply maxA_le
    intro a
    rw [Qstar_of_lt P r hh]
    have hrem : (1 : ℝ) + ((H - (h + 1) : ℕ) : ℝ) = ((H - h : ℕ) : ℝ) := by
      have : 1 + (H - (h + 1)) = H - h := by omega
      exact_mod_cast this
    calc r.val ⟨h, hh⟩ s a + kernelApply P (Vstar P r (h + 1)) s a
        ≤ 1 + ((H - (h + 1) : ℕ) : ℝ) :=
          add_le_add (r.le_one ⟨h, hh⟩ s a) (kernelApply_le_const P ih s a)
      _ = ((H - h : ℕ) : ℝ) := hrem

lemma Vstar_le_H {S A : Type} [Fintype S] [Fintype A] [Nonempty A] {H : ℕ}
    (P : Kernel S A) (r : Reward S A H) (h : ℕ) (s : S) :
    Vstar P r h s ≤ (H : ℝ) := by
  by_cases hh : h ≤ H
  · calc Vstar P r h s ≤ ((H - h : ℕ) : ℝ) := Vstar_le_rem P r h hh s
      _ ≤ (H : ℝ) := by exact_mod_cast Nat.sub_le H h
  · rw [Vstar_of_ge P r (by omega)]
    exact Nat.cast_nonneg H

lemma Qstar_last_eq {S A : Type} [Fintype S] [Fintype A] [Nonempty A] {H : ℕ}
    (hH : 0 < H) (P : Kernel S A) (r : Reward S A H) (s : S) (a : A) :
    Qstar P r (H - 1) s a = r.val ⟨H - 1, by omega⟩ s a := by
  rw [Qstar_of_lt P r (by omega)]
  have hge : H ≤ H - 1 + 1 := by omega
  have hzero : ∀ s', Vstar P r (H - 1 + 1) s' = 0 := fun s' => Vstar_of_ge P r hge s'
  simp [kernelApply, hzero]

lemma Vstar_last_eq {S A : Type} [Fintype S] [Fintype A] [Nonempty A] {H : ℕ}
    (hH : 0 < H) (P : Kernel S A) (r : Reward S A H) (s : S) :
    Vstar P r (H - 1) s = maxA (fun a : A => r.val ⟨H - 1, by omega⟩ s a) := by
  rw [Vstar_of_lt P r (by omega)]
  congr 1
  ext a
  exact Qstar_last_eq hH P r s a

-- Section 4: Occupancy Measures and General Unrolling Identity

-- Multi-step state transition occupancy starting from state s at stage h after d steps.
def stateOccStep {S A : Type} [Fintype S] [DecidableEq S] {H : ℕ}
    (P : Kernel S A) (π : Policy S A H) (h : ℕ) : ℕ → S → S → ℝ
  | 0, s, s' => if s' = s then 1 else 0
  | d + 1, s, s' =>
    if hh : h < H then
      ∑ u : S, P.prob s (π ⟨h, hh⟩ s) u * stateOccStep P π (h + 1) d u s'
    else 0

lemma stateOccStep_nonneg {S A : Type} [Fintype S] [DecidableEq S] {H : ℕ}
    (P : Kernel S A) (π : Policy S A H) :
    ∀ (d h : ℕ) (s s' : S), 0 ≤ stateOccStep P π h d s s' := by
  intro d
  induction d with
  | zero =>
    intro h s s'
    simp only [stateOccStep]
    split_ifs <;> norm_num
  | succ d ih =>
    intro h s s'
    simp only [stateOccStep]
    split_ifs with hh
    · exact Finset.sum_nonneg fun u _ => mul_nonneg (P.nonneg s _ u) (ih (h + 1) u s')
    · exact le_rfl

lemma sum_stateOccStep_eq_one {S A : Type} [Fintype S] [DecidableEq S] {H : ℕ}
    (P : Kernel S A) (π : Policy S A H) :
    ∀ (d h : ℕ), h + d ≤ H → ∀ s : S, ∑ s' : S, stateOccStep P π h d s s' = 1 := by
  intro d
  induction d with
  | zero =>
    intro h _ s
    simp [stateOccStep]
  | succ d ih =>
    intro h hhd s
    have hh : h < H := by omega
    simp only [stateOccStep, dif_pos hh]
    rw [Finset.sum_comm]
    calc ∑ u : S, ∑ s' : S, P.prob s (π ⟨h, hh⟩ s) u * stateOccStep P π (h + 1) d u s'
        = ∑ u : S, P.prob s (π ⟨h, hh⟩ s) u * ∑ s' : S, stateOccStep P π (h + 1) d u s' := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.mul_sum]
      _ = ∑ u : S, P.prob s (π ⟨h, hh⟩ s) u * 1 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [ih (h + 1) (by omega) u]
      _ = 1 := by simp [P.sum_one]

lemma sum_stateOccStep_succ_mul {S A : Type} [Fintype S] [DecidableEq S] {H : ℕ}
    (P : Kernel S A) (π : Policy S A H) {h d : ℕ} (hh : h < H) (s : S) (φ : S → ℝ) :
    ∑ s' : S, stateOccStep P π h (d + 1) s s' * φ s' =
      kernelApply P (fun u => ∑ s' : S, stateOccStep P π (h + 1) d u s' * φ s') s (π ⟨h, hh⟩ s) := by
  simp only [stateOccStep, dif_pos hh, kernelApply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun s' _ => by ring

-- Chapman-Kolmogorov forward step: pushing expectation from stage h + d to stage h + d + 1.
lemma sum_stateOccStep_kernelApply {S A : Type} [Fintype S] [DecidableEq S] {H : ℕ}
    (P : Kernel S A) (π : Policy S A H) :
    ∀ (d h : ℕ) (hhd : h + d < H) (s : S) (φ : S → ℝ),
      ∑ s' : S, stateOccStep P π h d s s' * kernelApply P φ s' (π ⟨h + d, hhd⟩ s') =
        ∑ s' : S, stateOccStep P π h (d + 1) s s' * φ s' := by
  intro d
  induction d with
  | zero =>
    intro h hhd s φ
    have hh : h < H := by omega
    rw [sum_stateOccStep_succ_mul P π hh]
    simp [stateOccStep, kernelApply]
  | succ d ih =>
    intro h hhd s φ
    have hh : h < H := by omega
    have hhd' : h + 1 + d < H := by omega
    rw [sum_stateOccStep_succ_mul P π hh]
    rw [sum_stateOccStep_succ_mul P π hh]
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 1
    have hidx : (⟨h + (d + 1), hhd⟩ : Fin H) = ⟨h + 1 + d, hhd'⟩ := by
      apply Fin.ext
      dsimp
      omega
    simp_rw [hidx]
    exact ih (h + 1) hhd' u φ

lemma stateOccStep_succ_eq_sum {S A : Type} [Fintype S] [DecidableEq S] {H : ℕ}
    (P : Kernel S A) (π : Policy S A H) {h d : ℕ} (hhd : h + d < H) (s s' : S) :
    stateOccStep P π h (d + 1) s s' =
      ∑ u : S, stateOccStep P π h d s u * P.prob u (π ⟨h + d, hhd⟩ u) s' := by
  have h := sum_stateOccStep_kernelApply P π d h hhd s (fun v => if v = s' then 1 else 0)
  simpa [kernelApply] using h.symm

-- Conditional state-action occupancy d_{h -> t}^π(s', a' | s).
def occCond {S A : Type} [Fintype S] [DecidableEq S] [DecidableEq A] {H : ℕ}
    (P : Kernel S A) (π : Policy S A H) (h t : ℕ) (s s' : S) (a' : A) : ℝ :=
  if ht : h ≤ t ∧ t < H then
    stateOccStep P π h (t - h) s s' * (if π ⟨t, ht.2⟩ s' = a' then 1 else 0)
  else 0

lemma occCond_nonneg {S A : Type} [Fintype S] [DecidableEq S] [DecidableEq A] {H : ℕ}
    (P : Kernel S A) (π : Policy S A H) (h t : ℕ) (s s' : S) (a' : A) :
    0 ≤ occCond P π h t s s' a' := by
  unfold occCond
  split_ifs
  · exact mul_nonneg (stateOccStep_nonneg P π _ _ _ _) (by norm_num)
  · exact mul_nonneg (stateOccStep_nonneg P π _ _ _ _) (by norm_num)
  · exact le_rfl

lemma sum_occCond_mul {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A] {H : ℕ}
    (P : Kernel S A) (π : Policy S A H) {h t : ℕ} (hht : h ≤ t) (htH : t < H)
    (s : S) (φ : S → A → ℝ) :
    ∑ s' : S, ∑ a' : A, occCond P π h t s s' a' * φ s' a' =
      ∑ s' : S, stateOccStep P π h (t - h) s s' * φ s' (π ⟨t, htH⟩ s') := by
  refine Finset.sum_congr rfl fun s' _ => ?_
  have hcond : ∀ a' : A, occCond P π h t s s' a' * φ s' a' =
      if π ⟨t, htH⟩ s' = a' then stateOccStep P π h (t - h) s s' * φ s' a' else 0 := by
    intro a'
    simp only [occCond, dif_pos (And.intro hht htH)]
    split_ifs <;> ring
  simp_rw [hcond]
  rw [Finset.sum_ite_eq Finset.univ (π ⟨t, htH⟩ s')]
  simp

lemma sum_occCond_eq_one {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A] {H : ℕ}
    (P : Kernel S A) (π : Policy S A H) {h t : ℕ} (hht : h ≤ t) (htH : t < H) (s : S) :
    ∑ s' : S, ∑ a' : A, occCond P π h t s s' a' = 1 := by
  have h1 := sum_occCond_mul P π hht htH s (fun _ _ => (1 : ℝ))
  simp only [mul_one] at h1
  rw [h1]
  exact sum_stateOccStep_eq_one P π (t - h) h (by omega) s

-- Stage-t occupancy from start state x1 and (H - 1)-step aggregate occupancy d^π(s', a').
def occAt {S A : Type} [Fintype S] [DecidableEq S] [DecidableEq A] {H : ℕ}
    (P : Kernel S A) (x1 : S) (π : Policy S A H) (t : ℕ) (s' : S) (a' : A) : ℝ :=
  occCond P π 0 t x1 s' a'

def aggOcc {S A : Type} [Fintype S] [DecidableEq S] [DecidableEq A] {H : ℕ}
    (P : Kernel S A) (x1 : S) (π : Policy S A H) (s' : S) (a' : A) : ℝ :=
  ∑ t ∈ Finset.range (H - 1), occAt P x1 π t s' a'

lemma aggOcc_nonneg {S A : Type} [Fintype S] [DecidableEq S] [DecidableEq A] {H : ℕ}
    (P : Kernel S A) (x1 : S) (π : Policy S A H) (s' : S) (a' : A) :
    0 ≤ aggOcc P x1 π s' a' :=
  Finset.sum_nonneg fun t _ => occCond_nonneg P π 0 t x1 s' a'

lemma sum_aggOcc_eq {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A] {H : ℕ}
    (P : Kernel S A) (x1 : S) (π : Policy S A H) :
    ∑ s' : S, ∑ a' : A, aggOcc P x1 π s' a' = ((H - 1 : ℕ) : ℝ) := by
  unfold aggOcc
  have h1 : ∀ s' : S, ∑ a' : A, ∑ t ∈ Finset.range (H - 1), occAt P x1 π t s' a' =
      ∑ t ∈ Finset.range (H - 1), ∑ a' : A, occAt P x1 π t s' a' :=
    fun s' => Finset.sum_comm
  simp_rw [h1]
  rw [Finset.sum_comm]
  calc ∑ t ∈ Finset.range (H - 1), ∑ s' : S, ∑ a' : A, occAt P x1 π t s' a'
      = ∑ t ∈ Finset.range (H - 1), (1 : ℝ) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        have htH : t < H := by
          have := Finset.mem_range.mp ht; omega
        exact sum_occCond_eq_one P π (Nat.zero_le t) htH x1
    _ = ((H - 1 : ℕ) : ℝ) := by simp

lemma aggOcc_le_Hpred {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A] {H : ℕ}
    (P : Kernel S A) (x1 : S) (π : Policy S A H) (s' : S) (a' : A) :
    aggOcc P x1 π s' a' ≤ ((H - 1 : ℕ) : ℝ) := by
  rw [← sum_aggOcc_eq P x1 π]
  have h1 : aggOcc P x1 π s' a' ≤ ∑ a'' : A, aggOcc P x1 π s' a'' :=
    Finset.single_le_sum (fun a'' _ => aggOcc_nonneg P x1 π s' a'') (Finset.mem_univ a')
  have h2 : ∑ a'' : A, aggOcc P x1 π s' a'' ≤ ∑ s'' : S, ∑ a'' : A, aggOcc P x1 π s'' a'' :=
    Finset.single_le_sum (fun s'' _ => Finset.sum_nonneg fun a'' _ => aggOcc_nonneg P x1 π s'' a'')
      (Finset.mem_univ s')
  exact h1.trans h2

-- General multiplicative unrolling inequality along a policy π from stage h to horizon L ≤ H.
lemma unroll_policy_le {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A] {H : ℕ}
    (P : Kernel S A) (π : Policy S A H) (L : ℕ) (hLH : L ≤ H)
    (c : ℝ) (hc : 0 ≤ c) (V : ℕ → S → ℝ) (g : ℕ → S → A → ℝ)
    (hzero : ∀ s : S, V L s = 0)
    (hstep : ∀ h, (hh : h < L) → ∀ s : S,
      V h s ≤ g h s (π ⟨h, lt_of_lt_of_le hh hLH⟩ s) +
        c * kernelApply P (V (h + 1)) s (π ⟨h, lt_of_lt_of_le hh hLH⟩ s)) :
    ∀ h ≤ L, ∀ s : S,
      V h s ≤ ∑ t ∈ Finset.Ico h L,
        c ^ (t - h) * ∑ s' : S, ∑ a' : A, occCond P π h t s s' a' * g t s' a' := by
  refine nat_backward_induction L _ ?_ ?_
  · intro s
    rw [hzero s]
    simp
  · intro h hhL ih s
    have hhH : h < H := lt_of_lt_of_le hhL hLH
    have hsplit : Finset.Ico h L = insert h (Finset.Ico (h + 1) L) := by
      ext t
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnotmem : h ∉ Finset.Ico (h + 1) L := by simp
    rw [hsplit, Finset.sum_insert hnotmem]
    have hterm0 : c ^ (h - h) * ∑ s' : S, ∑ a' : A, occCond P π h h s s' a' * g h s' a' =
        g h s (π ⟨h, hhH⟩ s) := by
      rw [sum_occCond_mul P π le_rfl hhH s (g h)]
      simp [stateOccStep]
    rw [hterm0]
    have hker : kernelApply P (V (h + 1)) s (π ⟨h, hhH⟩ s) ≤
        kernelApply P (fun u => ∑ t ∈ Finset.Ico (h + 1) L,
          c ^ (t - (h + 1)) * ∑ s' : S, ∑ a' : A, occCond P π (h + 1) t u s' a' * g t s' a')
          s (π ⟨h, hhH⟩ s) :=
      kernelApply_mono P ih s _
    have htail : c * kernelApply P (fun u => ∑ t ∈ Finset.Ico (h + 1) L,
          c ^ (t - (h + 1)) * ∑ s' : S, ∑ a' : A, occCond P π (h + 1) t u s' a' * g t s' a')
          s (π ⟨h, hhH⟩ s) =
        ∑ t ∈ Finset.Ico (h + 1) L,
          c ^ (t - h) * ∑ s' : S, ∑ a' : A, occCond P π h t s s' a' * g t s' a' := by
      unfold kernelApply
      calc c * ∑ u : S, P.prob s (π ⟨h, hhH⟩ s) u *
            ∑ t ∈ Finset.Ico (h + 1) L,
              c ^ (t - (h + 1)) * ∑ s' : S, ∑ a' : A, occCond P π (h + 1) t u s' a' * g t s' a'
          = ∑ u : S, ∑ t ∈ Finset.Ico (h + 1) L,
              c * (P.prob s (π ⟨h, hhH⟩ s) u *
                (c ^ (t - (h + 1)) * ∑ s' : S, ∑ a' : A, occCond P π (h + 1) t u s' a' * g t s' a')) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
        _ = ∑ t ∈ Finset.Ico (h + 1) L, ∑ u : S,
              c * (P.prob s (π ⟨h, hhH⟩ s) u *
                (c ^ (t - (h + 1)) * ∑ s' : S, ∑ a' : A, occCond P π (h + 1) t u s' a' * g t s' a')) :=
            Finset.sum_comm
        _ = ∑ t ∈ Finset.Ico (h + 1) L,
              c ^ (t - h) * ∑ s' : S, ∑ a' : A, occCond P π h t s s' a' * g t s' a' := by
            refine Finset.sum_congr rfl fun t ht => ?_
            have ht1 : h + 1 ≤ t := (Finset.mem_Ico.mp ht).1
            have htL : t < L := (Finset.mem_Ico.mp ht).2
            have htH : t < H := lt_of_lt_of_le htL hLH
            have hsub : t - h = (t - (h + 1)) + 1 := by omega
            have hpow : c ^ (t - h) = c * c ^ (t - (h + 1)) := by
              rw [hsub, pow_succ']
            rw [hpow, sum_occCond_mul P π (by omega) htH s (g t)]
            rw [hsub, sum_stateOccStep_succ_mul P π hhH]
            simp_rw [sum_occCond_mul P π ht1 htH _ (g t)]
            unfold kernelApply
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => by ring
    calc V h s
        ≤ g h s (π ⟨h, hhH⟩ s) + c * kernelApply P (V (h + 1)) s (π ⟨h, hhH⟩ s) :=
          hstep h hhL s
      _ ≤ g h s (π ⟨h, hhH⟩ s) + c * kernelApply P (fun u => ∑ t ∈ Finset.Ico (h + 1) L,
            c ^ (t - (h + 1)) * ∑ s' : S, ∑ a' : A, occCond P π (h + 1) t u s' a' * g t s' a')
            s (π ⟨h, hhH⟩ s) :=
          add_le_add_left (mul_le_mul_of_nonneg_left hker hc) _
      _ = g h s (π ⟨h, hhH⟩ s) + ∑ t ∈ Finset.Ico (h + 1) L,
            c ^ (t - h) * ∑ s' : S, ∑ a' : A, occCond P π h t s s' a' * g t s' a' := by
          rw [htail]

-- Exact unrolling equality for standard Bellman policy evaluation (c = 1).
lemma unroll_policy_eq {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A] {H : ℕ}
    (P : Kernel S A) (π : Policy S A H) (L : ℕ) (hLH : L ≤ H)
    (V : ℕ → S → ℝ) (g : ℕ → S → A → ℝ)
    (hzero : ∀ s : S, V L s = 0)
    (hstep : ∀ h, (hh : h < L) → ∀ s : S,
      V h s = g h s (π ⟨h, lt_of_lt_of_le hh hLH⟩ s) +
        kernelApply P (V (h + 1)) s (π ⟨h, lt_of_lt_of_le hh hLH⟩ s)) :
    ∀ h ≤ L, ∀ s : S,
      V h s = ∑ t ∈ Finset.Ico h L,
        ∑ s' : S, ∑ a' : A, occCond P π h t s s' a' * g t s' a' := by
  intro h hhL s
  have hle := unroll_policy_le P π L hLH 1 zero_le_one V g hzero
    (fun h' hh' s' => by rw [one_mul]; exact (hstep h' hh' s').le) h hhL s
  have hge := unroll_policy_le P π L hLH 1 zero_le_one (fun h' s' => -V h' s')
    (fun t s' a' => -g t s' a')
    (fun s' => by simp [hzero s'])
    (fun h' hh' s' => by
      dsimp only
      have hneg : kernelApply P (fun u => -V (h' + 1) u) s' (π ⟨h', lt_of_lt_of_le hh' hLH⟩ s') =
          -kernelApply P (V (h' + 1)) s' (π ⟨h', lt_of_lt_of_le hh' hLH⟩ s') := by
        simp [kernelApply]
      rw [one_mul, hneg, hstep h' hh' s']; linarith)
    h hhL s
  simp only [one_pow, one_mul, mul_neg, Finset.sum_neg_distrib] at hle hge
  linarith

-- Section 5: Episode Probability Law and Trajectory-Expectation Equivalence

def epReturn {S A : Type} {H : ℕ} (r : Reward S A H) (e : Episode S A H) : ℝ :=
  ∑ h : Fin H, r.val h (e.states h) (e.actions h)

def epVisits {S A : Type} [DecidableEq S] [DecidableEq A] {H : ℕ}
    (s : S) (a : A) (e : Episode S A H) : ℕ :=
  ∑ h : Fin (H - 1),
    if e.states ⟨h.1, by omega⟩ = s ∧ e.actions ⟨h.1, by omega⟩ = a then 1 else 0

def epTrans {S A : Type} [DecidableEq S] [DecidableEq A] {H : ℕ}
    (s : S) (a : A) (s' : S) (e : Episode S A H) : ℕ :=
  ∑ h : Fin (H - 1),
    if e.states ⟨h.1, by omega⟩ = s ∧ e.actions ⟨h.1, by omega⟩ = a ∧
       e.states ⟨h.1 + 1, by omega⟩ = s' then 1 else 0

def epProb {S A : Type} [Fintype S] [DecidableEq S] [DecidableEq A] {H : ℕ}
    (hH : 0 < H) (P : Kernel S A) (x1 : S) (π : Policy S A H) (e : Episode S A H) : ℝ :=
  if e.states ⟨0, hH⟩ = x1 ∧ ∀ h : Fin H, e.actions h = π h (e.states h) then
    ∏ h : Fin (H - 1),
      P.prob (e.states ⟨h.1, by omega⟩) (e.actions ⟨h.1, by omega⟩) (e.states ⟨h.1 + 1, by omega⟩)
  else 0

lemma epProb_nonneg {S A : Type} [Fintype S] [DecidableEq S] [DecidableEq A] {H : ℕ}
    (hH : 0 < H) (P : Kernel S A) (x1 : S) (π : Policy S A H) (e : Episode S A H) :
    0 ≤ epProb hH P x1 π e := by
  unfold epProb
  split_ifs
  · exact Finset.prod_nonneg fun h _ => P.nonneg _ _ _
  · exact le_rfl

-- Prefix state-chain probability on Fin (m + 1) -> S for m < H.
def stateChainProb {S A : Type} [Fintype S] [DecidableEq S] {H : ℕ}
    (P : Kernel S A) (x1 : S) (π : Policy S A H) (m : ℕ) (hm : m < H)
    (st : Fin (m + 1) → S) : ℝ :=
  if st ⟨0, Nat.zero_lt_succ m⟩ = x1 then
    ∏ h : Fin m, P.prob (st ⟨h.1, by omega⟩) (π ⟨h.1, by omega⟩ (st ⟨h.1, by omega⟩))
      (st ⟨h.1 + 1, by omega⟩)
  else 0

lemma sum_epProb_eq_sum_stateChainProb {S A : Type} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] {H : ℕ}
    (hH : 0 < H) (P : Kernel S A) (x1 : S) (π : Policy S A H) (f : (Fin H → S) → ℝ) :
    ∑ e : Episode S A H, epProb hH P x1 π e * f e.states =
      ∑ st : Fin (H - 1 + 1) → S,
        stateChainProb P x1 π (H - 1) (by omega) st *
          f (fun h => st ⟨h.1, by omega⟩) := by
  have heqH : H - 1 + 1 = H := by omega
  let eEquiv : Episode S A H ≃ (Fin H → S) × (Fin H → A) :=
    { toFun := fun e => (e.states, e.actions)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp eEquiv.symm]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ st : Fin H → S,
      ∑ act : Fin H → A, epProb hH P x1 π ⟨st, act⟩ * f st =
        (if st ⟨0, hH⟩ = x1 then
          ∏ h : Fin (H - 1), P.prob (st ⟨h.1, by omega⟩)
            (π ⟨h.1, by omega⟩ (st ⟨h.1, by omega⟩)) (st ⟨h.1 + 1, by omega⟩)
        else 0) * f st := by
    intro st
    let targetAct : Fin H → A := fun h => π h (st h)
    have hterm : ∀ act : Fin H → A,
        epProb hH P x1 π ⟨st, act⟩ * f st =
          if act = targetAct then
            (if st ⟨0, hH⟩ = x1 then
              ∏ h : Fin (H - 1), P.prob (st ⟨h.1, by omega⟩)
                (π ⟨h.1, by omega⟩ (st ⟨h.1, by omega⟩)) (st ⟨h.1 + 1, by omega⟩)
            else 0) * f st
          else 0 := by
      intro act
      by_cases hact : act = targetAct
      · subst hact
        simp only [epProb, targetAct, ↓reduceIte]
        by_cases hx : st ⟨0, hH⟩ = x1
        · simp [hx]
        · simp [hx]
      · have hnot : ¬ (∀ h : Fin H, act h = π h (st h)) := by
          intro hall; apply hact; ext h; exact hall h
        simp [epProb, hact, hnot]
    simp_rw [hterm]
    simp
  simp_rw [eEquiv, Equiv.coe_fn_symm_mk, hinner]
  let finEquiv : (Fin (H - 1 + 1) → S) ≃ (Fin H → S) :=
    Equiv.arrowCongr (finCongr heqH) (Equiv.refl S)
  rw [← Equiv.sum_comp finEquiv]
  refine Finset.sum_congr rfl fun st _ => ?_
  have hcast : ∀ (i : ℕ) (h1 : i < H) (h2 : i < H - 1 + 1),
      finEquiv st ⟨i, h1⟩ = st ⟨i, h2⟩ := by
    intro i h1 h2
    simp [finEquiv, Equiv.arrowCongr, finCongr]
  simp only [stateChainProb]
  have h0 : finEquiv st ⟨0, hH⟩ = st ⟨0, Nat.zero_lt_succ (H - 1)⟩ := hcast 0 hH _
  rw [h0]
  have hf : f (finEquiv st) = f (fun h => st ⟨h.1, by omega⟩) := by
    have heq : finEquiv st = fun h => st ⟨h.1, by omega⟩ := funext fun h => hcast h.1 h.2 _
    rw [heq]
  rw [hf]
  by_cases hx : st ⟨0, Nat.zero_lt_succ (H - 1)⟩ = x1
  · simp only [hx, ↓reduceIte]
    congr 1
  · simp only [hx, ↓reduceIte, zero_mul]

-- Non-dependent snoc on functions Fin m -> α.
def snocFun {α : Type} {m : ℕ} (f : Fin m → α) (x : α) : Fin (m + 1) → α :=
  fun i => if hi : i.1 < m then f ⟨i.1, hi⟩ else x

lemma snocFun_mk_lt {α : Type} {m : ℕ} (f : Fin m → α) (x : α) {i : ℕ} (hi : i < m) :
    snocFun f x ⟨i, by omega⟩ = f ⟨i, hi⟩ := by
  simp [snocFun, hi]

lemma snocFun_mk_eq {α : Type} {m : ℕ} (f : Fin m → α) (x : α) :
    snocFun f x ⟨m, Nat.lt_succ_self m⟩ = x := by
  simp [snocFun]

lemma snocFun_castSucc {α : Type} {m : ℕ} (f : Fin m → α) (x : α) (i : Fin m) :
    snocFun f x (Fin.castSucc i) = f i := by
  simp [snocFun, i.2]

lemma snocFun_last {α : Type} {m : ℕ} (f : Fin m → α) (x : α) :
    snocFun f x (Fin.last m) = x := by
  simp [snocFun]

lemma init_snocFun {α : Type} {m : ℕ} (f : Fin m → α) (x : α) :
    Fin.init (snocFun f x) = f := by
  ext i
  exact snocFun_castSucc f x i

lemma snocFun_init_self {α : Type} {m : ℕ} (g : Fin (m + 1) → α) :
    snocFun (Fin.init g) (g (Fin.last m)) = g := by
  ext i
  by_cases hi : i.1 < m
  · simp [snocFun, hi, Fin.init]
  · have hlast : i = Fin.last m := by
      apply Fin.ext
      dsimp [Fin.last]
      omega
    subst hlast
    simp [snocFun]

-- Peeling the last state of a state chain preserves expectations of prefix functions.
lemma sum_stateChainProb_succ_prefix {S A : Type} [Fintype S] [DecidableEq S] {H : ℕ}
    (P : Kernel S A) (x1 : S) (π : Policy S A H) {m : ℕ} (hm : m + 1 < H)
    (g : (Fin (m + 1) → S) → ℝ) :
    ∑ st : Fin (m + 2) → S,
        stateChainProb P x1 π (m + 1) hm st * g (Fin.init st) =
      ∑ st0 : Fin (m + 1) → S,
        stateChainProb P x1 π m (by omega) st0 * g st0 := by
  let snocEquiv : ((Fin (m + 1) → S) × S) ≃ (Fin (m + 2) → S) :=
    { toFun := fun p => snocFun p.1 p.2
      invFun := fun st => (Fin.init st, st (Fin.last (m + 1)))
      left_inv := fun p => by
        cases p with
        | mk f x =>
          ext
          · exact congrFun (init_snocFun f x) _
          · exact snocFun_last f x
      right_inv := fun st => snocFun_init_self st }
  rw [← Equiv.sum_comp snocEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun st0 _ => ?_
  have hsnoc : ∀ sLast : S,
      stateChainProb P x1 π (m + 1) hm (snocFun st0 sLast) =
        stateChainProb P x1 π m (by omega) st0 *
          P.prob (st0 ⟨m, Nat.lt_succ_self m⟩) (π ⟨m, by omega⟩ (st0 ⟨m, Nat.lt_succ_self m⟩))
            sLast := by
    intro sLast
    unfold stateChainProb
    rw [snocFun_mk_lt st0 sLast (Nat.zero_lt_succ m)]
    split_ifs with hx
    · rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun h _ => ?_
        have h1 : snocFun st0 sLast ⟨(Fin.castSucc h).1, by change h.1 < m + 2; omega⟩ = st0 ⟨h.1, by omega⟩ :=
          snocFun_mk_lt st0 sLast (by change h.1 < m + 1; omega)
        have h2 : snocFun st0 sLast ⟨(Fin.castSucc h).1 + 1, by change h.1 + 1 < m + 2; omega⟩ = st0 ⟨h.1 + 1, by omega⟩ :=
          snocFun_mk_lt st0 sLast (by change h.1 + 1 < m + 1; omega)
        rw [h1, h2]
        rfl
      · have h1 : snocFun st0 sLast ⟨(Fin.last m).1, by omega⟩ = st0 ⟨m, Nat.lt_succ_self m⟩ :=
          snocFun_mk_lt st0 sLast (Nat.lt_succ_self m)
        have h2 : snocFun st0 sLast ⟨(Fin.last m).1 + 1, by omega⟩ = sLast :=
          snocFun_mk_eq st0 sLast
        rw [h1, h2]
        rfl
    · ring
  have hinit : ∀ sLast : S, Fin.init (snocFun st0 sLast) = st0 := fun sLast => init_snocFun st0 sLast
  simp_rw [snocEquiv, Equiv.coe_fn_mk, hinit, hsnoc]
  calc ∑ sLast : S,
        stateChainProb P x1 π m (by omega) st0 *
          P.prob (st0 ⟨m, Nat.lt_succ_self m⟩) (π ⟨m, by omega⟩ (st0 ⟨m, Nat.lt_succ_self m⟩)) sLast *
          g st0
      = stateChainProb P x1 π m (by omega) st0 * g st0 *
          ∑ sLast : S, P.prob (st0 ⟨m, Nat.lt_succ_self m⟩)
            (π ⟨m, by omega⟩ (st0 ⟨m, Nat.lt_succ_self m⟩)) sLast := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun sLast _ => by ring
    _ = stateChainProb P x1 π m (by omega) st0 * g st0 := by
        rw [P.sum_one, mul_one]

lemma sum_stateChainProb_eq_one {S A : Type} [Fintype S] [DecidableEq S] {H : ℕ}
    (P : Kernel S A) (x1 : S) (π : Policy S A H) :
    ∀ (m : ℕ) (hm : m < H), ∑ st : Fin (m + 1) → S, stateChainProb P x1 π m hm st = 1 := by
  intro m
  induction m with
  | zero =>
    intro hm
    let e0 : S ≃ (Fin 1 → S) :=
      { toFun := fun s _ => s
        invFun := fun st => st ⟨0, Nat.zero_lt_one⟩
        left_inv := fun _ => rfl
        right_inv := fun st => by ext i; fin_cases i; rfl }
    rw [← Equiv.sum_comp e0]
    simp [stateChainProb, e0]
  | succ m ih =>
    intro hm
    have h := sum_stateChainProb_succ_prefix P x1 π hm (fun _ => (1 : ℝ))
    simpa [ih (by omega)] using h

lemma sum_epProb_eq_one {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A] {H : ℕ}
    (hH : 0 < H) (P : Kernel S A) (x1 : S) (π : Policy S A H) :
    ∑ e : Episode S A H, epProb hH P x1 π e = 1 := by
  have h := sum_epProb_eq_sum_stateChainProb hH P x1 π (fun _ => (1 : ℝ))
  simp only [mul_one] at h
  rw [h]
  exact sum_stateChainProb_eq_one P x1 π (H - 1) (by omega)

-- Marginal distribution of stage-d state under stateChainProb equals stateOccStep.
lemma sum_stateChainProb_last {S A : Type} [Fintype S] [DecidableEq S] {H : ℕ}
    (P : Kernel S A) (x1 : S) (π : Policy S A H) :
    ∀ (d : ℕ) (hd : d < H) (φ : S → ℝ),
      ∑ st : Fin (d + 1) → S, stateChainProb P x1 π d hd st * φ (st (Fin.last d)) =
        ∑ s' : S, stateOccStep P π 0 d x1 s' * φ s' := by
  intro d
  induction d with
  | zero =>
    intro hd φ
    let e0 : S ≃ (Fin 1 → S) :=
      { toFun := fun s _ => s
        invFun := fun st => st ⟨0, Nat.zero_lt_one⟩
        left_inv := fun _ => rfl
        right_inv := fun st => by ext i; fin_cases i; rfl }
    rw [← Equiv.sum_comp e0]
    simp [stateChainProb, stateOccStep, e0]
  | succ d ih =>
    intro hd φ
    let snocEquiv : ((Fin (d + 1) → S) × S) ≃ (Fin (d + 2) → S) :=
      { toFun := fun p => snocFun p.1 p.2
        invFun := fun st => (Fin.init st, st (Fin.last (d + 1)))
        left_inv := fun p => by
          cases p with
          | mk f x =>
            ext
            · exact congrFun (init_snocFun f x) _
            · exact snocFun_last f x
        right_inv := fun st => snocFun_init_self st }
    rw [← Equiv.sum_comp snocEquiv, Fintype.sum_prod_type]
    have hsnoc : ∀ (st0 : Fin (d + 1) → S) (sLast : S),
        stateChainProb P x1 π (d + 1) hd (snocFun st0 sLast) =
          stateChainProb P x1 π d (by omega) st0 *
            P.prob (st0 (Fin.last d)) (π ⟨d, by omega⟩ (st0 (Fin.last d))) sLast := by
      intro st0 sLast
      unfold stateChainProb
      rw [snocFun_mk_lt st0 sLast (Nat.zero_lt_succ d)]
      split_ifs with hx
      · rw [Fin.prod_univ_castSucc]
        congr 1
        · refine Finset.prod_congr rfl fun h _ => ?_
          have h1 : snocFun st0 sLast ⟨(Fin.castSucc h).1, by change h.1 < d + 2; omega⟩ = st0 ⟨h.1, by omega⟩ :=
            snocFun_mk_lt st0 sLast (by change h.1 < d + 1; omega)
          have h2 : snocFun st0 sLast ⟨(Fin.castSucc h).1 + 1, by change h.1 + 1 < d + 2; omega⟩ = st0 ⟨h.1 + 1, by omega⟩ :=
            snocFun_mk_lt st0 sLast (by change h.1 + 1 < d + 1; omega)
          rw [h1, h2]
          rfl
        · have h1 : snocFun st0 sLast ⟨(Fin.last d).1, by omega⟩ = st0 (Fin.last d) :=
            snocFun_mk_lt st0 sLast (Nat.lt_succ_self d)
          have h2 : snocFun st0 sLast ⟨(Fin.last d).1 + 1, by omega⟩ = sLast :=
            snocFun_mk_eq st0 sLast
          rw [h1, h2]
          rfl
      · ring
    have hstep1 : ∑ st0 : Fin (d + 1) → S, ∑ sLast : S,
        stateChainProb P x1 π (d + 1) hd (snocEquiv (st0, sLast)) *
          φ (snocEquiv (st0, sLast) (Fin.last (d + 1))) =
        ∑ st0 : Fin (d + 1) → S,
          stateChainProb P x1 π d (by omega) st0 *
            kernelApply P φ (st0 (Fin.last d)) (π ⟨d, by omega⟩ (st0 (Fin.last d))) := by
      refine Finset.sum_congr rfl fun st0 _ => ?_
      change ∑ sLast : S, stateChainProb P x1 π (d + 1) hd (snocFun st0 sLast) *
          φ (snocFun st0 sLast (Fin.last (d + 1))) = _
      simp_rw [snocFun_last, hsnoc]
      rw [kernelApply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun sLast _ => by ring
    rw [hstep1]
    calc ∑ st0 : Fin (d + 1) → S,
            stateChainProb P x1 π d (by omega) st0 *
              kernelApply P φ (st0 (Fin.last d)) (π ⟨d, by omega⟩ (st0 (Fin.last d)))
        = ∑ s' : S, stateOccStep P π 0 d x1 s' * kernelApply P φ s' (π ⟨d, by omega⟩ s') :=
          ih (by omega) (fun u => kernelApply P φ u (π ⟨d, by omega⟩ u))
      _ = ∑ s' : S, stateOccStep P π 0 (d + 1) x1 s' * φ s' := by
          have hck := sum_stateOccStep_kernelApply P π d 0 (by omega) x1 φ
          simpa using hck

lemma sum_stateChainProb_coord {S A : Type} [Fintype S] [DecidableEq S] {H : ℕ}
    (P : Kernel S A) (x1 : S) (π : Policy S A H) :
    ∀ (m d : ℕ) (hdm : d ≤ m) (hm : m < H) (φ : S → ℝ),
      ∑ st : Fin (m + 1) → S, stateChainProb P x1 π m hm st * φ (st ⟨d, by omega⟩) =
        ∑ s' : S, stateOccStep P π 0 d x1 s' * φ s' := by
  intro m
  induction m with
  | zero =>
    intro d hdm hm φ
    have hd0 : d = 0 := by omega
    subst hd0
    exact sum_stateChainProb_last P x1 π 0 hm φ
  | succ m ih =>
    intro d hdm hm φ
    by_cases heq : d = m + 1
    · subst heq
      exact sum_stateChainProb_last P x1 π (m + 1) hm φ
    · have hdm' : d ≤ m := by omega
      have hpeel := sum_stateChainProb_succ_prefix P x1 π hm
        (fun st0 : Fin (m + 1) → S => φ (st0 ⟨d, by omega⟩))
      have hlhs : ∀ st : Fin (m + 2) → S,
          φ (Fin.init st ⟨d, by omega⟩) = φ (st ⟨d, by omega⟩) := by
        intro st; rfl
      simp_rw [hlhs] at hpeel
      rw [hpeel]
      exact ih d hdm' (by omega) φ

lemma sum_epProb_stage_eval {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    {H : ℕ} (hH : 0 < H) (P : Kernel S A) (x1 : S) (π : Policy S A H)
    (t : Fin H) (φ : S → A → ℝ) :
    ∑ e : Episode S A H, epProb hH P x1 π e * φ (e.states t) (e.actions t) =
      ∑ s' : S, ∑ a' : A, occAt P x1 π t.1 s' a' * φ s' a' := by
  have hact : ∀ e : Episode S A H,
      epProb hH P x1 π e * φ (e.states t) (e.actions t) =
        epProb hH P x1 π e * φ (e.states t) (π t (e.states t)) := by
    intro e
    unfold epProb
    split_ifs with h
    · rw [h.2 t]
    · simp
  simp_rw [hact]
  rw [sum_epProb_eq_sum_stateChainProb hH P x1 π (fun st => φ (st t) (π t (st t)))]
  rw [sum_stateChainProb_coord P x1 π (H - 1) t.1 (by omega) (by omega) (fun s' => φ s' (π t s'))]
  have hocc := sum_occCond_mul P π (Nat.zero_le t.1) t.2 x1 φ
  simpa [occAt] using hocc.symm

-- Trajectory-expectation equivalence: V_1^π(x_1) equals expected H-step return under epProb.
theorem Vpolicy_eq_epReturn_expectation {S A : Type} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] {H : ℕ}
    (hH : 0 < H) (P : Kernel S A) (r : Reward S A H) (x1 : S) (π : Policy S A H) :
    Vpolicy P r π 0 x1 = ∑ e : Episode S A H, epProb hH P x1 π e * epReturn r e := by
  have hunroll := unroll_policy_eq P π H le_rfl (Vpolicy P r π)
    (fun t s a => if ht : t < H then r.val ⟨t, ht⟩ s a else 0)
    (fun s => Vpolicy_of_ge P r π le_rfl s)
    (fun h hh s => by simp [hh, Vpolicy_of_lt P r π hh])
    0 (Nat.zero_le H) x1
  rw [hunroll]
  have hico : Finset.Ico 0 H = Finset.range H := congrFun Nat.Ico_zero_eq_range H
  rw [hico, ← Fin.sum_univ_eq_sum_range]
  calc ∑ t : Fin H, ∑ s' : S, ∑ a' : A,
          occCond P π 0 t.1 x1 s' a' * (if ht : t.1 < H then r.val ⟨t.1, ht⟩ s' a' else 0)
      = ∑ t : Fin H, ∑ e : Episode S A H,
          epProb hH P x1 π e * r.val t (e.states t) (e.actions t) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [sum_epProb_stage_eval hH P x1 π t (fun s a => r.val t s a)]
        refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun a' _ => ?_
        rw [dif_pos t.2]
        rfl
    _ = ∑ e : Episode S A H, ∑ t : Fin H,
          epProb hH P x1 π e * r.val t (e.states t) (e.actions t) := Finset.sum_comm
    _ = ∑ e : Episode S A H, epProb hH P x1 π e * epReturn r e := by
        refine Finset.sum_congr rfl fun e _ => ?_
        unfold epReturn
        rw [Finset.mul_sum]

-- Expected episode visits to (s, a) over stages 0 .. H-2 equals aggOcc P x1 π s a.
lemma epVisits_expectation_eq_aggOcc {S A : Type} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] {H : ℕ}
    (hH : 0 < H) (P : Kernel S A) (x1 : S) (π : Policy S A H) (s : S) (a : A) :
    ∑ e : Episode S A H, epProb hH P x1 π e * (epVisits s a e : ℝ) = aggOcc P x1 π s a := by
  unfold epVisits
  have hcast : ∀ e : Episode S A H,
      ((∑ h : Fin (H - 1),
        if e.states ⟨h.1, by omega⟩ = s ∧ e.actions ⟨h.1, by omega⟩ = a then 1 else 0 : ℕ) : ℝ) =
      ∑ h : Fin (H - 1),
        if e.states ⟨h.1, by omega⟩ = s ∧ e.actions ⟨h.1, by omega⟩ = a then (1 : ℝ) else 0 := by
    intro e
    push_cast
    refine Finset.sum_congr rfl fun h _ => ?_
    split_ifs <;> simp
  simp_rw [hcast, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hstage : ∀ h : Fin (H - 1),
      ∑ e : Episode S A H, epProb hH P x1 π e *
        (if e.states ⟨h.1, by omega⟩ = s ∧ e.actions ⟨h.1, by omega⟩ = a then (1 : ℝ) else 0) =
      occAt P x1 π h.1 s a := by
    intro h
    have hev := sum_epProb_stage_eval hH P x1 π ⟨h.1, by omega⟩
      (fun s' a' => if s' = s ∧ a' = a then (1 : ℝ) else 0)
    rw [hev]
    have hsimp : ∀ s' : S, ∑ a' : A, occAt P x1 π h.1 s' a' *
        (if s' = s ∧ a' = a then (1 : ℝ) else 0) =
        if s' = s then occAt P x1 π h.1 s a else 0 := by
      intro s'
      by_cases hs : s' = s
      · subst hs
        have h2 : ∀ a' : A, occAt P x1 π h.1 s' a' *
            (if s' = s' ∧ a' = a then (1 : ℝ) else 0) =
            if a' = a then occAt P x1 π h.1 s' a else 0 := by
          intro a'; split_ifs with h1 h2 <;> simp_all
        rw [Finset.sum_congr rfl (fun a' _ => h2 a')]
        rw [if_pos rfl, Finset.sum_ite_eq' Finset.univ a]
        simp only [Finset.mem_univ, ↓reduceIte]
      · rw [if_neg hs]
        simp only [hs, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    simp_rw [hsimp]
    rw [Finset.sum_ite_eq' Finset.univ s]
    simp only [Finset.mem_univ, ↓reduceIte]
  simp_rw [hstage]
  unfold aggOcc
  exact Fin.sum_univ_eq_sum_range (fun t => occAt P x1 π t s a) (H - 1)

-- Section 6: Algorithm 1 Constants, Empirical Counts, Phase 1, and Phase 2

def constC : ℝ := 1000000
def constB : ℕ := 3

def Lambda {S A : Type} [Fintype S] [Fintype A] (p : ValidParams S A) : ℝ :=
  Real.log (Real.exp 1 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (p.H : ℝ) /
    (p.ρ * p.ε * p.δ))

def budgetK {S A : Type} [Fintype S] [Fintype A] (p : ValidParams S A) : ℕ :=
  Nat.ceil (constC * ((p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) /
    (p.ρ * p.ε)) * (Lambda p) ^ constB)

def ellVal {S A : Type} [Fintype S] [Fintype A] (p : ValidParams S A) : ℝ :=
  Real.log (16 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) * (p.H : ℝ) ^ 2 *
    (budgetK p : ℝ) / p.δ)

def N0Val {S A : Type} [Fintype S] [Fintype A] (p : ValidParams S A) : ℝ :=
  8 * (p.H : ℝ) * (Fintype.card S : ℝ) * ellVal p

def NthrVal {S A : Type} [Fintype S] [Fintype A] (p : ValidParams S A) : ℝ :=
  32 * (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * ellVal p *
    (1 + Real.log ((budgetK p : ℝ) + 1))

def VmaxVal {S A : Type} [Fintype S] [Fintype A] (p : ValidParams S A) : ℝ :=
  ((p.H - 1 : ℕ) : ℝ) / NthrVal p

-- Basic positivity of Algorithm 1 constants.
lemma Lambda_gt_one {S A : Type} [Fintype S] [Fintype A] (p : ValidParams S A) :
    1 < Lambda p := by
  have hS : (5 : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast p.hS
  have hA : (2 : ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast p.hA
  have hH : (3 : ℝ) ≤ (p.H : ℝ) := by exact_mod_cast p.three_le_H
  have hρ1 : p.ρ ≤ 1 := by
    have hHS : (1 : ℝ) ≤ (p.H : ℝ) * (Fintype.card S : ℝ) := by nlinarith
    calc p.ρ ≤ 1 / ((p.H : ℝ) * (Fintype.card S : ℝ)) := p.hρ_le
      _ ≤ 1 := div_le_one_of_le₀ hHS (by positivity)
  have hε1 : p.ε < 1 := lt_of_lt_of_le p.hε_lt hρ1
  have hδ1 : p.δ ≤ 1 := by linarith [p.hδ_le]
  have hρ_pos := p.hρ_pos
  have hε_pos := p.hε_pos
  have hδ_pos := p.hδ_pos
  have hden_pos : 0 < p.ρ * p.ε * p.δ := by positivity
  have hden : p.ρ * p.ε * p.δ < 1 := by
    have h1 : p.ρ * p.ε < 1 := by nlinarith
    nlinarith
  have hSAH : (1 : ℝ) < (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (p.H : ℝ) := by
    have h1 : (10 : ℝ) ≤ (Fintype.card S : ℝ) * (Fintype.card A : ℝ) := by nlinarith
    nlinarith
  have hnum : Real.exp 1 < Real.exp 1 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (p.H : ℝ) := by
    have hexp := Real.exp_pos 1
    have hrew : Real.exp 1 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (p.H : ℝ) =
        Real.exp 1 * ((Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (p.H : ℝ)) := by ring
    rw [hrew]
    nlinarith
  have hfrac : Real.exp 1 <
      Real.exp 1 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (p.H : ℝ) / (p.ρ * p.ε * p.δ) := by
    rw [lt_div_iff₀ hden_pos]
    have hexp := Real.exp_pos 1
    nlinarith
  unfold Lambda
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < _ := Real.log_lt_log (Real.exp_pos 1) hfrac

lemma budgetK_pos {S A : Type} [Fintype S] [Fintype A] (p : ValidParams S A) :
    0 < budgetK p := by
  unfold budgetK
  refine Nat.ceil_pos.mpr ?_
  have hS : (0 : ℝ) < (Fintype.card S : ℝ) := by
    have := p.hS; exact_mod_cast (by omega : 0 < Fintype.card S)
  have hA : (0 : ℝ) < (Fintype.card A : ℝ) := by
    have := p.hA; exact_mod_cast (by omega : 0 < Fintype.card A)
  have hH : (0 : ℝ) < (p.H : ℝ) := by exact_mod_cast p.H_pos
  have hLam : 0 < Lambda p := by linarith [Lambda_gt_one p]
  have hC : (0 : ℝ) < constC := by unfold constC; norm_num
  have hρ := p.hρ_pos
  have hε := p.hε_pos
  positivity

lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have hb := Real.exp_bound' (x := 1) (n := 4) (by norm_num) (by norm_num) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 4, (1 : ℝ) ^ m / (m.factorial : ℝ) +
      (1 : ℝ) ^ 4 * ((4 : ℕ) + 1) / ((Nat.factorial 4 : ℝ) * (4 : ℕ)) < 3 := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  linarith

lemma ellVal_gt_one {S A : Type} [Fintype S] [Fintype A] (p : ValidParams S A) :
    1 < ellVal p := by
  have hS : (5 : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast p.hS
  have hA : (2 : ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast p.hA
  have hH : (3 : ℝ) ≤ (p.H : ℝ) := by exact_mod_cast p.three_le_H
  have hK : (1 : ℝ) ≤ (budgetK p : ℝ) := by exact_mod_cast budgetK_pos p
  have hδ := p.hδ_pos
  have hδle := p.hδ_le
  have harg : Real.exp 1 <
      16 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) * (p.H : ℝ) ^ 2 *
        (budgetK p : ℝ) / p.δ := by
    rw [lt_div_iff₀ hδ]
    have h3 := exp_one_lt_three
    have hnum : (7200 : ℝ) ≤ 16 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) *
        (p.H : ℝ) ^ 2 * (budgetK p : ℝ) := by
      have h1 : (25 : ℝ) ≤ (Fintype.card S : ℝ) ^ 2 := by nlinarith
      have h2 : (9 : ℝ) ≤ (p.H : ℝ) ^ 2 := by nlinarith
      have h3a : (50 : ℝ) ≤ (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) := by nlinarith
      have h3b : (450 : ℝ) ≤ (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) * (p.H : ℝ) ^ 2 := by
        nlinarith
      have h3c : (450 : ℝ) ≤ (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) * (p.H : ℝ) ^ 2 *
          (budgetK p : ℝ) := by nlinarith
      linarith
    nlinarith
  unfold ellVal
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < _ := Real.log_lt_log (Real.exp_pos 1) harg

lemma N0Val_ge_one {S A : Type} [Fintype S] [Fintype A] (p : ValidParams S A) :
    1 ≤ N0Val p := by
  unfold N0Val
  have hS : (5 : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast p.hS
  have hH : (3 : ℝ) ≤ (p.H : ℝ) := by exact_mod_cast p.three_le_H
  have hell : 1 < ellVal p := ellVal_gt_one p
  have hHS : (15 : ℝ) ≤ (p.H : ℝ) * (Fintype.card S : ℝ) := by nlinarith
  have h1 : (120 : ℝ) ≤ 8 * ((p.H : ℝ) * (Fintype.card S : ℝ)) * ellVal p := by nlinarith
  linarith

lemma log_K_add_one_pos {S A : Type} [Fintype S] [Fintype A] (p : ValidParams S A) :
    0 < Real.log ((budgetK p : ℝ) + 1) := by
  apply Real.log_pos
  have hK : (1 : ℝ) ≤ (budgetK p : ℝ) := by exact_mod_cast budgetK_pos p
  linarith

lemma NthrVal_pos {S A : Type} [Fintype S] [Fintype A] (p : ValidParams S A) :
    0 < NthrVal p := by
  unfold NthrVal
  have hS : (0 : ℝ) < (Fintype.card S : ℝ) := by
    have := p.hS; exact_mod_cast (by omega : 0 < Fintype.card S)
  have hH : (0 : ℝ) < (p.H : ℝ) := by exact_mod_cast p.H_pos
  have hell : 0 < ellVal p := by linarith [ellVal_gt_one p]
  have hlog : 0 < Real.log ((budgetK p : ℝ) + 1) := log_K_add_one_pos p
  positivity

lemma VmaxVal_pos {S A : Type} [Fintype S] [Fintype A] (p : ValidParams S A) :
    0 < VmaxVal p := by
  unfold VmaxVal
  have hH' : (0 : ℝ) < ((p.H - 1 : ℕ) : ℝ) := by
    have := p.two_le_Hpred; exact_mod_cast (by omega : 0 < p.H - 1)
  exact div_pos hH' (NthrVal_pos p)

-- Empirical visit and transition counts from a k-episode history.
def visitCount {S A : Type} [DecidableEq S] [DecidableEq A] {H k : ℕ}
    (hist : Fin k → Episode S A H) (s : S) (a : A) : ℕ :=
  ∑ j : Fin k, epVisits s a (hist j)

def transCount {S A : Type} [DecidableEq S] [DecidableEq A] {H k : ℕ}
    (hist : Fin k → Episode S A H) (s : S) (a : A) (s' : S) : ℕ :=
  ∑ j : Fin k, epTrans s a s' (hist j)

lemma sum_epTrans_eq_epVisits {S A : Type} [Fintype S] [DecidableEq S] [DecidableEq A] {H : ℕ}
    (s : S) (a : A) (e : Episode S A H) :
    ∑ s' : S, epTrans s a s' e = epVisits s a e := by
  unfold epTrans epVisits
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases hsa : e.states ⟨h.1, by omega⟩ = s ∧ e.actions ⟨h.1, by omega⟩ = a
  · simp [hsa]
  · have hzero : ∀ s' : S, (if e.states ⟨h.1, by omega⟩ = s ∧ e.actions ⟨h.1, by omega⟩ = a ∧
        e.states ⟨h.1 + 1, by omega⟩ = s' then (1 : ℕ) else 0) = 0 := by
      intro s'
      rw [if_neg]
      intro h3
      exact hsa ⟨h3.1, h3.2.1⟩
    simp [hsa, hzero]

lemma sum_transCount_eq_visitCount {S A : Type} [Fintype S] [DecidableEq S] [DecidableEq A]
    {H k : ℕ} (hist : Fin k → Episode S A H) (s : S) (a : A) :
    ∑ s' : S, transCount hist s a s' = visitCount hist s a := by
  unfold transCount visitCount
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => sum_epTrans_eq_epVisits s a (hist j)

def empKernel {S A : Type} [Fintype S] [DecidableEq S] [DecidableEq A] [Nonempty S]
    {H k : ℕ} (hist : Fin k → Episode S A H) : Kernel S A where
  prob s a s' :=
    if 1 ≤ visitCount hist s a then
      (transCount hist s a s' : ℝ) / (visitCount hist s a : ℝ)
    else
      1 / (Fintype.card S : ℝ)
  nonneg s a s' := by
    split_ifs <;> positivity
  sum_one s a := by
    split_ifs with hN
    · rw [← Finset.sum_div]
      have hsum : (∑ s' : S, (transCount hist s a s' : ℝ)) = (visitCount hist s a : ℝ) := by
        exact_mod_cast sum_transCount_eq_visitCount hist s a
      rw [hsum]
      have hpos : (visitCount hist s a : ℝ) ≠ 0 := by
        exact_mod_cast (by omega : visitCount hist s a ≠ 0)
      exact div_self hpos
    · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard : (Fintype.card S : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      field_simp [hcard]

-- Phase 1 exploration reward, optimistic bonus, DP value functions, and policy.
def tildeR {S A : Type} (Nthr : ℝ) (Nk : S → A → ℕ) (s : S) (a : A) : ℝ :=
  1 / ((Nk s a : ℝ) + Nthr)

def tildeB {S A : Type} (N0 Vmax : ℝ) (Nk : S → A → ℕ) (s : S) (a : A) : ℝ :=
  min Vmax (N0 * Vmax / ((max (Nk s a) 1 : ℕ) : ℝ))

def Vtilde {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
    (H : ℕ) (N0 Nthr Vmax : ℝ) (Nk : S → A → ℕ) (Phat : Kernel S A)
    (h : ℕ) (s : S) : ℝ :=
  if h < H - 1 then
    maxA fun a : A =>
      min Vmax (tildeR Nthr Nk s a +
        (1 + 1 / (2 * (H : ℝ))) * kernelApply Phat (Vtilde H N0 Nthr Vmax Nk Phat (h + 1)) s a +
        tildeB N0 Vmax Nk s a)
  else 0
termination_by (H - 1) - h

def Qtilde {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
    (H : ℕ) (N0 Nthr Vmax : ℝ) (Nk : S → A → ℕ) (Phat : Kernel S A)
    (h : ℕ) (s : S) (a : A) : ℝ :=
  if h < H - 1 then
    min Vmax (tildeR Nthr Nk s a +
      (1 + 1 / (2 * (H : ℝ))) * kernelApply Phat (Vtilde H N0 Nthr Vmax Nk Phat (h + 1)) s a +
      tildeB N0 Vmax Nk s a)
  else 0

lemma Vtilde_of_lt {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
    (H : ℕ) (N0 Nthr Vmax : ℝ) (Nk : S → A → ℕ) (Phat : Kernel S A)
    {h : ℕ} (hh : h < H - 1) (s : S) :
    Vtilde H N0 Nthr Vmax Nk Phat h s = maxA (Qtilde H N0 Nthr Vmax Nk Phat h s) := by
  rw [Vtilde]
  simp only [if_pos hh]
  congr 1
  ext a
  simp [Qtilde, hh]

lemma Vtilde_of_ge {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
    (H : ℕ) (N0 Nthr Vmax : ℝ) (Nk : S → A → ℕ) (Phat : Kernel S A)
    {h : ℕ} (hh : H - 1 ≤ h) (s : S) :
    Vtilde H N0 Nthr Vmax Nk Phat h s = 0 := by
  rw [Vtilde]
  simp [Nat.not_lt.mpr hh]

lemma Qtilde_of_lt {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
    (H : ℕ) (N0 Nthr Vmax : ℝ) (Nk : S → A → ℕ) (Phat : Kernel S A)
    {h : ℕ} (hh : h < H - 1) (s : S) (a : A) :
    Qtilde H N0 Nthr Vmax Nk Phat h s a =
      min Vmax (tildeR Nthr Nk s a +
        (1 + 1 / (2 * (H : ℝ))) * kernelApply Phat (Vtilde H N0 Nthr Vmax Nk Phat (h + 1)) s a +
        tildeB N0 Vmax Nk s a) := by
  simp [Qtilde, hh]

lemma tildeR_nonneg {S A : Type} {Nthr : ℝ} (hNthr : 0 < Nthr) (Nk : S → A → ℕ) (s : S) (a : A) :
    0 ≤ tildeR Nthr Nk s a := by
  unfold tildeR
  positivity

lemma tildeB_nonneg {S A : Type} {N0 Vmax : ℝ} (hN0 : 0 ≤ N0) (hVmax : 0 ≤ Vmax)
    (Nk : S → A → ℕ) (s : S) (a : A) :
    0 ≤ tildeB N0 Vmax Nk s a := by
  unfold tildeB
  exact le_min hVmax (by positivity)

lemma Vtilde_bounds {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
    (H : ℕ) {N0 Nthr Vmax : ℝ} (hN0 : 0 ≤ N0) (hNthr : 0 < Nthr) (hVmax : 0 ≤ Vmax)
    (Nk : S → A → ℕ) (Phat : Kernel S A) :
    ∀ h ≤ H - 1, ∀ s : S, 0 ≤ Vtilde H N0 Nthr Vmax Nk Phat h s ∧
      Vtilde H N0 Nthr Vmax Nk Phat h s ≤ Vmax := by
  refine nat_backward_induction (H - 1) _ ?_ ?_
  · intro s
    rw [Vtilde_of_ge H N0 Nthr Vmax Nk Phat le_rfl]
    exact ⟨le_rfl, hVmax⟩
  · intro h hh ih s
    rw [Vtilde_of_lt H N0 Nthr Vmax Nk Phat hh]
    constructor
    · let a0 : A := Classical.arbitrary A
      refine le_trans ?_ (le_maxA (Qtilde H N0 Nthr Vmax Nk Phat h s) a0)
      rw [Qtilde_of_lt H N0 Nthr Vmax Nk Phat hh]
      refine le_min hVmax ?_
      have hker : 0 ≤ kernelApply Phat (Vtilde H N0 Nthr Vmax Nk Phat (h + 1)) s a0 :=
        kernelApply_nonneg Phat (fun s' => (ih s').1) s a0
      have hfac : 0 ≤ 1 + 1 / (2 * (H : ℝ)) := by positivity
      have hr := tildeR_nonneg hNthr Nk s a0
      have hb := tildeB_nonneg hN0 hVmax Nk s a0
      nlinarith
    · apply maxA_le
      intro a
      rw [Qtilde_of_lt H N0 Nthr Vmax Nk Phat hh]
      exact min_le_left _ _

-- Phase 1 exploration algorithm (takes ONLY public parameters and prior episodes, never r).
def phase1Policy {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
    (H : ℕ) (N0 Nthr Vmax : ℝ) (Nk : S → A → ℕ) (Phat : Kernel S A) : Policy S A H :=
  fun h s =>
    if h.1 < H - 1 then
      argmaxA (Qtilde H N0 Nthr Vmax Nk Phat h.1 s)
    else
      Classical.arbitrary A

def alg1Expl {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (p : ValidParams S A) (k : ℕ) (hist : Fin k → Episode S A p.H) : Policy S A p.H :=
  letI : Nonempty S := p.nonemptyS
  letI : Nonempty A := p.nonemptyA
  phase1Policy p.H (N0Val p) (NthrVal p) (VmaxVal p) (visitCount hist) (empKernel hist)

-- Phase 2 dual-bound empirical-Bernstein planner.
def phase2Bonus {S A : Type} [Fintype S]
    (H : ℕ) (ℓ : ℝ) (N : S → A → ℕ) (Phat : Kernel S A)
    (VunderNext VbarNext : S → ℝ) (s : S) (a : A) : ℝ :=
  if 1 ≤ N s a then
    Real.sqrt (2 * kernelVar Phat VunderNext s a * ℓ / (N s a : ℝ)) +
      (1 / (2 * (H : ℝ))) * kernelApply Phat (fun s' => VbarNext s' - VunderNext s') s a +
      15 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ) * ℓ / (N s a : ℝ)
  else
    (H : ℝ)

def phase2Bounds {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
    (H : ℕ) (ℓ : ℝ) (N : S → A → ℕ) (Phat : Kernel S A) (r : Reward S A H)
    (h : ℕ) : (S → ℝ) × (S → ℝ) :=
  if hh : h < H then
    if hlt : h < H - 1 then
      let next := phase2Bounds H ℓ N Phat r (h + 1)
      let VbarNext := next.1
      let VunderNext := next.2
      let b := phase2Bonus H ℓ N Phat VunderNext VbarNext
      let Qbar := fun s a => min ((H - h : ℕ) : ℝ)
        (r.val ⟨h, hh⟩ s a + kernelApply Phat VbarNext s a + b s a)
      let Qunder := fun s a => max 0
        (r.val ⟨h, hh⟩ s a + kernelApply Phat VunderNext s a - b s a)
      (fun s => maxA (Qbar s), fun s => maxA (Qunder s))
    else
      (fun s => maxA (fun a => r.val ⟨h, hh⟩ s a),
       fun s => maxA (fun a => r.val ⟨h, hh⟩ s a))
  else
    (fun _ => 0, fun _ => 0)
termination_by H - h

def Vbar {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
    (H : ℕ) (ℓ : ℝ) (N : S → A → ℕ) (Phat : Kernel S A) (r : Reward S A H)
    (h : ℕ) (s : S) : ℝ :=
  (phase2Bounds H ℓ N Phat r h).1 s

def Vunder {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
    (H : ℕ) (ℓ : ℝ) (N : S → A → ℕ) (Phat : Kernel S A) (r : Reward S A H)
    (h : ℕ) (s : S) : ℝ :=
  (phase2Bounds H ℓ N Phat r h).2 s

def Wfunc {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
    (H : ℕ) (ℓ : ℝ) (N : S → A → ℕ) (Phat : Kernel S A) (r : Reward S A H)
    (h : ℕ) (s : S) : ℝ :=
  Vbar H ℓ N Phat r h s - Vunder H ℓ N Phat r h s

def bHat {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
    (H : ℕ) (ℓ : ℝ) (N : S → A → ℕ) (Phat : Kernel S A) (r : Reward S A H)
    (h : ℕ) (s : S) (a : A) : ℝ :=
  phase2Bonus H ℓ N Phat (Vunder H ℓ N Phat r (h + 1)) (Vbar H ℓ N Phat r (h + 1)) s a

def Qbar {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
    (H : ℕ) (ℓ : ℝ) (N : S → A → ℕ) (Phat : Kernel S A) (r : Reward S A H)
    (h : ℕ) (s : S) (a : A) : ℝ :=
  if hh : h < H then
    if h < H - 1 then
      min ((H - h : ℕ) : ℝ)
        (r.val ⟨h, hh⟩ s a + kernelApply Phat (Vbar H ℓ N Phat r (h + 1)) s a +
          bHat H ℓ N Phat r h s a)
    else
      r.val ⟨h, hh⟩ s a
  else 0

def Qunder {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
    (H : ℕ) (ℓ : ℝ) (N : S → A → ℕ) (Phat : Kernel S A) (r : Reward S A H)
    (h : ℕ) (s : S) (a : A) : ℝ :=
  if hh : h < H then
    if h < H - 1 then
      max 0
        (r.val ⟨h, hh⟩ s a + kernelApply Phat (Vunder H ℓ N Phat r (h + 1)) s a -
          bHat H ℓ N Phat r h s a)
    else
      r.val ⟨h, hh⟩ s a
  else 0

def piBar {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
    (H : ℕ) (ℓ : ℝ) (N : S → A → ℕ) (Phat : Kernel S A) (r : Reward S A H) : Policy S A H :=
  fun h s => argmaxA (Qbar H ℓ N Phat r h.1 s)

def piHat {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
    (H : ℕ) (ℓ : ℝ) (N : S → A → ℕ) (Phat : Kernel S A) (r : Reward S A H) : Policy S A H :=
  fun h s => argmaxA (Qunder H ℓ N Phat r h.1 s)

-- Phase 2 planner: takes ONLY public params, collected K-episode trajectory, and revealed reward r.
def alg1Plan {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (p : ValidParams S A) (τ : Fin (budgetK p) → Episode S A p.H) (r : Reward S A p.H) :
    Policy S A p.H :=
  letI : Nonempty S := p.nonemptyS
  letI : Nonempty A := p.nonemptyA
  piHat p.H (ellVal p) (visitCount τ) (empKernel τ) r

lemma Vbar_eq_maxA_Qbar {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
    (H : ℕ) (ℓ : ℝ) (N : S → A → ℕ) (Phat : Kernel S A) (r : Reward S A H)
    {h : ℕ} (hh : h < H) (s : S) :
    Vbar H ℓ N Phat r h s = maxA (Qbar H ℓ N Phat r h s) := by
  unfold Vbar Qbar bHat
  rw [phase2Bounds]
  by_cases hlt : h < H - 1
  · simp only [dif_pos hh, dif_pos hlt, if_pos hlt]
    congr 1
  · simp only [dif_pos hh, dif_neg hlt, if_neg hlt]

lemma Vunder_eq_maxA_Qunder {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
    (H : ℕ) (ℓ : ℝ) (N : S → A → ℕ) (Phat : Kernel S A) (r : Reward S A H)
    {h : ℕ} (hh : h < H) (s : S) :
    Vunder H ℓ N Phat r h s = maxA (Qunder H ℓ N Phat r h s) := by
  unfold Vunder Qunder bHat
  rw [phase2Bounds]
  by_cases hlt : h < H - 1
  · simp only [dif_pos hh, dif_pos hlt, if_pos hlt]
    congr 1
  · simp only [dif_pos hh, dif_neg hlt, if_neg hlt]

lemma Qbar_last_eq {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
    {H : ℕ} (hH : 0 < H) (ℓ : ℝ) (N : S → A → ℕ) (Phat : Kernel S A) (r : Reward S A H)
    (s : S) (a : A) :
    Qbar H ℓ N Phat r (H - 1) s a = r.val ⟨H - 1, by omega⟩ s a := by
  have hh : H - 1 < H := by omega
  simp [Qbar, hh]

lemma Qunder_last_eq {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
    {H : ℕ} (hH : 0 < H) (ℓ : ℝ) (N : S → A → ℕ) (Phat : Kernel S A) (r : Reward S A H)
    (s : S) (a : A) :
    Qunder H ℓ N Phat r (H - 1) s a = r.val ⟨H - 1, by omega⟩ s a := by
  have hh : H - 1 < H := by omega
  simp [Qunder, hh]

lemma Vbar_last_eq {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
    {H : ℕ} (hH : 0 < H) (ℓ : ℝ) (N : S → A → ℕ) (Phat : Kernel S A) (r : Reward S A H)
    (s : S) :
    Vbar H ℓ N Phat r (H - 1) s = maxA (fun a : A => r.val ⟨H - 1, by omega⟩ s a) := by
  rw [Vbar_eq_maxA_Qbar H ℓ N Phat r (by omega)]
  congr 1; ext a; exact Qbar_last_eq hH ℓ N Phat r s a

lemma Vunder_last_eq {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
    {H : ℕ} (hH : 0 < H) (ℓ : ℝ) (N : S → A → ℕ) (Phat : Kernel S A) (r : Reward S A H)
    (s : S) :
    Vunder H ℓ N Phat r (H - 1) s = maxA (fun a : A => r.val ⟨H - 1, by omega⟩ s a) := by
  rw [Vunder_eq_maxA_Qunder H ℓ N Phat r (by omega)]
  congr 1; ext a; exact Qunder_last_eq hH ℓ N Phat r s a

lemma Wfunc_last_eq_zero {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
    {H : ℕ} (hH : 0 < H) (ℓ : ℝ) (N : S → A → ℕ) (Phat : Kernel S A) (r : Reward S A H)
    (s : S) :
    Wfunc H ℓ N Phat r (H - 1) s = 0 := by
  unfold Wfunc
  rw [Vbar_last_eq hH, Vunder_last_eq hH, sub_self]

lemma Qbar_of_lt {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
    {H : ℕ} (ℓ : ℝ) (N : S → A → ℕ) (Phat : Kernel S A) (r : Reward S A H)
    {h : ℕ} (hlt : h < H - 1) (s : S) (a : A) :
    Qbar H ℓ N Phat r h s a =
      min ((H - h : ℕ) : ℝ)
        (r.val ⟨h, by omega⟩ s a + kernelApply Phat (Vbar H ℓ N Phat r (h + 1)) s a +
          bHat H ℓ N Phat r h s a) := by
  have hh : h < H := by omega
  simp [Qbar, hh, hlt]

lemma Qunder_of_lt {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
    {H : ℕ} (ℓ : ℝ) (N : S → A → ℕ) (Phat : Kernel S A) (r : Reward S A H)
    {h : ℕ} (hlt : h < H - 1) (s : S) (a : A) :
    Qunder H ℓ N Phat r h s a =
      max 0
        (r.val ⟨h, by omega⟩ s a + kernelApply Phat (Vunder H ℓ N Phat r (h + 1)) s a -
          bHat H ℓ N Phat r h s a) := by
  have hh : h < H := by omega
  simp [Qunder, hh, hlt]

-- Well-definedness off the good event: 0 <= Vunder <= Vbar <= H - h and bHat >= 0.
lemma phase2_well_defined {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
    {H : ℕ} (hH : 0 < H) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (N : S → A → ℕ) (Phat : Kernel S A) (r : Reward S A H) :
    ∀ h ≤ H - 1, ∀ s : S,
      0 ≤ Vunder H ℓ N Phat r h s ∧
      Vunder H ℓ N Phat r h s ≤ Vbar H ℓ N Phat r h s ∧
      Vbar H ℓ N Phat r h s ≤ ((H - h : ℕ) : ℝ) := by
  refine nat_backward_induction (H - 1) _ ?_ ?_
  · intro s
    rw [Vbar_last_eq hH, Vunder_last_eq hH]
    refine ⟨?_, le_rfl, ?_⟩
    · let a0 : A := Classical.arbitrary A
      exact (r.nonneg ⟨H - 1, by omega⟩ s a0).trans (le_maxA _ a0)
    · have h1 : ((H - (H - 1) : ℕ) : ℝ) = 1 := by
        have : H - (H - 1) = 1 := by omega
        exact_mod_cast this
      rw [h1]
      exact maxA_le fun a => r.le_one ⟨H - 1, by omega⟩ s a
  · intro h hlt ih s
    have hh : h < H := by omega
    rw [Vbar_eq_maxA_Qbar H ℓ N Phat r hh, Vunder_eq_maxA_Qunder H ℓ N Phat r hh]
    have hb_nonneg : ∀ a : A, 0 ≤ bHat H ℓ N Phat r h s a := by
      intro a
      unfold bHat phase2Bonus
      split_ifs with hN
      · have hW : ∀ s', 0 ≤ Vbar H ℓ N Phat r (h + 1) s' - Vunder H ℓ N Phat r (h + 1) s' :=
          fun s' => sub_nonneg.mpr (ih s').2.1
        have hker := kernelApply_nonneg Phat hW s a
        have hsqrt : 0 ≤ Real.sqrt (2 * kernelVar Phat (Vunder H ℓ N Phat r (h + 1)) s a * ℓ /
            (N s a : ℝ)) := Real.sqrt_nonneg _
        positivity
      · exact Nat.cast_nonneg H
    refine ⟨?_, ?_, ?_⟩
    · let a0 : A := Classical.arbitrary A
      refine le_trans ?_ (le_maxA (Qunder H ℓ N Phat r h s) a0)
      rw [Qunder_of_lt ℓ N Phat r hlt]
      exact le_max_left _ _
    · apply maxA_mono
      intro a
      rw [Qunder_of_lt ℓ N Phat r hlt, Qbar_of_lt ℓ N Phat r hlt]
      refine max_le ?_ ?_
      · refine le_min (Nat.cast_nonneg _) ?_
        have hker : 0 ≤ kernelApply Phat (Vbar H ℓ N Phat r (h + 1)) s a :=
          kernelApply_nonneg Phat (fun s' => (ih s').1.trans (ih s').2.1) s a
        linarith [r.nonneg ⟨h, hh⟩ s a, hb_nonneg a]
      · refine le_min ?_ ?_
        · have hrem : (1 : ℝ) + ((H - (h + 1) : ℕ) : ℝ) = ((H - h : ℕ) : ℝ) := by
            have : 1 + (H - (h + 1)) = H - h := by omega
            exact_mod_cast this
          have hker : kernelApply Phat (Vunder H ℓ N Phat r (h + 1)) s a ≤ ((H - (h + 1) : ℕ) : ℝ) :=
            kernelApply_le_const Phat (fun s' => (ih s').2.1.trans (ih s').2.2) s a
          linarith [r.le_one ⟨h, hh⟩ s a, hb_nonneg a]
        · have hker : kernelApply Phat (Vunder H ℓ N Phat r (h + 1)) s a ≤
              kernelApply Phat (Vbar H ℓ N Phat r (h + 1)) s a :=
            kernelApply_mono Phat (fun s' => (ih s').2.1) s a
          linarith [hb_nonneg a]
    · apply maxA_le
      intro a
      rw [Qbar_of_lt ℓ N Phat r hlt]
      exact min_le_left _ _

open Finset BigOperators


-- Section 7: Finite Probability Sums, Markov, Union Bound, and Product Weights

def probSum {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (E : Ω → Prop) : ℝ :=
  letI := Classical.decPred E
  ∑ ω : Ω, if E ω then w ω else 0

def expectSum {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, w ω * f ω

lemma probSum_nonneg {Ω : Type} [Fintype Ω] {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (E : Ω → Prop) :
    0 ≤ probSum w E := by
  classical
  unfold probSum
  refine Finset.sum_nonneg fun ω _ => ?_
  split_ifs
  · exact hw ω
  · exact le_rfl

lemma probSum_mono {Ω : Type} [Fintype Ω] {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    {E1 E2 : Ω → Prop} (h : ∀ ω, E1 ω → E2 ω) :
    probSum w E1 ≤ probSum w E2 := by
  classical
  unfold probSum
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases h1 : E1 ω
  · simp [h1, h ω h1]
  · simp only [h1, ↓reduceIte]
    split_ifs
    · exact hw ω
    · exact le_rfl

lemma probSum_compl {Ω : Type} [Fintype Ω] {w : Ω → ℝ} (hw1 : ∑ ω : Ω, w ω = 1) (E : Ω → Prop) :
    probSum w (fun ω => ¬ E ω) = 1 - probSum w E := by
  classical
  have hsum : probSum w (fun ω => ¬ E ω) + probSum w E = ∑ ω : Ω, w ω := by
    unfold probSum
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hE : E ω
    · simp [hE]
    · simp [hE]
  linarith

lemma probSum_ge_of_compl_le {Ω : Type} [Fintype Ω] {w : Ω → ℝ}
    (hw1 : ∑ ω : Ω, w ω = 1) {E : Ω → Prop} {q : ℝ}
    (hcompl : probSum w (fun ω => ¬ E ω) ≤ q) :
    1 - q ≤ probSum w E := by
  have hc := probSum_compl hw1 E
  linarith

lemma probSum_or_le {Ω : Type} [Fintype Ω] {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    (E1 E2 : Ω → Prop) :
    probSum w (fun ω => E1 ω ∨ E2 ω) ≤ probSum w E1 + probSum w E2 := by
  classical
  unfold probSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases h1 : E1 ω <;> by_cases h2 : E2 ω <;> simp [h1, h2, hw ω]

lemma probSum_exists_le {Ω ι : Type} [Fintype Ω] [Fintype ι] {w : Ω → ℝ}
    (hw : ∀ ω, 0 ≤ w ω) (E : ι → Ω → Prop) :
    probSum w (fun ω => ∃ i : ι, E i ω) ≤ ∑ i : ι, probSum w (E i) := by
  classical
  unfold probSum
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hex : ∃ i : ι, E i ω
  · rcases hex with ⟨i0, hi0⟩
    have hex' : ∃ i : ι, E i ω := ⟨i0, hi0⟩
    simp only [hex', ↓reduceIte]
    have hle : (if E i0 ω then w ω else 0) ≤
        ∑ i : ι, (if E i ω then w ω else 0) := by
      refine Finset.single_le_sum (f := fun i => if E i ω then w ω else 0)
        (fun i _ => ?_) (Finset.mem_univ i0)
      dsimp only
      split_ifs
      · exact hw ω
      · exact le_rfl
    simpa [hi0] using hle
  · simp only [hex, ↓reduceIte]
    refine Finset.sum_nonneg fun i _ => ?_
    split_ifs
    · exact hw ω
    · exact le_rfl

lemma probSum_markov {Ω : Type} [Fintype Ω] {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    (f : Ω → ℝ) (hf : ∀ ω, 0 ≤ f ω) {c : ℝ} (hc : 0 < c) :
    probSum w (fun ω => c ≤ f ω) ≤ expectSum w f / c := by
  classical
  rw [le_div_iff₀ hc]
  unfold probSum expectSum
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases h : c ≤ f ω
  · simp only [h, ↓reduceIte]
    exact mul_le_mul_of_nonneg_left h (hw ω)
  · simp only [h, ↓reduceIte, zero_mul]
    exact mul_nonneg (hw ω) (hf ω)

lemma probSum_pushforward {Ω₁ Ω₂ : Type} [Fintype Ω₁] [Fintype Ω₂] [DecidableEq Ω₂]
    (w1 : Ω₁ → ℝ) (w2 : Ω₂ → ℝ) (Φ : Ω₁ → Ω₂)
    (hpush : ∀ τ : Ω₂, ∑ ω : Ω₁, (if Φ ω = τ then w1 ω else 0) = w2 τ)
    (G : Ω₂ → Prop) :
    probSum w2 G = probSum w1 (fun ω => G (Φ ω)) := by
  classical
  unfold probSum
  calc ∑ τ : Ω₂, (if G τ then w2 τ else 0)
      = ∑ τ : Ω₂, ∑ ω : Ω₁, (if G τ then (if Φ ω = τ then w1 ω else 0) else 0) := by
        refine Finset.sum_congr rfl fun τ _ => ?_
        by_cases hG : G τ
        · simp [hG, hpush τ]
        · simp [hG]
    _ = ∑ ω : Ω₁, ∑ τ : Ω₂, (if G τ then (if Φ ω = τ then w1 ω else 0) else 0) :=
        Finset.sum_comm
    _ = ∑ ω : Ω₁, (if G (Φ ω) then w1 ω else 0) := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        have hterm : ∀ τ : Ω₂, (if G τ then (if Φ ω = τ then w1 ω else 0) else 0) =
            if Φ ω = τ then (if G (Φ ω) then w1 ω else 0) else 0 := by
          intro τ
          by_cases heq : Φ ω = τ
          · subst heq; simp
          · simp [heq]
        simp_rw [hterm]
        rw [Finset.sum_ite_eq Finset.univ (Φ ω)]
        simp only [Finset.mem_univ, ↓reduceIte]

-- Product probability weights on finite function spaces.
def prodWeight {ι α : Type} [Fintype ι] (μ : ι → α → ℝ) (ω : ι → α) : ℝ :=
  ∏ i : ι, μ i (ω i)

lemma prodWeight_nonneg {ι α : Type} [Fintype ι] {μ : ι → α → ℝ}
    (hnonneg : ∀ i a, 0 ≤ μ i a) (ω : ι → α) : 0 ≤ prodWeight μ ω :=
  Finset.prod_nonneg fun i _ => hnonneg i (ω i)

lemma sum_prodWeight_eq_one {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    {μ : ι → α → ℝ} (hsum : ∀ i, ∑ a : α, μ i a = 1) :
    ∑ ω : ι → α, prodWeight μ ω = 1 := by
  unfold prodWeight
  rw [← Fintype.prod_sum μ]
  simp [hsum]

lemma sum_prodWeight_eq_on_finset {ι α : Type} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (μ : ι → α → ℝ) (hsum : ∀ i, ∑ a : α, μ i a = 1)
    (U : Finset ι) (val : ι → α) :
    ∑ ω : ι → α, (if ∀ i ∈ U, ω i = val i then prodWeight μ ω else 0) =
      ∏ i ∈ U, μ i (val i) := by
  let g : ι → α → ℝ := fun i a => if i ∈ U then (if a = val i then μ i a else 0) else μ i a
  have hterm : ∀ ω : ι → α,
      (if ∀ i ∈ U, ω i = val i then prodWeight μ ω else 0) = ∏ i : ι, g i (ω i) := by
    intro ω
    by_cases hall : ∀ i ∈ U, ω i = val i
    · rw [if_pos hall]
      unfold prodWeight g
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ U
      · simp [hi, hall i hi]
      · simp [hi]
    · rw [if_neg hall]
      push_neg at hall
      rcases hall with ⟨i0, hi0U, hne⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [g, hi0U, hne])
  simp_rw [hterm]
  rw [← Fintype.prod_sum g]
  have hfactor : ∀ i : ι, (∑ a : α, g i a) = if i ∈ U then μ i (val i) else 1 := by
    intro i
    unfold g
    by_cases hi : i ∈ U
    · simp only [hi, ↓reduceIte]
      rw [Finset.sum_ite_eq' Finset.univ (val i)]
      simp only [Finset.mem_univ, ↓reduceIte]
    · simp only [hi, ↓reduceIte, hsum i]
  simp_rw [hfactor]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext i
  simp

-- Section 8: Multi-Episode Environment Law and Lemma 1 (Random-Tape Realization)

def prefixTraj {S A : Type} {H K : ℕ} (τ : Fin K → Episode S A H)
    (m : ℕ) (hm : m ≤ K) : Fin m → Episode S A H :=
  fun j => τ ⟨j.1, lt_of_lt_of_le j.2 hm⟩

def envProbPrefix {S A : Type} [Fintype S] [DecidableEq S] [DecidableEq A] {H : ℕ}
    (hH : 0 < H) (P : Kernel S A) (x1 : S)
    (expl : ∀ k : ℕ, (Fin k → Episode S A H) → Policy S A H)
    (m : ℕ) (τ : Fin m → Episode S A H) : ℝ :=
  ∏ k : Fin m, epProb hH P x1 (expl k.1 (prefixTraj τ k.1 (le_of_lt k.2))) (τ k)

def envProb {S A : Type} [Fintype S] [DecidableEq S] [DecidableEq A] {H : ℕ}
    (hH : 0 < H) (P : Kernel S A) (x1 : S)
    (expl : ∀ k : ℕ, (Fin k → Episode S A H) → Policy S A H)
    (K : ℕ) : (Fin K → Episode S A H) → ℝ :=
  envProbPrefix hH P x1 expl K

lemma envProbPrefix_nonneg {S A : Type} [Fintype S] [DecidableEq S] [DecidableEq A] {H : ℕ}
    (hH : 0 < H) (P : Kernel S A) (x1 : S)
    (expl : ∀ k : ℕ, (Fin k → Episode S A H) → Policy S A H)
    (m : ℕ) (τ : Fin m → Episode S A H) :
    0 ≤ envProbPrefix hH P x1 expl m τ :=
  Finset.prod_nonneg fun _ _ => epProb_nonneg hH P x1 _ _

lemma envProb_nonneg {S A : Type} [Fintype S] [DecidableEq S] [DecidableEq A] {H : ℕ}
    (hH : 0 < H) (P : Kernel S A) (x1 : S)
    (expl : ∀ k : ℕ, (Fin k → Episode S A H) → Policy S A H)
    (K : ℕ) (τ : Fin K → Episode S A H) :
    0 ≤ envProb hH P x1 expl K τ :=
  envProbPrefix_nonneg hH P x1 expl K τ

lemma prefixTraj_snocFun {S A : Type} {H m : ℕ} (τ : Fin m → Episode S A H) (e : Episode S A H)
    (k : ℕ) (hk : k ≤ m) :
    prefixTraj (snocFun τ e) k (by omega) = prefixTraj τ k hk := by
  ext j
  simp only [prefixTraj]
  exact snocFun_mk_lt τ e (lt_of_lt_of_le j.2 hk)

lemma prefixTraj_self {S A : Type} {H m : ℕ} (τ : Fin m → Episode S A H) :
    prefixTraj τ m le_rfl = τ := by
  ext j; rfl

lemma envProbPrefix_snocFun {S A : Type} [Fintype S] [DecidableEq S] [DecidableEq A] {H : ℕ}
    (hH : 0 < H) (P : Kernel S A) (x1 : S)
    (expl : ∀ k : ℕ, (Fin k → Episode S A H) → Policy S A H)
    (m : ℕ) (τ : Fin m → Episode S A H) (e : Episode S A H) :
    envProbPrefix hH P x1 expl (m + 1) (snocFun τ e) =
      envProbPrefix hH P x1 expl m τ * epProb hH P x1 (expl m τ) e := by
  unfold envProbPrefix
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun k _ => ?_
    have hp : prefixTraj (snocFun τ e) (Fin.castSucc k).1 (le_of_lt (Fin.castSucc k).2) =
        prefixTraj τ k.1 (le_of_lt k.2) := prefixTraj_snocFun τ e k.1 (le_of_lt k.2)
    have h1 : snocFun τ e (Fin.castSucc k) = τ k := snocFun_castSucc τ e k
    rw [hp, h1]
    rfl
  · have hp : prefixTraj (snocFun τ e) (Fin.last m).1 (le_of_lt (Fin.last m).2) = τ := by
      have h1 := prefixTraj_snocFun τ e m le_rfl
      simpa [prefixTraj_self] using h1
    have hlast : snocFun τ e (Fin.last m) = e := snocFun_last τ e
    rw [hp, hlast]
    rfl

lemma sum_envProbPrefix_succ {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    {H : ℕ} (hH : 0 < H) (P : Kernel S A) (x1 : S)
    (expl : ∀ k : ℕ, (Fin k → Episode S A H) → Policy S A H)
    (m : ℕ) (g : (Fin m → Episode S A H) → Episode S A H → ℝ) :
    ∑ τ : Fin (m + 1) → Episode S A H,
        envProbPrefix hH P x1 expl (m + 1) τ * g (Fin.init τ) (τ (Fin.last m)) =
      ∑ τ0 : Fin m → Episode S A H,
        envProbPrefix hH P x1 expl m τ0 *
          ∑ e : Episode S A H, epProb hH P x1 (expl m τ0) e * g τ0 e := by
  let snocEquiv : ((Fin m → Episode S A H) × Episode S A H) ≃
      (Fin (m + 1) → Episode S A H) :=
    { toFun := fun p => snocFun p.1 p.2
      invFun := fun τ => (Fin.init τ, τ (Fin.last m))
      left_inv := fun p => by
        cases p with
        | mk f e =>
          ext
          · exact congrFun (init_snocFun f e) _
          · exact snocFun_last f e
      right_inv := fun τ => snocFun_init_self τ }
  rw [← Equiv.sum_comp snocEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun τ0 _ => ?_
  change ∑ e : Episode S A H,
      envProbPrefix hH P x1 expl (m + 1) (snocFun τ0 e) *
        g (Fin.init (snocFun τ0 e)) (snocFun τ0 e (Fin.last m)) = _
  simp_rw [init_snocFun, snocFun_last, envProbPrefix_snocFun]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => by ring

lemma sum_envProbPrefix_eq_one {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    {H : ℕ} (hH : 0 < H) (P : Kernel S A) (x1 : S)
    (expl : ∀ k : ℕ, (Fin k → Episode S A H) → Policy S A H) :
    ∀ m : ℕ, ∑ τ : Fin m → Episode S A H, envProbPrefix hH P x1 expl m τ = 1 := by
  intro m
  induction m with
  | zero =>
    simp [envProbPrefix]
  | succ m ih =>
    have h := sum_envProbPrefix_succ hH P x1 expl m (fun _ _ => (1 : ℝ))
    simp only [mul_one, sum_epProb_eq_one hH P x1] at h
    rw [h, ih]

lemma sum_envProb_eq_one {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    {H : ℕ} (hH : 0 < H) (P : Kernel S A) (x1 : S)
    (expl : ∀ k : ℕ, (Fin k → Episode S A H) → Policy S A H) (K : ℕ) :
    ∑ τ : Fin K → Episode S A H, envProb hH P x1 expl K τ = 1 :=
  sum_envProbPrefix_eq_one hH P x1 expl K

lemma sum_envProbPrefix_marginal {S A : Type} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] {H : ℕ} (hH : 0 < H) (P : Kernel S A) (x1 : S)
    (expl : ∀ k : ℕ, (Fin k → Episode S A H) → Policy S A H) :
    ∀ (K m : ℕ) (hm : m ≤ K) (g : (Fin m → Episode S A H) → ℝ),
      ∑ τ : Fin K → Episode S A H,
          envProbPrefix hH P x1 expl K τ * g (prefixTraj τ m hm) =
        ∑ τ0 : Fin m → Episode S A H,
          envProbPrefix hH P x1 expl m τ0 * g τ0 := by
  intro K
  induction K with
  | zero =>
    intro m hm g
    have hm0 : m = 0 := by omega
    subst hm0
    simp [prefixTraj_self]
  | succ K ih =>
    intro m hm g
    by_cases heq : m = K + 1
    · subst heq
      simp [prefixTraj_self]
    · have hmK : m ≤ K := by omega
      have hpeel := sum_envProbPrefix_succ hH P x1 expl K
        (fun τ0 _ => g (prefixTraj τ0 m hmK))
      have hinit : ∀ τ : Fin (K + 1) → Episode S A H,
          prefixTraj (Fin.init τ) m hmK = prefixTraj τ m hm := by
        intro τ; ext j; rfl
      simp_rw [hinit] at hpeel
      rw [hpeel]
      have hinner : ∀ τ0 : Fin K → Episode S A H,
          ∑ e : Episode S A H, epProb hH P x1 (expl K τ0) e * g (prefixTraj τ0 m hmK) =
            g (prefixTraj τ0 m hmK) := by
        intro τ0
        rw [← Finset.sum_mul, sum_epProb_eq_one hH P x1, one_mul]
      simp_rw [hinner]
      exact ih m hmK g

-- Random-tape probability space and sequential simulator.
abbrev TapeIdx (S A : Type) (H K : ℕ) := S × A × Fin (K * (H - 1))
abbrev Tape (S A : Type) (H K : ℕ) := TapeIdx S A H K → S

def tapeProb {S A : Type} [Fintype S] [Fintype A] {H K : ℕ}
    (P : Kernel S A) (ω : Tape S A H K) : ℝ :=
  prodWeight (fun idx : TapeIdx S A H K => P.prob idx.1 idx.2.1) ω

lemma tapeProb_nonneg {S A : Type} [Fintype S] [Fintype A] {H K : ℕ}
    (P : Kernel S A) (ω : Tape S A H K) : 0 ≤ tapeProb P ω := by
  unfold tapeProb
  exact prodWeight_nonneg (μ := fun idx : TapeIdx S A H K => P.prob idx.1 idx.2.1)
    (fun idx s' => P.nonneg idx.1 idx.2.1 s') ω

lemma sum_tapeProb_eq_one {S A : Type} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] {H K : ℕ} (P : Kernel S A) :
    ∑ ω : Tape S A H K, tapeProb P ω = 1 := by
  unfold tapeProb
  exact sum_prodWeight_eq_one (μ := fun idx : TapeIdx S A H K => P.prob idx.1 idx.2.1)
    (fun idx => P.sum_one idx.1 idx.2.1)

def tapeLookup {S A : Type} {H K : ℕ} (x1 : S) (ω : Tape S A H K)
    (s : S) (a : A) (idx : ℕ) : S :=
  if h : idx < K * (H - 1) then ω (s, a, ⟨idx, h⟩) else x1

def incCounter {S A : Type} [DecidableEq S] [DecidableEq A]
    (c : S → A → ℕ) (s : S) (a : A) : S → A → ℕ :=
  fun s' a' => if s' = s ∧ a' = a then c s' a' + 1 else c s' a'

-- Single-episode sequential simulation from start state x1 and counter c.
def simEpisodeStep {S A : Type} [DecidableEq S] [DecidableEq A] {H K : ℕ}
    (x1 : S) (π : Policy S A H) (c : S → A → ℕ) (ω : Tape S A H K) :
    ℕ → S × (S → A → ℕ)
  | 0 => (x1, c)
  | h + 1 =>
    let prev := simEpisodeStep x1 π c ω h
    if hh : h < H - 1 then
      let s := prev.1
      let a := π ⟨h, by omega⟩ s
      let s' := tapeLookup x1 ω s a (prev.2 s a)
      (s', incCounter prev.2 s a)
    else
      prev

def simEpisode {S A : Type} [DecidableEq S] [DecidableEq A] {H K : ℕ}
    (x1 : S) (π : Policy S A H) (c : S → A → ℕ) (ω : Tape S A H K) :
    Episode S A H × (S → A → ℕ) :=
  let st : Fin H → S := fun h => (simEpisodeStep x1 π c ω h.1).1
  (⟨st, fun h => π h (st h)⟩, (simEpisodeStep x1 π c ω (H - 1)).2)

lemma sum_fin_lt_succ {n : ℕ} {h : ℕ} (hh : h < n) (f : Fin n → ℕ) :
    (∑ j : Fin n, if j.1 < h + 1 then f j else 0) =
      (∑ j : Fin n, if j.1 < h then f j else 0) + f ⟨h, hh⟩ := by
  have hterm : ∀ j : Fin n,
      (if j.1 < h + 1 then f j else 0) =
        (if j.1 < h then f j else 0) + (if j = ⟨h, hh⟩ then f j else 0) := by
    intro j
    by_cases hlt : j.1 < h
    · have hne : j ≠ ⟨h, hh⟩ := by
        intro heq; have hval : j.1 = h := congrArg Fin.val heq; omega
      simp [hlt, hne, show j.1 < h + 1 by omega]
    · by_cases heq : j.1 = h
      · have hj : j = ⟨h, hh⟩ := Fin.ext heq
        subst hj
        simp
      · have hne : j ≠ ⟨h, hh⟩ := by intro h'; apply heq; exact congrArg Fin.val h'
        have hnot : ¬ (j.1 < h + 1) := by omega
        simp [hlt, hne, hnot]
  simp_rw [hterm, Finset.sum_add_distrib]
  simp

lemma simEpisodeStep_counter {S A : Type} [DecidableEq S] [DecidableEq A] {H K : ℕ}
    (x1 : S) (π : Policy S A H) (c : S → A → ℕ) (ω : Tape S A H K) :
    ∀ h ≤ H - 1, ∀ s a,
      (simEpisodeStep x1 π c ω h).2 s a =
        c s a + ∑ j : Fin (H - 1),
          if j.1 < h then
            (if (simEpisodeStep x1 π c ω j.1).1 = s ∧
                π ⟨j.1, by omega⟩ (simEpisodeStep x1 π c ω j.1).1 = a
             then 1 else 0)
          else 0 := by
  intro h
  induction h with
  | zero =>
    intro _ s a
    simp [simEpisodeStep]
  | succ h ih =>
    intro hh s a
    have hlt : h < H - 1 := by omega
    rw [sum_fin_lt_succ hlt]
    have hstep : (simEpisodeStep x1 π c ω (h + 1)).2 s a =
        if s = (simEpisodeStep x1 π c ω h).1 ∧
           a = π ⟨h, by omega⟩ (simEpisodeStep x1 π c ω h).1
        then (simEpisodeStep x1 π c ω h).2 s a + 1
        else (simEpisodeStep x1 π c ω h).2 s a := by
      simp [simEpisodeStep, dif_pos hlt, incCounter]
    rw [hstep, ih (by omega) s a]
    by_cases hsa : (simEpisodeStep x1 π c ω h).1 = s ∧
        π ⟨h, by omega⟩ (simEpisodeStep x1 π c ω h).1 = a
    · have hsa' : s = (simEpisodeStep x1 π c ω h).1 ∧
          a = π ⟨h, by omega⟩ (simEpisodeStep x1 π c ω h).1 := ⟨hsa.1.symm, hsa.2.symm⟩
      rw [if_pos hsa', if_pos hsa]; omega
    · have hsa' : ¬ (s = (simEpisodeStep x1 π c ω h).1 ∧
          a = π ⟨h, by omega⟩ (simEpisodeStep x1 π c ω h).1) := by
        intro h2; exact hsa ⟨h2.1.symm, h2.2.symm⟩
      rw [if_neg hsa', if_neg hsa]; omega

lemma simEpisode_counter {S A : Type} [DecidableEq S] [DecidableEq A] {H K : ℕ}
    (x1 : S) (π : Policy S A H) (c : S → A → ℕ) (ω : Tape S A H K) (s : S) (a : A) :
    (simEpisode x1 π c ω).2 s a = c s a + epVisits s a (simEpisode x1 π c ω).1 := by
  unfold simEpisode epVisits
  dsimp only
  rw [simEpisodeStep_counter x1 π c ω (H - 1) le_rfl s a]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [if_pos j.2]

lemma simEpisodeStep_transCount {S A : Type} [DecidableEq S] [DecidableEq A] {H K : ℕ}
    (x1 : S) (π : Policy S A H) (c : S → A → ℕ) (ω : Tape S A H K) :
    ∀ h ≤ H - 1, ∀ s a s',
      ∑ j ∈ Finset.range ((simEpisodeStep x1 π c ω h).2 s a - c s a),
          (if tapeLookup x1 ω s a (c s a + j) = s' then 1 else 0) =
        ∑ j : Fin (H - 1),
          if j.1 < h then
            (if (simEpisodeStep x1 π c ω j.1).1 = s ∧
                π ⟨j.1, by omega⟩ (simEpisodeStep x1 π c ω j.1).1 = a ∧
                (simEpisodeStep x1 π c ω (j.1 + 1)).1 = s'
             then 1 else 0)
          else 0 := by
  intro h
  induction h with
  | zero =>
    intro _ s a s'
    simp [simEpisodeStep]
  | succ h ih =>
    intro hh s a s'
    have hlt : h < H - 1 := by omega
    have hge : c s a ≤ (simEpisodeStep x1 π c ω h).2 s a := by
      rw [simEpisodeStep_counter x1 π c ω h (by omega) s a]
      exact Nat.le_add_right _ _
    rw [sum_fin_lt_succ hlt]
    have hstep2 : (simEpisodeStep x1 π c ω (h + 1)).2 s a =
        if s = (simEpisodeStep x1 π c ω h).1 ∧
           a = π ⟨h, by omega⟩ (simEpisodeStep x1 π c ω h).1
        then (simEpisodeStep x1 π c ω h).2 s a + 1
        else (simEpisodeStep x1 π c ω h).2 s a := by
      simp [simEpisodeStep, dif_pos hlt, incCounter]
    have hstep1 : (simEpisodeStep x1 π c ω (h + 1)).1 =
        tapeLookup x1 ω (simEpisodeStep x1 π c ω h).1
          (π ⟨h, by omega⟩ (simEpisodeStep x1 π c ω h).1)
          ((simEpisodeStep x1 π c ω h).2 (simEpisodeStep x1 π c ω h).1
            (π ⟨h, by omega⟩ (simEpisodeStep x1 π c ω h).1)) := by
      simp [simEpisodeStep, dif_pos hlt]
    rw [hstep2]
    by_cases hsa : (simEpisodeStep x1 π c ω h).1 = s ∧
        π ⟨h, by omega⟩ (simEpisodeStep x1 π c ω h).1 = a
    · have hsa' : s = (simEpisodeStep x1 π c ω h).1 ∧
          a = π ⟨h, by omega⟩ (simEpisodeStep x1 π c ω h).1 := ⟨hsa.1.symm, hsa.2.symm⟩
      rw [if_pos hsa']
      have hsub : (simEpisodeStep x1 π c ω h).2 s a + 1 - c s a =
          ((simEpisodeStep x1 π c ω h).2 s a - c s a) + 1 := by omega
      rw [hsub, Finset.sum_range_succ, ih (by omega) s a s']
      congr 1
      have hadd : c s a + ((simEpisodeStep x1 π c ω h).2 s a - c s a) =
          (simEpisodeStep x1 π c ω h).2 s a := by omega
      rw [hadd, hstep1]
      rcases hsa with ⟨hs1, ha1⟩
      rw [hs1] at ha1 ⊢
      rw [ha1]
      simp
    · have hsa' : ¬ (s = (simEpisodeStep x1 π c ω h).1 ∧
          a = π ⟨h, by omega⟩ (simEpisodeStep x1 π c ω h).1) := by
        intro h2; exact hsa ⟨h2.1.symm, h2.2.symm⟩
      rw [if_neg hsa', ih (by omega) s a s']
      have hneg : ¬ ((simEpisodeStep x1 π c ω h).1 = s ∧
          π ⟨h, by omega⟩ (simEpisodeStep x1 π c ω h).1 = a ∧
          (simEpisodeStep x1 π c ω (h + 1)).1 = s') := by
        intro h3; exact hsa ⟨h3.1, h3.2.1⟩
      rw [if_neg hneg, add_zero]

lemma simEpisode_transCount {S A : Type} [DecidableEq S] [DecidableEq A] {H K : ℕ}
    (x1 : S) (π : Policy S A H) (c : S → A → ℕ) (ω : Tape S A H K) (s : S) (a : A) (s' : S) :
    ∑ j ∈ Finset.range (epVisits s a (simEpisode x1 π c ω).1),
        (if tapeLookup x1 ω s a (c s a + j) = s' then 1 else 0) =
      epTrans s a s' (simEpisode x1 π c ω).1 := by
  have hcnt := simEpisode_counter x1 π c ω s a
  have hsub : (simEpisodeStep x1 π c ω (H - 1)).2 s a - c s a =
      epVisits s a (simEpisode x1 π c ω).1 := by
    have : (simEpisode x1 π c ω).2 s a = (simEpisodeStep x1 π c ω (H - 1)).2 s a := rfl
    omega
  rw [← hsub, simEpisodeStep_transCount x1 π c ω (H - 1) le_rfl s a s']
  unfold epTrans simEpisode
  dsimp only
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [if_pos j.2]

-- Multi-episode sequential simulation from a tape ω.
def simTrajPrefix {S A : Type} [DecidableEq S] [DecidableEq A] {H K : ℕ}
    (x1 : S) (expl : ∀ k : ℕ, (Fin k → Episode S A H) → Policy S A H)
    (ω : Tape S A H K) : (m : ℕ) → (Fin m → Episode S A H) × (S → A → ℕ)
  | 0 => (Fin.elim0, fun _ _ => 0)
  | m + 1 =>
    let prev := simTrajPrefix x1 expl ω m
    let π := expl m prev.1
    let step := simEpisode x1 π prev.2 ω
    (snocFun prev.1 step.1, step.2)

def simTraj {S A : Type} [DecidableEq S] [DecidableEq A] {H K : ℕ}
    (x1 : S) (expl : ∀ k : ℕ, (Fin k → Episode S A H) → Policy S A H)
    (ω : Tape S A H K) : Fin K → Episode S A H :=
  (simTrajPrefix x1 expl ω K).1

lemma visitCount_snocFun {S A : Type} [DecidableEq S] [DecidableEq A] {H m : ℕ}
    (hist : Fin m → Episode S A H) (e : Episode S A H) (s : S) (a : A) :
    visitCount (snocFun hist e) s a = visitCount hist s a + epVisits s a e := by
  unfold visitCount
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [snocFun_castSucc]
  · rw [snocFun_last]

lemma transCount_snocFun {S A : Type} [DecidableEq S] [DecidableEq A] {H m : ℕ}
    (hist : Fin m → Episode S A H) (e : Episode S A H) (s : S) (a : A) (s' : S) :
    transCount (snocFun hist e) s a s' = transCount hist s a s' + epTrans s a s' e := by
  unfold transCount
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [snocFun_castSucc]
  · rw [snocFun_last]

lemma simTrajPrefix_counter {S A : Type} [DecidableEq S] [DecidableEq A] {H K : ℕ}
    (x1 : S) (expl : ∀ k : ℕ, (Fin k → Episode S A H) → Policy S A H)
    (ω : Tape S A H K) :
    ∀ m s a, (simTrajPrefix x1 expl ω m).2 s a =
      visitCount (simTrajPrefix x1 expl ω m).1 s a := by
  intro m
  induction m with
  | zero =>
    intro s a; simp [simTrajPrefix, visitCount]
  | succ m ih =>
    intro s a
    simp only [simTrajPrefix]
    rw [simEpisode_counter, visitCount_snocFun, ih s a]

lemma simTrajPrefix_prefix {S A : Type} [DecidableEq S] [DecidableEq A] {H K : ℕ}
    (x1 : S) (expl : ∀ k : ℕ, (Fin k → Episode S A H) → Policy S A H)
    (ω : Tape S A H K) :
    ∀ (M m : ℕ) (hm : m ≤ M),
      prefixTraj (simTrajPrefix x1 expl ω M).1 m hm = (simTrajPrefix x1 expl ω m).1 := by
  intro M
  induction M with
  | zero =>
    intro m hm
    have hm0 : m = 0 := by omega
    subst hm0
    exact prefixTraj_self _
  | succ M ih =>
    intro m hm
    by_cases heq : m = M + 1
    · subst heq
      exact prefixTraj_self _
    · have hmM : m ≤ M := by omega
      simp only [simTrajPrefix]
      rw [prefixTraj_snocFun _ _ m hmM]
      exact ih m hmM

-- Prefix empirical transition count equality from Lemma 1.
lemma simTrajPrefix_transCount_eq_tapePrefix {S A : Type} [DecidableEq S] [DecidableEq A]
    {H K : ℕ} (x1 : S) (expl : ∀ k : ℕ, (Fin k → Episode S A H) → Policy S A H)
    (ω : Tape S A H K) :
    ∀ m s a s',
      transCount (simTrajPrefix x1 expl ω m).1 s a s' =
        ∑ j ∈ Finset.range (visitCount (simTrajPrefix x1 expl ω m).1 s a),
          if tapeLookup x1 ω s a j = s' then 1 else 0 := by
  intro m
  induction m with
  | zero =>
    intro s a s'; simp [simTrajPrefix, transCount, visitCount]
  | succ m ih =>
    intro s a s'
    simp only [simTrajPrefix]
    rw [transCount_snocFun, visitCount_snocFun, Finset.sum_range_add]
    rw [ih s a s']
    congr 1
    rw [← simEpisode_transCount x1 (expl m (simTrajPrefix x1 expl ω m).1)
      (simTrajPrefix x1 expl ω m).2 ω s a s']
    rw [simTrajPrefix_counter x1 expl ω m s a]

-- Total visit count across all (s, a) in m episodes equals m * (H - 1).
lemma sum_epVisits_eq_Hpred {S A : Type} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] {H : ℕ} (e : Episode S A H) :
    ∑ s : S, ∑ a : A, epVisits s a e = H - 1 := by
  unfold epVisits
  have h1 : ∀ s : S, ∑ a : A, ∑ h : Fin (H - 1),
      (if e.states ⟨h.1, by omega⟩ = s ∧ e.actions ⟨h.1, by omega⟩ = a then 1 else 0) =
      ∑ h : Fin (H - 1), ∑ a : A,
      (if e.states ⟨h.1, by omega⟩ = s ∧ e.actions ⟨h.1, by omega⟩ = a then 1 else 0) :=
    fun s => Finset.sum_comm
  simp_rw [h1]
  rw [Finset.sum_comm]
  calc ∑ h : Fin (H - 1), ∑ s : S, ∑ a : A,
          (if e.states ⟨h.1, by omega⟩ = s ∧ e.actions ⟨h.1, by omega⟩ = a then 1 else 0)
      = ∑ h : Fin (H - 1), (1 : ℕ) := by
        refine Finset.sum_congr rfl fun h _ => ?_
        have hs : ∀ s : S, ∑ a : A,
            (if e.states ⟨h.1, by omega⟩ = s ∧ e.actions ⟨h.1, by omega⟩ = a then 1 else 0) =
            if e.states ⟨h.1, by omega⟩ = s then 1 else 0 := by
          intro s
          by_cases hst : e.states ⟨h.1, by omega⟩ = s
          · simp [hst]
          · simp [hst]
        simp_rw [hs]
        simp
    _ = H - 1 := by simp

lemma sum_visitCount_eq {S A : Type} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] {H m : ℕ} (hist : Fin m → Episode S A H) :
    ∑ s : S, ∑ a : A, visitCount hist s a = m * (H - 1) := by
  unfold visitCount
  have h1 : ∀ s : S, ∑ a : A, ∑ j : Fin m, epVisits s a (hist j) =
      ∑ j : Fin m, ∑ a : A, epVisits s a (hist j) := fun s => Finset.sum_comm
  simp_rw [h1]
  rw [Finset.sum_comm]
  calc ∑ j : Fin m, ∑ s : S, ∑ a : A, epVisits s a (hist j)
      = ∑ j : Fin m, (H - 1) := Finset.sum_congr rfl fun j _ => sum_epVisits_eq_Hpred (hist j)
    _ = m * (H - 1) := by simp

lemma visitCount_le_mul {S A : Type} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] {H m : ℕ} (hist : Fin m → Episode S A H) (s : S) (a : A) :
    visitCount hist s a ≤ m * (H - 1) := by
  rw [← sum_visitCount_eq hist]
  have h1 : visitCount hist s a ≤ ∑ a' : A, visitCount hist s a' :=
    Finset.single_le_sum (f := fun a' => visitCount hist s a') (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ a)
  have h2 : ∑ a' : A, visitCount hist s a' ≤ ∑ s' : S, ∑ a' : A, visitCount hist s' a' :=
    Finset.single_le_sum (f := fun s' => ∑ a' : A, visitCount hist s' a')
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
  exact h1.trans h2

-- Realizability predicate and deterministic visit index for Lemma 1.
def isRealizable {S A : Type} {H K : ℕ} (hH : 0 < H) (x1 : S)
    (expl : ∀ k : ℕ, (Fin k → Episode S A H) → Policy S A H)
    (τ : Fin K → Episode S A H) : Prop :=
  ∀ k : Fin K,
    (τ k).states ⟨0, hH⟩ = x1 ∧
    ∀ h : Fin H, (τ k).actions h = expl k.1 (prefixTraj τ k.1 (le_of_lt k.2)) h ((τ k).states h)

lemma simTraj_isRealizable {S A : Type} [DecidableEq S] [DecidableEq A] {H K : ℕ}
    (hH : 0 < H) (x1 : S) (expl : ∀ k : ℕ, (Fin k → Episode S A H) → Policy S A H)
    (ω : Tape S A H K) :
    isRealizable hH x1 expl (simTraj x1 expl ω) := by
  intro k
  have hk1 : k.1 + 1 ≤ K := k.2
  have hpre : prefixTraj (simTraj x1 expl ω) (k.1 + 1) hk1 =
      (simTrajPrefix x1 expl ω (k.1 + 1)).1 :=
    simTrajPrefix_prefix x1 expl ω K (k.1 + 1) hk1
  have htk : simTraj x1 expl ω k = (simEpisode x1 (expl k.1 (simTrajPrefix x1 expl ω k.1).1)
      (simTrajPrefix x1 expl ω k.1).2 ω).1 := by
    have hev := congrFun hpre (Fin.last k.1)
    change simTraj x1 expl ω ⟨k.1, k.2⟩ = _ at hev
    rw [hev]
    simp only [simTrajPrefix, snocFun_last]
  have hprek : prefixTraj (simTraj x1 expl ω) k.1 (le_of_lt k.2) =
      (simTrajPrefix x1 expl ω k.1).1 :=
    simTrajPrefix_prefix x1 expl ω K k.1 (le_of_lt k.2)
  rw [htk, hprek]
  constructor
  · simp [simEpisode, simEpisodeStep]
  · intro h
    simp [simEpisode]

def priorVisits {S A : Type} [DecidableEq S] [DecidableEq A] {H K : ℕ}
    (τ : Fin K → Episode S A H) (k : Fin K) (h : Fin (H - 1)) (s : S) (a : A) : ℕ :=
  visitCount (prefixTraj τ k.1 (le_of_lt k.2)) s a +
    ∑ j : Fin (H - 1),
      if j.1 < h.1 then
        (if (τ k).states ⟨j.1, by omega⟩ = s ∧ (τ k).actions ⟨j.1, by omega⟩ = a then 1 else 0)
      else 0

lemma priorVisits_lt {S A : Type} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] {H K : ℕ}
    (τ : Fin K → Episode S A H) (k : Fin K) (h : Fin (H - 1)) (s : S) (a : A) :
    priorVisits τ k h s a < K * (H - 1) := by
  unfold priorVisits
  have h1 : visitCount (prefixTraj τ k.1 (le_of_lt k.2)) s a ≤ k.1 * (H - 1) :=
    visitCount_le_mul _ s a
  have h2 : (∑ j : Fin (H - 1),
      if j.1 < h.1 then
        (if (τ k).states ⟨j.1, by omega⟩ = s ∧ (τ k).actions ⟨j.1, by omega⟩ = a then 1 else 0)
      else 0) ≤ h.1 := by
    calc (∑ j : Fin (H - 1),
          if j.1 < h.1 then
            (if (τ k).states ⟨j.1, by omega⟩ = s ∧ (τ k).actions ⟨j.1, by omega⟩ = a then 1 else 0)
          else 0)
        ≤ ∑ j : Fin (H - 1), (if j.1 < h.1 then (1 : ℕ) else 0) :=
          Finset.sum_le_sum fun j _ => by split_ifs <;> omega
      _ = ∑ j ∈ Finset.range (H - 1), (if j < h.1 then (1 : ℕ) else 0) :=
          Fin.sum_univ_eq_sum_range (fun j => if j < h.1 then (1 : ℕ) else 0) (H - 1)
      _ = h.1 := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
            mul_one]
          have hfilt : (Finset.range (H - 1)).filter (· < h.1) = Finset.range h.1 := by
            ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [hfilt, Finset.card_range]
  have h3 : k.1 * (H - 1) + h.1 < K * (H - 1) := by
    have hle : k.1 + 1 ≤ K := k.2
    have hmul : (k.1 + 1) * (H - 1) ≤ K * (H - 1) := Nat.mul_le_mul_right (H - 1) hle
    have : k.1 * (H - 1) + h.1 < (k.1 + 1) * (H - 1) := by
      rw [Nat.add_mul, one_mul]
      exact Nat.add_lt_add_left h.2 _
    omega
  omega

def trajSlot {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A] {H K : ℕ}
    (τ : Fin K → Episode S A H) (p : Fin K × Fin (H - 1)) : TapeIdx S A H K :=
  let s := (τ p.1).states ⟨p.2.1, by omega⟩
  let a := (τ p.1).actions ⟨p.2.1, by omega⟩
  (s, a, ⟨priorVisits τ p.1 p.2 s a, priorVisits_lt τ p.1 p.2 s a⟩)

lemma visitCount_prefix_mono_add {S A : Type} [DecidableEq S] [DecidableEq A] {H K : ℕ}
    (τ : Fin K → Episode S A H) (s : S) (a : A)
    {m1 m2 : ℕ} (hm1 : m1 < m2) (hm2 : m2 ≤ K) :
    visitCount (prefixTraj τ m1 (by omega)) s a + epVisits s a (τ ⟨m1, by omega⟩) ≤
      visitCount (prefixTraj τ m2 hm2) s a := by
  have hsum : ∀ (m : ℕ) (hm : m ≤ K),
      visitCount (prefixTraj τ m hm) s a =
        ∑ j : Fin K, if j.1 < m then epVisits s a (τ j) else 0 := by
    intro m hm
    unfold visitCount
    have hL : (∑ j : Fin m, epVisits s a (prefixTraj τ m hm j)) =
        ∑ j ∈ Finset.range m, if hj : j < K then epVisits s a (τ ⟨j, hj⟩) else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dif_pos (lt_of_lt_of_le j.2 hm)]
      rfl
    have hR : (∑ j : Fin K, if j.1 < m then epVisits s a (τ j) else 0) =
        ∑ j ∈ Finset.range K, if hj : j < K then
          (if j < m then epVisits s a (τ ⟨j, hj⟩) else 0) else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dif_pos j.2]
    rw [hL, hR]
    have hsplit : (∑ j ∈ Finset.range K,
        if hj : j < K then (if j < m then epVisits s a (τ ⟨j, hj⟩) else 0) else 0) =
        ∑ j ∈ (Finset.range K).filter (· < m),
          if hj : j < K then epVisits s a (τ ⟨j, hj⟩) else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> rfl
    have hfilt : (Finset.range K).filter (· < m) = Finset.range m := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hsplit, hfilt]
  rw [hsum m1 (by omega), hsum m2 hm2]
  rw [← sum_fin_lt_succ (by omega : m1 < K) (fun j => epVisits s a (τ j))]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h1 : j.1 < m1 + 1
  · rw [if_pos h1, if_pos (by omega)]
  · rw [if_neg h1]; exact Nat.zero_le _

lemma priorVisits_strict_mono_lex {S A : Type} [DecidableEq S] [DecidableEq A] {H K : ℕ}
    (τ : Fin K → Episode S A H) (p1 p2 : Fin K × Fin (H - 1))
    (hs : (τ p1.1).states ⟨p1.2.1, by omega⟩ = (τ p2.1).states ⟨p2.2.1, by omega⟩)
    (ha : (τ p1.1).actions ⟨p1.2.1, by omega⟩ = (τ p2.1).actions ⟨p2.2.1, by omega⟩)
    (hlt : p1.1.1 < p2.1.1 ∨ (p1.1.1 = p2.1.1 ∧ p1.2.1 < p2.2.1)) :
    priorVisits τ p1.1 p1.2 ((τ p1.1).states ⟨p1.2.1, by omega⟩)
        ((τ p1.1).actions ⟨p1.2.1, by omega⟩) <
      priorVisits τ p2.1 p2.2 ((τ p2.1).states ⟨p2.2.1, by omega⟩)
        ((τ p2.1).actions ⟨p2.2.1, by omega⟩) := by
  set s := (τ p1.1).states ⟨p1.2.1, by omega⟩
  set a := (τ p1.1).actions ⟨p1.2.1, by omega⟩
  rw [← hs, ← ha]
  unfold priorVisits
  rcases hlt with hklt | ⟨hkeq, hhlt⟩
  · have hsplit := visitCount_prefix_mono_add τ s a hklt (le_of_lt p2.1.2)
    have hfin : (⟨p1.1.1, by omega⟩ : Fin K) = p1.1 := rfl
    rw [hfin] at hsplit
    have hadd1 : (∑ j : Fin (H - 1),
        if j.1 < p1.2.1 then
          (if (τ p1.1).states ⟨j.1, by omega⟩ = s ∧ (τ p1.1).actions ⟨j.1, by omega⟩ = a then 1 else 0)
        else 0) + 1 ≤ epVisits s a (τ p1.1) := by
      have hsucc := sum_fin_lt_succ p1.2.2
        (fun j : Fin (H - 1) =>
          if (τ p1.1).states ⟨j.1, by omega⟩ = s ∧ (τ p1.1).actions ⟨j.1, by omega⟩ = a then 1 else 0)
      have hcur : (if (τ p1.1).states ⟨p1.2.1, by omega⟩ = s ∧
          (τ p1.1).actions ⟨p1.2.1, by omega⟩ = a then (1 : ℕ) else 0) = 1 :=
        if_pos ⟨rfl, rfl⟩
      rw [hcur] at hsucc
      rw [← hsucc]
      unfold epVisits
      refine Finset.sum_le_sum fun j _ => by split_ifs <;> omega
    omega
  · have hkeq' : p1.1 = p2.1 := Fin.ext hkeq
    rw [hkeq']
    have hsucc := sum_fin_lt_succ p1.2.2
      (fun j : Fin (H - 1) =>
        if (τ p2.1).states ⟨j.1, by omega⟩ = s ∧ (τ p2.1).actions ⟨j.1, by omega⟩ = a then 1 else 0)
    have hcur : (if (τ p2.1).states ⟨p1.2.1, by omega⟩ = s ∧
        (τ p2.1).actions ⟨p1.2.1, by omega⟩ = a then (1 : ℕ) else 0) = 1 := by
      rw [← hkeq']; exact if_pos ⟨rfl, rfl⟩
    rw [hcur] at hsucc
    have hle : (∑ j : Fin (H - 1),
        if j.1 < p1.2.1 + 1 then
          (if (τ p2.1).states ⟨j.1, by omega⟩ = s ∧ (τ p2.1).actions ⟨j.1, by omega⟩ = a then 1 else 0)
        else 0) ≤
        ∑ j : Fin (H - 1),
          if j.1 < p2.2.1 then
            (if (τ p2.1).states ⟨j.1, by omega⟩ = s ∧ (τ p2.1).actions ⟨j.1, by omega⟩ = a then 1 else 0)
          else 0 := by
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases h1 : j.1 < p1.2.1 + 1
      · have h2 : j.1 < p2.2.1 := by omega
        rw [if_pos h1, if_pos h2]
      · rw [if_neg h1]; exact Nat.zero_le _
    omega

lemma trajSlot_injective {S A : Type} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] {H K : ℕ} (τ : Fin K → Episode S A H) :
    Function.Injective (trajSlot τ) := by
  intro p1 p2 heq
  unfold trajSlot at heq
  have hs : (τ p1.1).states ⟨p1.2.1, by omega⟩ = (τ p2.1).states ⟨p2.2.1, by omega⟩ :=
    congrArg Prod.fst heq
  have ha : (τ p1.1).actions ⟨p1.2.1, by omega⟩ = (τ p2.1).actions ⟨p2.2.1, by omega⟩ :=
    congrArg (fun x => x.2.1) heq
  have hv : priorVisits τ p1.1 p1.2 ((τ p1.1).states ⟨p1.2.1, by omega⟩)
      ((τ p1.1).actions ⟨p1.2.1, by omega⟩) =
      priorVisits τ p2.1 p2.2 ((τ p2.1).states ⟨p2.2.1, by omega⟩)
      ((τ p2.1).actions ⟨p2.2.1, by omega⟩) :=
    congrArg (fun x => x.2.2.1) heq
  by_contra hne
  have hord : (p1.1.1 < p2.1.1 ∨ (p1.1.1 = p2.1.1 ∧ p1.2.1 < p2.2.1)) ∨
              (p2.1.1 < p1.1.1 ∨ (p2.1.1 = p1.1.1 ∧ p2.2.1 < p1.2.1)) := by
    by_cases h1 : p1.1.1 = p2.1.1
    · by_cases h2 : p1.2.1 = p2.2.1
      · exfalso; apply hne
        exact Prod.ext (Fin.ext h1) (Fin.ext h2)
      · omega
    · omega
  rcases hord with h12 | h21
  · have hlt := priorVisits_strict_mono_lex τ p1 p2 hs ha h12
    omega
  · have hlt := priorVisits_strict_mono_lex τ p2 p1 hs.symm ha.symm h21
    omega

-- Fiber characterization of simTraj for a realizable trajectory τ.
lemma simTraj_eq_iff {S A : Type} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] {H K : ℕ} (hH : 0 < H) (x1 : S)
    (expl : ∀ k : ℕ, (Fin k → Episode S A H) → Policy S A H)
    {τ : Fin K → Episode S A H} (hreal : isRealizable hH x1 expl τ) (ω : Tape S A H K) :
    simTraj x1 expl ω = τ ↔
      ∀ p : Fin K × Fin (H - 1), ω (trajSlot τ p) = (τ p.1).states ⟨p.2.1 + 1, by omega⟩ := by
  constructor
  · intro hsim p
    rcases p with ⟨k, h⟩
    have hpreK : prefixTraj (simTraj x1 expl ω) k.1 (le_of_lt k.2) =
        (simTrajPrefix x1 expl ω k.1).1 :=
      simTrajPrefix_prefix x1 expl ω K k.1 (le_of_lt k.2)
    have hpreK1 : prefixTraj (simTraj x1 expl ω) (k.1 + 1) k.2 =
        (simTrajPrefix x1 expl ω (k.1 + 1)).1 :=
      simTrajPrefix_prefix x1 expl ω K (k.1 + 1) k.2
    have htk : τ k = (simEpisode x1 (expl k.1 (prefixTraj τ k.1 (le_of_lt k.2)))
        (simTrajPrefix x1 expl ω k.1).2 ω).1 := by
      have hev := congrFun hpreK1 (Fin.last k.1)
      change simTraj x1 expl ω ⟨k.1, k.2⟩ = _ at hev
      rw [← hsim, hev]
      simp only [simTrajPrefix, snocFun_last]
      rw [← hpreK, hsim]
    have hcnt : (simTrajPrefix x1 expl ω k.1).2 =
        visitCount (prefixTraj τ k.1 (le_of_lt k.2)) := by
      ext s a
      rw [simTrajPrefix_counter, ← hpreK, hsim]
    set πk := expl k.1 (prefixTraj τ k.1 (le_of_lt k.2))
    set ck := visitCount (prefixTraj τ k.1 (le_of_lt k.2))
    have hst : ∀ (j : ℕ) (hj : j < H), (τ k).states ⟨j, hj⟩ =
        (simEpisodeStep x1 πk ck ω j).1 := by
      intro j hj
      rw [htk, hcnt]
      rfl
    have hact : ∀ (j : ℕ) (hj : j < H), (τ k).actions ⟨j, hj⟩ =
        πk ⟨j, hj⟩ ((simEpisodeStep x1 πk ck ω j).1) := by
      intro j hj
      rw [htk, hcnt]
      rfl
    have hstep : (τ k).states ⟨h.1 + 1, by omega⟩ =
        tapeLookup x1 ω ((τ k).states ⟨h.1, by omega⟩) ((τ k).actions ⟨h.1, by omega⟩)
          ((simEpisodeStep x1 πk ck ω h.1).2 ((τ k).states ⟨h.1, by omega⟩)
            ((τ k).actions ⟨h.1, by omega⟩)) := by
      rw [hst (h.1 + 1) (by omega)]
      simp only [simEpisodeStep, dif_pos h.2]
      rw [hst h.1 (by omega), hact h.1 (by omega)]
    have hprior : (simEpisodeStep x1 πk ck ω h.1).2
        ((τ k).states ⟨h.1, by omega⟩) ((τ k).actions ⟨h.1, by omega⟩) =
        priorVisits τ k h ((τ k).states ⟨h.1, by omega⟩) ((τ k).actions ⟨h.1, by omega⟩) := by
      rw [simEpisodeStep_counter x1 πk ck ω h.1 (le_of_lt h.2)]
      unfold priorVisits
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hjlt : j.1 < h.1
      · rw [if_pos hjlt, if_pos hjlt, hst j.1 (by omega), hact j.1 (by omega)]
      · rw [if_neg hjlt, if_neg hjlt]
    rw [hprior] at hstep
    unfold tapeLookup at hstep
    rw [dif_pos (priorVisits_lt τ k h _ _)] at hstep
    unfold trajSlot
    exact hstep.symm
  · intro hω
    suffices hpref : ∀ m (hm : m ≤ K),
        (simTrajPrefix x1 expl ω m).1 = prefixTraj τ m hm by
      have hK := hpref K le_rfl
      simpa [simTraj, prefixTraj_self] using hK
    intro m
    induction m with
    | zero =>
      intro _
      ext j
      exact Fin.elim0 j
    | succ m ih =>
      intro hm
      have hmK : m < K := by omega
      have hih := ih (le_of_lt hmK)
      set k : Fin K := ⟨m, hmK⟩
      set πk := expl m (prefixTraj τ m (le_of_lt hmK))
      set ck := visitCount (prefixTraj τ m (le_of_lt hmK))
      have hcnt : (simTrajPrefix x1 expl ω m).2 = ck := by
        ext s a
        rw [simTrajPrefix_counter, hih]
      have hst : ∀ (j : ℕ) (hj : j < H), (simEpisodeStep x1 πk ck ω j).1 = (τ k).states ⟨j, hj⟩ := by
        intro j
        induction j using Nat.strong_induction_on with
        | h j ihj =>
          cases j with
          | zero =>
            intro hj
            simpa [simEpisodeStep] using (hreal k).1.symm
          | succ j =>
            intro hj
            have hjlt : j < H - 1 := by omega
            simp only [simEpisodeStep, dif_pos hjlt]
            have hstj : (simEpisodeStep x1 πk ck ω j).1 = (τ k).states ⟨j, by omega⟩ :=
              ihj j (Nat.lt_succ_self j) (by omega)
            have hactj : πk ⟨j, by omega⟩ ((τ k).states ⟨j, by omega⟩) =
                (τ k).actions ⟨j, by omega⟩ :=
              ((hreal k).2 ⟨j, by omega⟩).symm
            have hprior : (simEpisodeStep x1 πk ck ω j).2
                ((τ k).states ⟨j, by omega⟩) ((τ k).actions ⟨j, by omega⟩) =
                priorVisits τ k ⟨j, hjlt⟩ ((τ k).states ⟨j, by omega⟩)
                  ((τ k).actions ⟨j, by omega⟩) := by
              rw [simEpisodeStep_counter x1 πk ck ω j (le_of_lt hjlt)]
              unfold priorVisits
              congr 1
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases hilt : i.1 < j
              · rw [if_pos hilt, if_pos hilt]
                have hsti : (simEpisodeStep x1 πk ck ω i.1).1 = (τ k).states ⟨i.1, by omega⟩ :=
                  ihj i.1 (by omega) (by omega)
                have hacti : πk ⟨i.1, by omega⟩ ((τ k).states ⟨i.1, by omega⟩) =
                    (τ k).actions ⟨i.1, by omega⟩ :=
                  ((hreal k).2 ⟨i.1, by omega⟩).symm
                rw [hsti, hacti]
              · rw [if_neg hilt, if_neg hilt]
            rw [hstj, hactj, hprior]
            unfold tapeLookup
            rw [dif_pos (priorVisits_lt τ k ⟨j, hjlt⟩ _ _)]
            exact hω (k, ⟨j, hjlt⟩)
      have hep : (simEpisode x1 πk ck ω).1 = τ k := by
        cases hτk : τ k with
        | mk st act =>
          unfold simEpisode
          dsimp only
          have hsteq : (fun h : Fin H => (simEpisodeStep x1 πk ck ω h.1).1) = st := by
            ext h
            have := hst h.1 h.2
            simpa [hτk] using this
          have hacteq : (fun h : Fin H => πk h (simEpisodeStep x1 πk ck ω h.1).1) = act := by
            ext h
            have h1 := hst h.1 h.2
            have h2 := (hreal k).2 h
            rw [h1]
            simpa [hτk] using h2.symm
          rw [hsteq, hacteq]
      ext j
      simp only [simTrajPrefix, hih, hcnt, prefixTraj]
      change snocFun (prefixTraj τ m (le_of_lt hmK)) (simEpisode x1 πk ck ω).1 j =
        τ ⟨j.1, lt_of_lt_of_le j.2 hm⟩
      rw [hep]
      by_cases hj : j.1 < m
      · have h1 := snocFun_mk_lt (prefixTraj τ m (le_of_lt hmK)) (τ k) hj
        simpa [prefixTraj] using h1
      · have hjeq : j.1 = m := by omega
        have hjfin : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hjeq
        rw [hjfin, snocFun_mk_eq]

-- Lemma 1 (Random-Tape Realization): exact pushforward equality Φ_* P_tape = P_env.
theorem pushforward_simTraj_eq_envProb {S A : Type} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] {H K : ℕ} (hH : 0 < H) (P : Kernel S A) (x1 : S)
    (expl : ∀ k : ℕ, (Fin k → Episode S A H) → Policy S A H)
    (τ : Fin K → Episode S A H) :
    ∑ ω : Tape S A H K, (if simTraj x1 expl ω = τ then tapeProb P ω else 0) =
      envProb hH P x1 expl K τ := by
  by_cases hreal : isRealizable hH x1 expl τ
  · let U : Finset (TapeIdx S A H K) := Finset.univ.image (trajSlot τ)
    let val : TapeIdx S A H K → S := fun idx =>
      if h : ∃ p : Fin K × Fin (H - 1), trajSlot τ p = idx
      then (τ (Classical.choose h).1).states ⟨(Classical.choose h).2.1 + 1, by omega⟩
      else x1
    have hval_slot : ∀ p : Fin K × Fin (H - 1),
        val (trajSlot τ p) = (τ p.1).states ⟨p.2.1 + 1, by omega⟩ := by
      intro p
      have hex : ∃ q : Fin K × Fin (H - 1), trajSlot τ q = trajSlot τ p := ⟨p, rfl⟩
      simp only [val, dif_pos hex]
      have hch : Classical.choose hex = p := trajSlot_injective τ (Classical.choose_spec hex)
      simp [hch]
    have hfib : ∀ ω : Tape S A H K,
        (if simTraj x1 expl ω = τ then tapeProb P ω else 0) =
          if ∀ idx ∈ U, ω idx = val idx then tapeProb P ω else 0 := by
      intro ω
      have hiff : simTraj x1 expl ω = τ ↔ ∀ idx ∈ U, ω idx = val idx := by
        rw [simTraj_eq_iff hH x1 expl hreal ω]
        constructor
        · intro hall idx hidx
          rcases Finset.mem_image.mp hidx with ⟨p, _, rfl⟩
          rw [hval_slot p]
          exact hall p
        · intro hall p
          have h1 := hall (trajSlot τ p) (Finset.mem_image_of_mem _ (Finset.mem_univ p))
          rwa [hval_slot p] at h1
      by_cases hs : simTraj x1 expl ω = τ
      · rw [if_pos hs, if_pos (hiff.mp hs)]
      · rw [if_neg hs, if_neg (fun h => hs (hiff.mpr h))]
    simp_rw [hfib]
    unfold tapeProb
    rw [sum_prodWeight_eq_on_finset (fun idx : TapeIdx S A H K => P.prob idx.1 idx.2.1)
      (fun idx => P.sum_one idx.1 idx.2.1) U val]
    rw [Finset.prod_image (fun p1 _ p2 _ heq => trajSlot_injective τ heq)]
    have hval : ∀ p : Fin K × Fin (H - 1),
        P.prob (trajSlot τ p).1 (trajSlot τ p).2.1 (val (trajSlot τ p)) =
        P.prob ((τ p.1).states ⟨p.2.1, by omega⟩) ((τ p.1).actions ⟨p.2.1, by omega⟩)
          ((τ p.1).states ⟨p.2.1 + 1, by omega⟩) := by
      intro p
      rw [hval_slot p]
      rfl
    simp_rw [hval]
    rw [Fintype.prod_prod_type]
    unfold envProb envProbPrefix
    refine Finset.prod_congr rfl fun k _ => ?_
    unfold epProb
    rw [if_pos (hreal k)]
  · have hne : ∀ ω : Tape S A H K, simTraj x1 expl ω ≠ τ := by
      intro ω heq
      apply hreal
      rw [← heq]
      exact simTraj_isRealizable hH x1 expl ω
    have hlhs : ∑ ω : Tape S A H K, (if simTraj x1 expl ω = τ then tapeProb P ω else 0) = 0 := by
      simp [hne]
    rw [hlhs]
    unfold isRealizable at hreal
    push_neg at hreal
    rcases hreal with ⟨k0, hk0⟩
    symm
    unfold envProb envProbPrefix
    refine Finset.prod_eq_zero (Finset.mem_univ k0) ?_
    unfold epProb
    rw [if_neg]
    intro hcond
    rcases hk0 hcond.1 with ⟨h0, hne0⟩
    exact hne0 (hcond.2 h0)

theorem probSum_envProb_eq_tapeProb {S A : Type} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] {H K : ℕ} (hH : 0 < H) (P : Kernel S A) (x1 : S)
    (expl : ∀ k : ℕ, (Fin k → Episode S A H) → Policy S A H)
    (G : (Fin K → Episode S A H) → Prop) :
    probSum (envProb hH P x1 expl K) G =
      probSum (tapeProb P) (fun ω => G (simTraj x1 expl ω)) :=
  probSum_pushforward (tapeProb P) (envProb hH P x1 expl K) (simTraj x1 expl)
    (pushforward_simTraj_eq_envProb hH P x1 expl) G

-- Prefix empirical distribution Phat^(n) on tape ω.
def prefixEmpKernel {S A : Type} [Fintype S] [DecidableEq S] {H K : ℕ}
    (x1 : S) (ω : Tape S A H K) (n : ℕ) (hn : 1 ≤ n) : Kernel S A where
  prob s a s' :=
    (∑ j ∈ Finset.range n, if tapeLookup x1 ω s a j = s' then (1 : ℝ) else 0) / (n : ℝ)
  nonneg s a s' := by
    refine div_nonneg (Finset.sum_nonneg fun j _ => ?_) (Nat.cast_nonneg n)
    split_ifs <;> norm_num
  sum_one s a := by
    rw [← Finset.sum_div, Finset.sum_comm]
    have hinner : ∀ j ∈ Finset.range n,
        ∑ s' : S, (if tapeLookup x1 ω s a j = s' then (1 : ℝ) else 0) = 1 := by
      intro j _
      rw [Finset.sum_ite_eq Finset.univ (tapeLookup x1 ω s a j)]
      simp only [Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hnpos : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    exact div_self hnpos

lemma prefixEmpKernel_congr {S A : Type} [Fintype S] [DecidableEq S] {H K : ℕ}
    (x1 : S) (ω : Tape S A H K) {n1 n2 : ℕ} (h : n1 = n2) (h1 : 1 ≤ n1) (h2 : 1 ≤ n2) :
    prefixEmpKernel x1 ω n1 h1 = prefixEmpKernel x1 ω n2 h2 := by
  subst h; rfl

-- On simTrajPrefix m ω, empKernel agrees with prefixEmpKernel whenever visitCount ≥ 1.
lemma empKernel_simTrajPrefix_eq_prefixEmpKernel {S A : Type} [Fintype S] [DecidableEq S]
    [DecidableEq A] [Nonempty S] {H K : ℕ} (x1 : S)
    (expl : ∀ k : ℕ, (Fin k → Episode S A H) → Policy S A H)
    (ω : Tape S A H K) (m : ℕ) (s : S) (a : A)
    (hpos : 1 ≤ visitCount (simTrajPrefix x1 expl ω m).1 s a) (s' : S) :
    (empKernel (simTrajPrefix x1 expl ω m).1).prob s a s' =
      (prefixEmpKernel x1 ω (visitCount (simTrajPrefix x1 expl ω m).1 s a) hpos).prob s a s' := by
  simp only [empKernel, prefixEmpKernel, if_pos hpos]
  congr 1
  rw [simTrajPrefix_transCount_eq_tapePrefix x1 expl ω m s a s']
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

-- Section 9: Lemma 2 (Bernstein's Inequality on Finite i.i.d. Sums and Tape Prefixes)

def iidProb {S : Type} (p : S → ℝ) (n : ℕ) (y : Fin n → S) : ℝ :=
  ∏ j : Fin n, p (y j)

lemma factorial_ge_two_mul_three_pow : ∀ k : ℕ, 2 * 3 ^ k ≤ (k + 2).factorial := by
  intro k
  induction k with
  | zero => simp [Nat.factorial]
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ]
    have h3 : 3 ≤ k + 3 := by omega
    nlinarith

lemma exp_le_bernstein_pointwise {y M lam : ℝ}
    (hy : |y| ≤ M) (hlam : 0 < lam) (hlamM : lam * M < 3) :
    Real.exp (lam * y) ≤ 1 + lam * y + (lam ^ 2 * y ^ 2 / 2) / (1 - lam * M / 3) := by
  have hhas : HasSum (fun n : ℕ => (lam * y) ^ n / (n.factorial : ℝ)) (Real.exp (lam * y)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ℝ (lam * y)
  have htail : HasSum (fun k : ℕ => (lam * y) ^ (k + 2) / ((k + 2).factorial : ℝ))
      (Real.exp (lam * y) - 1 - lam * y) := by
    rw [hasSum_nat_add_iff (f := fun n : ℕ => (lam * y) ^ n / (n.factorial : ℝ)) 2]
    have hr : ∑ i ∈ Finset.range 2, (lam * y) ^ i / (i.factorial : ℝ) = 1 + lam * y := by
      simp [Finset.sum_range_succ, Nat.factorial]
    rw [hr]
    have heq : Real.exp (lam * y) - 1 - lam * y + (1 + lam * y) = Real.exp (lam * y) := by ring
    rw [heq]
    exact hhas
  set r := lam * M / 3
  have hM : 0 ≤ M := (abs_nonneg y).trans hy
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by unfold r; linarith
  have hgeom : HasSum (fun k : ℕ => (lam ^ 2 * y ^ 2 / 2) * r ^ k)
      ((lam ^ 2 * y ^ 2 / 2) / (1 - r)) := by
    rw [div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one hr0 hr1).mul_left (lam ^ 2 * y ^ 2 / 2)
  have hterm : ∀ k : ℕ, (lam * y) ^ (k + 2) / ((k + 2).factorial : ℝ) ≤
      (lam ^ 2 * y ^ 2 / 2) * r ^ k := by
    intro k
    have hfac_pos : (0 : ℝ) < ((k + 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (k + 2)
    have hfac_ge : (2 : ℝ) * (3 : ℝ) ^ k ≤ ((k + 2).factorial : ℝ) := by
      exact_mod_cast factorial_ge_two_mul_three_pow k
    have hnum_le : (lam * y) ^ (k + 2) ≤ lam ^ 2 * y ^ 2 * (lam * M) ^ k := by
      calc (lam * y) ^ (k + 2)
          ≤ |(lam * y) ^ (k + 2)| := le_abs_self _
        _ = |lam * y| ^ (k + 2) := abs_pow _ _
        _ = (lam * |y|) ^ (k + 2) := by rw [abs_mul, abs_of_pos hlam]
        _ = (lam * |y|) ^ 2 * (lam * |y|) ^ k := by rw [pow_add, mul_comm]
        _ = lam ^ 2 * y ^ 2 * (lam * |y|) ^ k := by rw [mul_pow, sq_abs]
        _ ≤ lam ^ 2 * y ^ 2 * (lam * M) ^ k := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hy hlam.le) k
    have hdiv : lam ^ 2 * y ^ 2 * (lam * M) ^ k / ((k + 2).factorial : ℝ) ≤
        lam ^ 2 * y ^ 2 * (lam * M) ^ k / (2 * 3 ^ k) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hfac_ge
    have hrhs : lam ^ 2 * y ^ 2 * (lam * M) ^ k / (2 * 3 ^ k) =
        (lam ^ 2 * y ^ 2 / 2) * r ^ k := by
      unfold r
      rw [div_pow]
      ring
    calc (lam * y) ^ (k + 2) / ((k + 2).factorial : ℝ)
        ≤ lam ^ 2 * y ^ 2 * (lam * M) ^ k / ((k + 2).factorial : ℝ) :=
          div_le_div_of_nonneg_right hnum_le hfac_pos.le
      _ ≤ lam ^ 2 * y ^ 2 * (lam * M) ^ k / (2 * 3 ^ k) := hdiv
      _ = (lam ^ 2 * y ^ 2 / 2) * r ^ k := hrhs
  have hle := hasSum_le hterm htail hgeom
  linarith

-- One-sided Bernstein bound on finite i.i.d. sums.
lemma bernstein_iid_one_sided {S : Type} [Fintype S]
    {p : S → ℝ} (hp0 : ∀ s, 0 ≤ p s) (hp1 : ∑ s : S, p s = 1)
    (Y : S → ℝ) (hmean : ∑ s : S, p s * Y s = 0)
    {M σ2 : ℝ} (hM : 0 < M) (hY : ∀ s, |Y s| ≤ M)
    (hvar : ∑ s : S, p s * (Y s) ^ 2 ≤ σ2)
    {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    probSum (iidProb p n) (fun y : Fin n → S => t ≤ (∑ j : Fin n, Y (y j)) / (n : ℝ)) ≤
      Real.exp (-((n : ℝ) * t ^ 2 / (2 * σ2 + (2 / 3) * M * t))) := by
  have hσ2 : 0 ≤ σ2 := (Finset.sum_nonneg fun s _ => mul_nonneg (hp0 s) (sq_nonneg _)).trans hvar
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  by_cases hσ0 : σ2 = 0
  · have hzero_sum : ∑ s : S, p s * (Y s) ^ 2 = 0 :=
      le_antisymm (hvar.trans (by linarith))
        (Finset.sum_nonneg fun s _ => mul_nonneg (hp0 s) (sq_nonneg _))
    have hsupp : ∀ s : S, p s ≠ 0 → Y s = 0 := by
      intro s hps
      have hle : p s * (Y s) ^ 2 ≤ ∑ s' : S, p s' * (Y s') ^ 2 :=
        Finset.single_le_sum (fun s' _ => mul_nonneg (hp0 s') (sq_nonneg _)) (Finset.mem_univ s)
      have hps_pos : 0 < p s := lt_of_le_of_ne (hp0 s) (Ne.symm hps)
      have hsq : (Y s) ^ 2 = 0 := by nlinarith [sq_nonneg (Y s)]
      exact sq_eq_zero_iff.mp hsq
    have hprob0 : probSum (iidProb p n)
        (fun y : Fin n → S => t ≤ (∑ j : Fin n, Y (y j)) / (n : ℝ)) = 0 := by
      classical
      unfold probSum
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hy : iidProb p n y = 0
      · split_ifs <;> simp [hy]
      · have hYj : ∀ j : Fin n, Y (y j) = 0 := by
          intro j
          apply hsupp (y j)
          intro h0
          apply hy
          exact Finset.prod_eq_zero (Finset.mem_univ j) h0
        have havg : (∑ j : Fin n, Y (y j)) / (n : ℝ) = 0 := by
          simp [hYj]
        rw [if_neg (by linarith)]
    rw [hprob0]
    exact (Real.exp_pos _).le
  · have hσ_pos : 0 < σ2 := lt_of_le_of_ne hσ2 (Ne.symm hσ0)
    set lam := t / (σ2 + M * t / 3)
    have hden_pos : 0 < σ2 + M * t / 3 := by positivity
    have hlam_pos : 0 < lam := div_pos ht hden_pos
    have hlamM : lam * M < 3 := by
      unfold lam
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
      nlinarith
    have h1sub : 1 - lam * M / 3 = σ2 / (σ2 + M * t / 3) := by
      unfold lam
      field_simp [hden_pos.ne']
      ring
    have hmgf1 : ∑ s : S, p s * Real.exp (lam * Y s) ≤
        Real.exp ((lam ^ 2 * σ2 / 2) / (1 - lam * M / 3)) := by
      have h1 : ∑ s : S, p s * Real.exp (lam * Y s) ≤
          ∑ s : S, p s * (1 + lam * Y s + (lam ^ 2 * (Y s) ^ 2 / 2) / (1 - lam * M / 3)) :=
        Finset.sum_le_sum fun s _ =>
          mul_le_mul_of_nonneg_left (exp_le_bernstein_pointwise (hY s) hlam_pos hlamM) (hp0 s)
      have h2 : ∑ s : S, p s * (1 + lam * Y s + (lam ^ 2 * (Y s) ^ 2 / 2) / (1 - lam * M / 3)) =
          1 + (lam ^ 2 / 2 / (1 - lam * M / 3)) * (∑ s : S, p s * (Y s) ^ 2) := by
        have hrew : ∀ s : S,
            p s * (1 + lam * Y s + (lam ^ 2 * (Y s) ^ 2 / 2) / (1 - lam * M / 3)) =
              p s + lam * (p s * Y s) + (lam ^ 2 / 2 / (1 - lam * M / 3)) * (p s * (Y s) ^ 2) := by
          intro s; ring
        simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hp1, hmean]
        ring
      have hden1 : 0 < 1 - lam * M / 3 := by linarith
      have h3 : 1 + (lam ^ 2 / 2 / (1 - lam * M / 3)) * (∑ s : S, p s * (Y s) ^ 2) ≤
          1 + (lam ^ 2 * σ2 / 2) / (1 - lam * M / 3) := by
        have hcoef : 0 ≤ lam ^ 2 / 2 / (1 - lam * M / 3) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hvar hcoef
        have hrhs : (lam ^ 2 / 2 / (1 - lam * M / 3)) * σ2 =
            (lam ^ 2 * σ2 / 2) / (1 - lam * M / 3) := by ring
        linarith
      calc ∑ s : S, p s * Real.exp (lam * Y s)
          ≤ 1 + (lam ^ 2 * σ2 / 2) / (1 - lam * M / 3) := by linarith
        _ ≤ Real.exp ((lam ^ 2 * σ2 / 2) / (1 - lam * M / 3)) := by
            linarith [Real.add_one_le_exp ((lam ^ 2 * σ2 / 2) / (1 - lam * M / 3))]
    have hw0 : ∀ y : Fin n → S, 0 ≤ iidProb p n y :=
      fun y => Finset.prod_nonneg fun j _ => hp0 (y j)
    let Mexp : (Fin n → S) → ℝ := fun y => Real.exp (lam * ∑ j : Fin n, Y (y j))
    have hmono : probSum (iidProb p n)
        (fun y : Fin n → S => t ≤ (∑ j : Fin n, Y (y j)) / (n : ℝ)) ≤
        probSum (iidProb p n)
          (fun y : Fin n → S => Real.exp (lam * (n : ℝ) * t) ≤ Mexp y) := by
      refine probSum_mono hw0 fun y hy => ?_
      apply Real.exp_le_exp.mpr
      have hle : (n : ℝ) * t ≤ ∑ j : Fin n, Y (y j) := by
        rw [le_div_iff₀ hn_pos] at hy; linarith
      nlinarith
    have hmarkov := probSum_markov hw0 Mexp
      (fun y => (Real.exp_pos (lam * ∑ j : Fin n, Y (y j))).le)
      (Real.exp_pos (lam * (n : ℝ) * t))
    have hexp_prod : expectSum (iidProb p n) Mexp =
        (∑ s : S, p s * Real.exp (lam * Y s)) ^ n := by
      unfold expectSum iidProb Mexp
      have hterm : ∀ y : Fin n → S,
          (∏ j : Fin n, p (y j)) * Real.exp (lam * ∑ j : Fin n, Y (y j)) =
            ∏ j : Fin n, (p (y j) * Real.exp (lam * Y (y j))) := by
        intro y
        rw [Finset.mul_sum, Real.exp_sum, Finset.prod_mul_distrib]
      simp_rw [hterm]
      rw [← Fintype.prod_sum (fun (_ : Fin n) (s : S) => p s * Real.exp (lam * Y s))]
      simp
    have hexp_le : (∑ s : S, p s * Real.exp (lam * Y s)) ^ n ≤
        Real.exp ((n : ℝ) * ((lam ^ 2 * σ2 / 2) / (1 - lam * M / 3))) := by
      calc (∑ s : S, p s * Real.exp (lam * Y s)) ^ n
          ≤ (Real.exp ((lam ^ 2 * σ2 / 2) / (1 - lam * M / 3))) ^ n :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun s _ => mul_nonneg (hp0 s) (Real.exp_pos _).le)
              hmgf1 n
        _ = Real.exp ((n : ℝ) * ((lam ^ 2 * σ2 / 2) / (1 - lam * M / 3))) := by
            rw [← Real.exp_nat_mul]
    have halg : (n : ℝ) * ((lam ^ 2 * σ2 / 2) / (1 - lam * M / 3)) - lam * (n : ℝ) * t =
        -((n : ℝ) * t ^ 2 / (2 * σ2 + (2 / 3) * M * t)) := by
      rw [h1sub]
      unfold lam
      have h2den : 2 * σ2 + 2 / 3 * M * t ≠ 0 := by positivity
      field_simp [hden_pos.ne', hσ_pos.ne', h2den]
      ring
    calc probSum (iidProb p n) (fun y : Fin n → S => t ≤ (∑ j : Fin n, Y (y j)) / (n : ℝ))
        ≤ expectSum (iidProb p n) Mexp / Real.exp (lam * (n : ℝ) * t) := hmono.trans hmarkov
      _ ≤ Real.exp ((n : ℝ) * ((lam ^ 2 * σ2 / 2) / (1 - lam * M / 3))) /
            Real.exp (lam * (n : ℝ) * t) := by
          rw [hexp_prod]
          exact div_le_div_of_nonneg_right hexp_le (Real.exp_pos _).le
      _ = Real.exp (-((n : ℝ) * t ^ 2 / (2 * σ2 + (2 / 3) * M * t))) := by
          rw [← Real.exp_sub, halg]

-- Lemma 2 (Bernstein's Inequality, two-sided) on finite i.i.d. sums.
theorem bernstein_iid {S : Type} [Fintype S]
    {p : S → ℝ} (hp0 : ∀ s, 0 ≤ p s) (hp1 : ∑ s : S, p s = 1)
    (Z : S → ℝ) {M σ2 : ℝ} (hM : 0 < M)
    (hZ : ∀ s, |Z s - ∑ s' : S, p s' * Z s'| ≤ M)
    (hvar : ∑ s : S, p s * (Z s - ∑ s' : S, p s' * Z s') ^ 2 ≤ σ2)
    {n : ℕ} (hn : 1 ≤ n) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    probSum (iidProb p n)
      (fun y : Fin n → S =>
        Real.sqrt (2 * σ2 * ℓ / (n : ℝ)) + 2 * M * ℓ / (3 * (n : ℝ)) ≤
          |(∑ j : Fin n, Z (y j)) / (n : ℝ) - ∑ s' : S, p s' * Z s'|) ≤
      2 * Real.exp (-ℓ) := by
  set μ := ∑ s' : S, p s' * Z s'
  set Y : S → ℝ := fun s => Z s - μ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hσ2 : 0 ≤ σ2 :=
    (Finset.sum_nonneg fun s _ => mul_nonneg (hp0 s) (sq_nonneg _)).trans hvar
  set t := Real.sqrt (2 * σ2 * ℓ / (n : ℝ)) + 2 * M * ℓ / (3 * (n : ℝ))
  have ht : 0 < t := by
    have h1 : 0 ≤ Real.sqrt (2 * σ2 * ℓ / (n : ℝ)) := Real.sqrt_nonneg _
    have h2 : 0 < 2 * M * ℓ / (3 * (n : ℝ)) := by positivity
    linarith
  have hmeanY : ∑ s : S, p s * Y s = 0 := by
    unfold Y
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul]
    exact sub_self μ
  have hmeanNegY : ∑ s : S, p s * (-Y s) = 0 := by
    simp [mul_neg, Finset.sum_neg_distrib, hmeanY]
  have hvarNegY : ∑ s : S, p s * (-Y s) ^ 2 ≤ σ2 := by
    simpa [neg_sq] using hvar
  have hYneg : ∀ s, |-Y s| ≤ M := fun s => by simpa [abs_neg] using hZ s
  have hw0 : ∀ y : Fin n → S, 0 ≤ iidProb p n y :=
    fun y => Finset.prod_nonneg fun j _ => hp0 (y j)
  have hsplit : probSum (iidProb p n)
      (fun y => t ≤ |(∑ j : Fin n, Z (y j)) / (n : ℝ) - μ|) ≤
      probSum (iidProb p n) (fun y => t ≤ (∑ j : Fin n, Y (y j)) / (n : ℝ)) +
      probSum (iidProb p n) (fun y => t ≤ (∑ j : Fin n, (-Y (y j))) / (n : ℝ)) := by
    have hsub : ∀ y : Fin n → S,
        t ≤ |(∑ j : Fin n, Z (y j)) / (n : ℝ) - μ| →
          t ≤ (∑ j : Fin n, Y (y j)) / (n : ℝ) ∨
          t ≤ (∑ j : Fin n, (-Y (y j))) / (n : ℝ) := by
      intro y hy
      have havg : (∑ j : Fin n, Z (y j)) / (n : ℝ) - μ =
          (∑ j : Fin n, Y (y j)) / (n : ℝ) := by
        unfold Y
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, sub_div, mul_div_cancel_left₀ μ hn_pos.ne']
      have hnegavg : (∑ j : Fin n, (-Y (y j))) / (n : ℝ) =
          -((∑ j : Fin n, Y (y j)) / (n : ℝ)) := by
        rw [Finset.sum_neg_distrib, neg_div]
      rw [havg] at hy
      rw [hnegavg]
      exact le_abs.mp hy
    exact (probSum_mono hw0 hsub).trans (probSum_or_le hw0 _ _)
  have hpos_tail := bernstein_iid_one_sided hp0 hp1 Y hmeanY hM hZ hvar hn ht
  have hneg_tail := bernstein_iid_one_sided hp0 hp1 (fun s => -Y s) hmeanNegY hM hYneg hvarNegY hn ht
  have hden_pos : 0 < 2 * σ2 + (2 / 3) * M * t := by positivity
  have hexp_ge : ℓ ≤ (n : ℝ) * t ^ 2 / (2 * σ2 + (2 / 3) * M * t) := by
    rw [le_div_iff₀ hden_pos]
    set a := Real.sqrt (2 * σ2 * ℓ / (n : ℝ))
    set b := 2 * M * ℓ / (3 * (n : ℝ))
    have ha0 : 0 ≤ a := Real.sqrt_nonneg _
    have hb0 : 0 ≤ b := by positivity
    have ha2 : a ^ 2 = 2 * σ2 * ℓ / (n : ℝ) := Real.sq_sqrt (by positivity)
    have hnt2 : (n : ℝ) * t ^ 2 = 2 * σ2 * ℓ + 2 * (n : ℝ) * a * b + (n : ℝ) * b ^ 2 := by
      have ht_eq : t = a + b := rfl
      rw [ht_eq]
      have h1 : (n : ℝ) * a ^ 2 = 2 * σ2 * ℓ := by
        rw [ha2]; field_simp [hn_pos.ne']
      nlinarith
    have hnb : (n : ℝ) * b = (2 / 3) * M * ℓ := by
      unfold b; field_simp [hn_pos.ne']
    have htarget : ℓ * (2 * σ2 + (2 / 3) * M * t) =
        2 * σ2 * ℓ + (n : ℝ) * a * b + (n : ℝ) * b ^ 2 := by
      have ht_eq : t = a + b := rfl
      rw [ht_eq]
      nlinarith
    have hab : 0 ≤ (n : ℝ) * a * b := by positivity
    linarith
  have hexp_le : Real.exp (-((n : ℝ) * t ^ 2 / (2 * σ2 + (2 / 3) * M * t))) ≤ Real.exp (-ℓ) :=
    Real.exp_le_exp.mpr (by linarith)
  linarith

-- Lift Bernstein's inequality directly to prefixEmpKernel on the tape space.
lemma bernstein_tape_prefix {S A : Type} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] {H K : ℕ}
    (x1 : S) (P : Kernel S A) (s : S) (a : A)
    {n : ℕ} (hn1 : 1 ≤ n) (hnK : n ≤ K * (H - 1))
    (Z : S → ℝ) {M σ2 : ℝ} (hM : 0 < M)
    (hZ : ∀ s', |Z s' - kernelApply P Z s a| ≤ M)
    (hvar : kernelVar P Z s a ≤ σ2)
    {ℓ : ℝ} (hℓ : 0 < ℓ) :
    probSum (tapeProb P)
      (fun ω : Tape S A H K =>
        Real.sqrt (2 * σ2 * ℓ / (n : ℝ)) + 2 * M * ℓ / (3 * (n : ℝ)) ≤
          |kernelApply (prefixEmpKernel x1 ω n hn1) Z s a - kernelApply P Z s a|) ≤
      2 * Real.exp (-ℓ) := by
  let proj : Tape S A H K → (Fin n → S) :=
    fun ω j => ω (s, a, ⟨j.1, lt_of_lt_of_le j.2 hnK⟩)
  have hpush : ∀ y : Fin n → S,
      ∑ ω : Tape S A H K, (if proj ω = y then tapeProb P ω else 0) =
        iidProb (P.prob s a) n y := by
    intro y
    let idxOf : Fin n → TapeIdx S A H K := fun j => (s, a, ⟨j.1, lt_of_lt_of_le j.2 hnK⟩)
    have hinj : Function.Injective idxOf := by
      intro j1 j2 h
      exact Fin.ext (congrArg (fun x => x.2.2.1) h)
    let U : Finset (TapeIdx S A H K) := Finset.univ.image idxOf
    let val : TapeIdx S A H K → S := fun idx =>
      if h : ∃ j : Fin n, idxOf j = idx then y (Classical.choose h) else x1
    have hval_idx : ∀ j : Fin n, val (idxOf j) = y j := by
      intro j
      have hex : ∃ j' : Fin n, idxOf j' = idxOf j := ⟨j, rfl⟩
      simp only [val, dif_pos hex]
      have hch : Classical.choose hex = j := hinj (Classical.choose_spec hex)
      rw [hch]
    have hiff : ∀ ω : Tape S A H K,
        proj ω = y ↔ ∀ idx ∈ U, ω idx = val idx := by
      intro ω
      constructor
      · intro hpy idx hidx
        rcases Finset.mem_image.mp hidx with ⟨j, _, rfl⟩
        rw [hval_idx j, ← hpy]
      · intro hall
        ext j
        have h1 := hall (idxOf j) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
        rw [hval_idx j] at h1
        exact h1
    have hrew : ∀ ω : Tape S A H K,
        (if proj ω = y then tapeProb P ω else 0) =
          if ∀ idx ∈ U, ω idx = val idx then tapeProb P ω else 0 := by
      intro ω
      by_cases h : proj ω = y
      · rw [if_pos h, if_pos ((hiff ω).mp h)]
      · rw [if_neg h, if_neg (fun h' => h ((hiff ω).mpr h'))]
    simp_rw [hrew]
    unfold tapeProb
    rw [sum_prodWeight_eq_on_finset (fun idx : TapeIdx S A H K => P.prob idx.1 idx.2.1)
      (fun idx => P.sum_one idx.1 idx.2.1) U val]
    rw [Finset.prod_image (fun j1 _ j2 _ h => hinj h)]
    unfold iidProb
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hval_idx j]
  have hker' : ∀ ω : Tape S A H K,
      kernelApply (prefixEmpKernel x1 ω n hn1) Z s a =
        (∑ j : Fin n, Z (proj ω j)) / (n : ℝ) := by
    intro ω
    unfold kernelApply prefixEmpKernel
    dsimp only
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hterm : ∀ s' : S,
        (if tapeLookup x1 ω s a j.1 = s' then (1 : ℝ) else 0) * Z s' =
          if tapeLookup x1 ω s a j.1 = s' then Z s' else 0 := by
      intro s'; split_ifs <;> ring
    simp_rw [hterm]
    rw [Finset.sum_ite_eq Finset.univ (tapeLookup x1 ω s a j.1)]
    simp only [Finset.mem_univ, ↓reduceIte]
    unfold tapeLookup proj
    rw [dif_pos (lt_of_lt_of_le j.2 hnK)]
  have hG := probSum_pushforward (tapeProb P) (iidProb (P.prob s a) n) proj hpush
    (fun y => Real.sqrt (2 * σ2 * ℓ / (n : ℝ)) + 2 * M * ℓ / (3 * (n : ℝ)) ≤
      |(∑ j : Fin n, Z (y j)) / (n : ℝ) - kernelApply P Z s a|)
  have heq_ev : probSum (tapeProb P)
      (fun ω : Tape S A H K => Real.sqrt (2 * σ2 * ℓ / (n : ℝ)) + 2 * M * ℓ / (3 * (n : ℝ)) ≤
        |kernelApply (prefixEmpKernel x1 ω n hn1) Z s a - kernelApply P Z s a|) =
      probSum (tapeProb P)
        (fun ω : Tape S A H K => Real.sqrt (2 * σ2 * ℓ / (n : ℝ)) + 2 * M * ℓ / (3 * (n : ℝ)) ≤
          |(∑ j : Fin n, Z (proj ω j)) / (n : ℝ) - kernelApply P Z s a|) := by
    congr 1; ext ω; rw [hker' ω]
  rw [heq_ev, ← hG]
  exact bernstein_iid (P.nonneg s a) (P.sum_one s a) Z hM hZ hvar hn1 hℓ

-- Section 10: Lemma 3 (Supermartingale Lower-Tail Bound for Visit Counts)

def cumAggOcc {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A] {H : ℕ}
    (P : Kernel S A) (x1 : S) (expl : ∀ k : ℕ, (Fin k → Episode S A H) → Policy S A H)
    (m : ℕ) (τ : Fin m → Episode S A H) (s : S) (a : A) : ℝ :=
  ∑ j : Fin m, aggOcc P x1 (expl j.1 (prefixTraj τ j.1 (le_of_lt j.2))) s a

lemma cumAggOcc_snocFun {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    {H : ℕ} (P : Kernel S A) (x1 : S)
    (expl : ∀ k : ℕ, (Fin k → Episode S A H) → Policy S A H)
    (m : ℕ) (τ : Fin m → Episode S A H) (e : Episode S A H) (s : S) (a : A) :
    cumAggOcc P x1 expl (m + 1) (snocFun τ e) s a =
      cumAggOcc P x1 expl m τ s a + aggOcc P x1 (expl m τ) s a := by
  unfold cumAggOcc
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hp : prefixTraj (snocFun τ e) (Fin.castSucc j).1 (le_of_lt (Fin.castSucc j).2) =
        prefixTraj τ j.1 (le_of_lt j.2) := prefixTraj_snocFun τ e j.1 (le_of_lt j.2)
    rw [hp]
    rfl
  · have hp : prefixTraj (snocFun τ e) (Fin.last m).1 (le_of_lt (Fin.last m).2) = τ := by
      have := prefixTraj_snocFun τ e m le_rfl
      simpa [prefixTraj_self] using this
    rw [hp]
    rfl

lemma exp_neg_log_two_mul_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (-(Real.log 2) * x) ≤ 1 - (1 / 2) * x := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-Real.log 2))
    (by linarith : 0 ≤ 1 - x) hx0 (by ring : (1 - x) + x = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, Real.exp_neg,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hconv
  have hlhs : x * -Real.log 2 = -(Real.log 2) * x := by ring
  rw [hlhs] at hconv
  linarith

lemma log_two_lt_one : Real.log 2 < 1 := by
  have h2lt : (2 : ℝ) < Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (x := 1) (by norm_num) 3
    have hval : ∑ i ∈ Finset.range 3, (1 : ℝ) ^ i / (i.factorial : ℝ) = 5 / 2 := by
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    linarith
  calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) h2lt
    _ = 1 := Real.log_exp 1

lemma supermartingale_step_le_one {S A : Type} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] {H : ℕ} (hH : 2 ≤ H)
    (P : Kernel S A) (x1 : S) (π : Policy S A H) (s : S) (a : A) :
    ∑ e : Episode S A H, epProb (by omega : 0 < H) P x1 π e *
      Real.exp ((1 / 2) * (aggOcc P x1 π s a / ((H - 1 : ℕ) : ℝ)) -
        Real.log 2 * ((epVisits s a e : ℝ) / ((H - 1 : ℕ) : ℝ))) ≤ 1 := by
  set H' : ℝ := ((H - 1 : ℕ) : ℝ)
  have hH'_pos : 0 < H' := by
    unfold H'; exact_mod_cast (by omega : 0 < H - 1)
  set μ := aggOcc P x1 π s a / H'
  have hXle : ∀ e : Episode S A H, (epVisits s a e : ℝ) / H' ≤ 1 := by
    intro e
    rw [div_le_one hH'_pos]
    unfold epVisits H'
    have hnat : ∑ h : Fin (H - 1),
        (if e.states ⟨h.1, by omega⟩ = s ∧ e.actions ⟨h.1, by omega⟩ = a then 1 else 0) ≤ H - 1 := by
      calc ∑ h : Fin (H - 1),
              (if e.states ⟨h.1, by omega⟩ = s ∧ e.actions ⟨h.1, by omega⟩ = a then 1 else 0)
          ≤ ∑ _h : Fin (H - 1), (1 : ℕ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
        _ = H - 1 := by simp
    exact_mod_cast hnat
  have hstep1 : ∑ e : Episode S A H, epProb (by omega : 0 < H) P x1 π e *
      Real.exp (-(Real.log 2) * ((epVisits s a e : ℝ) / H')) ≤ 1 - (1 / 2) * μ := by
    calc ∑ e : Episode S A H, epProb (by omega : 0 < H) P x1 π e *
            Real.exp (-(Real.log 2) * ((epVisits s a e : ℝ) / H'))
        ≤ ∑ e : Episode S A H, epProb (by omega : 0 < H) P x1 π e *
            (1 - (1 / 2) * ((epVisits s a e : ℝ) / H')) := by
          refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
            (exp_neg_log_two_mul_le (by positivity) (hXle e)) (epProb_nonneg _ _ _ _ _)
      _ = (∑ e : Episode S A H, epProb (by omega : 0 < H) P x1 π e) -
          (1 / 2) * ((∑ e : Episode S A H, epProb (by omega : 0 < H) P x1 π e *
            (epVisits s a e : ℝ)) / H') := by
          have hrew : ∀ e : Episode S A H,
              epProb (by omega : 0 < H) P x1 π e *
                (1 - (1 / 2) * ((epVisits s a e : ℝ) / H')) =
              epProb (by omega : 0 < H) P x1 π e -
                (1 / 2) * ((epProb (by omega : 0 < H) P x1 π e * (epVisits s a e : ℝ)) / H') := by
            intro e; ring
          simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]
      _ = 1 - (1 / 2) * μ := by
          rw [sum_epProb_eq_one, epVisits_expectation_eq_aggOcc]
  have hstep2 : 1 - (1 / 2) * μ ≤ Real.exp (-(1 / 2) * μ) := by
    linarith [Real.add_one_le_exp (-(1 / 2) * μ)]
  have hmul : Real.exp ((1 / 2) * μ) *
      (∑ e : Episode S A H, epProb (by omega : 0 < H) P x1 π e *
        Real.exp (-(Real.log 2) * ((epVisits s a e : ℝ) / H'))) ≤ 1 := by
    calc Real.exp ((1 / 2) * μ) *
            (∑ e : Episode S A H, epProb (by omega : 0 < H) P x1 π e *
              Real.exp (-(Real.log 2) * ((epVisits s a e : ℝ) / H')))
        ≤ Real.exp ((1 / 2) * μ) * Real.exp (-(1 / 2) * μ) :=
          mul_le_mul_of_nonneg_left (hstep1.trans hstep2) (Real.exp_pos _).le
      _ = 1 := by
          rw [← Real.exp_add]
          have : (1 / 2) * μ + -(1 / 2) * μ = 0 := by ring
          rw [this, Real.exp_zero]
  rw [Finset.mul_sum] at hmul
  refine le_trans ?_ hmul
  refine le_of_eq (Finset.sum_congr rfl fun e _ => ?_)
  have hexp : Real.exp ((1 / 2) * μ - Real.log 2 * ((epVisits s a e : ℝ) / H')) =
      Real.exp ((1 / 2) * μ) * Real.exp (-(Real.log 2) * ((epVisits s a e : ℝ) / H')) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]; ring

lemma supermartingale_expect_le_one {S A : Type} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] {H : ℕ} (hH : 2 ≤ H)
    (P : Kernel S A) (x1 : S)
    (expl : ∀ k : ℕ, (Fin k → Episode S A H) → Policy S A H) (s : S) (a : A) :
    ∀ m : ℕ,
      ∑ τ : Fin m → Episode S A H,
        envProbPrefix (by omega : 0 < H) P x1 expl m τ *
          Real.exp ((1 / 2) * (cumAggOcc P x1 expl m τ s a / ((H - 1 : ℕ) : ℝ)) -
            Real.log 2 * ((visitCount τ s a : ℝ) / ((H - 1 : ℕ) : ℝ))) ≤ 1 := by
  intro m
  induction m with
  | zero =>
    simp [envProbPrefix, cumAggOcc, visitCount]
  | succ m ih =>
    set H' : ℝ := ((H - 1 : ℕ) : ℝ)
    have hdecomp : ∀ τ : Fin (m + 1) → Episode S A H,
        Real.exp ((1 / 2) * (cumAggOcc P x1 expl (m + 1) τ s a / H') -
          Real.log 2 * ((visitCount τ s a : ℝ) / H')) =
        Real.exp ((1 / 2) * (cumAggOcc P x1 expl m (Fin.init τ) s a / H') -
          Real.log 2 * ((visitCount (Fin.init τ) s a : ℝ) / H')) *
        Real.exp ((1 / 2) * (aggOcc P x1 (expl m (Fin.init τ)) s a / H') -
          Real.log 2 * ((epVisits s a (τ (Fin.last m)) : ℝ) / H')) := by
      intro τ
      rw [← Real.exp_add]
      congr 1
      have hτ : τ = snocFun (Fin.init τ) (τ (Fin.last m)) := (snocFun_init_self τ).symm
      conv_lhs => rw [hτ]
      rw [cumAggOcc_snocFun, visitCount_snocFun]
      push_cast
      ring
    simp_rw [hdecomp]
    rw [sum_envProbPrefix_succ (by omega : 0 < H) P x1 expl m
      (fun τ0 e =>
        Real.exp ((1 / 2) * (cumAggOcc P x1 expl m τ0 s a / H') -
          Real.log 2 * ((visitCount τ0 s a : ℝ) / H')) *
        Real.exp ((1 / 2) * (aggOcc P x1 (expl m τ0) s a / H') -
          Real.log 2 * ((epVisits s a e : ℝ) / H')))]
    calc ∑ τ0 : Fin m → Episode S A H,
          envProbPrefix (by omega : 0 < H) P x1 expl m τ0 *
            ∑ e : Episode S A H, epProb (by omega : 0 < H) P x1 (expl m τ0) e *
              (Real.exp ((1 / 2) * (cumAggOcc P x1 expl m τ0 s a / H') -
                Real.log 2 * ((visitCount τ0 s a : ℝ) / H')) *
              Real.exp ((1 / 2) * (aggOcc P x1 (expl m τ0) s a / H') -
                Real.log 2 * ((epVisits s a e : ℝ) / H')))
        = ∑ τ0 : Fin m → Episode S A H,
            (envProbPrefix (by omega : 0 < H) P x1 expl m τ0 *
              Real.exp ((1 / 2) * (cumAggOcc P x1 expl m τ0 s a / H') -
                Real.log 2 * ((visitCount τ0 s a : ℝ) / H'))) *
            (∑ e : Episode S A H, epProb (by omega : 0 < H) P x1 (expl m τ0) e *
              Real.exp ((1 / 2) * (aggOcc P x1 (expl m τ0) s a / H') -
                Real.log 2 * ((epVisits s a e : ℝ) / H'))) := by
          refine Finset.sum_congr rfl fun τ0 _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => by ring
      _ ≤ ∑ τ0 : Fin m → Episode S A H,
            (envProbPrefix (by omega : 0 < H) P x1 expl m τ0 *
              Real.exp ((1 / 2) * (cumAggOcc P x1 expl m τ0 s a / H') -
                Real.log 2 * ((visitCount τ0 s a : ℝ) / H'))) * 1 := by
          refine Finset.sum_le_sum fun τ0 _ => mul_le_mul_of_nonneg_left
            (supermartingale_step_le_one hH P x1 (expl m τ0) s a)
            (mul_nonneg (envProbPrefix_nonneg _ _ _ _ _ _) (Real.exp_pos _).le)
      _ ≤ 1 := by simpa only [mul_one] using ih

-- Lemma 3 (Supermartingale Lower-Tail Bound for Visit Counts).
theorem supermartingale_visit_tail {S A : Type} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] {H K : ℕ} (hH : 2 ≤ H)
    (P : Kernel S A) (x1 : S)
    (expl : ∀ k : ℕ, (Fin k → Episode S A H) → Policy S A H)
    (s : S) (a : A) {m : ℕ} (hm : m ≤ K) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    probSum (envProb (by omega : 0 < H) P x1 expl K)
      (fun τ => 2 * (visitCount (prefixTraj τ m hm) s a : ℝ) +
        2 * ((H - 1 : ℕ) : ℝ) * ℓ < cumAggOcc P x1 expl m (prefixTraj τ m hm) s a) ≤
      Real.exp (-ℓ) := by
  set H' : ℝ := ((H - 1 : ℕ) : ℝ)
  have hH'_pos : 0 < H' := by unfold H'; exact_mod_cast (by omega : 0 < H - 1)
  let M : (Fin K → Episode S A H) → ℝ := fun τ =>
    Real.exp ((1 / 2) * (cumAggOcc P x1 expl m (prefixTraj τ m hm) s a / H') -
      Real.log 2 * ((visitCount (prefixTraj τ m hm) s a : ℝ) / H'))
  have hmono : probSum (envProb (by omega : 0 < H) P x1 expl K)
      (fun τ => 2 * (visitCount (prefixTraj τ m hm) s a : ℝ) + 2 * H' * ℓ <
        cumAggOcc P x1 expl m (prefixTraj τ m hm) s a) ≤
      probSum (envProb (by omega : 0 < H) P x1 expl K) (fun τ => Real.exp ℓ ≤ M τ) := by
    refine probSum_mono (envProb_nonneg _ _ _ _ _) fun τ hτ => ?_
    apply Real.exp_le_exp.mpr
    have hlog2 : Real.log 2 < 1 := log_two_lt_one
    have hN0 : (0 : ℝ) ≤ (visitCount (prefixTraj τ m hm) s a : ℝ) := Nat.cast_nonneg _
    have hmul : 2 * Real.log 2 * (visitCount (prefixTraj τ m hm) s a : ℝ) ≤
        2 * (visitCount (prefixTraj τ m hm) s a : ℝ) := by nlinarith
    have hlt : 2 * Real.log 2 * (visitCount (prefixTraj τ m hm) s a : ℝ) + 2 * H' * ℓ <
        cumAggOcc P x1 expl m (prefixTraj τ m hm) s a := by linarith
    have hdiv : (2 * Real.log 2 * (visitCount (prefixTraj τ m hm) s a : ℝ) + 2 * H' * ℓ) /
        (2 * H') < cumAggOcc P x1 expl m (prefixTraj τ m hm) s a / (2 * H') :=
      div_lt_div_of_pos_right hlt (by positivity)
    have hrew : (2 * Real.log 2 * (visitCount (prefixTraj τ m hm) s a : ℝ) + 2 * H' * ℓ) /
        (2 * H') = Real.log 2 * ((visitCount (prefixTraj τ m hm) s a : ℝ) / H') + ℓ := by
      field_simp [hH'_pos.ne']
    have hrew2 : cumAggOcc P x1 expl m (prefixTraj τ m hm) s a / (2 * H') =
        (1 / 2) * (cumAggOcc P x1 expl m (prefixTraj τ m hm) s a / H') := by ring
    linarith
  have hmarkov := probSum_markov (envProb_nonneg (by omega : 0 < H) P x1 expl K)
    M (fun τ => (Real.exp_pos _).le) (Real.exp_pos ℓ)
  have hexp : expectSum (envProb (by omega : 0 < H) P x1 expl K) M ≤ 1 := by
    unfold expectSum envProb M
    rw [sum_envProbPrefix_marginal (by omega : 0 < H) P x1 expl K m hm
      (fun τ0 => Real.exp ((1 / 2) * (cumAggOcc P x1 expl m τ0 s a / H') -
        Real.log 2 * ((visitCount τ0 s a : ℝ) / H')))]
    exact supermartingale_expect_le_one hH P x1 expl s a m
  calc probSum (envProb (by omega : 0 < H) P x1 expl K)
        (fun τ => 2 * (visitCount (prefixTraj τ m hm) s a : ℝ) + 2 * H' * ℓ <
          cumAggOcc P x1 expl m (prefixTraj τ m hm) s a)
      ≤ expectSum (envProb (by omega : 0 < H) P x1 expl K) M / Real.exp ℓ := hmono.trans hmarkov
    _ ≤ 1 / Real.exp ℓ := div_le_div_of_nonneg_right hexp (Real.exp_pos _).le
    _ = Real.exp (-ℓ) := by rw [one_div, Real.exp_neg]

-- Section 11: Good Event E = E1 ∩ E2 ∩ E3 ∩ E4 and Lemma 4 (High Probability Union Bound)

def EventE1 {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (p : ValidParams S A) (P : Kernel S A) (ω : Tape S A p.H (budgetK p)) : Prop :=
  ∀ (s : S) (a : A) (s' : S) (n : ℕ) (hn1 : 1 ≤ n) (_hnK : n ≤ budgetK p * (p.H - 1)),
    |(prefixEmpKernel p.x1 ω n hn1).prob s a s' - P.prob s a s'| ≤
      Real.sqrt (2 * P.prob s a s' * ellVal p / (n : ℝ)) + 2 * ellVal p / (3 * (n : ℝ))

def EventE2 {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (p : ValidParams S A) (P : Kernel S A) (r : Reward S A p.H)
    (ω : Tape S A p.H (budgetK p)) : Prop :=
  letI : Nonempty A := p.nonemptyA
  ∀ (h : Fin (p.H - 1)) (s : S) (a : A) (n : ℕ) (hn1 : 1 ≤ n) (_hnK : n ≤ budgetK p * (p.H - 1)),
    |kernelApply (prefixEmpKernel p.x1 ω n hn1) (Vstar P r (h.1 + 1)) s a -
      kernelApply P (Vstar P r (h.1 + 1)) s a| ≤
      Real.sqrt (2 * kernelVar P (Vstar P r (h.1 + 1)) s a * ellVal p / (n : ℝ)) +
        2 * (p.H : ℝ) * ellVal p / (3 * (n : ℝ))

def EventE3 {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (p : ValidParams S A) (P : Kernel S A) (r : Reward S A p.H)
    (ω : Tape S A p.H (budgetK p)) : Prop :=
  letI : Nonempty A := p.nonemptyA
  ∀ (h : Fin (p.H - 1)) (s : S) (a : A) (n : ℕ) (hn1 : 1 ≤ n) (_hnK : n ≤ budgetK p * (p.H - 1)),
    |kernelApply (prefixEmpKernel p.x1 ω n hn1)
        (fun s' => (Vstar P r (h.1 + 1) s' - kernelApply P (Vstar P r (h.1 + 1)) s a) ^ 2) s a -
      kernelVar P (Vstar P r (h.1 + 1)) s a| ≤
      Real.sqrt (2 * (p.H : ℝ) ^ 2 * kernelVar P (Vstar P r (h.1 + 1)) s a * ellVal p / (n : ℝ)) +
        2 * (p.H : ℝ) ^ 2 * ellVal p / (3 * (n : ℝ))

def EventE4 {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (p : ValidParams S A) (P : Kernel S A) (ω : Tape S A p.H (budgetK p)) : Prop :=
  ∀ (s : S) (a : A) (m : ℕ) (hm : m ≤ budgetK p),
    cumAggOcc P p.x1 (alg1Expl p) m (prefixTraj (simTraj p.x1 (alg1Expl p) ω) m hm) s a ≤
      2 * (visitCount (prefixTraj (simTraj p.x1 (alg1Expl p) ω) m hm) s a : ℝ) +
        2 * ((p.H - 1 : ℕ) : ℝ) * ellVal p

def GoodEvent {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (p : ValidParams S A) (P : Kernel S A) (r : Reward S A p.H)
    (ω : Tape S A p.H (budgetK p)) : Prop :=
  EventE1 p P ω ∧ EventE2 p P r ω ∧ EventE3 p P r ω ∧ EventE4 p P ω

lemma exp_neg_ellVal {S A : Type} [Fintype S] [Fintype A] (p : ValidParams S A) :
    Real.exp (-ellVal p) =
      p.δ / (16 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) *
        (p.H : ℝ) ^ 2 * (budgetK p : ℝ)) := by
  have hS : (0 : ℝ) < (Fintype.card S : ℝ) := by
    have := p.hS; exact_mod_cast (by omega : 0 < Fintype.card S)
  have hA : (0 : ℝ) < (Fintype.card A : ℝ) := by
    have := p.hA; exact_mod_cast (by omega : 0 < Fintype.card A)
  have hH : (0 : ℝ) < (p.H : ℝ) := by exact_mod_cast p.H_pos
  have hK : (0 : ℝ) < (budgetK p : ℝ) := by exact_mod_cast budgetK_pos p
  have hδ := p.hδ_pos
  unfold ellVal
  rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]

lemma probSum_EventE1_compl_le {S A : Type} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] (p : ValidParams S A) (P : Kernel S A) :
    probSum (tapeProb P) (fun ω => ¬ EventE1 p P ω) ≤
      2 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) * (budgetK p : ℝ) *
        ((p.H - 1 : ℕ) : ℝ) * Real.exp (-ellVal p) := by
  have hell : 0 < ellVal p := by linarith [ellVal_gt_one p]
  let I1 := S × A × S × Fin (budgetK p * (p.H - 1))
  let bad1 : I1 → Tape S A p.H (budgetK p) → Prop := fun idx ω =>
    let s := idx.1
    let a := idx.2.1
    let s' := idx.2.2.1
    let n := idx.2.2.2.1 + 1
    Real.sqrt (2 * P.prob s a s' * ellVal p / (n : ℝ)) + 2 * ellVal p / (3 * (n : ℝ)) ≤
      |(prefixEmpKernel p.x1 ω n (Nat.succ_le_succ (Nat.zero_le _))).prob s a s' - P.prob s a s'|
  have hsub : ∀ ω, ¬ EventE1 p P ω → ∃ idx : I1, bad1 idx ω := by
    intro ω hne
    unfold EventE1 at hne
    push_neg at hne
    rcases hne with ⟨s, a, s', n, hn1, hnK, hlt⟩
    refine ⟨(s, a, s', ⟨n - 1, by omega⟩), ?_⟩
    have hne' : n - 1 + 1 = n := by omega
    dsimp only [bad1]
    have heq : prefixEmpKernel p.x1 ω (n - 1 + 1) (Nat.succ_le_succ (Nat.zero_le _)) =
        prefixEmpKernel p.x1 ω n hn1 := prefixEmpKernel_congr p.x1 ω hne' _ _
    rw [heq]
    simp only [hne']
    exact hlt.le
  have hle1 := (probSum_mono (tapeProb_nonneg P) hsub).trans
    (probSum_exists_le (tapeProb_nonneg P) bad1)
  have hterm : ∀ idx : I1, probSum (tapeProb P) (bad1 idx) ≤ 2 * Real.exp (-ellVal p) := by
    intro ⟨s, a, s', n0⟩
    set n := n0.1 + 1
    have hn1 : 1 ≤ n := by omega
    have hnK : n ≤ budgetK p * (p.H - 1) := n0.2
    let Z : S → ℝ := fun u => if u = s' then 1 else 0
    have hmean : kernelApply P Z s a = P.prob s a s' := by
      unfold kernelApply Z
      have hrew : ∀ u : S, P.prob s a u * (if u = s' then (1 : ℝ) else 0) =
          if u = s' then P.prob s a s' else 0 := by
        intro u; by_cases hu : u = s' <;> simp [hu]
      simp_rw [hrew]
      rw [Finset.sum_ite_eq' Finset.univ s']
      simp only [Finset.mem_univ, ↓reduceIte]
    have hmeanEmp : ∀ ω : Tape S A p.H (budgetK p),
        kernelApply (prefixEmpKernel p.x1 ω n hn1) Z s a =
        (prefixEmpKernel p.x1 ω n hn1).prob s a s' := by
      intro ω
      unfold kernelApply Z
      have hrew : ∀ u : S, (prefixEmpKernel p.x1 ω n hn1).prob s a u *
          (if u = s' then (1 : ℝ) else 0) =
          if u = s' then (prefixEmpKernel p.x1 ω n hn1).prob s a s' else 0 := by
        intro u; by_cases hu : u = s' <;> simp [hu]
      simp_rw [hrew]
      rw [Finset.sum_ite_eq' Finset.univ s']
      simp only [Finset.mem_univ, ↓reduceIte]
    have hZle : ∀ u : S, |Z u - kernelApply P Z s a| ≤ 1 := by
      intro u
      rw [hmean]
      have hp0 := P.nonneg s a s'
      have hp1 : P.prob s a s' ≤ 1 := by
        rw [← P.sum_one s a]
        exact Finset.single_le_sum (fun v _ => P.nonneg s a v) (Finset.mem_univ s')
      unfold Z
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    have hvar : kernelVar P Z s a ≤ P.prob s a s' := by
      rw [kernelVar_eq_second_moment_sub_sq, hmean]
      have hsq : kernelApply P (fun u => (Z u) ^ 2) s a = P.prob s a s' := by
        have heq : (fun u => (Z u) ^ 2) = Z := by
          ext u; unfold Z; split_ifs <;> norm_num
        rw [heq, hmean]
      rw [hsq]
      nlinarith
    have hb := bernstein_tape_prefix p.x1 P s a hn1 hnK Z one_pos hZle hvar hell
    have heq_bad : bad1 (s, a, s', n0) =
        fun ω => Real.sqrt (2 * P.prob s a s' * ellVal p / (n : ℝ)) +
          2 * 1 * ellVal p / (3 * (n : ℝ)) ≤
          |kernelApply (prefixEmpKernel p.x1 ω n hn1) Z s a - kernelApply P Z s a| := by
      ext ω
      simp only [bad1, hmeanEmp ω, hmean, mul_one]
      rfl
    rw [heq_bad]
    exact hb
  calc probSum (tapeProb P) (fun ω => ¬ EventE1 p P ω)
      ≤ ∑ idx : I1, probSum (tapeProb P) (bad1 idx) := hle1
    _ ≤ ∑ _idx : I1, (2 * Real.exp (-ellVal p)) := Finset.sum_le_sum fun idx _ => hterm idx
    _ = 2 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) * (budgetK p : ℝ) *
          ((p.H - 1 : ℕ) : ℝ) * Real.exp (-ellVal p) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, I1, Fintype.card_prod,
          Fintype.card_fin]
        push_cast
        ring

lemma probSum_EventE2_compl_le {S A : Type} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] (p : ValidParams S A) (P : Kernel S A) (r : Reward S A p.H) :
    probSum (tapeProb P) (fun ω => ¬ EventE2 p P r ω) ≤
      2 * ((p.H - 1 : ℕ) : ℝ) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
        (budgetK p : ℝ) * Real.exp (-ellVal p) := by
  letI : Nonempty A := p.nonemptyA
  have hell : 0 < ellVal p := by linarith [ellVal_gt_one p]
  have hH_pos : (0 : ℝ) < (p.H : ℝ) := by exact_mod_cast p.H_pos
  let I2 := Fin (p.H - 1) × S × A × Fin (budgetK p * (p.H - 1))
  let bad2 : I2 → Tape S A p.H (budgetK p) → Prop := fun idx ω =>
    let h := idx.1
    let s := idx.2.1
    let a := idx.2.2.1
    let n := idx.2.2.2.1 + 1
    Real.sqrt (2 * kernelVar P (Vstar P r (h.1 + 1)) s a * ellVal p / (n : ℝ)) +
      2 * (p.H : ℝ) * ellVal p / (3 * (n : ℝ)) ≤
      |kernelApply (prefixEmpKernel p.x1 ω n (Nat.succ_le_succ (Nat.zero_le _)))
          (Vstar P r (h.1 + 1)) s a -
        kernelApply P (Vstar P r (h.1 + 1)) s a|
  have hsub : ∀ ω, ¬ EventE2 p P r ω → ∃ idx : I2, bad2 idx ω := by
    intro ω hne
    unfold EventE2 at hne
    push_neg at hne
    rcases hne with ⟨h, s, a, n, hn1, hnK, hlt⟩
    refine ⟨(h, s, a, ⟨n - 1, by omega⟩), ?_⟩
    have hne' : n - 1 + 1 = n := by omega
    dsimp only [bad2]
    have heq : prefixEmpKernel p.x1 ω (n - 1 + 1) (Nat.succ_le_succ (Nat.zero_le _)) =
        prefixEmpKernel p.x1 ω n hn1 := prefixEmpKernel_congr p.x1 ω hne' _ _
    rw [heq]
    simp only [hne']
    exact hlt.le
  have hle2 := (probSum_mono (tapeProb_nonneg P) hsub).trans
    (probSum_exists_le (tapeProb_nonneg P) bad2)
  have hterm : ∀ idx : I2, probSum (tapeProb P) (bad2 idx) ≤ 2 * Real.exp (-ellVal p) := by
    intro ⟨h, s, a, n0⟩
    set n := n0.1 + 1
    have hn1 : 1 ≤ n := by omega
    have hnK : n ≤ budgetK p * (p.H - 1) := n0.2
    have hZle : ∀ s' : S,
        |Vstar P r (h.1 + 1) s' - kernelApply P (Vstar P r (h.1 + 1)) s a| ≤ (p.H : ℝ) := by
      intro s'
      have h0 := Vstar_nonneg P r (h.1 + 1) s'
      have hHle := Vstar_le_H P r (h.1 + 1) s'
      have hm0 : 0 ≤ kernelApply P (Vstar P r (h.1 + 1)) s a :=
        kernelApply_nonneg P (Vstar_nonneg P r (h.1 + 1)) s a
      have hmH : kernelApply P (Vstar P r (h.1 + 1)) s a ≤ (p.H : ℝ) :=
        kernelApply_le_const P (Vstar_le_H P r (h.1 + 1)) s a
      rw [abs_le]
      constructor <;> linarith
    exact bernstein_tape_prefix p.x1 P s a hn1 hnK (Vstar P r (h.1 + 1))
      hH_pos hZle le_rfl hell
  calc probSum (tapeProb P) (fun ω => ¬ EventE2 p P r ω)
      ≤ ∑ idx : I2, probSum (tapeProb P) (bad2 idx) := hle2
    _ ≤ ∑ _idx : I2, (2 * Real.exp (-ellVal p)) := Finset.sum_le_sum fun idx _ => hterm idx
    _ = 2 * ((p.H - 1 : ℕ) : ℝ) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
          (budgetK p : ℝ) * Real.exp (-ellVal p) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, I2, Fintype.card_prod,
          Fintype.card_fin]
        push_cast
        ring

lemma probSum_EventE3_compl_le {S A : Type} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] (p : ValidParams S A) (P : Kernel S A) (r : Reward S A p.H) :
    probSum (tapeProb P) (fun ω => ¬ EventE3 p P r ω) ≤
      2 * ((p.H - 1 : ℕ) : ℝ) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
        (budgetK p : ℝ) * Real.exp (-ellVal p) := by
  letI : Nonempty A := p.nonemptyA
  have hell : 0 < ellVal p := by linarith [ellVal_gt_one p]
  have hH_pos : (0 : ℝ) < (p.H : ℝ) := by exact_mod_cast p.H_pos
  let I3 := Fin (p.H - 1) × S × A × Fin (budgetK p * (p.H - 1))
  let bad3 : I3 → Tape S A p.H (budgetK p) → Prop := fun idx ω =>
    let h := idx.1
    let s := idx.2.1
    let a := idx.2.2.1
    let n := idx.2.2.2.1 + 1
    let g : S → ℝ := fun s' => (Vstar P r (h.1 + 1) s' - kernelApply P (Vstar P r (h.1 + 1)) s a) ^ 2
    Real.sqrt (2 * ((p.H : ℝ) ^ 2 * kernelVar P (Vstar P r (h.1 + 1)) s a) * ellVal p / (n : ℝ)) +
      2 * (p.H : ℝ) ^ 2 * ellVal p / (3 * (n : ℝ)) ≤
      |kernelApply (prefixEmpKernel p.x1 ω n (Nat.succ_le_succ (Nat.zero_le _))) g s a -
        kernelApply P g s a|
  have hsub : ∀ ω, ¬ EventE3 p P r ω → ∃ idx : I3, bad3 idx ω := by
    intro ω hne
    unfold EventE3 at hne
    push_neg at hne
    rcases hne with ⟨h, s, a, n, hn1, hnK, hlt⟩
    refine ⟨(h, s, a, ⟨n - 1, by omega⟩), ?_⟩
    have hne' : n - 1 + 1 = n := by omega
    dsimp only [bad3]
    have heq : prefixEmpKernel p.x1 ω (n - 1 + 1) (Nat.succ_le_succ (Nat.zero_le _)) =
        prefixEmpKernel p.x1 ω n hn1 := prefixEmpKernel_congr p.x1 ω hne' _ _
    rw [heq]
    simp only [hne']
    have hmul_assoc : 2 * ((p.H : ℝ) ^ 2 * kernelVar P (Vstar P r (h.1 + 1)) s a) * ellVal p =
        2 * (p.H : ℝ) ^ 2 * kernelVar P (Vstar P r (h.1 + 1)) s a * ellVal p := by ring
    rw [hmul_assoc]
    exact hlt.le
  have hle3 := (probSum_mono (tapeProb_nonneg P) hsub).trans
    (probSum_exists_le (tapeProb_nonneg P) bad3)
  have hterm : ∀ idx : I3, probSum (tapeProb P) (bad3 idx) ≤ 2 * Real.exp (-ellVal p) := by
    intro ⟨h, s, a, n0⟩
    set n := n0.1 + 1
    have hn1 : 1 ≤ n := by omega
    have hnK : n ≤ budgetK p * (p.H - 1) := n0.2
    let g : S → ℝ := fun s' => (Vstar P r (h.1 + 1) s' - kernelApply P (Vstar P r (h.1 + 1)) s a) ^ 2
    have hg_bounds : ∀ s' : S, 0 ≤ g s' ∧ g s' ≤ (p.H : ℝ) ^ 2 := by
      intro s'
      constructor
      · exact sq_nonneg _
      · have h0 := Vstar_nonneg P r (h.1 + 1) s'
        have hHle := Vstar_le_H P r (h.1 + 1) s'
        have hm0 : 0 ≤ kernelApply P (Vstar P r (h.1 + 1)) s a :=
          kernelApply_nonneg P (Vstar_nonneg P r (h.1 + 1)) s a
        have hmH : kernelApply P (Vstar P r (h.1 + 1)) s a ≤ (p.H : ℝ) :=
          kernelApply_le_const P (Vstar_le_H P r (h.1 + 1)) s a
        have habs : |Vstar P r (h.1 + 1) s' - kernelApply P (Vstar P r (h.1 + 1)) s a| ≤
            (p.H : ℝ) := by
          rw [abs_le]; constructor <;> linarith
        calc g s' = |Vstar P r (h.1 + 1) s' - kernelApply P (Vstar P r (h.1 + 1)) s a| ^ 2 :=
              (sq_abs _).symm
          _ ≤ (p.H : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hZle : ∀ s' : S, |g s' - kernelApply P g s a| ≤ (p.H : ℝ) ^ 2 := by
      intro s'
      have hm0 : 0 ≤ kernelApply P g s a := kernelApply_nonneg P (fun u => (hg_bounds u).1) s a
      have hmH : kernelApply P g s a ≤ (p.H : ℝ) ^ 2 :=
        kernelApply_le_const P (fun u => (hg_bounds u).2) s a
      rw [abs_le]
      constructor <;> linarith [(hg_bounds s').1, (hg_bounds s').2]
    have hvar : kernelVar P g s a ≤ (p.H : ℝ) ^ 2 * kernelVar P (Vstar P r (h.1 + 1)) s a := by
      rw [kernelVar_eq_second_moment_sub_sq]
      have hsq : kernelApply P (fun s' => (g s') ^ 2) s a ≤
          (p.H : ℝ) ^ 2 * kernelApply P g s a := by
        rw [← kernelApply_smul]
        refine kernelApply_mono P (fun s' => ?_) s a
        have := hg_bounds s'
        nlinarith
      have hmean : kernelApply P g s a = kernelVar P (Vstar P r (h.1 + 1)) s a := rfl
      rw [hmean] at hsq
      nlinarith [sq_nonneg (kernelApply P g s a)]
    exact bernstein_tape_prefix p.x1 P s a hn1 hnK g (by positivity) hZle hvar hell
  calc probSum (tapeProb P) (fun ω => ¬ EventE3 p P r ω)
      ≤ ∑ idx : I3, probSum (tapeProb P) (bad3 idx) := hle3
    _ ≤ ∑ _idx : I3, (2 * Real.exp (-ellVal p)) := Finset.sum_le_sum fun idx _ => hterm idx
    _ = 2 * ((p.H - 1 : ℕ) : ℝ) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
          (budgetK p : ℝ) * Real.exp (-ellVal p) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, I3, Fintype.card_prod,
          Fintype.card_fin]
        push_cast
        ring

lemma probSum_EventE4_compl_le {S A : Type} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] (p : ValidParams S A) (P : Kernel S A) :
    probSum (tapeProb P) (fun ω => ¬ EventE4 p P ω) ≤
      (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (budgetK p : ℝ) * Real.exp (-ellVal p) := by
  have hell : 0 < ellVal p := by linarith [ellVal_gt_one p]
  have hH3 : 3 ≤ p.H := p.three_le_H
  let I4 := S × A × Fin (budgetK p)
  let bad4 : I4 → Tape S A p.H (budgetK p) → Prop := fun idx ω =>
    let s := idx.1
    let a := idx.2.1
    let m := idx.2.2.1 + 1
    2 * (visitCount (prefixTraj (simTraj p.x1 (alg1Expl p) ω) m (by omega)) s a : ℝ) +
      2 * ((p.H - 1 : ℕ) : ℝ) * ellVal p <
      cumAggOcc P p.x1 (alg1Expl p) m (prefixTraj (simTraj p.x1 (alg1Expl p) ω) m (by omega)) s a
  have hsub : ∀ ω, ¬ EventE4 p P ω → ∃ idx : I4, bad4 idx ω := by
    intro ω hne
    unfold EventE4 at hne
    push_neg at hne
    rcases hne with ⟨s, a, m, hm, hlt⟩
    have hmpos : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      subst hm0
      simp only [cumAggOcc, visitCount, Finset.univ_eq_empty, Finset.sum_empty,
        Nat.cast_zero, mul_zero, zero_add] at hlt
      have hH'0 : (0 : ℝ) ≤ ((p.H - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    refine ⟨(s, a, ⟨m - 1, by omega⟩), ?_⟩
    have hm_eq : m - 1 + 1 = m := by omega
    dsimp only [bad4]
    have hpre_eq : ∀ {m1 m2 : ℕ} (heq : m1 = m2) (h1 : m1 ≤ budgetK p) (h2 : m2 ≤ budgetK p),
        2 * (visitCount (prefixTraj (simTraj p.x1 (alg1Expl p) ω) m1 h1) s a : ℝ) +
          2 * ((p.H - 1 : ℕ) : ℝ) * ellVal p <
          cumAggOcc P p.x1 (alg1Expl p) m1 (prefixTraj (simTraj p.x1 (alg1Expl p) ω) m1 h1) s a ↔
        2 * (visitCount (prefixTraj (simTraj p.x1 (alg1Expl p) ω) m2 h2) s a : ℝ) +
          2 * ((p.H - 1 : ℕ) : ℝ) * ellVal p <
          cumAggOcc P p.x1 (alg1Expl p) m2 (prefixTraj (simTraj p.x1 (alg1Expl p) ω) m2 h2) s a := by
      intro m1 m2 heq h1 h2
      subst heq
      rfl
    exact (hpre_eq hm_eq (by omega) hm).mpr hlt
  have hle4 := (probSum_mono (tapeProb_nonneg P) hsub).trans
    (probSum_exists_le (tapeProb_nonneg P) bad4)
  have hterm : ∀ idx : I4, probSum (tapeProb P) (bad4 idx) ≤ Real.exp (-ellVal p) := by
    intro ⟨s, a, m0⟩
    have hmle : m0.1 + 1 ≤ budgetK p := m0.2
    have hpush := probSum_envProb_eq_tapeProb p.H_pos P p.x1 (alg1Expl p)
      (fun τ => 2 * (visitCount (prefixTraj τ (m0.1 + 1) hmle) s a : ℝ) +
        2 * ((p.H - 1 : ℕ) : ℝ) * ellVal p <
        cumAggOcc P p.x1 (alg1Expl p) (m0.1 + 1) (prefixTraj τ (m0.1 + 1) hmle) s a)
    rw [← hpush]
    exact supermartingale_visit_tail (by omega : 2 ≤ p.H) P p.x1 (alg1Expl p) s a hmle hell
  calc probSum (tapeProb P) (fun ω => ¬ EventE4 p P ω)
      ≤ ∑ idx : I4, probSum (tapeProb P) (bad4 idx) := hle4
    _ ≤ ∑ _idx : I4, Real.exp (-ellVal p) := Finset.sum_le_sum fun idx _ => hterm idx
    _ = (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (budgetK p : ℝ) * Real.exp (-ellVal p) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, I4, Fintype.card_prod,
          Fintype.card_fin]
        push_cast
        ring

-- Lemma 4 (High Probability of GoodEvent): Pr(E^c) <= (67/720) * δ < δ and Pr(E) >= 1 - δ.
theorem probSum_goodEvent_compl_le {S A : Type} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A]
    (p : ValidParams S A) (P : Kernel S A) (r : Reward S A p.H) :
    probSum (tapeProb P) (fun ω => ¬ GoodEvent p P r ω) ≤ (67 / 720 : ℝ) * p.δ := by
  have h1 := probSum_EventE1_compl_le p P
  have h2 := probSum_EventE2_compl_le p P r
  have h3 := probSum_EventE3_compl_le p P r
  have h4 := probSum_EventE4_compl_le p P
  have hunion : probSum (tapeProb P) (fun ω => ¬ GoodEvent p P r ω) ≤
      probSum (tapeProb P) (fun ω => ¬ EventE1 p P ω) +
      probSum (tapeProb P) (fun ω => ¬ EventE2 p P r ω) +
      probSum (tapeProb P) (fun ω => ¬ EventE3 p P r ω) +
      probSum (tapeProb P) (fun ω => ¬ EventE4 p P ω) := by
    have h1234 : ∀ ω, ¬ GoodEvent p P r ω →
        ((¬ EventE1 p P ω ∨ ¬ EventE2 p P r ω) ∨ ¬ EventE3 p P r ω) ∨ ¬ EventE4 p P ω := by
      intro ω h; unfold GoodEvent at h; tauto
    have ha := probSum_mono (tapeProb_nonneg P) h1234
    have hb := probSum_or_le (tapeProb_nonneg P)
      (fun ω => (¬ EventE1 p P ω ∨ ¬ EventE2 p P r ω) ∨ ¬ EventE3 p P r ω)
      (fun ω => ¬ EventE4 p P ω)
    have hc := probSum_or_le (tapeProb_nonneg P)
      (fun ω => ¬ EventE1 p P ω ∨ ¬ EventE2 p P r ω) (fun ω => ¬ EventE3 p P r ω)
    have hd := probSum_or_le (tapeProb_nonneg P)
      (fun ω => ¬ EventE1 p P ω) (fun ω => ¬ EventE2 p P r ω)
    linarith
  have hH'le : ((p.H - 1 : ℕ) : ℝ) ≤ (p.H : ℝ) := by exact_mod_cast Nat.sub_le p.H 1
  have hS : (5 : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast p.hS
  have hA : (2 : ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast p.hA
  have hH : (3 : ℝ) ≤ (p.H : ℝ) := by exact_mod_cast p.three_le_H
  have hK : (0 : ℝ) < (budgetK p : ℝ) := by exact_mod_cast budgetK_pos p
  have hδ := p.hδ_pos
  have hexp0 : 0 ≤ Real.exp (-ellVal p) := (Real.exp_pos _).le
  have h1' : 2 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) * (budgetK p : ℝ) *
      ((p.H - 1 : ℕ) : ℝ) ≤
      2 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) * (budgetK p : ℝ) * (p.H : ℝ) := by
    gcongr
  have h2' : 2 * ((p.H - 1 : ℕ) : ℝ) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
      (budgetK p : ℝ) ≤
      2 * (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (budgetK p : ℝ) := by
    gcongr
  have hsum_le : probSum (tapeProb P) (fun ω => ¬ GoodEvent p P r ω) ≤
      (2 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) * (budgetK p : ℝ) * (p.H : ℝ) +
       4 * (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (budgetK p : ℝ) +
       (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (budgetK p : ℝ)) * Real.exp (-ellVal p) := by
    have h1a := mul_le_mul_of_nonneg_right h1' hexp0
    have h2a := mul_le_mul_of_nonneg_right h2' hexp0
    linarith
  rw [exp_neg_ellVal p] at hsum_le
  have hfrac : (2 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) * (budgetK p : ℝ) * (p.H : ℝ) +
       4 * (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (budgetK p : ℝ) +
       (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (budgetK p : ℝ)) *
      (p.δ / (16 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) *
        (p.H : ℝ) ^ 2 * (budgetK p : ℝ))) =
      (1 / (8 * (p.H : ℝ)) + 1 / (4 * (Fintype.card S : ℝ)) +
        1 / (16 * (Fintype.card S : ℝ) * (p.H : ℝ) ^ 2)) * p.δ := by
    have hS0 : (Fintype.card S : ℝ) ≠ 0 := by linarith
    have hA0 : (Fintype.card A : ℝ) ≠ 0 := by linarith
    have hH0 : (p.H : ℝ) ≠ 0 := by linarith
    have hK0 : (budgetK p : ℝ) ≠ 0 := hK.ne'
    field_simp [hS0, hA0, hH0, hK0]
    ring
  rw [hfrac] at hsum_le
  have hb1 : 1 / (8 * (p.H : ℝ)) ≤ 1 / 24 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hb2 : 1 / (4 * (Fintype.card S : ℝ)) ≤ 1 / 20 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hb3 : 1 / (16 * (Fintype.card S : ℝ) * (p.H : ℝ) ^ 2) ≤ 1 / 720 := by
    have hHsq : (9 : ℝ) ≤ (p.H : ℝ) ^ 2 := by nlinarith
    have hSHsq : (45 : ℝ) ≤ (Fintype.card S : ℝ) * (p.H : ℝ) ^ 2 := by nlinarith
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hcoef : 1 / (8 * (p.H : ℝ)) + 1 / (4 * (Fintype.card S : ℝ)) +
      1 / (16 * (Fintype.card S : ℝ) * (p.H : ℝ) ^ 2) ≤ 67 / 720 := by linarith
  exact hsum_le.trans (mul_le_mul_of_nonneg_right hcoef hδ.le)

theorem probSum_goodEvent_ge {S A : Type} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A]
    (p : ValidParams S A) (P : Kernel S A) (r : Reward S A p.H) :
    1 - p.δ ≤ probSum (tapeProb P) (GoodEvent p P r) := by
  have hcompl := probSum_goodEvent_compl_le p P r
  have hle : (67 / 720 : ℝ) * p.δ ≤ p.δ := by linarith [p.hδ_pos]
  exact probSum_ge_of_compl_le (sum_tapeProb_eq_one P) (hcompl.trans hle)

-- Section 12: Lemmas 5 and 6 (Empirical Componentwise, Variance, and Multiplicative Bounds)

-- Lemma 5 Part 1: Empirical componentwise bound on E1.
theorem lemma5_part1 {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (p : ValidParams S A) (P : Kernel S A) {ω : Tape S A p.H (budgetK p)}
    (hE1 : EventE1 p P ω)
    (s : S) (a : A) (s' : S) {n : ℕ} (hn1 : 1 ≤ n) (hnK : n ≤ budgetK p * (p.H - 1)) :
    |(prefixEmpKernel p.x1 ω n hn1).prob s a s' - P.prob s a s'| ≤
      2 * Real.sqrt (2 * (prefixEmpKernel p.x1 ω n hn1).prob s a s' * ellVal p / (n : ℝ)) +
        10 * ellVal p / (3 * (n : ℝ)) := by
  have hell : 0 < ellVal p := by linarith [ellVal_gt_one p]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set phat := (prefixEmpKernel p.x1 ω n hn1).prob s a s'
  set ptru := P.prob s a s'
  set x := |phat - ptru|
  set α := Real.sqrt (2 * ellVal p / (n : ℝ))
  have hphat0 : 0 ≤ phat := (prefixEmpKernel p.x1 ω n hn1).nonneg s a s'
  have hx0 : 0 ≤ x := abs_nonneg _
  have hptru_le : ptru ≤ phat + x := by
    have := neg_abs_le (phat - ptru)
    linarith
  have hsqrt_le : Real.sqrt (2 * ptru * ellVal p / (n : ℝ)) ≤ α * Real.sqrt (phat + x) := by
    have hrew : 2 * ptru * ellVal p / (n : ℝ) = (2 * ellVal p / (n : ℝ)) * ptru := by ring
    rw [hrew, Real.sqrt_mul (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hptru_le) (Real.sqrt_nonneg _)
  have hsqrt_add : Real.sqrt (phat + x) ≤ Real.sqrt phat + Real.sqrt x := by
    have hsq : phat + x ≤ (Real.sqrt phat + Real.sqrt x) ^ 2 := by
      have h1 : (Real.sqrt phat + Real.sqrt x) ^ 2 =
          phat + x + 2 * Real.sqrt phat * Real.sqrt x := by
        rw [add_sq, Real.sq_sqrt hphat0, Real.sq_sqrt hx0]; ring
      have h2 : 0 ≤ Real.sqrt phat * Real.sqrt x := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      linarith
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  have hamgm : α * Real.sqrt x ≤ (1 / 2) * x + ellVal p / (n : ℝ) := by
    have hsq : 0 ≤ (α - Real.sqrt x) ^ 2 := sq_nonneg _
    have hα2 : α ^ 2 = 2 * ellVal p / (n : ℝ) := Real.sq_sqrt (by positivity)
    have hx2 : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx0
    have hexp : (α - Real.sqrt x) ^ 2 = α ^ 2 - 2 * (α * Real.sqrt x) + (Real.sqrt x) ^ 2 := by ring
    have hhalf : (1 / 2 : ℝ) * (2 * ellVal p / (n : ℝ)) = ellVal p / (n : ℝ) := by ring
    linarith
  have hE1' : x ≤ Real.sqrt (2 * ptru * ellVal p / (n : ℝ)) + 2 * ellVal p / (3 * (n : ℝ)) :=
    hE1 s a s' n hn1 hnK
  have hα_phat : α * Real.sqrt phat = Real.sqrt (2 * phat * ellVal p / (n : ℝ)) := by
    unfold α
    rw [← Real.sqrt_mul (by positivity)]
    congr 1; ring
  have h1 : x ≤ α * Real.sqrt phat + (1 / 2) * x + ellVal p / (n : ℝ) +
      2 * ellVal p / (3 * (n : ℝ)) := by
    have hα0 : 0 ≤ α := Real.sqrt_nonneg _
    have h2 : α * Real.sqrt (phat + x) ≤ α * Real.sqrt phat + α * Real.sqrt x := by
      have := mul_le_mul_of_nonneg_left hsqrt_add hα0
      linarith
    linarith
  rw [hα_phat] at h1
  have hcomb : ellVal p / (n : ℝ) + 2 * ellVal p / (3 * (n : ℝ)) =
      5 * ellVal p / (3 * (n : ℝ)) := by ring
  have hcomb2 : 2 * (5 * ellVal p / (3 * (n : ℝ))) = 10 * ellVal p / (3 * (n : ℝ)) := by ring
  linarith

-- Lemma 5 Part 2 (upper): Empirical std <= true std + H * sqrt(ℓ / n).
theorem lemma5_part2_upper {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (p : ValidParams S A) (P : Kernel S A) (r : Reward S A p.H)
    {ω : Tape S A p.H (budgetK p)} (hE3 : EventE3 p P r ω)
    (h : Fin (p.H - 1)) (s : S) (a : A) {n : ℕ} (hn1 : 1 ≤ n) (hnK : n ≤ budgetK p * (p.H - 1)) :
    letI : Nonempty A := p.nonemptyA
    Real.sqrt (kernelVar (prefixEmpKernel p.x1 ω n hn1) (Vstar P r (h.1 + 1)) s a) ≤
      Real.sqrt (kernelVar P (Vstar P r (h.1 + 1)) s a) +
        (p.H : ℝ) * Real.sqrt (ellVal p / (n : ℝ)) := by
  letI : Nonempty A := p.nonemptyA
  have hell : 0 < ellVal p := by linarith [ellVal_gt_one p]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hH_pos : (0 : ℝ) < (p.H : ℝ) := by exact_mod_cast p.H_pos
  set σ := Real.sqrt (kernelVar P (Vstar P r (h.1 + 1)) s a)
  set Phat := prefixEmpKernel p.x1 ω n hn1
  set f := Vstar P r (h.1 + 1)
  set u := Real.sqrt (ellVal p / (n : ℝ))
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = ellVal p / (n : ℝ) := Real.sq_sqrt (div_nonneg hell.le hn_pos.le)
  have hσ2 : σ ^ 2 = kernelVar P f s a := Real.sq_sqrt (kernelVar_nonneg P f s a)
  have hshift := kernelVar_shift Phat f (kernelApply P f s a) s a
  have hE3' := hE3 h s a n hn1 hnK
  have hvar_le : kernelVar Phat f s a ≤
      kernelApply Phat (fun s' => (f s' - kernelApply P f s a) ^ 2) s a := by
    linarith [sq_nonneg (kernelApply Phat f s a - kernelApply P f s a)]
  have hE3_up : kernelApply Phat (fun s' => (f s' - kernelApply P f s a) ^ 2) s a ≤
      σ ^ 2 + Real.sqrt 2 * (p.H : ℝ) * σ * u + 2 * (p.H : ℝ) ^ 2 * u ^ 2 / 3 := by
    have h1 := (abs_le.mp hE3').2
    have hsq_rew : Real.sqrt (2 * (p.H : ℝ) ^ 2 * kernelVar P f s a * ellVal p / (n : ℝ)) =
        Real.sqrt 2 * (p.H : ℝ) * σ * u := by
      have harg : 2 * (p.H : ℝ) ^ 2 * kernelVar P f s a * ellVal p / (n : ℝ) =
          2 * ((p.H : ℝ) ^ 2 * (kernelVar P f s a * (ellVal p / (n : ℝ)))) := by ring
      rw [harg, Real.sqrt_mul (by norm_num), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (kernelVar_nonneg P f s a), Real.sqrt_sq hH_pos.le]
      ring
    rw [hsq_rew] at h1
    have hrem : 2 * (p.H : ℝ) ^ 2 * ellVal p / (3 * (n : ℝ)) = 2 * (p.H : ℝ) ^ 2 * u ^ 2 / 3 := by
      rw [hu2]; ring
    linarith
  have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsq_bound : kernelVar Phat f s a ≤ (σ + (p.H : ℝ) * u) ^ 2 := by
    have hexp : (σ + (p.H : ℝ) * u) ^ 2 =
        σ ^ 2 + 2 * (p.H : ℝ) * σ * u + (p.H : ℝ) ^ 2 * u ^ 2 := by ring
    have hcross : Real.sqrt 2 * (p.H : ℝ) * σ * u ≤ 2 * (p.H : ℝ) * σ * u := by
      have hnn : 0 ≤ (p.H : ℝ) * σ * u := by positivity
      nlinarith
    have hrem : 2 * (p.H : ℝ) ^ 2 * u ^ 2 / 3 ≤ (p.H : ℝ) ^ 2 * u ^ 2 := by
      have hnn : 0 ≤ (p.H : ℝ) ^ 2 * u ^ 2 := by positivity
      linarith
    linarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq_bound⟩

-- Lemma 5 Part 2 (lower): True std <= empirical std + (7/2) * H * sqrt(ℓ / n).
theorem lemma5_part2_lower {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (p : ValidParams S A) (P : Kernel S A) (r : Reward S A p.H)
    {ω : Tape S A p.H (budgetK p)} (hE2 : EventE2 p P r ω) (hE3 : EventE3 p P r ω)
    (h : Fin (p.H - 1)) (s : S) (a : A) {n : ℕ} (hn1 : 1 ≤ n) (hnK : n ≤ budgetK p * (p.H - 1)) :
    letI : Nonempty A := p.nonemptyA
    Real.sqrt (kernelVar P (Vstar P r (h.1 + 1)) s a) ≤
      Real.sqrt (kernelVar (prefixEmpKernel p.x1 ω n hn1) (Vstar P r (h.1 + 1)) s a) +
        (7 / 2 : ℝ) * (p.H : ℝ) * Real.sqrt (ellVal p / (n : ℝ)) := by
  letI : Nonempty A := p.nonemptyA
  have hell : 0 < ellVal p := by linarith [ellVal_gt_one p]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hH_pos : (0 : ℝ) < (p.H : ℝ) := by exact_mod_cast p.H_pos
  set Phat := prefixEmpKernel p.x1 ω n hn1
  set f := Vstar P r (h.1 + 1)
  set σ := Real.sqrt (kernelVar P f s a)
  set σhat := Real.sqrt (kernelVar Phat f s a)
  set u := Real.sqrt (ellVal p / (n : ℝ))
  set v := (p.H : ℝ) * u
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have hσhat0 : 0 ≤ σhat := Real.sqrt_nonneg _
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hv0 : 0 ≤ v := by positivity
  have hu2 : u ^ 2 = ellVal p / (n : ℝ) := Real.sq_sqrt (div_nonneg hell.le hn_pos.le)
  have hv2 : v ^ 2 = (p.H : ℝ) ^ 2 * (ellVal p / (n : ℝ)) := by
    unfold v; rw [mul_pow, hu2]
  have hσ2 : σ ^ 2 = kernelVar P f s a := Real.sq_sqrt (kernelVar_nonneg P f s a)
  have hσhat2 : σhat ^ 2 = kernelVar Phat f s a := Real.sq_sqrt (kernelVar_nonneg Phat f s a)
  have hshift := kernelVar_shift Phat f (kernelApply P f s a) s a
  have hdiff_le_H : |kernelApply Phat f s a - kernelApply P f s a| ≤ (p.H : ℝ) := by
    have h1 : 0 ≤ kernelApply Phat f s a := kernelApply_nonneg Phat (Vstar_nonneg P r (h.1 + 1)) s a
    have h2 : kernelApply Phat f s a ≤ (p.H : ℝ) :=
      kernelApply_le_const Phat (Vstar_le_H P r (h.1 + 1)) s a
    have h3 : 0 ≤ kernelApply P f s a := kernelApply_nonneg P (Vstar_nonneg P r (h.1 + 1)) s a
    have h4 : kernelApply P f s a ≤ (p.H : ℝ) :=
      kernelApply_le_const P (Vstar_le_H P r (h.1 + 1)) s a
    rw [abs_le]; constructor <;> linarith
  have hE2' := hE2 h s a n hn1 hnK
  have hE2_rew : Real.sqrt (2 * kernelVar P f s a * ellVal p / (n : ℝ)) =
      Real.sqrt 2 * σ * u := by
    have harg : 2 * kernelVar P f s a * ellVal p / (n : ℝ) =
        2 * (kernelVar P f s a * (ellVal p / (n : ℝ))) := by ring
    rw [harg, Real.sqrt_mul (by norm_num), Real.sqrt_mul (kernelVar_nonneg P f s a)]
    ring
  rw [hE2_rew] at hE2'
  have hsq_diff : (kernelApply Phat f s a - kernelApply P f s a) ^ 2 ≤
      Real.sqrt 2 * σ * v + (2 / 3 : ℝ) * v ^ 2 := by
    calc (kernelApply Phat f s a - kernelApply P f s a) ^ 2
        = |kernelApply Phat f s a - kernelApply P f s a| *
          |kernelApply Phat f s a - kernelApply P f s a| := by rw [← sq, sq_abs]
      _ ≤ (p.H : ℝ) * |kernelApply Phat f s a - kernelApply P f s a| :=
          mul_le_mul_of_nonneg_right hdiff_le_H (abs_nonneg _)
      _ ≤ (p.H : ℝ) * (Real.sqrt 2 * σ * u + 2 * (p.H : ℝ) * ellVal p / (3 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hE2' hH_pos.le
      _ = Real.sqrt 2 * σ * v + (2 / 3 : ℝ) * v ^ 2 := by
          rw [hv2]; unfold v; ring
  have hE3' := (abs_le.mp (hE3 h s a n hn1 hnK)).1
  have hE3_rew : Real.sqrt (2 * (p.H : ℝ) ^ 2 * kernelVar P f s a * ellVal p / (n : ℝ)) =
      Real.sqrt 2 * σ * v := by
    have harg : 2 * (p.H : ℝ) ^ 2 * kernelVar P f s a * ellVal p / (n : ℝ) =
        2 * ((p.H : ℝ) ^ 2 * (kernelVar P f s a * (ellVal p / (n : ℝ)))) := by ring
    rw [harg, Real.sqrt_mul (by norm_num), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (kernelVar_nonneg P f s a), Real.sqrt_sq hH_pos.le]
    unfold v; ring
  rw [hE3_rew] at hE3'
  have hE3_rem : 2 * (p.H : ℝ) ^ 2 * ellVal p / (3 * (n : ℝ)) = (2 / 3 : ℝ) * v ^ 2 := by
    rw [hv2]; ring
  rw [hE3_rem] at hE3'
  have hσ2_le : σ ^ 2 ≤ σhat ^ 2 + 2 * Real.sqrt 2 * σ * v + (4 / 3 : ℝ) * v ^ 2 := by
    linarith
  have hsqrt2sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcomp : (σ - Real.sqrt 2 * v) ^ 2 ≤ (σhat + 2 * v) ^ 2 := by
    have h1 : (σ - Real.sqrt 2 * v) ^ 2 = σ ^ 2 - 2 * Real.sqrt 2 * σ * v + 2 * v ^ 2 := by
      have : (Real.sqrt 2 * v) ^ 2 = 2 * v ^ 2 := by rw [mul_pow, hsqrt2sq]
      linarith [sub_sq σ (Real.sqrt 2 * v)]
    have h2 : (σhat + 2 * v) ^ 2 = σhat ^ 2 + 4 * σhat * v + 4 * v ^ 2 := by ring
    have hcross : 0 ≤ σhat * v := mul_nonneg hσhat0 hv0
    have hvsq : 0 ≤ v ^ 2 := sq_nonneg v
    linarith
  have hbound : σ - Real.sqrt 2 * v ≤ σhat + 2 * v := by
    have hrhs0 : 0 ≤ σhat + 2 * v := by linarith
    have habs : |σ - Real.sqrt 2 * v| ≤ σhat + 2 * v := by
      rw [← abs_of_nonneg hrhs0]
      exact sq_le_sq.mp hcomp
    exact (le_abs_self _).trans habs
  have hsqrt2_le : Real.sqrt 2 ≤ 3 / 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hmul : Real.sqrt 2 * v ≤ (3 / 2 : ℝ) * v := mul_le_mul_of_nonneg_right hsqrt2_le hv0
  have htarget : (7 / 2 : ℝ) * (p.H : ℝ) * u = (7 / 2 : ℝ) * v := by unfold v; ring
  linarith

-- Lemma 6 Part 1: Multiplicative transition error bound in terms of empirical kernel.
theorem lemma6_part1 {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (p : ValidParams S A) (P : Kernel S A) {ω : Tape S A p.H (budgetK p)}
    (hE1 : EventE1 p P ω)
    (s : S) (a : A) {n : ℕ} (hn1 : 1 ≤ n) (hnK : n ≤ budgetK p * (p.H - 1))
    {B η : ℝ} (hη : 0 < η) {f : S → ℝ} (hf0 : ∀ s', 0 ≤ f s') (hfB : ∀ s', f s' ≤ B) :
    ∑ s' : S, |P.prob s a s' - (prefixEmpKernel p.x1 ω n hn1).prob s a s'| * f s' ≤
      η * kernelApply (prefixEmpKernel p.x1 ω n hn1) f s a +
        (2 / η + 10 / 3) * (Fintype.card S : ℝ) * B * ellVal p / (n : ℝ) := by
  have hell : 0 < ellVal p := by linarith [ellVal_gt_one p]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set Phat := prefixEmpKernel p.x1 ω n hn1
  have hpt : ∀ s' : S, |P.prob s a s' - Phat.prob s a s'| ≤
      η * Phat.prob s a s' + (2 / η + 10 / 3) * ellVal p / (n : ℝ) := by
    intro s'
    rw [abs_sub_comm]
    have h5 := lemma5_part1 p P hE1 s a s' hn1 hnK
    have hphat0 := Phat.nonneg s a s'
    have hamgm : 2 * Real.sqrt (2 * Phat.prob s a s' * ellVal p / (n : ℝ)) ≤
        η * Phat.prob s a s' + 2 * ellVal p / (η * (n : ℝ)) := by
      have hsq : 0 ≤ (Real.sqrt (η * Phat.prob s a s') -
          Real.sqrt (2 * ellVal p / (η * (n : ℝ)))) ^ 2 := sq_nonneg _
      have h1 : (Real.sqrt (η * Phat.prob s a s')) ^ 2 = η * Phat.prob s a s' :=
        Real.sq_sqrt (by positivity)
      have h2 : (Real.sqrt (2 * ellVal p / (η * (n : ℝ)))) ^ 2 = 2 * ellVal p / (η * (n : ℝ)) :=
        Real.sq_sqrt (by positivity)
      have hprod : Real.sqrt (η * Phat.prob s a s') * Real.sqrt (2 * ellVal p / (η * (n : ℝ))) =
          Real.sqrt (2 * Phat.prob s a s' * ellVal p / (n : ℝ)) := by
        rw [← Real.sqrt_mul (by positivity)]
        congr 1
        field_simp [hη.ne', hn_pos.ne']
      nlinarith
    have hrew : 2 * ellVal p / (η * (n : ℝ)) + 10 * ellVal p / (3 * (n : ℝ)) =
        (2 / η + 10 / 3) * ellVal p / (n : ℝ) := by
      field_simp [hη.ne', hn_pos.ne']
    linarith
  calc ∑ s' : S, |P.prob s a s' - Phat.prob s a s'| * f s'
      ≤ ∑ s' : S, (η * Phat.prob s a s' + (2 / η + 10 / 3) * ellVal p / (n : ℝ)) * f s' :=
        Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_right (hpt s') (hf0 s')
    _ = η * kernelApply Phat f s a +
          ((2 / η + 10 / 3) * ellVal p / (n : ℝ)) * ∑ s' : S, f s' := by
        unfold kernelApply
        simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
    _ ≤ η * kernelApply Phat f s a +
          ((2 / η + 10 / 3) * ellVal p / (n : ℝ)) * ((Fintype.card S : ℝ) * B) := by
        refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) _
        calc ∑ s' : S, f s' ≤ ∑ _s' : S, B := Finset.sum_le_sum fun s' _ => hfB s'
          _ = (Fintype.card S : ℝ) * B := by simp
    _ = η * kernelApply Phat f s a +
          (2 / η + 10 / 3) * (Fintype.card S : ℝ) * B * ellVal p / (n : ℝ) := by ring

-- Lemma 6 Part 2: Multiplicative transition error bound in terms of true kernel.
theorem lemma6_part2 {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (p : ValidParams S A) (P : Kernel S A) {ω : Tape S A p.H (budgetK p)}
    (hE1 : EventE1 p P ω)
    (s : S) (a : A) {n : ℕ} (hn1 : 1 ≤ n) (hnK : n ≤ budgetK p * (p.H - 1))
    {B η : ℝ} (hη : 0 < η) {f : S → ℝ} (hf0 : ∀ s', 0 ≤ f s') (hfB : ∀ s', f s' ≤ B) :
    ∑ s' : S, |(prefixEmpKernel p.x1 ω n hn1).prob s a s' - P.prob s a s'| * f s' ≤
      η * kernelApply P f s a +
        (1 / (2 * η) + 2 / 3) * (Fintype.card S : ℝ) * B * ellVal p / (n : ℝ) := by
  have hell : 0 < ellVal p := by linarith [ellVal_gt_one p]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set Phat := prefixEmpKernel p.x1 ω n hn1
  have hpt : ∀ s' : S, |Phat.prob s a s' - P.prob s a s'| ≤
      η * P.prob s a s' + (1 / (2 * η) + 2 / 3) * ellVal p / (n : ℝ) := by
    intro s'
    have h1 := hE1 s a s' n hn1 hnK
    have hp0 := P.nonneg s a s'
    have hamgm : Real.sqrt (2 * P.prob s a s' * ellVal p / (n : ℝ)) ≤
        η * P.prob s a s' + ellVal p / (2 * η * (n : ℝ)) := by
      have hsq : 0 ≤ (Real.sqrt (2 * η * P.prob s a s') -
          Real.sqrt (ellVal p / (η * (n : ℝ)))) ^ 2 := sq_nonneg _
      have ha : (Real.sqrt (2 * η * P.prob s a s')) ^ 2 = 2 * η * P.prob s a s' :=
        Real.sq_sqrt (by positivity)
      have hb : (Real.sqrt (ellVal p / (η * (n : ℝ)))) ^ 2 = ellVal p / (η * (n : ℝ)) :=
        Real.sq_sqrt (by positivity)
      have hprod : Real.sqrt (2 * η * P.prob s a s') * Real.sqrt (ellVal p / (η * (n : ℝ))) =
          Real.sqrt (2 * P.prob s a s' * ellVal p / (n : ℝ)) := by
        rw [← Real.sqrt_mul (by positivity)]
        congr 1
        field_simp [hη.ne', hn_pos.ne']
      have hhalf : ellVal p / (η * (n : ℝ)) / 2 = ellVal p / (2 * η * (n : ℝ)) := by ring
      nlinarith
    have hrew : ellVal p / (2 * η * (n : ℝ)) + 2 * ellVal p / (3 * (n : ℝ)) =
        (1 / (2 * η) + 2 / 3) * ellVal p / (n : ℝ) := by
      field_simp [hη.ne', hn_pos.ne']
    linarith
  calc ∑ s' : S, |Phat.prob s a s' - P.prob s a s'| * f s'
      ≤ ∑ s' : S, (η * P.prob s a s' + (1 / (2 * η) + 2 / 3) * ellVal p / (n : ℝ)) * f s' :=
        Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_right (hpt s') (hf0 s')
    _ = η * kernelApply P f s a +
          ((1 / (2 * η) + 2 / 3) * ellVal p / (n : ℝ)) * ∑ s' : S, f s' := by
        unfold kernelApply
        simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
    _ ≤ η * kernelApply P f s a +
          ((1 / (2 * η) + 2 / 3) * ellVal p / (n : ℝ)) * ((Fintype.card S : ℝ) * B) := by
        refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) _
        calc ∑ s' : S, f s' ≤ ∑ _s' : S, B := Finset.sum_le_sum fun s' _ => hfB s'
          _ = (Fintype.card S : ℝ) * B := by simp
    _ = η * kernelApply P f s a +
          (1 / (2 * η) + 2 / 3) * (Fintype.card S : ℝ) * B * ellVal p / (n : ℝ) := by ring

open Finset BigOperators


-- Section 13: Auxiliary (H - 1)-Step MDP Value Functions (JpolicyAux, JstarAux, QstarAux)

def JpolicyAux {S A : Type} [Fintype S] (P : Kernel S A) (H : ℕ)
    (rew : S → A → ℝ) (π : Policy S A H) (h : ℕ) (s : S) : ℝ :=
  if hh : h < H - 1 then
    rew s (π ⟨h, by omega⟩ s) +
      kernelApply P (JpolicyAux P H rew π (h + 1)) s (π ⟨h, by omega⟩ s)
  else 0
termination_by (H - 1) - h

def JstarAux {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
    (P : Kernel S A) (H : ℕ) (rew : S → A → ℝ) (h : ℕ) (s : S) : ℝ :=
  if h < H - 1 then
    maxA fun a : A => rew s a + kernelApply P (JstarAux P H rew (h + 1)) s a
  else 0
termination_by (H - 1) - h

def QstarAux {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
    (P : Kernel S A) (H : ℕ) (rew : S → A → ℝ) (h : ℕ) (s : S) (a : A) : ℝ :=
  if h < H - 1 then
    rew s a + kernelApply P (JstarAux P H rew (h + 1)) s a
  else 0

lemma JpolicyAux_of_lt {S A : Type} [Fintype S] (P : Kernel S A) {H : ℕ}
    (rew : S → A → ℝ) (π : Policy S A H) {h : ℕ} (hh : h < H - 1) (s : S) :
    JpolicyAux P H rew π h s =
      rew s (π ⟨h, by omega⟩ s) +
        kernelApply P (JpolicyAux P H rew π (h + 1)) s (π ⟨h, by omega⟩ s) := by
  rw [JpolicyAux]
  simp [hh]

lemma JpolicyAux_of_ge {S A : Type} [Fintype S] (P : Kernel S A) {H : ℕ}
    (rew : S → A → ℝ) (π : Policy S A H) {h : ℕ} (hh : H - 1 ≤ h) (s : S) :
    JpolicyAux P H rew π h s = 0 := by
  rw [JpolicyAux]
  simp [Nat.not_lt.mpr hh]

lemma JstarAux_of_lt {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
    (P : Kernel S A) {H : ℕ} (rew : S → A → ℝ) {h : ℕ} (hh : h < H - 1) (s : S) :
    JstarAux P H rew h s = maxA (QstarAux P H rew h s) := by
  rw [JstarAux]
  simp only [if_pos hh]
  congr 1
  ext a
  simp [QstarAux, hh]

lemma JstarAux_of_ge {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
    (P : Kernel S A) {H : ℕ} (rew : S → A → ℝ) {h : ℕ} (hh : H - 1 ≤ h) (s : S) :
    JstarAux P H rew h s = 0 := by
  rw [JstarAux]
  simp [Nat.not_lt.mpr hh]

lemma QstarAux_of_lt {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
    (P : Kernel S A) {H : ℕ} (rew : S → A → ℝ) {h : ℕ} (hh : h < H - 1) (s : S) (a : A) :
    QstarAux P H rew h s a = rew s a + kernelApply P (JstarAux P H rew (h + 1)) s a := by
  simp [QstarAux, hh]

lemma JstarAux_mono {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
    (P : Kernel S A) (H : ℕ) {rew1 rew2 : S → A → ℝ} (hrew : ∀ s a, rew1 s a ≤ rew2 s a) :
    ∀ h ≤ H - 1, ∀ s : S, JstarAux P H rew1 h s ≤ JstarAux P H rew2 h s := by
  refine nat_backward_induction (H - 1) _ ?_ ?_
  · intro s
    rw [JstarAux_of_ge P rew1 le_rfl, JstarAux_of_ge P rew2 le_rfl]
  · intro h hh ih s
    rw [JstarAux_of_lt P rew1 hh, JstarAux_of_lt P rew2 hh]
    apply maxA_mono
    intro a
    rw [QstarAux_of_lt P rew1 hh, QstarAux_of_lt P rew2 hh]
    exact add_le_add (hrew s a) (kernelApply_mono P ih s a)

lemma JpolicyAux_le_JstarAux {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
    (P : Kernel S A) (H : ℕ) (rew : S → A → ℝ) (π : Policy S A H) :
    ∀ h ≤ H - 1, ∀ s : S, JpolicyAux P H rew π h s ≤ JstarAux P H rew h s := by
  refine nat_backward_induction (H - 1) _ ?_ ?_
  · intro s
    rw [JpolicyAux_of_ge P rew π le_rfl, JstarAux_of_ge P rew le_rfl]
  · intro h hh ih s
    rw [JpolicyAux_of_lt P rew π hh, JstarAux_of_lt P rew hh]
    refine le_trans ?_ (le_maxA (QstarAux P H rew h s) (π ⟨h, by omega⟩ s))
    rw [QstarAux_of_lt P rew hh]
    exact add_le_add_left (kernelApply_mono P ih s _) _

lemma JstarAux_nonneg {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
    (P : Kernel S A) (H : ℕ) {rew : S → A → ℝ} (hrew : ∀ s a, 0 ≤ rew s a) :
    ∀ h ≤ H - 1, ∀ s : S, 0 ≤ JstarAux P H rew h s := by
  refine nat_backward_induction (H - 1) _ ?_ ?_
  · intro s; rw [JstarAux_of_ge P rew le_rfl]
  · intro h hh ih s
    rw [JstarAux_of_lt P rew hh]
    let a0 : A := Classical.arbitrary A
    refine le_trans ?_ (le_maxA (QstarAux P H rew h s) a0)
    rw [QstarAux_of_lt P rew hh]
    exact add_nonneg (hrew s a0) (kernelApply_nonneg P ih s a0)

lemma JstarAux_le_mul {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
    (P : Kernel S A) (H : ℕ) {rew : S → A → ℝ} {B : ℝ}
    (hrew : ∀ s a, rew s a ≤ B) :
    ∀ h ≤ H - 1, ∀ s : S, JstarAux P H rew h s ≤ (((H - 1) - h : ℕ) : ℝ) * B := by
  refine nat_backward_induction (H - 1) _ ?_ ?_
  · intro s
    rw [JstarAux_of_ge P rew le_rfl]
    simp
  · intro h hh ih s
    rw [JstarAux_of_lt P rew hh]
    apply maxA_le
    intro a
    rw [QstarAux_of_lt P rew hh]
    have hrem : (1 : ℝ) + (((H - 1) - (h + 1) : ℕ) : ℝ) = (((H - 1) - h : ℕ) : ℝ) := by
      have : 1 + ((H - 1) - (h + 1)) = (H - 1) - h := by omega
      exact_mod_cast this
    calc rew s a + kernelApply P (JstarAux P H rew (h + 1)) s a
        ≤ B + (((H - 1) - (h + 1) : ℕ) : ℝ) * B :=
          add_le_add (hrew s a) (kernelApply_le_const P ih s a)
      _ = (1 + (((H - 1) - (h + 1) : ℕ) : ℝ)) * B := by ring
      _ = (((H - 1) - h : ℕ) : ℝ) * B := by rw [hrem]

lemma QstarAux_le_mul {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
    (P : Kernel S A) (H : ℕ) {rew : S → A → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hrew : ∀ s a, rew s a ≤ B)
    {h : ℕ} (hh : h < H - 1) (s : S) (a : A) :
    QstarAux P H rew h s a ≤ ((H - 1 : ℕ) : ℝ) * B := by
  have h1 := le_maxA (QstarAux P H rew h s) a
  rw [← JstarAux_of_lt P rew hh] at h1
  have h2 := JstarAux_le_mul P H hrew h (le_of_lt hh) s
  have hsub : (((H - 1) - h : ℕ) : ℝ) ≤ ((H - 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_le (H - 1) h
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right hsub hB))

lemma JpolicyAux_eq_sum_occCond {S A : Type} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] (P : Kernel S A) {H : ℕ}
    (rew : S → A → ℝ) (π : Policy S A H) {h : ℕ} (hh : h ≤ H - 1) (s : S) :
    JpolicyAux P H rew π h s =
      ∑ t ∈ Finset.Ico h (H - 1),
        ∑ s' : S, ∑ a' : A, occCond P π h t s s' a' * rew s' a' := by
  exact unroll_policy_eq P π (H - 1) (Nat.sub_le H 1) (JpolicyAux P H rew π)
    (fun _ s' a' => rew s' a')
    (fun s' => JpolicyAux_of_ge P rew π le_rfl s')
    (fun h' hh' s' => JpolicyAux_of_lt P rew π hh' s')
    h hh s

-- Post-exploration damped inverse-count reward g(s, a) = 1 / (N(s, a) + N_thr).
def postReward {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (p : ValidParams S A) (τ : Fin (budgetK p) → Episode S A p.H) : S → A → ℝ :=
  tildeR (NthrVal p) (visitCount τ)

-- Section 14: Lemma 7 (Phase 1 Optimism and Upper Bound)

lemma one_add_div_pow_le_exp {H : ℕ} (hH : 0 < H) {c : ℝ} (hc : 0 ≤ c)
    {t : ℕ} (ht : t ≤ H) :
    (1 + c / (H : ℝ)) ^ t ≤ Real.exp c := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hbase0 : 0 ≤ 1 + c / (H : ℝ) := by positivity
  have hbase : 1 + c / (H : ℝ) ≤ Real.exp (c / (H : ℝ)) := by
    linarith [Real.add_one_le_exp (c / (H : ℝ))]
  calc (1 + c / (H : ℝ)) ^ t
      ≤ (Real.exp (c / (H : ℝ))) ^ t := pow_le_pow_left₀ hbase0 hbase t
    _ = Real.exp ((t : ℝ) * (c / (H : ℝ))) := (Real.exp_nat_mul _ t).symm
    _ ≤ Real.exp c := by
        apply Real.exp_le_exp.mpr
        have htH : (t : ℝ) ≤ (H : ℝ) := by exact_mod_cast ht
        have hrew : (t : ℝ) * (c / (H : ℝ)) = ((t : ℝ) / (H : ℝ)) * c := by ring
        rw [hrew]
        have hdiv : (t : ℝ) / (H : ℝ) ≤ 1 := (div_le_one hH_pos).mpr htH
        nlinarith

-- Lemma 7 Part 1: Optimism V_{k, h}^* <= Vtilde_{k, h} <= Vmax on E1.
theorem lemma7_part1 {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (p : ValidParams S A) (P : Kernel S A) {ω : Tape S A p.H (budgetK p)}
    (hE1 : EventE1 p P ω) (k : Fin (budgetK p)) :
    letI : Nonempty S := p.nonemptyS
    letI : Nonempty A := p.nonemptyA
    let hist := (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1
    ∀ h ≤ p.H - 1, ∀ s : S,
      JstarAux P p.H (tildeR (NthrVal p) (visitCount hist)) h s ≤
        Vtilde p.H (N0Val p) (NthrVal p) (VmaxVal p) (visitCount hist) (empKernel hist) h s ∧
      Vtilde p.H (N0Val p) (NthrVal p) (VmaxVal p) (visitCount hist) (empKernel hist) h s ≤
        VmaxVal p := by
  letI : Nonempty S := p.nonemptyS
  letI : Nonempty A := p.nonemptyA
  dsimp only
  set hist := (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1
  set Nk := visitCount hist
  set Phat := empKernel hist
  have hN0_ge : 1 ≤ N0Val p := N0Val_ge_one p
  have hNthr_pos : 0 < NthrVal p := NthrVal_pos p
  have hVmax_pos : 0 < VmaxVal p := VmaxVal_pos p
  have hH3 : (3 : ℝ) ≤ (p.H : ℝ) := by exact_mod_cast p.three_le_H
  have hH_pos : (0 : ℝ) < (p.H : ℝ) := by exact_mod_cast p.H_pos
  have hell_pos : 0 < ellVal p := by linarith [ellVal_gt_one p]
  have hbounds := Vtilde_bounds p.H (by linarith : 0 ≤ N0Val p) hNthr_pos hVmax_pos.le Nk Phat
  refine nat_backward_induction (p.H - 1) _ ?_ ?_
  · intro s
    rw [JstarAux_of_ge P _ le_rfl, Vtilde_of_ge p.H _ _ _ _ _ le_rfl]
    exact ⟨le_rfl, hVmax_pos.le⟩
  · intro h hh ih s
    refine ⟨?_, (hbounds h (le_of_lt hh) s).2⟩
    rw [JstarAux_of_lt P _ hh, Vtilde_of_lt p.H _ _ _ _ _ hh]
    apply maxA_mono
    intro a
    rw [Qtilde_of_lt p.H _ _ _ _ _ hh]
    have hQleVmax : QstarAux P p.H (tildeR (NthrVal p) Nk) h s a ≤ VmaxVal p := by
      have hrle : ∀ s' a', tildeR (NthrVal p) Nk s' a' ≤ 1 / NthrVal p := by
        intro s' a'
        unfold tildeR
        exact one_div_le_one_div_of_le hNthr_pos (by linarith [Nat.cast_nonneg (α := ℝ) (Nk s' a')])
      have hq := QstarAux_le_mul P p.H (by positivity : 0 ≤ 1 / NthrVal p) hrle hh s a
      unfold VmaxVal
      linarith [show ((p.H - 1 : ℕ) : ℝ) * (1 / NthrVal p) = ((p.H - 1 : ℕ) : ℝ) / NthrVal p by ring]
    by_cases hNlt : (Nk s a : ℝ) < N0Val p
    · have hb_eq : tildeB (N0Val p) (VmaxVal p) Nk s a = VmaxVal p := by
        unfold tildeB
        apply min_eq_left
        have hmax_le : ((max (Nk s a) 1 : ℕ) : ℝ) ≤ N0Val p := by
          by_cases h0 : Nk s a ≤ 1
          · have : max (Nk s a) 1 = 1 := max_eq_right h0
            rw [this]; norm_num; linarith
          · have : max (Nk s a) 1 = Nk s a := max_eq_left (by omega)
            rw [this]; linarith
        have hmax_pos : (0 : ℝ) < ((max (Nk s a) 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < max (Nk s a) 1)
        rw [le_div_iff₀ hmax_pos]
        nlinarith
      have hmin_eq : min (VmaxVal p) (tildeR (NthrVal p) Nk s a +
          (1 + 1 / (2 * (p.H : ℝ))) *
            kernelApply Phat (Vtilde p.H (N0Val p) (NthrVal p) (VmaxVal p) Nk Phat (h + 1)) s a +
          tildeB (N0Val p) (VmaxVal p) Nk s a) = VmaxVal p := by
        rw [hb_eq]
        apply min_eq_left
        have hr0 := tildeR_nonneg hNthr_pos Nk s a
        have hker0 := kernelApply_nonneg Phat (fun s' => (hbounds (h + 1) (by omega) s').1) s a
        have hfac0 : 0 ≤ 1 + 1 / (2 * (p.H : ℝ)) := by positivity
        nlinarith
      rw [hmin_eq]
      exact hQleVmax
    · push_neg at hNlt
      have hn1 : 1 ≤ Nk s a := by
        have h1 : (1 : ℝ) ≤ (Nk s a : ℝ) := hN0_ge.trans hNlt
        exact_mod_cast h1
      have hnK : Nk s a ≤ budgetK p * (p.H - 1) := by
        have h1 : Nk s a ≤ k.1 * (p.H - 1) := visitCount_le_mul hist s a
        have h2 : k.1 * (p.H - 1) ≤ budgetK p * (p.H - 1) :=
          Nat.mul_le_mul_right (p.H - 1) (le_of_lt k.2)
        exact h1.trans h2
      have hPhat_eq : ∀ s' : S, Phat.prob s a s' =
          (prefixEmpKernel p.x1 ω (Nk s a) hn1).prob s a s' :=
        fun s' => empKernel_simTrajPrefix_eq_prefixEmpKernel p.x1 (alg1Expl p) ω k.1 s a hn1 s'
      set Vnext := Vtilde p.H (N0Val p) (NthrVal p) (VmaxVal p) Nk Phat (h + 1)
      have hker_eq : kernelApply Phat Vnext s a =
          kernelApply (prefixEmpKernel p.x1 ω (Nk s a) hn1) Vnext s a := by
        unfold kernelApply
        refine Finset.sum_congr rfl fun s' _ => by rw [hPhat_eq s']
      have h6 := lemma6_part1 p P hE1 s a hn1 hnK (B := VmaxVal p) (η := 1 / (2 * (p.H : ℝ)))
        (by positivity) (fun s' => (hbounds (h + 1) (by omega) s').1)
        (fun s' => (hbounds (h + 1) (by omega) s').2)
      have hdiff_le : kernelApply P Vnext s a - kernelApply Phat Vnext s a ≤
          ∑ s' : S, |P.prob s a s' - (prefixEmpKernel p.x1 ω (Nk s a) hn1).prob s a s'| *
            Vnext s' := by
        rw [hker_eq]
        unfold kernelApply
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun s' _ => ?_
        have hsub : P.prob s a s' * Vnext s' -
            (prefixEmpKernel p.x1 ω (Nk s a) hn1).prob s a s' * Vnext s' =
            (P.prob s a s' - (prefixEmpKernel p.x1 ω (Nk s a) hn1).prob s a s') * Vnext s' := by ring
        rw [hsub]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) (hbounds (h + 1) (by omega) s').1
      have hcoef : 2 / (1 / (2 * (p.H : ℝ))) + 10 / 3 ≤ 8 * (p.H : ℝ) := by
        have hinv : 2 / (1 / (2 * (p.H : ℝ))) = 4 * (p.H : ℝ) := by
          field_simp [hH_pos.ne']; ring
        linarith
      have hNk_pos : (0 : ℝ) < (Nk s a : ℝ) := by exact_mod_cast (by omega : 0 < Nk s a)
      have hS_nonneg : (0 : ℝ) ≤ (Fintype.card S : ℝ) := Nat.cast_nonneg _
      have herr_le : (2 / (1 / (2 * (p.H : ℝ))) + 10 / 3) * (Fintype.card S : ℝ) *
          VmaxVal p * ellVal p / (Nk s a : ℝ) ≤ tildeB (N0Val p) (VmaxVal p) Nk s a := by
        have hmax_eq : max (Nk s a) 1 = Nk s a := max_eq_left hn1
        have hbd : N0Val p * VmaxVal p / ((max (Nk s a) 1 : ℕ) : ℝ) ≤ VmaxVal p := by
          rw [hmax_eq, div_le_iff₀ hNk_pos]
          nlinarith
        have hb_eq : tildeB (N0Val p) (VmaxVal p) Nk s a = N0Val p * VmaxVal p / (Nk s a : ℝ) := by
          unfold tildeB
          rw [min_eq_right hbd, hmax_eq]
        rw [hb_eq]
        refine div_le_div_of_nonneg_right ?_ hNk_pos.le
        unfold N0Val
        have hfac : 0 ≤ (Fintype.card S : ℝ) * VmaxVal p * ellVal p := by positivity
        have hmul := mul_le_mul_of_nonneg_right hcoef hfac
        linarith
      have hopt_ker : kernelApply P (JstarAux P p.H (tildeR (NthrVal p) Nk) (h + 1)) s a ≤
          (1 + 1 / (2 * (p.H : ℝ))) * kernelApply Phat Vnext s a +
            tildeB (N0Val p) (VmaxVal p) Nk s a := by
        have hih_ker : kernelApply P (JstarAux P p.H (tildeR (NthrVal p) Nk) (h + 1)) s a ≤
            kernelApply P Vnext s a := kernelApply_mono P (fun s' => (ih s').1) s a
        rw [← hker_eq] at h6
        linarith
      refine le_min hQleVmax ?_
      rw [QstarAux_of_lt P _ hh]
      linarith

-- Lemma 7 Part 2: One-step upper recursion for Vtilde_{k, h} along π_k on E1.
theorem lemma7_part2 {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (p : ValidParams S A) (P : Kernel S A) {ω : Tape S A p.H (budgetK p)}
    (hE1 : EventE1 p P ω) (k : Fin (budgetK p))
    {h : ℕ} (hh : h < p.H - 1) (s : S) :
    letI : Nonempty S := p.nonemptyS
    letI : Nonempty A := p.nonemptyA
    let hist := (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1
    let Nk := visitCount hist
    let Phat := empKernel hist
    let πk := alg1Expl p k.1 hist
    let a := πk ⟨h, by omega⟩ s
    Vtilde p.H (N0Val p) (NthrVal p) (VmaxVal p) Nk Phat h s ≤
      tildeR (NthrVal p) Nk s a + 2 * tildeB (N0Val p) (VmaxVal p) Nk s a +
        (1 + 1 / (p.H : ℝ)) *
          kernelApply P (Vtilde p.H (N0Val p) (NthrVal p) (VmaxVal p) Nk Phat (h + 1)) s a := by
  letI : Nonempty S := p.nonemptyS
  letI : Nonempty A := p.nonemptyA
  dsimp only
  set hist := (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1
  set Nk := visitCount hist
  set Phat := empKernel hist
  set πk := alg1Expl p k.1 hist
  set a := πk ⟨h, by omega⟩ s
  have hN0_ge : 1 ≤ N0Val p := N0Val_ge_one p
  have hNthr_pos : 0 < NthrVal p := NthrVal_pos p
  have hVmax_pos : 0 < VmaxVal p := VmaxVal_pos p
  have hH3 : (3 : ℝ) ≤ (p.H : ℝ) := by exact_mod_cast p.three_le_H
  have hH_pos : (0 : ℝ) < (p.H : ℝ) := by exact_mod_cast p.H_pos
  have hell_pos : 0 < ellVal p := by linarith [ellVal_gt_one p]
  have hbounds := Vtilde_bounds p.H (by linarith : 0 ≤ N0Val p) hNthr_pos hVmax_pos.le Nk Phat
  set Vnext := Vtilde p.H (N0Val p) (NthrVal p) (VmaxVal p) Nk Phat (h + 1)
  have hVnext0 : ∀ s', 0 ≤ Vnext s' := fun s' => (hbounds (h + 1) (by omega) s').1
  have hVnextB : ∀ s', Vnext s' ≤ VmaxVal p := fun s' => (hbounds (h + 1) (by omega) s').2
  by_cases hNlt : (Nk s a : ℝ) < N0Val p
  · have hb_eq : tildeB (N0Val p) (VmaxVal p) Nk s a = VmaxVal p := by
      unfold tildeB
      apply min_eq_left
      have hmax_le : ((max (Nk s a) 1 : ℕ) : ℝ) ≤ N0Val p := by
        by_cases h0 : Nk s a ≤ 1
        · have : max (Nk s a) 1 = 1 := max_eq_right h0
          rw [this]; norm_num; linarith
        · have : max (Nk s a) 1 = Nk s a := max_eq_left (by omega)
          rw [this]; linarith
      have hmax_pos : (0 : ℝ) < ((max (Nk s a) 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < max (Nk s a) 1)
      rw [le_div_iff₀ hmax_pos]
      nlinarith
    have hVle := (hbounds h (le_of_lt hh) s).2
    have hr0 := tildeR_nonneg hNthr_pos Nk s a
    have hker0 := kernelApply_nonneg P hVnext0 s a
    have hfac0 : 0 ≤ 1 + 1 / (p.H : ℝ) := by positivity
    rw [hb_eq]
    nlinarith
  · push_neg at hNlt
    have hn1 : 1 ≤ Nk s a := by
      have h1 : (1 : ℝ) ≤ (Nk s a : ℝ) := hN0_ge.trans hNlt
      exact_mod_cast h1
    have hnK : Nk s a ≤ budgetK p * (p.H - 1) := by
      have h1 : Nk s a ≤ k.1 * (p.H - 1) := visitCount_le_mul hist s a
      have h2 : k.1 * (p.H - 1) ≤ budgetK p * (p.H - 1) :=
        Nat.mul_le_mul_right (p.H - 1) (le_of_lt k.2)
      exact h1.trans h2
    have hNk_pos : (0 : ℝ) < (Nk s a : ℝ) := by exact_mod_cast (by omega : 0 < Nk s a)
    have hmax_eq : max (Nk s a) 1 = Nk s a := max_eq_left hn1
    have hb_eq : tildeB (N0Val p) (VmaxVal p) Nk s a = N0Val p * VmaxVal p / (Nk s a : ℝ) := by
      unfold tildeB
      have hbd : N0Val p * VmaxVal p / ((max (Nk s a) 1 : ℕ) : ℝ) ≤ VmaxVal p := by
        rw [hmax_eq, div_le_iff₀ hNk_pos]
        nlinarith
      rw [min_eq_right hbd, hmax_eq]
    have hPhat_eq : ∀ s' : S, Phat.prob s a s' =
        (prefixEmpKernel p.x1 ω (Nk s a) hn1).prob s a s' :=
      fun s' => empKernel_simTrajPrefix_eq_prefixEmpKernel p.x1 (alg1Expl p) ω k.1 s a hn1 s'
    have hker_eq : kernelApply Phat Vnext s a =
        kernelApply (prefixEmpKernel p.x1 ω (Nk s a) hn1) Vnext s a := by
      unfold kernelApply
      refine Finset.sum_congr rfl fun s' _ => by rw [hPhat_eq s']
    have ha_eq : a = argmaxA (Qtilde p.H (N0Val p) (NthrVal p) (VmaxVal p) Nk Phat h s) := by
      unfold a πk alg1Expl phase1Policy
      simp [hh, hist, Nk, Phat]
    have hVeq : Vtilde p.H (N0Val p) (NthrVal p) (VmaxVal p) Nk Phat h s =
        Qtilde p.H (N0Val p) (NthrVal p) (VmaxVal p) Nk Phat h s a := by
      rw [Vtilde_of_lt p.H _ _ _ _ _ hh, ha_eq]
      exact (eval_argmaxA (Qtilde p.H (N0Val p) (NthrVal p) (VmaxVal p) Nk Phat h s)).symm
    have hVle : Vtilde p.H (N0Val p) (NthrVal p) (VmaxVal p) Nk Phat h s ≤
        tildeR (NthrVal p) Nk s a +
          (1 + 1 / (2 * (p.H : ℝ))) * kernelApply Phat Vnext s a +
          tildeB (N0Val p) (VmaxVal p) Nk s a := by
      rw [hVeq, Qtilde_of_lt p.H _ _ _ _ _ hh]
      exact min_le_right _ _
    have h6 := lemma6_part2 p P hE1 s a hn1 hnK (B := VmaxVal p) (η := 1 / (4 * (p.H : ℝ)))
      (by positivity) hVnext0 hVnextB
    have hdiff_le : kernelApply Phat Vnext s a - kernelApply P Vnext s a ≤
        ∑ s' : S, |(prefixEmpKernel p.x1 ω (Nk s a) hn1).prob s a s' - P.prob s a s'| *
          Vnext s' := by
      rw [hker_eq]
      unfold kernelApply
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun s' _ => ?_
      have hsub : (prefixEmpKernel p.x1 ω (Nk s a) hn1).prob s a s' * Vnext s' -
          P.prob s a s' * Vnext s' =
          ((prefixEmpKernel p.x1 ω (Nk s a) hn1).prob s a s' - P.prob s a s') * Vnext s' := by ring
      rw [hsub]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (hVnext0 s')
    have hcoef1 : 1 / (2 * (1 / (4 * (p.H : ℝ)))) + 2 / 3 ≤ 3 * (p.H : ℝ) := by
      have hinv : 1 / (2 * (1 / (4 * (p.H : ℝ)))) = 2 * (p.H : ℝ) := by
        field_simp [hH_pos.ne']; ring
      linarith
    have hPhat_le : kernelApply Phat Vnext s a ≤
        (1 + 1 / (4 * (p.H : ℝ))) * kernelApply P Vnext s a +
          3 * (p.H : ℝ) * (Fintype.card S : ℝ) * VmaxVal p * ellVal p / (Nk s a : ℝ) := by
      have hfac : 0 ≤ (Fintype.card S : ℝ) * VmaxVal p * ellVal p / (Nk s a : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_right hcoef1 hfac
      have hrew1 : (1 / (2 * (1 / (4 * (p.H : ℝ)))) + 2 / 3) *
          ((Fintype.card S : ℝ) * VmaxVal p * ellVal p / (Nk s a : ℝ)) =
          (1 / (2 * (1 / (4 * (p.H : ℝ)))) + 2 / 3) * (Fintype.card S : ℝ) *
            VmaxVal p * ellVal p / (Nk s a : ℝ) := by ring
      have hrew2 : 3 * (p.H : ℝ) * ((Fintype.card S : ℝ) * VmaxVal p * ellVal p / (Nk s a : ℝ)) =
          3 * (p.H : ℝ) * (Fintype.card S : ℝ) * VmaxVal p * ellVal p / (Nk s a : ℝ) := by ring
      linarith
    have hmul_ker : (1 + 1 / (2 * (p.H : ℝ))) * kernelApply Phat Vnext s a ≤
        (1 + 1 / (p.H : ℝ)) * kernelApply P Vnext s a + tildeB (N0Val p) (VmaxVal p) Nk s a := by
      have h12 : (1 + 1 / (2 * (p.H : ℝ))) * (1 + 1 / (4 * (p.H : ℝ))) ≤ 1 + 1 / (p.H : ℝ) := by
        have hexp : (1 + 1 / (2 * (p.H : ℝ))) * (1 + 1 / (4 * (p.H : ℝ))) =
            1 + 3 / (4 * (p.H : ℝ)) + 1 / (8 * (p.H : ℝ) ^ 2) := by
          field_simp [hH_pos.ne']; ring
        have hrem : 1 / (8 * (p.H : ℝ) ^ 2) ≤ 1 / (4 * (p.H : ℝ)) := by
          exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
        have hsum : 3 / (4 * (p.H : ℝ)) + 1 / (4 * (p.H : ℝ)) = 1 / (p.H : ℝ) := by
          field_simp [hH_pos.ne']; ring
        linarith
      have h3le8 : (1 + 1 / (2 * (p.H : ℝ))) * 3 ≤ 8 := by
        have h1 : 1 / (2 * (p.H : ℝ)) ≤ 1 / 6 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
      have hstep1 := mul_le_mul_of_nonneg_left hPhat_le (by positivity : 0 ≤ 1 + 1 / (2 * (p.H : ℝ)))
      have hker0 := kernelApply_nonneg P hVnext0 s a
      have hterm1 : (1 + 1 / (2 * (p.H : ℝ))) * ((1 + 1 / (4 * (p.H : ℝ))) * kernelApply P Vnext s a) ≤
          (1 + 1 / (p.H : ℝ)) * kernelApply P Vnext s a := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h12 hker0
      have hterm2 : (1 + 1 / (2 * (p.H : ℝ))) *
          (3 * (p.H : ℝ) * (Fintype.card S : ℝ) * VmaxVal p * ellVal p / (Nk s a : ℝ)) ≤
          tildeB (N0Val p) (VmaxVal p) Nk s a := by
        rw [hb_eq]
        unfold N0Val
        have hnn : 0 ≤ (p.H : ℝ) * (Fintype.card S : ℝ) * VmaxVal p * ellVal p / (Nk s a : ℝ) := by
          positivity
        have hmul := mul_le_mul_of_nonneg_right h3le8 hnn
        have hl : (1 + 1 / (2 * (p.H : ℝ))) * 3 *
            ((p.H : ℝ) * (Fintype.card S : ℝ) * VmaxVal p * ellVal p / (Nk s a : ℝ)) =
            (1 + 1 / (2 * (p.H : ℝ))) *
              (3 * (p.H : ℝ) * (Fintype.card S : ℝ) * VmaxVal p * ellVal p / (Nk s a : ℝ)) := by ring
        have hr : 8 * ((p.H : ℝ) * (Fintype.card S : ℝ) * VmaxVal p * ellVal p / (Nk s a : ℝ)) =
            8 * (p.H : ℝ) * (Fintype.card S : ℝ) * ellVal p * VmaxVal p / (Nk s a : ℝ) := by ring
        linarith
      linarith
    linarith

-- Lemma 7 Part 3: Unrolled upper bound on V_{k, 1}^*(x_1) and Vtilde_{k, 1}(x_1) on E1.
theorem lemma7_part3 {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (p : ValidParams S A) (P : Kernel S A) {ω : Tape S A p.H (budgetK p)}
    (hE1 : EventE1 p P ω) (k : Fin (budgetK p)) :
    letI : Nonempty S := p.nonemptyS
    letI : Nonempty A := p.nonemptyA
    let hist := (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1
    let Nk := visitCount hist
    let Phat := empKernel hist
    let πk := alg1Expl p k.1 hist
    JstarAux P p.H (tildeR (NthrVal p) Nk) 0 p.x1 ≤
      Vtilde p.H (N0Val p) (NthrVal p) (VmaxVal p) Nk Phat 0 p.x1 ∧
    Vtilde p.H (N0Val p) (NthrVal p) (VmaxVal p) Nk Phat 0 p.x1 ≤
      Real.exp 1 * (∑ s : S, ∑ a : A, aggOcc P p.x1 πk s a * tildeR (NthrVal p) Nk s a) +
      2 * Real.exp 1 * (∑ s : S, ∑ a : A, aggOcc P p.x1 πk s a * tildeB (N0Val p) (VmaxVal p) Nk s a) := by
  letI : Nonempty S := p.nonemptyS
  letI : Nonempty A := p.nonemptyA
  dsimp only
  set hist := (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1
  set Nk := visitCount hist
  set Phat := empKernel hist
  set πk := alg1Expl p k.1 hist
  refine ⟨(lemma7_part1 p P hE1 k 0 (Nat.zero_le _) p.x1).1, ?_⟩
  have hunroll := unroll_policy_le P πk (p.H - 1) (Nat.sub_le p.H 1)
    (1 + 1 / (p.H : ℝ)) (by positivity)
    (Vtilde p.H (N0Val p) (NthrVal p) (VmaxVal p) Nk Phat)
    (fun _ s a => tildeR (NthrVal p) Nk s a + 2 * tildeB (N0Val p) (VmaxVal p) Nk s a)
    (fun s => Vtilde_of_ge p.H _ _ _ _ _ le_rfl s)
    (fun h hh s => lemma7_part2 p P hE1 k hh s)
    0 (Nat.zero_le _) p.x1
  have hico : Finset.Ico 0 (p.H - 1) = Finset.range (p.H - 1) :=
    congrFun Nat.Ico_zero_eq_range (p.H - 1)
  rw [hico] at hunroll
  have hN0_ge : 0 ≤ N0Val p := by linarith [N0Val_ge_one p]
  have hNthr_pos : 0 < NthrVal p := NthrVal_pos p
  have hVmax_pos : 0 < VmaxVal p := VmaxVal_pos p
  have hbound_e : ∑ t ∈ Finset.range (p.H - 1),
      (1 + 1 / (p.H : ℝ)) ^ (t - 0) *
        ∑ s : S, ∑ a : A, occCond P πk 0 t p.x1 s a *
          (tildeR (NthrVal p) Nk s a + 2 * tildeB (N0Val p) (VmaxVal p) Nk s a) ≤
      ∑ t ∈ Finset.range (p.H - 1),
      Real.exp 1 *
        ∑ s : S, ∑ a : A, occAt P p.x1 πk t s a *
          (tildeR (NthrVal p) Nk s a + 2 * tildeB (N0Val p) (VmaxVal p) Nk s a) := by
    refine Finset.sum_le_sum fun t ht => ?_
    have htH : t ≤ p.H := by
      have := Finset.mem_range.mp ht; omega
    have hpow : (1 + 1 / (p.H : ℝ)) ^ (t - 0) ≤ Real.exp 1 := by
      simpa using one_add_div_pow_le_exp p.H_pos zero_le_one htH
    have hinner_nn : 0 ≤ ∑ s : S, ∑ a : A, occCond P πk 0 t p.x1 s a *
        (tildeR (NthrVal p) Nk s a + 2 * tildeB (N0Val p) (VmaxVal p) Nk s a) :=
      Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun a _ =>
        mul_nonneg (occCond_nonneg P πk 0 t p.x1 s a)
          (add_nonneg (tildeR_nonneg hNthr_pos Nk s a)
            (mul_nonneg (by norm_num) (tildeB_nonneg hN0_ge hVmax_pos.le Nk s a)))
    exact mul_le_mul_of_nonneg_right hpow hinner_nn
  have hrearr : ∑ t ∈ Finset.range (p.H - 1),
      Real.exp 1 *
        ∑ s : S, ∑ a : A, occAt P p.x1 πk t s a *
          (tildeR (NthrVal p) Nk s a + 2 * tildeB (N0Val p) (VmaxVal p) Nk s a) =
      Real.exp 1 * (∑ s : S, ∑ a : A, aggOcc P p.x1 πk s a * tildeR (NthrVal p) Nk s a) +
      2 * Real.exp 1 * (∑ s : S, ∑ a : A, aggOcc P p.x1 πk s a * tildeB (N0Val p) (VmaxVal p) Nk s a) := by
    rw [← Finset.mul_sum]
    have hsplit : ∑ t ∈ Finset.range (p.H - 1),
        ∑ s : S, ∑ a : A, occAt P p.x1 πk t s a *
          (tildeR (NthrVal p) Nk s a + 2 * tildeB (N0Val p) (VmaxVal p) Nk s a) =
        (∑ s : S, ∑ a : A, aggOcc P p.x1 πk s a * tildeR (NthrVal p) Nk s a) +
        2 * (∑ s : S, ∑ a : A, aggOcc P p.x1 πk s a * tildeB (N0Val p) (VmaxVal p) Nk s a) := by
      have hterm : ∀ t ∈ Finset.range (p.H - 1),
          ∑ s : S, ∑ a : A, occAt P p.x1 πk t s a *
            (tildeR (NthrVal p) Nk s a + 2 * tildeB (N0Val p) (VmaxVal p) Nk s a) =
          (∑ s : S, ∑ a : A, occAt P p.x1 πk t s a * tildeR (NthrVal p) Nk s a) +
          2 * (∑ s : S, ∑ a : A, occAt P p.x1 πk t s a * tildeB (N0Val p) (VmaxVal p) Nk s a) := by
        intro t _
        have h1 : ∀ s : S, ∑ a : A, occAt P p.x1 πk t s a *
            (tildeR (NthrVal p) Nk s a + 2 * tildeB (N0Val p) (VmaxVal p) Nk s a) =
            (∑ a : A, occAt P p.x1 πk t s a * tildeR (NthrVal p) Nk s a) +
            2 * (∑ a : A, occAt P p.x1 πk t s a * tildeB (N0Val p) (VmaxVal p) Nk s a) := by
          intro s
          have h2 : ∀ a : A, occAt P p.x1 πk t s a *
              (tildeR (NthrVal p) Nk s a + 2 * tildeB (N0Val p) (VmaxVal p) Nk s a) =
              occAt P p.x1 πk t s a * tildeR (NthrVal p) Nk s a +
              2 * (occAt P p.x1 πk t s a * tildeB (N0Val p) (VmaxVal p) Nk s a) := by
            intro a; ring
          simp_rw [h2, Finset.sum_add_distrib, ← Finset.mul_sum]
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_mul]; rfl
      · congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_mul]; rfl
    rw [hsplit]
    ring
  exact hunroll.trans (hbound_e.trans hrearr.le)

-- Section 15: Log-Telescoping and Proposition 1 (Phase 1 Coverage Bound)

lemma div_sub_le_log_div {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    (v - u) / v ≤ Real.log (v / u) := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  have h1 : (v - u) / v = 1 - u / v := by
    field_simp [hv.ne']
  have h2 : Real.log (u / v) ≤ u / v - 1 := Real.log_le_sub_one_of_pos (div_pos hu hv)
  have h3 : Real.log (v / u) = -Real.log (u / v) := by
    rw [Real.log_div hv.ne' hu.ne', Real.log_div hu.ne' hv.ne']; ring
  linarith

lemma sum_div_sub_le_log_telescoping (D : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (hD0 : D 0 = 0) (hmono : ∀ k, D k ≤ D (k + 1)) :
    ∀ K : ℕ,
      ∑ k : Fin K, (D (k.1 + 1) - D k.1) / (D (k.1 + 1) + c) ≤
        Real.log ((D K + c) / c) := by
  have hDnn : ∀ k, 0 ≤ D k := by
    intro k
    induction k with
    | zero => linarith
    | succ k ih => linarith [hmono k]
  intro K
  induction K with
  | zero =>
    simp [hD0, hc.ne']
  | succ K ih =>
    rw [Fin.sum_univ_castSucc]
    have hlast : (D (K + 1) - D K) / (D (K + 1) + c) ≤
        Real.log ((D (K + 1) + c) / (D K + c)) := by
      have hrew : (D (K + 1) - D K) / (D (K + 1) + c) =
          ((D (K + 1) + c) - (D K + c)) / (D (K + 1) + c) := by ring
      rw [hrew]
      exact div_sub_le_log_div (by linarith [hDnn K]) (by linarith [hmono K])
    have hlog_add : Real.log ((D K + c) / c) + Real.log ((D (K + 1) + c) / (D K + c)) =
        Real.log ((D (K + 1) + c) / c) := by
      have h1 : 0 < (D K + c) / c := div_pos (by linarith [hDnn K]) hc
      have h2 : 0 < (D (K + 1) + c) / (D K + c) :=
        div_pos (by linarith [hDnn (K + 1)]) (by linarith [hDnn K])
      rw [← Real.log_mul h1.ne' h2.ne']
      congr 1
      have hDK : D K + c ≠ 0 := by linarith [hDnn K]
      field_simp [hc.ne', hDK]
    have hcast : ∀ j : Fin K,
        (D ((Fin.castSucc j).1 + 1) - D (Fin.castSucc j).1) / (D ((Fin.castSucc j).1 + 1) + c) =
          (D (j.1 + 1) - D j.1) / (D (j.1 + 1) + c) := fun _ => rfl
    simp_rw [hcast]
    have hlast' : (D ((Fin.last K).1 + 1) - D (Fin.last K).1) / (D ((Fin.last K).1 + 1) + c) =
        (D (K + 1) - D K) / (D (K + 1) + c) := rfl
    rw [hlast']
    linarith

-- Helper 1 for Proposition 1: per-(s, a) cumulative exploration reward sum <= 2 * log(K + 1).
lemma phase1_reward_sum_le {S A : Type} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A]
    (p : ValidParams S A) (P : Kernel S A) {ω : Tape S A p.H (budgetK p)}
    (hE4 : EventE4 p P ω) (s : S) (a : A) :
    ∑ k : Fin (budgetK p),
      aggOcc P p.x1 (alg1Expl p k.1 (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1) s a *
        tildeR (NthrVal p) (visitCount (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1) s a ≤
      2 * Real.log ((budgetK p : ℝ) + 1) := by
  let K := budgetK p
  let H' := p.H - 1
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast budgetK_pos p
  have hS5 : (5 : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast p.hS
  have hH3 : (3 : ℝ) ≤ (p.H : ℝ) := by exact_mod_cast p.three_le_H
  have hH'le : (H' : ℝ) ≤ (p.H : ℝ) := by exact_mod_cast Nat.sub_le p.H 1
  have hell1 : 1 < ellVal p := ellVal_gt_one p
  have hlogK0 : 0 < Real.log ((K : ℝ) + 1) := log_K_add_one_pos p
  have hNthr_pos : 0 < NthrVal p := NthrVal_pos p
  let D : ℕ → ℝ := fun m =>
    cumAggOcc P p.x1 (alg1Expl p) m (simTrajPrefix p.x1 (alg1Expl p) ω m).1 s a
  let dk : ℕ → ℝ := fun m =>
    aggOcc P p.x1 (alg1Expl p m (simTrajPrefix p.x1 (alg1Expl p) ω m).1) s a
  let NkFn : ℕ → ℕ := fun m =>
    visitCount (simTrajPrefix p.x1 (alg1Expl p) ω m).1 s a
  have hD0 : D 0 = 0 := by simp [D, cumAggOcc]
  have hDsucc : ∀ m : ℕ, D (m + 1) = D m + dk m := by
    intro m; unfold D dk; simp only [simTrajPrefix]
    exact cumAggOcc_snocFun P p.x1 (alg1Expl p) m _ _ s a
  have hdk_nn : ∀ m : ℕ, 0 ≤ dk m := fun m => aggOcc_nonneg P p.x1 _ s a
  have hdk_le : ∀ m : ℕ, dk m ≤ (H' : ℝ) := fun m => aggOcc_le_Hpred P p.x1 _ s a
  have hD_mono : ∀ m : ℕ, D m ≤ D (m + 1) := fun m => by linarith [hDsucc m, hdk_nn m]
  have hD_nonneg : ∀ m : ℕ, 0 ≤ D m := by
    intro m; induction m with
    | zero => linarith [hD0]
    | succ m ihm => exact ihm.trans (hD_mono m)
  have hD_le_mul : ∀ m : ℕ, D m ≤ (m : ℝ) * (H' : ℝ) := by
    intro m; induction m with
    | zero => simp [hD0]
    | succ m ih => rw [hDsucc m]; push_cast; linarith [hdk_le m]
  have hE4_m : ∀ (m : ℕ) (hm : m ≤ K), D m ≤ 2 * (NkFn m : ℝ) + 2 * (H' : ℝ) * ellVal p := by
    intro m hm
    have h4 := hE4 s a m hm
    unfold simTraj at h4
    rw [simTrajPrefix_prefix p.x1 (alg1Expl p) ω K m hm] at h4
    exact h4
  have h3H_lt_Nthr : 3 * (p.H : ℝ) * ellVal p ≤ NthrVal p := by
    unfold NthrVal
    have h1 : (15 : ℝ) ≤ (p.H : ℝ) * (Fintype.card S : ℝ) := by nlinarith
    have h2 : (1 : ℝ) ≤ 1 + Real.log ((K : ℝ) + 1) := by linarith
    have h3 : 3 * (p.H : ℝ) ≤ 32 * (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) := by
      have hHS : 15 * (p.H : ℝ) ≤ (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) := by nlinarith
      nlinarith
    have h4 : 3 * (p.H : ℝ) * ellVal p ≤
        32 * (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * ellVal p := by nlinarith
    have h5 : 0 ≤ 32 * (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * ellVal p := by positivity
    calc 3 * (p.H : ℝ) * ellVal p
        ≤ 32 * (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * ellVal p := h4
      _ ≤ 32 * (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * ellVal p *
          (1 + Real.log ((budgetK p : ℝ) + 1)) := by nlinarith
  have hH'_le_Nthr : (H' : ℝ) ≤ NthrVal p := by nlinarith
  have hterm : ∀ k : Fin K,
      dk k.1 * tildeR (NthrVal p) (visitCount (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1) s a ≤
        2 * ((D (k.1 + 1) - D k.1) / (D (k.1 + 1) + NthrVal p)) := by
    intro k
    unfold tildeR
    have hdom : D (k.1 + 1) + NthrVal p ≤ 2 * ((NkFn k.1 : ℝ) + NthrVal p) := by
      have h1 := hE4_m k.1 (le_of_lt k.2)
      have h2 := hDsucc k.1
      have h3 := hdk_le k.1
      have h4 : 2 * (H' : ℝ) * ellVal p + (H' : ℝ) ≤ 3 * (p.H : ℝ) * ellVal p := by nlinarith
      linarith
    have hDpos : 0 < D (k.1 + 1) + NthrVal p := by linarith [hD_nonneg (k.1 + 1)]
    have hNpos : 0 < (NkFn k.1 : ℝ) + NthrVal p := by
      linarith [Nat.cast_nonneg (α := ℝ) (NkFn k.1)]
    have hinv : 1 / ((NkFn k.1 : ℝ) + NthrVal p) ≤ 2 / (D (k.1 + 1) + NthrVal p) := by
      rw [div_le_div_iff₀ hNpos hDpos]; linarith
    have hdiff : D (k.1 + 1) - D k.1 = dk k.1 := by linarith [hDsucc k.1]
    rw [hdiff]
    have hmul := mul_le_mul_of_nonneg_left hinv (hdk_nn k.1)
    have hl : dk k.1 * (2 / (D (k.1 + 1) + NthrVal p)) =
        2 * (dk k.1 / (D (k.1 + 1) + NthrVal p)) := by ring
    linarith
  calc ∑ k : Fin K,
        dk k.1 * tildeR (NthrVal p) (visitCount (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1) s a
      ≤ ∑ k : Fin K, 2 * ((D (k.1 + 1) - D k.1) / (D (k.1 + 1) + NthrVal p)) :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = 2 * ∑ k : Fin K, (D (k.1 + 1) - D k.1) / (D (k.1 + 1) + NthrVal p) := by
        rw [← Finset.mul_sum]
    _ ≤ 2 * Real.log ((D K + NthrVal p) / NthrVal p) :=
        mul_le_mul_of_nonneg_left
          (sum_div_sub_le_log_telescoping D (NthrVal p) hNthr_pos hD0 hD_mono K) (by norm_num)
    _ ≤ 2 * Real.log ((K : ℝ) + 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        apply Real.log_le_log (div_pos (by linarith [hD_nonneg K]) hNthr_pos)
        rw [div_le_iff₀ hNthr_pos]
        have hDK : D K ≤ (K : ℝ) * (H' : ℝ) := hD_le_mul K
        have hKH : (K : ℝ) * (H' : ℝ) ≤ (K : ℝ) * NthrVal p :=
          mul_le_mul_of_nonneg_left hH'_le_Nthr hK_pos.le
        linarith

-- Helper 2 for Proposition 1: per-(s, a) cumulative exploration bonus sum <= 3 / 4.
lemma phase1_bonus_sum_le {S A : Type} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A]
    (p : ValidParams S A) (P : Kernel S A) {ω : Tape S A p.H (budgetK p)}
    (hE4 : EventE4 p P ω) (s : S) (a : A) :
    ∑ k : Fin (budgetK p),
      aggOcc P p.x1 (alg1Expl p k.1 (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1) s a *
        tildeB (N0Val p) (VmaxVal p) (visitCount (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1) s a ≤
      3 / 4 := by
  let K := budgetK p
  let H' := p.H - 1
  have hS5 : (5 : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast p.hS
  have hH3 : (3 : ℝ) ≤ (p.H : ℝ) := by exact_mod_cast p.three_le_H
  have hH'le : (H' : ℝ) ≤ (p.H : ℝ) := by exact_mod_cast Nat.sub_le p.H 1
  have hH'_pos : (0 : ℝ) < (H' : ℝ) := by
    have := p.two_le_Hpred; exact_mod_cast (by omega : 0 < H')
  have hell1 : 1 < ellVal p := ellVal_gt_one p
  have hlogK0 : 0 < Real.log ((K : ℝ) + 1) := log_K_add_one_pos p
  have hN0_ge : 1 ≤ N0Val p := N0Val_ge_one p
  have hVmax_pos : 0 < VmaxVal p := VmaxVal_pos p
  let D : ℕ → ℝ := fun m =>
    cumAggOcc P p.x1 (alg1Expl p) m (simTrajPrefix p.x1 (alg1Expl p) ω m).1 s a
  let dk : ℕ → ℝ := fun m =>
    aggOcc P p.x1 (alg1Expl p m (simTrajPrefix p.x1 (alg1Expl p) ω m).1) s a
  let NkFn : ℕ → ℕ := fun m =>
    visitCount (simTrajPrefix p.x1 (alg1Expl p) ω m).1 s a
  have hD0 : D 0 = 0 := by simp [D, cumAggOcc]
  have hDsucc : ∀ m : ℕ, D (m + 1) = D m + dk m := by
    intro m; unfold D dk; simp only [simTrajPrefix]
    exact cumAggOcc_snocFun P p.x1 (alg1Expl p) m _ _ s a
  have hdk_nn : ∀ m : ℕ, 0 ≤ dk m := fun m => aggOcc_nonneg P p.x1 _ s a
  have hdk_le : ∀ m : ℕ, dk m ≤ (H' : ℝ) := fun m => aggOcc_le_Hpred P p.x1 _ s a
  have hD_mono : ∀ m : ℕ, D m ≤ D (m + 1) := fun m => by linarith [hDsucc m, hdk_nn m]
  have hD_nonneg : ∀ m : ℕ, 0 ≤ D m := by
    intro m; induction m with
    | zero => linarith [hD0]
    | succ m ihm => exact ihm.trans (hD_mono m)
  have hD_le_mul : ∀ m : ℕ, D m ≤ (m : ℝ) * (H' : ℝ) := by
    intro m; induction m with
    | zero => simp [hD0]
    | succ m ih => rw [hDsucc m]; push_cast; linarith [hdk_le m]
  have hE4_m : ∀ (m : ℕ) (hm : m ≤ K), D m ≤ 2 * (NkFn m : ℝ) + 2 * (H' : ℝ) * ellVal p := by
    intro m hm
    have h4 := hE4 s a m hm
    unfold simTraj at h4
    rw [simTrajPrefix_prefix p.x1 (alg1Expl p) ω K m hm] at h4
    exact h4
  have h4H_le_N0 : 4 * (p.H : ℝ) * ellVal p ≤ N0Val p := by
    unfold N0Val
    have h1 : 4 * (p.H : ℝ) ≤ 8 * (p.H : ℝ) * (Fintype.card S : ℝ) := by nlinarith
    nlinarith
  let Ilt : Finset (Fin K) := Finset.univ.filter fun k : Fin K => (NkFn k.1 : ℝ) < N0Val p
  let Ige : Finset (Fin K) := Finset.univ.filter fun k : Fin K => ¬ ((NkFn k.1 : ℝ) < N0Val p)
  have hpart : ∑ k : Fin K,
      dk k.1 * tildeB (N0Val p) (VmaxVal p) (visitCount (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1) s a =
      (∑ k ∈ Ilt, dk k.1 * tildeB (N0Val p) (VmaxVal p)
        (visitCount (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1) s a) +
      (∑ k ∈ Ige, dk k.1 * tildeB (N0Val p) (VmaxVal p)
        (visitCount (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1) s a) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k : Fin K => (NkFn k.1 : ℝ) < N0Val p) _).symm
  have hIlt : ∑ k ∈ Ilt, dk k.1 * tildeB (N0Val p) (VmaxVal p)
      (visitCount (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1) s a ≤
      3 * N0Val p * VmaxVal p := by
    by_cases hne : Ilt.Nonempty
    · let k0 := Ilt.max' hne
      have hk0_lt : (NkFn k0.1 : ℝ) < N0Val p := (Finset.mem_filter.mp (Finset.max'_mem Ilt hne)).2
      have hle_Vmax : ∀ k ∈ Ilt,
          dk k.1 * tildeB (N0Val p) (VmaxVal p)
            (visitCount (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1) s a ≤
            VmaxVal p * dk k.1 := by
        intro k _
        have hb : tildeB (N0Val p) (VmaxVal p)
            (visitCount (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1) s a ≤ VmaxVal p :=
          min_le_left _ _
        have hmul := mul_le_mul_of_nonneg_left hb (hdk_nn k.1)
        linarith
      have hsum_dk : ∑ k ∈ Ilt, dk k.1 ≤ D (k0.1 + 1) := by
        have hDsum : ∀ m : ℕ, D m = ∑ j : Fin m, dk j.1 := by
          intro m; induction m with
          | zero => simp [hD0]
          | succ m ihm => rw [hDsucc m, ihm, Fin.sum_univ_castSucc]; rfl
        rw [hDsum (k0.1 + 1)]
        have hsub : ∑ k ∈ Ilt, dk k.1 ≤
            ∑ k : Fin K, if k.1 < k0.1 + 1 then dk k.1 else 0 := by
          have h1 : ∑ k ∈ Ilt, dk k.1 = ∑ k ∈ Ilt, (if k.1 < k0.1 + 1 then dk k.1 else 0) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hkle : k ≤ k0 := Finset.le_max' Ilt k hk
            rw [if_pos (Nat.lt_succ_of_le hkle)]
          rw [h1]
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Ilt) ?_
          intro k _ _
          split_ifs
          · exact hdk_nn k.1
          · exact le_rfl
        have heq_range : (∑ k : Fin K, if k.1 < k0.1 + 1 then dk k.1 else 0) =
            ∑ j : Fin (k0.1 + 1), dk j.1 := by
          rw [Fin.sum_univ_eq_sum_range (fun j => if j < k0.1 + 1 then dk j else 0) K]
          rw [Fin.sum_univ_eq_sum_range dk (k0.1 + 1)]
          rw [← Finset.sum_filter]
          have hfilt : (Finset.range K).filter (· < k0.1 + 1) = Finset.range (k0.1 + 1) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_range]; have := k0.2; omega
          rw [hfilt]
        linarith
      have hDk0 : D (k0.1 + 1) ≤ 3 * N0Val p := by
        have h1 := hE4_m k0.1 (le_of_lt k0.2)
        have h2 := hDsucc k0.1
        have h3 := hdk_le k0.1
        have h4 : 2 * (H' : ℝ) * ellVal p + (H' : ℝ) ≤ 4 * (p.H : ℝ) * ellVal p := by nlinarith
        linarith
      calc ∑ k ∈ Ilt, dk k.1 * tildeB (N0Val p) (VmaxVal p)
            (visitCount (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1) s a
          ≤ ∑ k ∈ Ilt, VmaxVal p * dk k.1 := Finset.sum_le_sum hle_Vmax
        _ = VmaxVal p * ∑ k ∈ Ilt, dk k.1 := (Finset.mul_sum _ _ _).symm
        _ ≤ VmaxVal p * D (k0.1 + 1) := mul_le_mul_of_nonneg_left hsum_dk hVmax_pos.le
        _ ≤ VmaxVal p * (3 * N0Val p) := mul_le_mul_of_nonneg_left hDk0 hVmax_pos.le
        _ = 3 * N0Val p * VmaxVal p := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      positivity
  have hIge : ∑ k ∈ Ige, dk k.1 * tildeB (N0Val p) (VmaxVal p)
      (visitCount (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1) s a ≤
      3 * N0Val p * VmaxVal p * Real.log ((K : ℝ) + 1) := by
    have hterm : ∀ k ∈ Ige,
        dk k.1 * tildeB (N0Val p) (VmaxVal p)
          (visitCount (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1) s a ≤
        3 * N0Val p * VmaxVal p * ((D (k.1 + 1) - D k.1) / (D (k.1 + 1) + (H' : ℝ))) := by
      intro k hk
      have hgeN0 : N0Val p ≤ (NkFn k.1 : ℝ) := by
        have := (Finset.mem_filter.mp hk).2; linarith
      have hn1 : 1 ≤ NkFn k.1 := by
        have h1 : (1 : ℝ) ≤ (NkFn k.1 : ℝ) := hN0_ge.trans hgeN0
        exact_mod_cast h1
      have hNk_pos : (0 : ℝ) < (NkFn k.1 : ℝ) := by exact_mod_cast (by omega : 0 < NkFn k.1)
      have hmax_eq : max (NkFn k.1) 1 = NkFn k.1 := max_eq_left hn1
      have hb_le : tildeB (N0Val p) (VmaxVal p)
          (visitCount (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1) s a ≤
          N0Val p * VmaxVal p / (NkFn k.1 : ℝ) := by
        unfold tildeB
        change min (VmaxVal p) (N0Val p * VmaxVal p / ((max (NkFn k.1) 1 : ℕ) : ℝ)) ≤
          N0Val p * VmaxVal p / (NkFn k.1 : ℝ)
        rw [hmax_eq]
        exact min_le_right _ _
      have hdom : D (k.1 + 1) + (H' : ℝ) ≤ 3 * (NkFn k.1 : ℝ) := by
        have h1 := hE4_m k.1 (le_of_lt k.2)
        have h2 := hDsucc k.1
        have h3 := hdk_le k.1
        have h4 : 2 * (H' : ℝ) * ellVal p + 2 * (H' : ℝ) ≤ 4 * (p.H : ℝ) * ellVal p := by nlinarith
        linarith
      have hDpos : 0 < D (k.1 + 1) + (H' : ℝ) := by linarith [hD_nonneg (k.1 + 1)]
      have hinv : 1 / (NkFn k.1 : ℝ) ≤ 3 / (D (k.1 + 1) + (H' : ℝ)) := by
        rw [div_le_div_iff₀ hNk_pos hDpos]; linarith
      have hdiff : D (k.1 + 1) - D k.1 = dk k.1 := by linarith [hDsucc k.1]
      rw [hdiff]
      have h1 := mul_le_mul_of_nonneg_left hb_le (hdk_nn k.1)
      have h2 : dk k.1 * (N0Val p * VmaxVal p / (NkFn k.1 : ℝ)) =
          dk k.1 * (N0Val p * VmaxVal p) * (1 / (NkFn k.1 : ℝ)) := by ring
      have hN0_nn : 0 ≤ N0Val p := by linarith
      have h3 := mul_le_mul_of_nonneg_left hinv
        (mul_nonneg (hdk_nn k.1) (mul_nonneg hN0_nn hVmax_pos.le))
      have h4 : dk k.1 * (N0Val p * VmaxVal p) * (3 / (D (k.1 + 1) + (H' : ℝ))) =
          3 * N0Val p * VmaxVal p * (dk k.1 / (D (k.1 + 1) + (H' : ℝ))) := by ring
      linarith
    have hterm_nn : ∀ k : Fin K,
        0 ≤ (D (k.1 + 1) - D k.1) / (D (k.1 + 1) + (H' : ℝ)) := by
      intro k
      exact div_nonneg (by linarith [hD_mono k.1]) (by linarith [hD_nonneg (k.1 + 1)])
    calc ∑ k ∈ Ige, dk k.1 * tildeB (N0Val p) (VmaxVal p)
          (visitCount (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1) s a
        ≤ ∑ k ∈ Ige, 3 * N0Val p * VmaxVal p *
            ((D (k.1 + 1) - D k.1) / (D (k.1 + 1) + (H' : ℝ))) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ k : Fin K, 3 * N0Val p * VmaxVal p *
            ((D (k.1 + 1) - D k.1) / (D (k.1 + 1) + (H' : ℝ))) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Ige) ?_
          intro k _ _
          exact mul_nonneg (by positivity) (hterm_nn k)
      _ = 3 * N0Val p * VmaxVal p *
            ∑ k : Fin K, (D (k.1 + 1) - D k.1) / (D (k.1 + 1) + (H' : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ 3 * N0Val p * VmaxVal p * Real.log ((D K + (H' : ℝ)) / (H' : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (sum_div_sub_le_log_telescoping D (H' : ℝ) hH'_pos hD0 hD_mono K) (by positivity)
      _ ≤ 3 * N0Val p * VmaxVal p * Real.log ((K : ℝ) + 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          apply Real.log_le_log (div_pos (by linarith [hD_nonneg K]) hH'_pos)
          rw [div_le_iff₀ hH'_pos]
          linarith [hD_le_mul K]
  have hcancel : 3 * N0Val p * VmaxVal p * (1 + Real.log ((K : ℝ) + 1)) =
      3 * (H' : ℝ) / (4 * (p.H : ℝ)) := by
    dsimp only [K, H']
    unfold N0Val VmaxVal NthrVal
    have hH0 : (p.H : ℝ) ≠ 0 := by linarith
    have hS0 : (Fintype.card S : ℝ) ≠ 0 := by linarith
    have hell0 : ellVal p ≠ 0 := by linarith
    have hlog0 : 1 + Real.log ((budgetK p : ℝ) + 1) ≠ 0 := by linarith
    field_simp [hH0, hS0, hell0, hlog0]
    ring
  have hlt34 : 3 * (H' : ℝ) / (4 * (p.H : ℝ)) ≤ 3 / 4 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  linarith

-- Proposition 1 (Phase 1 Coverage Bound): J_1^*(x_1) <= 2 e S A (log(K + 1) + 1) / K on E1 ∩ E4.
theorem proposition1_phase1_coverage {S A : Type} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A]
    (p : ValidParams S A) (P : Kernel S A) {ω : Tape S A p.H (budgetK p)}
    (hE1 : EventE1 p P ω) (hE4 : EventE4 p P ω) :
    letI : Nonempty S := p.nonemptyS
    letI : Nonempty A := p.nonemptyA
    JstarAux P p.H (postReward p (simTraj p.x1 (alg1Expl p) ω)) 0 p.x1 ≤
      2 * Real.exp 1 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
        (Real.log ((budgetK p : ℝ) + 1) + 1) / (budgetK p : ℝ) := by
  letI : Nonempty S := p.nonemptyS
  letI : Nonempty A := p.nonemptyA
  let K := budgetK p
  let τ := simTraj p.x1 (alg1Expl p) ω
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast budgetK_pos p
  have hNthr_pos : 0 < NthrVal p := NthrVal_pos p
  have hN_mono : ∀ (k : Fin K) (s : S) (a : A),
      visitCount (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1 s a ≤ visitCount τ s a := by
    intro k s a
    have hpre : (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1 =
        prefixTraj τ k.1 (le_of_lt k.2) :=
      (simTrajPrefix_prefix p.x1 (alg1Expl p) ω K k.1 (le_of_lt k.2)).symm
    rw [hpre]
    have hstep := visitCount_prefix_mono_add τ s a k.2 le_rfl
    rw [prefixTraj_self] at hstep
    omega
  have havg : JstarAux P p.H (postReward p τ) 0 p.x1 ≤
      (Real.exp 1 / (K : ℝ)) *
        (∑ s : S, ∑ a : A, ∑ k : Fin K,
          aggOcc P p.x1 (alg1Expl p k.1 (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1) s a *
            tildeR (NthrVal p) (visitCount (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1) s a) +
      (2 * Real.exp 1 / (K : ℝ)) *
        (∑ s : S, ∑ a : A, ∑ k : Fin K,
          aggOcc P p.x1 (alg1Expl p k.1 (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1) s a *
            tildeB (N0Val p) (VmaxVal p) (visitCount (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1) s a) := by
    have hk_le : ∀ k : Fin K,
        JstarAux P p.H (postReward p τ) 0 p.x1 ≤
          Real.exp 1 * (∑ s : S, ∑ a : A,
            aggOcc P p.x1 (alg1Expl p k.1 (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1) s a *
              tildeR (NthrVal p) (visitCount (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1) s a) +
          2 * Real.exp 1 * (∑ s : S, ∑ a : A,
            aggOcc P p.x1 (alg1Expl p k.1 (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1) s a *
              tildeB (N0Val p) (VmaxVal p) (visitCount (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1) s a) := by
      intro k
      have hJle : JstarAux P p.H (postReward p τ) 0 p.x1 ≤
          JstarAux P p.H (tildeR (NthrVal p) (visitCount (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1))
            0 p.x1 := by
        refine JstarAux_mono P p.H (fun s a => ?_) 0 (Nat.zero_le _) p.x1
        unfold postReward tildeR
        have hle : (visitCount (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1 s a : ℝ) ≤
            (visitCount τ s a : ℝ) := by exact_mod_cast hN_mono k s a
        have hnn : (0 : ℝ) ≤ (visitCount (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1 s a : ℝ) :=
          Nat.cast_nonneg _
        exact one_div_le_one_div_of_le (by linarith) (by linarith)
      have h7 := lemma7_part3 p P hE1 k
      exact hJle.trans (h7.1.trans h7.2)
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hk_le k
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hswap1 : ∑ k : Fin K, ∑ s : S, ∑ a : A,
        aggOcc P p.x1 (alg1Expl p k.1 (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1) s a *
          tildeR (NthrVal p) (visitCount (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1) s a =
        ∑ s : S, ∑ a : A, ∑ k : Fin K,
        aggOcc P p.x1 (alg1Expl p k.1 (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1) s a *
          tildeR (NthrVal p) (visitCount (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1) s a := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_comm
    have hswap2 : ∑ k : Fin K, ∑ s : S, ∑ a : A,
        aggOcc P p.x1 (alg1Expl p k.1 (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1) s a *
          tildeB (N0Val p) (VmaxVal p) (visitCount (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1) s a =
        ∑ s : S, ∑ a : A, ∑ k : Fin K,
        aggOcc P p.x1 (alg1Expl p k.1 (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1) s a *
          tildeB (N0Val p) (VmaxVal p) (visitCount (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1) s a := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_comm
    rw [hswap1, hswap2] at hsum
    have hdiv := div_le_div_of_nonneg_right hsum hK_pos.le
    have hl : (K : ℝ) * JstarAux P p.H (postReward p τ) 0 p.x1 / (K : ℝ) =
        JstarAux P p.H (postReward p τ) 0 p.x1 := mul_div_cancel_left₀ _ hK_pos.ne'
    rw [hl] at hdiv
    have hr : (Real.exp 1 * (∑ s : S, ∑ a : A, ∑ k : Fin K,
          aggOcc P p.x1 (alg1Expl p k.1 (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1) s a *
            tildeR (NthrVal p) (visitCount (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1) s a) +
        2 * Real.exp 1 * (∑ s : S, ∑ a : A, ∑ k : Fin K,
          aggOcc P p.x1 (alg1Expl p k.1 (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1) s a *
            tildeB (N0Val p) (VmaxVal p) (visitCount (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1) s a)) /
        (K : ℝ) =
        (Real.exp 1 / (K : ℝ)) * (∑ s : S, ∑ a : A, ∑ k : Fin K,
          aggOcc P p.x1 (alg1Expl p k.1 (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1) s a *
            tildeR (NthrVal p) (visitCount (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1) s a) +
        (2 * Real.exp 1 / (K : ℝ)) * (∑ s : S, ∑ a : A, ∑ k : Fin K,
          aggOcc P p.x1 (alg1Expl p k.1 (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1) s a *
            tildeB (N0Val p) (VmaxVal p) (visitCount (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1) s a) := by
      ring
    linarith
  have hsumR : ∑ s : S, ∑ a : A, ∑ k : Fin K,
      aggOcc P p.x1 (alg1Expl p k.1 (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1) s a *
        tildeR (NthrVal p) (visitCount (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1) s a ≤
      (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (2 * Real.log ((K : ℝ) + 1)) := by
    calc ∑ s : S, ∑ a : A, ∑ k : Fin K,
          aggOcc P p.x1 (alg1Expl p k.1 (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1) s a *
            tildeR (NthrVal p) (visitCount (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1) s a
        ≤ ∑ _s : S, ∑ _a : A, (2 * Real.log ((K : ℝ) + 1)) :=
          Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun a _ => phase1_reward_sum_le p P hE4 s a
      _ = (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (2 * Real.log ((K : ℝ) + 1)) := by
          simp [mul_assoc]
  have hsumB : ∑ s : S, ∑ a : A, ∑ k : Fin K,
      aggOcc P p.x1 (alg1Expl p k.1 (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1) s a *
        tildeB (N0Val p) (VmaxVal p) (visitCount (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1) s a ≤
      (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (3 / 4) := by
    calc ∑ s : S, ∑ a : A, ∑ k : Fin K,
          aggOcc P p.x1 (alg1Expl p k.1 (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1) s a *
            tildeB (N0Val p) (VmaxVal p) (visitCount (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1) s a
        ≤ ∑ _s : S, ∑ _a : A, (3 / 4 : ℝ) :=
          Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun a _ => phase1_bonus_sum_le p P hE4 s a
      _ = (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (3 / 4) := by
          simp [mul_assoc]
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have h1 := mul_le_mul_of_nonneg_left hsumR (div_nonneg he_pos.le hK_pos.le)
  have h2 := mul_le_mul_of_nonneg_left hsumB (by positivity : 0 ≤ 2 * Real.exp 1 / (K : ℝ))
  have hfinal : (Real.exp 1 / (K : ℝ)) *
        ((Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (2 * Real.log ((K : ℝ) + 1))) +
      (2 * Real.exp 1 / (K : ℝ)) *
        ((Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (3 / 4)) ≤
      2 * Real.exp 1 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
        (Real.log ((K : ℝ) + 1) + 1) / (K : ℝ) := by
    have hdiff : 2 * Real.exp 1 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
        (Real.log ((K : ℝ) + 1) + 1) / (K : ℝ) -
        ((Real.exp 1 / (K : ℝ)) *
          ((Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (2 * Real.log ((K : ℝ) + 1))) +
        (2 * Real.exp 1 / (K : ℝ)) *
          ((Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (3 / 4))) =
        (1 / 2) * Real.exp 1 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / (K : ℝ) := by ring
    have hnn : 0 ≤ (1 / 2) * Real.exp 1 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / (K : ℝ) := by
      positivity
    linarith
  linarith

open Finset BigOperators


-- Section 16: Lemma 8 (Minkowski Inequality for Standard Deviation)

lemma lemma8_var_le_second_moment {S A : Type} [Fintype S]
    (Q : Kernel S A) (f : S → ℝ) (s : S) (a : A) :
    kernelVar Q f s a ≤ kernelApply Q (fun s' => (f s') ^ 2) s a := by
  rw [kernelVar_eq_second_moment_sub_sq]
  linarith [sq_nonneg (kernelApply Q f s a)]

lemma lemma8_sqrt_var_add_le {S A : Type} [Fintype S]
    (Q : Kernel S A) (f1 f2 : S → ℝ) (s : S) (a : A) :
    Real.sqrt (kernelVar Q (fun s' => f1 s' + f2 s') s a) ≤
      Real.sqrt (kernelVar Q f1 s a) + Real.sqrt (kernelVar Q f2 s a) := by
  set μ1 := kernelApply Q f1 s a
  set μ2 := kernelApply Q f2 s a
  have hμ12 : kernelApply Q (fun s' => f1 s' + f2 s') s a = μ1 + μ2 :=
    kernelApply_add Q f1 f2 s a
  let u : S → ℝ := fun s' => Real.sqrt (Q.prob s a s') * (f1 s' - μ1)
  let v : S → ℝ := fun s' => Real.sqrt (Q.prob s a s') * (f2 s' - μ2)
  have hu2 : ∑ s' : S, (u s') ^ 2 = kernelVar Q f1 s a := by
    unfold kernelVar u
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [mul_pow, Real.sq_sqrt (Q.nonneg s a s')]
  have hv2 : ∑ s' : S, (v s') ^ 2 = kernelVar Q f2 s a := by
    unfold kernelVar v
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [mul_pow, Real.sq_sqrt (Q.nonneg s a s')]
  have huv : ∑ s' : S, u s' * v s' =
      ∑ s' : S, Q.prob s a s' * (f1 s' - μ1) * (f2 s' - μ2) := by
    refine Finset.sum_congr rfl fun s' _ => ?_
    unfold u v
    have hsq : Real.sqrt (Q.prob s a s') * Real.sqrt (Q.prob s a s') = Q.prob s a s' :=
      Real.mul_self_sqrt (Q.nonneg s a s')
    calc Real.sqrt (Q.prob s a s') * (f1 s' - μ1) * (Real.sqrt (Q.prob s a s') * (f2 s' - μ2))
        = (Real.sqrt (Q.prob s a s') * Real.sqrt (Q.prob s a s')) * (f1 s' - μ1) * (f2 s' - μ2) := by ring
      _ = Q.prob s a s' * (f1 s' - μ1) * (f2 s' - μ2) := by rw [hsq]
  have hcs : (∑ s' : S, u s' * v s') ^ 2 ≤ kernelVar Q f1 s a * kernelVar Q f2 s a := by
    rw [← hu2, ← hv2]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hcross : ∑ s' : S, u s' * v s' ≤
      Real.sqrt (kernelVar Q f1 s a) * Real.sqrt (kernelVar Q f2 s a) := by
    have hrhs0 : 0 ≤ Real.sqrt (kernelVar Q f1 s a) * Real.sqrt (kernelVar Q f2 s a) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hsq_eq : (Real.sqrt (kernelVar Q f1 s a) * Real.sqrt (kernelVar Q f2 s a)) ^ 2 =
        kernelVar Q f1 s a * kernelVar Q f2 s a := by
      rw [mul_pow, Real.sq_sqrt (kernelVar_nonneg Q f1 s a),
        Real.sq_sqrt (kernelVar_nonneg Q f2 s a)]
    have habs : |∑ s' : S, u s' * v s'| ≤
        Real.sqrt (kernelVar Q f1 s a) * Real.sqrt (kernelVar Q f2 s a) := by
      rw [← abs_of_nonneg hrhs0]
      exact sq_le_sq.mp (by rw [hsq_eq]; exact hcs)
    exact (le_abs_self _).trans habs
  have hexpand : kernelVar Q (fun s' => f1 s' + f2 s') s a =
      kernelVar Q f1 s a + 2 * (∑ s' : S, u s' * v s') + kernelVar Q f2 s a := by
    rw [huv]
    unfold kernelVar
    rw [hμ12]
    have hpt : ∀ s' : S, Q.prob s a s' * (f1 s' + f2 s' - (μ1 + μ2)) ^ 2 =
        Q.prob s a s' * (f1 s' - μ1) ^ 2 +
        2 * (Q.prob s a s' * (f1 s' - μ1) * (f2 s' - μ2)) +
        Q.prob s a s' * (f2 s' - μ2) ^ 2 := by
      intro s'; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl
  have hsq_bound : kernelVar Q (fun s' => f1 s' + f2 s') s a ≤
      (Real.sqrt (kernelVar Q f1 s a) + Real.sqrt (kernelVar Q f2 s a)) ^ 2 := by
    have h1 : (Real.sqrt (kernelVar Q f1 s a) + Real.sqrt (kernelVar Q f2 s a)) ^ 2 =
        kernelVar Q f1 s a +
        2 * (Real.sqrt (kernelVar Q f1 s a) * Real.sqrt (kernelVar Q f2 s a)) +
        kernelVar Q f2 s a := by
      rw [add_sq, Real.sq_sqrt (kernelVar_nonneg Q f1 s a),
        Real.sq_sqrt (kernelVar_nonneg Q f2 s a)]
      ring
    linarith
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hsq_bound⟩

-- Section 17: Lemma 9 (Optimism and Pessimism of Phase 2)

-- Helper 1 for Lemma 9: |(Phat - P) V^*_{h+1}| <= sqrt(2 Var_Phat(Vunder) ℓ / n) + (1/(4H)) Phat W + 4 H^2 ℓ / n.
lemma lemma9_term1 {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (p : ValidParams S A) (P : Kernel S A) (r : Reward S A p.H)
    {ω : Tape S A p.H (budgetK p)}
    (hE2 : EventE2 p P r ω) (hE3 : EventE3 p P r ω)
    {h : ℕ} (hlt : h < p.H - 1) (s : S) (a : A)
    (hn1 : 1 ≤ visitCount (simTraj p.x1 (alg1Expl p) ω) s a)
    (hih : letI : Nonempty S := p.nonemptyS
           letI : Nonempty A := p.nonemptyA
           let τ := simTraj p.x1 (alg1Expl p) ω
           ∀ s' : S,
             0 ≤ Vunder p.H (ellVal p) (visitCount τ) (empKernel τ) r (h + 1) s' ∧
             Vunder p.H (ellVal p) (visitCount τ) (empKernel τ) r (h + 1) s' ≤ Vstar P r (h + 1) s' ∧
             Vstar P r (h + 1) s' ≤ Vbar p.H (ellVal p) (visitCount τ) (empKernel τ) r (h + 1) s' ∧
             Vbar p.H (ellVal p) (visitCount τ) (empKernel τ) r (h + 1) s' ≤ ((p.H - (h + 1) : ℕ) : ℝ)) :
    letI : Nonempty S := p.nonemptyS
    letI : Nonempty A := p.nonemptyA
    let τ := simTraj p.x1 (alg1Expl p) ω
    let N := visitCount τ
    let Phat := empKernel τ
    |kernelApply Phat (Vstar P r (h + 1)) s a - kernelApply P (Vstar P r (h + 1)) s a| ≤
      Real.sqrt (2 * kernelVar Phat (Vunder p.H (ellVal p) N Phat r (h + 1)) s a * ellVal p / (N s a : ℝ)) +
        (1 / (4 * (p.H : ℝ))) * kernelApply Phat (Wfunc p.H (ellVal p) N Phat r (h + 1)) s a +
        4 * (p.H : ℝ) ^ 2 * ellVal p / (N s a : ℝ) := by
  letI : Nonempty S := p.nonemptyS
  letI : Nonempty A := p.nonemptyA
  dsimp only at hih ⊢
  let τ := simTraj p.x1 (alg1Expl p) ω
  let N := visitCount τ
  let Phat := empKernel τ
  let n := N s a
  have hnK : n ≤ budgetK p * (p.H - 1) := visitCount_le_mul τ s a
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hH3 : (3 : ℝ) ≤ (p.H : ℝ) := by exact_mod_cast p.three_le_H
  have hH_pos : (0 : ℝ) < (p.H : ℝ) := by exact_mod_cast p.H_pos
  have hell : 0 < ellVal p := by linarith [ellVal_gt_one p]
  have hPhat_eq : ∀ s' : S, Phat.prob s a s' = (prefixEmpKernel p.x1 ω n hn1).prob s a s' :=
    fun s' => empKernel_simTrajPrefix_eq_prefixEmpKernel p.x1 (alg1Expl p) ω (budgetK p) s a hn1 s'
  have hker_eq : ∀ g : S → ℝ, kernelApply Phat g s a =
      kernelApply (prefixEmpKernel p.x1 ω n hn1) g s a := by
    intro g; unfold kernelApply
    refine Finset.sum_congr rfl fun s' _ => by rw [hPhat_eq s']
  have hvar_eq : ∀ g : S → ℝ, kernelVar Phat g s a =
      kernelVar (prefixEmpKernel p.x1 ω n hn1) g s a := by
    intro g; unfold kernelVar; rw [hker_eq g]
    refine Finset.sum_congr rfl fun s' _ => by rw [hPhat_eq s']
  let Vnext := Vstar P r (h + 1)
  let VunderNext := Vunder p.H (ellVal p) N Phat r (h + 1)
  let Wnext := Wfunc p.H (ellVal p) N Phat r (h + 1)
  have hW_bounds : ∀ s' : S, 0 ≤ Wnext s' ∧ Wnext s' ≤ (p.H : ℝ) := by
    intro s'
    have hs' := hih s'
    unfold Wnext Wfunc
    have hrem : ((p.H - (h + 1) : ℕ) : ℝ) ≤ (p.H : ℝ) := by exact_mod_cast Nat.sub_le p.H (h + 1)
    constructor <;> linarith
  rw [hker_eq Vnext]
  set σ := Real.sqrt (kernelVar P Vnext s a)
  set σhat := Real.sqrt (kernelVar (prefixEmpKernel p.x1 ω n hn1) Vnext s a)
  set u := Real.sqrt (ellVal p / (n : ℝ))
  have hu2 : u ^ 2 = ellVal p / (n : ℝ) := Real.sq_sqrt (div_nonneg hell.le hn_pos.le)
  have hE2' : |kernelApply (prefixEmpKernel p.x1 ω n hn1) Vnext s a - kernelApply P Vnext s a| ≤
      Real.sqrt (2 * kernelVar P Vnext s a * ellVal p / (n : ℝ)) +
        2 * (p.H : ℝ) * ellVal p / (3 * (n : ℝ)) :=
    hE2 ⟨h, hlt⟩ s a n hn1 hnK
  have h5 : σ ≤ σhat + (7 / 2 : ℝ) * (p.H : ℝ) * u :=
    lemma5_part2_lower p P r hE2 hE3 ⟨h, hlt⟩ s a hn1 hnK
  have hsqrt_rew : Real.sqrt (2 * kernelVar P Vnext s a * ellVal p / (n : ℝ)) =
      Real.sqrt (2 * ellVal p / (n : ℝ)) * σ := by
    have harg : 2 * kernelVar P Vnext s a * ellVal p / (n : ℝ) =
        (2 * ellVal p / (n : ℝ)) * kernelVar P Vnext s a := by ring
    rw [harg, Real.sqrt_mul (by positivity)]
  have hsqrt2u : Real.sqrt (2 * ellVal p / (n : ℝ)) = Real.sqrt 2 * u := by
    have harg : 2 * ellVal p / (n : ℝ) = 2 * (ellVal p / (n : ℝ)) := by ring
    rw [harg, Real.sqrt_mul (by norm_num)]
  have hstepA : |kernelApply (prefixEmpKernel p.x1 ω n hn1) Vnext s a - kernelApply P Vnext s a| ≤
      Real.sqrt (2 * ellVal p / (n : ℝ)) * σhat + 2 * (p.H : ℝ) ^ 2 * ellVal p / (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left h5 (Real.sqrt_nonneg (2 * ellVal p / (n : ℝ)))
    have hcoef : Real.sqrt (2 * ellVal p / (n : ℝ)) * ((7 / 2 : ℝ) * (p.H : ℝ) * u) +
        2 * (p.H : ℝ) * ellVal p / (3 * (n : ℝ)) ≤ 2 * (p.H : ℝ) ^ 2 * ellVal p / (n : ℝ) := by
      rw [hsqrt2u]
      have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have h1 : Real.sqrt 2 * u * ((7 / 2 : ℝ) * (p.H : ℝ) * u) =
          ((7 / 2 : ℝ) * Real.sqrt 2) * ((p.H : ℝ) * (ellVal p / (n : ℝ))) := by
        have : u * u = ellVal p / (n : ℝ) := by rw [← sq, hu2]
        calc Real.sqrt 2 * u * ((7 / 2 : ℝ) * (p.H : ℝ) * u)
            = ((7 / 2 : ℝ) * Real.sqrt 2) * ((p.H : ℝ) * (u * u)) := by ring
          _ = ((7 / 2 : ℝ) * Real.sqrt 2) * ((p.H : ℝ) * (ellVal p / (n : ℝ))) := by rw [this]
      have h2 : 2 * (p.H : ℝ) * ellVal p / (3 * (n : ℝ)) =
          (2 / 3 : ℝ) * ((p.H : ℝ) * (ellVal p / (n : ℝ))) := by ring
      have h3 : 2 * (p.H : ℝ) ^ 2 * ellVal p / (n : ℝ) =
          (2 * (p.H : ℝ)) * ((p.H : ℝ) * (ellVal p / (n : ℝ))) := by ring
      have hnn : 0 ≤ (p.H : ℝ) * (ellVal p / (n : ℝ)) := by positivity
      have hnum : (7 / 2 : ℝ) * Real.sqrt 2 + 2 / 3 ≤ 2 * (p.H : ℝ) := by linarith
      rw [h1, h2, h3]
      nlinarith
    rw [hsqrt_rew] at hE2'
    linarith
  have hmink : σhat ≤ Real.sqrt (kernelVar Phat VunderNext s a) +
      Real.sqrt ((p.H : ℝ) * kernelApply Phat Wnext s a) := by
    have hdecomp : Vnext = fun s' => VunderNext s' + (Vnext s' - VunderNext s') := by
      ext s'; ring
    have h1 : σhat = Real.sqrt (kernelVar Phat (fun s' => VunderNext s' + (Vnext s' - VunderNext s')) s a) := by
      unfold σhat
      rw [← hvar_eq Vnext, ← hdecomp]
    rw [h1]
    have h2 := lemma8_sqrt_var_add_le Phat VunderNext (fun s' => Vnext s' - VunderNext s') s a
    have h3 : kernelVar Phat (fun s' => Vnext s' - VunderNext s') s a ≤
        (p.H : ℝ) * kernelApply Phat Wnext s a := by
      calc kernelVar Phat (fun s' => Vnext s' - VunderNext s') s a
          ≤ kernelApply Phat (fun s' => (Vnext s' - VunderNext s') ^ 2) s a :=
            lemma8_var_le_second_moment Phat _ s a
        _ ≤ kernelApply Phat (fun s' => (p.H : ℝ) * Wnext s') s a := by
            refine kernelApply_mono Phat (fun s' => ?_) s a
            have hs' := hih s'
            have hW := hW_bounds s'
            have hd0 : 0 ≤ Vnext s' - VunderNext s' := sub_nonneg.mpr hs'.2.1
            have hdW : Vnext s' - VunderNext s' ≤ Wnext s' := by
              unfold Wnext Wfunc; linarith [hs'.2.2.1]
            nlinarith
        _ = (p.H : ℝ) * kernelApply Phat Wnext s a := kernelApply_smul Phat _ _ s a
    exact h2.trans (add_le_add_left (Real.sqrt_le_sqrt h3) _)
  have hamgm : Real.sqrt (2 * ellVal p / (n : ℝ)) *
      Real.sqrt ((p.H : ℝ) * kernelApply Phat Wnext s a) ≤
      (1 / (4 * (p.H : ℝ))) * kernelApply Phat Wnext s a +
      2 * (p.H : ℝ) ^ 2 * ellVal p / (n : ℝ) := by
    have hWnn : 0 ≤ kernelApply Phat Wnext s a :=
      kernelApply_nonneg Phat (fun s' => (hW_bounds s').1) s a
    set a1 := Real.sqrt ((1 / (2 * (p.H : ℝ))) * kernelApply Phat Wnext s a)
    set b1 := Real.sqrt (4 * (p.H : ℝ) ^ 2 * ellVal p / (n : ℝ))
    have ha12 : a1 ^ 2 = (1 / (2 * (p.H : ℝ))) * kernelApply Phat Wnext s a :=
      Real.sq_sqrt (by positivity)
    have hb12 : b1 ^ 2 = 4 * (p.H : ℝ) ^ 2 * ellVal p / (n : ℝ) :=
      Real.sq_sqrt (by positivity)
    have hprod : a1 * b1 = Real.sqrt (2 * ellVal p / (n : ℝ)) *
        Real.sqrt ((p.H : ℝ) * kernelApply Phat Wnext s a) := by
      unfold a1 b1
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp [hH_pos.ne', hn_pos.ne']
      ring
    have hsq : 0 ≤ (a1 - b1) ^ 2 := sq_nonneg _
    have hexp : (a1 - b1) ^ 2 = a1 ^ 2 - 2 * (a1 * b1) + b1 ^ 2 := by ring
    have hhalf1 : (1 / 2 : ℝ) * ((1 / (2 * (p.H : ℝ))) * kernelApply Phat Wnext s a) =
        (1 / (4 * (p.H : ℝ))) * kernelApply Phat Wnext s a := by ring
    have hhalf2 : (1 / 2 : ℝ) * (4 * (p.H : ℝ) ^ 2 * ellVal p / (n : ℝ)) =
        2 * (p.H : ℝ) ^ 2 * ellVal p / (n : ℝ) := by ring
    linarith
  have hprod_var : Real.sqrt (2 * ellVal p / (n : ℝ)) * Real.sqrt (kernelVar Phat VunderNext s a) =
      Real.sqrt (2 * kernelVar Phat VunderNext s a * ellVal p / (n : ℝ)) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1; ring
  have hmul_mink := mul_le_mul_of_nonneg_left hmink (Real.sqrt_nonneg (2 * ellVal p / (n : ℝ)))
  rw [mul_add, hprod_var] at hmul_mink
  have h4eq : 2 * (p.H : ℝ) ^ 2 * ellVal p / (n : ℝ) + 2 * (p.H : ℝ) ^ 2 * ellVal p / (n : ℝ) =
      4 * (p.H : ℝ) ^ 2 * ellVal p / (n : ℝ) := by ring
  linarith

-- Helper 2 for Lemma 9: |(Phat - P)(f - V^*_{h+1})| <= (1/(4H)) Phat W + 10 H^2 S ℓ / n.
lemma lemma9_term2 {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (p : ValidParams S A) (P : Kernel S A) (r : Reward S A p.H)
    {ω : Tape S A p.H (budgetK p)} (hE1 : EventE1 p P ω)
    {h : ℕ} (_hlt : h < p.H - 1) (s : S) (a : A)
    (hn1 : 1 ≤ visitCount (simTraj p.x1 (alg1Expl p) ω) s a)
    (hW : letI : Nonempty S := p.nonemptyS
          letI : Nonempty A := p.nonemptyA
          let τ := simTraj p.x1 (alg1Expl p) ω
          ∀ s' : S,
            0 ≤ Wfunc p.H (ellVal p) (visitCount τ) (empKernel τ) r (h + 1) s' ∧
            Wfunc p.H (ellVal p) (visitCount τ) (empKernel τ) r (h + 1) s' ≤ (p.H : ℝ))
    {f : S → ℝ}
    (hf : letI : Nonempty S := p.nonemptyS
          letI : Nonempty A := p.nonemptyA
          let τ := simTraj p.x1 (alg1Expl p) ω
          ∀ s' : S, |f s' - Vstar P r (h + 1) s'| ≤
            Wfunc p.H (ellVal p) (visitCount τ) (empKernel τ) r (h + 1) s') :
    letI : Nonempty S := p.nonemptyS
    letI : Nonempty A := p.nonemptyA
    let τ := simTraj p.x1 (alg1Expl p) ω
    let N := visitCount τ
    let Phat := empKernel τ
    |kernelApply Phat (fun s' => f s' - Vstar P r (h + 1) s') s a -
      kernelApply P (fun s' => f s' - Vstar P r (h + 1) s') s a| ≤
      (1 / (4 * (p.H : ℝ))) * kernelApply Phat (Wfunc p.H (ellVal p) N Phat r (h + 1)) s a +
        10 * (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * ellVal p / (N s a : ℝ) := by
  letI : Nonempty S := p.nonemptyS
  letI : Nonempty A := p.nonemptyA
  dsimp only at hW hf ⊢
  let τ := simTraj p.x1 (alg1Expl p) ω
  let N := visitCount τ
  let Phat := empKernel τ
  let n := N s a
  have hnK : n ≤ budgetK p * (p.H - 1) := visitCount_le_mul τ s a
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hH3 : (3 : ℝ) ≤ (p.H : ℝ) := by exact_mod_cast p.three_le_H
  have hH_pos : (0 : ℝ) < (p.H : ℝ) := by exact_mod_cast p.H_pos
  have hell : 0 < ellVal p := by linarith [ellVal_gt_one p]
  have hPhat_eq : ∀ s' : S, Phat.prob s a s' = (prefixEmpKernel p.x1 ω n hn1).prob s a s' :=
    fun s' => empKernel_simTrajPrefix_eq_prefixEmpKernel p.x1 (alg1Expl p) ω (budgetK p) s a hn1 s'
  have hker_eq : ∀ g : S → ℝ, kernelApply Phat g s a =
      kernelApply (prefixEmpKernel p.x1 ω n hn1) g s a := by
    intro g; unfold kernelApply
    refine Finset.sum_congr rfl fun s' _ => by rw [hPhat_eq s']
  let Vnext := Vstar P r (h + 1)
  let Wnext := Wfunc p.H (ellVal p) N Phat r (h + 1)
  have habs_le : |kernelApply Phat (fun s' => f s' - Vnext s') s a -
      kernelApply P (fun s' => f s' - Vnext s') s a| ≤
      ∑ s' : S, |P.prob s a s' - (prefixEmpKernel p.x1 ω n hn1).prob s a s'| * Wnext s' := by
    rw [hker_eq]
    unfold kernelApply
    rw [← Finset.sum_sub_distrib]
    calc |∑ s' : S, ((prefixEmpKernel p.x1 ω n hn1).prob s a s' * (f s' - Vnext s') -
            P.prob s a s' * (f s' - Vnext s'))|
        ≤ ∑ s' : S, |(prefixEmpKernel p.x1 ω n hn1).prob s a s' * (f s' - Vnext s') -
            P.prob s a s' * (f s' - Vnext s')| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s' : S, |P.prob s a s' - (prefixEmpKernel p.x1 ω n hn1).prob s a s'| *
            |f s' - Vnext s'| := by
          refine Finset.sum_congr rfl fun s' _ => ?_
          have h1 : (prefixEmpKernel p.x1 ω n hn1).prob s a s' * (f s' - Vnext s') -
              P.prob s a s' * (f s' - Vnext s') =
              ((prefixEmpKernel p.x1 ω n hn1).prob s a s' - P.prob s a s') * (f s' - Vnext s') := by
            ring
          rw [h1, abs_mul, abs_sub_comm]
      _ ≤ ∑ s' : S, |P.prob s a s' - (prefixEmpKernel p.x1 ω n hn1).prob s a s'| * Wnext s' :=
          Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (hf s') (abs_nonneg _)
  have h6 := lemma6_part1 p P hE1 s a hn1 hnK (B := (p.H : ℝ)) (η := 1 / (4 * (p.H : ℝ)))
    (by positivity) (fun s' => (hW s').1) (fun s' => (hW s').2)
  rw [← hker_eq Wnext] at h6
  have hcoef : 2 / (1 / (4 * (p.H : ℝ))) + 10 / 3 ≤ 10 * (p.H : ℝ) := by
    have hinv : 2 / (1 / (4 * (p.H : ℝ))) = 8 * (p.H : ℝ) := by
      field_simp [hH_pos.ne']; ring
    linarith
  have hnn : 0 ≤ (Fintype.card S : ℝ) * (p.H : ℝ) * ellVal p / (n : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hcoef hnn
  have hl : (2 / (1 / (4 * (p.H : ℝ))) + 10 / 3) *
      ((Fintype.card S : ℝ) * (p.H : ℝ) * ellVal p / (n : ℝ)) =
      (2 / (1 / (4 * (p.H : ℝ))) + 10 / 3) * (Fintype.card S : ℝ) * (p.H : ℝ) * ellVal p / (n : ℝ) := by
    ring
  have hr : 10 * (p.H : ℝ) * ((Fintype.card S : ℝ) * (p.H : ℝ) * ellVal p / (n : ℝ)) =
      10 * (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * ellVal p / (n : ℝ) := by ring
  linarith

-- One-step empirical-Bernstein concentration helper for Lemma 9.
lemma lemma9_bonus_step {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (p : ValidParams S A) (P : Kernel S A) (r : Reward S A p.H)
    {ω : Tape S A p.H (budgetK p)}
    (hE1 : EventE1 p P ω) (hE2 : EventE2 p P r ω) (hE3 : EventE3 p P r ω)
    {h : ℕ} (hlt : h < p.H - 1) (s : S) (a : A)
    (hn1 : 1 ≤ visitCount (simTraj p.x1 (alg1Expl p) ω) s a)
    (hih : letI : Nonempty S := p.nonemptyS
           letI : Nonempty A := p.nonemptyA
           let τ := simTraj p.x1 (alg1Expl p) ω
           ∀ s' : S,
             0 ≤ Vunder p.H (ellVal p) (visitCount τ) (empKernel τ) r (h + 1) s' ∧
             Vunder p.H (ellVal p) (visitCount τ) (empKernel τ) r (h + 1) s' ≤ Vstar P r (h + 1) s' ∧
             Vstar P r (h + 1) s' ≤ Vbar p.H (ellVal p) (visitCount τ) (empKernel τ) r (h + 1) s' ∧
             Vbar p.H (ellVal p) (visitCount τ) (empKernel τ) r (h + 1) s' ≤ ((p.H - (h + 1) : ℕ) : ℝ))
    {f : S → ℝ}
    (hf : letI : Nonempty S := p.nonemptyS
          letI : Nonempty A := p.nonemptyA
          let τ := simTraj p.x1 (alg1Expl p) ω
          ∀ s' : S, |f s' - Vstar P r (h + 1) s'| ≤
            Wfunc p.H (ellVal p) (visitCount τ) (empKernel τ) r (h + 1) s') :
    letI : Nonempty S := p.nonemptyS
    letI : Nonempty A := p.nonemptyA
    let τ := simTraj p.x1 (alg1Expl p) ω
    |kernelApply (empKernel τ) f s a - kernelApply P f s a| ≤
      bHat p.H (ellVal p) (visitCount τ) (empKernel τ) r h s a := by
  letI : Nonempty S := p.nonemptyS
  letI : Nonempty A := p.nonemptyA
  dsimp only at hih hf ⊢
  let τ := simTraj p.x1 (alg1Expl p) ω
  let N := visitCount τ
  let Phat := empKernel τ
  let n := N s a
  have hH_pos : (0 : ℝ) < (p.H : ℝ) := by exact_mod_cast p.H_pos
  have hS5 : (5 : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast p.hS
  have hell : 0 < ellVal p := by linarith [ellVal_gt_one p]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
  let Vnext := Vstar P r (h + 1)
  let Wnext := Wfunc p.H (ellVal p) N Phat r (h + 1)
  have hW_bounds : ∀ s' : S, 0 ≤ Wnext s' ∧ Wnext s' ≤ (p.H : ℝ) := by
    intro s'
    have hs' := hih s'
    unfold Wnext Wfunc
    have hrem : ((p.H - (h + 1) : ℕ) : ℝ) ≤ (p.H : ℝ) := by exact_mod_cast Nat.sub_le p.H (h + 1)
    constructor <;> linarith
  have htri : |kernelApply Phat f s a - kernelApply P f s a| ≤
      |kernelApply Phat Vnext s a - kernelApply P Vnext s a| +
      |kernelApply Phat (fun s' => f s' - Vnext s') s a -
        kernelApply P (fun s' => f s' - Vnext s') s a| := by
    have hdecomp : kernelApply Phat f s a - kernelApply P f s a =
        (kernelApply Phat Vnext s a - kernelApply P Vnext s a) +
        (kernelApply Phat (fun s' => f s' - Vnext s') s a -
          kernelApply P (fun s' => f s' - Vnext s') s a) := by
      rw [kernelApply_sub Phat f Vnext, kernelApply_sub P f Vnext]; ring
    rw [hdecomp]
    exact abs_add_le _ _
  have hterm1 := lemma9_term1 p P r hE2 hE3 hlt s a hn1 hih
  have hterm2 := lemma9_term2 p P r hE1 hlt s a hn1 hW_bounds hf
  dsimp only at hterm1 hterm2
  unfold bHat phase2Bonus
  rw [if_pos hn1]
  have h15 : 4 * (p.H : ℝ) ^ 2 * ellVal p / (n : ℝ) +
      10 * (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * ellVal p / (n : ℝ) ≤
      15 * (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * ellVal p / (n : ℝ) := by
    have hnn : 0 ≤ (p.H : ℝ) ^ 2 * ellVal p / (n : ℝ) := by positivity
    have hcoef : 4 + 10 * (Fintype.card S : ℝ) ≤ 15 * (Fintype.card S : ℝ) := by linarith
    have hmul := mul_le_mul_of_nonneg_right hcoef hnn
    have hl : (4 + 10 * (Fintype.card S : ℝ)) * ((p.H : ℝ) ^ 2 * ellVal p / (n : ℝ)) =
        4 * (p.H : ℝ) ^ 2 * ellVal p / (n : ℝ) +
        10 * (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * ellVal p / (n : ℝ) := by ring
    have hr : 15 * (Fintype.card S : ℝ) * ((p.H : ℝ) ^ 2 * ellVal p / (n : ℝ)) =
        15 * (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * ellVal p / (n : ℝ) := by ring
    linarith
  have hWsum : (1 / (4 * (p.H : ℝ))) * kernelApply Phat Wnext s a +
      (1 / (4 * (p.H : ℝ))) * kernelApply Phat Wnext s a =
      (1 / (2 * (p.H : ℝ))) * kernelApply Phat Wnext s a := by
    field_simp [hH_pos.ne']; ring
  dsimp only [τ, N, Phat, n, Vnext, Wnext] at htri h15 hWsum
  unfold Wfunc at hterm1 hterm2 hWsum
  linarith

-- Lemma 9 (Optimism and Pessimism of Phase 2): 0 <= Vunder <= V^piHat <= V^* <= Vbar <= H - h.
theorem lemma9_optimism_pessimism {S A : Type} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A]
    (p : ValidParams S A) (P : Kernel S A) (r : Reward S A p.H)
    {ω : Tape S A p.H (budgetK p)}
    (hE1 : EventE1 p P ω) (hE2 : EventE2 p P r ω) (hE3 : EventE3 p P r ω) :
    letI : Nonempty S := p.nonemptyS
    letI : Nonempty A := p.nonemptyA
    let τ := simTraj p.x1 (alg1Expl p) ω
    let N := visitCount τ
    let Phat := empKernel τ
    let πhat := piHat p.H (ellVal p) N Phat r
    ∀ h ≤ p.H - 1, ∀ s : S,
      0 ≤ Vunder p.H (ellVal p) N Phat r h s ∧
      Vunder p.H (ellVal p) N Phat r h s ≤ Vpolicy P r πhat h s ∧
      Vpolicy P r πhat h s ≤ Vstar P r h s ∧
      Vstar P r h s ≤ Vbar p.H (ellVal p) N Phat r h s ∧
      Vbar p.H (ellVal p) N Phat r h s ≤ ((p.H - h : ℕ) : ℝ) := by
  letI : Nonempty S := p.nonemptyS
  letI : Nonempty A := p.nonemptyA
  dsimp only
  let τ := simTraj p.x1 (alg1Expl p) ω
  let N := visitCount τ
  let Phat := empKernel τ
  let πhat := piHat p.H (ellVal p) N Phat r
  have hH : 0 < p.H := p.H_pos
  have hell : 0 ≤ ellVal p := by linarith [ellVal_gt_one p]
  have hwd := phase2_well_defined hH hell N Phat r
  refine nat_backward_induction (p.H - 1) _ ?_ ?_
  · intro s
    have hVstar_last := Vstar_last_eq hH P r s
    have hVbar_last := Vbar_last_eq hH (ellVal p) N Phat r s
    have hVunder_last := Vunder_last_eq hH (ellVal p) N Phat r s
    have hVpol_last : Vpolicy P r πhat (p.H - 1) s = Vstar P r (p.H - 1) s := by
      rw [Vpolicy_of_lt P r πhat (by omega)]
      have hzero : ∀ s', Vpolicy P r πhat (p.H - 1 + 1) s' = 0 :=
        fun s' => Vpolicy_of_ge P r πhat (by omega) s'
      simp only [kernelApply, hzero, mul_zero, Finset.sum_const_zero, add_zero]
      have hact : πhat ⟨p.H - 1, by omega⟩ s =
          argmaxA (fun a : A => r.val ⟨p.H - 1, by omega⟩ s a) := by
        unfold πhat piHat
        congr 1; ext a; exact Qunder_last_eq hH (ellVal p) N Phat r s a
      rw [hact, hVstar_last]
      exact eval_argmaxA (fun a : A => r.val ⟨p.H - 1, by omega⟩ s a)
    refine ⟨(hwd (p.H - 1) le_rfl s).1, ?_, ?_, ?_, (hwd (p.H - 1) le_rfl s).2.2⟩
    · linarith
    · linarith
    · linarith
  · intro h hlt ih s
    have hh : h < p.H := by omega
    have hih4 : ∀ s' : S,
        0 ≤ Vunder p.H (ellVal p) N Phat r (h + 1) s' ∧
        Vunder p.H (ellVal p) N Phat r (h + 1) s' ≤ Vstar P r (h + 1) s' ∧
        Vstar P r (h + 1) s' ≤ Vbar p.H (ellVal p) N Phat r (h + 1) s' ∧
        Vbar p.H (ellVal p) N Phat r (h + 1) s' ≤ ((p.H - (h + 1) : ℕ) : ℝ) := fun s' =>
      ⟨(ih s').1, (ih s').2.1.trans (ih s').2.2.1, (ih s').2.2.2.1, (ih s').2.2.2.2⟩
    have hQbounds : ∀ a : A,
        Qunder p.H (ellVal p) N Phat r h s a ≤ Qstar P r h s a ∧
        Qstar P r h s a ≤ Qbar p.H (ellVal p) N Phat r h s a := by
      intro a
      rw [Qunder_of_lt (ellVal p) N Phat r hlt, Qbar_of_lt (ellVal p) N Phat r hlt, Qstar_of_lt P r hh]
      by_cases hn1 : 1 ≤ N s a
      · have hbu := lemma9_bonus_step p P r hE1 hE2 hE3 hlt s a hn1 hih4
          (f := Vunder p.H (ellVal p) N Phat r (h + 1)) (fun s' => by
            rw [abs_le]; unfold Wfunc; constructor <;> linarith [hih4 s'])
        have hbo := lemma9_bonus_step p P r hE1 hE2 hE3 hlt s a hn1 hih4
          (f := Vbar p.H (ellVal p) N Phat r (h + 1)) (fun s' => by
            rw [abs_le]; unfold Wfunc; constructor <;> linarith [hih4 s'])
        have hku : kernelApply Phat (Vunder p.H (ellVal p) N Phat r (h + 1)) s a -
            bHat p.H (ellVal p) N Phat r h s a ≤
            kernelApply P (Vunder p.H (ellVal p) N Phat r (h + 1)) s a := by
          linarith [(abs_le.mp hbu).2]
        have hko : kernelApply P (Vbar p.H (ellVal p) N Phat r (h + 1)) s a ≤
            kernelApply Phat (Vbar p.H (ellVal p) N Phat r (h + 1)) s a +
            bHat p.H (ellVal p) N Phat r h s a := by
          linarith [(abs_le.mp hbo).1]
        have hmonoU : kernelApply P (Vunder p.H (ellVal p) N Phat r (h + 1)) s a ≤
            kernelApply P (Vstar P r (h + 1)) s a :=
          kernelApply_mono P (fun s' => (hih4 s').2.1) s a
        have hmonoO : kernelApply P (Vstar P r (h + 1)) s a ≤
            kernelApply P (Vbar p.H (ellVal p) N Phat r (h + 1)) s a :=
          kernelApply_mono P (fun s' => (hih4 s').2.2.1) s a
        have hQnn : 0 ≤ r.val ⟨h, hh⟩ s a + kernelApply P (Vstar P r (h + 1)) s a :=
          add_nonneg (r.nonneg ⟨h, hh⟩ s a) (kernelApply_nonneg P (Vstar_nonneg P r (h + 1)) s a)
        have hQrem : r.val ⟨h, hh⟩ s a + kernelApply P (Vstar P r (h + 1)) s a ≤
            ((p.H - h : ℕ) : ℝ) := by
          have h1 := Qstar_le_Vstar P r h s a
          rw [Qstar_of_lt P r hh] at h1
          exact h1.trans (Vstar_le_rem P r h (by omega) s)
        exact ⟨max_le hQnn (by linarith), le_min hQrem (by linarith)⟩
      · have hbH : bHat p.H (ellVal p) N Phat r h s a = (p.H : ℝ) := by
          unfold bHat phase2Bonus; rw [if_neg hn1]
        rw [hbH]
        have hrem_le : ((p.H - h : ℕ) : ℝ) ≤ (p.H : ℝ) := by exact_mod_cast Nat.sub_le p.H h
        have hrem1 : (1 : ℝ) + ((p.H - (h + 1) : ℕ) : ℝ) = ((p.H - h : ℕ) : ℝ) := by
          have : 1 + (p.H - (h + 1)) = p.H - h := by omega
          exact_mod_cast this
        have hku_le : kernelApply Phat (Vunder p.H (ellVal p) N Phat r (h + 1)) s a ≤
            ((p.H - (h + 1) : ℕ) : ℝ) :=
          kernelApply_le_const Phat (fun s' => (hih4 s').2.1.trans ((hih4 s').2.2.1.trans (hih4 s').2.2.2)) s a
        have hko_nn : 0 ≤ kernelApply Phat (Vbar p.H (ellVal p) N Phat r (h + 1)) s a :=
          kernelApply_nonneg Phat (fun s' => (hih4 s').1.trans ((hih4 s').2.1.trans (hih4 s').2.2.1)) s a
        have hQnn : 0 ≤ r.val ⟨h, hh⟩ s a + kernelApply P (Vstar P r (h + 1)) s a :=
          add_nonneg (r.nonneg ⟨h, hh⟩ s a) (kernelApply_nonneg P (Vstar_nonneg P r (h + 1)) s a)
        have hQrem : r.val ⟨h, hh⟩ s a + kernelApply P (Vstar P r (h + 1)) s a ≤
            ((p.H - h : ℕ) : ℝ) := by
          have h1 := Qstar_le_Vstar P r h s a
          rw [Qstar_of_lt P r hh] at h1
          exact h1.trans (Vstar_le_rem P r h (by omega) s)
        exact ⟨max_le hQnn (by linarith [r.le_one ⟨h, hh⟩ s a]),
          le_min hQrem (by linarith [r.nonneg ⟨h, hh⟩ s a])⟩
    have hVbar_ge : Vstar P r h s ≤ Vbar p.H (ellVal p) N Phat r h s := by
      rw [Vstar_of_lt P r hh, Vbar_eq_maxA_Qbar p.H (ellVal p) N Phat r hh]
      exact maxA_mono fun a => (hQbounds a).2
    have hVunder_le_pol : Vunder p.H (ellVal p) N Phat r h s ≤ Vpolicy P r πhat h s := by
      set a := πhat ⟨h, hh⟩ s
      have hVu_eq : Vunder p.H (ellVal p) N Phat r h s =
          Qunder p.H (ellVal p) N Phat r h s a := by
        rw [Vunder_eq_maxA_Qunder p.H (ellVal p) N Phat r hh]
        exact (eval_argmaxA (Qunder p.H (ellVal p) N Phat r h s)).symm
      rw [hVu_eq]
      by_cases hQ0 : Qunder p.H (ellVal p) N Phat r h s a ≤ 0
      · exact hQ0.trans (Vpolicy_nonneg P r πhat h (by omega) s)
      · push_neg at hQ0
        have hn1 : 1 ≤ N s a := by
          by_contra h0
          have hbH : bHat p.H (ellVal p) N Phat r h s a = (p.H : ℝ) := by
            unfold bHat phase2Bonus; rw [if_neg h0]
          rw [Qunder_of_lt (ellVal p) N Phat r hlt, hbH] at hQ0
          have hrem_le : ((p.H - h : ℕ) : ℝ) ≤ (p.H : ℝ) := by exact_mod_cast Nat.sub_le p.H h
          have hrem1 : (1 : ℝ) + ((p.H - (h + 1) : ℕ) : ℝ) = ((p.H - h : ℕ) : ℝ) := by
            have : 1 + (p.H - (h + 1)) = p.H - h := by omega
            exact_mod_cast this
          have hku_le : kernelApply Phat (Vunder p.H (ellVal p) N Phat r (h + 1)) s a ≤
              ((p.H - (h + 1) : ℕ) : ℝ) :=
            kernelApply_le_const Phat
              (fun s' => (hih4 s').2.1.trans ((hih4 s').2.2.1.trans (hih4 s').2.2.2)) s a
          have hmax0 : max 0 (r.val ⟨h, hh⟩ s a +
              kernelApply Phat (Vunder p.H (ellVal p) N Phat r (h + 1)) s a - (p.H : ℝ)) = 0 :=
            max_eq_left (by linarith [r.le_one ⟨h, hh⟩ s a])
          linarith
        have hbu := lemma9_bonus_step p P r hE1 hE2 hE3 hlt s a hn1 hih4
          (f := Vunder p.H (ellVal p) N Phat r (h + 1)) (fun s' => by
            rw [abs_le]; unfold Wfunc; constructor <;> linarith [hih4 s'])
        rw [Qunder_of_lt (ellVal p) N Phat r hlt, Vpolicy_of_lt P r πhat hh]
        have hmono : kernelApply P (Vunder p.H (ellVal p) N Phat r (h + 1)) s a ≤
            kernelApply P (Vpolicy P r πhat (h + 1)) s a :=
          kernelApply_mono P (fun s' => (ih s').2.1) s a
        have hpol_nn : 0 ≤ r.val ⟨h, hh⟩ s a + kernelApply P (Vpolicy P r πhat (h + 1)) s a :=
          add_nonneg (r.nonneg ⟨h, hh⟩ s a)
            (kernelApply_nonneg P (Vpolicy_nonneg P r πhat (h + 1) (by omega)) s a)
        exact max_le hpol_nn (by linarith [(abs_le.mp hbu).2])
    exact ⟨(hwd h (le_of_lt hlt) s).1, hVunder_le_pol,
      Vpolicy_le_Vstar P r πhat h (by omega) s, hVbar_ge, (hwd h (le_of_lt hlt) s).2.2⟩

-- Section 18: Lemma 10 (Universal Cumulative Variance Identity for V^*)

theorem lemma10_cumulative_variance {S A : Type} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] [Nonempty A] {H : ℕ} (hH : 1 ≤ H)
    (P : Kernel S A) (r : Reward S A H) (π : Policy S A H)
    {h : ℕ} (hh : h ≤ H - 1) (s : S) :
    ∑ t ∈ Finset.Ico h (H - 1),
      ∑ s' : S, ∑ a' : A, occCond P π h t s s' a' * kernelVar P (Vstar P r (t + 1)) s' a' ≤
      (H : ℝ) ^ 2 := by
  let Φ : ℕ → S → ℝ := fun t s' => (Vstar P r t s') ^ 2 - 2 * (H : ℝ) * Vstar P r t s'
  -- Pointwise supermartingale-variance inequality: Var_P(V^*_{t+1}) <= P Φ_{t+1} - Φ_t.
  have hpt : ∀ (t : ℕ) (ht : t < H - 1) (s' : S) (a' : A),
      kernelVar P (Vstar P r (t + 1)) s' a' ≤
        kernelApply P (Φ (t + 1)) s' a' - Φ t s' := by
    intro t ht s' a'
    have hVge : kernelApply P (Vstar P r (t + 1)) s' a' ≤ Vstar P r t s' := by
      have h1 := Qstar_le_Vstar P r t s' a'
      rw [Qstar_of_lt P r (by omega)] at h1
      linarith [r.nonneg ⟨t, by omega⟩ s' a']
    have hVleH : Vstar P r t s' ≤ (H : ℝ) := Vstar_le_H P r t s'
    have hPVleH : kernelApply P (Vstar P r (t + 1)) s' a' ≤ (H : ℝ) :=
      kernelApply_le_const P (Vstar_le_H P r (t + 1)) s' a'
    have hkerΦ : kernelApply P (Φ (t + 1)) s' a' =
        kernelApply P (fun u => (Vstar P r (t + 1) u) ^ 2) s' a' -
        2 * (H : ℝ) * kernelApply P (Vstar P r (t + 1)) s' a' := by
      unfold Φ
      rw [kernelApply_sub, kernelApply_smul]
    rw [kernelVar_eq_second_moment_sub_sq, hkerΦ]
    unfold Φ
    nlinarith
  -- Reindex Ico h (H - 1) as Fin ((H - 1) - h) and telescope.
  let L := (H - 1) - h
  have hreindex : ∑ t ∈ Finset.Ico h (H - 1),
      ∑ s' : S, ∑ a' : A, occCond P π h t s s' a' * kernelVar P (Vstar P r (t + 1)) s' a' =
      ∑ d : Fin L,
        ∑ s' : S, stateOccStep P π h d.1 s s' *
          kernelVar P (Vstar P r (h + d.1 + 1)) s' (π ⟨h + d.1, by have := d.2; omega⟩ s') := by
    let g : ℕ → ℝ := fun t =>
      ∑ s' : S, ∑ a' : A, occCond P π h t s s' a' * kernelVar P (Vstar P r (t + 1)) s' a'
    have hbij : ∑ t ∈ Finset.Ico h (H - 1), g t = ∑ d ∈ Finset.range L, g (h + d) := by
      refine Finset.sum_bij (fun t _ => t - h) ?_ ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_Ico] at ht
        simp only [Finset.mem_range, L]; omega
      · intro t1 ht1 t2 ht2 heq
        simp only [Finset.mem_Ico] at ht1 ht2
        dsimp only at heq; omega
      · intro d hd
        simp only [Finset.mem_range, L] at hd
        refine ⟨h + d, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
      · intro t ht
        simp only [Finset.mem_Ico] at ht
        have : h + (t - h) = t := by omega
        rw [this]
    rw [hbij, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hdL : d.1 < L := d.2
    dsimp only [L] at hdL
    unfold g
    rw [sum_occCond_mul P π (by omega) (by omega) s (kernelVar P (Vstar P r (h + d.1 + 1)))]
    have hsub : h + d.1 - h = d.1 := by omega
    rw [hsub]
  rw [hreindex]
  let EΦ : ℕ → ℝ := fun d => ∑ s' : S, stateOccStep P π h d s s' * Φ (h + d) s'
  have hstep_le : ∀ d : Fin L,
      ∑ s' : S, stateOccStep P π h d.1 s s' *
        kernelVar P (Vstar P r (h + d.1 + 1)) s' (π ⟨h + d.1, by have := d.2; omega⟩ s') ≤
      EΦ (d.1 + 1) - EΦ d.1 := by
    intro d
    have hdL : d.1 < L := d.2
    dsimp only [L] at hdL
    have h1 : ∑ s' : S, stateOccStep P π h d.1 s s' *
        kernelVar P (Vstar P r (h + d.1 + 1)) s' (π ⟨h + d.1, by omega⟩ s') ≤
        ∑ s' : S, stateOccStep P π h d.1 s s' *
          (kernelApply P (Φ (h + d.1 + 1)) s' (π ⟨h + d.1, by omega⟩ s') - Φ (h + d.1) s') :=
      Finset.sum_le_sum fun s' _ =>
        mul_le_mul_of_nonneg_left (hpt (h + d.1) (by omega) s' _)
          (stateOccStep_nonneg P π d.1 h s s')
    have h2 : ∑ s' : S, stateOccStep P π h d.1 s s' *
        (kernelApply P (Φ (h + d.1 + 1)) s' (π ⟨h + d.1, by omega⟩ s') - Φ (h + d.1) s') =
        EΦ (d.1 + 1) - EΦ d.1 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      congr 1
      have hck := sum_stateOccStep_kernelApply P π d.1 h (by omega) s (Φ (h + d.1 + 1))
      simpa [EΦ, Nat.add_assoc] using hck
    linarith
  have htele : ∑ d : Fin L, (EΦ (d.1 + 1) - EΦ d.1) = EΦ L - EΦ 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun d => EΦ (d + 1) - EΦ d) L]
    exact Finset.sum_range_sub EΦ L
  have hEL_le : EΦ L ≤ 0 := by
    unfold EΦ
    refine Finset.sum_nonpos fun s' _ => ?_
    refine mul_nonpos_of_nonneg_of_nonpos (stateOccStep_nonneg P π L h s s') ?_
    have hidx : h + L = H - 1 := by dsimp only [L]; omega
    rw [hidx]
    unfold Φ
    have h0 := Vstar_nonneg P r (H - 1) s'
    have h1 : Vstar P r (H - 1) s' ≤ 1 := by
      have hr := Vstar_le_rem P r (H - 1) (Nat.sub_le H 1) s'
      have hsub : ((H - (H - 1) : ℕ) : ℝ) = 1 := by
        have : H - (H - 1) = 1 := by omega
        exact_mod_cast this
      linarith
    have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    nlinarith
  have hE0_ge : -((H : ℝ) ^ 2) ≤ EΦ 0 := by
    have hE0 : EΦ 0 = Φ h s := by
      unfold EΦ
      simp [stateOccStep]
    rw [hE0]
    unfold Φ
    nlinarith [sq_nonneg ((H : ℝ) - Vstar P r h s)]
  calc ∑ d : Fin L,
        ∑ s' : S, stateOccStep P π h d.1 s s' *
          kernelVar P (Vstar P r (h + d.1 + 1)) s' (π ⟨h + d.1, by have := d.2; omega⟩ s')
      ≤ ∑ d : Fin L, (EΦ (d.1 + 1) - EΦ d.1) := Finset.sum_le_sum fun d _ => hstep_le d
    _ = EΦ L - EΦ 0 := htele
    _ ≤ (H : ℝ) ^ 2 := by linarith

-- Section 19: Lemma 11 (Width Bound Along πbar)

def widthA {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (p : ValidParams S A) (P : Kernel S A) (r : Reward S A p.H)
    (N : S → A → ℕ) (Phat : Kernel S A) (h : ℕ) (s : S) : ℝ :=
  letI : Nonempty A := p.nonemptyA
  2 * Real.exp 2 *
    ∑ t ∈ Finset.Ico h (p.H - 1), ∑ s' : S, ∑ a' : A,
      if NthrVal p ≤ (N s' a' : ℝ) then
        occCond P (piBar p.H (ellVal p) N Phat r) h t s s' a' *
          Real.sqrt (2 * kernelVar P (Vstar P r (t + 1)) s' a' * ellVal p / (N s' a' : ℝ))
      else 0

def widthB {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (p : ValidParams S A) (P : Kernel S A) (r : Reward S A p.H)
    (N : S → A → ℕ) (Phat : Kernel S A) (h : ℕ) (s : S) : ℝ :=
  letI : Nonempty A := p.nonemptyA
  40 * Real.exp 2 * (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * ellVal p *
    ∑ t ∈ Finset.Ico h (p.H - 1), ∑ s' : S, ∑ a' : A,
      if NthrVal p ≤ (N s' a' : ℝ) then
        occCond P (piBar p.H (ellVal p) N Phat r) h t s s' a' / (N s' a' : ℝ)
      else 0

def widthC {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (p : ValidParams S A) (P : Kernel S A) (r : Reward S A p.H)
    (N : S → A → ℕ) (Phat : Kernel S A) (h : ℕ) (s : S) : ℝ :=
  letI : Nonempty A := p.nonemptyA
  Real.exp 2 * (p.H : ℝ) *
    ∑ t ∈ Finset.Ico h (p.H - 1), ∑ s' : S, ∑ a' : A,
      if ¬ (NthrVal p ≤ (N s' a' : ℝ)) then
        occCond P (piBar p.H (ellVal p) N Phat r) h t s s' a'
      else 0

lemma widthA_nonneg {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (p : ValidParams S A) (P : Kernel S A) (r : Reward S A p.H)
    (N : S → A → ℕ) (Phat : Kernel S A) (h : ℕ) (s : S) :
    0 ≤ widthA p P r N Phat h s := by
  unfold widthA
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ =>
    Finset.sum_nonneg fun s' _ => Finset.sum_nonneg fun a' _ => ?_)
  split_ifs
  · exact mul_nonneg (occCond_nonneg _ _ _ _ _ _ _) (Real.sqrt_nonneg _)
  · exact le_rfl

lemma widthB_nonneg {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (p : ValidParams S A) (P : Kernel S A) (r : Reward S A p.H)
    (N : S → A → ℕ) (Phat : Kernel S A) (h : ℕ) (s : S) :
    0 ≤ widthB p P r N Phat h s := by
  unfold widthB
  have hell : 0 < ellVal p := by linarith [ellVal_gt_one p]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ =>
    Finset.sum_nonneg fun s' _ => Finset.sum_nonneg fun a' _ => ?_)
  split_ifs
  · exact div_nonneg (occCond_nonneg _ _ _ _ _ _ _) (Nat.cast_nonneg _)
  · exact le_rfl

lemma widthC_nonneg {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (p : ValidParams S A) (P : Kernel S A) (r : Reward S A p.H)
    (N : S → A → ℕ) (Phat : Kernel S A) (h : ℕ) (s : S) :
    0 ≤ widthC p P r N Phat h s := by
  unfold widthC
  refine mul_nonneg (mul_nonneg (Real.exp_pos 2).le (Nat.cast_nonneg p.H))
    (Finset.sum_nonneg fun t _ =>
      Finset.sum_nonneg fun s' _ => Finset.sum_nonneg fun a' _ => ?_)
  by_cases hle : NthrVal p ≤ (N s' a' : ℝ)
  · simp [hle]
  · simp [hle, occCond_nonneg]

lemma one_le_NthrVal {S A : Type} [Fintype S] [Fintype A] (p : ValidParams S A) :
    1 ≤ NthrVal p := by
  unfold NthrVal
  have hS : (5 : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast p.hS
  have hH : (3 : ℝ) ≤ (p.H : ℝ) := by exact_mod_cast p.three_le_H
  have hell : 1 < ellVal p := ellVal_gt_one p
  have hlog : 0 < Real.log ((budgetK p : ℝ) + 1) := log_K_add_one_pos p
  have h1 : (9 : ℝ) ≤ (p.H : ℝ) ^ 2 := by nlinarith
  have h2 : (45 : ℝ) ≤ (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) := by nlinarith
  have h3 : (1440 : ℝ) ≤ 32 * (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * ellVal p := by nlinarith
  nlinarith

-- Helper 1 for Lemma 11: empirical variance transfer for width recursion.
lemma lemma11_var_bound {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (p : ValidParams S A) (P : Kernel S A) (r : Reward S A p.H)
    {ω : Tape S A p.H (budgetK p)}
    (hE1 : EventE1 p P ω) (hE2 : EventE2 p P r ω) (hE3 : EventE3 p P r ω)
    {h : ℕ} (hlt : h < p.H - 1) (s : S) (a : A)
    (hn1 : 1 ≤ visitCount (simTraj p.x1 (alg1Expl p) ω) s a) :
    letI : Nonempty S := p.nonemptyS
    letI : Nonempty A := p.nonemptyA
    let τ := simTraj p.x1 (alg1Expl p) ω
    let N := visitCount τ
    let Phat := empKernel τ
    2 * Real.sqrt (2 * kernelVar Phat (Vunder p.H (ellVal p) N Phat r (h + 1)) s a *
        ellVal p / (N s a : ℝ)) ≤
      (1 / (2 * (p.H : ℝ))) * kernelApply Phat (Wfunc p.H (ellVal p) N Phat r (h + 1)) s a +
      2 * Real.sqrt (2 * kernelVar P (Vstar P r (h + 1)) s a * ellVal p / (N s a : ℝ)) +
      5 * (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * ellVal p / (N s a : ℝ) := by
  letI : Nonempty S := p.nonemptyS
  letI : Nonempty A := p.nonemptyA
  dsimp only
  let τ := simTraj p.x1 (alg1Expl p) ω
  let N := visitCount τ
  let Phat := empKernel τ
  let n := N s a
  have hnK : n ≤ budgetK p * (p.H - 1) := visitCount_le_mul τ s a
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hH3 : (3 : ℝ) ≤ (p.H : ℝ) := by exact_mod_cast p.three_le_H
  have hH_pos : (0 : ℝ) < (p.H : ℝ) := by exact_mod_cast p.H_pos
  have hS5 : (5 : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast p.hS
  have hell : 0 < ellVal p := by linarith [ellVal_gt_one p]
  have h9 := lemma9_optimism_pessimism p P r hE1 hE2 hE3
  have hPhat_eq : ∀ s' : S, Phat.prob s a s' = (prefixEmpKernel p.x1 ω n hn1).prob s a s' :=
    fun s' => empKernel_simTrajPrefix_eq_prefixEmpKernel p.x1 (alg1Expl p) ω (budgetK p) s a hn1 s'
  have hker_eq : ∀ g : S → ℝ, kernelApply Phat g s a =
      kernelApply (prefixEmpKernel p.x1 ω n hn1) g s a := by
    intro g; unfold kernelApply
    refine Finset.sum_congr rfl fun s' _ => by rw [hPhat_eq s']
  have hvar_eq : ∀ g : S → ℝ, kernelVar Phat g s a =
      kernelVar (prefixEmpKernel p.x1 ω n hn1) g s a := by
    intro g; unfold kernelVar; rw [hker_eq g]
    refine Finset.sum_congr rfl fun s' _ => by rw [hPhat_eq s']
  let Wnext := Wfunc p.H (ellVal p) N Phat r (h + 1)
  let Vnext := Vstar P r (h + 1)
  let VunderNext := Vunder p.H (ellVal p) N Phat r (h + 1)
  have hW_bounds : ∀ s' : S, 0 ≤ Wnext s' ∧ Wnext s' ≤ (p.H : ℝ) := by
    intro s'
    have hks := h9 (h + 1) (by omega) s'
    have hrem : ((p.H - (h + 1) : ℕ) : ℝ) ≤ (p.H : ℝ) := by exact_mod_cast Nat.sub_le p.H (h + 1)
    unfold Wnext Wfunc; constructor <;> linarith
  have hmink : Real.sqrt (kernelVar Phat VunderNext s a) ≤
      Real.sqrt (kernelVar P Vnext s a) + (p.H : ℝ) * Real.sqrt (ellVal p / (n : ℝ)) +
      Real.sqrt ((p.H : ℝ) * kernelApply Phat Wnext s a) := by
    have hdecomp : VunderNext = fun s' => Vnext s' + (VunderNext s' - Vnext s') := by
      ext s'; ring
    have h1 : Real.sqrt (kernelVar Phat VunderNext s a) ≤
        Real.sqrt (kernelVar Phat Vnext s a) +
        Real.sqrt (kernelVar Phat (fun s' => VunderNext s' - Vnext s') s a) := by
      conv_lhs => rw [hdecomp]
      exact lemma8_sqrt_var_add_le Phat Vnext (fun s' => VunderNext s' - Vnext s') s a
    have h2 : Real.sqrt (kernelVar Phat Vnext s a) ≤
        Real.sqrt (kernelVar P Vnext s a) + (p.H : ℝ) * Real.sqrt (ellVal p / (n : ℝ)) := by
      rw [hvar_eq Vnext]
      exact lemma5_part2_upper p P r hE3 ⟨h, hlt⟩ s a hn1 hnK
    have h3 : kernelVar Phat (fun s' => VunderNext s' - Vnext s') s a ≤
        (p.H : ℝ) * kernelApply Phat Wnext s a := by
      calc kernelVar Phat (fun s' => VunderNext s' - Vnext s') s a
          ≤ kernelApply Phat (fun s' => (VunderNext s' - Vnext s') ^ 2) s a :=
            lemma8_var_le_second_moment Phat _ s a
        _ ≤ kernelApply Phat (fun s' => (p.H : ℝ) * Wnext s') s a := by
            refine kernelApply_mono Phat (fun s' => ?_) s a
            have hs' := h9 (h + 1) (by omega) s'
            have hW := hW_bounds s'
            have hd : 0 ≤ Vnext s' - VunderNext s' :=
              sub_nonneg.mpr (hs'.2.1.trans hs'.2.2.1)
            have hdW : Vnext s' - VunderNext s' ≤ Wnext s' := by
              unfold Wnext Wfunc; linarith [hs'.2.2.2.1]
            have hsq : (VunderNext s' - Vnext s') ^ 2 = (Vnext s' - VunderNext s') ^ 2 := by ring
            rw [hsq]
            nlinarith
        _ = (p.H : ℝ) * kernelApply Phat Wnext s a := kernelApply_smul Phat _ _ s a
    linarith [Real.sqrt_le_sqrt h3]
  have hmul := mul_le_mul_of_nonneg_left hmink
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg (2 * ellVal p / (n : ℝ))))
  have hprod_lhs : 2 * Real.sqrt (2 * ellVal p / (n : ℝ)) *
      Real.sqrt (kernelVar Phat VunderNext s a) =
      2 * Real.sqrt (2 * kernelVar Phat VunderNext s a * ellVal p / (n : ℝ)) := by
    rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
    congr 2; ring
  have hprod_rhs1 : 2 * Real.sqrt (2 * ellVal p / (n : ℝ)) *
      Real.sqrt (kernelVar P Vnext s a) =
      2 * Real.sqrt (2 * kernelVar P Vnext s a * ellVal p / (n : ℝ)) := by
    rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
    congr 2; ring
  have hprod_rhs2 : 2 * Real.sqrt (2 * ellVal p / (n : ℝ)) *
      ((p.H : ℝ) * Real.sqrt (ellVal p / (n : ℝ))) ≤ (p.H : ℝ) ^ 2 * ellVal p / (n : ℝ) := by
    have hsqrt2u : Real.sqrt (2 * ellVal p / (n : ℝ)) =
        Real.sqrt 2 * Real.sqrt (ellVal p / (n : ℝ)) := by
      have harg : 2 * ellVal p / (n : ℝ) = 2 * (ellVal p / (n : ℝ)) := by ring
      rw [harg, Real.sqrt_mul (by norm_num)]
    rw [hsqrt2u]
    have hu2 : Real.sqrt (ellVal p / (n : ℝ)) * Real.sqrt (ellVal p / (n : ℝ)) =
        ellVal p / (n : ℝ) := Real.mul_self_sqrt (by positivity)
    have hrew : 2 * (Real.sqrt 2 * Real.sqrt (ellVal p / (n : ℝ))) *
        ((p.H : ℝ) * Real.sqrt (ellVal p / (n : ℝ))) =
        (2 * Real.sqrt 2 * (p.H : ℝ)) * (ellVal p / (n : ℝ)) := by
      calc 2 * (Real.sqrt 2 * Real.sqrt (ellVal p / (n : ℝ))) *
            ((p.H : ℝ) * Real.sqrt (ellVal p / (n : ℝ)))
          = (2 * Real.sqrt 2 * (p.H : ℝ)) *
            (Real.sqrt (ellVal p / (n : ℝ)) * Real.sqrt (ellVal p / (n : ℝ))) := by ring
        _ = (2 * Real.sqrt 2 * (p.H : ℝ)) * (ellVal p / (n : ℝ)) := by rw [hu2]
    rw [hrew]
    have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have h2s : 2 * Real.sqrt 2 * (p.H : ℝ) ≤ (p.H : ℝ) ^ 2 := by nlinarith
    have hnn : 0 ≤ ellVal p / (n : ℝ) := by positivity
    have hmul2 := mul_le_mul_of_nonneg_right h2s hnn
    have hr : (p.H : ℝ) ^ 2 * (ellVal p / (n : ℝ)) = (p.H : ℝ) ^ 2 * ellVal p / (n : ℝ) := by ring
    linarith
  have hamgm : 2 * Real.sqrt (2 * ellVal p / (n : ℝ)) *
      Real.sqrt ((p.H : ℝ) * kernelApply Phat Wnext s a) ≤
      (1 / (2 * (p.H : ℝ))) * kernelApply Phat Wnext s a +
      4 * (p.H : ℝ) ^ 2 * ellVal p / (n : ℝ) := by
    have hWnn : 0 ≤ kernelApply Phat Wnext s a :=
      kernelApply_nonneg Phat (fun s' => (hW_bounds s').1) s a
    set a1 := Real.sqrt ((1 / (2 * (p.H : ℝ))) * kernelApply Phat Wnext s a)
    set b1 := Real.sqrt (4 * (p.H : ℝ) ^ 2 * ellVal p / (n : ℝ))
    have ha12 : a1 ^ 2 = (1 / (2 * (p.H : ℝ))) * kernelApply Phat Wnext s a :=
      Real.sq_sqrt (by positivity)
    have hb12 : b1 ^ 2 = 4 * (p.H : ℝ) ^ 2 * ellVal p / (n : ℝ) :=
      Real.sq_sqrt (by positivity)
    have hprod : a1 * b1 = Real.sqrt (2 * ellVal p / (n : ℝ)) *
        Real.sqrt ((p.H : ℝ) * kernelApply Phat Wnext s a) := by
      unfold a1 b1
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp [hH_pos.ne', hn_pos.ne']
      ring
    have hsq : 0 ≤ (a1 - b1) ^ 2 := sq_nonneg _
    have hexp : (a1 - b1) ^ 2 = a1 ^ 2 - 2 * (a1 * b1) + b1 ^ 2 := by ring
    linarith
  have h5le : 5 * (p.H : ℝ) ^ 2 * ellVal p / (n : ℝ) ≤
      5 * (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * ellVal p / (n : ℝ) := by
    have hnn : 0 ≤ 5 * (p.H : ℝ) ^ 2 * ellVal p / (n : ℝ) := by positivity
    have hS1 : (1 : ℝ) ≤ (Fintype.card S : ℝ) := by linarith
    have hmul2 := mul_le_mul_of_nonneg_left hS1 hnn
    have hr : 5 * (p.H : ℝ) ^ 2 * ellVal p / (n : ℝ) * (Fintype.card S : ℝ) =
        5 * (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * ellVal p / (n : ℝ) := by ring
    linarith
  have h14 : (p.H : ℝ) ^ 2 * ellVal p / (n : ℝ) + 4 * (p.H : ℝ) ^ 2 * ellVal p / (n : ℝ) =
      5 * (p.H : ℝ) ^ 2 * ellVal p / (n : ℝ) := by ring
  rw [mul_add, mul_add, hprod_lhs, hprod_rhs1] at hmul
  linarith

-- Helper 2 for Lemma 11: empirical-to-true kernel transition for width recursion.
lemma lemma11_kernel_step {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (p : ValidParams S A) (P : Kernel S A) (r : Reward S A p.H)
    {ω : Tape S A p.H (budgetK p)}
    (hE1 : EventE1 p P ω) (hE2 : EventE2 p P r ω) (hE3 : EventE3 p P r ω)
    {h : ℕ} (hlt : h < p.H - 1) (s : S) (a : A)
    (hn1 : 1 ≤ visitCount (simTraj p.x1 (alg1Expl p) ω) s a) :
    letI : Nonempty S := p.nonemptyS
    letI : Nonempty A := p.nonemptyA
    let τ := simTraj p.x1 (alg1Expl p) ω
    let N := visitCount τ
    let Phat := empKernel τ
    (1 + 3 / (2 * (p.H : ℝ))) * kernelApply Phat (Wfunc p.H (ellVal p) N Phat r (h + 1)) s a ≤
      (1 + 2 / (p.H : ℝ)) * kernelApply P (Wfunc p.H (ellVal p) N Phat r (h + 1)) s a +
      5 * (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * ellVal p / (N s a : ℝ) := by
  letI : Nonempty S := p.nonemptyS
  letI : Nonempty A := p.nonemptyA
  dsimp only
  let τ := simTraj p.x1 (alg1Expl p) ω
  let N := visitCount τ
  let Phat := empKernel τ
  let n := N s a
  have hnK : n ≤ budgetK p * (p.H - 1) := visitCount_le_mul τ s a
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hH3 : (3 : ℝ) ≤ (p.H : ℝ) := by exact_mod_cast p.three_le_H
  have hH_pos : (0 : ℝ) < (p.H : ℝ) := by exact_mod_cast p.H_pos
  have hell : 0 < ellVal p := by linarith [ellVal_gt_one p]
  have h9 := lemma9_optimism_pessimism p P r hE1 hE2 hE3
  have hPhat_eq : ∀ s' : S, Phat.prob s a s' = (prefixEmpKernel p.x1 ω n hn1).prob s a s' :=
    fun s' => empKernel_simTrajPrefix_eq_prefixEmpKernel p.x1 (alg1Expl p) ω (budgetK p) s a hn1 s'
  have hker_eq : ∀ g : S → ℝ, kernelApply Phat g s a =
      kernelApply (prefixEmpKernel p.x1 ω n hn1) g s a := by
    intro g; unfold kernelApply
    refine Finset.sum_congr rfl fun s' _ => by rw [hPhat_eq s']
  let Wnext := Wfunc p.H (ellVal p) N Phat r (h + 1)
  have hW_bounds : ∀ s' : S, 0 ≤ Wnext s' ∧ Wnext s' ≤ (p.H : ℝ) := by
    intro s'
    have hks := h9 (h + 1) (by omega) s'
    have hrem : ((p.H - (h + 1) : ℕ) : ℝ) ≤ (p.H : ℝ) := by exact_mod_cast Nat.sub_le p.H (h + 1)
    unfold Wnext Wfunc; constructor <;> linarith
  have h6 := lemma6_part2 p P hE1 s a hn1 hnK (B := (p.H : ℝ)) (η := 1 / (4 * (p.H : ℝ)))
    (by positivity) (fun s' => (hW_bounds s').1) (fun s' => (hW_bounds s').2)
  have hdiff : kernelApply Phat Wnext s a - kernelApply P Wnext s a ≤
      ∑ s' : S, |(prefixEmpKernel p.x1 ω n hn1).prob s a s' - P.prob s a s'| * Wnext s' := by
    rw [hker_eq Wnext]
    unfold kernelApply
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun s' _ => ?_
    have h1 : (prefixEmpKernel p.x1 ω n hn1).prob s a s' * Wnext s' -
        P.prob s a s' * Wnext s' =
        ((prefixEmpKernel p.x1 ω n hn1).prob s a s' - P.prob s a s') * Wnext s' := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (hW_bounds s').1
  have hcoef1 : 1 / (2 * (1 / (4 * (p.H : ℝ)))) + 2 / 3 ≤ 3 * (p.H : ℝ) := by
    have hinv : 1 / (2 * (1 / (4 * (p.H : ℝ)))) = 2 * (p.H : ℝ) := by
      field_simp [hH_pos.ne']; ring
    linarith
  have hPhat_le : kernelApply Phat Wnext s a ≤
      (1 + 1 / (4 * (p.H : ℝ))) * kernelApply P Wnext s a +
      3 * (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * ellVal p / (n : ℝ) := by
    have hnn : 0 ≤ (Fintype.card S : ℝ) * (p.H : ℝ) * ellVal p / (n : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hcoef1 hnn
    have hl : (1 / (2 * (1 / (4 * (p.H : ℝ)))) + 2 / 3) *
        ((Fintype.card S : ℝ) * (p.H : ℝ) * ellVal p / (n : ℝ)) =
        (1 / (2 * (1 / (4 * (p.H : ℝ)))) + 2 / 3) * (Fintype.card S : ℝ) * (p.H : ℝ) * ellVal p / (n : ℝ) := by
      ring
    have hr : 3 * (p.H : ℝ) * ((Fintype.card S : ℝ) * (p.H : ℝ) * ellVal p / (n : ℝ)) =
        3 * (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * ellVal p / (n : ℝ) := by ring
    linarith
  have h12 : (1 + 3 / (2 * (p.H : ℝ))) * (1 + 1 / (4 * (p.H : ℝ))) ≤ 1 + 2 / (p.H : ℝ) := by
    have hexp : (1 + 3 / (2 * (p.H : ℝ))) * (1 + 1 / (4 * (p.H : ℝ))) =
        1 + 7 / (4 * (p.H : ℝ)) + 3 / (8 * (p.H : ℝ) ^ 2) := by
      field_simp [hH_pos.ne']; ring
    have hrem : 3 / (8 * (p.H : ℝ) ^ 2) ≤ 1 / (4 * (p.H : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hsum : 7 / (4 * (p.H : ℝ)) + 1 / (4 * (p.H : ℝ)) = 2 / (p.H : ℝ) := by
      field_simp [hH_pos.ne']; ring
    linarith
  have h3le5 : (1 + 3 / (2 * (p.H : ℝ))) * 3 ≤ 5 := by
    have h1 : 3 / (2 * (p.H : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hstep := mul_le_mul_of_nonneg_left hPhat_le (by positivity : 0 ≤ 1 + 3 / (2 * (p.H : ℝ)))
  have hker0 := kernelApply_nonneg P (fun s' => (hW_bounds s').1) s a
  have hterm1 : (1 + 3 / (2 * (p.H : ℝ))) * ((1 + 1 / (4 * (p.H : ℝ))) * kernelApply P Wnext s a) ≤
      (1 + 2 / (p.H : ℝ)) * kernelApply P Wnext s a := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h12 hker0
  have hterm2 : (1 + 3 / (2 * (p.H : ℝ))) *
      (3 * (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * ellVal p / (n : ℝ)) ≤
      5 * (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * ellVal p / (n : ℝ) := by
    have hnn : 0 ≤ (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * ellVal p / (n : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right h3le5 hnn
    have hl : (1 + 3 / (2 * (p.H : ℝ))) * 3 *
        ((p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * ellVal p / (n : ℝ)) =
        (1 + 3 / (2 * (p.H : ℝ))) *
          (3 * (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * ellVal p / (n : ℝ)) := by ring
    have hr : 5 * ((p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * ellVal p / (n : ℝ)) =
        5 * (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * ellVal p / (n : ℝ) := by ring
    linarith
  linarith

-- One-step width recursion (★) along πbar.
lemma lemma11_one_step {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (p : ValidParams S A) (P : Kernel S A) (r : Reward S A p.H)
    {ω : Tape S A p.H (budgetK p)}
    (hE1 : EventE1 p P ω) (hE2 : EventE2 p P r ω) (hE3 : EventE3 p P r ω)
    {h : ℕ} (hlt : h < p.H - 1) (s : S) :
    letI : Nonempty S := p.nonemptyS
    letI : Nonempty A := p.nonemptyA
    let τ := simTraj p.x1 (alg1Expl p) ω
    let N := visitCount τ
    let Phat := empKernel τ
    let a := piBar p.H (ellVal p) N Phat r ⟨h, by omega⟩ s
    Wfunc p.H (ellVal p) N Phat r h s ≤
      (if NthrVal p ≤ (N s a : ℝ) then
        2 * Real.sqrt (2 * kernelVar P (Vstar P r (h + 1)) s a * ellVal p / (N s a : ℝ)) +
          40 * (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * ellVal p / (N s a : ℝ)
      else (p.H : ℝ)) +
      (1 + 2 / (p.H : ℝ)) * kernelApply P (Wfunc p.H (ellVal p) N Phat r (h + 1)) s a := by
  letI : Nonempty S := p.nonemptyS
  letI : Nonempty A := p.nonemptyA
  dsimp only
  let τ := simTraj p.x1 (alg1Expl p) ω
  let N := visitCount τ
  let Phat := empKernel τ
  set a := piBar p.H (ellVal p) N Phat r ⟨h, by omega⟩ s
  have hh : h < p.H := by omega
  have hH_pos : (0 : ℝ) < (p.H : ℝ) := by exact_mod_cast p.H_pos
  have h9 := lemma9_optimism_pessimism p P r hE1 hE2 hE3
  have hW_bounds : ∀ (k : ℕ) (hk : k ≤ p.H - 1) (s' : S),
      0 ≤ Wfunc p.H (ellVal p) N Phat r k s' ∧ Wfunc p.H (ellVal p) N Phat r k s' ≤ (p.H : ℝ) := by
    intro k hk s'
    have hks := h9 k hk s'
    have hrem : ((p.H - k : ℕ) : ℝ) ≤ (p.H : ℝ) := by exact_mod_cast Nat.sub_le p.H k
    unfold Wfunc; constructor <;> linarith
  by_cases hgood : NthrVal p ≤ (N s a : ℝ)
  · rw [if_pos hgood]
    let n := N s a
    have hn1 : 1 ≤ n := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) := (one_le_NthrVal p).trans hgood
      exact_mod_cast h1
    let Wnext := Wfunc p.H (ellVal p) N Phat r (h + 1)
    let VunderNext := Vunder p.H (ellVal p) N Phat r (h + 1)
    have hW_step1 : Wfunc p.H (ellVal p) N Phat r h s ≤
        (1 + 1 / (p.H : ℝ)) * kernelApply Phat Wnext s a +
        2 * Real.sqrt (2 * kernelVar Phat VunderNext s a * ellVal p / (n : ℝ)) +
        30 * (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * ellVal p / (n : ℝ) := by
      have hVb : Vbar p.H (ellVal p) N Phat r h s = Qbar p.H (ellVal p) N Phat r h s a := by
        rw [Vbar_eq_maxA_Qbar p.H (ellVal p) N Phat r hh]
        exact (eval_argmaxA (Qbar p.H (ellVal p) N Phat r h s)).symm
      have hVu : Qunder p.H (ellVal p) N Phat r h s a ≤ Vunder p.H (ellVal p) N Phat r h s := by
        rw [Vunder_eq_maxA_Qunder p.H (ellVal p) N Phat r hh]
        exact le_maxA (Qunder p.H (ellVal p) N Phat r h s) a
      have hQdiff : Qbar p.H (ellVal p) N Phat r h s a - Qunder p.H (ellVal p) N Phat r h s a ≤
          kernelApply Phat Wnext s a + 2 * bHat p.H (ellVal p) N Phat r h s a := by
        rw [Qbar_of_lt (ellVal p) N Phat r hlt, Qunder_of_lt (ellVal p) N Phat r hlt]
        have h1 := min_le_right ((p.H - h : ℕ) : ℝ)
          (r.val ⟨h, hh⟩ s a + kernelApply Phat (Vbar p.H (ellVal p) N Phat r (h + 1)) s a +
            bHat p.H (ellVal p) N Phat r h s a)
        have h2 := le_max_right (0 : ℝ)
          (r.val ⟨h, hh⟩ s a + kernelApply Phat VunderNext s a - bHat p.H (ellVal p) N Phat r h s a)
        have hWker : kernelApply Phat Wnext s a =
            kernelApply Phat (Vbar p.H (ellVal p) N Phat r (h + 1)) s a -
              kernelApply Phat VunderNext s a := kernelApply_sub Phat _ _ s a
        linarith
      have hb_eq : bHat p.H (ellVal p) N Phat r h s a =
          Real.sqrt (2 * kernelVar Phat VunderNext s a * ellVal p / (n : ℝ)) +
          (1 / (2 * (p.H : ℝ))) * kernelApply Phat Wnext s a +
          15 * (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * ellVal p / (n : ℝ) := by
        unfold bHat phase2Bonus
        rw [if_pos hn1]
        rfl
      have hhalf : kernelApply Phat Wnext s a +
          2 * ((1 / (2 * (p.H : ℝ))) * kernelApply Phat Wnext s a) =
          (1 + 1 / (p.H : ℝ)) * kernelApply Phat Wnext s a := by
        field_simp [hH_pos.ne']
      have h30 : 2 * (15 * (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * ellVal p / (n : ℝ)) =
          30 * (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * ellVal p / (n : ℝ) := by ring
      unfold Wfunc
      linarith
    have hvar_bound := lemma11_var_bound p P r hE1 hE2 hE3 hlt s a hn1
    have hW_step2 := lemma11_kernel_step p P r hE1 hE2 hE3 hlt s a hn1
    have hcoef_W : (1 + 1 / (p.H : ℝ)) * kernelApply Phat Wnext s a +
        (1 / (2 * (p.H : ℝ))) * kernelApply Phat Wnext s a =
        (1 + 3 / (2 * (p.H : ℝ))) * kernelApply Phat Wnext s a := by
      field_simp [hH_pos.ne']; ring
    have h40 : 30 * (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * ellVal p / (n : ℝ) +
        5 * (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * ellVal p / (n : ℝ) +
        5 * (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * ellVal p / (n : ℝ) =
        40 * (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * ellVal p / (n : ℝ) := by ring
    linarith
  · rw [if_neg hgood]
    have hWh := (hW_bounds h (le_of_lt hlt) s).2
    have hker0 := kernelApply_nonneg P (fun s' => (hW_bounds (h + 1) (by omega) s').1) s a
    have hfac0 : 0 ≤ 1 + 2 / (p.H : ℝ) := by positivity
    nlinarith

-- Lemma 11 (Width Bound Along πbar): W_h(s) <= A_h(s) + B_h(s) + C_h(s).
theorem lemma11_width_bound {S A : Type} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A]
    (p : ValidParams S A) (P : Kernel S A) (r : Reward S A p.H)
    {ω : Tape S A p.H (budgetK p)}
    (hE1 : EventE1 p P ω) (hE2 : EventE2 p P r ω) (hE3 : EventE3 p P r ω)
    {h : ℕ} (hh : h ≤ p.H - 1) (s : S) :
    letI : Nonempty S := p.nonemptyS
    letI : Nonempty A := p.nonemptyA
    let τ := simTraj p.x1 (alg1Expl p) ω
    let N := visitCount τ
    let Phat := empKernel τ
    Wfunc p.H (ellVal p) N Phat r h s ≤
      widthA p P r N Phat h s + widthB p P r N Phat h s + widthC p P r N Phat h s := by
  letI : Nonempty S := p.nonemptyS
  letI : Nonempty A := p.nonemptyA
  dsimp only
  let τ := simTraj p.x1 (alg1Expl p) ω
  let N := visitCount τ
  let Phat := empKernel τ
  let πbar := piBar p.H (ellVal p) N Phat r
  have hell : 0 < ellVal p := by linarith [ellVal_gt_one p]
  let g : ℕ → S → A → ℝ := fun t s' a' =>
    if NthrVal p ≤ (N s' a' : ℝ) then
      2 * Real.sqrt (2 * kernelVar P (Vstar P r (t + 1)) s' a' * ellVal p / (N s' a' : ℝ)) +
        40 * (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * ellVal p / (N s' a' : ℝ)
    else (p.H : ℝ)
  have hunroll := unroll_policy_le P πbar (p.H - 1) (Nat.sub_le p.H 1)
    (1 + 2 / (p.H : ℝ)) (by positivity)
    (Wfunc p.H (ellVal p) N Phat r) g
    (fun s' => Wfunc_last_eq_zero p.H_pos (ellVal p) N Phat r s')
    (fun h' hh' s' => lemma11_one_step p P r hE1 hE2 hE3 hh' s')
    h hh s
  have hgnn : ∀ t s' a', 0 ≤ g t s' a' := by
    intro t s' a'; unfold g
    split_ifs
    · exact add_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by positivity)
    · exact Nat.cast_nonneg _
  have hbound_e2 : ∑ t ∈ Finset.Ico h (p.H - 1),
      (1 + 2 / (p.H : ℝ)) ^ (t - h) *
        ∑ s' : S, ∑ a' : A, occCond P πbar h t s s' a' * g t s' a' ≤
      Real.exp 2 * ∑ t ∈ Finset.Ico h (p.H - 1),
        ∑ s' : S, ∑ a' : A, occCond P πbar h t s s' a' * g t s' a' := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht => ?_
    have ht_lt : t < p.H - 1 := (Finset.mem_Ico.mp ht).2
    have hpow : (1 + 2 / (p.H : ℝ)) ^ (t - h) ≤ Real.exp 2 :=
      one_add_div_pow_le_exp p.H_pos (by norm_num) (by omega)
    have hinner : 0 ≤ ∑ s' : S, ∑ a' : A, occCond P πbar h t s s' a' * g t s' a' :=
      Finset.sum_nonneg fun s' _ => Finset.sum_nonneg fun a' _ =>
        mul_nonneg (occCond_nonneg P πbar h t s s' a') (hgnn t s' a')
    exact mul_le_mul_of_nonneg_right hpow hinner
  have hsplit : Real.exp 2 * ∑ t ∈ Finset.Ico h (p.H - 1),
      ∑ s' : S, ∑ a' : A, occCond P πbar h t s s' a' * g t s' a' =
      widthA p P r N Phat h s + widthB p P r N Phat h s + widthC p P r N Phat h s := by
    unfold widthA widthB widthC
    have hpt : ∀ t s' a', occCond P πbar h t s s' a' * g t s' a' =
        2 * (if NthrVal p ≤ (N s' a' : ℝ) then
              occCond P πbar h t s s' a' *
                Real.sqrt (2 * kernelVar P (Vstar P r (t + 1)) s' a' * ellVal p / (N s' a' : ℝ))
            else 0) +
        (40 * (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * ellVal p) *
            (if NthrVal p ≤ (N s' a' : ℝ) then
              occCond P πbar h t s s' a' / (N s' a' : ℝ)
            else 0) +
        (p.H : ℝ) * (if ¬ (NthrVal p ≤ (N s' a' : ℝ)) then occCond P πbar h t s s' a' else 0) := by
      intro t s' a'; unfold g
      by_cases hg : NthrVal p ≤ (N s' a' : ℝ)
      · simp only [hg, not_true_eq_false, ↓reduceIte, mul_zero, add_zero]
        ring
      · simp only [hg, not_false_eq_true, ↓reduceIte, mul_zero, zero_add]
        ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    dsimp only [πbar]
    ring
  linarith

-- Section 20: Proposition 2 (Gap-Dependent Planning Reduction)

def prop2M {S A : Type} [Fintype S] [Fintype A] (p : ValidParams S A) : ℝ :=
  64 * Real.exp 4 * (p.H : ℝ) ^ 2 * ellVal p / p.ρ +
    160 * Real.exp 2 * (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * ellVal p +
    4 * Real.exp 2 * (p.H : ℝ) * NthrVal p

lemma prop2M_nonneg {S A : Type} [Fintype S] [Fintype A] (p : ValidParams S A) :
    0 ≤ prop2M p := by
  unfold prop2M
  have hell : 0 < ellVal p := by linarith [ellVal_gt_one p]
  have hρ := p.hρ_pos
  have hNthr := NthrVal_pos p
  positivity

lemma add_le_four_sq_div_add_two {x y ρ : ℝ}
    (hρ : 0 < ρ) (hx : 0 ≤ x) (hsum : ρ ≤ x + y) :
    x + y ≤ 4 * x ^ 2 / ρ + 2 * y := by
  by_cases hxy : y ≤ x
  · have hxge : ρ / 2 ≤ x := by linarith
    have h2x : 2 * x ≤ 4 * x ^ 2 / ρ := by
      rw [le_div_iff₀ hρ]
      nlinarith
    linarith
  · have h4 : 0 ≤ 4 * x ^ 2 / ρ := by positivity
    linarith

-- Bounding widthA^2, widthB, widthC in terms of J_h^{πbar}(s).
lemma width_terms_le_Jpolicy {S A : Type} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A]
    (p : ValidParams S A) (P : Kernel S A) (r : Reward S A p.H)
    (τ : Fin (budgetK p) → Episode S A p.H) {h : ℕ} (hh : h ≤ p.H - 1) (s : S) :
    letI : Nonempty S := p.nonemptyS
    letI : Nonempty A := p.nonemptyA
    let N := visitCount τ
    let Phat := empKernel τ
    let Jbar := JpolicyAux P p.H (postReward p τ) (piBar p.H (ellVal p) N Phat r) h s
    (widthA p P r N Phat h s) ^ 2 ≤ 16 * Real.exp 4 * (p.H : ℝ) ^ 2 * ellVal p * Jbar ∧
    widthB p P r N Phat h s ≤
      80 * Real.exp 2 * (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * ellVal p * Jbar ∧
    widthC p P r N Phat h s ≤ 2 * Real.exp 2 * (p.H : ℝ) * NthrVal p * Jbar := by
  letI : Nonempty S := p.nonemptyS
  letI : Nonempty A := p.nonemptyA
  dsimp only
  let N := visitCount τ
  let Phat := empKernel τ
  let πbar := piBar p.H (ellVal p) N Phat r
  let g := postReward p τ
  have hNthr_pos : 0 < NthrVal p := NthrVal_pos p
  have hell : 0 < ellVal p := by linarith [ellVal_gt_one p]
  have hJeq := JpolicyAux_eq_sum_occCond P g πbar hh s
  -- Pointwise bounds relating 𝒢, ℬ, and g = 1 / (N + Nthr).
  have hgood_inv : ∀ s' a', NthrVal p ≤ (N s' a' : ℝ) → 1 / (N s' a' : ℝ) ≤ 2 * g s' a' := by
    intro s' a' hge
    unfold g postReward tildeR
    have hNpos : 0 < (N s' a' : ℝ) := lt_of_lt_of_le hNthr_pos hge
    have hden : 0 < (N s' a' : ℝ) + NthrVal p := by linarith
    have h2 : 2 * (1 / ((N s' a' : ℝ) + NthrVal p)) = 2 / ((N s' a' : ℝ) + NthrVal p) := by ring
    rw [h2, div_le_div_iff₀ hNpos hden]
    linarith
  have hbad_one : ∀ s' a', ¬ (NthrVal p ≤ (N s' a' : ℝ)) → 1 ≤ 2 * NthrVal p * g s' a' := by
    intro s' a' hlt
    push_neg at hlt
    unfold g postReward tildeR
    have hden : 0 < (N s' a' : ℝ) + NthrVal p := by
      linarith [Nat.cast_nonneg (α := ℝ) (N s' a')]
    have h2 : 2 * NthrVal p * (1 / ((N s' a' : ℝ) + NthrVal p)) =
        2 * NthrVal p / ((N s' a' : ℝ) + NthrVal p) := by ring
    rw [h2, le_div_iff₀ hden]
    linarith
  -- Bound on ∑_{t, 𝒢} d / N <= 2 * Jbar.
  have hsum_inv : ∑ t ∈ Finset.Ico h (p.H - 1), ∑ s' : S, ∑ a' : A,
      (if NthrVal p ≤ (N s' a' : ℝ) then occCond P πbar h t s s' a' / (N s' a' : ℝ) else 0) ≤
      2 * JpolicyAux P p.H g πbar h s := by
    rw [hJeq, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a' _ => ?_
    by_cases hge : NthrVal p ≤ (N s' a' : ℝ)
    · rw [if_pos hge, div_eq_mul_one_div]
      have h1 := mul_le_mul_of_nonneg_left (hgood_inv s' a' hge) (occCond_nonneg P πbar h t s s' a')
      linarith
    · rw [if_neg hge]
      have hg0 : 0 ≤ g s' a' := tildeR_nonneg hNthr_pos N s' a'
      exact mul_nonneg (by norm_num) (mul_nonneg (occCond_nonneg P πbar h t s s' a') hg0)
  -- Bound on ∑_{t, ℬ} d <= 2 * Nthr * Jbar.
  have hsum_bad : ∑ t ∈ Finset.Ico h (p.H - 1), ∑ s' : S, ∑ a' : A,
      (if ¬ (NthrVal p ≤ (N s' a' : ℝ)) then occCond P πbar h t s s' a' else 0) ≤
      2 * NthrVal p * JpolicyAux P p.H g πbar h s := by
    rw [hJeq, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a' _ => ?_
    by_cases hge : NthrVal p ≤ (N s' a' : ℝ)
    · rw [if_neg (not_not.mpr hge)]
      have hg0 : 0 ≤ g s' a' := tildeR_nonneg hNthr_pos N s' a'
      exact mul_nonneg (by positivity) (mul_nonneg (occCond_nonneg P πbar h t s s' a') hg0)
    · rw [if_pos hge]
      have h1 := mul_le_mul_of_nonneg_left (hbad_one s' a' hge) (occCond_nonneg P πbar h t s s' a')
      linarith
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: widthA^2 <= 16 e^4 H^2 ℓ Jbar via Cauchy-Schwarz + Lemma 10.
    let I := Finset.Ico h (p.H - 1) ×ˢ ((Finset.univ : Finset S) ×ˢ (Finset.univ : Finset A))
    let u : ℕ × S × A → ℝ := fun idx =>
      if NthrVal p ≤ (N idx.2.1 idx.2.2 : ℝ) then
        Real.sqrt (occCond P πbar h idx.1 s idx.2.1 idx.2.2 *
          kernelVar P (Vstar P r (idx.1 + 1)) idx.2.1 idx.2.2)
      else 0
    let v : ℕ × S × A → ℝ := fun idx =>
      if NthrVal p ≤ (N idx.2.1 idx.2.2 : ℝ) then
        Real.sqrt (occCond P πbar h idx.1 s idx.2.1 idx.2.2 / (N idx.2.1 idx.2.2 : ℝ))
      else 0
    have hA_eq : widthA p P r N Phat h s =
        (2 * Real.exp 2 * Real.sqrt (2 * ellVal p)) * ∑ idx ∈ I, u idx * v idx := by
      unfold widthA I
      rw [Finset.sum_product, Finset.mul_sum]
      have hinner : ∀ t ∈ Finset.Ico h (p.H - 1),
          (2 * Real.exp 2 * Real.sqrt (2 * ellVal p)) *
            ∑ p' ∈ (Finset.univ : Finset S) ×ˢ (Finset.univ : Finset A), u (t, p') * v (t, p') =
          2 * Real.exp 2 * ∑ s' : S, ∑ a' : A,
            if NthrVal p ≤ (N s' a' : ℝ) then
              occCond P πbar h t s s' a' *
                Real.sqrt (2 * kernelVar P (Vstar P r (t + 1)) s' a' * ellVal p / (N s' a' : ℝ))
            else 0 := by
        intro t _
        rw [Finset.sum_product]
        have hrew : (2 * Real.exp 2 * Real.sqrt (2 * ellVal p)) *
            ∑ s' : S, ∑ a' : A, u (t, s', a') * v (t, s', a') =
            2 * Real.exp 2 * ∑ s' : S, ∑ a' : A,
              Real.sqrt (2 * ellVal p) * (u (t, s', a') * v (t, s', a')) := by
          rw [mul_assoc, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun s' _ => by rw [Finset.mul_sum]
        rw [hrew]
        congr 1
        refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun a' _ => ?_
        unfold u v
        by_cases hge : NthrVal p ≤ (N s' a' : ℝ)
        · simp only [hge, ↓reduceIte]
          have hd0 : 0 ≤ occCond P πbar h t s s' a' := occCond_nonneg P πbar h t s s' a'
          have hv0 : 0 ≤ kernelVar P (Vstar P r (t + 1)) s' a' := kernelVar_nonneg _ _ _ _
          have hN0 : 0 ≤ (N s' a' : ℝ) := Nat.cast_nonneg _
          rw [← Real.sqrt_mul (mul_nonneg hd0 hv0), ← Real.sqrt_mul (by positivity)]
          have hsqd : occCond P πbar h t s s' a' =
              Real.sqrt ((occCond P πbar h t s s' a') ^ 2) := (Real.sqrt_sq hd0).symm
          conv_rhs => rw [hsqd, ← Real.sqrt_mul (sq_nonneg _)]
          congr 1; ring
        · simp [hge]
      symm
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl hinner
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq I u v
    have hu2_le : ∑ idx ∈ I, (u idx) ^ 2 ≤ (p.H : ℝ) ^ 2 := by
      unfold I u
      rw [Finset.sum_product]
      calc ∑ t ∈ Finset.Ico h (p.H - 1),
            ∑ p' ∈ (Finset.univ : Finset S) ×ˢ (Finset.univ : Finset A),
              (if NthrVal p ≤ (N p'.1 p'.2 : ℝ) then
                Real.sqrt (occCond P πbar h t s p'.1 p'.2 * kernelVar P (Vstar P r (t + 1)) p'.1 p'.2)
              else 0) ^ 2
          ≤ ∑ t ∈ Finset.Ico h (p.H - 1), ∑ s' : S, ∑ a' : A,
              occCond P πbar h t s s' a' * kernelVar P (Vstar P r (t + 1)) s' a' := by
            refine Finset.sum_le_sum fun t _ => ?_
            rw [Finset.sum_product]
            refine Finset.sum_le_sum fun s' _ => Finset.sum_le_sum fun a' _ => ?_
            have hnn := mul_nonneg (occCond_nonneg P πbar h t s s' a')
              (kernelVar_nonneg P (Vstar P r (t + 1)) s' a')
            split_ifs
            · rw [Real.sq_sqrt hnn]
            · simpa using hnn
        _ ≤ (p.H : ℝ) ^ 2 := lemma10_cumulative_variance (by have := p.H_pos; omega) P r πbar hh s
    have hv2_le : ∑ idx ∈ I, (v idx) ^ 2 ≤ 2 * JpolicyAux P p.H g πbar h s := by
      have heq : ∑ idx ∈ I, (v idx) ^ 2 = ∑ t ∈ Finset.Ico h (p.H - 1), ∑ s' : S, ∑ a' : A,
          (if NthrVal p ≤ (N s' a' : ℝ) then occCond P πbar h t s s' a' / (N s' a' : ℝ) else 0) := by
        unfold I v
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun a' _ => ?_
        split_ifs
        · exact Real.sq_sqrt (div_nonneg (occCond_nonneg P πbar h t s s' a') (Nat.cast_nonneg _))
        · norm_num
      rw [heq]
      exact hsum_inv
    have hcoef_sq : (2 * Real.exp 2 * Real.sqrt (2 * ellVal p)) ^ 2 = 8 * Real.exp 4 * ellVal p := by
      have he4 : (Real.exp 2) ^ 2 = Real.exp 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [mul_pow, mul_pow, he4, Real.sq_sqrt (by positivity)]
      ring
    have hu2_nn : 0 ≤ ∑ idx ∈ I, (u idx) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hv2_nn : 0 ≤ ∑ idx ∈ I, (v idx) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hprod_le : (∑ idx ∈ I, (u idx) ^ 2) * (∑ idx ∈ I, (v idx) ^ 2) ≤
        (p.H : ℝ) ^ 2 * (2 * JpolicyAux P p.H g πbar h s) :=
      mul_le_mul hu2_le hv2_le hv2_nn (sq_nonneg _)
    rw [hA_eq, mul_pow, hcoef_sq]
    have hmul := mul_le_mul_of_nonneg_left (hcs.trans hprod_le) (by positivity : 0 ≤ 8 * Real.exp 4 * ellVal p)
    linarith
  · -- Part 2: widthB <= 80 e^2 H^2 S ℓ Jbar.
    unfold widthB
    have hmul := mul_le_mul_of_nonneg_left hsum_inv
      (by positivity : 0 ≤ 40 * Real.exp 2 * (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * ellVal p)
    linarith
  · -- Part 3: widthC <= 2 e^2 H Nthr Jbar.
    unfold widthC
    have hmul := mul_le_mul_of_nonneg_left hsum_bad
      (by positivity : 0 ≤ Real.exp 2 * (p.H : ℝ))
    linarith

-- Proposition 2 (Gap-Dependent Planning Reduction): V_h^*(s) - V_h^{πhat}(s) <= M * J_h^*(s).
theorem proposition2_gap_induction {S A : Type} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A]
    (p : ValidParams S A) (P : Kernel S A) (r : Reward S A p.H)
    (hgap : letI : Nonempty A := p.nonemptyA; HasGapBound P r p.ρ)
    {ω : Tape S A p.H (budgetK p)}
    (hE1 : EventE1 p P ω) (hE2 : EventE2 p P r ω) (hE3 : EventE3 p P r ω) :
    letI : Nonempty S := p.nonemptyS
    letI : Nonempty A := p.nonemptyA
    let τ := simTraj p.x1 (alg1Expl p) ω
    ∀ h ≤ p.H - 1, ∀ s : S,
      Vstar P r h s - Vpolicy P r (alg1Plan p τ r) h s ≤
        prop2M p * JstarAux P p.H (postReward p τ) h s := by
  letI : Nonempty S := p.nonemptyS
  letI : Nonempty A := p.nonemptyA
  dsimp only at hgap ⊢
  let τ := simTraj p.x1 (alg1Expl p) ω
  let N := visitCount τ
  let Phat := empKernel τ
  let πhat := alg1Plan p τ r
  let g := postReward p τ
  have hH := p.H_pos
  have hM0 := prop2M_nonneg p
  have hNthr_pos := NthrVal_pos p
  have h9 := lemma9_optimism_pessimism p P r hE1 hE2 hE3
  refine nat_backward_induction (p.H - 1) _ ?_ ?_
  · intro s
    have hlast_eq : Vpolicy P r πhat (p.H - 1) s = Vstar P r (p.H - 1) s := by
      have h1 := (h9 (p.H - 1) le_rfl s).2.1
      have h2 := (h9 (p.H - 1) le_rfl s).2.2.1
      have h3 := (h9 (p.H - 1) le_rfl s).2.2.2.1
      have hVu := Vunder_last_eq hH (ellVal p) N Phat r s
      have hVb := Vbar_last_eq hH (ellVal p) N Phat r s
      change Vpolicy P r (piHat p.H (ellVal p) N Phat r) (p.H - 1) s = _
      linarith
    rw [hlast_eq, sub_self, JstarAux_of_ge P g le_rfl, mul_zero]
  · intro h hlt ih s
    have hh : h < p.H := by omega
    set a := πhat ⟨h, hh⟩ s
    rcases hgap ⟨h, hh⟩ s a with hzero | hge_rho
    · -- Case 1: Δ_h(s, a) = 0.
      have hVstar_eq : Vstar P r h s = Qstar P r h s a := by
        unfold actionGap at hzero; linarith
      rw [hVstar_eq, Qstar_of_lt P r hh, Vpolicy_of_lt P r πhat hh]
      have hsub : r.val ⟨h, hh⟩ s a + kernelApply P (Vstar P r (h + 1)) s a -
          (r.val ⟨h, hh⟩ s a + kernelApply P (Vpolicy P r πhat (h + 1)) s a) =
          kernelApply P (fun s' => Vstar P r (h + 1) s' - Vpolicy P r πhat (h + 1) s') s a := by
        rw [kernelApply_sub]; ring
      rw [hsub]
      have h1 : kernelApply P (fun s' => Vstar P r (h + 1) s' - Vpolicy P r πhat (h + 1) s') s a ≤
          prop2M p * kernelApply P (JstarAux P p.H g (h + 1)) s a := by
        rw [← kernelApply_smul]
        exact kernelApply_mono P ih s a
      have hg0 : 0 ≤ g s a := tildeR_nonneg hNthr_pos N s a
      have hJopt : g s a + kernelApply P (JstarAux P p.H g (h + 1)) s a ≤ JstarAux P p.H g h s := by
        rw [JstarAux_of_lt P g hlt]
        have hle := le_maxA (QstarAux P p.H g h s) a
        rwa [QstarAux_of_lt P g hlt] at hle
      have h2 : prop2M p * kernelApply P (JstarAux P p.H g (h + 1)) s a ≤
          prop2M p * JstarAux P p.H g h s :=
        mul_le_mul_of_nonneg_left (by linarith) hM0
      exact h1.trans h2
    · -- Case 2: Δ_h(s, a) >= ρ.
      have hsub_ge : p.ρ ≤ Vstar P r h s - Vpolicy P r πhat h s := by
        rw [Vpolicy_of_lt P r πhat hh]
        have hQ := Qstar_of_lt P r hh s a
        have hnext : kernelApply P (Vpolicy P r πhat (h + 1)) s a ≤
            kernelApply P (Vstar P r (h + 1)) s a :=
          kernelApply_mono P (fun s' => Vpolicy_le_Vstar P r πhat (h + 1) (by omega) s') s a
        unfold actionGap at hge_rho
        linarith
      have hsub_le_W : Vstar P r h s - Vpolicy P r πhat h s ≤
          Wfunc p.H (ellVal p) N Phat r h s := by
        have h9h := h9 h (le_of_lt hlt) s
        unfold Wfunc
        change Vstar P r h s - Vpolicy P r (piHat p.H (ellVal p) N Phat r) h s ≤ _
        linarith
      have hW_le := lemma11_width_bound p P r hE1 hE2 hE3 (le_of_lt hlt) s
      set A := widthA p P r N Phat h s
      set B := widthB p P r N Phat h s
      set C := widthC p P r N Phat h s
      have hsplit := add_le_four_sq_div_add_two p.hρ_pos
        (widthA_nonneg p P r N Phat h s)
        (by linarith : p.ρ ≤ A + (B + C))
      have hterms := width_terms_le_Jpolicy p P r τ (le_of_lt hlt) s
      set Jbar := JpolicyAux P p.H g (piBar p.H (ellVal p) N Phat r) h s
      have hA_term : 4 * A ^ 2 / p.ρ ≤
          (64 * Real.exp 4 * (p.H : ℝ) ^ 2 * ellVal p / p.ρ) * Jbar := by
        have hmul := mul_le_mul_of_nonneg_left hterms.1
          (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) p.hρ_pos.le)
        have hl : 4 / p.ρ * A ^ 2 = 4 * A ^ 2 / p.ρ := by ring
        have hr : 4 / p.ρ * (16 * Real.exp 4 * (p.H : ℝ) ^ 2 * ellVal p * Jbar) =
            (64 * Real.exp 4 * (p.H : ℝ) ^ 2 * ellVal p / p.ρ) * Jbar := by ring
        linarith
      have hJbar_le : Jbar ≤ JstarAux P p.H g h s :=
        JpolicyAux_le_JstarAux P p.H g (piBar p.H (ellVal p) N Phat r) h (le_of_lt hlt) s
      have hcomb : 4 * A ^ 2 / p.ρ + 2 * (B + C) ≤ prop2M p * Jbar := by
        unfold prop2M
        linarith [hterms.2.1, hterms.2.2]
      have hfinal := mul_le_mul_of_nonneg_left hJbar_le hM0
      linarith

-- Section 21: Numerical Bounds on Real.exp 1 and Logarithmic Comparisons

lemma exp_one_gt_2718 : (2.718 : ℝ) < Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num) 7
  have hsum : (2.718 : ℝ) < ∑ m ∈ Finset.range 7, (1 : ℝ) ^ m / (m.factorial : ℝ) := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  linarith

lemma exp_one_lt_272 : Real.exp 1 < (2.72 : ℝ) := by
  have h := Real.exp_bound' (x := (1 : ℝ)) (n := 6) (by norm_num) (by norm_num) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 6, (1 : ℝ) ^ m / (m.factorial : ℝ) +
      (1 : ℝ) ^ 6 * ((6 : ℕ) + 1) / ((Nat.factorial 6 : ℝ) * (6 : ℕ)) < (2.72 : ℝ) := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  linarith

lemma exp_nat_eq_pow (n : ℕ) : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
  rw [← Real.exp_nat_mul, mul_one]

lemma exp_ten_lt_27000 : Real.exp 10 < (27000 : ℝ) := by
  have h10 : Real.exp 10 = (Real.exp 1) ^ 10 := by
    rw [← exp_nat_eq_pow 10]; norm_num
  rw [h10]
  have hpow : (Real.exp 1) ^ 10 < (2.72 : ℝ) ^ 10 :=
    pow_lt_pow_left₀ exp_one_lt_272 (Real.exp_pos 1).le (by norm_num)
  have hnum : (2.72 : ℝ) ^ 10 < (27000 : ℝ) := by norm_num
  linarith

lemma Lambda_gt_eleven {S A : Type} [Fintype S] [Fintype A] (p : ValidParams S A) :
    (11 : ℝ) < Lambda p := by
  have hS : (5 : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast p.hS
  have hA : (2 : ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast p.hA
  have hH : (3 : ℝ) ≤ (p.H : ℝ) := by exact_mod_cast p.three_le_H
  have hHS : (15 : ℝ) ≤ (p.H : ℝ) * (Fintype.card S : ℝ) := by nlinarith
  have hρ_le15 : p.ρ ≤ 1 / 15 :=
    p.hρ_le.trans (one_div_le_one_div_of_le (by norm_num) hHS)
  have hε_lt15 : p.ε < 1 / 15 := lt_of_lt_of_le p.hε_lt hρ_le15
  have hδ_le4 : p.δ ≤ 1 / 4 := p.hδ_le
  have hρ_pos := p.hρ_pos
  have hε_pos := p.hε_pos
  have hδ_pos := p.hδ_pos
  have hden_pos : 0 < p.ρ * p.ε * p.δ := by positivity
  have hden_lt : p.ρ * p.ε * p.δ < 1 / 900 := by
    have h1 : p.ρ * p.ε < 1 / 225 := by nlinarith
    nlinarith
  have hSAH : (30 : ℝ) ≤ (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (p.H : ℝ) := by
    have hSA : (10 : ℝ) ≤ (Fintype.card S : ℝ) * (Fintype.card A : ℝ) := by nlinarith
    nlinarith
  have hX_gt : Real.exp 11 <
      Real.exp 1 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (p.H : ℝ) /
        (p.ρ * p.ε * p.δ) := by
    rw [lt_div_iff₀ hden_pos]
    have h11 : Real.exp 11 = Real.exp 10 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    rw [h11]
    have he10 := exp_ten_lt_27000
    have he1 := Real.exp_pos 1
    have hl : Real.exp 10 * Real.exp 1 * (p.ρ * p.ε * p.δ) < 27000 * Real.exp 1 * (1 / 900) := by
      have h1 : Real.exp 10 * Real.exp 1 < 27000 * Real.exp 1 := by nlinarith
      have h2 : Real.exp 10 * Real.exp 1 * (p.ρ * p.ε * p.δ) <
          (27000 * Real.exp 1) * (p.ρ * p.ε * p.δ) := mul_lt_mul_of_pos_right h1 hden_pos
      have h3 : (27000 * Real.exp 1) * (p.ρ * p.ε * p.δ) <
          (27000 * Real.exp 1) * (1 / 900) := mul_lt_mul_of_pos_left hden_lt (by positivity)
      linarith
    have hr : 27000 * Real.exp 1 * (1 / 900) ≤
        Real.exp 1 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (p.H : ℝ) := by
      have hrew : Real.exp 1 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (p.H : ℝ) =
          Real.exp 1 * ((Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (p.H : ℝ)) := by ring
      rw [hrew]
      nlinarith
    linarith
  unfold Lambda
  calc (11 : ℝ) = Real.log (Real.exp 11) := (Real.log_exp 11).symm
    _ < _ := Real.log_lt_log (Real.exp_pos 11) hX_gt

lemma log_le_div_four_of_ge_eleven {t : ℝ} (ht : 11 ≤ t) :
    Real.log t ≤ t / 4 := by
  have hlog11 : Real.log 11 < 11 / 4 := by
    have hpow : (11 : ℝ) ^ 4 < Real.exp 11 := by
      have h11 : Real.exp 11 = (Real.exp 1) ^ 11 := by
        rw [← exp_nat_eq_pow 11]; norm_num
      rw [h11]
      have h1 : (2.718 : ℝ) ^ 11 < (Real.exp 1) ^ 11 :=
        pow_lt_pow_left₀ exp_one_gt_2718 (by norm_num) (by norm_num)
      have h2 : (11 : ℝ) ^ 4 < (2.718 : ℝ) ^ 11 := by norm_num
      linarith
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_exp] at hlog
    norm_num at hlog
    linarith
  have ht_pos : 0 < t := by linarith
  have hdiv_pos : 0 < t / 11 := by positivity
  have hsplit : Real.log t = Real.log 11 + Real.log (t / 11) := by
    have heq : t = 11 * (t / 11) := by ring
    conv_lhs => rw [heq]
    exact Real.log_mul (by norm_num) hdiv_pos.ne'
  have hsub := Real.log_le_sub_one_of_pos hdiv_pos
  linarith

lemma log_16_C_add_one_lt_17 : Real.log (16 * (constC + 1)) < (17 : ℝ) := by
  have h17 : Real.exp 17 = (Real.exp 1) ^ 17 := by rw [← exp_nat_eq_pow 17]; norm_num
  have hlt : 16 * (constC + 1) < Real.exp 17 := by
    rw [h17]
    unfold constC
    have h1 : (2.718 : ℝ) ^ 17 < (Real.exp 1) ^ 17 :=
      pow_lt_pow_left₀ exp_one_gt_2718 (by norm_num) (by norm_num)
    have h2 : 16 * ((1000000 : ℝ) + 1) < (2.718 : ℝ) ^ 17 := by norm_num
    linarith
  have hpos : 0 < 16 * (constC + 1) := by unfold constC; norm_num
  calc Real.log (16 * (constC + 1)) < Real.log (Real.exp 17) := Real.log_lt_log hpos hlt
    _ = 17 := Real.log_exp 17

lemma one_add_log_C_add_two_lt_15 : 1 + Real.log (constC + 2) < (15 : ℝ) := by
  have h14 : Real.exp 14 = (Real.exp 1) ^ 14 := by rw [← exp_nat_eq_pow 14]; norm_num
  have hlt : constC + 2 < Real.exp 14 := by
    rw [h14]
    unfold constC
    have h1 : (2.718 : ℝ) ^ 14 < (Real.exp 1) ^ 14 :=
      pow_lt_pow_left₀ exp_one_gt_2718 (by norm_num) (by norm_num)
    have h2 : (1000000 : ℝ) + 2 < (2.718 : ℝ) ^ 14 := by norm_num
    linarith
  have hpos : 0 < constC + 2 := by unfold constC; norm_num
  have hlog : Real.log (constC + 2) < 14 := by
    calc Real.log (constC + 2) < Real.log (Real.exp 14) := Real.log_lt_log hpos hlt
      _ = 14 := Real.log_exp 14
  linarith

lemma const_bound_22000 :
    2 * Real.exp 1 * (64 * Real.exp 4 + 160 * Real.exp 2 / 3) ≤ (22000 : ℝ) := by
  have he1 := exp_one_lt_272
  have he1_pos := Real.exp_pos 1
  have he2 : Real.exp 2 < (2.72 : ℝ) ^ 2 := by
    have h : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← exp_nat_eq_pow 2]; norm_num
    rw [h]
    exact pow_lt_pow_left₀ he1 he1_pos.le (by norm_num)
  have he4 : Real.exp 4 < (2.72 : ℝ) ^ 4 := by
    have h : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← exp_nat_eq_pow 4]; norm_num
    rw [h]
    exact pow_lt_pow_left₀ he1 he1_pos.le (by norm_num)
  have hinner_pos : 0 < 64 * Real.exp 4 + 160 * Real.exp 2 / 3 := by positivity
  have hinner_lt : 64 * Real.exp 4 + 160 * Real.exp 2 / 3 <
      64 * (2.72 : ℝ) ^ 4 + 160 * (2.72 : ℝ) ^ 2 / 3 := by linarith
  have hprod : 2 * Real.exp 1 * (64 * Real.exp 4 + 160 * Real.exp 2 / 3) <
      2 * (2.72 : ℝ) * (64 * (2.72 : ℝ) ^ 4 + 160 * (2.72 : ℝ) ^ 2 / 3) := by
    nlinarith
  have hnum : 2 * (2.72 : ℝ) * (64 * (2.72 : ℝ) ^ 4 + 160 * (2.72 : ℝ) ^ 2 / 3) ≤ 22000 := by
    norm_num
  linarith

lemma const_bound_5200 : 256 * Real.exp 3 ≤ (5200 : ℝ) := by
  have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← exp_nat_eq_pow 3]; norm_num
  rw [h3]
  have hpow : (Real.exp 1) ^ 3 < (2.72 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ exp_one_lt_272 (Real.exp_pos 1).le (by norm_num)
  have hnum : 256 * (2.72 : ℝ) ^ 3 ≤ 5200 := by norm_num
  linarith

-- Linear bounds for ℓ and 1 + log(K + 1) in terms of Λ.
lemma ellVal_and_logK_bounds {S A : Type} [Fintype S] [Fintype A] (p : ValidParams S A) :
    ellVal p < 7 * Lambda p ∧ 1 + Real.log ((budgetK p : ℝ) + 1) < 5 * Lambda p := by
  have hS : (5 : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast p.hS
  have hA : (2 : ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast p.hA
  have hH : (3 : ℝ) ≤ (p.H : ℝ) := by exact_mod_cast p.three_le_H
  have hρ_pos := p.hρ_pos
  have hε_pos := p.hε_pos
  have hδ_pos := p.hδ_pos
  have hHS : (15 : ℝ) ≤ (p.H : ℝ) * (Fintype.card S : ℝ) := by nlinarith
  have hρ1 : p.ρ ≤ 1 := p.hρ_le.trans (div_le_one_of_le₀ (by linarith) (by positivity))
  have hε1 : p.ε ≤ 1 := (lt_of_lt_of_le p.hε_lt hρ1).le
  have hδ1 : p.δ ≤ 1 := by linarith [p.hδ_le]
  have hLam11 : (11 : ℝ) < Lambda p := Lambda_gt_eleven p
  have hLam_pos : 0 < Lambda p := by linarith
  set X : ℝ := Real.exp 1 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (p.H : ℝ) /
    (p.ρ * p.ε * p.δ)
  have hX_pos : 0 < X := by positivity
  have hLam_eq : Lambda p = Real.log X := rfl
  set M0 : ℝ := ((p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) /
    (p.ρ * p.ε)) * (Lambda p) ^ 3
  have hM0_gt1 : 1 < M0 := by
    unfold M0
    have hnum : (90 : ℝ) ≤ (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) := by
      have h1 : (9 : ℝ) ≤ (p.H : ℝ) ^ 2 := by nlinarith
      have h2 : (45 : ℝ) ≤ (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) := by nlinarith
      nlinarith
    have hden_le : p.ρ * p.ε ≤ 1 := by nlinarith
    have hfrac : (1 : ℝ) ≤ (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) /
        (p.ρ * p.ε) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hL3 : (1 : ℝ) < (Lambda p) ^ 3 := by
      have h2 : (1 : ℝ) < (Lambda p) ^ 2 := by nlinarith
      nlinarith
    nlinarith
  have hK_lt : (budgetK p : ℝ) < (constC + 1) * M0 := by
    have hK_def : (budgetK p : ℝ) = (Nat.ceil (constC * M0) : ℝ) := by
      unfold budgetK constB M0; rw [mul_assoc]
    rw [hK_def]
    have hC_pos : (0 : ℝ) < constC := by unfold constC; norm_num
    have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ constC * M0)
    linarith
  have hK1_lt : (budgetK p : ℝ) + 1 < (constC + 2) * M0 := by linarith
  have he_gt1 : 1 < Real.exp 1 := by linarith [exp_one_gt_2718]
  have hbase_X2 : (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / (p.ρ * p.ε) ≤
      X ^ 2 := by
    have hX2 : X ^ 2 = ((p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / (p.ρ * p.ε)) *
        ((Real.exp 1) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) /
          (p.ρ * p.ε * p.δ ^ 2)) := by
      dsimp only [X]; ring
    rw [hX2]
    have hden_le : p.ρ * p.ε * p.δ ^ 2 ≤ 1 :=
      mul_le_one₀ (mul_le_one₀ hρ1 hε_pos.le hε1) (sq_nonneg p.δ) (pow_le_one₀ hδ_pos.le hδ1)
    have hnum_ge : (1 : ℝ) ≤ (Real.exp 1) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ he_gt1.le) (by linarith)) (by linarith)
    have hfac : 1 ≤ (Real.exp 1) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) /
        (p.ρ * p.ε * p.δ ^ 2) := (one_le_div (by positivity)).mpr (hden_le.trans hnum_ge)
    have hnn : 0 ≤ (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / (p.ρ * p.ε) := by
      positivity
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hfac hnn
  have hbase_X4 : (Fintype.card S : ℝ) ^ 3 * (Fintype.card A : ℝ) ^ 2 * (p.H : ℝ) ^ 4 /
      (p.ρ * p.ε * p.δ) ≤ X ^ 4 := by
    have hX4 : X ^ 4 = ((Fintype.card S : ℝ) ^ 3 * (Fintype.card A : ℝ) ^ 2 * (p.H : ℝ) ^ 4 /
          (p.ρ * p.ε * p.δ)) *
        ((Real.exp 1) ^ 4 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) ^ 2 /
          (p.ρ ^ 3 * p.ε ^ 3 * p.δ ^ 3)) := by
      dsimp only [X]; ring
    rw [hX4]
    have hden_le : p.ρ ^ 3 * p.ε ^ 3 * p.δ ^ 3 ≤ 1 :=
      mul_le_one₀
        (mul_le_one₀ (pow_le_one₀ hρ_pos.le hρ1) (pow_nonneg hε_pos.le 3) (pow_le_one₀ hε_pos.le hε1))
        (pow_nonneg hδ_pos.le 3) (pow_le_one₀ hδ_pos.le hδ1)
    have hnum_ge : (1 : ℝ) ≤ (Real.exp 1) ^ 4 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) ^ 2 :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ he_gt1.le) (by linarith))
        (one_le_pow₀ (by linarith))
    have hfac : 1 ≤ (Real.exp 1) ^ 4 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) ^ 2 /
        (p.ρ ^ 3 * p.ε ^ 3 * p.δ ^ 3) := (one_le_div (by positivity)).mpr (hden_le.trans hnum_ge)
    have hnn : 0 ≤ (Fintype.card S : ℝ) ^ 3 * (Fintype.card A : ℝ) ^ 2 * (p.H : ℝ) ^ 4 /
        (p.ρ * p.ε * p.δ) := by positivity
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hfac hnn
  have hlogLam : Real.log (Lambda p) ≤ Lambda p / 4 := log_le_div_four_of_ge_eleven hLam11.le
  constructor
  · -- Part 1: ellVal p < 7 * Lambda p
    have hK_pos : (0 : ℝ) < (budgetK p : ℝ) := by exact_mod_cast budgetK_pos p
    have harg_pos : 0 < 16 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) * (p.H : ℝ) ^ 2 *
        (budgetK p : ℝ) / p.δ := by positivity
    have hC1_pos : (0 : ℝ) < 16 * (constC + 1) := by unfold constC; norm_num
    have harg_le : 16 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) * (p.H : ℝ) ^ 2 *
        (budgetK p : ℝ) / p.δ ≤ 16 * (constC + 1) * X ^ 4 * (Lambda p) ^ 3 := by
      have hstep1 : 16 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) * (p.H : ℝ) ^ 2 *
          (budgetK p : ℝ) / p.δ ≤
          16 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) * (p.H : ℝ) ^ 2 *
            ((constC + 1) * M0) / p.δ := by
        have hmul := mul_le_mul_of_nonneg_left hK_lt.le
          (by positivity : 0 ≤ 16 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) * (p.H : ℝ) ^ 2)
        exact div_le_div_of_nonneg_right hmul hδ_pos.le
      have hrew : 16 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) * (p.H : ℝ) ^ 2 *
          ((constC + 1) * M0) / p.δ =
          (16 * (constC + 1) * (Lambda p) ^ 3) *
            ((Fintype.card S : ℝ) ^ 3 * (Fintype.card A : ℝ) ^ 2 * (p.H : ℝ) ^ 4 /
              (p.ρ * p.ε * p.δ)) := by
        unfold M0; ring
      rw [hrew] at hstep1
      have hstep2 := mul_le_mul_of_nonneg_left hbase_X4
        (by positivity : 0 ≤ 16 * (constC + 1) * (Lambda p) ^ 3)
      linarith
    have hlog_le : ellVal p ≤ Real.log (16 * (constC + 1) * X ^ 4 * (Lambda p) ^ 3) :=
      Real.log_le_log harg_pos harg_le
    have hlog_exp : Real.log (16 * (constC + 1) * X ^ 4 * (Lambda p) ^ 3) =
        Real.log (16 * (constC + 1)) + 4 * Lambda p + 3 * Real.log (Lambda p) := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, hLam_eq]
      norm_num
    have h17 := log_16_C_add_one_lt_17
    linarith
  · -- Part 2: 1 + log(K + 1) < 5 * Lambda p
    have hK1_pos : (0 : ℝ) < (budgetK p : ℝ) + 1 := by positivity
    have hC2_pos : (0 : ℝ) < constC + 2 := by unfold constC; norm_num
    have harg_le : (budgetK p : ℝ) + 1 ≤ (constC + 2) * X ^ 2 * (Lambda p) ^ 3 := by
      have hstep2 : (constC + 2) * M0 ≤ (constC + 2) * X ^ 2 * (Lambda p) ^ 3 := by
        unfold M0
        have hmul := mul_le_mul_of_nonneg_left hbase_X2
          (by positivity : 0 ≤ (constC + 2) * (Lambda p) ^ 3)
        linarith
      linarith
    have hlog_le : Real.log ((budgetK p : ℝ) + 1) ≤
        Real.log ((constC + 2) * X ^ 2 * (Lambda p) ^ 3) :=
      Real.log_le_log hK1_pos harg_le
    have hlog_exp : Real.log ((constC + 2) * X ^ 2 * (Lambda p) ^ 3) =
        Real.log (constC + 2) + 2 * Lambda p + 3 * Real.log (Lambda p) := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, hLam_eq]
      norm_num
    have h15 := one_add_log_C_add_two_lt_15
    linarith

-- Section 22: Main Suboptimality Bound on GoodEvent and Theorem 1

lemma prop2M_le_simplified {S A : Type} [Fintype S] [Fintype A] (p : ValidParams S A) :
    prop2M p ≤
      ((p.H : ℝ) ^ 2 / p.ρ) *
        ((64 * Real.exp 4 + 160 * Real.exp 2 / 3) * ellVal p +
          128 * Real.exp 2 * ellVal p * (1 + Real.log ((budgetK p : ℝ) + 1))) := by
  have hH3 : (3 : ℝ) ≤ (p.H : ℝ) := by exact_mod_cast p.three_le_H
  have hH_pos : (0 : ℝ) < (p.H : ℝ) := by exact_mod_cast p.H_pos
  have hS_pos : (0 : ℝ) < (Fintype.card S : ℝ) := by
    have := p.hS; exact_mod_cast (by omega : 0 < Fintype.card S)
  have hρ_pos := p.hρ_pos
  have hell_pos : 0 < ellVal p := by linarith [ellVal_gt_one p]
  have hlogK_pos : 0 < 1 + Real.log ((budgetK p : ℝ) + 1) := by linarith [log_K_add_one_pos p]
  have hρHS : p.ρ * ((p.H : ℝ) * (Fintype.card S : ℝ)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp p.hρ_le
  have hH2S : (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) ≤ (p.H : ℝ) ^ 2 / (3 * p.ρ) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : 3 * p.ρ * (Fintype.card S : ℝ) ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (p.H : ℝ)]
  have hHNthr : (p.H : ℝ) * NthrVal p ≤
      32 * (p.H : ℝ) ^ 2 * ellVal p * (1 + Real.log ((budgetK p : ℝ) + 1)) / p.ρ := by
    unfold NthrVal
    rw [le_div_iff₀ hρ_pos]
    have hrew : (p.H : ℝ) * (32 * (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * ellVal p *
        (1 + Real.log ((budgetK p : ℝ) + 1))) * p.ρ =
        (p.ρ * ((p.H : ℝ) * (Fintype.card S : ℝ))) *
          (32 * (p.H : ℝ) ^ 2 * ellVal p * (1 + Real.log ((budgetK p : ℝ) + 1))) := by ring
    rw [hrew]
    have hnn : 0 ≤ 32 * (p.H : ℝ) ^ 2 * ellVal p * (1 + Real.log ((budgetK p : ℝ) + 1)) := by
      positivity
    nlinarith
  unfold prop2M
  have hterm2 : 160 * Real.exp 2 * (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * ellVal p ≤
      (p.H : ℝ) ^ 2 / p.ρ * ((160 * Real.exp 2 / 3) * ellVal p) := by
    have hmul := mul_le_mul_of_nonneg_left hH2S
      (by positivity : 0 ≤ 160 * Real.exp 2 * ellVal p)
    have hl : 160 * Real.exp 2 * ellVal p * ((p.H : ℝ) ^ 2 * (Fintype.card S : ℝ)) =
        160 * Real.exp 2 * (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * ellVal p := by ring
    have hr : 160 * Real.exp 2 * ellVal p * ((p.H : ℝ) ^ 2 / (3 * p.ρ)) =
        (p.H : ℝ) ^ 2 / p.ρ * ((160 * Real.exp 2 / 3) * ellVal p) := by ring
    linarith
  have hterm3 : 4 * Real.exp 2 * (p.H : ℝ) * NthrVal p ≤
      (p.H : ℝ) ^ 2 / p.ρ * (128 * Real.exp 2 * ellVal p * (1 + Real.log ((budgetK p : ℝ) + 1))) := by
    have hmul := mul_le_mul_of_nonneg_left hHNthr (by positivity : 0 ≤ 4 * Real.exp 2)
    have hl : 4 * Real.exp 2 * ((p.H : ℝ) * NthrVal p) =
        4 * Real.exp 2 * (p.H : ℝ) * NthrVal p := by ring
    have hr : 4 * Real.exp 2 *
        (32 * (p.H : ℝ) ^ 2 * ellVal p * (1 + Real.log ((budgetK p : ℝ) + 1)) / p.ρ) =
        (p.H : ℝ) ^ 2 / p.ρ * (128 * Real.exp 2 * ellVal p * (1 + Real.log ((budgetK p : ℝ) + 1))) := by
      ring
    linarith
  have hterm1 : 64 * Real.exp 4 * (p.H : ℝ) ^ 2 * ellVal p / p.ρ =
      (p.H : ℝ) ^ 2 / p.ρ * (64 * Real.exp 4 * ellVal p) := by ring
  linarith

theorem suboptimality_le_eps_on_goodEvent {S A : Type} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A]
    (p : ValidParams S A) (P : Kernel S A) (r : Reward S A p.H)
    (hgap : letI : Nonempty A := p.nonemptyA; HasGapBound P r p.ρ)
    {ω : Tape S A p.H (budgetK p)}
    (hGood : GoodEvent p P r ω) :
    letI : Nonempty A := p.nonemptyA
    Vstar P r 0 p.x1 - Vpolicy P r (alg1Plan p (simTraj p.x1 (alg1Expl p) ω) r) 0 p.x1 ≤ p.ε := by
  letI : Nonempty S := p.nonemptyS
  letI : Nonempty A := p.nonemptyA
  rcases hGood with ⟨hE1, hE2, hE3, hE4⟩
  let τ := simTraj p.x1 (alg1Expl p) ω
  have hP1 := proposition1_phase1_coverage p P hE1 hE4
  have hP2 := proposition2_gap_induction p P r hgap hE1 hE2 hE3 0 (Nat.zero_le _) p.x1
  have hcomb1 : Vstar P r 0 p.x1 - Vpolicy P r (alg1Plan p τ r) 0 p.x1 ≤
      prop2M p * (2 * Real.exp 1 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
        (1 + Real.log ((budgetK p : ℝ) + 1)) / (budgetK p : ℝ)) := by
    have h1 := hP2.trans (mul_le_mul_of_nonneg_left hP1 (prop2M_nonneg p))
    have hcomm : Real.log ((budgetK p : ℝ) + 1) + 1 = 1 + Real.log ((budgetK p : ℝ) + 1) := by ring
    rwa [hcomm] at h1
  have hH_pos : (0 : ℝ) < (p.H : ℝ) := by exact_mod_cast p.H_pos
  have hS_pos : (0 : ℝ) < (Fintype.card S : ℝ) := by
    have := p.hS; exact_mod_cast (by omega : 0 < Fintype.card S)
  have hA_pos : (0 : ℝ) < (Fintype.card A : ℝ) := by
    have := p.hA; exact_mod_cast (by omega : 0 < Fintype.card A)
  have hK_pos : (0 : ℝ) < (budgetK p : ℝ) := by exact_mod_cast budgetK_pos p
  have hρ_pos := p.hρ_pos
  have hε_pos := p.hε_pos
  have hell_pos : 0 < ellVal p := by linarith [ellVal_gt_one p]
  have hlogK_pos : 0 < 1 + Real.log ((budgetK p : ℝ) + 1) := by linarith [log_K_add_one_pos p]
  have hM_le := prop2M_le_simplified p
  -- Equation (†): substitute numeric constants 22000 and 5200.
  set L1 : ℝ := 1 + Real.log ((budgetK p : ℝ) + 1)
  have hdag : Vstar P r 0 p.x1 - Vpolicy P r (alg1Plan p τ r) 0 p.x1 ≤
      ((p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / (p.ρ * (budgetK p : ℝ))) *
        (22000 * ellVal p * L1 + 5200 * ellVal p * L1 ^ 2) := by
    have hfac_nn : 0 ≤ 2 * Real.exp 1 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * L1 /
        (budgetK p : ℝ) := by positivity
    have h1 := hcomb1.trans (mul_le_mul_of_nonneg_right hM_le hfac_nn)
    have hrew : ((p.H : ℝ) ^ 2 / p.ρ) *
        ((64 * Real.exp 4 + 160 * Real.exp 2 / 3) * ellVal p +
          128 * Real.exp 2 * ellVal p * L1) *
        (2 * Real.exp 1 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * L1 / (budgetK p : ℝ)) =
        ((p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / (p.ρ * (budgetK p : ℝ))) *
          ((2 * Real.exp 1 * (64 * Real.exp 4 + 160 * Real.exp 2 / 3)) * ellVal p * L1 +
            (256 * Real.exp 3) * ellVal p * L1 ^ 2) := by
      have he3 : Real.exp 1 * Real.exp 2 = Real.exp 3 := by
        rw [← Real.exp_add]; norm_num
      have hring : ((p.H : ℝ) ^ 2 / p.ρ) *
          ((64 * Real.exp 4 + 160 * Real.exp 2 / 3) * ellVal p +
            128 * Real.exp 2 * ellVal p * L1) *
          (2 * Real.exp 1 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * L1 / (budgetK p : ℝ)) =
          ((p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / (p.ρ * (budgetK p : ℝ))) *
            ((2 * Real.exp 1 * (64 * Real.exp 4 + 160 * Real.exp 2 / 3)) * ellVal p * L1 +
              (256 * (Real.exp 1 * Real.exp 2)) * ellVal p * L1 ^ 2) := by ring
      rw [hring, he3]
    rw [hrew] at h1
    have hinner : (2 * Real.exp 1 * (64 * Real.exp 4 + 160 * Real.exp 2 / 3)) * ellVal p * L1 +
        (256 * Real.exp 3) * ellVal p * L1 ^ 2 ≤
        22000 * ellVal p * L1 + 5200 * ellVal p * L1 ^ 2 := by
      have ha := mul_le_mul_of_nonneg_right const_bound_22000 (by positivity : 0 ≤ ellVal p * L1)
      have hb := mul_le_mul_of_nonneg_right const_bound_5200 (by positivity : 0 ≤ ellVal p * L1 ^ 2)
      linarith
    have houter_nn : 0 ≤ (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) /
        (p.ρ * (budgetK p : ℝ)) := by positivity
    exact h1.trans (mul_le_mul_of_nonneg_left hinner houter_nn)
  -- Substitute K >= C * (H^2 S A / (ρ ε)) * Λ^3, ℓ < 7Λ, L1 < 5Λ, Λ > 11.
  have hLam11 : (11 : ℝ) < Lambda p := Lambda_gt_eleven p
  have hLam_pos : 0 < Lambda p := by linarith
  have hlin := ellVal_and_logK_bounds p
  have hell7 : ellVal p ≤ 7 * Lambda p := hlin.1.le
  have hL15 : L1 ≤ 5 * Lambda p := hlin.2.le
  have hK_ge : constC * ((p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) /
      (p.ρ * p.ε)) * (Lambda p) ^ 3 ≤ (budgetK p : ℝ) := by
    unfold budgetK constB
    exact Nat.le_ceil _
  have hC_pos : (0 : ℝ) < constC := by unfold constC; norm_num
  have hfrac_le : (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) /
      (p.ρ * (budgetK p : ℝ)) ≤ p.ε / (constC * (Lambda p) ^ 3) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hK_ge (by positivity : 0 ≤ p.ρ * p.ε)
    have hl : p.ρ * p.ε * (constC * ((p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) /
        (p.ρ * p.ε)) * (Lambda p) ^ 3) =
        (p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
          (constC * (Lambda p) ^ 3) := by
      field_simp [hρ_pos.ne', hε_pos.ne']
    have hr : p.ρ * p.ε * (budgetK p : ℝ) = p.ε * (p.ρ * (budgetK p : ℝ)) := by ring
    linarith
  have hbrack : 22000 * ellVal p * L1 + 5200 * ellVal p * L1 ^ 2 ≤
      770000 * (Lambda p) ^ 2 + 910000 * (Lambda p) ^ 3 := by
    have h1 : ellVal p * L1 ≤ 35 * (Lambda p) ^ 2 := by
      have := mul_le_mul hell7 hL15 hlogK_pos.le (by positivity)
      linarith
    have hL12 : L1 ^ 2 ≤ 25 * (Lambda p) ^ 2 := by
      have := mul_le_mul hL15 hL15 hlogK_pos.le (by positivity)
      linarith
    have h2 : ellVal p * L1 ^ 2 ≤ 175 * (Lambda p) ^ 3 := by
      have := mul_le_mul hell7 hL12 (sq_nonneg L1) (by positivity)
      linarith
    linarith
  have hstep := hdag.trans (mul_le_mul hfrac_le hbrack (by positivity) (by positivity))
  have hfinal_num : p.ε / (constC * (Lambda p) ^ 3) *
      (770000 * (Lambda p) ^ 2 + 910000 * (Lambda p) ^ 3) ≤ (98 / 100 : ℝ) * p.ε := by
    have hrew : p.ε / (constC * (Lambda p) ^ 3) *
        (770000 * (Lambda p) ^ 2 + 910000 * (Lambda p) ^ 3) =
        p.ε * (770000 / (constC * Lambda p) + 910000 / constC) := by
      have hL0 : Lambda p ≠ 0 := hLam_pos.ne'
      have hC0 : constC ≠ 0 := hC_pos.ne'
      field_simp [hL0, hC0]
    rw [hrew]
    have hinv : 770000 / (constC * Lambda p) ≤ 770000 / (constC * 11) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left hLam11.le hC_pos.le)
    have hsum_le : 770000 / (constC * Lambda p) + 910000 / constC ≤ 98 / 100 := by
      have hconst : 770000 / (constC * 11) + 910000 / constC = 98 / 100 := by
        unfold constC; norm_num
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_le hε_pos.le
    linarith
  linarith

-- Theorem 1 (Explicit Algorithm 1 Guarantee with C = 10^6, b = 3).
theorem theorem1_algorithm1 {S A : Type} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A]
    (p : ValidParams S A) (P : Kernel S A) (r : Reward S A p.H)
    (hgap : letI : Nonempty A := p.nonemptyA; HasGapBound P r p.ρ) :
    letI : Nonempty A := p.nonemptyA
    budgetK p ≤ Nat.ceil (constC * ((p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) /
        (p.ρ * p.ε)) * (Lambda p) ^ constB) ∧
    1 - p.δ ≤ probSum (envProb p.H_pos P p.x1 (alg1Expl p) (budgetK p))
      (fun τ => Vstar P r 0 p.x1 - Vpolicy P r (alg1Plan p τ r) 0 p.x1 ≤ p.ε) ∧
    1 - p.δ ≤ probSum (envProb p.H_pos P p.x1 (alg1Expl p) (budgetK p))
      (fun τ => Vstar P r 0 p.x1 -
        (∑ e : Episode S A p.H, epProb p.H_pos P p.x1 (alg1Plan p τ r) e * epReturn r e) ≤ p.ε) := by
  letI : Nonempty A := p.nonemptyA
  have hprob : 1 - p.δ ≤ probSum (envProb p.H_pos P p.x1 (alg1Expl p) (budgetK p))
      (fun τ => Vstar P r 0 p.x1 - Vpolicy P r (alg1Plan p τ r) 0 p.x1 ≤ p.ε) := by
    rw [probSum_envProb_eq_tapeProb p.H_pos P p.x1 (alg1Expl p)]
    have hge := probSum_goodEvent_ge p P r
    have hmono := probSum_mono (tapeProb_nonneg P)
      (fun ω (hω : GoodEvent p P r ω) => suboptimality_le_eps_on_goodEvent p P r hgap hω)
    exact hge.trans hmono
  refine ⟨le_rfl, hprob, ?_⟩
  have heq : (fun τ : Fin (budgetK p) → Episode S A p.H =>
        Vstar P r 0 p.x1 - Vpolicy P r (alg1Plan p τ r) 0 p.x1 ≤ p.ε) =
      (fun τ : Fin (budgetK p) → Episode S A p.H =>
        Vstar P r 0 p.x1 -
          (∑ e : Episode S A p.H, epProb p.H_pos P p.x1 (alg1Plan p τ r) e * epReturn r e) ≤ p.ε) := by
    funext τ
    rw [Vpolicy_eq_epReturn_expectation p.H_pos P r p.x1 (alg1Plan p τ r)]
  rwa [← heq]

-- Headline Existential Resolution of FRL-588 (matching question.json verbatim).
theorem theorem1_exists_FRL588 :
    ∃ (C : ℝ) (b : ℕ)
      (K : ∀ {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A],
        ValidParams S A → ℕ)
      (expl : ∀ {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
        (p : ValidParams S A) (k : ℕ), (Fin k → Episode S A p.H) → Policy S A p.H)
      (plan : ∀ {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
        (p : ValidParams S A), (Fin (K p) → Episode S A p.H) → Reward S A p.H → Policy S A p.H),
      0 < C ∧
      ∀ {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
        (p : ValidParams S A) (P : Kernel S A) (r : Reward S A p.H),
        letI : Nonempty A := p.nonemptyA
        HasGapBound P r p.ρ →
        K p ≤ Nat.ceil (C * ((p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) /
          (p.ρ * p.ε)) * (Lambda p) ^ b) ∧
        1 - p.δ ≤ probSum (envProb p.H_pos P p.x1 (expl p) (K p))
          (fun τ => Vstar P r 0 p.x1 -
            (∑ e : Episode S A p.H, epProb p.H_pos P p.x1 (plan p τ r) e * epReturn r e) ≤ p.ε) := by
  refine ⟨constC, constB, fun p => budgetK p, fun p => alg1Expl p, fun p => alg1Plan p, ?_, ?_⟩
  · unfold constC; norm_num
  · intro S A _ _ _ _ p P r hgap
    have h := theorem1_algorithm1 p P r hgap
    exact ⟨h.1, h.2.2⟩

end

end FrontierRL.GapHiddenReward588

namespace FrontierRL.GapHiddenReward588.Certificate

open scoped BigOperators
open FrontierRL.GapHiddenReward588

noncomputable section

-- Target 1: Lemmas 1-4 (Random-tape coupling, Bernstein inequality, supermartingale count tail,
-- and good-event union bound Pr(E^c) <= (67/720) * δ < δ).
def tapeCouplingAndConcentration : Prop :=
  (∀ {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
      {H K : ℕ} (hH : 0 < H) (P : Kernel S A) (x1 : S)
      (expl : ∀ k : ℕ, (Fin k → Episode S A H) → Policy S A H)
      (G : (Fin K → Episode S A H) → Prop),
      probSum (envProb hH P x1 expl K) G =
        probSum (tapeProb P) (fun ω => G (simTraj x1 expl ω))) ∧
  (∀ {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
      {H K : ℕ} (x1 : S) (P : Kernel S A) (s : S) (a : A)
      {n : ℕ} (hn1 : 1 ≤ n) (hnK : n ≤ K * (H - 1))
      (Z : S → ℝ) {M σ2 : ℝ}, 0 < M →
      (∀ s', |Z s' - kernelApply P Z s a| ≤ M) →
      kernelVar P Z s a ≤ σ2 →
      ∀ {ℓ : ℝ}, 0 < ℓ →
      probSum (tapeProb P)
        (fun ω : Tape S A H K =>
          Real.sqrt (2 * σ2 * ℓ / (n : ℝ)) + 2 * M * ℓ / (3 * (n : ℝ)) ≤
            |kernelApply (prefixEmpKernel x1 ω n hn1) Z s a - kernelApply P Z s a|) ≤
        2 * Real.exp (-ℓ)) ∧
  (∀ {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
      {H K : ℕ} (hH : 2 ≤ H) (P : Kernel S A) (x1 : S)
      (expl : ∀ k : ℕ, (Fin k → Episode S A H) → Policy S A H)
      (s : S) (a : A) {m : ℕ} (hm : m ≤ K) {ℓ : ℝ}, 0 < ℓ →
      probSum (envProb (by omega : 0 < H) P x1 expl K)
        (fun τ => 2 * (visitCount (prefixTraj τ m hm) s a : ℝ) +
          2 * ((H - 1 : ℕ) : ℝ) * ℓ < cumAggOcc P x1 expl m (prefixTraj τ m hm) s a) ≤
        Real.exp (-ℓ)) ∧
  (∀ {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
      (p : ValidParams S A) (P : Kernel S A) (r : Reward S A p.H),
      probSum (tapeProb P) (fun ω => ¬ GoodEvent p P r ω) ≤ (67 / 720 : ℝ) * p.δ ∧
      1 - p.δ ≤ probSum (tapeProb P) (GoodEvent p P r))

theorem checkedTapeCouplingAndConcentration : tapeCouplingAndConcentration := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S A _ _ _ _ H K hH P x1 expl G
    exact probSum_envProb_eq_tapeProb hH P x1 expl G
  · intro S A _ _ _ _ H K x1 P s a n hn1 hnK Z M σ2 hM hZ hvar ℓ hℓ
    exact bernstein_tape_prefix x1 P s a hn1 hnK Z hM hZ hvar hℓ
  · intro S A _ _ _ _ H K hH P x1 expl s a m hm ℓ hℓ
    exact supermartingale_visit_tail hH P x1 expl s a hm hℓ
  · intro S A _ _ _ _ p P r
    exact ⟨probSum_goodEvent_compl_le p P r, probSum_goodEvent_ge p P r⟩

-- Target 2: Lemmas 5 and 6 (Empirical componentwise, variance, and multiplicative kernel bounds).
def empiricalBernsteinTransfer : Prop :=
  (∀ {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
      (p : ValidParams S A) (P : Kernel S A) {ω : Tape S A p.H (budgetK p)},
      EventE1 p P ω →
      ∀ (s : S) (a : A) (s' : S) {n : ℕ} (hn1 : 1 ≤ n), n ≤ budgetK p * (p.H - 1) →
      |(prefixEmpKernel p.x1 ω n hn1).prob s a s' - P.prob s a s'| ≤
        2 * Real.sqrt (2 * (prefixEmpKernel p.x1 ω n hn1).prob s a s' * ellVal p / (n : ℝ)) +
          10 * ellVal p / (3 * (n : ℝ))) ∧
  (∀ {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
      (p : ValidParams S A) (P : Kernel S A) (r : Reward S A p.H)
      {ω : Tape S A p.H (budgetK p)},
      EventE2 p P r ω → EventE3 p P r ω →
      ∀ (h : Fin (p.H - 1)) (s : S) (a : A) {n : ℕ} (hn1 : 1 ≤ n), n ≤ budgetK p * (p.H - 1) →
      letI : Nonempty A := p.nonemptyA
      Real.sqrt (kernelVar (prefixEmpKernel p.x1 ω n hn1) (Vstar P r (h.1 + 1)) s a) ≤
        Real.sqrt (kernelVar P (Vstar P r (h.1 + 1)) s a) +
          (p.H : ℝ) * Real.sqrt (ellVal p / (n : ℝ)) ∧
      Real.sqrt (kernelVar P (Vstar P r (h.1 + 1)) s a) ≤
        Real.sqrt (kernelVar (prefixEmpKernel p.x1 ω n hn1) (Vstar P r (h.1 + 1)) s a) +
          (7 / 2 : ℝ) * (p.H : ℝ) * Real.sqrt (ellVal p / (n : ℝ))) ∧
  (∀ {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
      (p : ValidParams S A) (P : Kernel S A) {ω : Tape S A p.H (budgetK p)},
      EventE1 p P ω →
      ∀ (s : S) (a : A) {n : ℕ} (hn1 : 1 ≤ n), n ≤ budgetK p * (p.H - 1) →
      ∀ {B η : ℝ}, 0 < η → ∀ {f : S → ℝ}, (∀ s', 0 ≤ f s') → (∀ s', f s' ≤ B) →
      ∑ s' : S, |P.prob s a s' - (prefixEmpKernel p.x1 ω n hn1).prob s a s'| * f s' ≤
        η * kernelApply (prefixEmpKernel p.x1 ω n hn1) f s a +
          (2 / η + 10 / 3) * (Fintype.card S : ℝ) * B * ellVal p / (n : ℝ) ∧
      ∑ s' : S, |(prefixEmpKernel p.x1 ω n hn1).prob s a s' - P.prob s a s'| * f s' ≤
        η * kernelApply P f s a +
          (1 / (2 * η) + 2 / 3) * (Fintype.card S : ℝ) * B * ellVal p / (n : ℝ))

theorem checkedEmpiricalBernsteinTransfer : empiricalBernsteinTransfer := by
  refine ⟨?_, ?_, ?_⟩
  · intro S A _ _ _ _ p P ω hE1 s a s' n hn1 hnK
    exact lemma5_part1 p P hE1 s a s' hn1 hnK
  · intro S A _ _ _ _ p P r ω hE2 hE3 h s a n hn1 hnK
    exact ⟨lemma5_part2_upper p P r hE3 h s a hn1 hnK,
      lemma5_part2_lower p P r hE2 hE3 h s a hn1 hnK⟩
  · intro S A _ _ _ _ p P ω hE1 s a n hn1 hnK B η hη f hf0 hfB
    exact ⟨lemma6_part1 p P hE1 s a hn1 hnK hη hf0 hfB,
      lemma6_part2 p P hE1 s a hn1 hnK hη hf0 hfB⟩

-- Target 3: Lemma 7 and Proposition 1 (Phase 1 damped time-homogeneous maximum-coverage bound).
def phase1Coverage : Prop :=
  (∀ {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
      (p : ValidParams S A) (P : Kernel S A) {ω : Tape S A p.H (budgetK p)},
      EventE1 p P ω → ∀ k : Fin (budgetK p),
      letI : Nonempty S := p.nonemptyS
      letI : Nonempty A := p.nonemptyA
      let hist := (simTrajPrefix p.x1 (alg1Expl p) ω k.1).1
      let Nk := visitCount hist
      let Phat := empKernel hist
      let πk := alg1Expl p k.1 hist
      JstarAux P p.H (tildeR (NthrVal p) Nk) 0 p.x1 ≤
        Vtilde p.H (N0Val p) (NthrVal p) (VmaxVal p) Nk Phat 0 p.x1 ∧
      Vtilde p.H (N0Val p) (NthrVal p) (VmaxVal p) Nk Phat 0 p.x1 ≤
        Real.exp 1 * (∑ s : S, ∑ a : A, aggOcc P p.x1 πk s a * tildeR (NthrVal p) Nk s a) +
        2 * Real.exp 1 *
          (∑ s : S, ∑ a : A, aggOcc P p.x1 πk s a * tildeB (N0Val p) (VmaxVal p) Nk s a)) ∧
  (∀ {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
      (p : ValidParams S A) (P : Kernel S A) {ω : Tape S A p.H (budgetK p)},
      EventE1 p P ω → EventE4 p P ω →
      letI : Nonempty S := p.nonemptyS
      letI : Nonempty A := p.nonemptyA
      JstarAux P p.H (postReward p (simTraj p.x1 (alg1Expl p) ω)) 0 p.x1 ≤
        2 * Real.exp 1 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
          (Real.log ((budgetK p : ℝ) + 1) + 1) / (budgetK p : ℝ))

theorem checkedPhase1Coverage : phase1Coverage := by
  refine ⟨?_, ?_⟩
  · intro S A _ _ _ _ p P ω hE1 k
    exact lemma7_part3 p P hE1 k
  · intro S A _ _ _ _ p P ω hE1 hE4
    exact proposition1_phase1_coverage p P hE1 hE4

-- Target 4: Phase 2 well-definedness off E, Lemma 8, Lemma 9 (optimism/pessimism), and
-- Lemma 10 (policy-independent universal cumulative variance bound <= H^2 for V^*).
def phase2OptimismPessimismAndVariance : Prop :=
  (∀ {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
      {H : ℕ} (_hH : 0 < H) {ℓ : ℝ}, 0 ≤ ℓ →
      ∀ (N : S → A → ℕ) (Phat : Kernel S A) (r : Reward S A H),
      ∀ h ≤ H - 1, ∀ s : S,
        0 ≤ Vunder H ℓ N Phat r h s ∧
        Vunder H ℓ N Phat r h s ≤ Vbar H ℓ N Phat r h s ∧
        Vbar H ℓ N Phat r h s ≤ ((H - h : ℕ) : ℝ)) ∧
  (∀ {S A : Type} [Fintype S] (Q : Kernel S A) (f1 f2 : S → ℝ) (s : S) (a : A),
      Real.sqrt (kernelVar Q (fun s' => f1 s' + f2 s') s a) ≤
        Real.sqrt (kernelVar Q f1 s a) + Real.sqrt (kernelVar Q f2 s a)) ∧
  (∀ {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
      (p : ValidParams S A) (P : Kernel S A) (r : Reward S A p.H)
      {ω : Tape S A p.H (budgetK p)},
      EventE1 p P ω → EventE2 p P r ω → EventE3 p P r ω →
      letI : Nonempty S := p.nonemptyS
      letI : Nonempty A := p.nonemptyA
      let τ := simTraj p.x1 (alg1Expl p) ω
      let N := visitCount τ
      let Phat := empKernel τ
      let πhat := piHat p.H (ellVal p) N Phat r
      ∀ h ≤ p.H - 1, ∀ s : S,
        0 ≤ Vunder p.H (ellVal p) N Phat r h s ∧
        Vunder p.H (ellVal p) N Phat r h s ≤ Vpolicy P r πhat h s ∧
        Vpolicy P r πhat h s ≤ Vstar P r h s ∧
        Vstar P r h s ≤ Vbar p.H (ellVal p) N Phat r h s ∧
        Vbar p.H (ellVal p) N Phat r h s ≤ ((p.H - h : ℕ) : ℝ)) ∧
  (∀ {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A] [Nonempty A]
      {H : ℕ}, 1 ≤ H →
      ∀ (P : Kernel S A) (r : Reward S A H) (π : Policy S A H) {h : ℕ}, h ≤ H - 1 → ∀ s : S,
      ∑ t ∈ Finset.Ico h (H - 1),
        ∑ s' : S, ∑ a' : A, occCond P π h t s s' a' * kernelVar P (Vstar P r (t + 1)) s' a' ≤
        (H : ℝ) ^ 2)

theorem checkedPhase2OptimismPessimismAndVariance : phase2OptimismPessimismAndVariance := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S A _ _ _ H hH ℓ hℓ N Phat r
    exact phase2_well_defined hH hℓ N Phat r
  · intro S A _ Q f1 f2 s a
    exact lemma8_sqrt_var_add_le Q f1 f2 s a
  · intro S A _ _ _ _ p P r ω hE1 hE2 hE3
    exact lemma9_optimism_pessimism p P r hE1 hE2 hE3
  · intro S A _ _ _ _ _ H hH P r π h hh s
    exact lemma10_cumulative_variance hH P r π hh s

-- Target 5: Lemma 11 (width bound W_h <= A_h + B_h + C_h) and Proposition 2
-- (gap-dependent backward induction V_h^* - V_h^{piHat} <= M * J_h^*).
def phase2WidthAndGapInduction : Prop :=
  (∀ {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
      (p : ValidParams S A) (P : Kernel S A) (r : Reward S A p.H)
      {ω : Tape S A p.H (budgetK p)},
      EventE1 p P ω → EventE2 p P r ω → EventE3 p P r ω →
      ∀ {h : ℕ}, h ≤ p.H - 1 → ∀ s : S,
      letI : Nonempty S := p.nonemptyS
      letI : Nonempty A := p.nonemptyA
      let τ := simTraj p.x1 (alg1Expl p) ω
      let N := visitCount τ
      let Phat := empKernel τ
      Wfunc p.H (ellVal p) N Phat r h s ≤
        widthA p P r N Phat h s + widthB p P r N Phat h s + widthC p P r N Phat h s) ∧
  (∀ {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
      (p : ValidParams S A) (P : Kernel S A) (r : Reward S A p.H),
      (letI : Nonempty A := p.nonemptyA; HasGapBound P r p.ρ) →
      ∀ {ω : Tape S A p.H (budgetK p)},
      EventE1 p P ω → EventE2 p P r ω → EventE3 p P r ω →
      letI : Nonempty S := p.nonemptyS
      letI : Nonempty A := p.nonemptyA
      let τ := simTraj p.x1 (alg1Expl p) ω
      ∀ h ≤ p.H - 1, ∀ s : S,
        Vstar P r h s - Vpolicy P r (alg1Plan p τ r) h s ≤
          prop2M p * JstarAux P p.H (postReward p τ) h s)

theorem checkedPhase2WidthAndGapInduction : phase2WidthAndGapInduction := by
  refine ⟨?_, ?_⟩
  · intro S A _ _ _ _ p P r ω hE1 hE2 hE3 h hh s
    exact lemma11_width_bound p P r hE1 hE2 hE3 hh s
  · intro S A _ _ _ _ p P r hgap ω hE1 hE2 hE3
    exact proposition2_gap_induction p P r hgap hE1 hE2 hE3

-- Target 6: Explicit Theorem 1 for Algorithm 1 with universal constants C = 10^6, b = 3,
-- including the trajectory-expectation value identity.
def algorithm1ExplicitTheorem : Prop :=
  constC = 1000000 ∧ constB = 3 ∧
  (∀ {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
      {H : ℕ} (hH : 0 < H) (P : Kernel S A) (r : Reward S A H) (x1 : S) (π : Policy S A H),
      Vpolicy P r π 0 x1 = ∑ e : Episode S A H, epProb hH P x1 π e * epReturn r e) ∧
  (∀ {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
      (p : ValidParams S A) (P : Kernel S A) (r : Reward S A p.H),
      letI : Nonempty A := p.nonemptyA
      HasGapBound P r p.ρ →
      budgetK p ≤ Nat.ceil (constC * ((p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) /
          (p.ρ * p.ε)) * (Lambda p) ^ constB) ∧
      1 - p.δ ≤ probSum (envProb p.H_pos P p.x1 (alg1Expl p) (budgetK p))
        (fun τ => Vstar P r 0 p.x1 - Vpolicy P r (alg1Plan p τ r) 0 p.x1 ≤ p.ε) ∧
      1 - p.δ ≤ probSum (envProb p.H_pos P p.x1 (alg1Expl p) (budgetK p))
        (fun τ => Vstar P r 0 p.x1 -
          (∑ e : Episode S A p.H, epProb p.H_pos P p.x1 (alg1Plan p τ r) e * epReturn r e) ≤ p.ε))

theorem checkedAlgorithm1ExplicitTheorem : algorithm1ExplicitTheorem := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro S A _ _ _ _ H hH P r x1 π
    exact Vpolicy_eq_epReturn_expectation hH P r x1 π
  · intro S A _ _ _ _ p P r hgap
    exact theorem1_algorithm1 p P r hgap

-- Target 7: Headline existential YES resolution of FRL-588 matching question.json verbatim.
def mainResolutionFRL588 : Prop :=
  ∃ (C : ℝ) (b : ℕ)
    (K : ∀ {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A],
      ValidParams S A → ℕ)
    (expl : ∀ {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
      (p : ValidParams S A) (k : ℕ), (Fin k → Episode S A p.H) → Policy S A p.H)
    (plan : ∀ {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
      (p : ValidParams S A), (Fin (K p) → Episode S A p.H) → Reward S A p.H → Policy S A p.H),
    0 < C ∧
    ∀ {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
      (p : ValidParams S A) (P : Kernel S A) (r : Reward S A p.H),
      letI : Nonempty A := p.nonemptyA
      HasGapBound P r p.ρ →
      K p ≤ Nat.ceil (C * ((p.H : ℝ) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) /
        (p.ρ * p.ε)) * (Lambda p) ^ b) ∧
      1 - p.δ ≤ probSum (envProb p.H_pos P p.x1 (expl p) (K p))
        (fun τ => Vstar P r 0 p.x1 -
          (∑ e : Episode S A p.H, epProb p.H_pos P p.x1 (plan p τ r) e * epReturn r e) ≤ p.ε)

theorem checkedMainResolutionFRL588 : mainResolutionFRL588 :=
  theorem1_exists_FRL588

end

end FrontierRL.GapHiddenReward588.Certificate

-- Public target comparisons and axiom reports.
example : FrontierRL.GapHiddenReward588.Certificate.tapeCouplingAndConcentration := FrontierRL.GapHiddenReward588.Certificate.checkedTapeCouplingAndConcentration
#print axioms FrontierRL.GapHiddenReward588.Certificate.checkedTapeCouplingAndConcentration
example : FrontierRL.GapHiddenReward588.Certificate.empiricalBernsteinTransfer := FrontierRL.GapHiddenReward588.Certificate.checkedEmpiricalBernsteinTransfer
#print axioms FrontierRL.GapHiddenReward588.Certificate.checkedEmpiricalBernsteinTransfer
example : FrontierRL.GapHiddenReward588.Certificate.phase1Coverage := FrontierRL.GapHiddenReward588.Certificate.checkedPhase1Coverage
#print axioms FrontierRL.GapHiddenReward588.Certificate.checkedPhase1Coverage
example : FrontierRL.GapHiddenReward588.Certificate.phase2OptimismPessimismAndVariance := FrontierRL.GapHiddenReward588.Certificate.checkedPhase2OptimismPessimismAndVariance
#print axioms FrontierRL.GapHiddenReward588.Certificate.checkedPhase2OptimismPessimismAndVariance
example : FrontierRL.GapHiddenReward588.Certificate.phase2WidthAndGapInduction := FrontierRL.GapHiddenReward588.Certificate.checkedPhase2WidthAndGapInduction
#print axioms FrontierRL.GapHiddenReward588.Certificate.checkedPhase2WidthAndGapInduction
example : FrontierRL.GapHiddenReward588.Certificate.algorithm1ExplicitTheorem := FrontierRL.GapHiddenReward588.Certificate.checkedAlgorithm1ExplicitTheorem
#print axioms FrontierRL.GapHiddenReward588.Certificate.checkedAlgorithm1ExplicitTheorem
example : FrontierRL.GapHiddenReward588.Certificate.mainResolutionFRL588 := FrontierRL.GapHiddenReward588.Certificate.checkedMainResolutionFRL588
#print axioms FrontierRL.GapHiddenReward588.Certificate.checkedMainResolutionFRL588

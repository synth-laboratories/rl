import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false

namespace FrontierRL.PeerAudit583

open Finset BigOperators Polynomial

noncomputable section

-- Section 1: Exact Peer-Audit and Scoring-Rule Model

abbrev JointTuple (Ω C : Type*) := Ω × Ω × (C → Ω × Ω × Ω)

def coordX {Ω C : Type*} : Option C → JointTuple Ω C → Ω
  | none, t => t.1
  | some k, t => (t.2.2 k).1

def coordY {Ω C : Type*} : Option C → JointTuple Ω C → Ω
  | none, t => t.2.1
  | some k, t => (t.2.2 k).2.1

def coordZ {Ω C : Type*} (k : C) (t : JointTuple Ω C) : Ω :=
  (t.2.2 k).2.2

def swapXY {Ω C : Type*} [DecidableEq C] : Option C → JointTuple Ω C → JointTuple Ω C
  | none, t => (t.2.1, t.1, t.2.2)
  | some k, t =>
      (t.1, t.2.1, Function.update t.2.2 k ((t.2.2 k).2.1, (t.2.2 k).1, (t.2.2 k).2.2))

def swapYZ {Ω C : Type*} [DecidableEq C] (k : C) (t : JointTuple Ω C) : JointTuple Ω C :=
  (t.1, t.2.1, Function.update t.2.2 k ((t.2.2 k).1, (t.2.2 k).2.2, (t.2.2 k).2.1))

lemma swapXY_involutive {Ω C : Type*} [DecidableEq C] (i : Option C) (t : JointTuple Ω C) :
    swapXY i (swapXY i t) = t := by
  cases i with
  | none => rfl
  | some k =>
    rcases t with ⟨x0, y0, g⟩
    simp only [swapXY, Prod.mk.injEq, true_and]
    funext m
    by_cases hm : m = k
    · subst hm; simp [Function.update]
    · simp [Function.update, hm]

lemma coordX_swapXY {Ω C : Type*} [DecidableEq C] (i j : Option C) (t : JointTuple Ω C) :
    coordX j (swapXY i t) = if j = i then coordY j t else coordX j t := by
  cases i with
  | none =>
    cases j with
    | none => simp [coordX, coordY, swapXY]
    | some m => simp [coordX, swapXY]
  | some k =>
    cases j with
    | none => simp [coordX, swapXY]
    | some m =>
      by_cases hm : m = k
      · subst hm; simp [coordX, coordY, swapXY]
      · simp [coordX, swapXY, hm]

lemma coordY_swapXY {Ω C : Type*} [DecidableEq C] (i j : Option C) (t : JointTuple Ω C) :
    coordY j (swapXY i t) = if j = i then coordX j t else coordY j t := by
  cases i with
  | none =>
    cases j with
    | none => simp [coordX, coordY, swapXY]
    | some m => simp [coordY, swapXY]
  | some k =>
    cases j with
    | none => simp [coordY, swapXY]
    | some m =>
      by_cases hm : m = k
      · subst hm; simp [coordX, coordY, swapXY]
      · simp [coordY, swapXY, hm]

def IsExchangeableLaw {Ω C : Type*} [Fintype Ω] [Fintype C] [DecidableEq C]
    (J : JointTuple Ω C → ℚ) : Prop :=
  (∀ t, 0 ≤ J t) ∧
  (∑ t : JointTuple Ω C, J t = 1) ∧
  (∀ i : Option C, ∀ t : JointTuple Ω C, J (swapXY i t) = J t) ∧
  (∀ k : C, ∀ t : JointTuple Ω C, J (swapYZ k t) = J t)

def marginalXY {Ω C : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype C] [DecidableEq C]
    (J : JointTuple Ω C → ℚ) (i j : Option C) (ω ω' : Ω) : ℚ :=
  ∑ t : JointTuple Ω C, if coordX i t = ω ∧ coordY j t = ω' then J t else 0

def SatisfiesPromise {Ω C : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype C] [DecidableEq C]
    (P : Option C → Option C → Ω → Ω → ℚ) : Prop :=
  ∃ J : JointTuple Ω C → ℚ, IsExchangeableLaw J ∧
    ∀ i j ω ω', P i j ω ω' = marginalXY J i j ω ω'

lemma promise_nonneg {Ω C : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype C] [DecidableEq C]
    {P : Option C → Option C → Ω → Ω → ℚ} (hP : SatisfiesPromise P)
    (i j : Option C) (ω ω' : Ω) : 0 ≤ P i j ω ω' := by
  rcases hP with ⟨J, hJ, hmar⟩
  rw [hmar]
  refine sum_nonneg fun t _ => ?_
  split_ifs
  · exact hJ.1 t
  · exact le_rfl

lemma promise_sum_one {Ω C : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype C] [DecidableEq C]
    {P : Option C → Option C → Ω → Ω → ℚ} (hP : SatisfiesPromise P)
    (i j : Option C) : ∑ ω : Ω, ∑ ω' : Ω, P i j ω ω' = 1 := by
  rcases hP with ⟨J, hJ, hmar⟩
  have h1 : ∑ ω : Ω, ∑ ω' : Ω, marginalXY J i j ω ω' = ∑ t : JointTuple Ω C, J t := by
    unfold marginalXY
    rw [sum_comm]
    calc
      ∑ ω' : Ω, ∑ ω : Ω, ∑ t : JointTuple Ω C,
          (if coordX i t = ω ∧ coordY j t = ω' then J t else 0)
        = ∑ ω' : Ω, ∑ t : JointTuple Ω C, ∑ ω : Ω,
            (if coordX i t = ω ∧ coordY j t = ω' then J t else 0) := by
          refine sum_congr rfl fun ω' _ => sum_comm
      _ = ∑ t : JointTuple Ω C, ∑ ω' : Ω, ∑ ω : Ω,
            (if coordX i t = ω ∧ coordY j t = ω' then J t else 0) := sum_comm
      _ = ∑ t : JointTuple Ω C, J t := by
          refine sum_congr rfl fun t _ => ?_
          have hinner : ∀ ω' : Ω,
              (∑ ω : Ω, if coordX i t = ω ∧ coordY j t = ω' then J t else 0) =
              if coordY j t = ω' then J t else 0 := by
            intro ω'
            by_cases hY : coordY j t = ω'
            · simp [hY]
            · simp [hY]
          simp [hinner]
  simp_rw [hmar]
  rw [h1, hJ.2.1]

lemma promise_symm {Ω C : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype C] [DecidableEq C]
    {P : Option C → Option C → Ω → Ω → ℚ} (hP : SatisfiesPromise P)
    (i j : Option C) (ω ω' : Ω) : P j i ω' ω = P i j ω ω' := by
  rcases hP with ⟨J, hJ, hmar⟩
  rw [hmar, hmar]
  unfold marginalXY
  by_cases hij : i = j
  · subst hij
    refine Fintype.sum_equiv (Equiv.ofBijective (swapXY i)
      ⟨Function.Involutive.injective (swapXY_involutive i),
       Function.Involutive.surjective (swapXY_involutive i)⟩) _ _ fun t => ?_
    simp only [Equiv.ofBijective_apply, coordX_swapXY, coordY_swapXY, ↓reduceIte, hJ.2.2.1 i t]
    by_cases h1 : coordX i t = ω' ∧ coordY i t = ω
    · have h2 : coordY i t = ω ∧ coordX i t = ω' := ⟨h1.2, h1.1⟩
      rw [if_pos h1, if_pos h2]
    · have h2 : ¬ (coordY i t = ω ∧ coordX i t = ω') := fun h => h1 ⟨h.2, h.1⟩
      rw [if_neg h1, if_neg h2]
  · let f : JointTuple Ω C → JointTuple Ω C := fun t => swapXY j (swapXY i t)
    let g : JointTuple Ω C → JointTuple Ω C := fun t => swapXY i (swapXY j t)
    have hfg : ∀ t, g (f t) = t := fun t => by
      dsimp [f, g]
      rw [swapXY_involutive j, swapXY_involutive i]
    have hgf : ∀ t, f (g t) = t := fun t => by
      dsimp [f, g]
      rw [swapXY_involutive i, swapXY_involutive j]
    let e : JointTuple Ω C ≃ JointTuple Ω C := ⟨f, g, hfg, hgf⟩
    refine Fintype.sum_equiv e _ _ fun t => ?_
    have hji : j ≠ i := Ne.symm hij
    have hX : coordX i (e t) = coordY i t := by
      dsimp [e, f]
      rw [coordX_swapXY, if_neg hij, coordX_swapXY, if_pos rfl]
    have hY : coordY j (e t) = coordX j t := by
      dsimp [e, f]
      rw [coordY_swapXY, if_pos rfl, coordX_swapXY, if_neg hji]
    have hJe : J (e t) = J t := by
      dsimp [e, f]
      rw [hJ.2.2.1 j, hJ.2.2.1 i]
    rw [hX, hY, hJe]
    by_cases h1 : coordX j t = ω' ∧ coordY i t = ω
    · have h2 : coordY i t = ω ∧ coordX j t = ω' := ⟨h1.2, h1.1⟩
      rw [if_pos h1, if_pos h2]
    · have h2 : ¬ (coordY i t = ω ∧ coordX j t = ω') := fun h => h1 ⟨h.2, h.1⟩
      rw [if_neg h1, if_neg h2]

def realMarginals {Ω C : Type*} (P : Option C → Option C → Ω → Ω → ℚ) :
    Option C → Option C → Ω → Ω → ℝ :=
  fun i j ω ω' => (P i j ω ω' : ℝ)

def expectedScoreMat {Ω C : Type*} [Fintype Ω]
    (P : Option C → Option C → Ω → Ω → ℝ) (s : Ω → Ω → ℝ) :
    Matrix (Option C) (Option C) ℝ :=
  fun i j => ∑ ω : Ω, ∑ ω' : Ω, P i j ω ω' * s ω ω'

def A_mat {Ω C : Type*} [Fintype Ω]
    (P : Option C → Option C → Ω → Ω → ℚ) (s : Ω → Ω → ℝ) :
    Matrix (Option C) (Option C) ℝ :=
  expectedScoreMat (realMarginals P) s

def IsPosSemidef {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) : Prop :=
  (∀ i j, M i j = M j i) ∧ ∀ u : ι → ℝ, 0 ≤ ∑ i : ι, ∑ j : ι, u i * M i j * u j

def IsSymmScore {Ω : Type*} (s : Ω → Ω → ℝ) : Prop :=
  (∀ ω ω', s ω ω' = s ω' ω) ∧ (∀ ω ω', 0 ≤ s ω ω' ∧ s ω ω' ≤ 1)

def IsAuditDist {C : Type*} [Fintype C] (r : C → ℝ) : Prop :=
  (∀ k, 0 ≤ r k) ∧ ∑ k : C, r k = 1

def IsAdmissible {Ω C : Type*} [Fintype Ω] [Fintype C]
    (P : Option C → Option C → Ω → Ω → ℚ) (s : Ω → Ω → ℝ) (r : C → ℝ) : Prop :=
  IsSymmScore s ∧ IsAuditDist r ∧ IsPosSemidef (A_mat P s)

def auditExpected {C : Type*} [Fintype C]
    (A : Matrix (Option C) (Option C) ℝ) (r : C → ℝ) (i : Option C) : ℝ :=
  ∑ k : C, r k * A i (some k)

def marginOfMat {C : Type*} [Fintype C]
    (A : Matrix (Option C) (Option C) ℝ) (r : C → ℝ) (i : C) : ℝ :=
  A none none - auditExpected A r none + auditExpected A r (some i) -
    max (A (some i) none) (A (some i) (some i))

def margin {Ω C : Type*} [Fintype Ω] [Fintype C]
    (P : Option C → Option C → Ω → Ω → ℚ) (s : Ω → Ω → ℝ) (r : C → ℝ) (i : C) : ℝ :=
  marginOfMat (A_mat P s) r i

def toleranceOfMat {C : Type*} [Fintype C] [Nonempty C]
    (A : Matrix (Option C) (Option C) ℝ) (r : C → ℝ) : ℝ :=
  Finset.univ.inf' univ_nonempty (fun i : C => marginOfMat A r i)

def Lambda {Ω C : Type*} [Fintype Ω] [Fintype C] [Nonempty C]
    (P : Option C → Option C → Ω → Ω → ℚ) (s : Ω → Ω → ℝ) (r : C → ℝ) : ℝ :=
  toleranceOfMat (A_mat P s) r

def admissibleValues {Ω C : Type*} [Fintype Ω] [Fintype C] [Nonempty C]
    (P : Option C → Option C → Ω → Ω → ℚ) : Set ℝ :=
  { v : ℝ | ∃ s r, IsAdmissible P s r ∧ v = Lambda P s r }

def LambdaStar {Ω C : Type*} [Fintype Ω] [Fintype C] [Nonempty C]
    (P : Option C → Option C → Ω → Ω → ℚ) : ℝ :=
  sSup (admissibleValues P)

lemma A_mat_symm {Ω C : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype C] [DecidableEq C]
    {P : Option C → Option C → Ω → Ω → ℚ} (hP : SatisfiesPromise P)
    {s : Ω → Ω → ℝ} (hs : ∀ ω ω', s ω ω' = s ω' ω) (i j : Option C) :
    A_mat P s i j = A_mat P s j i := by
  unfold A_mat expectedScoreMat realMarginals
  rw [sum_comm]
  refine sum_congr rfl fun ω' _ => sum_congr rfl fun ω _ => ?_
  rw [promise_symm hP i j ω ω', hs ω ω']

lemma A_mat_bounds {Ω C : Type*} [Fintype Ω]
    {P : Option C → Option C → Ω → Ω → ℚ}
    (hnonneg : ∀ i j ω ω', 0 ≤ P i j ω ω')
    (hsum : ∀ i j, ∑ ω : Ω, ∑ ω' : Ω, P i j ω ω' = 1)
    {s : Ω → Ω → ℝ} (hs : ∀ ω ω', 0 ≤ s ω ω' ∧ s ω ω' ≤ 1)
    (i j : Option C) : 0 ≤ A_mat P s i j ∧ A_mat P s i j ≤ 1 := by
  unfold A_mat expectedScoreMat realMarginals
  constructor
  · refine sum_nonneg fun ω _ => sum_nonneg fun ω' _ => ?_
    exact mul_nonneg (by exact_mod_cast hnonneg i j ω ω') (hs ω ω').1
  · calc
      ∑ ω : Ω, ∑ ω' : Ω, (P i j ω ω' : ℝ) * s ω ω'
        ≤ ∑ ω : Ω, ∑ ω' : Ω, (P i j ω ω' : ℝ) * 1 := by
          refine sum_le_sum fun ω _ => sum_le_sum fun ω' _ => ?_
          exact mul_le_mul_of_nonneg_left (hs ω ω').2 (by exact_mod_cast hnonneg i j ω ω')
      _ = ∑ ω : Ω, ∑ ω' : Ω, (P i j ω ω' : ℝ) := by simp
      _ = ((∑ ω : Ω, ∑ ω' : Ω, P i j ω ω' : ℚ) : ℝ) := by push_cast; rfl
      _ = 1 := by rw [hsum i j]; norm_num

lemma admissibleValues_nonempty {Ω C : Type*} [Fintype Ω] [Fintype C] [DecidableEq C] [Nonempty C]
    (P : Option C → Option C → Ω → Ω → ℚ) : (admissibleValues P).Nonempty := by
  let k0 : C := Classical.arbitrary C
  let s0 : Ω → Ω → ℝ := fun _ _ => 0
  let r0 : C → ℝ := fun k => if k = k0 then 1 else 0
  refine ⟨Lambda P s0 r0, s0, r0, ⟨?_, ?_, ?_⟩, rfl⟩
  · exact ⟨fun _ _ => rfl, fun _ _ => ⟨le_rfl, by norm_num⟩⟩
  · constructor
    · intro k; dsimp [r0]; split_ifs <;> norm_num
    · simp [r0]
  · have hA0 : A_mat P s0 = 0 := by
      ext i j; simp [A_mat, expectedScoreMat, s0]
    rw [hA0]
    exact ⟨fun _ _ => rfl, fun _ => by simp⟩

lemma admissibleValues_bddAbove {Ω C : Type*} [Fintype Ω] [Fintype C] [Nonempty C]
    {P : Option C → Option C → Ω → Ω → ℚ}
    (hnonneg : ∀ i j ω ω', 0 ≤ P i j ω ω')
    (hsum : ∀ i j, ∑ ω : Ω, ∑ ω' : Ω, P i j ω ω' = 1) :
    BddAbove (admissibleValues P) := by
  refine ⟨2, ?_⟩
  rintro v ⟨s, r, ⟨hs, hr, _⟩, rfl⟩
  let i0 : C := Classical.arbitrary C
  have hle : Lambda P s r ≤ margin P s r i0 :=
    inf'_le (fun i : C => marginOfMat (A_mat P s) r i) (mem_univ i0)
  have hAb := fun i j => A_mat_bounds hnonneg hsum hs.2 i j
  have hAr0 : 0 ≤ auditExpected (A_mat P s) r none :=
    sum_nonneg fun k _ => mul_nonneg (hr.1 k) (hAb none (some k)).1
  have hAri : auditExpected (A_mat P s) r (some i0) ≤ 1 := by
    calc
      ∑ k : C, r k * A_mat P s (some i0) (some k)
        ≤ ∑ k : C, r k * 1 :=
          sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hAb (some i0) (some k)).2 (hr.1 k)
      _ = 1 := by simp [hr.2]
  have hmax : 0 ≤ max (A_mat P s (some i0) none) (A_mat P s (some i0) (some i0)) :=
    le_max_of_le_left (hAb (some i0) none).1
  have hA00 : A_mat P s none none ≤ 1 := (hAb none none).2
  have hM : margin P s r i0 ≤ 2 := by
    unfold margin marginOfMat
    linarith
  linarith

lemma le_LambdaStar_of_admissible {Ω C : Type*} [Fintype Ω] [Fintype C] [Nonempty C]
    {P : Option C → Option C → Ω → Ω → ℚ}
    (hnonneg : ∀ i j ω ω', 0 ≤ P i j ω ω')
    (hsum : ∀ i j, ∑ ω : Ω, ∑ ω' : Ω, P i j ω ω' = 1)
    {s : Ω → Ω → ℝ} {r : C → ℝ} (hadm : IsAdmissible P s r) :
    Lambda P s r ≤ LambdaStar P :=
  le_csSup (admissibleValues_bddAbove hnonneg hsum) ⟨s, r, hadm, rfl⟩

lemma LambdaStar_le_of_forall {Ω C : Type*} [Fintype Ω] [Fintype C] [DecidableEq C] [Nonempty C]
    {P : Option C → Option C → Ω → Ω → ℚ} {U : ℝ}
    (hU : ∀ s r, IsAdmissible P s r → Lambda P s r ≤ U) :
    LambdaStar P ≤ U := by
  refine csSup_le (admissibleValues_nonempty P) ?_
  rintro v ⟨s, r, hadm, rfl⟩
  exact hU s r hadm

-- Section 2: Lemma 1 (Exact Margin Decomposition)

def BOfMat {C : Type*} (A : Matrix (Option C) (Option C) ℝ) (i j : C) : ℝ :=
  A none none - A none (some i) - A none (some j) + A (some i) (some j)

def cOfMat {C : Type*} (A : Matrix (Option C) (Option C) ℝ) (i : C) : ℝ :=
  min 0 (A (some i) none - A (some i) (some i))

lemma lemma1_margin_decomp {C : Type*} [Fintype C]
    (A : Matrix (Option C) (Option C) ℝ) (hA : ∀ i j, A i j = A j i)
    (r : C → ℝ) (hr : ∑ k : C, r k = 1) (i : C) :
    marginOfMat A r i = (∑ j : C, r j * BOfMat A i j) + cOfMat A i := by
  have hBr : ∑ j : C, r j * BOfMat A i j =
      A none none - A (some i) none - auditExpected A r none + auditExpected A r (some i) := by
    unfold BOfMat auditExpected
    have hsplit : ∀ j : C, r j * (A none none - A none (some i) - A none (some j) + A (some i) (some j)) =
        r j * (A none none - A none (some i)) - r j * A none (some j) + r j * A (some i) (some j) := by
      intro j; ring
    simp_rw [hsplit, sum_add_distrib, sum_sub_distrib, ← sum_mul, hr, one_mul]
    rw [hA none (some i)]
  have hmax : -max (A (some i) none) (A (some i) (some i)) =
      -A (some i) none + min 0 (A (some i) none - A (some i) (some i)) := by
    rcases le_total (A (some i) none) (A (some i) (some i)) with h | h
    · rw [max_eq_right h, min_eq_right (by linarith)]; ring
    · rw [max_eq_left h, min_eq_left (by linarith)]; ring
  unfold marginOfMat cOfMat
  linarith

lemma lemma1_margin_le_B {C : Type*} [Fintype C]
    (A : Matrix (Option C) (Option C) ℝ) (hA : ∀ i j, A i j = A j i)
    (r : C → ℝ) (hr : ∑ k : C, r k = 1) (i : C) :
    marginOfMat A r i ≤ ∑ j : C, r j * BOfMat A i j := by
  rw [lemma1_margin_decomp A hA r hr i]
  have hc : cOfMat A i ≤ 0 := min_le_left _ _
  linarith

lemma lemma1_margin_le_B_add_diff {C : Type*} [Fintype C]
    (A : Matrix (Option C) (Option C) ℝ) (hA : ∀ i j, A i j = A j i)
    (r : C → ℝ) (hr : ∑ k : C, r k = 1) (i : C) :
    marginOfMat A r i ≤ (∑ j : C, r j * BOfMat A i j) + (A (some i) none - A (some i) (some i)) := by
  rw [lemma1_margin_decomp A hA r hr i]
  have hc : cOfMat A i ≤ A (some i) none - A (some i) (some i) := min_le_right _ _
  linarith

lemma lemma1_margin_eq_B_of_nonneg {C : Type*} [Fintype C]
    (A : Matrix (Option C) (Option C) ℝ) (hA : ∀ i j, A i j = A j i)
    (r : C → ℝ) (hr : ∑ k : C, r k = 1) (i : C)
    (hdiff : 0 ≤ A (some i) none - A (some i) (some i)) :
    cOfMat A i = 0 ∧ marginOfMat A r i = ∑ j : C, r j * BOfMat A i j := by
  have hc : cOfMat A i = 0 := min_eq_left hdiff
  refine ⟨hc, ?_⟩
  rw [lemma1_margin_decomp A hA r hr i, hc, add_zero]

-- Section 3: Lemma 2 (Conditionally Independent Latent-Mixture Joint Law and PSD Preservation)

def latentFactor {Ω C : Type*} [Fintype C]
    (q : Option C → Ω → ℚ) (t : JointTuple Ω C) : ℚ :=
  q none t.1 * q none t.2.1 *
    ∏ k : C, (q (some k) (t.2.2 k).1 * q (some k) (t.2.2 k).2.1 * q (some k) (t.2.2 k).2.2)

def latentJointLaw {T Ω C : Type*} [Fintype T] [Fintype C]
    (μ : T → ℚ) (q : T → Option C → Ω → ℚ) (t : JointTuple Ω C) : ℚ :=
  ∑ θ : T, μ θ * latentFactor (q θ) t

def latentMarginals {T Ω C : Type*} [Fintype T]
    (μ : T → ℚ) (q : T → Option C → Ω → ℚ) (i j : Option C) (ω ω' : Ω) : ℚ :=
  ∑ θ : T, μ θ * q θ i ω * q θ j ω'

lemma sum_triple_prod {Ω : Type*} [Fintype Ω] (f g h : Ω → ℚ) :
    ∑ p : Ω × Ω × Ω, f p.1 * g p.2.1 * h p.2.2 =
      (∑ x : Ω, f x) * (∑ y : Ω, g y) * (∑ z : Ω, h z) := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  calc
    ∑ x : Ω, ∑ y : Ω, ∑ z : Ω, f x * g y * h z
      = ∑ x : Ω, ∑ y : Ω, (f x * g y) * ∑ z : Ω, h z := by
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        rw [← mul_sum]
    _ = ∑ x : Ω, (∑ y : Ω, f x * g y) * ∑ z : Ω, h z := by
        refine sum_congr rfl fun x _ => (sum_mul _ _ _).symm
    _ = (∑ x : Ω, ∑ y : Ω, f x * g y) * ∑ z : Ω, h z := (sum_mul _ _ _).symm
    _ = (∑ x : Ω, f x * ∑ y : Ω, g y) * ∑ z : Ω, h z := by
        congr 1; refine sum_congr rfl fun x _ => (mul_sum _ _ _).symm
    _ = (∑ x : Ω, f x) * (∑ y : Ω, g y) * (∑ z : Ω, h z) := by
        rw [← sum_mul]

lemma sum_joint_factor {Ω C : Type*} [Fintype Ω] [Fintype C] [DecidableEq C]
    (f0 g0 : Ω → ℚ) (fc gc hc : C → Ω → ℚ) :
    ∑ t : JointTuple Ω C,
      f0 t.1 * g0 t.2.1 * ∏ k : C, (fc k (t.2.2 k).1 * gc k (t.2.2 k).2.1 * hc k (t.2.2 k).2.2) =
    (∑ x : Ω, f0 x) * (∑ y : Ω, g0 y) *
      ∏ k : C, ((∑ x : Ω, fc k x) * (∑ y : Ω, gc k y) * (∑ z : Ω, hc k z)) := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hpi :
      ∑ π : C → Ω × Ω × Ω,
        ∏ k : C, (fc k (π k).1 * gc k (π k).2.1 * hc k (π k).2.2) =
      ∏ k : C, ((∑ x : Ω, fc k x) * (∑ y : Ω, gc k y) * (∑ z : Ω, hc k z)) := by
    have hps := (Fintype.prod_sum (fun (k : C) (p : Ω × Ω × Ω) => fc k p.1 * gc k p.2.1 * hc k p.2.2)).symm
    rw [hps]
    refine prod_congr rfl fun k _ => sum_triple_prod (fc k) (gc k) (hc k)
  calc
    ∑ x0 : Ω, ∑ y0 : Ω, ∑ π : C → Ω × Ω × Ω,
        f0 x0 * g0 y0 * ∏ k : C, (fc k (π k).1 * gc k (π k).2.1 * hc k (π k).2.2)
      = ∑ x0 : Ω, ∑ y0 : Ω,
          (f0 x0 * g0 y0) *
            ∑ π : C → Ω × Ω × Ω, ∏ k : C, (fc k (π k).1 * gc k (π k).2.1 * hc k (π k).2.2) := by
        refine sum_congr rfl fun x0 _ => sum_congr rfl fun y0 _ => ?_
        rw [← mul_sum]
    _ = ∑ x0 : Ω, ∑ y0 : Ω,
          (f0 x0 * g0 y0) *
            ∏ k : C, ((∑ x : Ω, fc k x) * (∑ y : Ω, gc k y) * (∑ z : Ω, hc k z)) := by
        simp_rw [hpi]
    _ = (∑ x0 : Ω, ∑ y0 : Ω, f0 x0 * g0 y0) *
          ∏ k : C, ((∑ x : Ω, fc k x) * (∑ y : Ω, gc k y) * (∑ z : Ω, hc k z)) := by
        simp_rw [← sum_mul]
    _ = (∑ x : Ω, f0 x) * (∑ y : Ω, g0 y) *
          ∏ k : C, ((∑ x : Ω, fc k x) * (∑ y : Ω, gc k y) * (∑ z : Ω, hc k z)) := by
        congr 1
        calc
          ∑ x0 : Ω, ∑ y0 : Ω, f0 x0 * g0 y0
            = ∑ x0 : Ω, f0 x0 * ∑ y0 : Ω, g0 y0 :=
              sum_congr rfl fun x0 _ => (mul_sum _ _ _).symm
          _ = (∑ x : Ω, f0 x) * (∑ y : Ω, g0 y) := (sum_mul _ _ _).symm

lemma latentFactor_sum_one {Ω C : Type*} [Fintype Ω] [Fintype C] [DecidableEq C]
    (q : Option C → Ω → ℚ) (hq : ∀ i, ∑ ω : Ω, q i ω = 1) :
    ∑ t : JointTuple Ω C, latentFactor q t = 1 := by
  unfold latentFactor
  rw [sum_joint_factor]
  simp [hq]

lemma latentFactor_swapXY {Ω C : Type*} [Fintype C] [DecidableEq C]
    (q : Option C → Ω → ℚ) (i : Option C) (t : JointTuple Ω C) :
    latentFactor q (swapXY i t) = latentFactor q t := by
  cases i with
  | none =>
    unfold latentFactor swapXY
    ring
  | some k =>
    unfold latentFactor swapXY
    congr 1
    refine prod_congr rfl fun m _ => ?_
    by_cases hm : m = k
    · subst hm; simp only [Function.update_self]; ring
    · simp only [Function.update_of_ne hm]

lemma latentFactor_swapYZ {Ω C : Type*} [Fintype C] [DecidableEq C]
    (q : Option C → Ω → ℚ) (k : C) (t : JointTuple Ω C) :
    latentFactor q (swapYZ k t) = latentFactor q t := by
  unfold latentFactor swapYZ
  congr 1
  refine prod_congr rfl fun m _ => ?_
  by_cases hm : m = k
  · subst hm; simp only [Function.update_self]; ring
  · simp only [Function.update_of_ne hm]

lemma latentFactor_marginal {Ω C : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype C] [DecidableEq C]
    (q : Option C → Ω → ℚ) (hq : ∀ i, ∑ ω : Ω, q i ω = 1)
    (i j : Option C) (ω ω' : Ω) :
    ∑ t : JointTuple Ω C, (if coordX i t = ω ∧ coordY j t = ω' then latentFactor q t else 0) =
      q i ω * q j ω' := by
  let f0 : Ω → ℚ := fun x => if i = none then (if x = ω then q none x else 0) else q none x
  let g0 : Ω → ℚ := fun y => if j = none then (if y = ω' then q none y else 0) else q none y
  let fc : C → Ω → ℚ := fun k x =>
    if i = some k then (if x = ω then q (some k) x else 0) else q (some k) x
  let gc : C → Ω → ℚ := fun k y =>
    if j = some k then (if y = ω' then q (some k) y else 0) else q (some k) y
  let hc : C → Ω → ℚ := fun k z => q (some k) z
  have hterm : ∀ t : JointTuple Ω C,
      (if coordX i t = ω ∧ coordY j t = ω' then latentFactor q t else 0) =
      f0 t.1 * g0 t.2.1 *
        ∏ k : C, (fc k (t.2.2 k).1 * gc k (t.2.2 k).2.1 * hc k (t.2.2 k).2.2) := by
    intro t
    have hXind : ∀ k : C, fc k (t.2.2 k).1 =
        (if i = some k then (if (t.2.2 k).1 = ω then 1 else 0) else 1) * q (some k) (t.2.2 k).1 := by
      intro k; dsimp [fc]; split_ifs <;> ring
    have hYind : ∀ k : C, gc k (t.2.2 k).2.1 =
        (if j = some k then (if (t.2.2 k).2.1 = ω' then 1 else 0) else 1) * q (some k) (t.2.2 k).2.1 := by
      intro k; dsimp [gc]; split_ifs <;> ring
    have hf0 : f0 t.1 =
        (if i = none then (if t.1 = ω then 1 else 0) else 1) * q none t.1 := by
      dsimp [f0]; split_ifs <;> ring
    have hg0 : g0 t.2.1 =
        (if j = none then (if t.2.1 = ω' then 1 else 0) else 1) * q none t.2.1 := by
      dsimp [g0]; split_ifs <;> ring
    have hprod :
        ∏ k : C, (fc k (t.2.2 k).1 * gc k (t.2.2 k).2.1 * hc k (t.2.2 k).2.2) =
        (∏ k : C, if i = some k then (if (t.2.2 k).1 = ω then 1 else 0) else 1) *
        (∏ k : C, if j = some k then (if (t.2.2 k).2.1 = ω' then 1 else 0) else 1) *
        ∏ k : C, (q (some k) (t.2.2 k).1 * q (some k) (t.2.2 k).2.1 * q (some k) (t.2.2 k).2.2) := by
      simp_rw [hXind, hYind, hc, ← prod_mul_distrib]
      refine prod_congr rfl fun k _ => by ring
    have hprodX :
        (if i = none then (if t.1 = ω then (1 : ℚ) else 0) else 1) *
        (∏ k : C, if i = some k then (if (t.2.2 k).1 = ω then (1 : ℚ) else 0) else 1) =
        if coordX i t = ω then 1 else 0 := by
      cases i with
      | none => simp [coordX]
      | some k0 =>
        simp [coordX]
    have hprodY :
        (if j = none then (if t.2.1 = ω' then (1 : ℚ) else 0) else 1) *
        (∏ k : C, if j = some k then (if (t.2.2 k).2.1 = ω' then (1 : ℚ) else 0) else 1) =
        if coordY j t = ω' then 1 else 0 := by
      cases j with
      | none => simp [coordY]
      | some k0 =>
        simp [coordY]
    rw [hf0, hg0, hprod]
    unfold latentFactor
    calc
      (if coordX i t = ω ∧ coordY j t = ω' then
          q none t.1 * q none t.2.1 *
            ∏ k : C, (q (some k) (t.2.2 k).1 * q (some k) (t.2.2 k).2.1 * q (some k) (t.2.2 k).2.2)
        else 0)
        = (if coordX i t = ω then (1 : ℚ) else 0) *
          (if coordY j t = ω' then (1 : ℚ) else 0) *
          (q none t.1 * q none t.2.1 *
            ∏ k : C, (q (some k) (t.2.2 k).1 * q (some k) (t.2.2 k).2.1 * q (some k) (t.2.2 k).2.2)) := by
          by_cases h1 : coordX i t = ω <;> by_cases h2 : coordY j t = ω' <;> simp [h1, h2]
      _ = ((if i = none then (if t.1 = ω then (1 : ℚ) else 0) else 1) *
            (∏ k : C, if i = some k then (if (t.2.2 k).1 = ω then (1 : ℚ) else 0) else 1)) *
          ((if j = none then (if t.2.1 = ω' then (1 : ℚ) else 0) else 1) *
            (∏ k : C, if j = some k then (if (t.2.2 k).2.1 = ω' then (1 : ℚ) else 0) else 1)) *
          (q none t.1 * q none t.2.1 *
            ∏ k : C, (q (some k) (t.2.2 k).1 * q (some k) (t.2.2 k).2.1 * q (some k) (t.2.2 k).2.2)) := by
          rw [hprodX, hprodY]
      _ = _ := by ring
  simp_rw [hterm]
  rw [sum_joint_factor]
  have hf0s : ∑ x : Ω, f0 x = if i = none then q none ω else 1 := by
    dsimp [f0]; split_ifs with h
    · simp
    · exact hq none
  have hg0s : ∑ y : Ω, g0 y = if j = none then q none ω' else 1 := by
    dsimp [g0]; split_ifs with h
    · simp
    · exact hq none
  have hfcs : ∀ k : C, ∑ x : Ω, fc k x = if i = some k then q (some k) ω else 1 := by
    intro k; dsimp [fc]; split_ifs with h
    · simp
    · exact hq (some k)
  have hgcs : ∀ k : C, ∑ y : Ω, gc k y = if j = some k then q (some k) ω' else 1 := by
    intro k; dsimp [gc]; split_ifs with h
    · simp
    · exact hq (some k)
  have hhcs : ∀ k : C, ∑ z : Ω, hc k z = 1 := fun k => hq (some k)
  simp_rw [hf0s, hg0s, hfcs, hgcs, hhcs, mul_one, prod_mul_distrib]
  have hpi : (if i = none then q none ω else 1) *
      (∏ k : C, if i = some k then q (some k) ω else 1) = q i ω := by
    cases i with
    | none => simp
    | some k0 => simp
  have hpj : (if j = none then q none ω' else 1) *
      (∏ k : C, if j = some k then q (some k) ω' else 1) = q j ω' := by
    cases j with
    | none => simp
    | some k0 => simp
  calc
    (if i = none then q none ω else 1) * (if j = none then q none ω' else 1) *
      ((∏ x : C, if i = some x then q (some x) ω else 1) *
        ∏ x : C, if j = some x then q (some x) ω' else 1)
      = ((if i = none then q none ω else 1) *
          ∏ x : C, if i = some x then q (some x) ω else 1) *
        ((if j = none then q none ω' else 1) *
          ∏ x : C, if j = some x then q (some x) ω' else 1) := by ring
    _ = q i ω * q j ω' := by rw [hpi, hpj]

theorem lemma2_latent_mixture_exchangeable {T Ω C : Type*}
    [Fintype T] [Fintype Ω] [DecidableEq Ω] [Fintype C] [DecidableEq C]
    (μ : T → ℚ) (hμ0 : ∀ θ, 0 ≤ μ θ) (hμ1 : ∑ θ : T, μ θ = 1)
    (q : T → Option C → Ω → ℚ)
    (hq0 : ∀ θ i ω, 0 ≤ q θ i ω) (hq1 : ∀ θ i, ∑ ω : Ω, q θ i ω = 1) :
    IsExchangeableLaw (latentJointLaw μ q) ∧
    (∀ i j ω ω', marginalXY (latentJointLaw μ q) i j ω ω' = latentMarginals μ q i j ω ω') := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro t
    refine sum_nonneg fun θ _ => mul_nonneg (hμ0 θ) ?_
    unfold latentFactor
    refine mul_nonneg (mul_nonneg (hq0 θ none t.1) (hq0 θ none t.2.1)) ?_
    exact prod_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (hq0 θ (some k) (t.2.2 k).1) (hq0 θ (some k) (t.2.2 k).2.1))
        (hq0 θ (some k) (t.2.2 k).2.2)
  · unfold latentJointLaw
    rw [sum_comm]
    calc
      ∑ θ : T, ∑ t : JointTuple Ω C, μ θ * latentFactor (q θ) t
        = ∑ θ : T, μ θ * ∑ t : JointTuple Ω C, latentFactor (q θ) t := by
          refine sum_congr rfl fun θ _ => (mul_sum _ _ _).symm
      _ = ∑ θ : T, μ θ * 1 := by
          refine sum_congr rfl fun θ _ => by rw [latentFactor_sum_one (q θ) (hq1 θ)]
      _ = 1 := by simp [hμ1]
  · intro i t
    unfold latentJointLaw
    refine sum_congr rfl fun θ _ => by rw [latentFactor_swapXY]
  · intro k t
    unfold latentJointLaw
    refine sum_congr rfl fun θ _ => by rw [latentFactor_swapYZ]
  · intro i j ω ω'
    unfold marginalXY latentJointLaw latentMarginals
    have hite : ∀ t : JointTuple Ω C,
        (if coordX i t = ω ∧ coordY j t = ω' then ∑ θ : T, μ θ * latentFactor (q θ) t else 0) =
        ∑ θ : T, μ θ * (if coordX i t = ω ∧ coordY j t = ω' then latentFactor (q θ) t else 0) := by
      intro t; split_ifs <;> simp
    simp_rw [hite]
    rw [sum_comm]
    refine sum_congr rfl fun θ _ => ?_
    rw [← mul_sum, latentFactor_marginal (q θ) (hq1 θ) i j ω ω', mul_assoc]

lemma latentMarginals_satisfiesPromise {T Ω C : Type*}
    [Fintype T] [Fintype Ω] [DecidableEq Ω] [Fintype C] [DecidableEq C]
    (μ : T → ℚ) (hμ0 : ∀ θ, 0 ≤ μ θ) (hμ1 : ∑ θ : T, μ θ = 1)
    (q : T → Option C → Ω → ℚ)
    (hq0 : ∀ θ i ω, 0 ≤ q θ i ω) (hq1 : ∀ θ i, ∑ ω : Ω, q θ i ω = 1) :
    SatisfiesPromise (latentMarginals μ q) := by
  have h := lemma2_latent_mixture_exchangeable μ hμ0 hμ1 q hq0 hq1
  exact ⟨latentJointLaw μ q, h.1, fun i j ω ω' => (h.2 i j ω ω').symm⟩

lemma lemma2_A_mat_latent {T Ω C : Type*} [Fintype T] [Fintype Ω]
    (μ : T → ℚ) (q : T → Option C → Ω → ℚ) (s : Ω → Ω → ℝ) (i j : Option C) :
    A_mat (latentMarginals μ q) s i j =
      ∑ θ : T, (μ θ : ℝ) *
        ∑ ω : Ω, ∑ ω' : Ω, (q θ i ω : ℝ) * s ω ω' * (q θ j ω' : ℝ) := by
  unfold A_mat expectedScoreMat realMarginals latentMarginals
  have hcast : ∀ ω ω' : Ω,
      ((∑ θ : T, μ θ * q θ i ω * q θ j ω' : ℚ) : ℝ) * s ω ω' =
      ∑ θ : T, (μ θ : ℝ) * ((q θ i ω : ℝ) * s ω ω' * (q θ j ω' : ℝ)) := by
    intro ω ω'
    push_cast
    rw [sum_mul]
    refine sum_congr rfl fun θ _ => by ring
  simp_rw [hcast]
  calc
    ∑ ω : Ω, ∑ ω' : Ω, ∑ θ : T, (μ θ : ℝ) * ((q θ i ω : ℝ) * s ω ω' * (q θ j ω' : ℝ))
      = ∑ ω : Ω, ∑ θ : T, ∑ ω' : Ω, (μ θ : ℝ) * ((q θ i ω : ℝ) * s ω ω' * (q θ j ω' : ℝ)) := by
        refine sum_congr rfl fun ω _ => sum_comm
    _ = ∑ θ : T, ∑ ω : Ω, ∑ ω' : Ω, (μ θ : ℝ) * ((q θ i ω : ℝ) * s ω ω' * (q θ j ω' : ℝ)) :=
        sum_comm
    _ = ∑ θ : T, (μ θ : ℝ) * ∑ ω : Ω, ∑ ω' : Ω, (q θ i ω : ℝ) * s ω ω' * (q θ j ω' : ℝ) := by
        refine sum_congr rfl fun θ _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun ω _ => (mul_sum _ _ _).symm

theorem lemma2_posSemidef_latent {T Ω C : Type*} [Fintype T] [Fintype Ω] [Fintype C]
    (μ : T → ℚ) (hμ0 : ∀ θ, 0 ≤ μ θ) (q : T → Option C → Ω → ℚ)
    (s : Matrix Ω Ω ℝ) (hs : IsPosSemidef s) :
    IsPosSemidef (A_mat (latentMarginals μ q) s) := by
  constructor
  · intro i j
    rw [lemma2_A_mat_latent, lemma2_A_mat_latent]
    refine sum_congr rfl fun θ _ => ?_
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun ω' _ => sum_congr rfl fun ω _ => by
      rw [hs.1 ω ω']; ring
  · intro u
    let F : T → Option C → Option C → Ω → Ω → ℝ := fun θ i j ω ω' =>
      (u i * (q θ i ω : ℝ)) * s ω ω' * (u j * (q θ j ω' : ℝ))
    have hexpand :
        ∑ i : Option C, ∑ j : Option C, u i * A_mat (latentMarginals μ q) s i j * u j =
        ∑ θ : T, (μ θ : ℝ) *
          ∑ ω : Ω, ∑ ω' : Ω,
            (∑ i : Option C, u i * (q θ i ω : ℝ)) * s ω ω' *
              (∑ j : Option C, u j * (q θ j ω' : ℝ)) := by
      simp_rw [lemma2_A_mat_latent]
      have h1 : ∀ i j : Option C,
          u i * (∑ θ : T, (μ θ : ℝ) * ∑ ω : Ω, ∑ ω' : Ω,
              (q θ i ω : ℝ) * s ω ω' * (q θ j ω' : ℝ)) * u j =
          ∑ θ : T, (μ θ : ℝ) * ∑ ω : Ω, ∑ ω' : Ω, F θ i j ω ω' := by
        intro i j
        rw [mul_sum, sum_mul]
        refine sum_congr rfl fun θ _ => ?_
        have hpull : u i * ((μ θ : ℝ) * ∑ ω : Ω, ∑ ω' : Ω,
            (q θ i ω : ℝ) * s ω ω' * (q θ j ω' : ℝ)) * u j =
            (μ θ : ℝ) * (u i * (∑ ω : Ω, ∑ ω' : Ω,
              (q θ i ω : ℝ) * s ω ω' * (q θ j ω' : ℝ)) * u j) := by ring
        rw [hpull, mul_sum, sum_mul]
        congr 1; refine sum_congr rfl fun ω _ => ?_
        rw [mul_sum, sum_mul]
        refine sum_congr rfl fun ω' _ => by dsimp only [F]; ring
      simp_rw [h1]
      trans ∑ θ : T, ∑ i : Option C, ∑ j : Option C,
          (μ θ : ℝ) * ∑ ω : Ω, ∑ ω' : Ω, F θ i j ω ω'
      · calc
          ∑ i : Option C, ∑ j : Option C, ∑ θ : T, (μ θ : ℝ) * ∑ ω : Ω, ∑ ω' : Ω, F θ i j ω ω'
            = ∑ i : Option C, ∑ θ : T, ∑ j : Option C, (μ θ : ℝ) * ∑ ω : Ω, ∑ ω' : Ω, F θ i j ω ω' :=
              sum_congr rfl fun _ _ => sum_comm
          _ = _ := sum_comm
      · refine sum_congr rfl fun θ _ => ?_
        simp_rw [← mul_sum]
        congr 1
        have hswap : ∑ i : Option C, ∑ j : Option C, ∑ ω : Ω, ∑ ω' : Ω, F θ i j ω ω' =
            ∑ ω : Ω, ∑ ω' : Ω, ∑ i : Option C, ∑ j : Option C, F θ i j ω ω' := by
          calc
            ∑ i : Option C, ∑ j : Option C, ∑ ω : Ω, ∑ ω' : Ω, F θ i j ω ω'
              = ∑ i : Option C, ∑ ω : Ω, ∑ j : Option C, ∑ ω' : Ω, F θ i j ω ω' :=
                sum_congr rfl fun _ _ => sum_comm
            _ = ∑ ω : Ω, ∑ i : Option C, ∑ j : Option C, ∑ ω' : Ω, F θ i j ω ω' := sum_comm
            _ = ∑ ω : Ω, ∑ i : Option C, ∑ ω' : Ω, ∑ j : Option C, F θ i j ω ω' :=
                sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
            _ = _ := sum_congr rfl fun _ _ => sum_comm
        rw [hswap]
        refine sum_congr rfl fun ω _ => sum_congr rfl fun ω' _ => ?_
        dsimp only [F]; simp_rw [sum_mul, mul_sum]
    rw [hexpand]
    exact sum_nonneg fun θ _ => mul_nonneg (by exact_mod_cast hμ0 θ)
      (hs.2 (fun ω => ∑ i : Option C, u i * (q θ i ω : ℝ)))

lemma isPosSemidef_diagonal {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (d : Ω → ℝ) (hd : ∀ ω, 0 ≤ d ω) :
    IsPosSemidef (fun ω ω' : Ω => if ω = ω' then d ω else 0) := by
  constructor
  · intro ω ω'
    by_cases h : ω = ω'
    · subst h; simp
    · simp [h, Ne.symm h]
  · intro u
    have hsum :
        ∑ ω : Ω, ∑ ω' : Ω, u ω * (if ω = ω' then d ω else 0) * u ω' =
        ∑ ω : Ω, d ω * (u ω) ^ 2 := by
      refine sum_congr rfl fun ω _ => ?_
      have hinner : ∀ ω' : Ω,
          u ω * (if ω = ω' then d ω else 0) * u ω' =
          if ω' = ω then d ω * (u ω) ^ 2 else 0 := by
        intro ω'
        by_cases h : ω' = ω
        · subst h; simp only [↓reduceIte]; ring
        · simp [h, Ne.symm h]
      simp_rw [hinner]
      simp
    rw [hsum]
    exact sum_nonneg fun ω _ => mul_nonneg (hd ω) (sq_nonneg (u ω))

-- Section 4: Lemma 3 (Asymmetric Binary World)

def quad2 (α β γ u1 u2 v1 v2 : ℝ) : ℝ :=
  u1 * (α * v1 + γ * v2) + u2 * (γ * v1 + β * v2)

def asymWorldMat {C : Type*} (α β γ : ℝ) (lam : Option C → ℝ) :
    Matrix (Option C) (Option C) ℝ :=
  fun i j => quad2 α β γ (1 - lam i) (lam i) (1 - lam j) (lam j)

lemma contrast_bounds {α β γ : ℝ}
    (hα : 0 ≤ α ∧ α ≤ 1) (hβ : 0 ≤ β ∧ β ≤ 1) (hγ : 0 ≤ γ ∧ γ ≤ 1) :
    -2 ≤ α - 2 * γ + β ∧ α - 2 * γ + β ≤ 2 := by
  constructor <;> linarith

lemma lemma3_asym_B {C : Type*} (α β γ : ℝ) (lam : Option C → ℝ) (h0 : lam none = 0)
    (i j : C) :
    BOfMat (asymWorldMat α β γ lam) i j =
      lam (some i) * lam (some j) * (α - 2 * γ + β) := by
  unfold BOfMat asymWorldMat quad2
  rw [h0]
  ring

lemma lemma3_asym_diff {C : Type*} (α β γ : ℝ) (lam : Option C → ℝ) (h0 : lam none = 0)
    (i : C) :
    asymWorldMat α β γ lam (some i) none - asymWorldMat α β γ lam (some i) (some i) =
      lam (some i) * (1 - lam (some i)) * (α - γ) + (lam (some i)) ^ 2 * (γ - β) := by
  unfold asymWorldMat quad2
  rw [h0]
  ring

lemma lemma3_asym_diff_eye {C : Type*} (lam : Option C → ℝ) (h0 : lam none = 0) (i : C) :
    asymWorldMat 1 1 0 lam (some i) none - asymWorldMat 1 1 0 lam (some i) (some i) =
      lam (some i) * (1 - 2 * lam (some i)) := by
  rw [lemma3_asym_diff 1 1 0 lam h0 i]
  ring

lemma lemma3_asym_combined_eq {C : Type*} [Fintype C]
    (α β γ : ℝ) (lam : Option C → ℝ) (h0 : lam none = 0) (r : C → ℝ) (i : C) :
    (∑ j : C, r j * BOfMat (asymWorldMat α β γ lam) i j) +
      (asymWorldMat α β γ lam (some i) none - asymWorldMat α β γ lam (some i) (some i)) =
    lam (some i) *
      (((∑ j : C, r j * lam (some j)) + 1 - lam (some i)) * α +
       ((∑ j : C, r j * lam (some j)) - lam (some i)) * β -
       (2 * (∑ j : C, r j * lam (some j)) + 1 - 2 * lam (some i)) * γ) := by
  simp_rw [lemma3_asym_B α β γ lam h0]
  rw [lemma3_asym_diff α β γ lam h0]
  have hsum :
      ∑ j : C, r j * (lam (some i) * lam (some j) * (α - 2 * γ + β)) =
      lam (some i) * (∑ j : C, r j * lam (some j)) * (α - 2 * γ + β) := by
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun j _ => by ring
  rw [hsum]
  ring

theorem lemma3_asym_combined_le_7_25 {C : Type*} [Fintype C]
    {α β γ : ℝ} (hα : 0 ≤ α ∧ α ≤ 1) (hβ : 0 ≤ β ∧ β ≤ 1) (hγ : 0 ≤ γ ∧ γ ≤ 1)
    {lam : Option C → ℝ} (h0 : lam none = 0)
    {r : C → ℝ} (hr : IsAuditDist r)
    {i : C} (hi : lam (some i) = 1 / 5)
    (hlam : ∀ j : C, 0 ≤ lam (some j) ∧ lam (some j) ≤ 2 / 5) :
    (∑ j : C, r j * BOfMat (asymWorldMat α β γ lam) i j) +
      (asymWorldMat α β γ lam (some i) none - asymWorldMat α β γ lam (some i) (some i)) ≤
      7 / 25 := by
  rw [lemma3_asym_combined_eq α β γ lam h0 r i, hi]
  set Dr : ℝ := ∑ j : C, r j * lam (some j)
  have hDr0 : 0 ≤ Dr := sum_nonneg fun j _ => mul_nonneg (hr.1 j) (hlam j).1
  have hDr1 : Dr ≤ 2 / 5 := by
    calc
      Dr ≤ ∑ j : C, r j * (2 / 5 : ℝ) :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hlam j).2 (hr.1 j)
      _ = (∑ j : C, r j) * (2 / 5 : ℝ) := (sum_mul _ _ _).symm
      _ = 2 / 5 := by rw [hr.2, one_mul]
  have h1 : (Dr + 1 - 1 / 5) * α ≤ Dr + 1 - 1 / 5 := by nlinarith
  have h3 : 0 ≤ (2 * Dr + 1 - 2 * (1 / 5)) * γ := by nlinarith
  by_cases hD : (1 / 5 : ℝ) ≤ Dr
  · have h2 : (Dr - 1 / 5) * β ≤ Dr - 1 / 5 := by nlinarith
    linarith
  · have h2 : (Dr - 1 / 5) * β ≤ 0 := by nlinarith
    linarith

-- Section 5: Lemma 4 (Symmetric Fair-Coin Binary World)

def symWorldMat {C : Type*} (α β γ : ℝ) (Δ : Option C → ℝ) :
    Matrix (Option C) (Option C) ℝ :=
  fun i j =>
    (1 / 2 : ℝ) * quad2 α β γ (1 / 2 + Δ i) (1 / 2 - Δ i) (1 / 2 + Δ j) (1 / 2 - Δ j) +
    (1 / 2 : ℝ) * quad2 α β γ (1 / 2 - Δ i) (1 / 2 + Δ i) (1 / 2 - Δ j) (1 / 2 + Δ j)

lemma lemma4_sym_eq {C : Type*} (α β γ : ℝ) (Δ : Option C → ℝ) (i j : Option C) :
    symWorldMat α β γ Δ i j = (α + 2 * γ + β) / 4 + Δ i * Δ j * (α - 2 * γ + β) := by
  unfold symWorldMat quad2
  ring

lemma lemma4_sym_B {C : Type*} (α β γ : ℝ) (Δ : Option C → ℝ) (h0 : Δ none = 0) (i j : C) :
    BOfMat (symWorldMat α β γ Δ) i j = Δ (some i) * Δ (some j) * (α - 2 * γ + β) := by
  unfold BOfMat
  simp_rw [lemma4_sym_eq]
  rw [h0]
  ring

lemma lemma4_sym_diff {C : Type*} (α β γ : ℝ) (Δ : Option C → ℝ) (h0 : Δ none = 0) (i : C) :
    symWorldMat α β γ Δ (some i) none - symWorldMat α β γ Δ (some i) (some i) =
      -(Δ (some i)) ^ 2 * (α - 2 * γ + β) := by
  simp_rw [lemma4_sym_eq]
  rw [h0]
  ring

-- Section 6: Undirected Graphs, Cliques, and Instance Types for I(G, k)

structure UndirectedGraph (n : ℕ) where
  adj : Fin n → Fin n → Prop
  symm : ∀ u v, adj u v → adj v u
  loopless : ∀ u, ¬ adj u u
  decAdj : DecidableRel adj

instance {n : ℕ} (G : UndirectedGraph n) : DecidableRel G.adj := G.decAdj

def IsClique {n : ℕ} (G : UndirectedGraph n) (K : Finset (Fin n)) : Prop :=
  ∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.adj a b

def HasClique {n : ℕ} (G : UndirectedGraph n) (k : ℕ) : Prop :=
  ∃ K : Finset (Fin n), IsClique G K ∧ K.card = k

abbrev NonEdge {n : ℕ} (G : UndirectedGraph n) :=
  { p : Fin n × Fin n // p.1 < p.2 ∧ ¬ G.adj p.1 p.2 }

def NonEdge.mem {n : ℕ} {G : UndirectedGraph n} (v : Fin n) (e : NonEdge G) : Prop :=
  v = e.1.1 ∨ v = e.1.2

instance {n : ℕ} {G : UndirectedGraph n} (v : Fin n) (e : NonEdge G) : Decidable (e.mem v) := by
  unfold NonEdge.mem; infer_instance

lemma NonEdge.fst_ne_snd {n : ℕ} {G : UndirectedGraph n} (e : NonEdge G) : e.1.1 ≠ e.1.2 :=
  ne_of_lt e.2.1

lemma NonEdge.card_mem {n : ℕ} {G : UndirectedGraph n} (e : NonEdge G) :
    (Finset.univ.filter (fun v : Fin n => e.mem v)).card = 2 := by
  have hset : Finset.univ.filter (fun v : Fin n => e.mem v) = ({e.1.1, e.1.2} : Finset (Fin n)) := by
    ext v; simp [NonEdge.mem]
  rw [hset, card_pair e.fst_ne_snd]

lemma card_nonEdge_le {n : ℕ} (G : UndirectedGraph n) :
    Fintype.card (NonEdge G) ≤ n * (n - 1) / 2 := by
  have h2 : 2 * Fintype.card (NonEdge G) ≤ n * (n - 1) := by
    let f : NonEdge G ⊕ NonEdge G → { p : Fin n × Fin n // p.1 ≠ p.2 } := fun x =>
      match x with
      | Sum.inl e => ⟨(e.1.1, e.1.2), ne_of_lt e.2.1⟩
      | Sum.inr e => ⟨(e.1.2, e.1.1), ne_of_gt e.2.1⟩
    have hf : Function.Injective f := by
      intro x y hxy
      cases x with
      | inl e1 =>
        cases y with
        | inl e2 =>
          dsimp [f] at hxy
          have h1 : (e1.1.1, e1.1.2) = (e2.1.1, e2.1.2) := Subtype.mk.inj hxy
          exact congrArg Sum.inl (Subtype.ext (Prod.ext (congrArg Prod.fst h1) (congrArg Prod.snd h1)))
        | inr e2 =>
          dsimp [f] at hxy
          have h1 : (e1.1.1, e1.1.2) = (e2.1.2, e2.1.1) := Subtype.mk.inj hxy
          have ha : e1.1.1 = e2.1.2 := congrArg Prod.fst h1
          have hb : e1.1.2 = e2.1.1 := congrArg Prod.snd h1
          exact absurd (lt_trans e1.2.1 (by rw [hb]; exact e2.2.1)) (by rw [ha]; exact lt_irrefl _)
      | inr e1 =>
        cases y with
        | inl e2 =>
          dsimp [f] at hxy
          have h1 : (e1.1.2, e1.1.1) = (e2.1.1, e2.1.2) := Subtype.mk.inj hxy
          have ha : e1.1.2 = e2.1.1 := congrArg Prod.fst h1
          have hb : e1.1.1 = e2.1.2 := congrArg Prod.snd h1
          exact absurd (lt_trans e1.2.1 (by rw [ha]; exact e2.2.1)) (by rw [hb]; exact lt_irrefl _)
        | inr e2 =>
          dsimp [f] at hxy
          have h1 : (e1.1.2, e1.1.1) = (e2.1.2, e2.1.1) := Subtype.mk.inj hxy
          exact congrArg Sum.inr (Subtype.ext (Prod.ext (congrArg Prod.snd h1) (congrArg Prod.fst h1)))
    have hcard_le := Fintype.card_le_of_injective f hf
    rw [Fintype.card_sum] at hcard_le
    have hdiag : Fintype.card { p : Fin n × Fin n // p.1 ≠ p.2 } + n = n * n := by
      have hpart : Fintype.card { p : Fin n × Fin n // p.1 ≠ p.2 } =
          Fintype.card (Fin n × Fin n) - Fintype.card { p : Fin n × Fin n // p.1 = p.2 } :=
        Fintype.card_subtype_compl (fun p : Fin n × Fin n => p.1 = p.2)
      have heq : Fintype.card { p : Fin n × Fin n // p.1 = p.2 } = n := by
        let e : Fin n ≃ { p : Fin n × Fin n // p.1 = p.2 } :=
          ⟨fun v => ⟨(v, v), rfl⟩, fun p => p.1.1, fun _ => rfl,
           fun p => Subtype.ext (Prod.ext rfl p.2)⟩
        rw [← Fintype.card_congr e, Fintype.card_fin]
      rw [Fintype.card_prod, Fintype.card_fin, heq] at hpart
      have hle : n ≤ n * n := by nlinarith
      omega
    have hmul : n * (n - 1) + n = n * n := by
      cases n with
      | zero => simp
      | succ m =>
        have : (m + 1) * m + (m + 1) = (m + 1) * (m + 1) := by ring
        simpa using this
    omega
  omega

inductive CheapSrc {n : ℕ} (G : UndirectedGraph n)
  | vertex (v : Fin n)
  | cap (u : Fin n)
  | nonEdge (e : NonEdge G)
  | obj
  deriving DecidableEq

def cheapSrcEquiv {n : ℕ} (G : UndirectedGraph n) :
    CheapSrc G ≃ (Fin n ⊕ Fin n ⊕ NonEdge G ⊕ Unit) where
  toFun
    | .vertex v => Sum.inl v
    | .cap u => Sum.inr (Sum.inl u)
    | .nonEdge e => Sum.inr (Sum.inr (Sum.inl e))
    | .obj => Sum.inr (Sum.inr (Sum.inr ()))
  invFun
    | Sum.inl v => .vertex v
    | Sum.inr (Sum.inl u) => .cap u
    | Sum.inr (Sum.inr (Sum.inl e)) => .nonEdge e
    | Sum.inr (Sum.inr (Sum.inr ())) => .obj
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with v | u | e | u <;> rfl

instance {n : ℕ} (G : UndirectedGraph n) : Fintype (CheapSrc G) :=
  Fintype.ofEquiv _ (cheapSrcEquiv G).symm

instance {n : ℕ} (G : UndirectedGraph n) : Nonempty (CheapSrc G) := ⟨.obj⟩

lemma card_cheapSrc {n : ℕ} (G : UndirectedGraph n) :
    Fintype.card (CheapSrc G) = 2 * n + Fintype.card (NonEdge G) + 1 := by
  rw [Fintype.card_congr (cheapSrcEquiv G)]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  omega

lemma two_mul_card_cheapSrc_le {n : ℕ} (G : UndirectedGraph n) :
    2 * Fintype.card (CheapSrc G) ≤ n ^ 2 + 3 * n + 2 := by
  rw [card_cheapSrc]
  have hne := card_nonEdge_le G
  have h2 : 2 * (n * (n - 1) / 2) ≤ n * (n - 1) := Nat.mul_div_le _ _
  have hsq : n * (n - 1) + n = n ^ 2 := by
    cases n with
    | zero => simp
    | succ m =>
      have : (m + 1) * m + (m + 1) = (m + 1) ^ 2 := by ring
      simpa using this
  omega

lemma sum_cheapSrc {n : ℕ} {G : UndirectedGraph n} {M : Type*} [AddCommMonoid M]
    (f : CheapSrc G → M) :
    ∑ i : CheapSrc G, f i =
      (∑ v : Fin n, f (.vertex v)) + (∑ u : Fin n, f (.cap u)) +
      (∑ e : NonEdge G, f (.nonEdge e)) + f .obj := by
  rw [Fintype.sum_equiv (cheapSrcEquiv G) f (fun x => f ((cheapSrcEquiv G).symm x))
      (fun x => by simp)]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, cheapSrcEquiv, Equiv.coe_fn_symm_mk]
  abel

inductive World (n : ℕ)
  | guard
  | cap (u : Fin n)
  | var (v : Fin n)
  deriving DecidableEq

def worldEquiv (n : ℕ) : World n ≃ (Unit ⊕ Fin n ⊕ Fin n) where
  toFun
    | .guard => Sum.inl ()
    | .cap u => Sum.inr (Sum.inl u)
    | .var v => Sum.inr (Sum.inr v)
  invFun
    | Sum.inl () => .guard
    | Sum.inr (Sum.inl u) => .cap u
    | Sum.inr (Sum.inr v) => .var v
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with u | u | v <;> rfl

instance (n : ℕ) : Fintype (World n) := Fintype.ofEquiv _ (worldEquiv n).symm

lemma card_world (n : ℕ) : Fintype.card (World n) = 1 + 2 * n := by
  rw [Fintype.card_congr (worldEquiv n)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  omega

abbrev Alphabet (n : ℕ) := World n × Bool

lemma card_alphabet (n : ℕ) : Fintype.card (Alphabet n) = 4 * n + 2 := by
  rw [Fintype.card_prod, card_world, Fintype.card_bool]
  omega

inductive LatentState (n : ℕ)
  | guard
  | cap (u : Fin n)
  | var (v : Fin n) (sign : Bool)
  deriving DecidableEq

def latentStateEquiv (n : ℕ) : LatentState n ≃ (Unit ⊕ Fin n ⊕ (Fin n × Bool)) where
  toFun
    | .guard => Sum.inl ()
    | .cap u => Sum.inr (Sum.inl u)
    | .var v s => Sum.inr (Sum.inr (v, s))
  invFun
    | Sum.inl () => .guard
    | Sum.inr (Sum.inl u) => .cap u
    | Sum.inr (Sum.inr (v, s)) => .var v s
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with u | u | ⟨v, s⟩ <;> rfl

instance (n : ℕ) : Fintype (LatentState n) := Fintype.ofEquiv _ (latentStateEquiv n).symm

lemma card_latentState (n : ℕ) : Fintype.card (LatentState n) = 3 * n + 1 := by
  rw [Fintype.card_congr (latentStateEquiv n)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]
  omega

lemma sum_latentState {n : ℕ} {M : Type*} [AddCommMonoid M] (f : LatentState n → M) :
    ∑ θ : LatentState n, f θ =
      f .guard + (∑ u : Fin n, f (.cap u)) +
      (∑ v : Fin n, (f (.var v true) + f (.var v false))) := by
  rw [Fintype.sum_equiv (latentStateEquiv n) f (fun x => f ((latentStateEquiv n).symm x))
      (fun x => by simp)]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type,
    Fintype.sum_bool, latentStateEquiv, Equiv.coe_fn_symm_mk]
  abel

-- Section 7: Exact Rational Parameters and Lemma 5

def rhoQ : ℚ := 1 / 2
def alphaQ : ℚ := 1 / 40
def betaQ (n : ℕ) : ℚ := 1 / (40 * (n : ℚ))

def piVarTilde : ℚ := 1

def piGTilde (n k : ℕ) : ℚ :=
  (50 / 3) * (rhoQ ^ 2 + (k : ℚ) * (betaQ n) ^ 2)

def piCapTilde (n k : ℕ) : ℚ :=
  (6 * (k : ℚ) / ((k : ℚ) - 1)) * (rhoQ ^ 2 + (k : ℚ) * (betaQ n) ^ 2)

def ZParam (n k : ℕ) : ℚ :=
  piGTilde n k + (n : ℚ) * piCapTilde n k + (n : ℚ) * piVarTilde

def piG (n k : ℕ) : ℚ := piGTilde n k / ZParam n k
def piCap (n k : ℕ) : ℚ := piCapTilde n k / ZParam n k
def piVar (n k : ℕ) : ℚ := 1 / ZParam n k

def TYesQ (n k : ℕ) : ℚ := (4 / 25) * piG n k + 2 * piVar n k * alphaQ * betaQ n
def DeltaQ (n k : ℕ) : ℚ := piVar n k * alphaQ * betaQ n / (k : ℚ)

lemma rho_add_k_beta_sq_pos {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k) :
    0 < rhoQ ^ 2 + (k : ℚ) * (betaQ n) ^ 2 := by
  have hnQ : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hkQ : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  unfold rhoQ betaQ
  positivity

lemma piGTilde_pos {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k) : 0 < piGTilde n k := by
  unfold piGTilde
  have h := rho_add_k_beta_sq_pos hn hk
  positivity

lemma piCapTilde_pos {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k) : 0 < piCapTilde n k := by
  unfold piCapTilde
  have hkQ : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hk1 : (0 : ℚ) < (k : ℚ) - 1 := by linarith
  have h := rho_add_k_beta_sq_pos hn hk
  positivity

lemma ZParam_pos {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k) : 0 < ZParam n k := by
  unfold ZParam piVarTilde
  have hnQ : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hG := piGTilde_pos hn hk
  have hC := piCapTilde_pos hn hk
  nlinarith

lemma lemma5_part1 {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k) :
    0 < piG n k ∧ 0 < piCap n k ∧ 0 < piVar n k ∧
    piG n k + (n : ℚ) * piCap n k + (n : ℚ) * piVar n k = 1 := by
  have hZ := ZParam_pos hn hk
  have hG := piGTilde_pos hn hk
  have hC := piCapTilde_pos hn hk
  refine ⟨div_pos hG hZ, div_pos hC hZ, div_pos one_pos hZ, ?_⟩
  unfold piG piCap piVar
  have hZne : ZParam n k ≠ 0 := ne_of_gt hZ
  have hZeq : ZParam n k = piGTilde n k + (n : ℚ) * piCapTilde n k + (n : ℚ) * 1 := rfl
  field_simp [hZne]
  linarith

lemma lemma5_part2 {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k) :
    (3 / 25 : ℚ) * piG n k = 2 * piVar n k * (rhoQ ^ 2 + (k : ℚ) * (betaQ n) ^ 2) ∧
    (2 / 9 : ℚ) * piCap n k * (1 - 1 / (k : ℚ)) = (2 / 25 : ℚ) * piG n k := by
  have hZne : ZParam n k ≠ 0 := ne_of_gt (ZParam_pos hn hk)
  have hkQ : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hkne : (k : ℚ) ≠ 0 := by linarith
  have hk1ne : (k : ℚ) - 1 ≠ 0 := by linarith
  constructor
  · unfold piG piVar piGTilde
    field_simp [hZne]
    ring
  · unfold piCap piG piCapTilde piGTilde
    field_simp [hZne, hkne, hk1ne]
    ring

lemma lemma5_part3 {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k) :
    (1 / 3 : ℚ) * piVar n k < (2 / 25 : ℚ) * piG n k ∧
    (1 / 3 : ℚ) * piVar n k < (2 / 9 : ℚ) * piCap n k := by
  have h1 := (lemma5_part1 hn hk).2.2.1
  have h2 := lemma5_part2 hn hk
  have hnQ : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hkQ : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hkb : (0 : ℚ) < (k : ℚ) * (betaQ n) ^ 2 := by unfold betaQ; positivity
  have hG : (1 / 3 : ℚ) * piVar n k < (2 / 25 : ℚ) * piG n k := by
    have heq : (2 / 25 : ℚ) * piG n k = (4 / 3 : ℚ) * piVar n k * (rhoQ ^ 2 + (k : ℚ) * (betaQ n) ^ 2) := by
      linarith [h2.1]
    rw [heq]
    unfold rhoQ
    nlinarith
  have hC : (1 / 3 : ℚ) * piVar n k < (2 / 9 : ℚ) * piCap n k := by
    have hposC : 0 < piCap n k := (lemma5_part1 hn hk).2.1
    have hlt : (2 / 9 : ℚ) * piCap n k * (1 - 1 / (k : ℚ)) < (2 / 9 : ℚ) * piCap n k := by
      have hdiv : (0 : ℚ) < 1 / (k : ℚ) := by positivity
      nlinarith
    linarith [h2.2]
  exact ⟨hG, hC⟩

lemma lemma5_part4 {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n - 1) :
    ZParam n k < 6 * (n : ℚ) ∧
    1 / (6 * (n : ℚ)) < piVar n k ∧
    1 / (9600 * (n : ℚ) ^ 2 * (k : ℚ)) < DeltaQ n k ∧
    1 / (9600 * (n : ℚ) ^ 3) < DeltaQ n k := by
  have hnQ : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hkQ : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hknQ : (k : ℚ) < (n : ℚ) := by
    have : k < n := by omega
    exact_mod_cast this
  have hZpos := ZParam_pos hn hk
  have hbase : rhoQ ^ 2 + (k : ℚ) * (betaQ n) ^ 2 < 13 / 50 := by
    unfold rhoQ betaQ
    have h1 : (k : ℚ) * (1 / (40 * (n : ℚ))) ^ 2 < 1 / 4800 := by
      have hden : (0 : ℚ) < 1600 * (n : ℚ) ^ 2 := by positivity
      rw [show (k : ℚ) * (1 / (40 * (n : ℚ))) ^ 2 = (k : ℚ) / (1600 * (n : ℚ) ^ 2) by ring]
      rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℚ) < 4800)]
      nlinarith
    linarith
  have hpiG : piGTilde n k < 5 := by
    unfold piGTilde; linarith
  have hpiCap : piCapTilde n k < 16 / 5 := by
    unfold piCapTilde
    have hk1pos : (0 : ℚ) < (k : ℚ) - 1 := by linarith
    have hfrac : 6 * (k : ℚ) / ((k : ℚ) - 1) ≤ 12 := by
      rw [div_le_iff₀ hk1pos]; linarith
    have hbpos := rho_add_k_beta_sq_pos hn hk
    nlinarith
  have hZlt : ZParam n k < 6 * (n : ℚ) := by
    unfold ZParam piVarTilde
    nlinarith
  have hpiVar : 1 / (6 * (n : ℚ)) < piVar n k := by
    unfold piVar
    exact one_div_lt_one_div_of_lt hZpos hZlt
  have hDelta1 : 1 / (9600 * (n : ℚ) ^ 2 * (k : ℚ)) < DeltaQ n k := by
    unfold DeltaQ alphaQ betaQ
    have h1 : (1 / (6 * (n : ℚ))) * (1 / 40) * (1 / (40 * (n : ℚ))) / (k : ℚ) =
        1 / (9600 * (n : ℚ) ^ 2 * (k : ℚ)) := by
      have hnne : (n : ℚ) ≠ 0 := by linarith
      have hkne : (k : ℚ) ≠ 0 := by linarith
      field_simp [hnne, hkne]; ring
    rw [← h1]
    have hfac : (0 : ℚ) < (1 / 40 : ℚ) * (1 / (40 * (n : ℚ))) := by positivity
    exact div_lt_div_of_pos_right (by nlinarith) (by positivity)
  have hDelta2 : 1 / (9600 * (n : ℚ) ^ 3) < DeltaQ n k := by
    have hlt : 1 / (9600 * (n : ℚ) ^ 3) < 1 / (9600 * (n : ℚ) ^ 2 * (k : ℚ)) := by
      apply one_div_lt_one_div_of_lt
      · positivity
      · have hn2 : (0 : ℚ) < (n : ℚ) ^ 2 := by positivity
        nlinarith
    linarith
  exact ⟨hZlt, hpiVar, hDelta1, hDelta2⟩

lemma lemma5_part5 {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k) :
    (0 < TYesQ n k ∧ TYesQ n k < 1) ∧ (0 < DeltaQ n k ∧ DeltaQ n k < 1) := by
  have h1 := lemma5_part1 hn hk
  have hnQ : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hkQ : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hpiG_lt : piG n k < 1 := by nlinarith
  have hpiVar_lt : piVar n k < 1 := by nlinarith
  have hab_pos : (0 : ℚ) < alphaQ * betaQ n := by unfold alphaQ betaQ; positivity
  have hab_le : alphaQ * betaQ n ≤ 1 / 4800 := by
    unfold alphaQ betaQ
    have hden : (0 : ℚ) < 1600 * (n : ℚ) := by positivity
    rw [show (1 / 40 : ℚ) * (1 / (40 * (n : ℚ))) = 1 / (1600 * (n : ℚ)) by ring]
    rw [div_le_div_iff₀ hden (by norm_num : (0 : ℚ) < 4800)]
    linarith
  constructor
  · unfold TYesQ
    constructor
    · nlinarith
    · nlinarith
  · unfold DeltaQ
    constructor
    · exact div_pos (mul_pos (mul_pos h1.2.2.1 (by unfold alphaQ; norm_num))
        (by unfold betaQ; positivity)) (by linarith)
    · rw [div_lt_one (by linarith)]
      nlinarith

-- Section 8: Explicit Latent-Mixture Instance I(G, k) and Lemma 6

def muRed (n k : ℕ) : LatentState n → ℚ
  | .guard => piG n k
  | .cap _ => piCap n k
  | .var _ _ => (1 / 2) * piVar n k

def deltaG {n : ℕ} {G : UndirectedGraph n} : Option (CheapSrc G) → ℚ
  | none => 0
  | some (.vertex _) => 2 / 5
  | some (.cap _) => 1 / 10
  | some (.nonEdge _) => 1 / 5
  | some .obj => 1 / 5

def gammaCap {n : ℕ} {G : UndirectedGraph n} (u : Fin n) : Option (CheapSrc G) → ℚ
  | some (.vertex v) => if v ≠ u then 1 / 3 else 0
  | some (.cap u') => if u' = u then 1 / 3 else 0
  | _ => 0

def DeltaVar {n : ℕ} {G : UndirectedGraph n} (v : Fin n) : Option (CheapSrc G) → ℚ
  | none => 0
  | some (.vertex u) => if u = v then alphaQ else 0
  | some (.cap _) => betaQ n
  | some .obj => betaQ n
  | some (.nonEdge e) => if e.mem v then rhoQ else betaQ n

def qRed {n : ℕ} (G : UndirectedGraph n) :
    LatentState n → Option (CheapSrc G) → Alphabet n → ℚ
  | .guard, i, (w, b) =>
      if w = .guard then (if b then deltaG i else 1 - deltaG i) else 0
  | .cap u, i, (w, b) =>
      if w = .cap u then (if b then gammaCap u i else 1 - gammaCap u i) else 0
  | .var v sign, i, (w, b) =>
      let sgn : ℚ := if sign then 1 else -1
      if w = .var v then
        (if b then 1 / 2 - sgn * DeltaVar v i else 1 / 2 + sgn * DeltaVar v i)
      else 0

def redMarginals {n : ℕ} (G : UndirectedGraph n) (k : ℕ) :
    Option (CheapSrc G) → Option (CheapSrc G) → Alphabet n → Alphabet n → ℚ :=
  latentMarginals (muRed n k) (qRed G)

lemma muRed_nonneg {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k) (θ : LatentState n) :
    0 ≤ muRed n k θ := by
  have h := lemma5_part1 hn hk
  cases θ with
  | guard => exact le_of_lt h.1
  | cap _ => exact le_of_lt h.2.1
  | var _ _ => unfold muRed; linarith [h.2.2.1]

lemma muRed_sum_one {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k) :
    ∑ θ : LatentState n, muRed n k θ = 1 := by
  rw [sum_latentState]
  simp only [muRed, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h := (lemma5_part1 hn hk).2.2.2
  linarith

lemma deltaG_bounds {n : ℕ} {G : UndirectedGraph n} (i : Option (CheapSrc G)) :
    0 ≤ deltaG i ∧ deltaG i ≤ 2 / 5 := by
  cases i with
  | none => norm_num [deltaG]
  | some c => cases c <;> norm_num [deltaG]

lemma gammaCap_bounds {n : ℕ} {G : UndirectedGraph n} (u : Fin n) (i : Option (CheapSrc G)) :
    0 ≤ gammaCap u i ∧ gammaCap u i ≤ 1 / 3 := by
  cases i with
  | none => norm_num [gammaCap]
  | some c =>
    cases c <;> simp only [gammaCap]
    · split_ifs <;> norm_num
    · split_ifs <;> norm_num
    · norm_num
    · norm_num

lemma DeltaVar_bounds {n : ℕ} {G : UndirectedGraph n} (hn : 3 ≤ n)
    (v : Fin n) (i : Option (CheapSrc G)) :
    0 ≤ DeltaVar v i ∧ DeltaVar v i ≤ 1 / 2 := by
  have hnQ : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hbeta0 : (0 : ℚ) ≤ betaQ n := by unfold betaQ; positivity
  have hbeta1 : betaQ n ≤ 1 / 2 := by
    unfold betaQ
    rw [div_le_iff₀ (by positivity)]
    linarith
  cases i with
  | none => norm_num [DeltaVar]
  | some c =>
    cases c <;> simp only [DeltaVar]
    · split_ifs <;> norm_num [alphaQ]
    · exact ⟨hbeta0, hbeta1⟩
    · split_ifs
      · norm_num [rhoQ]
      · exact ⟨hbeta0, hbeta1⟩
    · exact ⟨hbeta0, hbeta1⟩

lemma qRed_nonneg {n : ℕ} (G : UndirectedGraph n) (hn : 3 ≤ n)
    (θ : LatentState n) (i : Option (CheapSrc G)) (ω : Alphabet n) :
    0 ≤ qRed G θ i ω := by
  rcases ω with ⟨w, b⟩
  cases θ with
  | guard =>
    have hd := deltaG_bounds i
    dsimp [qRed]; split_ifs <;> linarith
  | cap u =>
    have hg := gammaCap_bounds u i
    dsimp [qRed]; split_ifs <;> linarith
  | var v sign =>
    have hD := DeltaVar_bounds hn v i
    dsimp [qRed]
    cases sign <;> split_ifs <;> linarith

lemma qRed_sum_one {n : ℕ} (G : UndirectedGraph n)
    (θ : LatentState n) (i : Option (CheapSrc G)) :
    ∑ ω : Alphabet n, qRed G θ i ω = 1 := by
  rw [Fintype.sum_prod_type]
  cases θ with
  | guard =>
    have h1 : ∀ w : World n, (∑ b : Bool, qRed G .guard i (w, b)) = if w = .guard then 1 else 0 := by
      intro w; rw [Fintype.sum_bool]; dsimp [qRed]; split_ifs <;> ring
    simp_rw [h1]; simp
  | cap u =>
    have h1 : ∀ w : World n, (∑ b : Bool, qRed G (.cap u) i (w, b)) = if w = .cap u then 1 else 0 := by
      intro w; rw [Fintype.sum_bool]; dsimp [qRed]; split_ifs <;> ring
    simp_rw [h1]; simp
  | var v sign =>
    have h1 : ∀ w : World n, (∑ b : Bool, qRed G (.var v sign) i (w, b)) = if w = .var v then 1 else 0 := by
      intro w; rw [Fintype.sum_bool]; dsimp [qRed]; split_ifs <;> ring
    simp_rw [h1]; simp

theorem lemma6_satisfiesPromise {n k : ℕ} (G : UndirectedGraph n) (hn : 3 ≤ n) (hk : 2 ≤ k) :
    SatisfiesPromise (redMarginals G k) :=
  latentMarginals_satisfiesPromise (muRed n k) (muRed_nonneg hn hk) (muRed_sum_one hn hk)
    (qRed G) (qRed_nonneg G hn) (qRed_sum_one G)

-- Exact integer denominators and Lemma 6 bit-length bounds

def DZ (n k : ℕ) : ℕ := 2400 * n ^ 2 * (k - 1)
def numPiG (n k : ℕ) : ℕ := 25 * (k - 1) * (400 * n ^ 2 + k)
def numPiCap (n k : ℕ) : ℕ := 9 * k * (400 * n ^ 2 + k)
def numPiVar (n k : ℕ) : ℕ := 2400 * n ^ 2 * (k - 1)
def NZ (n k : ℕ) : ℕ := numPiG n k + n * numPiCap n k + n * numPiVar n k

lemma DZ_pos {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k) : 0 < DZ n k := by
  unfold DZ
  have h1 : 0 < n ^ 2 := by nlinarith
  have h2 : 0 < k - 1 := by omega
  positivity

lemma DZ_lt {n k : ℕ} (hn : 3 ≤ n) (hkn : k ≤ n - 1) : DZ n k < 2400 * n ^ 3 := by
  unfold DZ
  have h1 : k - 1 < n := by omega
  have h2 : 0 < 2400 * n ^ 2 := by nlinarith
  calc
    2400 * n ^ 2 * (k - 1) < 2400 * n ^ 2 * n := Nat.mul_lt_mul_of_pos_left h1 h2
    _ = 2400 * n ^ 3 := by ring

lemma numPi_identities {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k) :
    (DZ n k : ℚ) * piGTilde n k = (numPiG n k : ℚ) ∧
    (DZ n k : ℚ) * piCapTilde n k = (numPiCap n k : ℚ) ∧
    (DZ n k : ℚ) * piVarTilde = (numPiVar n k : ℚ) ∧
    (DZ n k : ℚ) * ZParam n k = (NZ n k : ℚ) := by
  have hnQ : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hnne : (n : ℚ) ≠ 0 := by linarith
  have hkQ : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hk1ne : (k : ℚ) - 1 ≠ 0 := by linarith
  have hksub : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k)]; norm_num
  have hG : (DZ n k : ℚ) * piGTilde n k = (numPiG n k : ℚ) := by
    unfold DZ numPiG piGTilde rhoQ betaQ
    push_cast
    rw [hksub]
    field_simp [hnne]
    ring
  have hC : (DZ n k : ℚ) * piCapTilde n k = (numPiCap n k : ℚ) := by
    unfold DZ numPiCap piCapTilde rhoQ betaQ
    push_cast
    rw [hksub]
    field_simp [hnne, hk1ne]
    ring
  have hV : (DZ n k : ℚ) * piVarTilde = (numPiVar n k : ℚ) := by
    unfold DZ numPiVar piVarTilde
    push_cast; ring
  have hZ : (DZ n k : ℚ) * ZParam n k = (NZ n k : ℚ) := by
    unfold ZParam NZ
    push_cast
    calc
      (DZ n k : ℚ) * (piGTilde n k + (n : ℚ) * piCapTilde n k + (n : ℚ) * piVarTilde)
        = (DZ n k : ℚ) * piGTilde n k + (n : ℚ) * ((DZ n k : ℚ) * piCapTilde n k) +
          (n : ℚ) * ((DZ n k : ℚ) * piVarTilde) := by ring
      _ = (numPiG n k : ℚ) + (n : ℚ) * (numPiCap n k : ℚ) + (n : ℚ) * (numPiVar n k : ℚ) := by
          rw [hG, hC, hV]
  exact ⟨hG, hC, hV, hZ⟩

lemma NZ_pos {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k) : 0 < NZ n k := by
  have h1 : (0 : ℚ) < (DZ n k : ℚ) * ZParam n k :=
    mul_pos (by exact_mod_cast DZ_pos hn hk) (ZParam_pos hn hk)
  rw [(numPi_identities hn hk).2.2.2] at h1
  exact_mod_cast h1

lemma NZ_lt {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n - 1) :
    NZ n k < 14400 * n ^ 4 := by
  have hDZ : (DZ n k : ℚ) < 2400 * (n : ℚ) ^ 3 := by exact_mod_cast DZ_lt hn hkn
  have hZ : ZParam n k < 6 * (n : ℚ) := (lemma5_part4 hn hk hkn).1
  have hDZ0 : (0 : ℚ) < (DZ n k : ℚ) := by exact_mod_cast DZ_pos hn hk
  have hZ0 : (0 : ℚ) < ZParam n k := ZParam_pos hn hk
  have hprod : (NZ n k : ℚ) < (14400 * n ^ 4 : ℕ) := by
    rw [← (numPi_identities hn hk).2.2.2]
    push_cast
    nlinarith
  exact_mod_cast hprod

lemma pi_eq_rat_NZ {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k) :
    piG n k = (numPiG n k : ℚ) / (NZ n k : ℚ) ∧
    piCap n k = (numPiCap n k : ℚ) / (NZ n k : ℚ) ∧
    piVar n k = (numPiVar n k : ℚ) / (NZ n k : ℚ) := by
  have hid := numPi_identities hn hk
  have hDZne : (DZ n k : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (DZ_pos hn hk)
  have hZne : ZParam n k ≠ 0 := ne_of_gt (ZParam_pos hn hk)
  have hNZne : (NZ n k : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (NZ_pos hn hk)
  refine ⟨?_, ?_, ?_⟩
  · unfold piG; rw [← hid.1, ← hid.2.2.2]; field_simp [hDZne, hZne]
  · unfold piCap; rw [← hid.2.1, ← hid.2.2.2]; field_simp [hDZne, hZne]
  · unfold piVar; rw [← hid.2.2.1, ← hid.2.2.2]; unfold piVarTilde; field_simp [hDZne, hZne]

lemma rat_den_dvd_of_div {q : ℚ} {a : ℤ} {d : ℕ} (hd : 0 < d)
    (hq : q = (a : ℚ) / (d : ℚ)) : q.den ∣ d := by
  have hdne : (d : ℤ) ≠ 0 := by omega
  have hdiv : q = Rat.divInt a (d : ℤ) := by
    rw [hq, Rat.divInt_eq_div]
    simp
  rw [hdiv]
  have hdvd : ((Rat.divInt a (d : ℤ)).den : ℤ) ∣ (d : ℤ) := Rat.den_dvd a (d : ℤ)
  exact Int.ofNat_dvd.mp hdvd

lemma rat_num_natAbs_le_den_of_Icc {q : ℚ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    q.num.natAbs ≤ q.den := by
  have hnum0 : 0 ≤ q.num := Rat.num_nonneg.mpr h0
  have hden0 : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast q.den_pos
  have hnum_le : (q.num : ℚ) ≤ (q.den : ℚ) := by
    have hq := Rat.num_div_den q
    rw [← hq] at h1
    exact (div_le_one hden0).mp h1
  have hnum_leZ : q.num ≤ (q.den : ℤ) := by exact_mod_cast hnum_le
  omega

lemma redMarginals_eval_worlds {n k : ℕ} (G : UndirectedGraph n)
    (i j : Option (CheapSrc G)) (w1 w2 : World n) (b1 b2 : Bool) :
    redMarginals G k i j (w1, b1) (w2, b2) =
      if w1 = w2 then
        match w1 with
        | .guard =>
            piG n k * (if b1 then deltaG i else 1 - deltaG i) *
              (if b2 then deltaG j else 1 - deltaG j)
        | .cap u =>
            piCap n k * (if b1 then gammaCap u i else 1 - gammaCap u i) *
              (if b2 then gammaCap u j else 1 - gammaCap u j)
        | .var v =>
            piVar n k * ((1 / 4 : ℚ) + (if b1 = b2 then 1 else -1) * DeltaVar v i * DeltaVar v j)
      else 0 := by
  unfold redMarginals latentMarginals
  rw [sum_latentState]
  cases w1 <;> cases w2 <;>
    simp only [reduceCtorEq, ↓reduceIte, muRed, qRed, mul_zero, zero_mul,
      sum_const_zero, add_zero, zero_add]
  · rename_i u1 u2
    by_cases hu : u1 = u2
    · subst hu
      rw [if_pos rfl, sum_eq_single u1]
      · simp
      · intro u _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (mem_univ u1) h
    · rw [if_neg (fun h => hu (World.cap.inj h))]
      refine sum_eq_zero fun u _ => ?_
      by_cases h1 : u1 = u
      · subst h1; simp [Ne.symm hu]
      · simp [h1]
  · rename_i v1 v2
    by_cases hv : v1 = v2
    · subst hv
      rw [if_pos rfl, sum_eq_single v1]
      · simp only [↓reduceIte]; cases b1 <;> cases b2 <;> simp <;> ring
      · intro v _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (mem_univ v1) h
    · rw [if_neg (fun h => hv (World.var.inj h))]
      refine sum_eq_zero fun v _ => ?_
      by_cases h1 : v1 = v
      · subst h1; simp [Ne.symm hv]
      · simp [h1]

lemma deltaG_mul_10 {n : ℕ} {G : UndirectedGraph n} (i : Option (CheapSrc G)) :
    ∃ m : ℕ, deltaG i = (m : ℚ) / 10 ∧ m ≤ 10 := by
  cases i with
  | none => exact ⟨0, by norm_num [deltaG], by omega⟩
  | some c =>
    cases c with
    | vertex _ => exact ⟨4, by norm_num [deltaG], by omega⟩
    | cap _ => exact ⟨1, by norm_num [deltaG], by omega⟩
    | nonEdge _ => exact ⟨2, by norm_num [deltaG], by omega⟩
    | obj => exact ⟨2, by norm_num [deltaG], by omega⟩

lemma gammaCap_mul_3 {n : ℕ} {G : UndirectedGraph n} (u : Fin n) (i : Option (CheapSrc G)) :
    ∃ m : ℕ, gammaCap u i = (m : ℚ) / 3 ∧ m ≤ 3 := by
  cases i with
  | none => exact ⟨0, by norm_num [gammaCap], by omega⟩
  | some c =>
    cases c with
    | vertex v =>
      by_cases h : v ≠ u
      · exact ⟨1, by simp [gammaCap, h], by omega⟩
      · exact ⟨0, by simp [gammaCap, h], by omega⟩
    | cap u' =>
      by_cases h : u' = u
      · exact ⟨1, by simp [gammaCap, h], by omega⟩
      · exact ⟨0, by simp [gammaCap, h], by omega⟩
    | nonEdge _ => exact ⟨0, by norm_num [gammaCap], by omega⟩
    | obj => exact ⟨0, by norm_num [gammaCap], by omega⟩

lemma DeltaVar_mul_40n {n : ℕ} {G : UndirectedGraph n} (hn : 3 ≤ n)
    (v : Fin n) (i : Option (CheapSrc G)) :
    ∃ m : ℕ, DeltaVar v i = (m : ℚ) / (40 * (n : ℚ)) := by
  have hnne : (n : ℚ) ≠ 0 := by
    have : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  cases i with
  | none => exact ⟨0, by simp [DeltaVar]⟩
  | some c =>
    cases c with
    | vertex u =>
      by_cases h : u = v
      · refine ⟨n, ?_⟩
        simp only [DeltaVar, h, ↓reduceIte, alphaQ]
        field_simp [hnne]
      · exact ⟨0, by simp [DeltaVar, h]⟩
    | cap _ => exact ⟨1, by simp [DeltaVar, betaQ]⟩
    | obj => exact ⟨1, by simp [DeltaVar, betaQ]⟩
    | nonEdge e =>
      by_cases h : e.mem v
      · refine ⟨20 * n, ?_⟩
        simp only [DeltaVar, h, ↓reduceIte, rhoQ]
        push_cast
        field_simp [hnne]
        ring
      · exact ⟨1, by simp [DeltaVar, h, betaQ]⟩

private lemma lemma6_small_den_bound {n k c d : ℕ} {x : ℚ}
    (hn : 3 ≤ n) (hNZ : NZ n k < 14400 * n ^ 4) (hNZp : 0 < NZ n k)
    (hd : 0 < d) (hdvd_d : d ∣ 14400 * n ^ 2) (hd_le : d ≤ 100)
    (hx : x = ((c : ℕ) : ℤ) / ((d * NZ n k : ℕ) : ℚ)) :
    x.den ∣ 14400 * n ^ 2 * NZ n k ∧ x.den < 3 * 10 ^ 7 * n ^ 6 := by
  have hdvd1 : x.den ∣ d * NZ n k := rat_den_dvd_of_div (Nat.mul_pos hd hNZp) hx
  have hdvd2 : d * NZ n k ∣ 14400 * n ^ 2 * NZ n k := mul_dvd_mul_right hdvd_d (NZ n k)
  have hle : x.den ≤ d * NZ n k := Nat.le_of_dvd (Nat.mul_pos hd hNZp) hdvd1
  have hlt : d * NZ n k < 3 * 10 ^ 7 * n ^ 6 := by
    have hn1 : 1 ≤ n ^ 2 := by nlinarith
    have h1 : d * NZ n k ≤ 100 * NZ n k := Nat.mul_le_mul_right _ hd_le
    have h2 : 100 * NZ n k < 100 * (14400 * n ^ 4) := Nat.mul_lt_mul_of_pos_left hNZ (by norm_num)
    have h3 : 100 * (14400 * n ^ 4) ≤ 3 * 10 ^ 7 * n ^ 6 := by
      have : 1440000 * n ^ 4 ≤ 30000000 * (n ^ 4 * n ^ 2) := by nlinarith
      linarith [show 100 * (14400 * n ^ 4) = 1440000 * n ^ 4 by ring,
                show 3 * 10 ^ 7 * n ^ 6 = 30000000 * (n ^ 4 * n ^ 2) by ring]
    omega
  exact ⟨dvd_trans hdvd1 hdvd2, lt_of_le_of_lt hle hlt⟩

theorem lemma6_rational_denom_bounds {n k : ℕ} (G : UndirectedGraph n)
    (hn : 3 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n - 1)
    (i j : Option (CheapSrc G)) (ω ω' : Alphabet n) :
    (0 ≤ redMarginals G k i j ω ω' ∧ redMarginals G k i j ω ω' ≤ 1) ∧
    (redMarginals G k i j ω ω').den ∣ 14400 * n ^ 2 * NZ n k ∧
    (redMarginals G k i j ω ω').den < 3 * 10 ^ 7 * n ^ 6 ∧
    (redMarginals G k i j ω ω').num.natAbs < 3 * 10 ^ 7 * n ^ 6 := by
  have hprom := lemma6_satisfiesPromise G hn hk
  have hnonneg : 0 ≤ redMarginals G k i j ω ω' := promise_nonneg hprom i j ω ω'
  have hle1 : redMarginals G k i j ω ω' ≤ 1 := by
    have hsum := promise_sum_one hprom i j
    have h1 : redMarginals G k i j ω ω' ≤ ∑ ω2 : Alphabet n, redMarginals G k i j ω ω2 :=
      single_le_sum (fun ω2 _ => promise_nonneg hprom i j ω ω2) (mem_univ ω')
    have h2 : ∑ ω2 : Alphabet n, redMarginals G k i j ω ω2 ≤
        ∑ ω1 : Alphabet n, ∑ ω2 : Alphabet n, redMarginals G k i j ω1 ω2 :=
      single_le_sum (fun ω1 _ => sum_nonneg fun ω2 _ => promise_nonneg hprom i j ω1 ω2) (mem_univ ω)
    linarith
  have hNZpos := NZ_pos hn hk
  have hNZlt := NZ_lt hn hk hkn
  have hpi := pi_eq_rat_NZ hn hk
  have hden_and_lt :
      (redMarginals G k i j ω ω').den ∣ 14400 * n ^ 2 * NZ n k ∧
      (redMarginals G k i j ω ω').den < 3 * 10 ^ 7 * n ^ 6 := by
    rcases ω with ⟨w1, b1⟩
    rcases ω' with ⟨w2, b2⟩
    rw [redMarginals_eval_worlds]
    by_cases hw : w1 = w2
    · subst hw; simp only [↓reduceIte]
      cases w1 with
      | guard =>
        rcases deltaG_mul_10 i with ⟨mi, hmi, hmi10⟩
        rcases deltaG_mul_10 j with ⟨mj, hmj, hmj10⟩
        let ai : ℕ := if b1 then mi else 10 - mi
        let aj : ℕ := if b2 then mj else 10 - mj
        have hai : (if b1 then deltaG i else 1 - deltaG i) = (ai : ℚ) / 10 := by
          dsimp [ai]; cases b1
          · simp only [Bool.false_eq_true, ↓reduceIte, hmi, Nat.cast_sub hmi10]; push_cast; ring
          · simp only [↓reduceIte, hmi]
        have haj : (if b2 then deltaG j else 1 - deltaG j) = (aj : ℚ) / 10 := by
          dsimp [aj]; cases b2
          · simp only [Bool.false_eq_true, ↓reduceIte, hmj, Nat.cast_sub hmj10]; push_cast; ring
          · simp only [↓reduceIte, hmj]
        exact lemma6_small_den_bound (c := numPiG n k * ai * aj) (d := 100) hn hNZlt hNZpos
          (by norm_num) ⟨144 * n ^ 2, by ring⟩ (by norm_num) (by rw [hpi.1, hai, haj]; push_cast; ring)
      | cap u =>
        rcases gammaCap_mul_3 u i with ⟨mi, hmi, hmi3⟩
        rcases gammaCap_mul_3 u j with ⟨mj, hmj, hmj3⟩
        let ai : ℕ := if b1 then mi else 3 - mi
        let aj : ℕ := if b2 then mj else 3 - mj
        have hai : (if b1 then gammaCap u i else 1 - gammaCap u i) = (ai : ℚ) / 3 := by
          dsimp [ai]; cases b1
          · simp only [Bool.false_eq_true, ↓reduceIte, hmi, Nat.cast_sub hmi3]; push_cast; ring
          · simp only [↓reduceIte, hmi]
        have haj : (if b2 then gammaCap u j else 1 - gammaCap u j) = (aj : ℚ) / 3 := by
          dsimp [aj]; cases b2
          · simp only [Bool.false_eq_true, ↓reduceIte, hmj, Nat.cast_sub hmj3]; push_cast; ring
          · simp only [↓reduceIte, hmj]
        exact lemma6_small_den_bound (c := numPiCap n k * ai * aj) (d := 9) hn hNZlt hNZpos
          (by norm_num) ⟨1600 * n ^ 2, by ring⟩ (by norm_num) (by dsimp; rw [hpi.2.1, hai, haj]; push_cast; ring)
      | var v =>
        rcases DeltaVar_mul_40n hn v i with ⟨mi, hmi⟩
        rcases DeltaVar_mul_40n hn v j with ⟨mj, hmj⟩
        let sgnZ : ℤ := if b1 = b2 then 1 else -1
        let aZ : ℤ := (numPiVar n k : ℤ) * (400 * (n : ℤ) ^ 2 + sgnZ * (mi : ℤ) * (mj : ℤ))
        have heq : piVar n k * ((1 / 4 : ℚ) + (if b1 = b2 then 1 else -1) * DeltaVar v i * DeltaVar v j) =
            (aZ : ℚ) / ((1600 * n ^ 2 * NZ n k : ℕ) : ℚ) := by
          have hnne : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
          have hNZne : (NZ n k : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hNZpos
          rw [hpi.2.2, hmi, hmj]; dsimp [aZ, sgnZ]
          by_cases hb : b1 = b2 <;> simp only [hb, ↓reduceIte] <;> push_cast <;> field_simp [hnne, hNZne] <;> ring
        have hdvd1600 : (piVar n k * ((1 / 4 : ℚ) + (if b1 = b2 then 1 else -1) * DeltaVar v i * DeltaVar v j)).den ∣
            1600 * n ^ 2 * NZ n k := rat_den_dvd_of_div (by positivity) heq
        have hle := Nat.le_of_dvd (by positivity) hdvd1600
        have hlt : 1600 * n ^ 2 * NZ n k < 3 * 10 ^ 7 * n ^ 6 := by
          have hstep : 1600 * n ^ 2 * NZ n k < 1600 * n ^ 2 * (14400 * n ^ 4) :=
            Nat.mul_lt_mul_of_pos_left hNZlt (by nlinarith)
          have h2 : 1600 * n ^ 2 * (14400 * n ^ 4) = 23040000 * n ^ 6 := by ring
          have h3 : 3 * 10 ^ 7 * n ^ 6 = 30000000 * n ^ 6 := by ring
          have hn6 : 0 < n ^ 6 := by positivity
          omega
        exact ⟨dvd_trans hdvd1600 ⟨9, by ring⟩, lt_of_le_of_lt hle hlt⟩
    · simp only [hw, ↓reduceIte, Rat.den_zero]
      have hn6 : 0 < n ^ 6 := by positivity
      omega
  exact ⟨⟨hnonneg, hle1⟩, hden_and_lt.1, hden_and_lt.2,
    lt_of_le_of_lt (rat_num_natAbs_le_den_of_Icc hnonneg hle1) hden_and_lt.2⟩

-- Section 9: Additive World Decomposition for Arbitrary Symmetric Scores

def sAlpha {n : ℕ} (s : Alphabet n → Alphabet n → ℝ) (w : World n) : ℝ :=
  s (w, false) (w, false)

def sBeta {n : ℕ} (s : Alphabet n → Alphabet n → ℝ) (w : World n) : ℝ :=
  s (w, true) (w, true)

def sGamma {n : ℕ} (s : Alphabet n → Alphabet n → ℝ) (w : World n) : ℝ :=
  s (w, false) (w, true)

def xWorld {n : ℕ} (s : Alphabet n → Alphabet n → ℝ) (w : World n) : ℝ :=
  sAlpha s w - 2 * sGamma s w + sBeta s w

lemma xWorld_bounds {n : ℕ} {s : Alphabet n → Alphabet n → ℝ}
    (hs : IsSymmScore s) (w : World n) :
    -2 ≤ xWorld s w ∧ xWorld s w ≤ 2 :=
  contrast_bounds (hs.2 (w, false) (w, false)) (hs.2 (w, true) (w, true)) (hs.2 (w, false) (w, true))

lemma world_quad_eval {n : ℕ} (s : Alphabet n → Alphabet n → ℝ)
    (hs : ∀ ω ω', s ω ω' = s ω' ω) (w : World n) (u1 u2 v1 v2 : ℝ) :
    ∑ ω : Alphabet n, ∑ ω' : Alphabet n,
      (if ω.1 = w then (if ω.2 then u2 else u1) else 0) * s ω ω' *
      (if ω'.1 = w then (if ω'.2 then v2 else v1) else 0) =
    quad2 (sAlpha s w) (sBeta s w) (sGamma s w) u1 u2 v1 v2 := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [sum_eq_single w]
  · simp only [↓reduceIte]
    have hinner : ∀ b1 : Bool,
        (∑ w' : World n, ∑ b2 : Bool,
          (if b1 then u2 else u1) * s (w, b1) (w', b2) *
          (if w' = w then (if b2 then v2 else v1) else 0)) =
        ∑ b2 : Bool, (if b1 then u2 else u1) * s (w, b1) (w, b2) * (if b2 then v2 else v1) := by
      intro b1
      rw [sum_eq_single w]
      · simp
      · intro w' _ hne; simp [hne]
      · intro h; exact absurd (mem_univ w) h
    simp_rw [hinner, Fintype.sum_bool]
    unfold quad2 sAlpha sBeta sGamma
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hs (w, true) (w, false)]
    ring
  · intro w1 _ hne; simp [hne]
  · intro h; exact absurd (mem_univ w) h

abbrev guardMat {n : ℕ} (G : UndirectedGraph n) (s : Alphabet n → Alphabet n → ℝ) :
    Matrix (Option (CheapSrc G)) (Option (CheapSrc G)) ℝ :=
  asymWorldMat (sAlpha s .guard) (sBeta s .guard) (sGamma s .guard) (fun x => (deltaG x : ℝ))

abbrev capMat {n : ℕ} (G : UndirectedGraph n) (s : Alphabet n → Alphabet n → ℝ) (u : Fin n) :
    Matrix (Option (CheapSrc G)) (Option (CheapSrc G)) ℝ :=
  asymWorldMat (sAlpha s (.cap u)) (sBeta s (.cap u)) (sGamma s (.cap u)) (fun x => (gammaCap u x : ℝ))

abbrev varMat {n : ℕ} (G : UndirectedGraph n) (s : Alphabet n → Alphabet n → ℝ) (v : Fin n) :
    Matrix (Option (CheapSrc G)) (Option (CheapSrc G)) ℝ :=
  symWorldMat (sAlpha s (.var v)) (sBeta s (.var v)) (sGamma s (.var v)) (fun x => (DeltaVar v x : ℝ))

lemma A_mat_red_decomp {n k : ℕ} (G : UndirectedGraph n)
    (s : Alphabet n → Alphabet n → ℝ) (hs : ∀ ω ω', s ω ω' = s ω' ω)
    (i j : Option (CheapSrc G)) :
    A_mat (redMarginals G k) s i j =
      (piG n k : ℝ) * guardMat G s i j +
      (piCap n k : ℝ) * ∑ u : Fin n, capMat G s u i j +
      (piVar n k : ℝ) * ∑ v : Fin n, varMat G s v i j := by
  unfold redMarginals
  rw [lemma2_A_mat_latent, sum_latentState]
  have hG :
      (muRed n k .guard : ℝ) * ∑ ω : Alphabet n, ∑ ω' : Alphabet n,
        (qRed G .guard i ω : ℝ) * s ω ω' * (qRed G .guard j ω' : ℝ) =
      (piG n k : ℝ) * guardMat G s i j := by
    unfold muRed guardMat asymWorldMat
    congr 1
    have hq : ∀ ω : Alphabet n, ∀ x : Option (CheapSrc G),
        (qRed G .guard x ω : ℝ) =
        if ω.1 = .guard then (if ω.2 then (deltaG x : ℝ) else 1 - (deltaG x : ℝ)) else 0 := by
      rintro ⟨w, b⟩ x; dsimp [qRed]; split_ifs <;> push_cast <;> rfl
    simp_rw [hq]
    exact world_quad_eval s hs .guard (1 - (deltaG i : ℝ)) (deltaG i : ℝ)
      (1 - (deltaG j : ℝ)) (deltaG j : ℝ)
  have hC :
      ∑ u : Fin n, (muRed n k (.cap u) : ℝ) * ∑ ω : Alphabet n, ∑ ω' : Alphabet n,
        (qRed G (.cap u) i ω : ℝ) * s ω ω' * (qRed G (.cap u) j ω' : ℝ) =
      (piCap n k : ℝ) * ∑ u : Fin n, capMat G s u i j := by
    rw [mul_sum]
    refine sum_congr rfl fun u _ => ?_
    unfold muRed capMat asymWorldMat
    congr 1
    have hq : ∀ ω : Alphabet n, ∀ x : Option (CheapSrc G),
        (qRed G (.cap u) x ω : ℝ) =
        if ω.1 = .cap u then (if ω.2 then (gammaCap u x : ℝ) else 1 - (gammaCap u x : ℝ)) else 0 := by
      rintro ⟨w, b⟩ x; dsimp [qRed]; split_ifs <;> push_cast <;> rfl
    simp_rw [hq]
    exact world_quad_eval s hs (.cap u) (1 - (gammaCap u i : ℝ)) (gammaCap u i : ℝ)
      (1 - (gammaCap u j : ℝ)) (gammaCap u j : ℝ)
  have hV :
      ∑ v : Fin n,
        ((muRed n k (.var v true) : ℝ) * ∑ ω : Alphabet n, ∑ ω' : Alphabet n,
            (qRed G (.var v true) i ω : ℝ) * s ω ω' * (qRed G (.var v true) j ω' : ℝ) +
         (muRed n k (.var v false) : ℝ) * ∑ ω : Alphabet n, ∑ ω' : Alphabet n,
            (qRed G (.var v false) i ω : ℝ) * s ω ω' * (qRed G (.var v false) j ω' : ℝ)) =
      (piVar n k : ℝ) * ∑ v : Fin n, varMat G s v i j := by
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    have hqp : ∀ ω : Alphabet n, ∀ x : Option (CheapSrc G),
        (qRed G (.var v true) x ω : ℝ) =
        if ω.1 = .var v then
          (if ω.2 then (1 / 2 : ℝ) - (DeltaVar v x : ℝ) else (1 / 2 : ℝ) + (DeltaVar v x : ℝ))
        else 0 := by
      rintro ⟨w, b⟩ x; dsimp [qRed]; split_ifs <;> push_cast <;> ring
    have hqm : ∀ ω : Alphabet n, ∀ x : Option (CheapSrc G),
        (qRed G (.var v false) x ω : ℝ) =
        if ω.1 = .var v then
          (if ω.2 then (1 / 2 : ℝ) + (DeltaVar v x : ℝ) else (1 / 2 : ℝ) - (DeltaVar v x : ℝ))
        else 0 := by
      rintro ⟨w, b⟩ x; dsimp [qRed]; split_ifs <;> push_cast <;> ring
    simp_rw [hqp, hqm]
    rw [world_quad_eval s hs (.var v) ((1 / 2 : ℝ) + (DeltaVar v i : ℝ)) ((1 / 2 : ℝ) - (DeltaVar v i : ℝ))
          ((1 / 2 : ℝ) + (DeltaVar v j : ℝ)) ((1 / 2 : ℝ) - (DeltaVar v j : ℝ)),
        world_quad_eval s hs (.var v) ((1 / 2 : ℝ) - (DeltaVar v i : ℝ)) ((1 / 2 : ℝ) + (DeltaVar v i : ℝ))
          ((1 / 2 : ℝ) - (DeltaVar v j : ℝ)) ((1 / 2 : ℝ) + (DeltaVar v j : ℝ))]
    unfold muRed varMat symWorldMat
    push_cast; ring
  rw [hG, hC, hV]

lemma BOfMat_red_decomp {n k : ℕ} (G : UndirectedGraph n)
    (s : Alphabet n → Alphabet n → ℝ) (hs : ∀ ω ω', s ω ω' = s ω' ω)
    (i j : CheapSrc G) :
    BOfMat (A_mat (redMarginals G k) s) i j =
      (piG n k : ℝ) * ((deltaG (some i) : ℝ) * (deltaG (some j) : ℝ) * xWorld s .guard) +
      (piCap n k : ℝ) * ∑ u : Fin n,
          ((gammaCap u (some i) : ℝ) * (gammaCap u (some j) : ℝ) * xWorld s (.cap u)) +
      (piVar n k : ℝ) * ∑ v : Fin n,
          ((DeltaVar v (some i) : ℝ) * (DeltaVar v (some j) : ℝ) * xWorld s (.var v)) := by
  unfold BOfMat
  simp_rw [A_mat_red_decomp G s hs]
  have hG : BOfMat (guardMat G s) i j = (deltaG (some i) : ℝ) * (deltaG (some j) : ℝ) * xWorld s .guard :=
    lemma3_asym_B _ _ _ (fun x => (deltaG x : ℝ)) (by simp [deltaG]) i j
  have hC : ∀ u : Fin n, BOfMat (capMat G s u) i j =
      (gammaCap u (some i) : ℝ) * (gammaCap u (some j) : ℝ) * xWorld s (.cap u) :=
    fun u => lemma3_asym_B _ _ _ (fun x => (gammaCap u x : ℝ)) (by simp [gammaCap]) i j
  have hV : ∀ v : Fin n, BOfMat (varMat G s v) i j =
      (DeltaVar v (some i) : ℝ) * (DeltaVar v (some j) : ℝ) * xWorld s (.var v) :=
    fun v => lemma4_sym_B _ _ _ (fun x => (DeltaVar v x : ℝ)) (by simp [DeltaVar]) i j
  unfold BOfMat at hG hC hV
  simp_rw [← hG, ← hC, ← hV, sum_add_distrib, sum_sub_distrib]
  ring

lemma diff_red_decomp {n k : ℕ} (G : UndirectedGraph n)
    (s : Alphabet n → Alphabet n → ℝ) (hs : ∀ ω ω', s ω ω' = s ω' ω)
    (i : CheapSrc G) :
    A_mat (redMarginals G k) s (some i) none - A_mat (redMarginals G k) s (some i) (some i) =
      (piG n k : ℝ) * (guardMat G s (some i) none - guardMat G s (some i) (some i)) +
      (piCap n k : ℝ) * ∑ u : Fin n, (capMat G s u (some i) none - capMat G s u (some i) (some i)) -
      (piVar n k : ℝ) * ∑ v : Fin n, (DeltaVar v (some i) : ℝ) ^ 2 * xWorld s (.var v) := by
  simp_rw [A_mat_red_decomp G s hs]
  have hV : ∀ v : Fin n,
      varMat G s v (some i) none - varMat G s v (some i) (some i) =
      -((DeltaVar v (some i) : ℝ) ^ 2 * xWorld s (.var v)) := by
    intro v
    rw [lemma4_sym_diff _ _ _ (fun x => (DeltaVar v x : ℝ)) (by simp [DeltaVar]) i]
    unfold xWorld; ring
  have hsumC : (∑ u : Fin n, capMat G s u (some i) none) - (∑ u : Fin n, capMat G s u (some i) (some i)) =
      ∑ u : Fin n, (capMat G s u (some i) none - capMat G s u (some i) (some i)) := by
    rw [sum_sub_distrib]
  have hsumV : (∑ v : Fin n, varMat G s v (some i) none) - (∑ v : Fin n, varMat G s v (some i) (some i)) =
      -(∑ v : Fin n, (DeltaVar v (some i) : ℝ) ^ 2 * xWorld s (.var v)) := by
    rw [← sum_sub_distrib]; simp_rw [hV, sum_neg_distrib]
  have hstep :
      (piG n k : ℝ) * guardMat G s (some i) none + (piCap n k : ℝ) * ∑ u : Fin n, capMat G s u (some i) none +
        (piVar n k : ℝ) * ∑ v : Fin n, varMat G s v (some i) none -
      ((piG n k : ℝ) * guardMat G s (some i) (some i) + (piCap n k : ℝ) * ∑ u : Fin n, capMat G s u (some i) (some i) +
        (piVar n k : ℝ) * ∑ v : Fin n, varMat G s v (some i) (some i)) =
      (piG n k : ℝ) * (guardMat G s (some i) none - guardMat G s (some i) (some i)) +
      (piCap n k : ℝ) * ((∑ u : Fin n, capMat G s u (some i) none) - (∑ u : Fin n, capMat G s u (some i) (some i))) +
      (piVar n k : ℝ) * ((∑ v : Fin n, varMat G s v (some i) none) - (∑ v : Fin n, varMat G s v (some i) (some i))) := by
    ring
  rw [hstep, hsumC, hsumV]; ring

-- Helper real-cast lemmas for Lemma 5 and Lambda bounds

lemma Lambda_le_margin {Ω C : Type*} [Fintype Ω] [Fintype C] [Nonempty C]
    (P : Option C → Option C → Ω → Ω → ℚ) (s : Ω → Ω → ℝ) (r : C → ℝ) (i : C) :
    Lambda P s r ≤ margin P s r i :=
  inf'_le (fun j : C => marginOfMat (A_mat P s) r j) (mem_univ i)

lemma le_Lambda_of_forall {Ω C : Type*} [Fintype Ω] [Fintype C] [Nonempty C]
    (P : Option C → Option C → Ω → Ω → ℚ) (s : Ω → Ω → ℝ) (r : C → ℝ) {v : ℝ}
    (h : ∀ i : C, v ≤ margin P s r i) :
    v ≤ Lambda P s r :=
  Finset.le_inf' univ_nonempty (fun j : C => marginOfMat (A_mat P s) r j) fun i _ => h i

private lemma lemma5_real {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k) :
    ((0 : ℝ) < (piG n k : ℝ) ∧ (0 : ℝ) < (piCap n k : ℝ) ∧ (0 : ℝ) < (piVar n k : ℝ)) ∧
    ((3 / 25 : ℝ) * (piG n k : ℝ) =
      2 * (piVar n k : ℝ) * ((rhoQ : ℝ) ^ 2 + (k : ℝ) * (betaQ n : ℝ) ^ 2) ∧
     (2 / 9 : ℝ) * (piCap n k : ℝ) * (1 - 1 / (k : ℝ)) = (2 / 25 : ℝ) * (piG n k : ℝ)) ∧
    ((1 / 3 : ℝ) * (piVar n k : ℝ) < (2 / 25 : ℝ) * (piG n k : ℝ) ∧
     (1 / 3 : ℝ) * (piVar n k : ℝ) < (2 / 9 : ℝ) * (piCap n k : ℝ)) := by
  have h1 := lemma5_part1 hn hk
  have h2 := lemma5_part2 hn hk
  have h3 := lemma5_part3 hn hk
  refine ⟨⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2.1, by exact_mod_cast h1.2.2.1⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have h := congrArg (Rat.cast : ℚ → ℝ) h2.1
    push_cast at h
    exact h
  · have h := congrArg (Rat.cast : ℚ → ℝ) h2.2
    push_cast at h
    exact h
  · have h : (((1 / 3 : ℚ) * piVar n k : ℚ) : ℝ) < (((2 / 25 : ℚ) * piG n k : ℚ) : ℝ) :=
      Rat.cast_lt.mpr h3.1
    push_cast at h
    exact h
  · have h : (((1 / 3 : ℚ) * piVar n k : ℚ) : ℝ) < (((2 / 9 : ℚ) * piCap n k : ℚ) : ℝ) :=
      Rat.cast_lt.mpr h3.2
    push_cast at h
    exact h

private lemma TYesR_eq (n k : ℕ) :
    (TYesQ n k : ℝ) = (4 / 25 : ℝ) * (piG n k : ℝ) + 2 * (piVar n k : ℝ) * (alphaQ : ℝ) * (betaQ n : ℝ) := by
  unfold TYesQ; push_cast; ring

private lemma DeltaR_eq (n k : ℕ) :
    (DeltaQ n k : ℝ) = (piVar n k : ℝ) * (alphaQ : ℝ) * (betaQ n : ℝ) / (k : ℝ) := by
  unfold DeltaQ; push_cast; ring

private lemma betaR_pos {n : ℕ} (hn : 3 ≤ n) : (0 : ℝ) < (betaQ n : ℝ) := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  unfold betaQ; push_cast; positivity

private lemma alphaR_pos : (0 : ℝ) < (alphaQ : ℝ) := by unfold alphaQ; norm_num

private lemma yes_nonEdge_one_in_K {n k : ℕ} {G : UndirectedGraph n} (hk : 2 ≤ k)
    {K : Finset (Fin n)} (hKcard : K.card = k) (e : NonEdge G)
    {v0 v1 : Fin n} (hmem0 : e.mem v0) (hpair : ∀ v : Fin n, e.mem v ↔ v = v0 ∨ v = v1)
    (hv0 : v0 ∈ K) (hv1 : v1 ∉ K) :
    ∑ v ∈ K, 2 * (DeltaVar v (some (.nonEdge e)) : ℝ) ^ 2 =
      2 * (rhoQ : ℝ) ^ 2 + 2 * ((k : ℝ) - 1) * (betaQ n : ℝ) ^ 2 := by
  rw [← add_sum_erase _ _ hv0]
  have h1 : (DeltaVar v0 (some (.nonEdge e)) : ℝ) = (rhoQ : ℝ) := by simp [DeltaVar, hmem0]
  have h2 : ∑ v ∈ K.erase v0, 2 * (DeltaVar v (some (.nonEdge e)) : ℝ) ^ 2 =
      ∑ _v ∈ K.erase v0, 2 * (betaQ n : ℝ) ^ 2 := by
    refine sum_congr rfl fun v hv => ?_
    have hnv0 : v ≠ v0 := ne_of_mem_erase hv
    have hnv1 : v ≠ v1 := fun heq => hv1 (heq ▸ mem_of_mem_erase hv)
    have hnm : ¬ e.mem v := by rw [hpair]; tauto
    simp [DeltaVar, hnm]
  rw [h1, h2, sum_const, card_erase_of_mem hv0, hKcard, nsmul_eq_mul]
  have hksub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ k)]; norm_num
  rw [hksub]; ring

private lemma Br_red_eval {n k : ℕ} (G : UndirectedGraph n)
    {s : Alphabet n → Alphabet n → ℝ} (hs : IsSymmScore s) (r : CheapSrc G → ℝ) (i : CheapSrc G) :
    ∑ j : CheapSrc G, r j * BOfMat (A_mat (redMarginals G k) s) i j =
      (piG n k : ℝ) * (deltaG (some i) : ℝ) * xWorld s .guard *
        (∑ j : CheapSrc G, r j * (deltaG (some j) : ℝ)) +
      (piCap n k : ℝ) * ∑ u : Fin n,
        ((gammaCap u (some i) : ℝ) * xWorld s (.cap u) *
          (∑ j : CheapSrc G, r j * (gammaCap u (some j) : ℝ))) +
      (piVar n k : ℝ) * ∑ v : Fin n,
        ((DeltaVar v (some i) : ℝ) * xWorld s (.var v) *
          (∑ j : CheapSrc G, r j * (DeltaVar v (some j) : ℝ))) := by
  simp_rw [BOfMat_red_decomp G s hs.1 i]
  have hsplit : ∀ j : CheapSrc G,
      r j *
        ((piG n k : ℝ) * ((deltaG (some i) : ℝ) * (deltaG (some j) : ℝ) * xWorld s .guard) +
         (piCap n k : ℝ) * ∑ u : Fin n,
            ((gammaCap u (some i) : ℝ) * (gammaCap u (some j) : ℝ) * xWorld s (.cap u)) +
         (piVar n k : ℝ) * ∑ v : Fin n,
            ((DeltaVar v (some i) : ℝ) * (DeltaVar v (some j) : ℝ) * xWorld s (.var v))) =
      (piG n k : ℝ) * (deltaG (some i) : ℝ) * xWorld s .guard * (r j * (deltaG (some j) : ℝ)) +
      (piCap n k : ℝ) * ∑ u : Fin n,
        ((gammaCap u (some i) : ℝ) * xWorld s (.cap u) * (r j * (gammaCap u (some j) : ℝ))) +
      (piVar n k : ℝ) * ∑ v : Fin n,
        ((DeltaVar v (some i) : ℝ) * xWorld s (.var v) * (r j * (DeltaVar v (some j) : ℝ))) := by
    intro j
    rw [mul_add, mul_add]
    congr 1
    · congr 1
      · ring
      · rw [mul_sum, mul_sum, mul_sum]; refine sum_congr rfl fun u _ => by ring
    · rw [mul_sum, mul_sum, mul_sum]; refine sum_congr rfl fun v _ => by ring
  simp_rw [hsplit, sum_add_distrib, ← mul_sum]
  congr 1
  · congr 1; congr 1; rw [sum_comm]; refine sum_congr rfl fun u _ => (mul_sum _ _ _).symm
  · congr 1; rw [sum_comm]; refine sum_congr rfl fun v _ => (mul_sum _ _ _).symm

-- Section 10: Proposition 7 (Completeness: YES Case)

def diagYesQ {n : ℕ} (K : Finset (Fin n)) (ω : Alphabet n) : ℚ :=
  match ω.1 with
  | .guard => 1
  | .cap _ => 1
  | .var v => if v ∈ K then 1 else 0

def sYesQ {n : ℕ} (K : Finset (Fin n)) (ω ω' : Alphabet n) : ℚ :=
  if ω = ω' then diagYesQ K ω else 0

def rYesQ {n : ℕ} (G : UndirectedGraph n) (K : Finset (Fin n)) (k : ℕ) : CheapSrc G → ℚ
  | .vertex v => if v ∈ K then 1 / (k : ℚ) else 0
  | _ => 0

def sYes {n : ℕ} (K : Finset (Fin n)) (ω ω' : Alphabet n) : ℝ :=
  (sYesQ K ω ω' : ℝ)

def rYes {n : ℕ} (G : UndirectedGraph n) (K : Finset (Fin n)) (k : ℕ) (i : CheapSrc G) : ℝ :=
  (rYesQ G K k i : ℝ)

lemma rYes_vertex {n k : ℕ} (G : UndirectedGraph n) (K : Finset (Fin n)) (v : Fin n) :
    rYes G K k (.vertex v) = if v ∈ K then 1 / (k : ℝ) else 0 := by
  unfold rYes rYesQ
  by_cases hv : v ∈ K <;> simp [hv]

lemma rYes_cap {n k : ℕ} (G : UndirectedGraph n) (K : Finset (Fin n)) (u : Fin n) :
    rYes G K k (.cap u) = 0 := by
  simp [rYes, rYesQ]

lemma rYes_nonEdge {n k : ℕ} (G : UndirectedGraph n) (K : Finset (Fin n)) (e : NonEdge G) :
    rYes G K k (.nonEdge e) = 0 := by
  simp [rYes, rYesQ]

lemma rYes_obj {n k : ℕ} (G : UndirectedGraph n) (K : Finset (Fin n)) :
    rYes G K k .obj = 0 := by
  simp [rYes, rYesQ]

lemma sYesQ_zero_or_one {n : ℕ} (K : Finset (Fin n)) (ω ω' : Alphabet n) :
    sYesQ K ω ω' = 0 ∨ sYesQ K ω ω' = 1 := by
  unfold sYesQ diagYesQ
  by_cases h : ω = ω'
  · simp only [h, ↓reduceIte]
    cases ω'.1 with
    | guard => right; rfl
    | cap _ => right; rfl
    | var v => by_cases hv : v ∈ K <;> simp [hv]
  · left; simp [h]

lemma sYes_isSymmScore {n : ℕ} (K : Finset (Fin n)) : IsSymmScore (sYes K) := by
  constructor
  · intro ω ω'
    unfold sYes sYesQ
    by_cases h : ω = ω'
    · subst h; simp
    · simp [h, Ne.symm h]
  · intro ω ω'
    rcases sYesQ_zero_or_one K ω ω' with h | h <;> unfold sYes <;> rw [h] <;> norm_num

lemma sYes_isPosSemidef {n : ℕ} (K : Finset (Fin n)) : IsPosSemidef (sYes K) := by
  have heq : sYes K = fun ω ω' : Alphabet n => if ω = ω' then (diagYesQ K ω : ℝ) else 0 := by
    ext ω ω'; unfold sYes sYesQ; split_ifs <;> simp
  rw [heq]
  apply isPosSemidef_diagonal
  intro ω
  unfold diagYesQ
  cases ω.1 with
  | guard => norm_num
  | cap _ => norm_num
  | var v => by_cases h : v ∈ K <;> simp [h]

lemma rYes_isAuditDist {n k : ℕ} (G : UndirectedGraph n) (hk : 2 ≤ k)
    (K : Finset (Fin n)) (hKcard : K.card = k) : IsAuditDist (rYes G K k) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  constructor
  · intro i
    cases i with
    | vertex v =>
      rw [rYes_vertex]
      by_cases hv : v ∈ K
      · rw [if_pos hv]; positivity
      · rw [if_neg hv]
    | cap u => rw [rYes_cap]
    | nonEdge e => rw [rYes_nonEdge]
    | obj => rw [rYes_obj]
  · rw [sum_cheapSrc]
    simp_rw [rYes_vertex, rYes_cap, rYes_nonEdge, rYes_obj]
    simp only [sum_const_zero, add_zero]
    rw [sum_ite_mem, univ_inter, sum_const, hKcard, nsmul_eq_mul]
    field_simp [ne_of_gt hkpos]

lemma sYes_world_vals {n : ℕ} (K : Finset (Fin n)) :
    (sAlpha (sYes K) .guard = 1 ∧ sBeta (sYes K) .guard = 1 ∧
      sGamma (sYes K) .guard = 0 ∧ xWorld (sYes K) .guard = 2) ∧
    (∀ u : Fin n, sAlpha (sYes K) (.cap u) = 1 ∧ sBeta (sYes K) (.cap u) = 1 ∧
      sGamma (sYes K) (.cap u) = 0 ∧ xWorld (sYes K) (.cap u) = 2) ∧
    (∀ v : Fin n, sAlpha (sYes K) (.var v) = (if v ∈ K then 1 else 0) ∧
      sBeta (sYes K) (.var v) = (if v ∈ K then 1 else 0) ∧
      sGamma (sYes K) (.var v) = 0 ∧
      xWorld (sYes K) (.var v) = (if v ∈ K then 2 else 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨by simp [sAlpha, sYes, sYesQ, diagYesQ],
      by simp [sBeta, sYes, sYesQ, diagYesQ],
      by simp [sGamma, sYes, sYesQ],
      by simp [xWorld, sAlpha, sBeta, sGamma, sYes, sYesQ, diagYesQ]; norm_num⟩
  · intro u
    refine ⟨by simp [sAlpha, sYes, sYesQ, diagYesQ],
      by simp [sBeta, sYes, sYesQ, diagYesQ],
      by simp [sGamma, sYes, sYesQ],
      by simp [xWorld, sAlpha, sBeta, sGamma, sYes, sYesQ, diagYesQ]; norm_num⟩
  · intro v
    by_cases hv : v ∈ K
    · refine ⟨by simp [sAlpha, sYes, sYesQ, diagYesQ, hv],
        by simp [sBeta, sYes, sYesQ, diagYesQ, hv],
        by simp [sGamma, sYes, sYesQ],
        by simp [xWorld, sAlpha, sBeta, sGamma, sYes, sYesQ, diagYesQ, hv]; norm_num⟩
    · refine ⟨by simp [sAlpha, sYes, sYesQ, diagYesQ, hv],
        by simp [sBeta, sYes, sYesQ, diagYesQ, hv],
        by simp [sGamma, sYes, sYesQ],
        by simp [xWorld, sAlpha, sBeta, sGamma, sYes, sYesQ, diagYesQ, hv]⟩

private lemma sum_beta_sq_K {n k : ℕ} {K : Finset (Fin n)} (hKcard : K.card = k) :
    ∑ v : Fin n, (betaQ n : ℝ) ^ 2 * (if v ∈ K then (2 : ℝ) else 0) =
      2 * (k : ℝ) * (betaQ n : ℝ) ^ 2 := by
  have h1 : ∀ v : Fin n, (betaQ n : ℝ) ^ 2 * (if v ∈ K then (2 : ℝ) else 0) =
      if v ∈ K then 2 * (betaQ n : ℝ) ^ 2 else 0 := fun v => by split_ifs <;> ring
  simp_rw [h1, sum_ite_mem, univ_inter, sum_const, hKcard, nsmul_eq_mul]; ring

lemma yes_diff_pos {n k : ℕ} (G : UndirectedGraph n)
    (hn : 3 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n - 1)
    (K : Finset (Fin n)) (hK : IsClique G K) (hKcard : K.card = k)
    (i : CheapSrc G) :
    0 < A_mat (redMarginals G k) (sYes K) (some i) none -
        A_mat (redMarginals G k) (sYes K) (some i) (some i) := by
  have hs := sYes_isSymmScore K
  have hw := sYes_world_vals K
  have hL5 := lemma5_real hn hk
  have hpiG0 := hL5.1.1; have hpiCap0 := hL5.1.2.1; have hpiVar0 := hL5.1.2.2
  have h2R := hL5.2.1.1; have h3R := hL5.2.2.1
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hknR : (k : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : k < n)
  rw [diff_red_decomp G (sYes K) hs.1 i]
  unfold guardMat
  rw [hw.1.1, hw.1.2.1, hw.1.2.2.1, lemma3_asym_diff_eye (fun x => (deltaG x : ℝ)) (by simp [deltaG]) i]
  have hcap_eye : ∀ u : Fin n,
      capMat G (sYes K) u (some i) none - capMat G (sYes K) u (some i) (some i) =
      (gammaCap u (some i) : ℝ) * (1 - 2 * (gammaCap u (some i) : ℝ)) := fun u => by
    unfold capMat; rw [(hw.2.1 u).1, (hw.2.1 u).2.1, (hw.2.1 u).2.2.1]
    exact lemma3_asym_diff_eye (fun x => (gammaCap u x : ℝ)) (by simp [gammaCap]) i
  simp_rw [hcap_eye, (hw.2.2 _).2.2.2]
  have hbeta_pos := betaR_pos hn
  have hrho_pos : (0 : ℝ) < (rhoQ : ℝ) := by unfold rhoQ; norm_num
  cases i with
  | obj =>
    have hd : (deltaG (some (.obj : CheapSrc G)) : ℝ) = 1 / 5 := by simp [deltaG]
    have hg : ∀ u, (gammaCap u (some (.obj : CheapSrc G)) : ℝ) = 0 := fun _ => by simp [gammaCap]
    have hD : ∀ v, (DeltaVar v (some (.obj : CheapSrc G)) : ℝ) = (betaQ n : ℝ) := fun _ => by simp [DeltaVar]
    simp_rw [hd, hg, hD, sum_beta_sq_K hKcard]
    simp only [mul_zero, zero_mul, sum_const_zero, add_zero]
    have heq : (piG n k : ℝ) * (1 / 5 * (1 - 2 * (1 / 5))) -
        (piVar n k : ℝ) * (2 * (k : ℝ) * (betaQ n : ℝ) ^ 2) =
        2 * (piVar n k : ℝ) * (rhoQ : ℝ) ^ 2 := by linarith [h2R]
    rw [heq]; positivity
  | nonEdge e =>
    have hd : (deltaG (some (.nonEdge e)) : ℝ) = 1 / 5 := by simp [deltaG]
    have hg : ∀ u, (gammaCap u (some (.nonEdge e)) : ℝ) = 0 := fun _ => by simp [gammaCap]
    simp_rw [hd, hg]; simp only [mul_zero, zero_mul, sum_const_zero, add_zero]
    have hnotboth : ¬ (e.1.1 ∈ K ∧ e.1.2 ∈ K) := fun ⟨ha, hb⟩ => e.2.2 (hK e.1.1 ha e.1.2 hb e.fst_ne_snd)
    have hsum_split :
        ∑ v : Fin n, (DeltaVar v (some (.nonEdge e)) : ℝ) ^ 2 * (if v ∈ K then (2 : ℝ) else 0) =
        ∑ v ∈ K, 2 * (DeltaVar v (some (.nonEdge e)) : ℝ) ^ 2 := by
      have h1 : ∀ v : Fin n,
          (DeltaVar v (some (.nonEdge e)) : ℝ) ^ 2 * (if v ∈ K then (2 : ℝ) else 0) =
          if v ∈ K then 2 * (DeltaVar v (some (.nonEdge e)) : ℝ) ^ 2 else 0 := fun _ => by split_ifs <;> ring
      simp_rw [h1, sum_ite_mem, univ_inter]
    rw [hsum_split]
    have hone : ∀ {v0 v1}, e.mem v0 → (∀ v, e.mem v ↔ v = v0 ∨ v = v1) → v0 ∈ K → v1 ∉ K →
        0 < (piG n k : ℝ) * (1 / 5 * (1 - 2 * (1 / 5))) -
          (piVar n k : ℝ) * ∑ v ∈ K, 2 * (DeltaVar v (some (.nonEdge e)) : ℝ) ^ 2 := by
      intro v0 v1 hm0 hp hv0 hv1
      rw [yes_nonEdge_one_in_K hk hKcard e hm0 hp hv0 hv1]
      have heq : (piG n k : ℝ) * (1 / 5 * (1 - 2 * (1 / 5))) -
          (piVar n k : ℝ) * (2 * (rhoQ : ℝ) ^ 2 + 2 * ((k : ℝ) - 1) * (betaQ n : ℝ) ^ 2) =
          2 * (piVar n k : ℝ) * (betaQ n : ℝ) ^ 2 := by linarith [h2R]
      rw [heq]; positivity
    by_cases ha : e.1.1 ∈ K
    · exact hone (Or.inl rfl) (fun _ => Iff.rfl) ha (fun hb => hnotboth ⟨ha, hb⟩)
    · by_cases hb : e.1.2 ∈ K
      · exact hone (Or.inr rfl) (fun _ => by unfold NonEdge.mem; tauto) hb ha
      · have hsumK : ∑ v ∈ K, 2 * (DeltaVar v (some (.nonEdge e)) : ℝ) ^ 2 = 2 * (k : ℝ) * (betaQ n : ℝ) ^ 2 := by
          have h2 : ∑ v ∈ K, 2 * (DeltaVar v (some (.nonEdge e)) : ℝ) ^ 2 = ∑ _v ∈ K, 2 * (betaQ n : ℝ) ^ 2 :=
            sum_congr rfl fun v hv => by
              have hnm : ¬ e.mem v := by unfold NonEdge.mem; rintro (rfl | rfl) <;> contradiction
              simp [DeltaVar, hnm]
          rw [h2, sum_const, hKcard, nsmul_eq_mul]; ring
        rw [hsumK]
        have heq : (piG n k : ℝ) * (1 / 5 * (1 - 2 * (1 / 5))) -
            (piVar n k : ℝ) * (2 * (k : ℝ) * (betaQ n : ℝ) ^ 2) =
            2 * (piVar n k : ℝ) * (rhoQ : ℝ) ^ 2 := by linarith [h2R]
        rw [heq]; positivity
  | cap u =>
    have hd : (deltaG (some (.cap u : CheapSrc G)) : ℝ) = 1 / 10 := by simp [deltaG]
    have hD : ∀ v, (DeltaVar v (some (.cap u : CheapSrc G)) : ℝ) = (betaQ n : ℝ) := fun _ => by simp [DeltaVar]
    simp_rw [hd, hD, sum_beta_sq_K hKcard]
    have hCterm : 0 ≤ (piCap n k : ℝ) * ∑ u' : Fin n,
        (gammaCap u' (some (.cap u : CheapSrc G)) : ℝ) * (1 - 2 * (gammaCap u' (some (.cap u : CheapSrc G)) : ℝ)) :=
      mul_nonneg (le_of_lt hpiCap0) (sum_nonneg fun u' _ => by
        by_cases h : u = u'
        · simp only [gammaCap, h, ↓reduceIte, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]; norm_num
        · simp only [gammaCap, h, ↓reduceIte, Rat.cast_zero, zero_mul]; exact le_rfl)
    have hkb_le : 2 * (k : ℝ) * (betaQ n : ℝ) ^ 2 ≤ 1 / 800 := by
      unfold betaQ; push_cast
      rw [show 2 * (k : ℝ) * (1 / (40 * (n : ℝ))) ^ 2 = (2 * (k : ℝ)) / (1600 * (n : ℝ) ^ 2) by ring]
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 800)]; nlinarith
    have hVterm := mul_le_mul_of_nonneg_left hkb_le (le_of_lt hpiVar0)
    linarith [h3R, hCterm, hVterm, hpiVar0]
  | vertex v =>
    have hd : (deltaG (some (.vertex v : CheapSrc G)) : ℝ) = 2 / 5 := by simp [deltaG]
    rw [hd]
    have hCterm : 0 ≤ (piCap n k : ℝ) * ∑ u' : Fin n,
        (gammaCap u' (some (.vertex v : CheapSrc G)) : ℝ) * (1 - 2 * (gammaCap u' (some (.vertex v : CheapSrc G)) : ℝ)) :=
      mul_nonneg (le_of_lt hpiCap0) (sum_nonneg fun u' _ => by
        dsimp only [gammaCap]; split_ifs <;> norm_num)
    have hsumV : ∑ v' : Fin n,
        (DeltaVar v' (some (.vertex v : CheapSrc G)) : ℝ) ^ 2 * (if v' ∈ K then (2 : ℝ) else 0) ≤ 1 / 800 := by
      have h1 : ∀ v' : Fin n,
          (DeltaVar v' (some (.vertex v : CheapSrc G)) : ℝ) ^ 2 * (if v' ∈ K then (2 : ℝ) else 0) =
          if v' = v then (alphaQ : ℝ) ^ 2 * (if v ∈ K then (2 : ℝ) else 0) else 0 := fun v' => by
        by_cases h : v' = v
        · subst h; simp only [DeltaVar, ↓reduceIte]
        · simp [DeltaVar, Ne.symm h, h]
      simp_rw [h1]; simp only [sum_ite_eq', mem_univ, ↓reduceIte]
      by_cases hv : v ∈ K <;> simp only [hv, ↓reduceIte, alphaQ, mul_zero] <;> norm_num
    have hVterm := mul_le_mul_of_nonneg_left hsumV (le_of_lt hpiVar0)
    linarith [h3R, hCterm, hVterm, hpiVar0]

theorem proposition7_completeness {n k : ℕ} (G : UndirectedGraph n)
    (hn : 3 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n - 1)
    (hclique : HasClique G k) :
    (∃ sQ : Alphabet n → Alphabet n → ℚ, ∃ rQ : CheapSrc G → ℚ,
      (∀ ω ω', sQ ω ω' = 0 ∨ sQ ω ω' = 1) ∧
      IsAdmissible (redMarginals G k) (fun ω ω' => (sQ ω ω' : ℝ)) (fun i => (rQ i : ℝ)) ∧
      Lambda (redMarginals G k) (fun ω ω' => (sQ ω ω' : ℝ)) (fun i => (rQ i : ℝ)) =
        (TYesQ n k : ℝ)) ∧
    (TYesQ n k : ℝ) ≤ LambdaStar (redMarginals G k) := by
  rcases hclique with ⟨K, hK, hKcard⟩
  have hprom := lemma6_satisfiesPromise G hn hk
  have hs := sYes_isSymmScore K
  have hr := rYes_isAuditDist G hk K hKcard
  have hpsd : IsPosSemidef (A_mat (redMarginals G k) (sYes K)) :=
    lemma2_posSemidef_latent (muRed n k) (muRed_nonneg hn hk) (qRed G) (sYes K) (sYes_isPosSemidef K)
  have hadm : IsAdmissible (redMarginals G k) (sYes K) (rYes G K k) := ⟨hs, hr, hpsd⟩
  have hw := sYes_world_vals K
  have hL5 := lemma5_real hn hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hDr : ∑ j : CheapSrc G, rYes G K k j * (deltaG (some j) : ℝ) = 2 / 5 := by
    rw [sum_cheapSrc]
    simp_rw [rYes_vertex, rYes_cap, rYes_nonEdge, rYes_obj]
    simp only [zero_mul, sum_const_zero, add_zero]
    have h1 : ∀ v : Fin n,
        (if v ∈ K then 1 / (k : ℝ) else 0) * (deltaG (some (.vertex v : CheapSrc G)) : ℝ) =
        if v ∈ K then (1 / (k : ℝ)) * (2 / 5 : ℝ) else 0 := by
      intro v; by_cases hv : v ∈ K <;> simp [hv, deltaG]
    simp_rw [h1, sum_ite_mem, univ_inter, sum_const, hKcard, nsmul_eq_mul]
    field_simp [ne_of_gt hkpos]
  have hyStar : ∀ v : Fin n,
      ∑ j : CheapSrc G, rYes G K k j * (DeltaVar v (some j) : ℝ) =
      if v ∈ K then (alphaQ : ℝ) / (k : ℝ) else 0 := by
    intro v
    rw [sum_cheapSrc]
    simp_rw [rYes_vertex, rYes_cap, rYes_nonEdge, rYes_obj]
    simp only [zero_mul, sum_const_zero, add_zero]
    have h1 : ∀ u : Fin n,
        (if u ∈ K then 1 / (k : ℝ) else 0) * (DeltaVar v (some (.vertex u : CheapSrc G)) : ℝ) =
        if u = v then (if v ∈ K then (alphaQ : ℝ) / (k : ℝ) else 0) else 0 := by
      intro u
      by_cases huv : u = v
      · subst huv
        by_cases hv : u ∈ K
        · simp only [hv, ↓reduceIte, DeltaVar]; ring
        · simp only [hv, ↓reduceIte, zero_mul]
      · simp only [DeltaVar, huv, ↓reduceIte, Rat.cast_zero, mul_zero]
    simp_rw [h1]; simp
  have hxyStar : ∑ v : Fin n,
      (∑ j : CheapSrc G, rYes G K k j * (DeltaVar v (some j) : ℝ)) * xWorld (sYes K) (.var v) =
      2 * (alphaQ : ℝ) := by
    simp_rw [hyStar, (hw.2.2 _).2.2.2]
    have h1 : ∀ v : Fin n,
        (if v ∈ K then (alphaQ : ℝ) / (k : ℝ) else 0) * (if v ∈ K then (2 : ℝ) else 0) =
        if v ∈ K then 2 * (alphaQ : ℝ) / (k : ℝ) else 0 := fun v => by split_ifs <;> ring
    simp_rw [h1, sum_ite_mem, univ_inter, sum_const, hKcard, nsmul_eq_mul]
    field_simp [ne_of_gt hkpos]
  have hmargin_B : ∀ i : CheapSrc G,
      margin (redMarginals G k) (sYes K) (rYes G K k) i =
      (piG n k : ℝ) * (deltaG (some i) : ℝ) * (4 / 5 : ℝ) +
      (piCap n k : ℝ) * ∑ u : Fin n,
        ((gammaCap u (some i) : ℝ) * 2 * (∑ j : CheapSrc G, rYes G K k j * (gammaCap u (some j) : ℝ))) +
      (piVar n k : ℝ) * ∑ v : Fin n,
        ((DeltaVar v (some i) : ℝ) *
          (∑ j : CheapSrc G, rYes G K k j * (DeltaVar v (some j) : ℝ)) * xWorld (sYes K) (.var v)) := by
    intro i
    have hMeq := (lemma1_margin_eq_B_of_nonneg (A_mat (redMarginals G k) (sYes K))
      (A_mat_symm hprom hs.1) (rYes G K k) hr.2 i (le_of_lt (yes_diff_pos G hn hk hkn K hK hKcard i))).2
    unfold margin
    rw [hMeq, Br_red_eval G hs (rYes G K k) i, hw.1.2.2.2, hDr]
    simp_rw [(hw.2.1 _).2.2.2]
    congr 1
    · congr 1; ring
    · congr 1; refine sum_congr rfl fun v _ => by ring
  have hV_beta : ∑ v : Fin n, (betaQ n : ℝ) *
      (∑ j : CheapSrc G, rYes G K k j * (DeltaVar v (some j) : ℝ)) * xWorld (sYes K) (.var v) =
      (betaQ n : ℝ) * (2 * (alphaQ : ℝ)) := by
    rw [← hxyStar, mul_sum]; refine sum_congr rfl fun v _ => by ring
  have hMobj : margin (redMarginals G k) (sYes K) (rYes G K k) .obj = (TYesQ n k : ℝ) := by
    rw [hmargin_B .obj]
    have hd : (deltaG (some (.obj : CheapSrc G)) : ℝ) = 1 / 5 := by simp [deltaG]
    have hg : ∀ u, (gammaCap u (some (.obj : CheapSrc G)) : ℝ) = 0 := fun _ => by simp [gammaCap]
    have hD : ∀ v, (DeltaVar v (some (.obj : CheapSrc G)) : ℝ) = (betaQ n : ℝ) := fun _ => by simp [DeltaVar]
    simp_rw [hd, hg, hD, zero_mul, sum_const_zero, mul_zero, add_zero, hV_beta]
    unfold TYesQ; push_cast; ring
  have hMge : ∀ i : CheapSrc G, (TYesQ n k : ℝ) ≤ margin (redMarginals G k) (sYes K) (rYes G K k) i := by
    intro i
    cases i with
    | obj => rw [hMobj]
    | cap u =>
      rw [hmargin_B (.cap u)]
      have hd : (deltaG (some (.cap u : CheapSrc G)) : ℝ) = 1 / 10 := by simp [deltaG]
      have hD : ∀ v, (DeltaVar v (some (.cap u : CheapSrc G)) : ℝ) = (betaQ n : ℝ) := fun _ => by simp [DeltaVar]
      simp_rw [hd, hD, hV_beta]
      have hCsum : ∑ u' : Fin n,
          (gammaCap u' (some (.cap u : CheapSrc G)) : ℝ) * 2 *
            (∑ j : CheapSrc G, rYes G K k j * (gammaCap u' (some j) : ℝ)) =
          (2 / 3 : ℝ) * (∑ j : CheapSrc G, rYes G K k j * (gammaCap u (some j) : ℝ)) := by
        rw [sum_eq_single u]
        · rw [show (gammaCap u (some (.cap u : CheapSrc G)) : ℝ) = 1 / 3 by simp [gammaCap]]; ring
        · intro u' _ hne; rw [show (gammaCap u' (some (.cap u : CheapSrc G)) : ℝ) = 0 by simp [gammaCap, Ne.symm hne]]; ring
        · intro h; exact absurd (mem_univ u) h
      rw [hCsum]
      have hrg : (1 / 3 : ℝ) * (1 - 1 / (k : ℝ)) ≤
          ∑ j : CheapSrc G, rYes G K k j * (gammaCap u (some j) : ℝ) := by
        rw [sum_cheapSrc]
        simp_rw [rYes_vertex, rYes_cap, rYes_nonEdge, rYes_obj]; simp only [zero_mul, sum_const_zero, add_zero]
        let f : Fin n → ℝ := fun v => if v ∈ K then 1 / (k : ℝ) else 0
        have h1 : ∀ v : Fin n, f v * (gammaCap u (some (.vertex v : CheapSrc G)) : ℝ) =
            if v ≠ u then (1 / 3 : ℝ) * f v else 0 := fun v => by
          dsimp only [gammaCap]; by_cases h : v ≠ u
          · simp [h]; ring
          · simp [h]
        have hsumV : ∑ v : Fin n, f v = 1 := by
          dsimp only [f]; rw [sum_ite_mem, univ_inter, sum_const, hKcard, nsmul_eq_mul]
          field_simp [ne_of_gt hkpos]
        have h2 : (∑ v : Fin n, if v ≠ u then (1 / 3 : ℝ) * f v else 0) + (1 / 3 : ℝ) * f u = (1 / 3 : ℝ) * ∑ v : Fin n, f v := by
          rw [mul_sum, ← add_sum_erase _ _ (mem_univ u), ← add_sum_erase _ _ (mem_univ u),
            if_neg (not_not.mpr rfl), zero_add,
            sum_congr rfl fun v hv => if_pos (ne_of_mem_erase hv)]; ring
        have hru : f u ≤ 1 / (k : ℝ) := by dsimp only [f]; split_ifs; exact le_rfl; positivity
        change (1 / 3 : ℝ) * (1 - 1 / (k : ℝ)) ≤ ∑ v : Fin n, f v * (gammaCap u (some (.vertex v : CheapSrc G)) : ℝ)
        simp_rw [h1]; rw [hsumV, mul_one] at h2; linarith
      have hCmul := mul_le_mul_of_nonneg_left (show (2 / 9 : ℝ) * (1 - 1 / (k : ℝ)) ≤
        (2 / 3 : ℝ) * ∑ j : CheapSrc G, rYes G K k j * (gammaCap u (some j) : ℝ) by linarith) (le_of_lt hL5.1.2.1)
      unfold TYesQ; push_cast; linarith [hCmul, hL5.2.1.2]
    | nonEdge e =>
      rw [hmargin_B (.nonEdge e)]
      have hd : (deltaG (some (.nonEdge e)) : ℝ) = 1 / 5 := by simp [deltaG]
      have hg : ∀ u, (gammaCap u (some (.nonEdge e)) : ℝ) = 0 := fun _ => by simp [gammaCap]
      simp_rw [hd, hg, zero_mul, sum_const_zero, mul_zero, add_zero]
      have hVge : (betaQ n : ℝ) * (2 * (alphaQ : ℝ)) ≤
          ∑ v : Fin n, (DeltaVar v (some (.nonEdge e)) : ℝ) *
            (∑ j : CheapSrc G, rYes G K k j * (DeltaVar v (some j) : ℝ)) * xWorld (sYes K) (.var v) := by
        rw [← hxyStar, mul_sum]
        refine sum_le_sum fun v _ => ?_
        have hnonneg : 0 ≤ (∑ j : CheapSrc G, rYes G K k j * (DeltaVar v (some j) : ℝ)) * xWorld (sYes K) (.var v) := by
          rw [hyStar v, (hw.2.2 v).2.2.2]; by_cases hv : v ∈ K <;> simp [hv]; unfold alphaQ; push_cast; positivity
        have hDge : (betaQ n : ℝ) ≤ (DeltaVar v (some (.nonEdge e)) : ℝ) := by
          by_cases hm : e.mem v
          · simp only [DeltaVar, hm, ↓reduceIte]; unfold rhoQ betaQ; push_cast
            have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            rw [div_le_iff₀ (by positivity)]; linarith
          · simp [DeltaVar, hm]
        have hm := mul_le_mul_of_nonneg_right hDge hnonneg; linarith
      have hVmul := mul_le_mul_of_nonneg_left hVge (le_of_lt hL5.1.2.2)
      unfold TYesQ; push_cast; linarith
    | vertex v =>
      rw [hmargin_B (.vertex v), show (deltaG (some (.vertex v : CheapSrc G)) : ℝ) = 2 / 5 by simp [deltaG]]
      have hC0 : 0 ≤ (piCap n k : ℝ) * ∑ u : Fin n,
          (gammaCap u (some (.vertex v : CheapSrc G)) : ℝ) * 2 *
            (∑ j : CheapSrc G, rYes G K k j * (gammaCap u (some j) : ℝ)) :=
        mul_nonneg (le_of_lt hL5.1.2.1) (sum_nonneg fun u _ => mul_nonneg
          (mul_nonneg (by exact_mod_cast (gammaCap_bounds u _).1) (by norm_num))
          (sum_nonneg fun j _ => mul_nonneg (hr.1 j) (by exact_mod_cast (gammaCap_bounds u _).1)))
      have hV0 : 0 ≤ (piVar n k : ℝ) * ∑ v' : Fin n,
          (DeltaVar v' (some (.vertex v : CheapSrc G)) : ℝ) *
            (∑ j : CheapSrc G, rYes G K k j * (DeltaVar v' (some j) : ℝ)) * xWorld (sYes K) (.var v') :=
        mul_nonneg (le_of_lt hL5.1.2.2) (sum_nonneg fun v' _ => mul_nonneg
          (mul_nonneg (by exact_mod_cast (DeltaVar_bounds hn v' _).1)
            (sum_nonneg fun j _ => mul_nonneg (hr.1 j) (by exact_mod_cast (DeltaVar_bounds hn v' _).1)))
          (by rw [(hw.2.2 v').2.2.2]; split_ifs <;> norm_num))
      have hab : 2 * (alphaQ : ℝ) * (betaQ n : ℝ) ≤ 1 / 2400 := by
        unfold alphaQ betaQ; push_cast; have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        rw [show 2 * (1 / 40 : ℝ) * (1 / (40 * (n : ℝ))) = 1 / (800 * (n : ℝ)) by ring]
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2400)]; linarith
      have habV := mul_le_mul_of_nonneg_left hab (le_of_lt hL5.1.2.2)
      unfold TYesQ; push_cast; linarith [hL5.2.2.1, hL5.1.2.2, hC0, hV0, habV]
  have hLam : Lambda (redMarginals G k) (sYes K) (rYes G K k) = (TYesQ n k : ℝ) := by
    apply le_antisymm
    · calc
        Lambda (redMarginals G k) (sYes K) (rYes G K k)
          ≤ margin (redMarginals G k) (sYes K) (rYes G K k) .obj :=
            Lambda_le_margin (redMarginals G k) (sYes K) (rYes G K k) .obj
        _ = (TYesQ n k : ℝ) := hMobj
    · exact le_Lambda_of_forall (redMarginals G k) (sYes K) (rYes G K k) hMge
  have hStar : (TYesQ n k : ℝ) ≤ LambdaStar (redMarginals G k) := by
    rw [← hLam]
    exact le_LambdaStar_of_admissible (promise_nonneg hprom) (promise_sum_one hprom) hadm
  exact ⟨⟨sYesQ K, rYesQ G K k, sYesQ_zero_or_one K, hadm, hLam⟩, hStar⟩

-- Section 11: Proposition 8 (Soundness: NO Case, Without Assuming PSD)

private lemma soundness_double_count {n : ℕ} {G : UndirectedGraph n} (r : CheapSrc G → ℝ) :
    ∑ v : Fin n, ∑ e : NonEdge G, (if e.mem v then r (.nonEdge e) else 0) =
      2 * ∑ e : NonEdge G, r (.nonEdge e) := by
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_filter, sum_const, e.card_mem, nsmul_eq_mul]
  norm_num

private lemma soundness_global_bounds {n : ℕ} {G : UndirectedGraph n} (hn : 3 ≤ n)
    {s : Alphabet n → Alphabet n → ℝ} (hs : IsSymmScore s)
    {r : CheapSrc G → ℝ} (hr : IsAuditDist r) :
    let pV : ℝ := ∑ v : Fin n, r (.vertex v)
    let Dr : ℝ := ∑ j : CheapSrc G, r j * (deltaG (some j) : ℝ)
    let yVar : Fin n → ℝ := fun v => ∑ j : CheapSrc G, r j * (DeltaVar v (some j) : ℝ)
    (0 ≤ pV ∧ pV ≤ 1) ∧
    (1 / 10 ≤ Dr ∧ Dr ≤ 2 / 5 - (1 / 5) * (1 - pV)) ∧
    (∀ v : Fin n, 0 ≤ yVar v ∧ yVar v ≤ (alphaQ : ℝ) * r (.vertex v) + (rhoQ : ℝ) * (1 - pV)) ∧
    (∑ v : Fin n, xWorld s (.var v) * yVar v ≤
      (alphaQ : ℝ) * (∑ v : Fin n, r (.vertex v) * xWorld s (.var v)) +
        (41 / 20 : ℝ) * (1 - pV)) := by
  intro pV Dr yVar
  have hsum_r : pV + (∑ u : Fin n, r (.cap u)) + (∑ e : NonEdge G, r (.nonEdge e)) + r .obj = 1 := by
    have h := hr.2; rw [sum_cheapSrc] at h; exact h
  have hrest_eq : (∑ u : Fin n, r (.cap u)) + (∑ e : NonEdge G, r (.nonEdge e)) + r .obj = 1 - pV := by
    linarith [hsum_r]
  have hpV0 : 0 ≤ pV := sum_nonneg fun v _ => hr.1 (.vertex v)
  have hcap0 : 0 ≤ ∑ u : Fin n, r (.cap u) := sum_nonneg fun u _ => hr.1 (.cap u)
  have hne0 : 0 ≤ ∑ e : NonEdge G, r (.nonEdge e) := sum_nonneg fun e _ => hr.1 (.nonEdge e)
  have hobj0 : 0 ≤ r .obj := hr.1 .obj
  have hpV1 : pV ≤ 1 := by linarith
  have hDr_low : 1 / 10 ≤ Dr := by
    calc
      (1 / 10 : ℝ) = ∑ j : CheapSrc G, r j * (1 / 10 : ℝ) := by
        rw [← sum_mul, hr.2, one_mul]
      _ ≤ Dr := by
        refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hr.1 j)
        cases j <;> norm_num [deltaG]
  have hDr_hi : Dr ≤ 2 / 5 - (1 / 5) * (1 - pV) := by
    dsimp only [Dr]
    rw [sum_cheapSrc]
    have h1 : ∑ v : Fin n, r (.vertex v) * (deltaG (some (.vertex v : CheapSrc G)) : ℝ) = (2 / 5 : ℝ) * pV := by
      simp only [deltaG, Rat.cast_div, Rat.cast_ofNat]; rw [← sum_mul]; ring
    have h2 : ∑ u : Fin n, r (.cap u) * (deltaG (some (.cap u : CheapSrc G)) : ℝ) =
        (1 / 10 : ℝ) * ∑ u : Fin n, r (.cap u) := by
      simp only [deltaG, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one]; rw [← sum_mul]; ring
    have h3 : ∑ e : NonEdge G, r (.nonEdge e) * (deltaG (some (.nonEdge e)) : ℝ) =
        (1 / 5 : ℝ) * ∑ e : NonEdge G, r (.nonEdge e) := by
      simp only [deltaG, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one]; rw [← sum_mul]; ring
    have h4 : r .obj * (deltaG (some (.obj : CheapSrc G)) : ℝ) = (1 / 5 : ℝ) * r .obj := by
      simp only [deltaG, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one]; ring
    rw [h1, h2, h3, h4]
    linarith [hrest_eq, hcap0]
  let yExt : Fin n → ℝ := fun v =>
    (rhoQ : ℝ) * (∑ e : NonEdge G, if e.mem v then r (.nonEdge e) else 0) +
    (betaQ n : ℝ) * (r .obj + (∑ u : Fin n, r (.cap u)) +
      ∑ e : NonEdge G, if ¬ e.mem v then r (.nonEdge e) else 0)
  have hy_split : ∀ v : Fin n, yVar v = (alphaQ : ℝ) * r (.vertex v) + yExt v := by
    intro v
    dsimp only [yVar, yExt]
    rw [sum_cheapSrc]
    have hv : ∑ u : Fin n, r (.vertex u) * (DeltaVar v (some (.vertex u : CheapSrc G)) : ℝ) =
        (alphaQ : ℝ) * r (.vertex v) := by
      have h1 : ∀ u : Fin n,
          r (.vertex u) * (DeltaVar v (some (.vertex u : CheapSrc G)) : ℝ) =
          if u = v then (alphaQ : ℝ) * r (.vertex v) else 0 := by
        intro u
        by_cases h : u = v
        · subst h; simp [DeltaVar]; ring
        · simp [DeltaVar, h]
      simp_rw [h1]; simp
    have hc : ∑ u : Fin n, r (.cap u) * (DeltaVar v (some (.cap u : CheapSrc G)) : ℝ) =
        (betaQ n : ℝ) * ∑ u : Fin n, r (.cap u) := by
      simp only [DeltaVar]; rw [← sum_mul]; ring
    have ho : r .obj * (DeltaVar v (some (.obj : CheapSrc G)) : ℝ) = (betaQ n : ℝ) * r .obj := by
      simp only [DeltaVar]; ring
    have he : ∑ e : NonEdge G, r (.nonEdge e) * (DeltaVar v (some (.nonEdge e)) : ℝ) =
        (rhoQ : ℝ) * (∑ e : NonEdge G, if e.mem v then r (.nonEdge e) else 0) +
        (betaQ n : ℝ) * (∑ e : NonEdge G, if ¬ e.mem v then r (.nonEdge e) else 0) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun e _ => ?_
      by_cases hm : e.mem v <;> simp [DeltaVar, hm] <;> ring
    rw [hv, hc, ho, he]; ring
  have hbeta0 : (0 : ℝ) ≤ (betaQ n : ℝ) := by
    have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    unfold betaQ; push_cast; positivity
  have hbeta_le_rho : (betaQ n : ℝ) ≤ (rhoQ : ℝ) := by
    have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    unfold betaQ rhoQ; push_cast
    rw [div_le_iff₀ (by positivity)]; linarith
  have hyExt_nonneg : ∀ v : Fin n, 0 ≤ yExt v := by
    intro v
    dsimp only [yExt]
    refine add_nonneg (mul_nonneg (by unfold rhoQ; norm_num) ?_) (mul_nonneg hbeta0 ?_)
    · refine sum_nonneg fun e _ => ?_
      by_cases h : e.mem v
      · rw [if_pos h]; exact hr.1 _
      · rw [if_neg h]
    · refine add_nonneg (add_nonneg hobj0 hcap0) ?_
      refine sum_nonneg fun e _ => ?_
      by_cases h : ¬ e.mem v
      · rw [if_pos h]; exact hr.1 _
      · rw [if_neg h]
  have hy_bounds : ∀ v : Fin n,
      0 ≤ yVar v ∧ yVar v ≤ (alphaQ : ℝ) * r (.vertex v) + (rhoQ : ℝ) * (1 - pV) := by
    intro v
    rw [hy_split v]
    refine ⟨add_nonneg (mul_nonneg (by unfold alphaQ; norm_num) (hr.1 _)) (hyExt_nonneg v), ?_⟩
    set sIn := ∑ e : NonEdge G, if e.mem v then r (.nonEdge e) else 0
    set sOut := ∑ e : NonEdge G, if ¬ e.mem v then r (.nonEdge e) else 0
    set rest := r .obj + (∑ u : Fin n, r (.cap u)) + sOut
    have hpart : sIn + sOut = ∑ e : NonEdge G, r (.nonEdge e) := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun e _ => by split_ifs <;> ring
    have hrest0 : 0 ≤ rest := add_nonneg (add_nonneg hobj0 hcap0)
      (sum_nonneg fun e _ => by split_ifs <;> linarith [hr.1 (.nonEdge e)])
    have hle1 := mul_le_mul_of_nonneg_right hbeta_le_rho hrest0
    have hsum_eq : sIn + rest = 1 - pV := by linarith [hpart, hrest_eq]
    have hyExt_eq : yExt v = (rhoQ : ℝ) * sIn + (betaQ n : ℝ) * rest := rfl
    have hmul_eq : (rhoQ : ℝ) * sIn + (rhoQ : ℝ) * rest = (rhoQ : ℝ) * (1 - pV) := by rw [← mul_add, hsum_eq]
    linarith [hyExt_eq, hle1, hmul_eq]
  have hsum_yExt : ∑ v : Fin n, yExt v ≤ (2 * (rhoQ : ℝ) + (n : ℝ) * (betaQ n : ℝ)) * (1 - pV) := by
    dsimp only [yExt]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, soundness_double_count r]
    have h1 : ∑ e : NonEdge G, r (.nonEdge e) ≤ 1 - pV := by linarith [hrest_eq, hcap0, hobj0]
    have h2 : ∑ v : Fin n, (r .obj + (∑ u : Fin n, r (.cap u)) +
        ∑ e : NonEdge G, if ¬ e.mem v then r (.nonEdge e) else 0) ≤ (n : ℝ) * (1 - pV) := by
      calc _ ≤ ∑ _v : Fin n, (1 - pV) := sum_le_sum fun v _ => by
              have hne_le : (∑ e : NonEdge G, if ¬ e.mem v then r (.nonEdge e) else 0) ≤
                  ∑ e : NonEdge G, r (.nonEdge e) := sum_le_sum fun e _ => by
                split_ifs <;> linarith [hr.1 (.nonEdge e)]
              linarith [hrest_eq, hne_le]
        _ = (n : ℝ) * (1 - pV) := by simp [sum_const, nsmul_eq_mul]; ring
    have h1' := mul_le_mul_of_nonneg_left (show 2 * ∑ e : NonEdge G, r (.nonEdge e) ≤ 2 * (1 - pV) by linarith)
      (by unfold rhoQ; norm_num : (0 : ℝ) ≤ (rhoQ : ℝ))
    have h2' := mul_le_mul_of_nonneg_left h2 hbeta0
    linarith
  have hxy : ∑ v : Fin n, xWorld s (.var v) * yVar v ≤
      (alphaQ : ℝ) * (∑ v : Fin n, r (.vertex v) * xWorld s (.var v)) +
        (41 / 20 : ℝ) * (1 - pV) := by
    have h1 : ∑ v : Fin n, xWorld s (.var v) * yVar v =
        (alphaQ : ℝ) * (∑ v : Fin n, r (.vertex v) * xWorld s (.var v)) +
        ∑ v : Fin n, xWorld s (.var v) * yExt v := by
      simp_rw [hy_split, mul_add, sum_add_distrib, mul_sum]
      congr 1
      refine sum_congr rfl fun v _ => by ring
    rw [h1]
    have h2 : ∑ v : Fin n, xWorld s (.var v) * yExt v ≤ 2 * ∑ v : Fin n, yExt v := by
      rw [mul_sum]
      refine sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_right (xWorld_bounds hs (.var v)).2 (hyExt_nonneg v)
    have hcoeff : 2 * (2 * (rhoQ : ℝ) + (n : ℝ) * (betaQ n : ℝ)) = 41 / 20 := by
      have hnne : (n : ℝ) ≠ 0 := by
        have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      unfold rhoQ betaQ; push_cast
      field_simp [hnne]; ring
    have h2' : 2 * ∑ v : Fin n, yExt v ≤ (41 / 20 : ℝ) * (1 - pV) := by
      rw [← hcoeff]
      have hm := mul_le_mul_of_nonneg_left hsum_yExt (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    linarith [h2, h2']
  exact ⟨⟨hpV0, hpV1⟩, ⟨hDr_low, hDr_hi⟩, hy_bounds, hxy⟩

-- Step A helper: eq. (3), (4), (5)
private lemma soundness_stepA {n k : ℕ} (G : UndirectedGraph n)
    (hn : 3 ≤ n) (hk : 2 ≤ k)
    {s : Alphabet n → Alphabet n → ℝ} (hs : IsSymmScore s)
    {r : CheapSrc G → ℝ} (hr : IsAuditDist r)
    (hlt : (TYesQ n k : ℝ) - (1 / 4 : ℝ) * (DeltaQ n k : ℝ) < Lambda (redMarginals G k) s r) :
    let pV : ℝ := ∑ v : Fin n, r (.vertex v)
    let yVar : Fin n → ℝ := fun v => ∑ j : CheapSrc G, r j * (DeltaVar v (some j) : ℝ)
    (margin (redMarginals G k) s r .obj ≤
      (4 / 25 : ℝ) * (piG n k : ℝ) +
      (piVar n k : ℝ) * (alphaQ : ℝ) * (betaQ n : ℝ) *
        (∑ v : Fin n, r (.vertex v) * xWorld s (.var v)) -
      (1 / 4 : ℝ) * (piVar n k : ℝ) * (1 - pV)) ∧
    (1 - pV < (alphaQ : ℝ) * (betaQ n : ℝ) / (k : ℝ)) ∧
    ((piVar n k : ℝ) * (betaQ n : ℝ) * (∑ v : Fin n, xWorld s (.var v) * yVar v) <
      2 * (piVar n k : ℝ) * (alphaQ : ℝ) * (betaQ n : ℝ) + (1 / 4 : ℝ) * (DeltaQ n k : ℝ)) := by
  intro pV yVar
  have hprom := lemma6_satisfiesPromise G hn hk
  have hsymm := A_mat_symm hprom hs.1
  have hL5 := lemma5_real hn hk
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hbeta_pos := betaR_pos hn
  have halpha_pos := alphaR_pos
  have hTYesR := TYesR_eq n k
  have hDeltaR := DeltaR_eq n k
  have hDelta_pos : (0 : ℝ) < (DeltaQ n k : ℝ) := by
    rw [hDeltaR]; exact div_pos (mul_pos (mul_pos hL5.1.2.2 halpha_pos) hbeta_pos) (by linarith)
  have hglob := soundness_global_bounds hn hs hr
  set Dr : ℝ := ∑ j : CheapSrc G, r j * (deltaG (some j) : ℝ)
  have hpV1 : pV ≤ 1 := hglob.1.2
  have hDr0 : 1 / 10 ≤ Dr := hglob.2.1.1
  have hDr1 : Dr ≤ 2 / 5 - (1 / 5) * (1 - pV) := hglob.2.1.2
  have hxy : ∑ v : Fin n, xWorld s (.var v) * yVar v ≤
      (alphaQ : ℝ) * (∑ v : Fin n, r (.vertex v) * xWorld s (.var v)) +
        (41 / 20 : ℝ) * (1 - pV) := hglob.2.2.2
  have hrx_le2 : ∑ v : Fin n, r (.vertex v) * xWorld s (.var v) ≤ 2 := by
    calc
      ∑ v : Fin n, r (.vertex v) * xWorld s (.var v)
        ≤ ∑ v : Fin n, r (.vertex v) * 2 :=
          sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (xWorld_bounds hs (.var v)).2 (hr.1 _)
      _ = 2 * pV := by rw [← sum_mul]; ring
      _ ≤ 2 := by linarith
  have hMobj_le : margin (redMarginals G k) s r .obj ≤
      (4 / 25 : ℝ) * (piG n k : ℝ) +
      (piVar n k : ℝ) * (alphaQ : ℝ) * (betaQ n : ℝ) *
        (∑ v : Fin n, r (.vertex v) * xWorld s (.var v)) -
      (1 / 4 : ℝ) * (piVar n k : ℝ) * (1 - pV) := by
    have hleB : margin (redMarginals G k) s r .obj ≤
        ∑ j : CheapSrc G, r j * BOfMat (A_mat (redMarginals G k) s) .obj j :=
      lemma1_margin_le_B (A_mat (redMarginals G k) s) hsymm r hr.2 .obj
    rw [Br_red_eval G hs r .obj] at hleB
    have hd : (deltaG (some (.obj : CheapSrc G)) : ℝ) = 1 / 5 := by simp [deltaG]
    have hg : ∀ u : Fin n, (gammaCap u (some (.obj : CheapSrc G)) : ℝ) = 0 := fun u => by simp [gammaCap]
    have hD : ∀ v : Fin n, (DeltaVar v (some (.obj : CheapSrc G)) : ℝ) = (betaQ n : ℝ) := fun v => by simp [DeltaVar]
    simp_rw [hd, hg, hD, zero_mul, sum_const_zero, mul_zero, add_zero] at hleB
    have hxDr : (1 / 5 : ℝ) * xWorld s .guard * Dr ≤ 4 / 25 - (2 / 25 : ℝ) * (1 - pV) := by
      have hxG := (xWorld_bounds hs .guard).2
      have hstep1 : xWorld s .guard * Dr ≤ 2 * Dr :=
        mul_le_mul_of_nonneg_right hxG (by linarith)
      linarith
    have hG_le : (piG n k : ℝ) * (1 / 5 : ℝ) * xWorld s .guard * Dr ≤
        (4 / 25 : ℝ) * (piG n k : ℝ) - (2 / 25 : ℝ) * (piG n k : ℝ) * (1 - pV) := by
      have hm := mul_le_mul_of_nonneg_left hxDr (le_of_lt hL5.1.1)
      linarith
    have hV_eq : ∑ v : Fin n, (betaQ n : ℝ) * xWorld s (.var v) * yVar v =
        (betaQ n : ℝ) * ∑ v : Fin n, xWorld s (.var v) * yVar v := by
      rw [mul_sum]; refine sum_congr rfl fun v _ => by ring
    change margin (redMarginals G k) s r .obj ≤
      (piG n k : ℝ) * (1 / 5 : ℝ) * xWorld s .guard * Dr +
      (piVar n k : ℝ) * ∑ v : Fin n, (betaQ n : ℝ) * xWorld s (.var v) * yVar v at hleB
    rw [hV_eq] at hleB
    have hV_le : (piVar n k : ℝ) * ((betaQ n : ℝ) * ∑ v : Fin n, xWorld s (.var v) * yVar v) ≤
        (piVar n k : ℝ) * (alphaQ : ℝ) * (betaQ n : ℝ) *
          (∑ v : Fin n, r (.vertex v) * xWorld s (.var v)) +
        (41 / 20 : ℝ) * (piVar n k : ℝ) * (betaQ n : ℝ) * (1 - pV) := by
      have hpos : 0 ≤ (piVar n k : ℝ) * (betaQ n : ℝ) := mul_nonneg (le_of_lt hL5.1.2.2) (le_of_lt hbeta_pos)
      have hm := mul_le_mul_of_nonneg_left hxy hpos
      linarith
    have hcoeff_gap : (1 / 4 : ℝ) * (piVar n k : ℝ) ≤
        (2 / 25 : ℝ) * (piG n k : ℝ) - (41 / 20 : ℝ) * (piVar n k : ℝ) * (betaQ n : ℝ) := by
      have hb41 : (41 / 20 : ℝ) * (betaQ n : ℝ) ≤ 41 / 2400 := by
        unfold betaQ; push_cast
        rw [show (41 / 20 : ℝ) * (1 / (40 * (n : ℝ))) = 41 / (800 * (n : ℝ)) by ring]
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2400)]
        linarith
      have hbV : (piVar n k : ℝ) * ((41 / 20 : ℝ) * (betaQ n : ℝ)) ≤ (piVar n k : ℝ) * (41 / 2400) :=
        mul_le_mul_of_nonneg_left hb41 (le_of_lt hL5.1.2.2)
      linarith [hL5.2.2.1, hL5.1.2.2, hbV]
    have hmul_gap := mul_le_mul_of_nonneg_right hcoeff_gap (show 0 ≤ 1 - pV by linarith)
    linarith [hleB, hG_le, hV_le, hmul_gap]
  have hpV_gap : 1 - pV < (alphaQ : ℝ) * (betaQ n : ℝ) / (k : ℝ) := by
    have hLobj : Lambda (redMarginals G k) s r ≤ margin (redMarginals G k) s r .obj :=
      Lambda_le_margin (redMarginals G k) s r .obj
    have hTle : (4 / 25 : ℝ) * (piG n k : ℝ) +
        (piVar n k : ℝ) * (alphaQ : ℝ) * (betaQ n : ℝ) *
          (∑ v : Fin n, r (.vertex v) * xWorld s (.var v)) ≤ (TYesQ n k : ℝ) := by
      have hpos : 0 ≤ (piVar n k : ℝ) * (alphaQ : ℝ) * (betaQ n : ℝ) :=
        mul_nonneg (mul_nonneg (le_of_lt hL5.1.2.2) (le_of_lt halpha_pos)) (le_of_lt hbeta_pos)
      have hm := mul_le_mul_of_nonneg_left hrx_le2 hpos
      rw [hTYesR]; linarith
    have h1 : (1 / 4 : ℝ) * (piVar n k : ℝ) * (1 - pV) < (1 / 4 : ℝ) * (DeltaQ n k : ℝ) := by
      linarith [hlt, hLobj, hMobj_le, hTle]
    rw [hDeltaR] at h1
    have h2 : (piVar n k : ℝ) * (1 - pV) < (piVar n k : ℝ) * ((alphaQ : ℝ) * (betaQ n : ℝ) / (k : ℝ)) := by
      linarith [show (piVar n k : ℝ) * (alphaQ : ℝ) * (betaQ n : ℝ) / (k : ℝ) =
        (piVar n k : ℝ) * ((alphaQ : ℝ) * (betaQ n : ℝ) / (k : ℝ)) by ring]
    exact lt_of_mul_lt_mul_left h2 (le_of_lt hL5.1.2.2)
  have hV_eq5 : (piVar n k : ℝ) * (betaQ n : ℝ) * (∑ v : Fin n, xWorld s (.var v) * yVar v) <
      2 * (piVar n k : ℝ) * (alphaQ : ℝ) * (betaQ n : ℝ) + (1 / 4 : ℝ) * (DeltaQ n k : ℝ) := by
    have hb41 : (41 / 20 : ℝ) * (betaQ n : ℝ) < 1 / 4 := by
      unfold betaQ; push_cast
      rw [show (41 / 20 : ℝ) * (1 / (40 * (n : ℝ))) = 41 / (800 * (n : ℝ)) by ring]
      rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
      linarith
    have hpos_pVb : 0 ≤ (piVar n k : ℝ) * (betaQ n : ℝ) :=
      mul_nonneg (le_of_lt hL5.1.2.2) (le_of_lt hbeta_pos)
    have h1 : (piVar n k : ℝ) * (betaQ n : ℝ) * (∑ v : Fin n, xWorld s (.var v) * yVar v) ≤
        (piVar n k : ℝ) * (alphaQ : ℝ) * (betaQ n : ℝ) *
          (∑ v : Fin n, r (.vertex v) * xWorld s (.var v)) +
        ((41 / 20 : ℝ) * (betaQ n : ℝ)) * ((piVar n k : ℝ) * (1 - pV)) := by
      have hm := mul_le_mul_of_nonneg_left hxy hpos_pVb
      linarith
    have h1b : (piVar n k : ℝ) * (alphaQ : ℝ) * (betaQ n : ℝ) *
        (∑ v : Fin n, r (.vertex v) * xWorld s (.var v)) ≤
        2 * (piVar n k : ℝ) * (alphaQ : ℝ) * (betaQ n : ℝ) := by
      have hpos : 0 ≤ (piVar n k : ℝ) * (alphaQ : ℝ) * (betaQ n : ℝ) :=
        mul_nonneg (mul_nonneg (le_of_lt hL5.1.2.2) (le_of_lt halpha_pos)) (le_of_lt hbeta_pos)
      have hm := mul_le_mul_of_nonneg_left hrx_le2 hpos
      linarith
    have h2 : (piVar n k : ℝ) * (1 - pV) < (DeltaQ n k : ℝ) := by
      rw [hDeltaR]
      have hm := mul_lt_mul_of_pos_left hpV_gap hL5.1.2.2
      linarith [show (piVar n k : ℝ) * ((alphaQ : ℝ) * (betaQ n : ℝ) / (k : ℝ)) =
        (piVar n k : ℝ) * (alphaQ : ℝ) * (betaQ n : ℝ) / (k : ℝ) by ring]
    have h3 : ((41 / 20 : ℝ) * (betaQ n : ℝ)) * ((piVar n k : ℝ) * (1 - pV)) <
        (1 / 4 : ℝ) * (DeltaQ n k : ℝ) := by
      have hnonneg_tail : 0 ≤ (piVar n k : ℝ) * (1 - pV) :=
        mul_nonneg (le_of_lt hL5.1.2.2) (by linarith)
      have hstep1 : ((41 / 20 : ℝ) * (betaQ n : ℝ)) * ((piVar n k : ℝ) * (1 - pV)) ≤
          (1 / 4 : ℝ) * ((piVar n k : ℝ) * (1 - pV)) :=
        mul_le_mul_of_nonneg_right (le_of_lt hb41) hnonneg_tail
      linarith only [hstep1, h2]
    linarith only [h1, h1b, h3]
  exact ⟨hMobj_le, hpV_gap, hV_eq5⟩

-- Step B helper: eq. (6) and (7)
private lemma soundness_stepB {n k : ℕ} (G : UndirectedGraph n)
    (hn : 3 ≤ n) (hk : 2 ≤ k)
    {s : Alphabet n → Alphabet n → ℝ} (hs : IsSymmScore s)
    {r : CheapSrc G → ℝ} (hr : IsAuditDist r)
    (hlt : (TYesQ n k : ℝ) - (1 / 4 : ℝ) * (DeltaQ n k : ℝ) < Lambda (redMarginals G k) s r)
    (hV_eq5 : (piVar n k : ℝ) * (betaQ n : ℝ) *
      (∑ v : Fin n, xWorld s (.var v) * (∑ j : CheapSrc G, r j * (DeltaVar v (some j) : ℝ))) <
      2 * (piVar n k : ℝ) * (alphaQ : ℝ) * (betaQ n : ℝ) + (1 / 4 : ℝ) * (DeltaQ n k : ℝ))
    (u : Fin n) :
    r (.vertex u) < 1 / (k : ℝ) + 3 * (alphaQ : ℝ) * (betaQ n : ℝ) / (2 * (k : ℝ)) ∧
    r (.vertex u) < 11 / (10 * (k : ℝ)) := by
  have hprom := lemma6_satisfiesPromise G hn hk
  have hsymm := A_mat_symm hprom hs.1
  have hL5 := lemma5_real hn hk
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hbeta_pos := betaR_pos hn
  have halpha_pos := alphaR_pos
  have hTYesR := TYesR_eq n k
  have hDeltaR := DeltaR_eq n k
  have hglob := soundness_global_bounds hn hs hr
  set Dr : ℝ := ∑ j : CheapSrc G, r j * (deltaG (some j) : ℝ)
  have hLcap : Lambda (redMarginals G k) s r ≤ margin (redMarginals G k) s r (.cap u) :=
    Lambda_le_margin (redMarginals G k) s r (.cap u)
  have hleB : margin (redMarginals G k) s r (.cap u) ≤
      ∑ j : CheapSrc G, r j * BOfMat (A_mat (redMarginals G k) s) (.cap u) j :=
    lemma1_margin_le_B (A_mat (redMarginals G k) s) hsymm r hr.2 (.cap u)
  rw [Br_red_eval G hs r (.cap u)] at hleB
  have hd : (deltaG (some (.cap u : CheapSrc G)) : ℝ) = 1 / 10 := by simp [deltaG]
  have hD : ∀ v : Fin n, (DeltaVar v (some (.cap u : CheapSrc G)) : ℝ) = (betaQ n : ℝ) := fun v => by simp [DeltaVar]
  rw [hd] at hleB
  simp_rw [hD] at hleB
  have hG_le : (piG n k : ℝ) * (1 / 10 : ℝ) * xWorld s .guard *
        (∑ j : CheapSrc G, r j * (deltaG (some j) : ℝ)) ≤ (2 / 25 : ℝ) * (piG n k : ℝ) := by
    have hDr0 : 0 ≤ Dr := by linarith only [hglob.2.1.1]
    have hDr_hi : Dr ≤ 2 / 5 := by linarith only [hglob.2.1.2, hglob.1.2]
    have h1 : (1 / 10 : ℝ) * xWorld s .guard * Dr ≤ 2 / 25 := by
      have hxDr : xWorld s .guard * Dr ≤ 2 * Dr :=
        mul_le_mul_of_nonneg_right (xWorld_bounds hs .guard).2 hDr0
      linarith only [hxDr, hDr_hi]
    have hm := mul_le_mul_of_nonneg_left h1 (le_of_lt hL5.1.1)
    linarith only [hm]
  have hCsum : ∑ u' : Fin n,
      (gammaCap u' (some (.cap u : CheapSrc G)) : ℝ) * xWorld s (.cap u') *
        (∑ j : CheapSrc G, r j * (gammaCap u' (some j) : ℝ)) =
      (1 / 3 : ℝ) * xWorld s (.cap u) * (∑ j : CheapSrc G, r j * (gammaCap u (some j) : ℝ)) := by
    rw [sum_eq_single u]
    · simp [gammaCap]
    · intro u' _ hne; simp [gammaCap, Ne.symm hne]
    · intro h; exact absurd (mem_univ u) h
  rw [hCsum] at hleB
  have hrg0 : 0 ≤ ∑ j : CheapSrc G, r j * (gammaCap u (some j) : ℝ) :=
    sum_nonneg fun j _ => mul_nonneg (hr.1 j) (by exact_mod_cast (gammaCap_bounds u _).1)
  have hrg_le : ∑ j : CheapSrc G, r j * (gammaCap u (some j) : ℝ) ≤ (1 / 3 : ℝ) * (1 - r (.vertex u)) := by
    have h1 : ∑ j : CheapSrc G, r j * (gammaCap u (some j) : ℝ) ≤
        ∑ j : CheapSrc G, if j = .vertex u then 0 else (1 / 3 : ℝ) * r j := by
      refine sum_le_sum fun j _ => ?_
      by_cases hj : j = .vertex u
      · subst hj; simp [gammaCap]
      · simp only [hj, ↓reduceIte]
        have hgle : (gammaCap u (some j) : ℝ) ≤ 1 / 3 := by
          have h := Rat.cast_le (K := ℝ).mpr (gammaCap_bounds u (some j)).2
          push_cast at h; exact h
        have hm := mul_le_mul_of_nonneg_left hgle (hr.1 j)
        linarith
    have h2 : (∑ j : CheapSrc G, if j = .vertex u then 0 else (1 / 3 : ℝ) * r j) +
        (1 / 3 : ℝ) * r (.vertex u) = (1 / 3 : ℝ) * ∑ j : CheapSrc G, r j := by
      rw [mul_sum, ← add_sum_erase _ _ (mem_univ (.vertex u))]
      rw [← add_sum_erase _ _ (mem_univ (.vertex u)), if_pos rfl, zero_add]
      have h3 : ∑ j ∈ Finset.univ.erase (.vertex u),
          (if j = .vertex u then 0 else (1 / 3 : ℝ) * r j) =
          ∑ j ∈ Finset.univ.erase (.vertex u), (1 / 3 : ℝ) * r j := by
        refine sum_congr rfl fun j hj => by simp [ne_of_mem_erase hj]
      rw [h3]; ring
    rw [hr.2, mul_one] at h2
    linarith
  have hC_le : (piCap n k : ℝ) * ((1 / 3 : ℝ) * xWorld s (.cap u) *
        (∑ j : CheapSrc G, r j * (gammaCap u (some j) : ℝ))) ≤
      (2 / 25 : ℝ) * (piG n k : ℝ) - (2 / 9 : ℝ) * (piCap n k : ℝ) * (r (.vertex u) - 1 / (k : ℝ)) := by
    have hstep1 : (1 / 3 : ℝ) * xWorld s (.cap u) *
        (∑ j : CheapSrc G, r j * (gammaCap u (some j) : ℝ)) ≤
        (2 / 9 : ℝ) * (1 - r (.vertex u)) := by
      have hx : xWorld s (.cap u) * (∑ j : CheapSrc G, r j * (gammaCap u (some j) : ℝ)) ≤
          2 * (∑ j : CheapSrc G, r j * (gammaCap u (some j) : ℝ)) :=
        mul_le_mul_of_nonneg_right (xWorld_bounds hs (.cap u)).2 hrg0
      linarith
    have hm := mul_le_mul_of_nonneg_left hstep1 (le_of_lt hL5.1.2.1)
    have hstep2 : (piCap n k : ℝ) * ((2 / 9 : ℝ) * (1 - r (.vertex u))) =
        (2 / 9 : ℝ) * (piCap n k : ℝ) * (1 - 1 / (k : ℝ)) -
        (2 / 9 : ℝ) * (piCap n k : ℝ) * (r (.vertex u) - 1 / (k : ℝ)) := by ring
    linarith [hm, hstep2, hL5.2.1.2]
  have hV_eq : ∑ v : Fin n, (betaQ n : ℝ) * xWorld s (.var v) *
        (∑ j : CheapSrc G, r j * (DeltaVar v (some j) : ℝ)) =
      (betaQ n : ℝ) * ∑ v : Fin n, xWorld s (.var v) *
        (∑ j : CheapSrc G, r j * (DeltaVar v (some j) : ℝ)) := by
    rw [mul_sum]; refine sum_congr rfl fun v _ => by ring
  rw [hV_eq] at hleB
  have hcomb : (2 / 9 : ℝ) * (piCap n k : ℝ) * (r (.vertex u) - 1 / (k : ℝ)) <
      (1 / 2 : ℝ) * (DeltaQ n k : ℝ) := by
    have hV5' : (piVar n k : ℝ) * ((betaQ n : ℝ) * ∑ v : Fin n, xWorld s (.var v) *
        (∑ j : CheapSrc G, r j * (DeltaVar v (some j) : ℝ))) <
        2 * (piVar n k : ℝ) * (alphaQ : ℝ) * (betaQ n : ℝ) + (1 / 4 : ℝ) * (DeltaQ n k : ℝ) := by
      rw [← mul_assoc]; exact hV_eq5
    linarith only [hlt, hLcap, hleB, hG_le, hC_le, hV5', hTYesR]
  have hru1 : r (.vertex u) < 1 / (k : ℝ) + 3 * (alphaQ : ℝ) * (betaQ n : ℝ) / (2 * (k : ℝ)) := by
    by_cases hru_gt : r (.vertex u) ≤ 1 / (k : ℝ)
    · have hpos3 : (0 : ℝ) < 3 * (alphaQ : ℝ) * (betaQ n : ℝ) / (2 * (k : ℝ)) := by
        exact div_pos (mul_pos (mul_pos (by norm_num) halpha_pos) hbeta_pos) (by linarith)
      linarith
    · push_neg at hru_gt
      have h1 : (1 / 3 : ℝ) * (piVar n k : ℝ) * (r (.vertex u) - 1 / (k : ℝ)) <
          (1 / 2 : ℝ) * (DeltaQ n k : ℝ) := by
        have hm := mul_lt_mul_of_pos_right hL5.2.2.2 (show 0 < r (.vertex u) - 1 / (k : ℝ) by linarith)
        linarith
      rw [hDeltaR] at h1
      have h2 : (1 / 3 : ℝ) * (piVar n k : ℝ) * (r (.vertex u) - 1 / (k : ℝ)) <
          (1 / 3 : ℝ) * (piVar n k : ℝ) * (3 * (alphaQ : ℝ) * (betaQ n : ℝ) / (2 * (k : ℝ))) := by
        linarith [show (1 / 2 : ℝ) * ((piVar n k : ℝ) * (alphaQ : ℝ) * (betaQ n : ℝ) / (k : ℝ)) =
          (1 / 3 : ℝ) * (piVar n k : ℝ) * (3 * (alphaQ : ℝ) * (betaQ n : ℝ) / (2 * (k : ℝ))) by ring]
      have h3 := lt_of_mul_lt_mul_left h2 (by linarith [hL5.1.2.2])
      linarith
  have hru2 : r (.vertex u) < 11 / (10 * (k : ℝ)) := by
    have h2 : 3 * (alphaQ : ℝ) * (betaQ n : ℝ) / (2 * (k : ℝ)) < 1 / (10 * (k : ℝ)) := by
      unfold alphaQ betaQ; push_cast
      have hden : (0 : ℝ) < 3200 * (n : ℝ) * (k : ℝ) := by positivity
      rw [show 3 * (1 / 40 : ℝ) * (1 / (40 * (n : ℝ))) / (2 * (k : ℝ)) =
          3 / (3200 * (n : ℝ) * (k : ℝ)) by ring]
      rw [div_lt_div_iff₀ hden (by positivity : (0 : ℝ) < 10 * (k : ℝ))]
      nlinarith only [hnR, hkR]
    have heq : 1 / (k : ℝ) + 1 / (10 * (k : ℝ)) = 11 / (10 * (k : ℝ)) := by
      have hkne : (k : ℝ) ≠ 0 := ne_of_gt (by linarith only [hkR])
      field_simp [hkne]; ring
    linarith only [hru1, h2, heq]
  exact ⟨hru1, hru2⟩

private lemma soundness_stepC_arith {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n - 1) :
    (DeltaQ n k : ℝ) / (2 * (piVar n k : ℝ)) < 1 / 1000 ∧
    2 * ((k : ℝ) + (n : ℝ)) * (betaQ n : ℝ) ^ 2 < 1 / 1000 := by
  have hL5 := lemma5_real hn hk
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hknR : (k : ℝ) < (n : ℝ) := by
    have : k < n := by omega
    exact_mod_cast this
  have hDeltaR : (DeltaQ n k : ℝ) =
      (piVar n k : ℝ) * (alphaQ : ℝ) * (betaQ n : ℝ) / (k : ℝ) := by
    unfold DeltaQ; push_cast; ring
  constructor
  · rw [hDeltaR]
    have hpiVne : (piVar n k : ℝ) ≠ 0 := ne_of_gt hL5.1.2.2
    have hsimp : (piVar n k : ℝ) * (alphaQ : ℝ) * (betaQ n : ℝ) / (k : ℝ) / (2 * (piVar n k : ℝ)) =
        (alphaQ : ℝ) * (betaQ n : ℝ) / (2 * (k : ℝ)) := by field_simp [hpiVne]
    rw [hsimp]
    unfold alphaQ betaQ; push_cast
    have hden : (0 : ℝ) < 3200 * (n : ℝ) * (k : ℝ) := by positivity
    rw [show (1 / 40 : ℝ) * (1 / (40 * (n : ℝ))) / (2 * (k : ℝ)) =
        1 / (3200 * (n : ℝ) * (k : ℝ)) by ring]
    rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 1000)]
    nlinarith only [hnR, hkR]
  · unfold betaQ; push_cast
    have hden : (0 : ℝ) < 1600 * (n : ℝ) ^ 2 := by positivity
    rw [show 2 * ((k : ℝ) + (n : ℝ)) * (1 / (40 * (n : ℝ))) ^ 2 =
        (2 * ((k : ℝ) + (n : ℝ))) / (1600 * (n : ℝ) ^ 2) by ring]
    rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 1000)]
    nlinarith only [hnR, hknR]

-- Step C part 1: Upper bound on M_e(s, r) for every non-edge e = (a, b)
private lemma soundness_stepC_margin {n k : ℕ} (G : UndirectedGraph n)
    (hn : 3 ≤ n) (hk : 2 ≤ k)
    {s : Alphabet n → Alphabet n → ℝ} (hs : IsSymmScore s)
    {r : CheapSrc G → ℝ} (hr : IsAuditDist r)
    (hpV_gap : 1 - ∑ v : Fin n, r (.vertex v) < (alphaQ : ℝ) * (betaQ n : ℝ) / (k : ℝ))
    (hV_eq5 : (piVar n k : ℝ) * (betaQ n : ℝ) *
      (∑ v : Fin n, xWorld s (.var v) * (∑ j : CheapSrc G, r j * (DeltaVar v (some j) : ℝ))) <
      2 * (piVar n k : ℝ) * (alphaQ : ℝ) * (betaQ n : ℝ) + (1 / 4 : ℝ) * (DeltaQ n k : ℝ))
    (hru_11_10 : ∀ u : Fin n, r (.vertex u) < 11 / (10 * (k : ℝ)))
    (e : NonEdge G) :
    margin (redMarginals G k) s r (.nonEdge e) <
      (TYesQ n k : ℝ) + (1 / 4 : ℝ) * (DeltaQ n k : ℝ) +
      (piVar n k : ℝ) * ((rhoQ : ℝ) ^ 2 * (2 - xWorld s (.var e.1.1) - xWorld s (.var e.1.2)) +
        2 * ((k : ℝ) + (n : ℝ)) * (betaQ n : ℝ) ^ 2 + 3 * (alphaQ : ℝ) / 2) := by
  have hprom := lemma6_satisfiesPromise G hn hk
  have hsymm := A_mat_symm hprom hs.1
  have hL5 := lemma5_real hn hk
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hbeta_pos := betaR_pos hn
  have halpha_pos := alphaR_pos
  have hTYesR := TYesR_eq n k
  have hglob := soundness_global_bounds hn hs hr
  set pV : ℝ := ∑ v : Fin n, r (.vertex v)
  set Dr : ℝ := ∑ j : CheapSrc G, r j * (deltaG (some j) : ℝ)
  set yVar : Fin n → ℝ := fun v => ∑ j : CheapSrc G, r j * (DeltaVar v (some j) : ℝ)
  set a : Fin n := e.1.1
  set b : Fin n := e.1.2
  have hab_ne : a ≠ b := e.fst_ne_snd
  have hleBD : margin (redMarginals G k) s r (.nonEdge e) ≤
      (∑ j : CheapSrc G, r j * BOfMat (A_mat (redMarginals G k) s) (.nonEdge e) j) +
      (A_mat (redMarginals G k) s (some (.nonEdge e)) none -
       A_mat (redMarginals G k) s (some (.nonEdge e)) (some (.nonEdge e))) :=
    lemma1_margin_le_B_add_diff (A_mat (redMarginals G k) s) hsymm r hr.2 (.nonEdge e)
  rw [Br_red_eval G hs r (.nonEdge e), diff_red_decomp G s hs.1 (.nonEdge e)] at hleBD
  have hG_725 :
      (piG n k : ℝ) * (deltaG (some (.nonEdge e)) : ℝ) * xWorld s .guard * Dr +
      (piG n k : ℝ) * (guardMat G s (some (.nonEdge e)) none - guardMat G s (some (.nonEdge e)) (some (.nonEdge e))) ≤
      (4 / 25 : ℝ) * (piG n k : ℝ) +
      2 * (piVar n k : ℝ) * ((rhoQ : ℝ) ^ 2 + (k : ℝ) * (betaQ n : ℝ) ^ 2) := by
    have hB_G : (deltaG (some (.nonEdge e)) : ℝ) * xWorld s .guard * Dr =
        ∑ j : CheapSrc G, r j * BOfMat (guardMat G s) (.nonEdge e) j := by
      simp_rw [guardMat, lemma3_asym_B _ _ _ (fun x => (deltaG x : ℝ)) (by simp [deltaG]) (.nonEdge e)]
      dsimp only [Dr, xWorld]
      rw [mul_sum]; refine sum_congr rfl fun j _ => by ring
    have h725 := lemma3_asym_combined_le_7_25
      (show 0 ≤ sAlpha s .guard ∧ sAlpha s .guard ≤ 1 from hs.2 (.guard, false) (.guard, false))
      (show 0 ≤ sBeta s .guard ∧ sBeta s .guard ≤ 1 from hs.2 (.guard, true) (.guard, true))
      (show 0 ≤ sGamma s .guard ∧ sGamma s .guard ≤ 1 from hs.2 (.guard, false) (.guard, true))
      (lam := fun x => (deltaG x : ℝ)) (by simp [deltaG]) hr
      (i := .nonEdge e) (by simp [deltaG])
      (fun j => by
        dsimp only; have hb := deltaG_bounds (some j)
        exact ⟨by exact_mod_cast hb.1, by have h := Rat.cast_le (K := ℝ).mpr hb.2; push_cast at h; exact h⟩)
    change (∑ j : CheapSrc G, r j * BOfMat (guardMat G s) (.nonEdge e) j) +
      (guardMat G s (some (.nonEdge e)) none - guardMat G s (some (.nonEdge e)) (some (.nonEdge e))) ≤ 7 / 25 at h725
    rw [← hB_G] at h725
    have hm := mul_le_mul_of_nonneg_left h725 (le_of_lt hL5.1.1)
    linarith only [hm, hL5.2.1.1]
  have hC_zero1 : ∑ u : Fin n,
      (gammaCap u (some (.nonEdge e)) : ℝ) * xWorld s (.cap u) *
        (∑ j : CheapSrc G, r j * (gammaCap u (some j) : ℝ)) = 0 :=
    sum_eq_zero fun u _ => by simp [gammaCap]
  have hC_zero2 : ∑ u : Fin n,
      (capMat G s u (some (.nonEdge e)) none - capMat G s u (some (.nonEdge e)) (some (.nonEdge e))) = 0 :=
    sum_eq_zero fun u _ => by
      unfold capMat; rw [lemma3_asym_diff _ _ _ (fun x => (gammaCap u x : ℝ)) (by simp [gammaCap])]; simp [gammaCap]
  rw [hC_zero1, hC_zero2, mul_zero, add_zero, add_zero] at hleBD
  have hVB_split :
      ∑ v : Fin n, (DeltaVar v (some (.nonEdge e)) : ℝ) * xWorld s (.var v) * yVar v =
      (betaQ n : ℝ) * (∑ v : Fin n, xWorld s (.var v) * yVar v) +
      ((rhoQ : ℝ) - (betaQ n : ℝ)) * (xWorld s (.var a) * yVar a + xWorld s (.var b) * yVar b) := by
    have h1 : ∀ v : Fin n,
        (DeltaVar v (some (.nonEdge e)) : ℝ) * xWorld s (.var v) * yVar v =
        (betaQ n : ℝ) * (xWorld s (.var v) * yVar v) +
        (if e.mem v then ((rhoQ : ℝ) - (betaQ n : ℝ)) * (xWorld s (.var v) * yVar v) else 0) := by
      intro v; by_cases hm : e.mem v <;> simp [DeltaVar, hm] <;> ring
    simp_rw [h1, sum_add_distrib, ← mul_sum]
    congr 1
    rw [← sum_filter]
    have hfilt : Finset.univ.filter (fun v : Fin n => e.mem v) = ({a, b} : Finset (Fin n)) := by
      ext v; simp [NonEdge.mem, a, b]
    rw [hfilt, sum_pair hab_ne]; ring
  set F : Finset (Fin n) := univ.filter (fun v : Fin n => ¬ e.mem v)
  have hVD_split :
      ∑ v : Fin n, (DeltaVar v (some (.nonEdge e)) : ℝ) ^ 2 * xWorld s (.var v) =
      (rhoQ : ℝ) ^ 2 * (xWorld s (.var a) + xWorld s (.var b)) +
      (betaQ n : ℝ) ^ 2 * ∑ v ∈ F, xWorld s (.var v) := by
    rw [(sum_filter_add_sum_filter_not univ (fun v : Fin n => e.mem v)
      (fun v : Fin n => (DeltaVar v (some (.nonEdge e)) : ℝ) ^ 2 * xWorld s (.var v))).symm]
    have hfilt : univ.filter (fun v : Fin n => e.mem v) = ({a, b} : Finset (Fin n)) := by
      ext v; simp [NonEdge.mem, a, b]
    rw [hfilt, sum_pair hab_ne,
      show (DeltaVar a (some (.nonEdge e)) : ℝ) = (rhoQ : ℝ) by simp [DeltaVar, show e.mem a from Or.inl rfl],
      show (DeltaVar b (some (.nonEdge e)) : ℝ) = (rhoQ : ℝ) by simp [DeltaVar, show e.mem b from Or.inr rfl]]
    have hrest : ∑ v ∈ F, (DeltaVar v (some (.nonEdge e)) : ℝ) ^ 2 * xWorld s (.var v) =
        (betaQ n : ℝ) ^ 2 * ∑ v ∈ F, xWorld s (.var v) := by
      rw [mul_sum]; exact sum_congr rfl fun v hv => by simp [DeltaVar, (mem_filter.mp hv).2]
    change (rhoQ : ℝ) ^ 2 * xWorld s (.var a) + (rhoQ : ℝ) ^ 2 * xWorld s (.var b) +
      ∑ v ∈ F, (DeltaVar v (some (.nonEdge e)) : ℝ) ^ 2 * xWorld s (.var v) = _
    rw [hrest]; ring
  have hy_ub : ∀ u : Fin n, yVar u < 3 * (alphaQ : ℝ) / (2 * (k : ℝ)) := by
    intro u
    have h1 := (hglob.2.2.1 u).2
    have h3 : (rhoQ : ℝ) * (1 - pV) < (alphaQ : ℝ) / (4 * (k : ℝ)) := by
      have hb_lt : (betaQ n : ℝ) < 1 / 2 := by
        unfold betaQ; push_cast; rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]; linarith
      have hs1 := mul_lt_mul_of_pos_left hpV_gap (by unfold rhoQ; norm_num : (0 : ℝ) < (rhoQ : ℝ))
      have hs2 := mul_lt_mul_of_pos_left
        (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hb_lt halpha_pos) (by linarith : (0 : ℝ) < (k : ℝ)))
        (by unfold rhoQ; norm_num : (0 : ℝ) < (rhoQ : ℝ))
      have heq : (rhoQ : ℝ) * ((alphaQ : ℝ) * (1 / 2 : ℝ) / (k : ℝ)) = (alphaQ : ℝ) / (4 * (k : ℝ)) := by
        unfold rhoQ; push_cast; ring
      linarith
    have hs3 := mul_lt_mul_of_pos_left (hru_11_10 u) halpha_pos
    have hdiff : 3 * (alphaQ : ℝ) / (2 * (k : ℝ)) -
        ((alphaQ : ℝ) * (11 / (10 * (k : ℝ))) + (alphaQ : ℝ) / (4 * (k : ℝ))) =
        3 * (alphaQ : ℝ) / (20 * (k : ℝ)) := by field_simp [show (k : ℝ) ≠ 0 by linarith]; ring
    have hpos : (0 : ℝ) < 3 * (alphaQ : ℝ) / (20 * (k : ℝ)) :=
      div_pos (mul_pos (by norm_num) halpha_pos) (by linarith)
    linarith
  have hxy_ab : ((rhoQ : ℝ) - (betaQ n : ℝ)) *
      (xWorld s (.var a) * yVar a + xWorld s (.var b) * yVar b) < 3 * (alphaQ : ℝ) / 2 := by
    have hrb0 : (0 : ℝ) < (rhoQ : ℝ) - (betaQ n : ℝ) := by
      unfold rhoQ betaQ; push_cast
      have : (1 : ℝ) / (40 * (n : ℝ)) < 1 / 2 := by rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]; linarith
      linarith
    have hrb_le : (rhoQ : ℝ) - (betaQ n : ℝ) ≤ 1 / 2 := by unfold rhoQ; push_cast; linarith
    have hsum_le : xWorld s (.var a) * yVar a + xWorld s (.var b) * yVar b ≤ 2 * (yVar a + yVar b) := by
      have ha1 := mul_le_mul_of_nonneg_right (xWorld_bounds hs (.var a)).2 (hglob.2.2.1 a).1
      have hb1 := mul_le_mul_of_nonneg_right (xWorld_bounds hs (.var b)).2 (hglob.2.2.1 b).1
      linarith
    have hyab_lt : yVar a + yVar b < 3 * (alphaQ : ℝ) / (k : ℝ) := by
      have ha := hy_ub a; have hb := hy_ub b
      have heq : 3 * (alphaQ : ℝ) / (2 * (k : ℝ)) + 3 * (alphaQ : ℝ) / (2 * (k : ℝ)) = 3 * (alphaQ : ℝ) / (k : ℝ) := by ring
      linarith only [ha, hb, heq]
    have h0_ab : 0 ≤ yVar a + yVar b := add_nonneg (hglob.2.2.1 a).1 (hglob.2.2.1 b).1
    have h1 := mul_le_mul_of_nonneg_left hsum_le (le_of_lt hrb0)
    have h2 := mul_le_mul_of_nonneg_right hrb_le (show 0 ≤ 2 * (yVar a + yVar b) by linarith)
    have h3 : 3 * (alphaQ : ℝ) / (k : ℝ) ≤ 3 * (alphaQ : ℝ) / 2 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hkR
    linarith
  have hrest_x : -(betaQ n : ℝ) ^ 2 * (∑ v ∈ F, xWorld s (.var v)) ≤ 2 * (n : ℝ) * (betaQ n : ℝ) ^ 2 := by
    have hsum_ge : -(2 * (n : ℝ)) ≤ ∑ v ∈ F, xWorld s (.var v) := by
      calc -(2 * (n : ℝ)) ≤ -2 * (F.card : ℝ) := by
            have hcardR : (F.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by simpa using card_le_univ F : F.card ≤ n)
            linarith
        _ = ∑ _v ∈ F, (-2 : ℝ) := by simp [sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ v ∈ F, xWorld s (.var v) := sum_le_sum fun v _ => (xWorld_bounds hs (.var v)).1
    have hm := mul_le_mul_of_nonneg_left hsum_ge (sq_nonneg (betaQ n : ℝ))
    linarith
  change margin (redMarginals G k) s r (.nonEdge e) ≤
      (piG n k : ℝ) * (deltaG (some (.nonEdge e)) : ℝ) * xWorld s .guard * Dr +
      (piVar n k : ℝ) * ∑ v : Fin n, (DeltaVar v (some (.nonEdge e)) : ℝ) * xWorld s (.var v) * yVar v +
      ((piG n k : ℝ) * (guardMat G s (some (.nonEdge e)) none - guardMat G s (some (.nonEdge e)) (some (.nonEdge e))) -
       (piVar n k : ℝ) * ∑ v : Fin n, (DeltaVar v (some (.nonEdge e)) : ℝ) ^ 2 * xWorld s (.var v)) at hleBD
  rw [hVB_split, hVD_split] at hleBD
  have hV5' : (piVar n k : ℝ) * ((betaQ n : ℝ) * ∑ v : Fin n, xWorld s (.var v) * yVar v) <
      2 * (piVar n k : ℝ) * (alphaQ : ℝ) * (betaQ n : ℝ) + (1 / 4 : ℝ) * (DeltaQ n k : ℝ) := by
    rw [← mul_assoc]; exact hV_eq5
  have hm1 := mul_lt_mul_of_pos_left hxy_ab hL5.1.2.2
  have hm2 := mul_le_mul_of_nonneg_left hrest_x (le_of_lt hL5.1.2.2)
  have hrew :
      (4 / 25 : ℝ) * (piG n k : ℝ) + 2 * (piVar n k : ℝ) * ((rhoQ : ℝ) ^ 2 + (k : ℝ) * (betaQ n : ℝ) ^ 2) +
        (2 * (piVar n k : ℝ) * (alphaQ : ℝ) * (betaQ n : ℝ) + (1 / 4 : ℝ) * (DeltaQ n k : ℝ)) +
        (piVar n k : ℝ) * (3 * (alphaQ : ℝ) / 2) -
        (piVar n k : ℝ) * ((rhoQ : ℝ) ^ 2 * (xWorld s (.var a) + xWorld s (.var b))) +
        (piVar n k : ℝ) * (2 * (n : ℝ) * (betaQ n : ℝ) ^ 2) =
      (TYesQ n k : ℝ) + (1 / 4 : ℝ) * (DeltaQ n k : ℝ) +
        (piVar n k : ℝ) * ((rhoQ : ℝ) ^ 2 * (2 - xWorld s (.var a) - xWorld s (.var b)) +
          2 * ((k : ℝ) + (n : ℝ)) * (betaQ n : ℝ) ^ 2 + 3 * (alphaQ : ℝ) / 2) := by
    rw [hTYesR]; ring
  have hsplit_bd :
      (piVar n k : ℝ) * ((betaQ n : ℝ) * ∑ v : Fin n, xWorld s (.var v) * yVar v +
          ((rhoQ : ℝ) - (betaQ n : ℝ)) * (xWorld s (.var a) * yVar a + xWorld s (.var b) * yVar b)) -
      (piVar n k : ℝ) * ((rhoQ : ℝ) ^ 2 * (xWorld s (.var a) + xWorld s (.var b)) +
          (betaQ n : ℝ) ^ 2 * ∑ v ∈ F, xWorld s (.var v)) =
      (piVar n k : ℝ) * ((betaQ n : ℝ) * ∑ v : Fin n, xWorld s (.var v) * yVar v) +
      (piVar n k : ℝ) * (((rhoQ : ℝ) - (betaQ n : ℝ)) * (xWorld s (.var a) * yVar a + xWorld s (.var b) * yVar b)) -
      (piVar n k : ℝ) * ((rhoQ : ℝ) ^ 2 * (xWorld s (.var a) + xWorld s (.var b))) +
      (piVar n k : ℝ) * (-(betaQ n : ℝ) ^ 2 * ∑ v ∈ F, xWorld s (.var v)) := by ring
  linarith only [hleBD, hsplit_bd, hG_725, hV5', hm1, hm2, hrew]

-- Step C part 2: Extracting x_a + x_b < 11 / 5 (eq. 8)
private lemma soundness_stepC {n k : ℕ} (G : UndirectedGraph n)
    (hn : 3 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n - 1)
    {s : Alphabet n → Alphabet n → ℝ} (hs : IsSymmScore s)
    {r : CheapSrc G → ℝ} (hr : IsAuditDist r)
    (hlt : (TYesQ n k : ℝ) - (1 / 4 : ℝ) * (DeltaQ n k : ℝ) < Lambda (redMarginals G k) s r)
    (hpV_gap : 1 - ∑ v : Fin n, r (.vertex v) < (alphaQ : ℝ) * (betaQ n : ℝ) / (k : ℝ))
    (hV_eq5 : (piVar n k : ℝ) * (betaQ n : ℝ) *
      (∑ v : Fin n, xWorld s (.var v) * (∑ j : CheapSrc G, r j * (DeltaVar v (some j) : ℝ))) <
      2 * (piVar n k : ℝ) * (alphaQ : ℝ) * (betaQ n : ℝ) + (1 / 4 : ℝ) * (DeltaQ n k : ℝ))
    (hru_11_10 : ∀ u : Fin n, r (.vertex u) < 11 / (10 * (k : ℝ)))
    (e : NonEdge G) :
    xWorld s (.var e.1.1) + xWorld s (.var e.1.2) < 11 / 5 := by
  have hL5 := lemma5_real hn hk
  have hLe : Lambda (redMarginals G k) s r ≤ margin (redMarginals G k) s r (.nonEdge e) :=
    Lambda_le_margin (redMarginals G k) s r (.nonEdge e)
  have hMe_lt := soundness_stepC_margin G hn hk hs hr hpV_gap hV_eq5 hru_11_10 e
  have harith := soundness_stepC_arith hn hk hkn
  have hnum1 := harith.1
  have hnum2 := harith.2
  have hnum3 : 3 * (alphaQ : ℝ) / 2 = 3 / 80 := by unfold alphaQ; norm_num
  have hcore : 0 < (piVar n k : ℝ) *
      ((1 / 4 : ℝ) * (2 - xWorld s (.var e.1.1) - xWorld s (.var e.1.2)) +
        (DeltaQ n k : ℝ) / (2 * (piVar n k : ℝ)) +
        2 * ((k : ℝ) + (n : ℝ)) * (betaQ n : ℝ) ^ 2 + 3 * (alphaQ : ℝ) / 2) := by
    have hrho2 : (rhoQ : ℝ) ^ 2 = 1 / 4 := by unfold rhoQ; norm_num
    have heqD : (1 / 2 : ℝ) * (DeltaQ n k : ℝ) =
        (piVar n k : ℝ) * ((DeltaQ n k : ℝ) / (2 * (piVar n k : ℝ))) := by
      field_simp [ne_of_gt hL5.1.2.2]
    have hlt2 : 0 < (1 / 2 : ℝ) * (DeltaQ n k : ℝ) +
        (piVar n k : ℝ) * ((rhoQ : ℝ) ^ 2 * (2 - xWorld s (.var e.1.1) - xWorld s (.var e.1.2)) +
          2 * ((k : ℝ) + (n : ℝ)) * (betaQ n : ℝ) ^ 2 + 3 * (alphaQ : ℝ) / 2) := by
      linarith only [hlt, hLe, hMe_lt]
    rw [hrho2, heqD] at hlt2
    linarith only [hlt2]
  have hpos_br : 0 < (1 / 4 : ℝ) * (2 - xWorld s (.var e.1.1) - xWorld s (.var e.1.2)) +
      (DeltaQ n k : ℝ) / (2 * (piVar n k : ℝ)) +
      2 * ((k : ℝ) + (n : ℝ)) * (betaQ n : ℝ) ^ 2 + 3 * (alphaQ : ℝ) / 2 :=
    pos_of_mul_pos_right hcore (le_of_lt hL5.1.2.2)
  linarith only [hpos_br, hnum1, hnum2, hnum3]

theorem proposition8_soundness {n k : ℕ} (G : UndirectedGraph n)
    (hn : 3 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n - 1)
    (hno : ∀ K : Finset (Fin n), IsClique G K → K.card < k) :
    (∀ s : Alphabet n → Alphabet n → ℝ, ∀ r : CheapSrc G → ℝ,
      IsSymmScore s → IsAuditDist r →
      Lambda (redMarginals G k) s r ≤ (TYesQ n k : ℝ) - (1 / 4 : ℝ) * (DeltaQ n k : ℝ)) ∧
    LambdaStar (redMarginals G k) ≤ (TYesQ n k : ℝ) - (1 / 4 : ℝ) * (DeltaQ n k : ℝ) := by
  have hmain : ∀ s : Alphabet n → Alphabet n → ℝ, ∀ r : CheapSrc G → ℝ,
      IsSymmScore s → IsAuditDist r →
      Lambda (redMarginals G k) s r ≤ (TYesQ n k : ℝ) - (1 / 4 : ℝ) * (DeltaQ n k : ℝ) := by
    intro s r hs hr
    by_contra hlt
    push_neg at hlt
    have hL5 := lemma5_real hn hk
    have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hknR : (k : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : k < n)
    have hbeta_pos := betaR_pos hn
    have halpha_pos := alphaR_pos
    have hTYesR := TYesR_eq n k
    have hDeltaR := DeltaR_eq n k
    have hDelta_pos : (0 : ℝ) < (DeltaQ n k : ℝ) := by
      rw [hDeltaR]; exact div_pos (mul_pos (mul_pos hL5.1.2.2 halpha_pos) hbeta_pos) (by linarith)
    have hglob := soundness_global_bounds hn hs hr
    have hA := soundness_stepA G hn hk hs hr hlt
    have hB u := soundness_stepB G hn hk hs hr hlt hA.2.2 u
    have hC e := soundness_stepC G hn hk hkn hs hr hlt hA.2.1 hA.2.2 (fun u => (hB u).2) e
    -- Step D: Contradiction via clique bound
    let S : Finset (Fin n) := univ.filter (fun v : Fin n => (11 / 10 : ℝ) ≤ xWorld s (.var v))
    let Sc : Finset (Fin n) := univ.filter (fun v : Fin n => ¬ (11 / 10 : ℝ) ≤ xWorld s (.var v))
    have hS_clique : IsClique G S := by
      intro a ha b hb hab
      have hxa := (mem_filter.mp ha).2; have hxb := (mem_filter.mp hb).2
      by_contra hnotadj
      rcases lt_or_gt_of_ne hab with hlt_ab | hlt_ba
      · linarith [hC ⟨(a, b), hlt_ab, hnotadj⟩]
      · linarith [hC ⟨(b, a), hlt_ba, fun h => hnotadj (G.symm b a h)⟩]
    have hS_card : S.card < k := hno S hS_clique
    have hS_card_le : (S.card : ℝ) ≤ (k : ℝ) - 1 := by
      have h1 : (S.card : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : S.card ≤ k - 1)
      rw [Nat.cast_sub (by omega : 1 ≤ k)] at h1; norm_num at h1; exact h1
    have hS_mass : ∑ v ∈ S, r (.vertex v) ≤ 1 - 9 / (10 * (k : ℝ)) := by
      have h1 : ∑ v ∈ S, r (.vertex v) ≤
          (S.card : ℝ) * (1 / (k : ℝ) + 3 * (alphaQ : ℝ) * (betaQ n : ℝ) / (2 * (k : ℝ))) := by
        calc _ ≤ ∑ _v ∈ S, (1 / (k : ℝ) + 3 * (alphaQ : ℝ) * (betaQ n : ℝ) / (2 * (k : ℝ))) :=
              sum_le_sum fun v _ => le_of_lt (hB v).1
          _ = _ := by simp [sum_const, nsmul_eq_mul]; ring
      have h2 : ((k : ℝ) - 1) * (3 * (alphaQ : ℝ) * (betaQ n : ℝ) / (2 * (k : ℝ))) < 1 / (10 * (k : ℝ)) := by
        unfold alphaQ betaQ; push_cast
        rw [show ((k : ℝ) - 1) * (3 * (1 / 40 : ℝ) * (1 / (40 * (n : ℝ))) / (2 * (k : ℝ))) =
            (3 * ((k : ℝ) - 1)) / (3200 * (n : ℝ) * (k : ℝ)) by ring]
        rw [div_lt_div_iff₀ (by positivity) (by positivity : (0 : ℝ) < 10 * (k : ℝ))]; nlinarith
      have h3 : 0 ≤ 1 / (k : ℝ) + 3 * (alphaQ : ℝ) * (betaQ n : ℝ) / (2 * (k : ℝ)) :=
        add_nonneg (by positivity) (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt halpha_pos))
          (le_of_lt hbeta_pos)) (by linarith))
      have h4 := mul_le_mul_of_nonneg_right hS_card_le h3
      have h5 : ((k : ℝ) - 1) * (1 / (k : ℝ)) + 1 / (10 * (k : ℝ)) = 1 - 9 / (10 * (k : ℝ)) := by
        field_simp [show (k : ℝ) ≠ 0 by linarith]; ring
      linarith [h1, h2, h4, h5]
    have hrx_final : ∑ v : Fin n, r (.vertex v) * xWorld s (.var v) ≤ 2 - 81 / (100 * (k : ℝ)) := by
      rw [(sum_filter_add_sum_filter_not univ (fun v : Fin n => (11 / 10 : ℝ) ≤ xWorld s (.var v))
        (fun v : Fin n => r (.vertex v) * xWorld s (.var v))).symm]
      have hS1 : ∑ v ∈ S, r (.vertex v) * xWorld s (.var v) ≤ 2 * ∑ v ∈ S, r (.vertex v) := by
        rw [mul_sum]; exact sum_le_sum fun v _ => by linarith [mul_le_mul_of_nonneg_left (xWorld_bounds hs (.var v)).2 (hr.1 (.vertex v))]
      have hS2 : ∑ v ∈ Sc, r (.vertex v) * xWorld s (.var v) ≤ (11 / 10 : ℝ) * (1 - ∑ v ∈ S, r (.vertex v)) := by
        calc ∑ v ∈ Sc, r (.vertex v) * xWorld s (.var v)
            ≤ ∑ v ∈ Sc, (11 / 10 : ℝ) * r (.vertex v) := sum_le_sum fun v hv => by
              linarith [mul_le_mul_of_nonneg_left (le_of_lt (not_le.mp (mem_filter.mp hv).2)) (hr.1 (.vertex v))]
          _ = (11 / 10 : ℝ) * ∑ v ∈ Sc, r (.vertex v) := (mul_sum _ _ _).symm
          _ ≤ (11 / 10 : ℝ) * (1 - ∑ v ∈ S, r (.vertex v)) := by
              have hsum_part := sum_filter_add_sum_filter_not univ
                (fun v : Fin n => (11 / 10 : ℝ) ≤ xWorld s (.var v)) (fun v : Fin n => r (.vertex v))
              linarith [hsum_part, hglob.1.2]
      have hfinal : 11 / 10 + (9 / 10 : ℝ) * (1 - 9 / (10 * (k : ℝ))) = 2 - 81 / (100 * (k : ℝ)) := by
        field_simp [show (k : ℝ) ≠ 0 by linarith]; ring
      change (∑ v ∈ S, r (.vertex v) * xWorld s (.var v)) + (∑ v ∈ Sc, r (.vertex v) * xWorld s (.var v)) ≤ _
      linarith [hS1, hS2, hS_mass, hfinal]
    have hLobj : Lambda (redMarginals G k) s r ≤ margin (redMarginals G k) s r .obj :=
      Lambda_le_margin (redMarginals G k) s r .obj
    have hMobj_contra : margin (redMarginals G k) s r .obj ≤
        (TYesQ n k : ℝ) - (81 / 100 : ℝ) * (DeltaQ n k : ℝ) := by
      have hpos : 0 ≤ (piVar n k : ℝ) * (alphaQ : ℝ) * (betaQ n : ℝ) :=
        mul_nonneg (mul_nonneg (le_of_lt hL5.1.2.2) (le_of_lt halpha_pos)) (le_of_lt hbeta_pos)
      have h1 := mul_le_mul_of_nonneg_left hrx_final hpos
      have h2 : (4 / 25 : ℝ) * (piG n k : ℝ) +
          (piVar n k : ℝ) * (alphaQ : ℝ) * (betaQ n : ℝ) * (2 - 81 / (100 * (k : ℝ))) =
          (TYesQ n k : ℝ) - (81 / 100 : ℝ) * (DeltaQ n k : ℝ) := by
        rw [hTYesR, hDeltaR]; ring
      have h3 : 0 ≤ (1 / 4 : ℝ) * (piVar n k : ℝ) * (1 - ∑ v : Fin n, r (.vertex v)) :=
        mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hL5.1.2.2)) (by linarith [hglob.1.2])
      linarith [hA.1, h1, h2, h3]
    linarith [hlt, hLobj, hMobj_contra, hDelta_pos]
  exact ⟨hmain, LambdaStar_le_of_forall fun s r hadm => hmain s r hadm.1 hadm.2.1⟩

-- Section 12: Lemma 9 (Lipschitz Continuity of Lambda)

lemma abs_inf'_sub_inf'_le {ι : Type*} [Fintype ι] {s : Finset ι} (H : s.Nonempty)
    (f g : ι → ℝ) {M : ℝ} (hM : ∀ i ∈ s, |f i - g i| ≤ M) :
    |s.inf' H f - s.inf' H g| ≤ M := by
  rw [abs_le]
  constructor
  · rcases Finset.exists_mem_eq_inf' H f with ⟨i0, hi0, hfi0⟩
    have hgi0 : s.inf' H g ≤ g i0 := inf'_le g hi0
    have hab := (abs_le.mp (hM i0 hi0)).1
    linarith
  · rcases Finset.exists_mem_eq_inf' H g with ⟨i0, hi0, hgi0⟩
    have hfi0 : s.inf' H f ≤ f i0 := inf'_le f hi0
    have hab := (abs_le.mp (hM i0 hi0)).2
    linarith

lemma abs_max_sub_max_le (u1 u2 v1 v2 : ℝ) :
    |max u1 u2 - max v1 v2| ≤ max |u1 - v1| |u2 - v2| := by
  rw [abs_le]
  have h1 : |u1 - v1| ≤ max |u1 - v1| |u2 - v2| := le_max_left _ _
  have h2 : |u2 - v2| ≤ max |u1 - v1| |u2 - v2| := le_max_right _ _
  have h1l := (abs_le.mp h1).1
  have h1r := (abs_le.mp h1).2
  have h2l := (abs_le.mp h2).1
  have h2r := (abs_le.mp h2).2
  constructor
  · rcases le_total v1 v2 with hv | hv
    · rw [max_eq_right hv]; have : u2 ≤ max u1 u2 := le_max_right _ _; linarith
    · rw [max_eq_left hv]; have : u1 ≤ max u1 u2 := le_max_left _ _; linarith
  · rcases le_total u1 u2 with hu | hu
    · rw [max_eq_right hu]; have : v2 ≤ max v1 v2 := le_max_right _ _; linarith
    · rw [max_eq_left hu]; have : v1 ≤ max v1 v2 := le_max_left _ _; linarith

theorem lemma9_lipschitz {Ω C : Type*} [Fintype Ω] [Fintype C] [Nonempty C]
    {P : Option C → Option C → Ω → Ω → ℚ}
    (hnonneg : ∀ i j ω ω', 0 ≤ P i j ω ω')
    (hsum : ∀ i j, ∑ ω : Ω, ∑ ω' : Ω, P i j ω ω' = 1)
    {s : Ω → Ω → ℝ} (hs : ∀ ω ω', 0 ≤ s ω ω' ∧ s ω ω' ≤ 1)
    {r : C → ℝ} (hr : IsAuditDist r)
    (sTilde : Ω → Ω → ℝ) (rTilde : C → ℝ)
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hs_err : ∀ ω ω', |sTilde ω ω' - s ω ω'| ≤ η)
    (hr_err : ∀ k : C, |rTilde k - r k| ≤ η) :
    |Lambda P sTilde rTilde - Lambda P s r| ≤ 4 * ((Fintype.card C : ℝ) + 1) * η := by
  set A := A_mat P s
  set At := A_mat P sTilde
  have hA_diff : ∀ i j : Option C, |At i j - A i j| ≤ η := by
    intro i j
    dsimp only [At, A, A_mat, expectedScoreMat, realMarginals]
    have hsub :
        (∑ ω : Ω, ∑ ω' : Ω, (P i j ω ω' : ℝ) * sTilde ω ω') -
        (∑ ω : Ω, ∑ ω' : Ω, (P i j ω ω' : ℝ) * s ω ω') =
        ∑ ω : Ω, ∑ ω' : Ω, (P i j ω ω' : ℝ) * (sTilde ω ω' - s ω ω') := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun ω _ => ?_
      rw [← sum_sub_distrib]; refine sum_congr rfl fun ω' _ => by ring
    rw [hsub]
    calc
      |∑ ω : Ω, ∑ ω' : Ω, (P i j ω ω' : ℝ) * (sTilde ω ω' - s ω ω')|
        ≤ ∑ ω : Ω, |∑ ω' : Ω, (P i j ω ω' : ℝ) * (sTilde ω ω' - s ω ω')| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ ω : Ω, ∑ ω' : Ω, |(P i j ω ω' : ℝ) * (sTilde ω ω' - s ω ω')| :=
          sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _
      _ ≤ ∑ ω : Ω, ∑ ω' : Ω, (P i j ω ω' : ℝ) * η := by
          refine sum_le_sum fun ω _ => sum_le_sum fun ω' _ => ?_
          have hP0 : (0 : ℝ) ≤ (P i j ω ω' : ℝ) := by exact_mod_cast hnonneg i j ω ω'
          rw [abs_mul, abs_of_nonneg hP0]
          exact mul_le_mul_of_nonneg_left (hs_err ω ω') hP0
      _ = (∑ ω : Ω, ∑ ω' : Ω, (P i j ω ω' : ℝ)) * η := by simp_rw [← sum_mul]
      _ = η := by
          have h1 : (∑ ω : Ω, ∑ ω' : Ω, (P i j ω ω' : ℝ)) = 1 := by
            have h := congrArg (Rat.cast : ℚ → ℝ) (hsum i j); push_cast at h; exact h
          rw [h1, one_mul]
  have hAt_le2 : ∀ i j : Option C, |At i j| ≤ 2 := fun i j => by
    have hb := A_mat_bounds hnonneg hsum hs i j
    have hd := abs_le.mp (hA_diff i j)
    rw [abs_le]; constructor <;> linarith
  have hAr_diff : ∀ i : Option C,
      |auditExpected At rTilde i - auditExpected A r i| ≤ (2 * (Fintype.card C : ℝ) + 1) * η := by
    intro i
    unfold auditExpected
    have hsub : (∑ k : C, rTilde k * At i (some k)) - (∑ k : C, r k * A i (some k)) =
        (∑ k : C, (rTilde k - r k) * At i (some k)) + (∑ k : C, r k * (At i (some k) - A i (some k))) := by
      rw [← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun k _ => by ring
    rw [hsub]
    have h1 : |∑ k : C, (rTilde k - r k) * At i (some k)| ≤ 2 * (Fintype.card C : ℝ) * η := by
      calc |∑ k : C, (rTilde k - r k) * At i (some k)|
        ≤ ∑ k : C, |(rTilde k - r k) * At i (some k)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : C, (η * 2) := sum_le_sum fun k _ => by
          rw [abs_mul]; exact mul_le_mul (hr_err k) (hAt_le2 i (some k)) (abs_nonneg _) hη0
      _ = 2 * (Fintype.card C : ℝ) * η := by simp [sum_const, nsmul_eq_mul]; ring
    have h2 : |∑ k : C, r k * (At i (some k) - A i (some k))| ≤ η := by
      calc |∑ k : C, r k * (At i (some k) - A i (some k))|
        ≤ ∑ k : C, |r k * (At i (some k) - A i (some k))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : C, r k * η := sum_le_sum fun k _ => by
          rw [abs_mul, abs_of_nonneg (hr.1 k)]; exact mul_le_mul_of_nonneg_left (hA_diff i (some k)) (hr.1 k)
      _ = η := by rw [← sum_mul, hr.2, one_mul]
    linarith [abs_add_le (∑ k : C, (rTilde k - r k) * At i (some k))
      (∑ k : C, r k * (At i (some k) - A i (some k)))]
  have hM_diff : ∀ i : C, |marginOfMat At rTilde i - marginOfMat A r i| ≤ 4 * ((Fintype.card C : ℝ) + 1) * η := by
    intro i
    unfold marginOfMat
    have hdecomp :
        At none none - auditExpected At rTilde none + auditExpected At rTilde (some i) -
          max (At (some i) none) (At (some i) (some i)) -
        (A none none - auditExpected A r none + auditExpected A r (some i) -
          max (A (some i) none) (A (some i) (some i))) =
        (At none none - A none none) + (-(auditExpected At rTilde none - auditExpected A r none)) +
        (auditExpected At rTilde (some i) - auditExpected A r (some i)) +
        (-(max (At (some i) none) (At (some i) (some i)) - max (A (some i) none) (A (some i) (some i)))) := by ring
    rw [hdecomp]
    have ht1 := abs_add_le (At none none - A none none) (-(auditExpected At rTilde none - auditExpected A r none))
    have ht2 := abs_add_le ((At none none - A none none) + (-(auditExpected At rTilde none - auditExpected A r none)))
      (auditExpected At rTilde (some i) - auditExpected A r (some i))
    have ht3 := abs_add_le
      ((At none none - A none none) + (-(auditExpected At rTilde none - auditExpected A r none)) +
        (auditExpected At rTilde (some i) - auditExpected A r (some i)))
      (-(max (At (some i) none) (At (some i) (some i)) - max (A (some i) none) (A (some i) (some i))))
    have hmax := abs_max_sub_max_le (At (some i) none) (At (some i) (some i)) (A (some i) none) (A (some i) (some i))
    have hmax_le : max |At (some i) none - A (some i) none| |At (some i) (some i) - A (some i) (some i)| ≤ η :=
      max_le (hA_diff (some i) none) (hA_diff (some i) (some i))
    rw [abs_neg] at ht1 ht3
    linarith [hA_diff none none, hAr_diff none, hAr_diff (some i)]
  exact abs_inf'_sub_inf'_le univ_nonempty
    (fun i : C => marginOfMat At rTilde i) (fun i : C => marginOfMat A r i) (fun i _ => hM_diff i)

-- Section 13: Lemma 10 (Dyadic Approximation of Rational and Real-Algebraic Entries)

def dyadicSteps (η : ℚ) : ℕ :=
  Nat.clog 2 (Nat.ceil (1 / η)) + 1

lemma dyadicSteps_spec {η : ℚ} (hη0 : 0 < η) (hη1 : η < 1) :
    2 ≤ dyadicSteps η ∧
    (1 : ℚ) / (2 : ℚ) ^ (dyadicSteps η - 1) ≤ η ∧
    (2 : ℚ) ^ (dyadicSteps η) < 4 / η := by
  have h1lt : (1 : ℚ) < 1 / η := (one_lt_div hη0).mpr hη1
  have hc_gt1 : 1 < Nat.ceil (1 / η) := by
    rw [Nat.lt_ceil]; simpa using h1lt
  have hK_ge1 : 1 ≤ Nat.clog 2 (Nat.ceil (1 / η)) := by
    by_contra hK0
    have h0 : Nat.clog 2 (Nat.ceil (1 / η)) = 0 := by omega
    have hle := Nat.le_pow_clog (by norm_num : 1 < 2) (Nat.ceil (1 / η))
    rw [h0, pow_zero] at hle
    omega
  have hT_ge2 : 2 ≤ dyadicSteps η := by unfold dyadicSteps; omega
  have hpow_ge : 1 / η ≤ (2 : ℚ) ^ (Nat.clog 2 (Nat.ceil (1 / η))) := by
    calc
      1 / η ≤ ((Nat.ceil (1 / η) : ℕ) : ℚ) := Nat.le_ceil (1 / η)
      _ ≤ ((2 ^ Nat.clog 2 (Nat.ceil (1 / η)) : ℕ) : ℚ) := by
          exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) (Nat.ceil (1 / η))
      _ = (2 : ℚ) ^ (Nat.clog 2 (Nat.ceil (1 / η))) := by push_cast; rfl
  have h1div : (1 : ℚ) / (2 : ℚ) ^ (dyadicSteps η - 1) ≤ η := by
    have hsub : dyadicSteps η - 1 = Nat.clog 2 (Nat.ceil (1 / η)) := by unfold dyadicSteps; omega
    rw [hsub, div_le_iff₀ (by positivity)]
    have hm := (div_le_iff₀ hη0).mp hpow_ge
    linarith
  have hpow_lt : (2 : ℚ) ^ (dyadicSteps η) < 4 / η := by
    have hpred := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) hc_gt1
    have hltQ : ((2 ^ (Nat.clog 2 (Nat.ceil (1 / η))).pred : ℕ) : ℚ) < 1 / η := Nat.lt_ceil.mp hpred
    have hpow_eq : (2 : ℚ) ^ (dyadicSteps η) = 4 * ((2 ^ (Nat.clog 2 (Nat.ceil (1 / η))).pred : ℕ) : ℚ) := by
      have hKeq : Nat.clog 2 (Nat.ceil (1 / η)) = (Nat.clog 2 (Nat.ceil (1 / η))).pred + 1 :=
        (Nat.succ_pred_eq_of_pos (by omega : 0 < Nat.clog 2 (Nat.ceil (1 / η)))).symm
      unfold dyadicSteps
      conv_lhs => rw [hKeq]
      push_cast; ring
    rw [hpow_eq]
    have h4 : 4 * (1 / η) = 4 / η := by ring
    linarith
  exact ⟨hT_ge2, h1div, hpow_lt⟩

def dyadicFloor (T : ℕ) (u : ℚ) : ℤ :=
  ⌊(2 : ℚ) ^ T * u⌋

def dyadicRound (T : ℕ) (u : ℚ) : ℚ :=
  (dyadicFloor T u : ℚ) / (2 : ℚ) ^ T

lemma dyadicRound_spec (T : ℕ) {u : ℚ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (0 ≤ dyadicFloor T u ∧ dyadicFloor T u ≤ (2 : ℤ) ^ T) ∧
    (0 ≤ dyadicRound T u ∧ dyadicRound T u ≤ 1) ∧
    (0 ≤ u - dyadicRound T u ∧ u - dyadicRound T u < 1 / (2 : ℚ) ^ T) := by
  have hpow_pos : (0 : ℚ) < (2 : ℚ) ^ T := by positivity
  have hf0 : 0 ≤ dyadicFloor T u := by
    unfold dyadicFloor
    exact Int.floor_nonneg.mpr (mul_nonneg (le_of_lt hpow_pos) hu0)
  have hf1 : dyadicFloor T u ≤ (2 : ℤ) ^ T := by
    unfold dyadicFloor
    have hle : (2 : ℚ) ^ T * u ≤ (2 : ℚ) ^ T := by
      have h1 : (2 : ℚ) ^ T * u ≤ (2 : ℚ) ^ T * 1 := mul_le_mul_of_nonneg_left hu1 (le_of_lt hpow_pos)
      simpa using h1
    have hlt : (2 : ℚ) ^ T * u < (((2 : ℤ) ^ T : ℤ) : ℚ) + 1 := by
      push_cast; linarith
    exact Int.floor_le_iff.mpr hlt
  have hr0 : 0 ≤ dyadicRound T u := by
    unfold dyadicRound
    exact div_nonneg (by exact_mod_cast hf0) (le_of_lt hpow_pos)
  have hr1 : dyadicRound T u ≤ 1 := by
    unfold dyadicRound
    rw [div_le_one hpow_pos]
    exact_mod_cast hf1
  have hfl : (dyadicFloor T u : ℚ) ≤ (2 : ℚ) ^ T * u := Int.floor_le _
  have hfu : (2 : ℚ) ^ T * u < (dyadicFloor T u : ℚ) + 1 := Int.lt_floor_add_one _
  have hdiff0 : 0 ≤ u - dyadicRound T u := by
    unfold dyadicRound
    have hle : (dyadicFloor T u : ℚ) / (2 : ℚ) ^ T ≤ u := by
      rw [div_le_iff₀ hpow_pos]; linarith
    linarith
  have hdiff1 : u - dyadicRound T u < 1 / (2 : ℚ) ^ T := by
    unfold dyadicRound
    have hlt : u < ((dyadicFloor T u : ℚ) + 1) / (2 : ℚ) ^ T := by
      rw [lt_div_iff₀ hpow_pos]; linarith
    have heq : ((dyadicFloor T u : ℚ) + 1) / (2 : ℚ) ^ T =
        (dyadicFloor T u : ℚ) / (2 : ℚ) ^ T + 1 / (2 : ℚ) ^ T := by ring
    linarith
  exact ⟨⟨hf0, hf1⟩, ⟨hr0, hr1⟩, ⟨hdiff0, hdiff1⟩⟩

-- Rational case of Lemma 10
lemma lemma10_rational {ξ : ℚ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    {η : ℚ} (hη0 : 0 < η) (hη1 : η < 1) :
    let T := dyadicSteps η
    let m := dyadicFloor T ξ
    let ξTilde := dyadicRound T ξ
    0 ≤ m ∧ m ≤ (2 : ℤ) ^ T ∧
    ξTilde = (m : ℚ) / (2 : ℚ) ^ T ∧
    0 ≤ ξTilde ∧ ξTilde ≤ 1 ∧
    0 ≤ (ξ : ℝ) - (ξTilde : ℝ) ∧ (ξ : ℝ) - (ξTilde : ℝ) ≤ (η : ℝ) := by
  intro T m ξTilde
  have hT := dyadicSteps_spec hη0 hη1
  have hr := dyadicRound_spec T hξ0 hξ1
  have hpow_le : (1 : ℚ) / (2 : ℚ) ^ T ≤ (1 : ℚ) / (2 : ℚ) ^ (T - 1) := by
    apply one_div_le_one_div_of_le (by positivity)
    have hle : T - 1 ≤ T := Nat.sub_le T 1
    exact pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hle
  have hdiff_leQ : ξ - ξTilde ≤ η := by linarith [hr.2.2.2, hpow_le, hT.2.1]
  refine ⟨hr.1.1, hr.1.2, rfl, hr.2.1.1, hr.2.1.2, ?_, ?_⟩
  · have h := Rat.cast_le (K := ℝ).mpr hr.2.2.1
    push_cast at h; exact h
  · have h := Rat.cast_le (K := ℝ).mpr hdiff_leQ
    push_cast at h; exact h

-- Real-algebraic isolating-interval encoding (all 4 interval types)

inductive IntervalKind
  | cc
  | oo
  | oc
  | co
  deriving DecidableEq

def inInterval (k : IntervalKind) (a b : ℚ) (x : ℝ) : Prop :=
  match k with
  | .cc => (a : ℝ) ≤ x ∧ x ≤ (b : ℝ)
  | .oo => (a : ℝ) < x ∧ x < (b : ℝ)
  | .oc => (a : ℝ) < x ∧ x ≤ (b : ℝ)
  | .co => (a : ℝ) ≤ x ∧ x < (b : ℝ)

def leftIncluded : IntervalKind → Bool
  | .cc => true
  | .co => true
  | .oo => false
  | .oc => false

def rightIncluded : IntervalKind → Bool
  | .cc => true
  | .oc => true
  | .oo => false
  | .co => false

def IsIsolatingEncoding (p : Polynomial ℤ) (k : IntervalKind) (a b : ℚ) (ξ : ℝ) : Prop :=
  p ≠ 0 ∧ a ≤ b ∧ inInterval k a b ξ ∧
  aeval ξ p = 0 ∧
  ∀ y : ℝ, inInterval k a b y → aeval y p = 0 → y = ξ

-- Helper: exact root-factorization of nonzero real polynomials by degree induction

private lemma poly_factor_root (p : Polynomial ℝ) (hp : p ≠ 0) (y : ℝ) :
    ∃ m : ℕ, ∃ h : Polynomial ℝ,
      p = (X - C y) ^ m * h ∧ h.eval y ≠ 0 := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | h d ih =>
    by_cases hroot : p.eval y = 0
    · have hdvd : X - C y ∣ p := dvd_iff_isRoot.mpr hroot
      rcases hdvd with ⟨q, hq⟩
      have hq_ne : q ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hq; exact hp hq
      have hdeg_lin : (X - C y).natDegree = 1 := natDegree_X_sub_C y
      have hdeg_eq : p.natDegree = 1 + q.natDegree := by
        rw [hq, natDegree_mul (X_sub_C_ne_zero y) hq_ne, hdeg_lin]
      have hq_lt : q.natDegree < d := by omega
      rcases ih q.natDegree hq_lt q hq_ne rfl with ⟨m, h, hqm, hhy⟩
      refine ⟨m + 1, h, ?_, hhy⟩
      rw [hq, hqm, pow_succ']; ring
    · exact ⟨0, p, by simp, hroot⟩

private lemma poly_pow_dvd_unique {y : ℝ} {m1 m2 : ℕ} {h1 h2 : Polynomial ℝ}
    (hh1 : h1.eval y ≠ 0) (hh2 : h2.eval y ≠ 0)
    (heq : (X - C y) ^ m1 * h1 = (X - C y) ^ m2 * h2) :
    m1 = m2 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : m2 = m1 + (m2 - m1) := by omega
    rw [hsub, pow_add, mul_assoc] at heq
    have hcancel : h1 = (X - C y) ^ (m2 - m1) * h2 :=
      mul_left_cancel₀ (pow_ne_zero m1 (X_sub_C_ne_zero y)) heq
    have heval := congrArg (Polynomial.eval y) hcancel
    simp only [eval_mul, eval_pow, eval_sub, eval_X,
      eval_C, sub_self, zero_pow (by omega : m2 - m1 ≠ 0), zero_mul] at heval
    exact hh1 heval
  · have hsub : m1 = m2 + (m1 - m2) := by omega
    rw [hsub, pow_add, mul_assoc] at heq
    have hcancel : (X - C y) ^ (m1 - m2) * h1 = h2 :=
      mul_left_cancel₀ (pow_ne_zero m2 (X_sub_C_ne_zero y)) heq
    have heval := congrArg (Polynomial.eval y) hcancel
    simp only [eval_mul, eval_pow, eval_sub, eval_X,
      eval_C, sub_self, zero_pow (by omega : m1 - m2 ≠ 0), zero_mul] at heval
    exact hh2 heval.symm

private lemma poly_pow_dvd_le {y : ℝ} {r m : ℕ} {h : Polynomial ℝ} (hh : h.eval y ≠ 0)
    (hdvd : (X - C y) ^ r ∣ (X - C y) ^ m * h) :
    r ≤ m := by
  rcases hdvd with ⟨q, hq⟩
  by_contra hgt
  push_neg at hgt
  have hsub : r = m + (r - m) := by omega
  rw [hsub, pow_add, mul_assoc] at hq
  have hcancel : h = (X - C y) ^ (r - m) * q :=
    mul_left_cancel₀ (pow_ne_zero m (X_sub_C_ne_zero y)) hq
  have heval := congrArg (Polynomial.eval y) hcancel
  simp only [eval_mul, eval_pow, eval_sub, eval_X,
    eval_C, sub_self, zero_pow (by omega : r - m ≠ 0), zero_mul] at heval
  exact hh heval

-- Helper: rational polynomial evaluation commutes with Rat.cast to ℝ
private lemma aeval_eq_eval_map_rat (q : Polynomial ℚ) (y : ℝ) :
    aeval y q = (q.map (algebraMap ℚ ℝ)).eval y := by
  rw [eval_map]; rfl

private lemma eval_map_rat (q : Polynomial ℚ) (x : ℚ) :
    (q.map (algebraMap ℚ ℝ)).eval (x : ℝ) = ((q.eval x : ℚ) : ℝ) := by
  rw [eval_map]
  exact eval₂_hom (algebraMap ℚ ℝ) x

-- Step 1: Square-free part in Q[X]
def squareFreePartQ (pQ : Polynomial ℚ) : Polynomial ℚ :=
  pQ / EuclideanDomain.gcd pQ (derivative pQ)

private lemma squareFreePartQ_spec {pQ : Polynomial ℚ} (hpQ : pQ ≠ 0) :
    let qQ := squareFreePartQ pQ
    qQ ≠ 0 ∧ qQ ∣ pQ ∧
    (∀ y : ℝ, aeval y qQ = 0 ↔ aeval y pQ = 0) ∧
    (∀ y : ℝ, aeval y qQ = 0 →
      ∃ h : Polynomial ℝ, qQ.map (algebraMap ℚ ℝ) = (X - C y) * h ∧
        h.eval y ≠ 0) := by
  intro qQ
  set g : Polynomial ℚ := EuclideanDomain.gcd pQ (derivative pQ)
  have hg_dvd_p : g ∣ pQ := EuclideanDomain.gcd_dvd_left pQ (derivative pQ)
  have hg_dvd_dp : g ∣ derivative pQ := EuclideanDomain.gcd_dvd_right pQ (derivative pQ)
  have hmul : g * qQ = pQ := by
    have hmod : pQ % g = 0 := EuclideanDomain.mod_eq_zero.mpr hg_dvd_p
    have hdiv := EuclideanDomain.div_add_mod pQ g
    rw [hmod, add_zero] at hdiv
    exact hdiv
  have hqQ_ne : qQ ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hmul; exact hpQ hmul.symm
  have hg_ne : g ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hmul; exact hpQ hmul.symm
  have hqQ_dvd : qQ ∣ pQ := ⟨g, by rw [mul_comm]; exact hmul.symm⟩
  -- Map to R[X]
  let fR : ℚ →+* ℝ := algebraMap ℚ ℝ
  set pR : Polynomial ℝ := pQ.map fR
  set gR : Polynomial ℝ := g.map fR
  set qR : Polynomial ℝ := qQ.map fR
  have hmap_inj : Function.Injective fR := Rat.cast_injective
  have hpR_ne : pR ≠ 0 := by
    intro h0; apply hpQ; exact (Polynomial.map_eq_zero_iff hmap_inj).mp h0
  have hgR_ne : gR ≠ 0 := by
    intro h0; apply hg_ne; exact (Polynomial.map_eq_zero_iff hmap_inj).mp h0
  have hqR_ne : qR ≠ 0 := by
    intro h0; apply hqQ_ne; exact (Polynomial.map_eq_zero_iff hmap_inj).mp h0
  have hmulR : gR * qR = pR := by
    have h := congrArg (Polynomial.map fR) hmul
    simpa [pR, gR, qR, Polynomial.map_mul] using h
  have hderivR : (derivative pQ).map fR = derivative pR :=
    (derivative_map pQ fR).symm
  have hgR_dvd_dpR : gR ∣ derivative pR := by
    rcases hg_dvd_dp with ⟨d, hd⟩
    refine ⟨d.map fR, ?_⟩
    rw [← hderivR, hd, Polynomial.map_mul]
  have hbezout : ∃ uR vR : Polynomial ℝ, gR = pR * uR + derivative pR * vR := by
    have hbez := EuclideanDomain.gcd_eq_gcd_ab pQ (derivative pQ)
    refine ⟨(EuclideanDomain.gcdA pQ (derivative pQ)).map fR,
            (EuclideanDomain.gcdB pQ (derivative pQ)).map fR, ?_⟩
    have h := congrArg (Polynomial.map fR) hbez
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, hderivR] at h
    exact h
  have haeval_eq : ∀ (r : Polynomial ℚ) (y : ℝ),
      aeval y r = (r.map fR).eval y := by
    intro r y
    rw [eval_map]
    rfl
  have hroot_core : ∀ y : ℝ, aeval y pQ = 0 →
      ∃ h : Polynomial ℝ, qR = (X - C y) * h ∧ h.eval y ≠ 0 := by
    intro y hy
    rw [haeval_eq] at hy
    change pR.eval y = 0 at hy
    rcases poly_factor_root pR hpR_ne y with ⟨m, hp_h, hp_eq, hp_ne⟩
    rcases poly_factor_root gR hgR_ne y with ⟨r, hg_h, hg_eq, hg_ne⟩
    rcases poly_factor_root qR hqR_ne y with ⟨k, hq_h, hq_eq, hq_ne⟩
    have hm_pos : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, pow_zero, one_mul] at hp_eq
      rw [hp_eq] at hy
      exact hp_ne hy
    have hkr_eq : r + k = m := by
      have hprod : (X - C y) ^ (r + k) * (hg_h * hq_h) =
          (X - C y) ^ m * hp_h := by
        calc
          (X - C y) ^ (r + k) * (hg_h * hq_h)
            = ((X - C y) ^ r * hg_h) *
              ((X - C y) ^ k * hq_h) := by rw [pow_add]; ring
          _ = gR * qR := by rw [← hg_eq, ← hq_eq]
          _ = pR := hmulR
          _ = (X - C y) ^ m * hp_h := hp_eq
      have hne_prod : (hg_h * hq_h).eval y ≠ 0 := by
        rw [eval_mul]; exact mul_ne_zero hg_ne hq_ne
      exact poly_pow_dvd_unique hne_prod hp_ne hprod
    have hpow_m : (X - C y) ^ m =
        (X - C y) ^ (m - 1) * (X - C y) := by
      have h1 : m = (m - 1) + 1 := by omega
      conv_lhs => rw [h1, pow_succ]
    have hdp_eq : derivative pR =
        (X - C y) ^ (m - 1) *
        (C (m : ℝ) * hp_h + (X - C y) * derivative hp_h) := by
      rw [hp_eq, derivative_mul, derivative_pow, derivative_X_sub_C,
        mul_one, hpow_m]
      ring
    have hdp_ne : (C (m : ℝ) * hp_h +
        (X - C y) * derivative hp_h).eval y ≠ 0 := by
      simp only [eval_add, eval_mul, eval_C, eval_sub,
        eval_X, sub_self, zero_mul, add_zero]
      have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      exact mul_ne_zero hmR hp_ne
    have hr_le : r ≤ m - 1 := by
      have hdvd_r : (X - C y) ^ r ∣ derivative pR :=
        dvd_trans ⟨hg_h, hg_eq⟩ hgR_dvd_dpR
      rw [hdp_eq] at hdvd_r
      exact poly_pow_dvd_le hdp_ne hdvd_r
    have hm1_le_r : m - 1 ≤ r := by
      rcases hbezout with ⟨uR, vR, hbez⟩
      have hdvd_p : (X - C y) ^ (m - 1) ∣ pR := by
        rw [hp_eq, hpow_m]
        exact ⟨(X - C y) * hp_h, by ring⟩
      have hdvd_dp : (X - C y) ^ (m - 1) ∣ derivative pR :=
        ⟨_, hdp_eq⟩
      have hdvd_g : (X - C y) ^ (m - 1) ∣ gR := by
        rw [hbez]
        exact dvd_add (dvd_mul_of_dvd_left hdvd_p uR) (dvd_mul_of_dvd_left hdvd_dp vR)
      rw [hg_eq] at hdvd_g
      exact poly_pow_dvd_le hg_ne hdvd_g
    have hk1 : k = 1 := by omega
    rw [hk1, pow_one] at hq_eq
    exact ⟨hq_h, hq_eq, hq_ne⟩
  refine ⟨hqQ_ne, hqQ_dvd, ?_, ?_⟩
  · intro y
    constructor
    · intro hqy
      rw [haeval_eq] at hqy ⊢
      change qR.eval y = 0 at hqy
      change pR.eval y = 0
      rw [← hmulR, eval_mul, hqy, mul_zero]
    · intro hpy
      rcases hroot_core y hpy with ⟨h, hq_eq, _⟩
      rw [haeval_eq]
      change qR.eval y = 0
      rw [hq_eq]
      simp
  · intro y hqy
    have hpy : aeval y pQ = 0 := by
      rw [haeval_eq] at hqy ⊢
      change qR.eval y = 0 at hqy
      change pR.eval y = 0
      rw [← hmulR, eval_mul, hqy, mul_zero]
    exact hroot_core y hpy

-- Step 2: Remove excluded endpoint roots
def removeEndpointRootsQ (qQ : Polynomial ℚ) (k : IntervalKind) (a b : ℚ) : Polynomial ℚ :=
  let q1 := if !leftIncluded k && qQ.eval a == 0 then qQ / (X - C a) else qQ
  if !rightIncluded k && q1.eval b == 0 then q1 / (X - C b) else q1

private lemma div_linear_spec {q : Polynomial ℚ} {c : ℚ} (hq0 : q ≠ 0) (hc : q.eval c = 0)
    (hsimple : ∃ h : Polynomial ℝ, q.map (algebraMap ℚ ℝ) =
      (X - C (c : ℝ)) * h ∧ h.eval (c : ℝ) ≠ 0) :
    let q' := q / (X - C c)
    q' ≠ 0 ∧ q' ∣ q ∧
    (X - C c) * q' = q ∧
    aeval (c : ℝ) q' ≠ 0 ∧
    (∀ y : ℝ, y ≠ (c : ℝ) → (aeval y q' = 0 ↔ aeval y q = 0)) := by
  intro q'
  have hdvd : X - C c ∣ q := dvd_iff_isRoot.mpr hc
  have hmul : (X - C c) * q' = q := by
    have hmod : q % (X - C c) = 0 := EuclideanDomain.mod_eq_zero.mpr hdvd
    have hdiv := EuclideanDomain.div_add_mod q (X - C c)
    rw [hmod, add_zero] at hdiv
    exact hdiv
  have hq'_ne : q' ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hmul; exact hq0 hmul.symm
  have hq'_dvd : q' ∣ q := ⟨X - C c, by rw [mul_comm]; exact hmul.symm⟩
  have hmulR : (X - C (c : ℝ)) * q'.map (algebraMap ℚ ℝ) =
      q.map (algebraMap ℚ ℝ) := by
    have h := congrArg (Polynomial.map (algebraMap ℚ ℝ)) hmul
    simpa [map_mul, map_sub, map_X, map_C] using h
  have hc_ne : aeval (c : ℝ) q' ≠ 0 := by
    rcases hsimple with ⟨h, hh_eq, hh_ne⟩
    have heq : q'.map (algebraMap ℚ ℝ) = h :=
      mul_left_cancel₀ (X_sub_C_ne_zero (c : ℝ)) (by rw [hmulR, hh_eq])
    rw [aeval_eq_eval_map_rat, heq]
    exact hh_ne
  have hother : ∀ y : ℝ, y ≠ (c : ℝ) → (aeval y q' = 0 ↔ aeval y q = 0) := by
    intro y hy
    have heval : (y - (c : ℝ)) * aeval y q' = aeval y q := by
      have h := congrArg (Polynomial.eval y) hmulR
      simpa [eval_mul, eval_sub, eval_X, eval_C,
        eval_map] using h
    have hsub_ne : y - (c : ℝ) ≠ 0 := sub_ne_zero.mpr hy
    rw [← heval, mul_eq_zero]
    simp [hsub_ne]
  exact ⟨hq'_ne, hq'_dvd, hmul, hc_ne, hother⟩

-- Step 4: IVT sign-change theorem for a simple unique root in (a0, b0)
private lemma simple_unique_root_sign_change {q : Polynomial ℚ} {a0 b0 : ℚ} {ξ : ℝ}
    (ha0 : (a0 : ℝ) < ξ) (hb0 : ξ < (b0 : ℝ))
    (hsimple : ∃ h : Polynomial ℝ, q.map (algebraMap ℚ ℝ) = (X - C ξ) * h ∧
      h.eval ξ ≠ 0)
    (huniq : ∀ y : ℝ, (a0 : ℝ) ≤ y → y ≤ (b0 : ℝ) → aeval y q = 0 → y = ξ) :
    q.eval a0 * q.eval b0 < 0 := by
  rcases hsimple with ⟨h, hq_eq, hξ_ne⟩
  have hh_ne : ∀ y ∈ Set.Icc (a0 : ℝ) (b0 : ℝ), h.eval y ≠ 0 := by
    intro y hy h0
    by_cases hyξ : y = ξ
    · subst hyξ; exact hξ_ne h0
    · have hqy : aeval y q = 0 := by
        rw [aeval_eq_eval_map_rat, hq_eq, eval_mul, h0, mul_zero]
      exact hyξ (huniq y hy.1 hy.2 hqy)
  have hcont : ContinuousOn (fun y : ℝ => h.eval y) (Set.Icc (a0 : ℝ) (b0 : ℝ)) :=
    (Polynomial.continuous h).continuousOn
  have hab : (a0 : ℝ) ≤ (b0 : ℝ) := le_of_lt (lt_trans ha0 hb0)
  have hh_same_sign : 0 < h.eval (a0 : ℝ) * h.eval (b0 : ℝ) := by
    have ha_ne : h.eval (a0 : ℝ) ≠ 0 := hh_ne (a0 : ℝ) ⟨le_rfl, hab⟩
    have hb_ne : h.eval (b0 : ℝ) ≠ 0 := hh_ne (b0 : ℝ) ⟨hab, le_rfl⟩
    rcases lt_or_gt_of_ne ha_ne with ha_neg | ha_pos
    · rcases lt_or_gt_of_ne hb_ne with hb_neg | hb_pos
      · exact mul_pos_of_neg_of_neg ha_neg hb_neg
      · have h0in : (0 : ℝ) ∈ Set.Icc (h.eval (a0 : ℝ)) (h.eval (b0 : ℝ)) := ⟨le_of_lt ha_neg, le_of_lt hb_pos⟩
        rcases intermediate_value_Icc hab hcont h0in with ⟨y, hy, hy0⟩
        exact absurd hy0 (hh_ne y hy)
    · rcases lt_or_gt_of_ne hb_ne with hb_neg | hb_pos
      · have h0in : (0 : ℝ) ∈ Set.Icc (h.eval (b0 : ℝ)) (h.eval (a0 : ℝ)) := ⟨le_of_lt hb_neg, le_of_lt ha_pos⟩
        rcases intermediate_value_Icc' hab hcont h0in with ⟨y, hy, hy0⟩
        exact absurd hy0 (hh_ne y hy)
      · exact mul_pos ha_pos hb_pos
  have hqR_a : ((q.eval a0 : ℚ) : ℝ) = ((a0 : ℝ) - ξ) * h.eval (a0 : ℝ) := by
    rw [← eval_map_rat, hq_eq]; simp
  have hqR_b : ((q.eval b0 : ℚ) : ℝ) = ((b0 : ℝ) - ξ) * h.eval (b0 : ℝ) := by
    rw [← eval_map_rat, hq_eq]; simp
  have hprodR : ((q.eval a0 * q.eval b0 : ℚ) : ℝ) < 0 := by
    push_cast
    rw [hqR_a, hqR_b]
    have hlin : ((a0 : ℝ) - ξ) * ((b0 : ℝ) - ξ) < 0 :=
      mul_neg_of_neg_of_pos (sub_neg.mpr ha0) (sub_pos.mpr hb0)
    have heq : (((a0 : ℝ) - ξ) * h.eval (a0 : ℝ)) * (((b0 : ℝ) - ξ) * h.eval (b0 : ℝ)) =
        (((a0 : ℝ) - ξ) * ((b0 : ℝ) - ξ)) * (h.eval (a0 : ℝ) * h.eval (b0 : ℝ)) := by ring
    rw [heq]
    exact mul_neg_of_neg_of_pos hlin hh_same_sign
  exact_mod_cast hprodR

-- Step 5: Explicit T-step rational bisection

def bisectStep (q : Polynomial ℚ) (ab : ℚ × ℚ) : ℚ × ℚ :=
  let m := (ab.1 + ab.2) / 2
  if q.eval m = 0 then (m, m)
  else if q.eval ab.1 * q.eval m < 0 then (ab.1, m)
  else (m, ab.2)

def dyadicApproxPoly (q : Polynomial ℚ) (a0 b0 : ℚ) (T : ℕ) : ℚ :=
  if q.eval a0 = 0 then dyadicRound T a0
  else if q.eval b0 = 0 then dyadicRound T b0
  else dyadicRound T ((bisectStep q)^[T] (a0, b0)).1

def dyadicApproxAlg (p : Polynomial ℤ) (k : IntervalKind) (a b : ℚ) (η : ℚ) : ℚ :=
  let qQ := squareFreePartQ (p.map (Int.castRingHom ℚ))
  let qTilde := removeEndpointRootsQ qQ k a b
  dyadicApproxPoly qTilde (max a 0) (min b 1) (dyadicSteps η)

private lemma ivt_unique_root_in_subinterval {q : Polynomial ℚ} {a0 b0 u v : ℚ} {ξ : ℝ}
    (huniq : ∀ y : ℝ, (a0 : ℝ) ≤ y → y ≤ (b0 : ℝ) → aeval y q = 0 → y = ξ)
    (ha0 : a0 ≤ u) (hb0 : v ≤ b0) (huv : u ≤ v)
    (hsign : q.eval u * q.eval v < 0) :
    (u : ℝ) ≤ ξ ∧ ξ ≤ (v : ℝ) := by
  have hcont : ContinuousOn (fun y : ℝ => (q.map (algebraMap ℚ ℝ)).eval y) (Set.Icc (u : ℝ) (v : ℝ)) :=
    (Polynomial.continuous _).continuousOn
  have huvR : (u : ℝ) ≤ (v : ℝ) := by exact_mod_cast huv
  have hqu : (q.map (algebraMap ℚ ℝ)).eval (u : ℝ) = ((q.eval u : ℚ) : ℝ) :=
    eval_map_rat q u
  have hqv : (q.map (algebraMap ℚ ℝ)).eval (v : ℝ) = ((q.eval v : ℚ) : ℝ) :=
    eval_map_rat q v
  have hsignR : ((q.eval u : ℚ) : ℝ) * ((q.eval v : ℚ) : ℝ) < 0 := by exact_mod_cast hsign
  have hex : ∃ y ∈ Set.Icc (u : ℝ) (v : ℝ), (q.map (algebraMap ℚ ℝ)).eval y = 0 := by
    by_cases hu_neg : ((q.eval u : ℚ) : ℝ) < 0
    · have hv_pos : 0 < ((q.eval v : ℚ) : ℝ) := by nlinarith
      have h0in : (0 : ℝ) ∈ Set.Icc ((q.map (algebraMap ℚ ℝ)).eval (u : ℝ))
          ((q.map (algebraMap ℚ ℝ)).eval (v : ℝ)) := by
        rw [hqu, hqv]; exact ⟨le_of_lt hu_neg, le_of_lt hv_pos⟩
      exact intermediate_value_Icc huvR hcont h0in
    · have hu_pos : 0 < ((q.eval u : ℚ) : ℝ) := by
        have hne : ((q.eval u : ℚ) : ℝ) ≠ 0 := fun h => by rw [h, zero_mul] at hsignR; exact lt_irrefl 0 hsignR
        push_neg at hu_neg
        exact lt_of_le_of_ne hu_neg (Ne.symm hne)
      have hv_neg : ((q.eval v : ℚ) : ℝ) < 0 := by nlinarith
      have h0in : (0 : ℝ) ∈ Set.Icc ((q.map (algebraMap ℚ ℝ)).eval (v : ℝ))
          ((q.map (algebraMap ℚ ℝ)).eval (u : ℝ)) := by
        rw [hqu, hqv]; exact ⟨le_of_lt hv_neg, le_of_lt hu_pos⟩
      exact intermediate_value_Icc' huvR hcont h0in
  rcases hex with ⟨y, hy, hy0⟩
  have hya : (a0 : ℝ) ≤ y := le_trans (by exact_mod_cast ha0) hy.1
  have hyb : y ≤ (b0 : ℝ) := le_trans hy.2 (by exact_mod_cast hb0)
  have hyξ : y = ξ := huniq y hya hyb (by rw [aeval_eq_eval_map_rat]; exact hy0)
  rw [← hyξ]
  exact hy

private lemma rat_den_dvd_add_div2 {x y : ℚ} {D : ℕ} (hD : 0 < D)
    (hx : x.den ∣ D) (hy : y.den ∣ D) :
    ((x + y) / 2).den ∣ 2 * D := by
  rcases hx with ⟨kx, hkx⟩
  rcases hy with ⟨ky, hky⟩
  have hdenx : (x.den : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt x.den_pos
  have hdeny : (y.den : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt y.den_pos
  have hDne : (D : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hD
  have heq : (x + y) / 2 = ((x.num * (kx : ℤ) + y.num * (ky : ℤ) : ℤ) : ℚ) / ((2 * D : ℕ) : ℚ) := by
    have hkxQ : (D : ℚ) = (x.den : ℚ) * (kx : ℚ) := by exact_mod_cast hkx
    have hkyQ : (D : ℚ) = (y.den : ℚ) * (ky : ℚ) := by exact_mod_cast hky
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    push_cast
    field_simp [hdenx, hdeny, hDne]
    calc
      ((x.num : ℚ) * (y.den : ℚ) + (x.den : ℚ) * (y.num : ℚ)) * (D : ℚ)
        = (x.num : ℚ) * (y.den : ℚ) * (D : ℚ) + (y.num : ℚ) * (x.den : ℚ) * (D : ℚ) := by ring
      _ = (x.num : ℚ) * (y.den : ℚ) * ((x.den : ℚ) * (kx : ℚ)) +
          (y.num : ℚ) * (x.den : ℚ) * ((y.den : ℚ) * (ky : ℚ)) := by
            conv_lhs => arg 1; rw [hkxQ]
            conv_lhs => arg 2; rw [hkyQ]
      _ = (x.den : ℚ) * (y.den : ℚ) * ((x.num : ℚ) * (kx : ℚ) + (y.num : ℚ) * (ky : ℚ)) := by ring
  exact rat_den_dvd_of_div (by positivity) heq

private lemma bisectStep_invariant {q : Polynomial ℚ} {a0 b0 : ℚ} {ξ : ℝ}
    (ha0b0 : a0 < b0) (hsign0 : q.eval a0 * q.eval b0 < 0)
    (huniq : ∀ y : ℝ, (a0 : ℝ) ≤ y → y ≤ (b0 : ℝ) → aeval y q = 0 → y = ξ)
    (t : ℕ) :
    let ab := (bisectStep q)^[t] (a0, b0)
    a0 ≤ ab.1 ∧ ab.2 ≤ b0 ∧
    (ab.1 : ℝ) ≤ ξ ∧ ξ ≤ (ab.2 : ℝ) ∧
    ab.2 - ab.1 ≤ (b0 - a0) / (2 : ℚ) ^ t ∧
    (ab.1 = ab.2 ∨ (ab.1 < ab.2 ∧ q.eval ab.1 * q.eval ab.2 < 0)) ∧
    ab.1.den ∣ 2 ^ t * Nat.lcm a0.den b0.den ∧
    ab.2.den ∣ 2 ^ t * Nat.lcm a0.den b0.den := by
  induction t with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, div_one, one_mul]
    have hξ := ivt_unique_root_in_subinterval huniq le_rfl le_rfl (le_of_lt ha0b0) hsign0
    exact ⟨le_rfl, le_rfl, hξ.1, hξ.2, le_rfl, Or.inr ⟨ha0b0, hsign0⟩,
      Nat.dvd_lcm_left _ _, Nat.dvd_lcm_right _ _⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    set ab := (bisectStep q)^[t] (a0, b0)
    set m : ℚ := (ab.1 + ab.2) / 2
    have hDpos : 0 < 2 ^ t * Nat.lcm a0.den b0.den := by
      have hlcm : 0 < Nat.lcm a0.den b0.den := Nat.lcm_pos a0.den_pos b0.den_pos
      positivity
    have hm_den : m.den ∣ 2 ^ (t + 1) * Nat.lcm a0.den b0.den := by
      have h1 := rat_den_dvd_add_div2 hDpos ih.2.2.2.2.2.2.1 ih.2.2.2.2.2.2.2
      have heq : 2 * (2 ^ t * Nat.lcm a0.den b0.den) = 2 ^ (t + 1) * Nat.lcm a0.den b0.den := by ring
      rwa [heq] at h1
    have ha_den : ab.1.den ∣ 2 ^ (t + 1) * Nat.lcm a0.den b0.den :=
      dvd_trans ih.2.2.2.2.2.2.1 ⟨2, by ring⟩
    have hb_den : ab.2.den ∣ 2 ^ (t + 1) * Nat.lcm a0.den b0.den :=
      dvd_trans ih.2.2.2.2.2.2.2 ⟨2, by ring⟩
    have hlen_half : (ab.2 - ab.1) / 2 ≤ (b0 - a0) / (2 : ℚ) ^ (t + 1) := by
      have h1 : (b0 - a0) / (2 : ℚ) ^ t / 2 = (b0 - a0) / (2 : ℚ) ^ (t + 1) := by
        rw [pow_succ]; ring
      rw [← h1]
      linarith [ih.2.2.2.2.1]
    have hab_le : ab.1 ≤ ab.2 := by
      rcases ih.2.2.2.2.2.1 with h | h
      · exact le_of_eq h
      · exact le_of_lt h.1
    have ha0m : a0 ≤ m := by dsimp [m]; linarith [ih.1, hab_le]
    have hmb0 : m ≤ b0 := by dsimp [m]; linarith [ih.2.1, hab_le]
    have hstep_eq : bisectStep q ab =
        if q.eval m = 0 then (m, m)
        else if q.eval ab.1 * q.eval m < 0 then (ab.1, m)
        else (m, ab.2) := rfl
    rw [hstep_eq]
    by_cases hqm : q.eval m = 0
    · rw [if_pos hqm]
      have hm_eq : (m : ℝ) = ξ := by
        have hqmR : aeval (m : ℝ) q = 0 := by
          rw [aeval_eq_eval_map_rat, eval_map_rat, hqm]; norm_num
        exact huniq (m : ℝ) (by exact_mod_cast ha0m) (by exact_mod_cast hmb0) hqmR
      refine ⟨ha0m, hmb0, le_of_eq hm_eq, le_of_eq hm_eq.symm, ?_, Or.inl rfl, hm_den, hm_den⟩
      have h0 : (0 : ℚ) ≤ (b0 - a0) / (2 : ℚ) ^ (t + 1) :=
        div_nonneg (by linarith) (by positivity)
      linarith
    · rw [if_neg hqm]
      rcases ih.2.2.2.2.2.1 with hEq | ⟨hLt, hSign⟩
      · have hm_eq : m = ab.1 := by dsimp [m]; linarith
        have hξ1 : (ab.1 : ℝ) = ξ := le_antisymm ih.2.2.1 (by rw [hEq]; exact ih.2.2.2.1)
        by_cases hs1 : q.eval ab.1 * q.eval m < 0
        · rw [if_pos hs1]
          refine ⟨ih.1, hmb0, ih.2.2.1, by rw [hm_eq]; exact le_of_eq hξ1.symm, ?_, Or.inl hm_eq.symm, ha_den, hm_den⟩
          have h0 : (0 : ℚ) ≤ (b0 - a0) / (2 : ℚ) ^ (t + 1) :=
            div_nonneg (by linarith) (by positivity)
          linarith
        · rw [if_neg hs1]
          refine ⟨ha0m, ih.2.1, by rw [hm_eq]; exact le_of_eq hξ1, ih.2.2.2.1, ?_, Or.inl (by linarith), hm_den, hb_den⟩
          have h0 : (0 : ℚ) ≤ (b0 - a0) / (2 : ℚ) ^ (t + 1) :=
            div_nonneg (by linarith) (by positivity)
          linarith
      · have ham : ab.1 < m := by dsimp [m]; linarith
        have hmb : m < ab.2 := by dsimp [m]; linarith
        by_cases hs1 : q.eval ab.1 * q.eval m < 0
        · rw [if_pos hs1]
          have hξ := ivt_unique_root_in_subinterval huniq ih.1 hmb0 (le_of_lt ham) hs1
          refine ⟨ih.1, hmb0, hξ.1, hξ.2, ?_, Or.inr ⟨ham, hs1⟩, ha_den, hm_den⟩
          have heq : m - ab.1 = (ab.2 - ab.1) / 2 := by dsimp [m]; ring
          linarith
        · rw [if_neg hs1]
          have hs2 : q.eval m * q.eval ab.2 < 0 := by
            have hprod : (q.eval ab.1 * q.eval m) * (q.eval m * q.eval ab.2) =
                (q.eval m) ^ 2 * (q.eval ab.1 * q.eval ab.2) := by ring
            have hsq : 0 < (q.eval m) ^ 2 := sq_pos_of_ne_zero hqm
            have hneg : (q.eval ab.1 * q.eval m) * (q.eval m * q.eval ab.2) < 0 := by
              rw [hprod]; exact mul_neg_of_pos_of_neg hsq hSign
            have hpos1 : 0 < q.eval ab.1 * q.eval m := by
              push_neg at hs1
              have hne : q.eval ab.1 * q.eval m ≠ 0 := by
                intro h0; rw [h0, zero_mul] at hneg; exact lt_irrefl 0 hneg
              exact lt_of_le_of_ne hs1 (Ne.symm hne)
            nlinarith
          have hξ := ivt_unique_root_in_subinterval huniq ha0m ih.2.1 (le_of_lt hmb) hs2
          refine ⟨ha0m, ih.2.1, hξ.1, hξ.2, ?_, Or.inr ⟨hmb, hs2⟩, hm_den, hb_den⟩
          have heq : ab.2 - m = (ab.2 - ab.1) / 2 := by dsimp [m]; ring
          linarith

-- Helper: removing one excluded endpoint root preserves simple root at ξ and clears root at c
private lemma removeOneEndpoint_spec {q : Polynomial ℚ} {c : ℚ} {ξ : ℝ} (incl : Bool)
    (hq0 : q ≠ 0) (hqξ : aeval ξ q = 0)
    (hsimple_ξ : ∃ h : Polynomial ℝ, q.map (algebraMap ℚ ℝ) = (X - C ξ) * h ∧ h.eval ξ ≠ 0)
    (hsimple_c : aeval (c : ℝ) q = 0 →
      ∃ h : Polynomial ℝ, q.map (algebraMap ℚ ℝ) = (X - C (c : ℝ)) * h ∧ h.eval (c : ℝ) ≠ 0)
    (hξ_ne_c : incl = false → ξ ≠ (c : ℝ)) :
    let q' := if !incl && q.eval c == 0 then q / (X - C c) else q
    q' ≠ 0 ∧ q' ∣ q ∧ aeval ξ q' = 0 ∧
    (∃ h : Polynomial ℝ, q'.map (algebraMap ℚ ℝ) = (X - C ξ) * h ∧ h.eval ξ ≠ 0) ∧
    (∀ y : ℝ, aeval y q' = 0 → aeval y q = 0) ∧
    (incl = false → aeval (c : ℝ) q' ≠ 0) := by
  intro q'
  by_cases hcond : (!incl && q.eval c == 0) = true
  · have hincl : incl = false := by cases incl <;> simp at hcond ⊢
    have hqc : q.eval c = 0 := by simpa [hincl] using hcond
    have hqcR : aeval (c : ℝ) q = 0 := by
      rw [aeval_eq_eval_map_rat, eval_map_rat, hqc]; norm_num
    have hdiv := div_linear_spec hq0 hqc (hsimple_c hqcR)
    have hq'_eq : q' = q / (X - C c) := by dsimp [q']; rw [if_pos hcond]
    rw [hq'_eq]
    have hξc := hξ_ne_c hincl
    have hq'ξ : aeval ξ (q / (X - C c)) = 0 :=
      (hdiv.2.2.2.2 ξ hξc).mpr hqξ
    refine ⟨hdiv.1, hdiv.2.1, hq'ξ, ?_, ?_, fun _ => hdiv.2.2.2.1⟩
    · rcases hsimple_ξ with ⟨h, hh_eq, hh_ne⟩
      have hmulR : (X - C (c : ℝ)) *
          (q / (X - C c)).map (algebraMap ℚ ℝ) =
          (X - C ξ) * h := by
        have h1 := congrArg (Polynomial.map (algebraMap ℚ ℝ)) hdiv.2.2.1
        simpa [map_mul, map_sub, map_X, map_C, hh_eq] using h1
      have hroot1 : ((q / (X - C c)).map (algebraMap ℚ ℝ)).eval ξ = 0 := by
        rw [← aeval_eq_eval_map_rat]; exact hq'ξ
      rcases dvd_iff_isRoot.mpr hroot1 with ⟨h1, hh1⟩
      refine ⟨h1, hh1, ?_⟩
      rw [hh1] at hmulR
      have hcancel : (X - C (c : ℝ)) * h1 = h :=
        mul_left_cancel₀ (X_sub_C_ne_zero ξ) (by
          calc (X - C ξ) * ((X - C (c : ℝ)) * h1)
              = (X - C (c : ℝ)) * ((X - C ξ) * h1) := by ring
            _ = (X - C ξ) * h := hmulR)
      intro h10; apply hh_ne; rw [← hcancel, eval_mul, h10, mul_zero]
    · intro y hy
      by_cases hyc : y = (c : ℝ)
      · subst hyc; exact hqcR
      · exact (hdiv.2.2.2.2 y hyc).mp hy
  · have hq'_eq : q' = q := by dsimp [q']; rw [if_neg hcond]
    rw [hq'_eq]
    refine ⟨hq0, dvd_rfl, hqξ, hsimple_ξ, fun _ hy => hy, ?_⟩
    intro hincl h0
    apply hcond
    rw [aeval_eq_eval_map_rat, eval_map_rat] at h0
    have hqc : q.eval c = 0 := by exact_mod_cast h0
    simp [hincl, hqc]

-- Complete Lemma 10 for real-algebraic entries across all 4 interval kinds
theorem lemma10_real_algebraic {p : Polynomial ℤ} {k : IntervalKind} {a b : ℚ} {ξ : ℝ}
    (hiso : IsIsolatingEncoding p k a b ξ) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    {η : ℚ} (hη0 : 0 < η) (hη1 : η < 1) :
    let T := dyadicSteps η
    let ξTilde := dyadicApproxAlg p k a b η
    (∃ m : ℤ, 0 ≤ m ∧ m ≤ (2 : ℤ) ^ T ∧ ξTilde = (m : ℚ) / (2 : ℚ) ^ T) ∧
    0 ≤ ξTilde ∧ ξTilde ≤ 1 ∧
    0 ≤ ξ - (ξTilde : ℝ) ∧ ξ - (ξTilde : ℝ) ≤ (η : ℝ) ∧
    (2 : ℚ) ^ T < 4 / η := by
  intro T ξTilde
  rcases hiso with ⟨hp0, hab, hin, hroot, huniq⟩
  set pQ : Polynomial ℚ := p.map (Int.castRingHom ℚ)
  have hpQ0 : pQ ≠ 0 := fun h0 => hp0 ((Polynomial.map_eq_zero_iff Int.cast_injective).mp h0)
  have haeval_pQ : ∀ y : ℝ, aeval y pQ = aeval y p := fun y =>
    aeval_map_algebraMap ℚ y p
  set qQ : Polynomial ℚ := squareFreePartQ pQ
  have hsq := squareFreePartQ_spec hpQ0
  set qTilde : Polynomial ℚ := removeEndpointRootsQ qQ k a b
  have hξ_in_cc : (a : ℝ) ≤ ξ ∧ ξ ≤ (b : ℝ) := by
    cases k <;> unfold inInterval at hin
    · exact hin
    · exact ⟨le_of_lt hin.1, le_of_lt hin.2⟩
    · exact ⟨le_of_lt hin.1, hin.2⟩
    · exact ⟨hin.1, le_of_lt hin.2⟩
  have hqQ_ξ : aeval ξ qQ = 0 := (hsq.2.2.1 ξ).mpr (by rw [haeval_pQ]; exact hroot)
  set q1 : Polynomial ℚ :=
    if !leftIncluded k && qQ.eval a == 0 then qQ / (X - C a) else qQ
  have hq1 := removeOneEndpoint_spec (c := a) (leftIncluded k) hsq.1 hqQ_ξ (hsq.2.2.2 ξ hqQ_ξ)
    (fun h => hsq.2.2.2 (a : ℝ) h) (by
      intro hL; cases k <;> simp only [leftIncluded, inInterval] at hL hin
      · exact Bool.noConfusion hL
      · linarith
      · linarith
      · exact Bool.noConfusion hL)
  have hq1_simple_b : aeval (b : ℝ) q1 = 0 →
      ∃ h : Polynomial ℝ, q1.map (algebraMap ℚ ℝ) = (X - C (b : ℝ)) * h ∧
        h.eval (b : ℝ) ≠ 0 := by
    intro hqbR
    rcases hsq.2.2.2 (b : ℝ) (hq1.2.2.2.2.1 (b : ℝ) hqbR) with ⟨hb, hhb_eq, hhb_ne⟩
    rcases hq1.2.1 with ⟨c1, hc1⟩
    have hqbR' : (q1.map (algebraMap ℚ ℝ)).eval (b : ℝ) = 0 := by
      rw [← aeval_eq_eval_map_rat]; exact hqbR
    rcases dvd_iff_isRoot.mpr hqbR' with ⟨h1b, hh1b⟩
    refine ⟨h1b, hh1b, fun h0 => hhb_ne ?_⟩
    have hmulR : (X - C (b : ℝ)) * (h1b * c1.map (algebraMap ℚ ℝ)) =
        (X - C (b : ℝ)) * hb := by
      have h1 := congrArg (Polynomial.map (algebraMap ℚ ℝ)) hc1
      rw [Polynomial.map_mul, hh1b, hhb_eq] at h1
      rw [← mul_assoc]; exact h1.symm
    have hcancel := mul_left_cancel₀ (X_sub_C_ne_zero (b : ℝ)) hmulR
    rw [← hcancel, eval_mul, h0, zero_mul]
  have hq2 := removeOneEndpoint_spec (c := b) (rightIncluded k) hq1.1 hq1.2.2.1 hq1.2.2.2.1
    hq1_simple_b (by
      intro hR; cases k <;> simp only [rightIncluded, inInterval] at hR hin
      · exact Bool.noConfusion hR
      · linarith
      · exact Bool.noConfusion hR
      · linarith)
  have hqTilde_uniq : ∀ y : ℝ, (a : ℝ) ≤ y → y ≤ (b : ℝ) → aeval y qTilde = 0 → y = ξ := by
    intro y hya hyb hy0
    have hyq1 : aeval y q1 = 0 := hq2.2.2.2.2.1 y hy0
    have hy_in : inInterval k a b y := by
      cases k with
      | cc => exact ⟨hya, hyb⟩
      | oo =>
        exact ⟨lt_of_le_of_ne hya (Ne.symm fun h => hq1.2.2.2.2.2 rfl (h ▸ hyq1)),
               lt_of_le_of_ne hyb (fun h => hq2.2.2.2.2.2 rfl (h ▸ hy0))⟩
      | oc => exact ⟨lt_of_le_of_ne hya (Ne.symm fun h => hq1.2.2.2.2.2 rfl (h ▸ hyq1)), hyb⟩
      | co => exact ⟨hya, lt_of_le_of_ne hyb (fun h => hq2.2.2.2.2.2 rfl (h ▸ hy0))⟩
    exact huniq y hy_in (by rw [← haeval_pQ]; exact (hsq.2.2.1 y).mp (hq1.2.2.2.2.1 y hyq1))
  -- Step 3–5: Clamp to [0, 1] and run bisection
  set a0 : ℚ := max a 0
  set b0 : ℚ := min b 1
  have ha0_nonneg : 0 ≤ a0 := le_max_right a 0
  have hb0_le1 : b0 ≤ 1 := min_le_right b 1
  have ha0_le_ξ : (a0 : ℝ) ≤ ξ := by dsimp [a0]; rw [Rat.cast_max]; exact max_le hξ_in_cc.1 (by simpa using hξ0)
  have hξ_le_b0 : ξ ≤ (b0 : ℝ) := by dsimp [b0]; rw [Rat.cast_min]; exact le_min hξ_in_cc.2 (by simpa using hξ1)
  have ha0_le_b0 : a0 ≤ b0 := by exact_mod_cast le_trans ha0_le_ξ hξ_le_b0
  have huniq0 : ∀ y : ℝ, (a0 : ℝ) ≤ y → y ≤ (b0 : ℝ) → aeval y qTilde = 0 → y = ξ :=
    fun y hya hyb hy0 => hqTilde_uniq y (le_trans (by exact_mod_cast le_max_left a 0) hya)
      (le_trans hyb (by exact_mod_cast min_le_left b 1)) hy0
  have hTspec := dyadicSteps_spec hη0 hη1
  have hξT_eq : ξTilde =
      if qTilde.eval a0 = 0 then dyadicRound T a0
      else if qTilde.eval b0 = 0 then dyadicRound T b0
      else dyadicRound T ((bisectStep qTilde)^[T] (a0, b0)).1 := rfl
  rw [hξT_eq]
  by_cases ha0_root : qTilde.eval a0 = 0
  · rw [if_pos ha0_root]
    have hξ_eq : (a0 : ℝ) = ξ := huniq0 (a0 : ℝ) le_rfl (by exact_mod_cast ha0_le_b0) (by
      rw [aeval_eq_eval_map_rat, eval_map_rat, ha0_root]; norm_num)
    have hr := lemma10_rational ha0_nonneg (le_trans ha0_le_b0 hb0_le1) hη0 hη1
    rw [← hξ_eq]
    exact ⟨⟨dyadicFloor T a0, hr.1, hr.2.1, rfl⟩, hr.2.2.2.1, hr.2.2.2.2.1,
      hr.2.2.2.2.2.1, hr.2.2.2.2.2.2, hTspec.2.2⟩
  · rw [if_neg ha0_root]
    by_cases hb0_root : qTilde.eval b0 = 0
    · rw [if_pos hb0_root]
      have hξ_eq : (b0 : ℝ) = ξ := huniq0 (b0 : ℝ) (by exact_mod_cast ha0_le_b0) le_rfl (by
        rw [aeval_eq_eval_map_rat, eval_map_rat, hb0_root]; norm_num)
      have hr := lemma10_rational (le_trans ha0_nonneg ha0_le_b0) hb0_le1 hη0 hη1
      rw [← hξ_eq]
      exact ⟨⟨dyadicFloor T b0, hr.1, hr.2.1, rfl⟩, hr.2.2.2.1, hr.2.2.2.2.1,
        hr.2.2.2.2.2.1, hr.2.2.2.2.2.2, hTspec.2.2⟩
    · rw [if_neg hb0_root]
      have ha0_lt : (a0 : ℝ) < ξ := lt_of_le_of_ne ha0_le_ξ fun h => ha0_root (by
        have h1 := hq2.2.2.1; rw [← h, aeval_eq_eval_map_rat, eval_map_rat] at h1; exact_mod_cast h1)
      have hb0_lt : ξ < (b0 : ℝ) := lt_of_le_of_ne hξ_le_b0 fun h => hb0_root (by
        have h1 := hq2.2.2.1; rw [h, aeval_eq_eval_map_rat, eval_map_rat] at h1; exact_mod_cast h1)
      have ha0b0_lt : a0 < b0 := by exact_mod_cast lt_trans ha0_lt hb0_lt
      have hsign0 : qTilde.eval a0 * qTilde.eval b0 < 0 :=
        simple_unique_root_sign_change ha0_lt hb0_lt hq2.2.2.2.1 huniq0
      have hinv := bisectStep_invariant ha0b0_lt hsign0 huniq0 T
      set aT : ℚ := ((bisectStep qTilde)^[T] (a0, b0)).1
      set bT : ℚ := ((bisectStep qTilde)^[T] (a0, b0)).2
      have haT_le : (aT : ℝ) ≤ ξ := hinv.2.2.1
      have hξ_le_bT : ξ ≤ (bT : ℝ) := hinv.2.2.2.1
      have haT0 : 0 ≤ aT := le_trans ha0_nonneg hinv.1
      have haT1 : aT ≤ 1 := le_trans (by exact_mod_cast le_trans haT_le hξ_le_bT) (le_trans hinv.2.1 hb0_le1)
      have hr := dyadicRound_spec T haT0 haT1
      have hwidth : (bT : ℝ) - (aT : ℝ) ≤ 1 / (2 : ℝ) ^ T := by
        have h1 : bT - aT ≤ 1 / (2 : ℚ) ^ T := le_trans hinv.2.2.2.2.1
          (div_le_div_of_nonneg_right (by linarith) (by positivity))
        have h1R := Rat.cast_le (K := ℝ).mpr h1; push_cast at h1R; exact h1R
      have hround_err : (aT : ℝ) - (dyadicRound T aT : ℝ) < 1 / (2 : ℝ) ^ T := by
        have h1 := Rat.cast_lt (K := ℝ).mpr hr.2.2.2; push_cast at h1; exact h1
      have hround_nonneg : 0 ≤ (aT : ℝ) - (dyadicRound T aT : ℝ) := by
        have h1 := Rat.cast_le (K := ℝ).mpr hr.2.2.1; push_cast at h1; exact h1
      have h2T_eq : (1 : ℝ) / (2 : ℝ) ^ T + 1 / (2 : ℝ) ^ T = 1 / (2 : ℝ) ^ (T - 1) := by
        have hsub : T = (T - 1) + 1 := by omega
        have hpow : (2 : ℝ) ^ T = 2 * (2 : ℝ) ^ (T - 1) := by
          conv_lhs => rw [hsub, pow_succ]
          ring
        rw [hpow]; field_simp [show (2 : ℝ) ^ (T - 1) ≠ 0 by positivity]; ring
      have hη_ge : (1 : ℝ) / (2 : ℝ) ^ (T - 1) ≤ (η : ℝ) := by
        have h1 := Rat.cast_le (K := ℝ).mpr hTspec.2.1; push_cast at h1; exact h1
      refine ⟨⟨dyadicFloor T aT, hr.1.1, hr.1.2, rfl⟩, hr.2.1.1, hr.2.1.2, ?_, ?_, hTspec.2.2⟩
      · linarith [haT_le, hround_nonneg]
      · linarith [hξ_le_bT, hwidth, hround_err, h2T_eq, hη_ge]

-- Section 14: Theorem 11 (Polynomial-Gap CLIQUE Decision Separation & Reduction)

def eps0Q (n k : ℕ) : ℚ := DeltaQ n k / 8
def tauQ (n k : ℕ) : ℚ := TYesQ n k - (3 / 2) * eps0Q n k
def etaQ {n : ℕ} (G : UndirectedGraph n) (k : ℕ) : ℚ :=
  eps0Q n k / (16 * ((Fintype.card (CheapSrc G) : ℚ) + 1))

def A_matQ {Ω C : Type*} [Fintype Ω]
    (P : Option C → Option C → Ω → Ω → ℚ) (sQ : Ω → Ω → ℚ) :
    Option C → Option C → ℚ :=
  fun i j => ∑ ω : Ω, ∑ ω' : Ω, P i j ω ω' * sQ ω ω'

def auditExpectedQ {C : Type*} [Fintype C]
    (AQ : Option C → Option C → ℚ) (rQ : C → ℚ) (i : Option C) : ℚ :=
  ∑ k : C, rQ k * AQ i (some k)

def marginQ {Ω C : Type*} [Fintype Ω] [Fintype C]
    (P : Option C → Option C → Ω → Ω → ℚ) (sQ : Ω → Ω → ℚ) (rQ : C → ℚ) (i : C) : ℚ :=
  let AQ := A_matQ P sQ
  AQ none none - auditExpectedQ AQ rQ none + auditExpectedQ AQ rQ (some i) -
    max (AQ (some i) none) (AQ (some i) (some i))

def LambdaQ {Ω C : Type*} [Fintype Ω] [Fintype C] [Nonempty C]
    (P : Option C → Option C → Ω → Ω → ℚ) (sQ : Ω → Ω → ℚ) (rQ : C → ℚ) : ℚ :=
  Finset.univ.inf' univ_nonempty (fun i : C => marginQ P sQ rQ i)

lemma LambdaQ_cast {Ω C : Type*} [Fintype Ω] [Fintype C] [Nonempty C]
    (P : Option C → Option C → Ω → Ω → ℚ) (sQ : Ω → Ω → ℚ) (rQ : C → ℚ) :
    (LambdaQ P sQ rQ : ℝ) = Lambda P (fun ω ω' => (sQ ω ω' : ℝ)) (fun k => (rQ k : ℝ)) := by
  have hAQ : ∀ i j : Option C, (A_matQ P sQ i j : ℝ) = A_mat P (fun ω ω' => (sQ ω ω' : ℝ)) i j := by
    intro i j; unfold A_matQ A_mat expectedScoreMat realMarginals; push_cast; rfl
  have hArQ : ∀ i : Option C,
      (auditExpectedQ (A_matQ P sQ) rQ i : ℝ) =
      auditExpected (A_mat P (fun ω ω' => (sQ ω ω' : ℝ))) (fun k => (rQ k : ℝ)) i := by
    intro i; unfold auditExpectedQ auditExpected; push_cast; simp_rw [hAQ]
  have hMQ : ∀ i : C,
      (marginQ P sQ rQ i : ℝ) = margin P (fun ω ω' => (sQ ω ω' : ℝ)) (fun k => (rQ k : ℝ)) i := by
    intro i; unfold marginQ margin marginOfMat; push_cast; rw [hAQ, hAQ, hAQ, hArQ, hArQ]
  unfold LambdaQ Lambda toleranceOfMat
  have hhom : ((Finset.univ.inf' univ_nonempty (fun i : C => marginQ P sQ rQ i) : ℚ) : ℝ) =
      Finset.univ.inf' univ_nonempty (fun i : C => (marginQ P sQ rQ i : ℝ)) := by
    apply le_antisymm
    · refine Finset.le_inf' univ_nonempty _ fun i _ => ?_
      exact Rat.cast_le.mpr (inf'_le (fun j : C => marginQ P sQ rQ j) (mem_univ i))
    · rcases Finset.exists_mem_eq_inf' univ_nonempty (fun i : C => marginQ P sQ rQ i) with
        ⟨i0, hi0, hEq⟩
      rw [hEq]
      exact inf'_le (fun i : C => (marginQ P sQ rQ i : ℝ)) hi0
  rw [hhom]
  congr 1; ext i; exact hMQ i

lemma theorem11_param_bounds {n k : ℕ} (G : UndirectedGraph n)
    (hn : 3 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n - 1) :
    (0 < eps0Q n k ∧ eps0Q n k < 1) ∧
    (0 < etaQ G k ∧ etaQ G k < 1) ∧
    (tauQ n k = TYesQ n k - (3 / 16 : ℚ) * DeltaQ n k) ∧
    (1 / eps0Q n k < 76800 * (n : ℚ) ^ 3) ∧
    (1 / etaQ G k < 2 * 10 ^ 6 * (n : ℚ) ^ 5) := by
  have h54 := lemma5_part4 hn hk hkn
  have h55 := lemma5_part5 hn hk
  have hnQ : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hd_pos : (0 : ℚ) < (Fintype.card (CheapSrc G) : ℚ) + 1 := by positivity
  have heps0 : 0 < eps0Q n k := by unfold eps0Q; linarith [h55.2.1]
  have heps1 : eps0Q n k < 1 := by unfold eps0Q; linarith [h55.2.2]
  have heta0 : 0 < etaQ G k := div_pos heps0 (by positivity)
  have heta1 : etaQ G k < 1 := by
    unfold etaQ
    rw [div_lt_one (by positivity)]
    have hge1 : (1 : ℚ) ≤ (Fintype.card (CheapSrc G) : ℚ) + 1 := by
      have : (0 : ℚ) ≤ (Fintype.card (CheapSrc G) : ℚ) := by positivity
      linarith
    linarith
  have htau : tauQ n k = TYesQ n k - (3 / 16 : ℚ) * DeltaQ n k := by
    unfold tauQ eps0Q; ring
  have hinv_eps : 1 / eps0Q n k < 76800 * (n : ℚ) ^ 3 := by
    unfold eps0Q
    rw [show 1 / (DeltaQ n k / 8) = 8 / DeltaQ n k by ring]
    rw [div_lt_iff₀ h55.2.1]
    have h := (div_lt_iff₀ (by positivity : (0 : ℚ) < 9600 * (n : ℚ) ^ 3)).mp h54.2.2.2
    linarith
  have hinv_eta : 1 / etaQ G k < 2 * 10 ^ 6 * (n : ℚ) ^ 5 := by
    unfold etaQ
    have h1 : 1 / (eps0Q n k / (16 * ((Fintype.card (CheapSrc G) : ℚ) + 1))) =
        16 * ((Fintype.card (CheapSrc G) : ℚ) + 1) * (1 / eps0Q n k) := by
      field_simp [ne_of_gt heps0, ne_of_gt hd_pos]
    rw [h1]
    have hd_le : (Fintype.card (CheapSrc G) : ℚ) + 1 ≤ ((n : ℚ) ^ 2 + 3 * (n : ℚ) + 4) / 2 := by
      have h2 := two_mul_card_cheapSrc_le G
      have h2Q : 2 * (Fintype.card (CheapSrc G) : ℚ) ≤ (n : ℚ) ^ 2 + 3 * (n : ℚ) + 2 := by
        exact_mod_cast h2
      linarith
    have hpoly : 16 * (((n : ℚ) ^ 2 + 3 * (n : ℚ) + 4) / 2) * (76800 * (n : ℚ) ^ 3) <
        2 * 10 ^ 6 * (n : ℚ) ^ 5 := by
      have hquad : (n : ℚ) ^ 2 + 3 * (n : ℚ) + 4 ≤ (22 / 9 : ℚ) * (n : ℚ) ^ 2 := by nlinarith
      have hn3 : (0 : ℚ) < (n : ℚ) ^ 3 := by positivity
      have hn5 : (0 : ℚ) < (n : ℚ) ^ 5 := by positivity
      have hstep : 16 * (((n : ℚ) ^ 2 + 3 * (n : ℚ) + 4) / 2) * (76800 * (n : ℚ) ^ 3) ≤
          16 * (((22 / 9 : ℚ) * (n : ℚ) ^ 2) / 2) * (76800 * (n : ℚ) ^ 3) := by
        nlinarith [hquad, hn3]
      have hnum : 16 * (((22 / 9 : ℚ) * (n : ℚ) ^ 2) / 2) * (76800 * (n : ℚ) ^ 3) =
          (13516800 / 9 : ℚ) * (n : ℚ) ^ 5 := by ring
      linarith [hstep, hnum, hn5]
    have hstep1 : 16 * ((Fintype.card (CheapSrc G) : ℚ) + 1) * (1 / eps0Q n k) <
        16 * ((Fintype.card (CheapSrc G) : ℚ) + 1) * (76800 * (n : ℚ) ^ 3) :=
      mul_lt_mul_of_pos_left hinv_eps (by positivity)
    have hstep2 : 16 * ((Fintype.card (CheapSrc G) : ℚ) + 1) * (76800 * (n : ℚ) ^ 3) ≤
        16 * (((n : ℚ) ^ 2 + 3 * (n : ℚ) + 4) / 2) * (76800 * (n : ℚ) ^ 3) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  exact ⟨⟨heps0, heps1⟩, ⟨heta0, heta1⟩, htau, hinv_eps, hinv_eta⟩

-- Helper: denominator divisibility under finite sums, products, sub, max, inf'
private lemma rat_den_dvd_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) {D : ℕ} (hD : 0 < D)
    (hf : ∀ i ∈ s, (f i).den ∣ D) : (∑ i ∈ s, f i).den ∣ D := by
  have hex : ∀ i ∈ s, ∃ a : ℤ, f i = (a : ℚ) / (D : ℚ) := by
    intro i hi
    rcases hf i hi with ⟨k, hk⟩
    refine ⟨(f i).num * (k : ℤ), ?_⟩
    have hden_ne : ((f i).den : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (f i).den_pos
    have hDne : (D : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hD
    have hkQ : (D : ℚ) = ((f i).den : ℚ) * (k : ℚ) := by exact_mod_cast hk
    conv_lhs => rw [← Rat.num_div_den (f i)]
    push_cast; field_simp [hden_ne, hDne]; rw [hkQ]; ring
  choose a ha using hex
  have hsum_eq : ∑ i ∈ s, f i = ((∑ i ∈ s.attach, a i.1 i.2 : ℤ) : ℚ) / (D : ℚ) := by
    rw [← sum_attach s f, div_eq_mul_inv]
    push_cast
    rw [sum_mul]
    refine sum_congr rfl fun i _ => by rw [← div_eq_mul_inv]; exact ha i.1 i.2
  exact rat_den_dvd_of_div hD hsum_eq

private lemma rat_den_dvd_mul {x y : ℚ} {D1 D2 : ℕ} (h1 : 0 < D1) (h2 : 0 < D2)
    (hx : x.den ∣ D1) (hy : y.den ∣ D2) : (x * y).den ∣ D1 * D2 := by
  rcases hx with ⟨k1, hk1⟩
  rcases hy with ⟨k2, hk2⟩
  have heq : x * y = ((x.num * y.num * (k1 : ℤ) * (k2 : ℤ) : ℤ) : ℚ) / ((D1 * D2 : ℕ) : ℚ) := by
    have h1Q : (D1 : ℚ) = (x.den : ℚ) * (k1 : ℚ) := by exact_mod_cast hk1
    have h2Q : (D2 : ℚ) = (y.den : ℚ) * (k2 : ℚ) := by exact_mod_cast hk2
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    push_cast
    have hdx : (x.den : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt x.den_pos
    have hdy : (y.den : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt y.den_pos
    have hD1 : (D1 : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt h1
    have hD2 : (D2 : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt h2
    field_simp [hdx, hdy, hD1, hD2]
    rw [h1Q, h2Q]; ring
  exact rat_den_dvd_of_div (Nat.mul_pos h1 h2) heq

private lemma rat_den_dvd_add {x y : ℚ} {D : ℕ} (hD : 0 < D)
    (hx : x.den ∣ D) (hy : y.den ∣ D) : (x + y).den ∣ D := by
  have h := rat_den_dvd_sum (Finset.univ : Finset Bool) (fun b => if b then x else y) hD (fun b _ => by
    cases b
    · simpa using hy
    · simpa using hx)
  simpa [Fintype.sum_bool] using h

private lemma rat_den_dvd_neg {x : ℚ} {D : ℕ} (hx : x.den ∣ D) : (-x).den ∣ D := by
  simpa [Rat.den_neg_eq_den] using hx

private lemma rat_den_dvd_sub {x y : ℚ} {D : ℕ} (hD : 0 < D)
    (hx : x.den ∣ D) (hy : y.den ∣ D) : (x - y).den ∣ D := by
  rw [sub_eq_add_neg]
  exact rat_den_dvd_add hD hx (rat_den_dvd_neg hy)

lemma theorem11_step5_eval_bounds {n k T : ℕ} (G : UndirectedGraph n)
    (hn : 3 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n - 1)
    (sQ : Alphabet n → Alphabet n → ℚ) (rQ : CheapSrc G → ℚ)
    (hsQ : ∀ ω ω', ∃ m : ℤ, 0 ≤ m ∧ m ≤ (2 : ℤ) ^ T ∧ sQ ω ω' = (m : ℚ) / (2 : ℚ) ^ T)
    (hrQ : ∀ i : CheapSrc G, ∃ m : ℤ, 0 ≤ m ∧ m ≤ (2 : ℤ) ^ T ∧ rQ i = (m : ℚ) / (2 : ℚ) ^ T)
    (hrQ_sum : ∑ i : CheapSrc G, rQ i ≤ 1) :
    let D0 := 14400 * n ^ 2 * NZ n k
    let AQ := A_matQ (redMarginals G k) sQ
    (∀ i j, 0 ≤ AQ i j ∧ AQ i j ≤ 1 ∧ (AQ i j).den ∣ D0 * 2 ^ T) ∧
    (∀ i, 0 ≤ auditExpectedQ AQ rQ i ∧ auditExpectedQ AQ rQ i ≤ 1 ∧
      (auditExpectedQ AQ rQ i).den ∣ D0 * 2 ^ (2 * T)) ∧
    (∀ i, -4 ≤ marginQ (redMarginals G k) sQ rQ i ∧ marginQ (redMarginals G k) sQ rQ i ≤ 4 ∧
      (marginQ (redMarginals G k) sQ rQ i).den ∣ D0 * 2 ^ (2 * T)) ∧
    (-4 ≤ LambdaQ (redMarginals G k) sQ rQ ∧ LambdaQ (redMarginals G k) sQ rQ ≤ 4 ∧
      (LambdaQ (redMarginals G k) sQ rQ).den ∣ D0 * 2 ^ (2 * T)) := by
  intro D0 AQ
  have hprom := lemma6_satisfiesPromise G hn hk
  have hNZpos := NZ_pos hn hk
  have hD0pos : 0 < D0 := by dsimp [D0]; positivity
  have h2Tpos : 0 < 2 ^ T := by positivity
  have hsQ_Icc : ∀ ω ω', 0 ≤ sQ ω ω' ∧ sQ ω ω' ≤ 1 ∧ (sQ ω ω').den ∣ 2 ^ T := by
    intro ω ω'
    rcases hsQ ω ω' with ⟨m, hm0, hm1, hmeq⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hmeq]; exact div_nonneg (by exact_mod_cast hm0) (by positivity)
    · rw [hmeq, div_le_one (by positivity)]; exact_mod_cast hm1
    · exact rat_den_dvd_of_div h2Tpos (by simpa using hmeq)
  have hrQ_Icc : ∀ i, 0 ≤ rQ i ∧ rQ i ≤ 1 ∧ (rQ i).den ∣ 2 ^ T := by
    intro i
    rcases hrQ i with ⟨m, hm0, hm1, hmeq⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hmeq]; exact div_nonneg (by exact_mod_cast hm0) (by positivity)
    · rw [hmeq, div_le_one (by positivity)]; exact_mod_cast hm1
    · exact rat_den_dvd_of_div h2Tpos (by simpa using hmeq)
  have hAQ : ∀ i j, 0 ≤ AQ i j ∧ AQ i j ≤ 1 ∧ (AQ i j).den ∣ D0 * 2 ^ T := by
    intro i j
    refine ⟨?_, ?_, ?_⟩
    · refine sum_nonneg fun ω _ => sum_nonneg fun ω' _ =>
        mul_nonneg (promise_nonneg hprom i j ω ω') (hsQ_Icc ω ω').1
    · calc
        ∑ ω : Alphabet n, ∑ ω' : Alphabet n, redMarginals G k i j ω ω' * sQ ω ω'
          ≤ ∑ ω : Alphabet n, ∑ ω' : Alphabet n, redMarginals G k i j ω ω' * 1 :=
            sum_le_sum fun ω _ => sum_le_sum fun ω' _ =>
              mul_le_mul_of_nonneg_left (hsQ_Icc ω ω').2.1 (promise_nonneg hprom i j ω ω')
        _ = 1 := by simp [promise_sum_one hprom i j]
    · refine rat_den_dvd_sum Finset.univ _ (Nat.mul_pos hD0pos h2Tpos) fun ω _ => ?_
      refine rat_den_dvd_sum Finset.univ _ (Nat.mul_pos hD0pos h2Tpos) fun ω' _ => ?_
      exact rat_den_dvd_mul hD0pos h2Tpos
        (lemma6_rational_denom_bounds G hn hk hkn i j ω ω').2.1 (hsQ_Icc ω ω').2.2
  have hD2eq : 2 ^ T * (D0 * 2 ^ T) = D0 * 2 ^ (2 * T) := by
    rw [show 2 * T = T + T by ring, pow_add]; ring
  have hAr : ∀ i, 0 ≤ auditExpectedQ AQ rQ i ∧ auditExpectedQ AQ rQ i ≤ 1 ∧
      (auditExpectedQ AQ rQ i).den ∣ D0 * 2 ^ (2 * T) := by
    intro i
    refine ⟨?_, ?_, ?_⟩
    · exact sum_nonneg fun j _ => mul_nonneg (hrQ_Icc j).1 (hAQ i (some j)).1
    · calc
        ∑ j : CheapSrc G, rQ j * AQ i (some j)
          ≤ ∑ j : CheapSrc G, rQ j * 1 :=
            sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hAQ i (some j)).2.1 (hrQ_Icc j).1
        _ ≤ 1 := by simpa using hrQ_sum
    · refine rat_den_dvd_sum Finset.univ _ (by positivity) fun j _ => ?_
      have hdvd := rat_den_dvd_mul h2Tpos (Nat.mul_pos hD0pos h2Tpos) (hrQ_Icc j).2.2 (hAQ i (some j)).2.2
      rwa [hD2eq] at hdvd
  have hD1_dvd_D2 : D0 * 2 ^ T ∣ D0 * 2 ^ (2 * T) := ⟨2 ^ T, by rw [show 2 * T = T + T by ring, pow_add]; ring⟩
  have hM : ∀ i, -4 ≤ marginQ (redMarginals G k) sQ rQ i ∧ marginQ (redMarginals G k) sQ rQ i ≤ 4 ∧
      (marginQ (redMarginals G k) sQ rQ i).den ∣ D0 * 2 ^ (2 * T) := by
    intro i
    unfold marginQ
    have h00 := hAQ none none
    have h0r := hAr none
    have hir := hAr (some i)
    have hi0 := hAQ (some i) none
    have hii := hAQ (some i) (some i)
    have hmax0 : 0 ≤ max (AQ (some i) none) (AQ (some i) (some i)) := le_max_of_le_left hi0.1
    have hmax1 : max (AQ (some i) none) (AQ (some i) (some i)) ≤ 1 := max_le hi0.2.1 hii.2.1
    have hmax_dvd : (max (AQ (some i) none) (AQ (some i) (some i))).den ∣ D0 * 2 ^ (2 * T) := by
      rcases le_total (AQ (some i) none) (AQ (some i) (some i)) with h | h
      · rw [max_eq_right h]; exact dvd_trans hii.2.2 hD1_dvd_D2
      · rw [max_eq_left h]; exact dvd_trans hi0.2.2 hD1_dvd_D2
    refine ⟨by linarith, by linarith, ?_⟩
    exact rat_den_dvd_sub (by positivity)
      (rat_den_dvd_add (by positivity)
        (rat_den_dvd_sub (by positivity) (dvd_trans h00.2.2 hD1_dvd_D2) h0r.2.2) hir.2.2)
      hmax_dvd
  have hLam : -4 ≤ LambdaQ (redMarginals G k) sQ rQ ∧ LambdaQ (redMarginals G k) sQ rQ ≤ 4 ∧
      (LambdaQ (redMarginals G k) sQ rQ).den ∣ D0 * 2 ^ (2 * T) := by
    rcases Finset.exists_mem_eq_inf' univ_nonempty (fun i : CheapSrc G => marginQ (redMarginals G k) sQ rQ i) with
      ⟨i0, _, hi0⟩
    change LambdaQ (redMarginals G k) sQ rQ = marginQ (redMarginals G k) sQ rQ i0 at hi0
    rw [hi0]
    exact hM i0
  exact ⟨hAQ, hAr, hM, hLam⟩

theorem theorem11_clique_decision_separation {n k : ℕ} (G : UndirectedGraph n)
    (hn : 3 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n - 1)
    {s : Alphabet n → Alphabet n → ℝ} {r : CheapSrc G → ℝ}
    (hadm : IsAdmissible (redMarginals G k) s r)
    (happrox : LambdaStar (redMarginals G k) - (eps0Q n k : ℝ) ≤ Lambda (redMarginals G k) s r)
    {sQ : Alphabet n → Alphabet n → ℚ} {rQ : CheapSrc G → ℚ}
    (hs_err : ∀ ω ω', |(sQ ω ω' : ℝ) - s ω ω'| ≤ (etaQ G k : ℝ))
    (hr_err : ∀ i : CheapSrc G, |(rQ i : ℝ) - r i| ≤ (etaQ G k : ℝ)) :
    |(LambdaQ (redMarginals G k) sQ rQ : ℝ) - Lambda (redMarginals G k) s r| ≤
      (1 / 4 : ℝ) * (eps0Q n k : ℝ) ∧
    (HasClique G k →
      (TYesQ n k : ℝ) - (5 / 4 : ℝ) * (eps0Q n k : ℝ) ≤ (LambdaQ (redMarginals G k) sQ rQ : ℝ) ∧
      tauQ n k < LambdaQ (redMarginals G k) sQ rQ) ∧
    (¬ HasClique G k →
      (LambdaQ (redMarginals G k) sQ rQ : ℝ) ≤ (TYesQ n k : ℝ) - (7 / 4 : ℝ) * (eps0Q n k : ℝ) ∧
      LambdaQ (redMarginals G k) sQ rQ < tauQ n k) ∧
    (HasClique G k ↔ tauQ n k ≤ LambdaQ (redMarginals G k) sQ rQ) := by
  have hprom := lemma6_satisfiesPromise G hn hk
  have hp := theorem11_param_bounds G hn hk hkn
  have heps0_pos : (0 : ℝ) < (eps0Q n k : ℝ) := by exact_mod_cast hp.1.1
  have heta0 : (0 : ℝ) ≤ (etaQ G k : ℝ) := by exact_mod_cast le_of_lt hp.2.1.1
  have heta1 : (etaQ G k : ℝ) ≤ 1 := by exact_mod_cast le_of_lt hp.2.1.2
  have hlip := lemma9_lipschitz (promise_nonneg hprom) (promise_sum_one hprom)
    hadm.1.2 hadm.2.1 (fun ω ω' => (sQ ω ω' : ℝ)) (fun i => (rQ i : ℝ))
    heta0 heta1 hs_err hr_err
  rw [← LambdaQ_cast] at hlip
  have hlip_eq : 4 * ((Fintype.card (CheapSrc G) : ℝ) + 1) * (etaQ G k : ℝ) =
      (1 / 4 : ℝ) * (eps0Q n k : ℝ) := by
    unfold etaQ; push_cast
    have hdne : (Fintype.card (CheapSrc G) : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hdne]; ring
  rw [hlip_eq] at hlip
  have hlip_abs := abs_le.mp hlip
  have htauR : (tauQ n k : ℝ) = (TYesQ n k : ℝ) - (3 / 2 : ℝ) * (eps0Q n k : ℝ) := by
    unfold tauQ; push_cast; ring
  have hDelta_eps : (1 / 4 : ℝ) * (DeltaQ n k : ℝ) = 2 * (eps0Q n k : ℝ) := by
    unfold eps0Q; push_cast; ring
  have hYES : HasClique G k →
      (TYesQ n k : ℝ) - (5 / 4 : ℝ) * (eps0Q n k : ℝ) ≤ (LambdaQ (redMarginals G k) sQ rQ : ℝ) ∧
      tauQ n k < LambdaQ (redMarginals G k) sQ rQ := by
    intro hcl
    have hcomp := (proposition7_completeness G hn hk hkn hcl).2
    have h1 : (TYesQ n k : ℝ) - (5 / 4 : ℝ) * (eps0Q n k : ℝ) ≤
        (LambdaQ (redMarginals G k) sQ rQ : ℝ) := by linarith
    have h2R : (tauQ n k : ℝ) < (LambdaQ (redMarginals G k) sQ rQ : ℝ) := by linarith
    exact ⟨h1, by exact_mod_cast h2R⟩
  have hNO : ¬ HasClique G k →
      (LambdaQ (redMarginals G k) sQ rQ : ℝ) ≤ (TYesQ n k : ℝ) - (7 / 4 : ℝ) * (eps0Q n k : ℝ) ∧
      LambdaQ (redMarginals G k) sQ rQ < tauQ n k := by
    intro hncl
    have hno : ∀ K : Finset (Fin n), IsClique G K → K.card < k := by
      intro K hK
      by_contra hge
      push_neg at hge
      rcases exists_subset_card_eq hge with ⟨K', hKsub, hKcard⟩
      have hK' : IsClique G K' := fun a ha b hb hab => hK a (hKsub ha) b (hKsub hb) hab
      exact hncl ⟨K', hK', hKcard⟩
    have hsound := (proposition8_soundness G hn hk hkn hno).1 s r hadm.1 hadm.2.1
    have h1 : (LambdaQ (redMarginals G k) sQ rQ : ℝ) ≤
        (TYesQ n k : ℝ) - (7 / 4 : ℝ) * (eps0Q n k : ℝ) := by linarith
    have h2R : (LambdaQ (redMarginals G k) sQ rQ : ℝ) < (tauQ n k : ℝ) := by linarith
    exact ⟨h1, by exact_mod_cast h2R⟩
  have hiff : HasClique G k ↔ tauQ n k ≤ LambdaQ (redMarginals G k) sQ rQ := by
    constructor
    · intro hcl; exact le_of_lt (hYES hcl).2
    · intro hge
      by_contra hncl
      exact not_lt_of_ge hge (hNO hncl).2
  exact ⟨hlip, hYES, hNO, hiff⟩

-- Section 15: End-to-End Real-Algebraic Entry Encoding and Theorem 11 Bundling

inductive EntryEncoding (ξ : ℝ)
  | rat (u : ℚ) (hu : (u : ℝ) = ξ)
  | alg (p : Polynomial ℤ) (k : IntervalKind) (a b : ℚ) (hiso : IsIsolatingEncoding p k a b ξ)

def roundEntry (η : ℚ) {ξ : ℝ} : EntryEncoding ξ → ℚ
  | .rat u _ => dyadicRound (dyadicSteps η) u
  | .alg p k a b _ => dyadicApproxAlg p k a b η

lemma roundEntry_spec {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    {η : ℚ} (hη0 : 0 < η) (hη1 : η < 1) (enc : EntryEncoding ξ) :
    let T := dyadicSteps η
    let ξQ := roundEntry η enc
    (∃ m : ℤ, 0 ≤ m ∧ m ≤ (2 : ℤ) ^ T ∧ ξQ = (m : ℚ) / (2 : ℚ) ^ T) ∧
    0 ≤ ξQ ∧ ξQ ≤ 1 ∧
    0 ≤ ξ - (ξQ : ℝ) ∧ ξ - (ξQ : ℝ) ≤ (η : ℝ) ∧
    |(ξQ : ℝ) - ξ| ≤ (η : ℝ) ∧
    (2 : ℚ) ^ T < 4 / η := by
  intro T ξQ
  have hT := dyadicSteps_spec hη0 hη1
  cases enc with
  | rat u hu =>
    have hu0 : 0 ≤ u := by exact_mod_cast (hu.symm ▸ hξ0)
    have hu1 : u ≤ 1 := by exact_mod_cast (hu.symm ▸ hξ1)
    have hr := lemma10_rational hu0 hu1 hη0 hη1
    have h0 : 0 ≤ ξ - (dyadicRound T u : ℝ) := by rw [← hu]; exact hr.2.2.2.2.2.1
    have h1 : ξ - (dyadicRound T u : ℝ) ≤ (η : ℝ) := by rw [← hu]; exact hr.2.2.2.2.2.2
    have habs : |(dyadicRound T u : ℝ) - ξ| ≤ (η : ℝ) := by
      rw [abs_le]; constructor <;> linarith
    exact ⟨⟨dyadicFloor T u, hr.1, hr.2.1, rfl⟩, hr.2.2.2.1, hr.2.2.2.2.1, h0, h1, habs, hT.2.2⟩
  | alg p k a b hiso =>
    have ha := lemma10_real_algebraic hiso hξ0 hξ1 hη0 hη1
    have habs : |(dyadicApproxAlg p k a b η : ℝ) - ξ| ≤ (η : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ha.2.2.2.1, ha.2.2.2.2.1]
    exact ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, habs, ha.2.2.2.2.2⟩

theorem theorem11_end_to_end_reduction {n k : ℕ} (G : UndirectedGraph n)
    (hn : 3 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n - 1)
    {s : Alphabet n → Alphabet n → ℝ} {r : CheapSrc G → ℝ}
    (hadm : IsAdmissible (redMarginals G k) s r)
    (happrox : LambdaStar (redMarginals G k) - (eps0Q n k : ℝ) ≤ Lambda (redMarginals G k) s r)
    (encS : ∀ ω ω', EntryEncoding (s ω ω'))
    (encR : ∀ i : CheapSrc G, EntryEncoding (r i)) :
    let η := etaQ G k
    let T := dyadicSteps η
    let sQ : Alphabet n → Alphabet n → ℚ := fun ω ω' => roundEntry η (encS ω ω')
    let rQ : CheapSrc G → ℚ := fun i => roundEntry η (encR i)
    ((2 : ℚ) ^ T < 4 / η) ∧
    (∑ i : CheapSrc G, rQ i ≤ 1) ∧
    (-4 ≤ LambdaQ (redMarginals G k) sQ rQ ∧ LambdaQ (redMarginals G k) sQ rQ ≤ 4 ∧
      (LambdaQ (redMarginals G k) sQ rQ).den ∣ 14400 * n ^ 2 * NZ n k * 2 ^ (2 * T)) ∧
    (HasClique G k → tauQ n k < LambdaQ (redMarginals G k) sQ rQ) ∧
    (¬ HasClique G k → LambdaQ (redMarginals G k) sQ rQ < tauQ n k) ∧
    (HasClique G k ↔ tauQ n k ≤ LambdaQ (redMarginals G k) sQ rQ) := by
  intro η T sQ rQ
  have hp := theorem11_param_bounds G hn hk hkn
  have hη0 := hp.2.1.1
  have hη1 := hp.2.1.2
  have hs_spec : ∀ ω ω',
      (∃ m : ℤ, 0 ≤ m ∧ m ≤ (2 : ℤ) ^ T ∧ sQ ω ω' = (m : ℚ) / (2 : ℚ) ^ T) ∧
      |(sQ ω ω' : ℝ) - s ω ω'| ≤ (η : ℝ) := by
    intro ω ω'
    have h := roundEntry_spec (hadm.1.2 ω ω').1 (hadm.1.2 ω ω').2 hη0 hη1 (encS ω ω')
    exact ⟨h.1, h.2.2.2.2.2.1⟩
  have hr_le1 : ∀ i : CheapSrc G, r i ≤ 1 := by
    intro i
    calc
      r i ≤ ∑ j : CheapSrc G, r j :=
        single_le_sum (fun j _ => hadm.2.1.1 j) (mem_univ i)
      _ = 1 := hadm.2.1.2
  have hr_spec : ∀ i : CheapSrc G,
      (∃ m : ℤ, 0 ≤ m ∧ m ≤ (2 : ℤ) ^ T ∧ rQ i = (m : ℚ) / (2 : ℚ) ^ T) ∧
      (rQ i : ℝ) ≤ r i ∧
      |(rQ i : ℝ) - r i| ≤ (η : ℝ) := by
    intro i
    have h := roundEntry_spec (hadm.2.1.1 i) (hr_le1 i) hη0 hη1 (encR i)
    exact ⟨h.1, by linarith [h.2.2.2.1], h.2.2.2.2.2.1⟩
  have hrQ_sum : ∑ i : CheapSrc G, rQ i ≤ 1 := by
    have hR : ((∑ i : CheapSrc G, rQ i : ℚ) : ℝ) ≤ 1 := by
      push_cast
      calc
        ∑ i : CheapSrc G, (rQ i : ℝ) ≤ ∑ i : CheapSrc G, r i :=
          sum_le_sum fun i _ => (hr_spec i).2.1
        _ = 1 := hadm.2.1.2
    exact_mod_cast hR
  have hstep5 := (theorem11_step5_eval_bounds G hn hk hkn sQ rQ
    (fun ω ω' => (hs_spec ω ω').1) (fun i => (hr_spec i).1) hrQ_sum).2.2.2
  have hsep := theorem11_clique_decision_separation G hn hk hkn hadm happrox
    (fun ω ω' => (hs_spec ω ω').2) (fun i => (hr_spec i).2.2)
  exact ⟨(dyadicSteps_spec hη0 hη1).2.2, hrQ_sum, hstep5,
    fun h => (hsep.2.1 h).2, fun h => (hsep.2.2.1 h).2, hsep.2.2.2⟩

-- Section 16: Public Certificate Targets

namespace Certificate

-- Target 1: Core Peer-Audit Model + Lemmas 1–4
def modelAndWorldLemmas : Prop :=
  (∀ (C : Type) [Fintype C] (A : Matrix (Option C) (Option C) ℝ),
    (∀ i j, A i j = A j i) →
    ∀ (r : C → ℝ), ∑ k : C, r k = 1 → ∀ i : C,
      marginOfMat A r i = (∑ j : C, r j * BOfMat A i j) + cOfMat A i ∧
      marginOfMat A r i ≤ ∑ j : C, r j * BOfMat A i j ∧
      marginOfMat A r i ≤ (∑ j : C, r j * BOfMat A i j) + (A (some i) none - A (some i) (some i)) ∧
      (0 ≤ A (some i) none - A (some i) (some i) →
        cOfMat A i = 0 ∧ marginOfMat A r i = ∑ j : C, r j * BOfMat A i j)) ∧
  (∀ (T Ω C : Type) [Fintype T] [Fintype Ω] [DecidableEq Ω] [Fintype C] [DecidableEq C]
    (μ : T → ℚ), (∀ θ, 0 ≤ μ θ) → (∑ θ : T, μ θ = 1) →
    ∀ (q : T → Option C → Ω → ℚ),
      (∀ θ i ω, 0 ≤ q θ i ω) → (∀ θ i, ∑ ω : Ω, q θ i ω = 1) →
      IsExchangeableLaw (latentJointLaw μ q) ∧
      (∀ i j ω ω', marginalXY (latentJointLaw μ q) i j ω ω' = latentMarginals μ q i j ω ω') ∧
      SatisfiesPromise (latentMarginals μ q) ∧
      (∀ (s : Matrix Ω Ω ℝ), IsPosSemidef s → IsPosSemidef (A_mat (latentMarginals μ q) s))) ∧
  (∀ (C : Type) [Fintype C] (α β γ : ℝ),
    (0 ≤ α ∧ α ≤ 1) → (0 ≤ β ∧ β ≤ 1) → (0 ≤ γ ∧ γ ≤ 1) →
    ∀ (lam : Option C → ℝ), lam none = 0 →
      (-2 ≤ α - 2 * γ + β ∧ α - 2 * γ + β ≤ 2) ∧
      (∀ i j : C, BOfMat (asymWorldMat α β γ lam) i j =
        lam (some i) * lam (some j) * (α - 2 * γ + β)) ∧
      (∀ i : C, asymWorldMat α β γ lam (some i) none - asymWorldMat α β γ lam (some i) (some i) =
        lam (some i) * (1 - lam (some i)) * (α - γ) + (lam (some i)) ^ 2 * (γ - β)) ∧
      (∀ (r : C → ℝ), IsAuditDist r → ∀ i : C, lam (some i) = 1 / 5 →
        (∀ j : C, 0 ≤ lam (some j) ∧ lam (some j) ≤ 2 / 5) →
        (∑ j : C, r j * BOfMat (asymWorldMat α β γ lam) i j) +
          (asymWorldMat α β γ lam (some i) none - asymWorldMat α β γ lam (some i) (some i)) ≤ 7 / 25)) ∧
  (∀ (C : Type) (α β γ : ℝ) (Δ : Option C → ℝ), Δ none = 0 →
    (∀ i j : Option C, symWorldMat α β γ Δ i j =
      (α + 2 * γ + β) / 4 + Δ i * Δ j * (α - 2 * γ + β)) ∧
    (∀ i j : C, BOfMat (symWorldMat α β γ Δ) i j =
      Δ (some i) * Δ (some j) * (α - 2 * γ + β)) ∧
    (∀ i : C, symWorldMat α β γ Δ (some i) none - symWorldMat α β γ Δ (some i) (some i) =
      -(Δ (some i)) ^ 2 * (α - 2 * γ + β)))

theorem checkedModelAndWorldLemmas : modelAndWorldLemmas := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C _ A hA r hr i
    exact ⟨lemma1_margin_decomp A hA r hr i,
      lemma1_margin_le_B A hA r hr i,
      lemma1_margin_le_B_add_diff A hA r hr i,
      fun h => lemma1_margin_eq_B_of_nonneg A hA r hr i h⟩
  · intro T Ω C _ _ _ _ _ μ hμ0 hμ1 q hq0 hq1
    have h2 := lemma2_latent_mixture_exchangeable μ hμ0 hμ1 q hq0 hq1
    exact ⟨h2.1, h2.2, latentMarginals_satisfiesPromise μ hμ0 hμ1 q hq0 hq1,
      fun s hs => lemma2_posSemidef_latent μ hμ0 q s hs⟩
  · intro C _ α β γ hα hβ hγ lam h0
    exact ⟨contrast_bounds hα hβ hγ,
      fun i j => lemma3_asym_B α β γ lam h0 i j,
      fun i => lemma3_asym_diff α β γ lam h0 i,
      fun r hr i hi hlam => lemma3_asym_combined_le_7_25 hα hβ hγ h0 hr hi hlam⟩
  · intro C α β γ Δ h0
    exact ⟨fun i j => lemma4_sym_eq α β γ Δ i j,
      fun i j => lemma4_sym_B α β γ Δ h0 i j,
      fun i => lemma4_sym_diff α β γ Δ h0 i⟩

-- Target 2: Reduction Instance I(G, k) + Lemmas 5 & 6
def reductionInstanceAndBounds : Prop :=
  ∀ (n k : ℕ) (G : UndirectedGraph n), 3 ≤ n → 2 ≤ k → k ≤ n - 1 →
    (Fintype.card (Alphabet n) = 4 * n + 2 ∧
     Fintype.card (LatentState n) = 3 * n + 1 ∧
     Fintype.card (CheapSrc G) = 2 * n + Fintype.card (NonEdge G) + 1 ∧
     2 * Fintype.card (CheapSrc G) ≤ n ^ 2 + 3 * n + 2) ∧
    (0 < piG n k ∧ 0 < piCap n k ∧ 0 < piVar n k ∧
     piG n k + (n : ℚ) * piCap n k + (n : ℚ) * piVar n k = 1) ∧
    ((3 / 25 : ℚ) * piG n k = 2 * piVar n k * (rhoQ ^ 2 + (k : ℚ) * (betaQ n) ^ 2) ∧
     (2 / 9 : ℚ) * piCap n k * (1 - 1 / (k : ℚ)) = (2 / 25 : ℚ) * piG n k) ∧
    ((1 / 3 : ℚ) * piVar n k < (2 / 25 : ℚ) * piG n k ∧
     (1 / 3 : ℚ) * piVar n k < (2 / 9 : ℚ) * piCap n k) ∧
    (ZParam n k < 6 * (n : ℚ) ∧ 1 / (6 * (n : ℚ)) < piVar n k ∧
     1 / (9600 * (n : ℚ) ^ 2 * (k : ℚ)) < DeltaQ n k ∧
     1 / (9600 * (n : ℚ) ^ 3) < DeltaQ n k) ∧
    ((0 < TYesQ n k ∧ TYesQ n k < 1) ∧ (0 < DeltaQ n k ∧ DeltaQ n k < 1)) ∧
    SatisfiesPromise (redMarginals G k) ∧
    (0 < NZ n k ∧ NZ n k < 14400 * n ^ 4) ∧
    (∀ i j ω ω',
      (0 ≤ redMarginals G k i j ω ω' ∧ redMarginals G k i j ω ω' ≤ 1) ∧
      (redMarginals G k i j ω ω').den ∣ 14400 * n ^ 2 * NZ n k ∧
      (redMarginals G k i j ω ω').den < 3 * 10 ^ 7 * n ^ 6 ∧
      (redMarginals G k i j ω ω').num.natAbs < 3 * 10 ^ 7 * n ^ 6)

theorem checkedReductionInstanceAndBounds : reductionInstanceAndBounds := by
  intro n k G hn hk hkn
  exact ⟨⟨card_alphabet n, card_latentState n, card_cheapSrc G, two_mul_card_cheapSrc_le G⟩,
    lemma5_part1 hn hk, lemma5_part2 hn hk, lemma5_part3 hn hk,
    lemma5_part4 hn hk hkn, lemma5_part5 hn hk,
    lemma6_satisfiesPromise G hn hk,
    ⟨NZ_pos hn hk, NZ_lt hn hk hkn⟩,
    fun i j ω ω' => lemma6_rational_denom_bounds G hn hk hkn i j ω ω'⟩

-- Target 3: Proposition 7 (Completeness: YES Case)
def completenessYes : Prop :=
  ∀ (n k : ℕ) (G : UndirectedGraph n), 3 ≤ n → 2 ≤ k → k ≤ n - 1 →
    HasClique G k →
    (∃ sQ : Alphabet n → Alphabet n → ℚ, ∃ rQ : CheapSrc G → ℚ,
      (∀ ω ω', sQ ω ω' = 0 ∨ sQ ω ω' = 1) ∧
      IsAdmissible (redMarginals G k) (fun ω ω' => (sQ ω ω' : ℝ)) (fun i => (rQ i : ℝ)) ∧
      Lambda (redMarginals G k) (fun ω ω' => (sQ ω ω' : ℝ)) (fun i => (rQ i : ℝ)) =
        (TYesQ n k : ℝ)) ∧
    (TYesQ n k : ℝ) ≤ LambdaStar (redMarginals G k)

theorem checkedCompletenessYes : completenessYes := by
  intro n k G hn hk hkn hcl
  exact proposition7_completeness G hn hk hkn hcl

-- Target 4: Proposition 8 (Soundness: NO Case, Without Assuming PSD)
def soundnessNo : Prop :=
  ∀ (n k : ℕ) (G : UndirectedGraph n), 3 ≤ n → 2 ≤ k → k ≤ n - 1 →
    (∀ K : Finset (Fin n), IsClique G K → K.card < k) →
    (∀ s : Alphabet n → Alphabet n → ℝ, ∀ r : CheapSrc G → ℝ,
      IsSymmScore s → IsAuditDist r →
      Lambda (redMarginals G k) s r ≤ (TYesQ n k : ℝ) - (1 / 4 : ℝ) * (DeltaQ n k : ℝ)) ∧
    LambdaStar (redMarginals G k) ≤ (TYesQ n k : ℝ) - (1 / 4 : ℝ) * (DeltaQ n k : ℝ)

theorem checkedSoundnessNo : soundnessNo := by
  intro n k G hn hk hkn hno
  exact proposition8_soundness G hn hk hkn hno

-- Target 5: Lemma 9, Lemma 10, Theorem 11 (Polynomial-Gap CLIQUE Decision Separation & Reduction)
def lipschitzDyadicAndCliqueReduction : Prop :=
  (∀ (Ω C : Type) [Fintype Ω] [Fintype C] [Nonempty C]
    (P : Option C → Option C → Ω → Ω → ℚ),
    (∀ i j ω ω', 0 ≤ P i j ω ω') →
    (∀ i j, ∑ ω : Ω, ∑ ω' : Ω, P i j ω ω' = 1) →
    ∀ (s : Ω → Ω → ℝ), (∀ ω ω', 0 ≤ s ω ω' ∧ s ω ω' ≤ 1) →
    ∀ (r : C → ℝ), IsAuditDist r →
    ∀ (sTilde : Ω → Ω → ℝ) (rTilde : C → ℝ) (η : ℝ), 0 ≤ η → η ≤ 1 →
    (∀ ω ω', |sTilde ω ω' - s ω ω'| ≤ η) →
    (∀ k : C, |rTilde k - r k| ≤ η) →
    |Lambda P sTilde rTilde - Lambda P s r| ≤ 4 * ((Fintype.card C : ℝ) + 1) * η) ∧
  (∀ (p : Polynomial ℤ) (k : IntervalKind) (a b : ℚ) (ξ : ℝ),
    IsIsolatingEncoding p k a b ξ → 0 ≤ ξ → ξ ≤ 1 →
    ∀ (η : ℚ), 0 < η → η < 1 →
      let T := dyadicSteps η
      let ξTilde := dyadicApproxAlg p k a b η
      (∃ m : ℤ, 0 ≤ m ∧ m ≤ (2 : ℤ) ^ T ∧ ξTilde = (m : ℚ) / (2 : ℚ) ^ T) ∧
      0 ≤ ξTilde ∧ ξTilde ≤ 1 ∧
      0 ≤ ξ - (ξTilde : ℝ) ∧ ξ - (ξTilde : ℝ) ≤ (η : ℝ) ∧
      (2 : ℚ) ^ T < 4 / η) ∧
  (∀ (n k : ℕ) (G : UndirectedGraph n), 3 ≤ n → 2 ≤ k → k ≤ n - 1 →
    (0 < eps0Q n k ∧ eps0Q n k < 1) ∧
    (0 < etaQ G k ∧ etaQ G k < 1) ∧
    (tauQ n k = TYesQ n k - (3 / 16 : ℚ) * DeltaQ n k) ∧
    (1 / eps0Q n k < 76800 * (n : ℚ) ^ 3) ∧
    (1 / etaQ G k < 2 * 10 ^ 6 * (n : ℚ) ^ 5)) ∧
  (∀ (n k : ℕ) (G : UndirectedGraph n), 3 ≤ n → 2 ≤ k → k ≤ n - 1 →
    ∀ (s : Alphabet n → Alphabet n → ℝ) (r : CheapSrc G → ℝ),
      IsAdmissible (redMarginals G k) s r →
      LambdaStar (redMarginals G k) - (eps0Q n k : ℝ) ≤ Lambda (redMarginals G k) s r →
      ∀ (encS : ∀ ω ω', EntryEncoding (s ω ω')) (encR : ∀ i : CheapSrc G, EntryEncoding (r i)),
        let η := etaQ G k
        let T := dyadicSteps η
        let sQ : Alphabet n → Alphabet n → ℚ := fun ω ω' => roundEntry η (encS ω ω')
        let rQ : CheapSrc G → ℚ := fun i => roundEntry η (encR i)
        ((2 : ℚ) ^ T < 4 / η) ∧
        (∑ i : CheapSrc G, rQ i ≤ 1) ∧
        (-4 ≤ LambdaQ (redMarginals G k) sQ rQ ∧ LambdaQ (redMarginals G k) sQ rQ ≤ 4 ∧
          (LambdaQ (redMarginals G k) sQ rQ).den ∣ 14400 * n ^ 2 * NZ n k * 2 ^ (2 * T)) ∧
        (HasClique G k → tauQ n k < LambdaQ (redMarginals G k) sQ rQ) ∧
        (¬ HasClique G k → LambdaQ (redMarginals G k) sQ rQ < tauQ n k) ∧
        (HasClique G k ↔ tauQ n k ≤ LambdaQ (redMarginals G k) sQ rQ)) ∧
  completenessYes ∧
  soundnessNo

theorem checkedLipschitzDyadicAndCliqueReduction : lipschitzDyadicAndCliqueReduction := by
  refine ⟨?_, ?_, ?_, ?_, checkedCompletenessYes, checkedSoundnessNo⟩
  · intro Ω C _ _ _ P h0 h1 s hs r hr sTilde rTilde η hη0 hη1 hsE hrE
    exact lemma9_lipschitz h0 h1 hs hr sTilde rTilde hη0 hη1 hsE hrE
  · intro p k a b ξ hiso h0 h1 η hη0 hη1
    exact lemma10_real_algebraic hiso h0 h1 hη0 hη1
  · intro n k G hn hk hkn
    exact theorem11_param_bounds G hn hk hkn
  · intro n k G hn hk hkn s r hadm happrox encS encR
    exact theorem11_end_to_end_reduction G hn hk hkn hadm happrox encS encR

end Certificate

end

end FrontierRL.PeerAudit583

-- Public target comparisons and axiom reports.
example : FrontierRL.PeerAudit583.Certificate.modelAndWorldLemmas := FrontierRL.PeerAudit583.Certificate.checkedModelAndWorldLemmas
#print axioms FrontierRL.PeerAudit583.Certificate.checkedModelAndWorldLemmas
example : FrontierRL.PeerAudit583.Certificate.reductionInstanceAndBounds := FrontierRL.PeerAudit583.Certificate.checkedReductionInstanceAndBounds
#print axioms FrontierRL.PeerAudit583.Certificate.checkedReductionInstanceAndBounds
example : FrontierRL.PeerAudit583.Certificate.completenessYes := FrontierRL.PeerAudit583.Certificate.checkedCompletenessYes
#print axioms FrontierRL.PeerAudit583.Certificate.checkedCompletenessYes
example : FrontierRL.PeerAudit583.Certificate.soundnessNo := FrontierRL.PeerAudit583.Certificate.checkedSoundnessNo
#print axioms FrontierRL.PeerAudit583.Certificate.checkedSoundnessNo
example : FrontierRL.PeerAudit583.Certificate.lipschitzDyadicAndCliqueReduction := FrontierRL.PeerAudit583.Certificate.checkedLipschitzDyadicAndCliqueReduction
#print axioms FrontierRL.PeerAudit583.Certificate.checkedLipschitzDyadicAndCliqueReduction

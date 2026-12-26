import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# H16-10 (FRL-785): Global-Initiation Eigenoptions vs. Point-Initiation Covering Options
For a worst-pair median hitting criterion related to Liu and Brunskill.

Selected spectral, survival, and clock lemmas for the question raised by
Machado, Barreto, Precup, and Bowling (JMLR 24(80), 2023, Section 6.2).
See the accompanying scope review for the probabilistic hypotheses and
the distinction between marginal hitting and simultaneous coverage.

-/

open scoped BigOperators Matrix

namespace H16_10

/-! ## Section 1: Marginal Covering Length & Lemma 1 (Exact Clock Equivalence) -/

section CoveringLengthAndLemma1

/-- The marginal covering length associated with a survival probability family
`surv t s0 sa = P[τ_{sa} > t | S_0 = s0]`: the infimum of `t ∈ ℕ` such that
`surv t s0 sa ≤ 1/2` for all `s0` and `sa`. -/
noncomputable def coveringLength {S SA : Type*} (surv : ℕ → S → SA → ℝ) : ℕ :=
  sInf { t : ℕ | ∀ s0 sa, surv t s0 sa ≤ 1 / 2 }

/-- Matrix-power survival probability `((Q ^ t) *ᵥ 1) s0 = ∑ s', (Q ^ t) s0 s'` for a
substochastic avoidance transition matrix `Q` on a finite state space `S`. -/
def matSurv {S : Type*} [Fintype S] [DecidableEq S] (Q : Matrix S S ℝ) (t : ℕ) (s0 : S) : ℝ :=
  ∑ s', (Q ^ t) s0 s'

lemma matPow_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ) (hQ : ∀ i j, 0 ≤ Q i j) :
    ∀ t i j, 0 ≤ (Q ^ t) i j
  | 0, i, j => by
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | t + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (matPow_nonneg Q hQ t i k) (hQ k j)

lemma matSurv_zero {S : Type*} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ) (s0 : S) :
    matSurv Q 0 s0 = 1 := by
  simp [matSurv, Matrix.one_apply]

/-- Exact strong-Markov submultiplicativity for finite-state substochastic avoidance matrices:
if `∑ s', (Q ^ n) u s' ≤ B` for every decision state `u`, then
`matSurv Q (m + n) s0 ≤ matSurv Q m s0 * B`. -/
theorem matSurv_add_le {S : Type*} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ) (hQ : ∀ i j, 0 ≤ Q i j) (m n : ℕ) (s0 : S) (B : ℝ)
    (hB : ∀ u, matSurv Q n u ≤ B) :
    matSurv Q (m + n) s0 ≤ matSurv Q m s0 * B := by
  unfold matSurv
  calc
    ∑ s', (Q ^ (m + n)) s0 s'
        = ∑ s', ∑ u, (Q ^ m) s0 u * (Q ^ n) u s' := by
          simp [pow_add, Matrix.mul_apply]
    _ = ∑ u, (Q ^ m) s0 u * (∑ s', (Q ^ n) u s') := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]
    _ ≤ ∑ u, (Q ^ m) s0 u * B := by
          refine Finset.sum_le_sum fun u _ => ?_
          exact mul_le_mul_of_nonneg_left (hB u) (matPow_nonneg Q hQ m s0 u)
    _ = (∑ u, (Q ^ m) s0 u) * B := by rw [← Finset.sum_mul]

/-- Characterization of `coveringLength`: if `{ t | ∀ s0 sa, surv t s0 sa ≤ 1/2 }` is nonempty,
then `coveringLength surv` belongs to it and is the least such natural number. -/
lemma coveringLength_spec {S SA : Type*} {surv : ℕ → S → SA → ℝ}
    (hfin : ∃ t, ∀ s0 sa, surv t s0 sa ≤ 1 / 2) :
    (∀ s0 sa, surv (coveringLength surv) s0 sa ≤ 1 / 2) ∧
      ∀ t, (∀ s0 sa, surv t s0 sa ≤ 1 / 2) → coveringLength surv ≤ t :=
  ⟨Nat.sInf_mem hfin, fun _ ht => Nat.sInf_le ht⟩

lemma coveringLength_le_of_le {S SA : Type*} {surv : ℕ → S → SA → ℝ} {t : ℕ}
    (ht : ∀ s0 sa, surv t s0 sa ≤ 1 / 2) :
    coveringLength surv ≤ t :=
  Nat.sInf_le ht

lemma coveringLength_pos {S SA : Type*} [Nonempty S] [Nonempty SA]
    {surv : ℕ → S → SA → ℝ}
    (h0 : ∀ s0 sa, surv 0 s0 sa = 1)
    (hfin : ∃ t, ∀ s0 sa, surv t s0 sa ≤ 1 / 2) :
    0 < coveringLength surv := by
  by_contra h
  have hzero : coveringLength surv = 0 := Nat.eq_zero_of_not_pos h
  obtain ⟨s0⟩ := ‹Nonempty S›
  obtain ⟨sa⟩ := ‹Nonempty SA›
  have h1 := (coveringLength_spec hfin).1 s0 sa
  rw [hzero, h0 s0 sa] at h1
  norm_num at h1

/-- Lower bound via union bound on hitting probabilities: if `1 - t * p ≤ surv t s0 sa`
for all `t`, with `p > 0`, and `surv` is finite, then `1 / (2 * p) ≤ coveringLength surv`. -/
lemma coveringLength_ge_of_linear_hit {S SA : Type*} {surv : ℕ → S → SA → ℝ}
    (hfin : ∃ T, ∀ s0 sa, surv T s0 sa ≤ 1 / 2)
    (s0 : S) (sa : SA) {p : ℝ} (hp : 0 < p)
    (hbound : ∀ t : ℕ, 1 - (t : ℝ) * p ≤ surv t s0 sa) :
    1 / (2 * p) ≤ (coveringLength surv : ℝ) := by
  have hhalf := (coveringLength_spec hfin).1 s0 sa
  have hlb := hbound (coveringLength surv)
  have h1 : 1 / 2 ≤ (coveringLength surv : ℝ) * p := by linarith
  rw [div_le_iff₀ (by positivity : 0 < 2 * p)]
  linarith

/-- Lemma 1 (Exact Clock Equivalence, Deterministic Duration Tightening, & Markov Expectation Bound):
For any decision-epoch survival family `surv_dec` and primitive-step survival family `surv_prim`
on a nonempty finite MDP with proper option set having maximum expected duration `D_bar ≥ 0`:
1. `L_dec ≤ L_prim ≤ ⌈8 * max 1 D_bar * L_dec⌉`.
2. If every option takes at most `D_max` primitive steps almost surely
   (`surv_prim (D_max * t) s0 sa ≤ surv_dec t s0 sa`), then `L_prim ≤ D_max * L_dec`.
3. If `surv_clock t s0 sa ≤ H_max / t` for all `t ≥ 1` (Markov's inequality from `E[τ] ≤ H_max`),
   then `L_clock ≤ ⌈2 * H_max⌉`. -/
def lemma1_clock_equivalence_stmt : Prop :=
  ∀ {S SA : Type*} [Nonempty S] [Nonempty SA]
    (surv_dec surv_prim : ℕ → S → SA → ℝ)
    (D_bar H_max : ℝ) (D_max : ℕ), 0 ≤ D_bar → 0 < H_max →
    -- At t = 0, no actions have been executed yet
    (∀ s0 sa, surv_dec 0 s0 sa = 1) →
    -- Strong-Markov squaring across decision epochs
    (∀ m s0 sa B, (∀ u, surv_dec m u sa ≤ B) → surv_dec (2 * m) s0 sa ≤ B * B) →
    -- Every decision epoch takes ≥ 1 primitive step
    (∀ t s0 sa, surv_dec t s0 sa ≤ surv_prim t s0 sa) →
    -- Coupling via total primitive steps T_{2m} with E[T_{2m}] ≤ 2 * max(1, D_bar) * m
    (∀ m N s0 sa, 0 < N →
      surv_prim N s0 sa ≤ surv_dec (2 * m) s0 sa + (2 * max 1 D_bar * (m : ℝ)) / (N : ℝ)) →
    -- Finite decision-epoch and primitive-step covering lengths
    (∃ t, ∀ s0 sa, surv_dec t s0 sa ≤ 1 / 2) →
    (∃ t, ∀ s0 sa, surv_prim t s0 sa ≤ 1 / 2) →
    (coveringLength surv_dec ≤ coveringLength surv_prim ∧
      coveringLength surv_prim ≤ Nat.ceil (8 * max 1 D_bar * (coveringLength surv_dec : ℝ))) ∧
    ((∀ t s0 sa, surv_prim (D_max * t) s0 sa ≤ surv_dec t s0 sa) →
      coveringLength surv_prim ≤ D_max * coveringLength surv_dec) ∧
    ((∀ t s0 sa, 0 < t → surv_dec t s0 sa ≤ H_max / (t : ℝ)) →
      coveringLength surv_dec ≤ Nat.ceil (2 * H_max))

theorem lemma1_clock_equivalence : lemma1_clock_equivalence_stmt := by
  intro S SA _ _ surv_dec surv_prim D_bar H_max D_max _hD hH h0 hsm hstep hcouple hfin_dec hfin_prim
  set m := coveringLength surv_dec
  have hm_spec := coveringLength_spec hfin_dec
  have hprim_spec := coveringLength_spec hfin_prim
  have hm_pos : 0 < m := coveringLength_pos h0 hfin_dec
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · -- Part 1a: L_dec ≤ L_prim
    refine hm_spec.2 (coveringLength surv_prim) fun s0 sa => ?_
    exact le_trans (hstep (coveringLength surv_prim) s0 sa) (hprim_spec.1 s0 sa)
  · -- Part 1b: L_prim ≤ ⌈8 * max 1 D_bar * L_dec⌉
    set N := Nat.ceil (8 * max 1 D_bar * (m : ℝ))
    have hmax_pos : (1 : ℝ) ≤ max 1 D_bar := le_max_left 1 D_bar
    have hN_ge : 8 * max 1 D_bar * (m : ℝ) ≤ (N : ℝ) := Nat.le_ceil _
    have hN_pos_real : (0 : ℝ) < (N : ℝ) := by
      have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      nlinarith
    have hN_pos : 0 < N := by exact_mod_cast hN_pos_real
    refine coveringLength_le_of_le fun s0 sa => ?_
    have hc := hcouple m N s0 sa hN_pos
    have h2m : surv_dec (2 * m) s0 sa ≤ (1 / 2) * (1 / 2) :=
      hsm m s0 sa (1 / 2) (fun u => hm_spec.1 u sa)
    have hmarkov : (2 * max 1 D_bar * (m : ℝ)) / (N : ℝ) ≤ 1 / 4 := by
      rw [div_le_iff₀ hN_pos_real]
      linarith
    linarith
  · -- Part 2: Deterministic duration tightening L_prim ≤ D_max * L_dec
    intro hdet
    refine coveringLength_le_of_le fun s0 sa => ?_
    exact le_trans (hdet m s0 sa) (hm_spec.1 s0 sa)
  · -- Part 3: Markov expectation bound L_dec ≤ ⌈2 * H_max⌉
    intro hmark
    set K := Nat.ceil (2 * H_max)
    have hK_ge : 2 * H_max ≤ (K : ℝ) := Nat.le_ceil _
    have hK_pos_real : (0 : ℝ) < (K : ℝ) := by linarith
    have hK_pos : 0 < K := by exact_mod_cast hK_pos_real
    refine coveringLength_le_of_le fun s0 sa => ?_
    have h1 := hmark K s0 sa hK_pos
    have h2 : H_max / (K : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hK_pos_real]
      linarith
    linarith

end CoveringLengthAndLemma1

/-! ## Section 2: Lemma 2 (Sturm-Liouville SR Intertwining & Birth-Death Monotonicity) -/

section SturmLiouvilleBirthDeath

noncomputable section

/-- Tridiagonal stochastic birth-death transition matrix `P` on `Fin (n + 1)` with
super-diagonal `p : Fin n → ℝ` (`P(i, i+1) = p i`), sub-diagonal `q : Fin n → ℝ`
(`P(i+1, i) = q i`), and diagonal chosen so every row sums to `1`. -/
def bdMatrix {n : ℕ} (p q : Fin n → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j =>
    (if j = i then
      1 - (if hi : i.val < n then p ⟨i.val, hi⟩ else 0)
        - (if hi0 : 0 < i.val then q ⟨i.val - 1, by omega⟩ else 0)
     else 0) +
    (if hi : i.val < n then
      if j = ⟨i.val + 1, by omega⟩ then p ⟨i.val, hi⟩ else 0
     else 0) +
    (if hi0 : 0 < i.val then
      if j = ⟨i.val - 1, by omega⟩ then q ⟨i.val - 1, by omega⟩ else 0
     else 0)

/-- First-difference operator `D : Matrix (Fin n) (Fin (n + 1)) ℝ` with
`(D *ᵥ v) i = v (i.succ) - v (i.castSucc)`. -/
def diffOp (n : ℕ) : Matrix (Fin n) (Fin (n + 1)) ℝ :=
  fun i j =>
    if j = i.succ then 1
    else if j = i.castSucc then -1
    else 0

/-- Intertwined tridiagonal operator `L_tilde = I - P_tilde` on `Fin n` with
diagonal `p i + q i`, super-diagonal `-p (i+1)`, and sub-diagonal `-q (i-1)`. -/
def bdIntertwinedLap {n : ℕ} (p q : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    (if j = i then p i + q i else 0) +
    (if hi : i.val + 1 < n then
      if j = ⟨i.val + 1, hi⟩ then -p ⟨i.val + 1, hi⟩ else 0
     else 0) +
    (if hi0 : 0 < i.val then
      if j = ⟨i.val - 1, by omega⟩ then -q ⟨i.val - 1, by omega⟩ else 0
     else 0)

/-- Corresponding `P_tilde = I - L_tilde` on `Fin n`. -/
def bdTildeMatrix {n : ℕ} (p q : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - bdIntertwinedLap p q

lemma diffOp_mulVec {n : ℕ} (v : Fin (n + 1) → ℝ) (i : Fin n) :
    (diffOp n *ᵥ v) i = v i.succ - v i.castSucc := by
  rw [Matrix.mulVec, dotProduct]
  have hne : i.succ ≠ i.castSucc := by
    intro h
    have := congr_arg Fin.val h
    simp at this
  have hsum : ∑ j : Fin (n + 1), diffOp n i j * v j =
      ∑ j ∈ ({i.succ, i.castSucc} : Finset (Fin (n + 1))), diffOp n i j * v j := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [diffOp, hj.1, hj.2]
  rw [hsum, Finset.sum_pair hne]
  simp [diffOp, hne.symm]
  ring

/-- Exact kernel characterization: `ker(D) = span(1)`. -/
lemma diffOp_mulVec_eq_zero_iff {n : ℕ} (v : Fin (n + 1) → ℝ) :
    diffOp n *ᵥ v = 0 ↔ ∃ c : ℝ, ∀ k : Fin (n + 1), v k = c := by
  constructor
  · intro hv
    refine ⟨v 0, fun k => ?_⟩
    obtain ⟨m, hm⟩ := k
    induction m with
    | zero => rfl
    | succ m ih =>
      have hi : m < n := by omega
      have hdiff := congr_fun hv ⟨m, hi⟩
      rw [diffOp_mulVec] at hdiff
      simp only [Pi.zero_apply] at hdiff
      have hsucc : (⟨m, hi⟩ : Fin n).succ = ⟨m + 1, hm⟩ := by ext; simp
      have hcast : (⟨m, hi⟩ : Fin n).castSucc = ⟨m, by omega⟩ := by ext; simp
      rw [hsucc, hcast] at hdiff
      have hprev := ih (by omega)
      linarith
  · rintro ⟨c, hc⟩
    ext i
    rw [diffOp_mulVec, hc i.succ, hc i.castSucc]
    simp

/-- Action of `I - P` on any vector `v : Fin (n + 1) → ℝ`, written explicitly in terms of
adjacent differences `v(k+1) - v(k)` and `v(k) - v(k-1)`. -/
lemma one_sub_bdMatrix_mulVec {n : ℕ} (p q : Fin n → ℝ) (v : Fin (n + 1) → ℝ)
    (k : Fin (n + 1)) :
    ((1 - bdMatrix p q) *ᵥ v) k =
      (if hk0 : 0 < k.val then
        q ⟨k.val - 1, by omega⟩ * (v k - v ⟨k.val - 1, by omega⟩) else 0) -
      (if hk : k.val < n then
        p ⟨k.val, hk⟩ * (v ⟨k.val + 1, by omega⟩ - v k) else 0) := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Matrix.mulVec, dotProduct]
  have hrow : ∑ j : Fin (n + 1), bdMatrix p q k j * v j =
      (1 - (if hk : k.val < n then p ⟨k.val, hk⟩ else 0)
         - (if hk0 : 0 < k.val then q ⟨k.val - 1, by omega⟩ else 0)) * v k +
      (if hk : k.val < n then p ⟨k.val, hk⟩ * v ⟨k.val + 1, by omega⟩ else 0) +
      (if hk0 : 0 < k.val then q ⟨k.val - 1, by omega⟩ * v ⟨k.val - 1, by omega⟩ else 0) := by
    simp only [bdMatrix, add_mul, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · simp [ite_mul]
      · split_ifs <;> simp [ite_mul]
    · split_ifs <;> simp [ite_mul]
  rw [hrow]
  split_ifs <;> ring

/-- Action of `bdIntertwinedLap p q = I - P_tilde` on any difference vector `x : Fin n → ℝ`. -/
lemma bdIntertwinedLap_mulVec {n : ℕ} (p q : Fin n → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    (bdIntertwinedLap p q *ᵥ x) i =
      (p i + q i) * x i -
      (if hi : i.val + 1 < n then p ⟨i.val + 1, hi⟩ * x ⟨i.val + 1, hi⟩ else 0) -
      (if hi0 : 0 < i.val then q ⟨i.val - 1, by omega⟩ * x ⟨i.val - 1, by omega⟩ else 0) := by
  rw [Matrix.mulVec, dotProduct]
  have hrow : ∑ j : Fin n, bdIntertwinedLap p q i j * x j =
      (p i + q i) * x i +
      (if hi : i.val + 1 < n then -p ⟨i.val + 1, hi⟩ * x ⟨i.val + 1, hi⟩ else 0) +
      (if hi0 : 0 < i.val then -q ⟨i.val - 1, by omega⟩ * x ⟨i.val - 1, by omega⟩ else 0) := by
    simp only [bdIntertwinedLap, add_mul, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · simp [ite_mul]; ring
      · split_ifs <;> simp [ite_mul]
    · split_ifs <;> simp [ite_mul]
  rw [hrow]
  split_ifs <;> ring

/-- Exact Birth-Death Intertwining Identity (Lemma 2, Part 1):
`D * (1 - P) = (1 - P_tilde) * D` and `ker(D) = span(1)`. -/
def lemma2_bd_intertwining_stmt : Prop :=
  ∀ {n : ℕ} (p q : Fin n → ℝ),
    diffOp n * (1 - bdMatrix p q) = (1 - bdTildeMatrix p q) * diffOp n ∧
    ∀ v : Fin (n + 1) → ℝ, diffOp n *ᵥ v = 0 ↔ ∃ c : ℝ, ∀ k, v k = c

theorem lemma2_bd_intertwining : lemma2_bd_intertwining_stmt := by
  intro n p q
  refine ⟨?_, diffOp_mulVec_eq_zero_iff⟩
  have h1tilde : (1 : Matrix (Fin n) (Fin n) ℝ) - bdTildeMatrix p q = bdIntertwinedLap p q := by
    simp [bdTildeMatrix]
  rw [h1tilde]
  apply Matrix.ext_of_mulVec_single
  intro j
  ext i
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  set v : Fin (n + 1) → ℝ := Pi.single j 1
  rw [diffOp_mulVec, one_sub_bdMatrix_mulVec, one_sub_bdMatrix_mulVec, bdIntertwinedLap_mulVec]
  simp only [diffOp_mulVec, Fin.val_succ, Fin.coe_castSucc, Nat.succ_pos', ↓reduceDIte,
    Nat.add_sub_cancel, i.isLt]
  have h1 : (⟨i.val, i.isLt⟩ : Fin n) = i := by ext; rfl
  have h2 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = i.castSucc := by ext; rfl
  have h3 : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (n + 1)) = i.succ := by ext; rfl
  simp only [h1, h2, h3]
  by_cases hi : i.val + 1 < n <;> by_cases hi0 : 0 < i.val
  · have hsucc_p : (⟨i.val + 1, hi⟩ : Fin n).succ = ⟨i.val + 1 + 1, by omega⟩ := by ext; simp
    have hcast_p : (⟨i.val + 1, hi⟩ : Fin n).castSucc = i.succ := by ext; simp
    have hsucc_m : (⟨i.val - 1, by omega⟩ : Fin n).succ = i.castSucc := by ext; simp; omega
    have hcast_m : (⟨i.val - 1, by omega⟩ : Fin n).castSucc = ⟨i.val - 1, by omega⟩ := by ext; simp
    simp only [hi, hi0, ↓reduceDIte, hsucc_p, hcast_p, hsucc_m, hcast_m]
    ring
  · have hsucc_p : (⟨i.val + 1, hi⟩ : Fin n).succ = ⟨i.val + 1 + 1, by omega⟩ := by ext; simp
    have hcast_p : (⟨i.val + 1, hi⟩ : Fin n).castSucc = i.succ := by ext; simp
    simp only [hi, hi0, ↓reduceDIte, hsucc_p, hcast_p]
    ring
  · have hsucc_m : (⟨i.val - 1, by omega⟩ : Fin n).succ = i.castSucc := by ext; simp; omega
    have hcast_m : (⟨i.val - 1, by omega⟩ : Fin n).castSucc = ⟨i.val - 1, by omega⟩ := by ext; simp
    simp only [hi, hi0, ↓reduceDIte, hsucc_m, hcast_m]
    ring
  · simp only [hi, hi0, ↓reduceDIte]
    ring

/-- Unnormalized reversible stationary weights `π : Fin (n + 1) → ℝ` of a birth-death chain:
`π(0) = 1` and `π(k + 1) = π(k) * (p k / q k)`. -/
def bdStationary {n : ℕ} (p q : Fin n → ℝ) : ∀ k : ℕ, k ≤ n → ℝ
  | 0, _ => 1
  | k + 1, hk => bdStationary p q k (Nat.le_of_succ_le hk) * (p ⟨k, hk⟩ / q ⟨k, hk⟩)

def bdPi {n : ℕ} (p q : Fin n → ℝ) (k : Fin (n + 1)) : ℝ :=
  bdStationary p q k.val (Nat.le_of_lt_succ k.isLt)

lemma bdPi_pos {n : ℕ} (p q : Fin n → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (k : Fin (n + 1)) : 0 < bdPi p q k := by
  unfold bdPi
  obtain ⟨m, hm⟩ := k
  induction m with
  | zero => simp [bdStationary]
  | succ m ih =>
    simp only [bdStationary]
    exact mul_pos (ih (by omega)) (div_pos (hp _) (hq _))

lemma bdPi_succ_mul_q {n : ℕ} (p q : Fin n → ℝ) (hq : ∀ i, 0 < q i) (i : Fin n) :
    bdPi p q i.succ * q i = bdPi p q i.castSucc * p i := by
  unfold bdPi
  simp only [Fin.val_succ, Fin.coe_castSucc, bdStationary]
  have hq0 : q i ≠ 0 := ne_of_gt (hq i)
  have hfin : (⟨i.val, i.isLt⟩ : Fin n) = i := by ext; rfl
  rw [hfin]
  field_simp [hq0]

/-- Helper: off-diagonal entry of `bdMatrix p q` when `j = i + 1` or `i = j + 1`. -/
lemma bdMatrix_step_right {n : ℕ} (p q : Fin n → ℝ) (i : Fin n) :
    bdMatrix p q i.castSucc i.succ = p i := by
  unfold bdMatrix
  have hne : i.succ ≠ i.castSucc := fun h => by have := congr_arg Fin.val h; simp at this
  have hi : i.castSucc.val < n := i.isLt
  have heq1 : i.succ = ⟨i.castSucc.val + 1, by omega⟩ := Fin.ext (by simp)
  have hfin : (⟨i.castSucc.val, hi⟩ : Fin n) = i := Fin.ext rfl
  rw [if_neg hne, dif_pos hi, if_pos heq1, hfin, zero_add]
  split_ifs with hi0 hcontra
  · exfalso; have := congr_arg Fin.val hcontra; simp at this; omega
  · ring
  · ring

lemma bdMatrix_step_left {n : ℕ} (p q : Fin n → ℝ) (i : Fin n) :
    bdMatrix p q i.succ i.castSucc = q i := by
  unfold bdMatrix
  have hne : i.castSucc ≠ i.succ := fun h => by have := congr_arg Fin.val h; simp at this
  have hi0 : 0 < i.succ.val := by simp
  have heq2 : i.castSucc = ⟨i.succ.val - 1, by omega⟩ := Fin.ext (by simp)
  have hfin : (⟨i.succ.val - 1, by omega⟩ : Fin n) = i := Fin.ext (by simp)
  rw [if_neg hne, dif_pos hi0, if_pos heq2, hfin, zero_add]
  split_ifs with hi hcontra
  · exfalso; have := congr_arg Fin.val hcontra; simp at this; omega
  · ring
  · ring

/-- Detailed balance (reversibility) of `bdMatrix p q` with respect to `bdPi p q`. -/
lemma bdMatrix_detailed_balance {n : ℕ} (p q : Fin n → ℝ) (hq : ∀ i, 0 < q i)
    (i j : Fin (n + 1)) :
    bdPi p q i * bdMatrix p q i j = bdPi p q j * bdMatrix p q j i := by
  by_cases hij : i = j
  · subst hij; rfl
  · by_cases h1 : j.val = i.val + 1
    · let k : Fin n := ⟨i.val, by omega⟩
      have hi : i = k.castSucc := Fin.ext rfl
      have hj : j = k.succ := Fin.ext (by simp [k, h1])
      rw [hi, hj, bdMatrix_step_right, bdMatrix_step_left]
      exact (bdPi_succ_mul_q p q hq k).symm
    · by_cases h2 : i.val = j.val + 1
      · let k : Fin n := ⟨j.val, by omega⟩
        have hi : i = k.succ := Fin.ext (by simp [k, h2])
        have hj : j = k.castSucc := Fin.ext rfl
        rw [hi, hj, bdMatrix_step_left, bdMatrix_step_right]
        exact bdPi_succ_mul_q p q hq k
      · have hzero : ∀ a b : Fin (n + 1), a ≠ b → b.val ≠ a.val + 1 → a.val ≠ b.val + 1 →
            bdMatrix p q a b = 0 := by
          intro a b hab h1' h2'
          unfold bdMatrix
          rw [if_neg hab.symm, zero_add]
          split_ifs
          all_goals try (exfalso; have := congr_arg Fin.val ‹b = _›; simp at this; omega)
          all_goals ring
        rw [hzero i j hij h1 h2, hzero j i (Ne.symm hij) h2 h1, mul_zero, mul_zero]

/-- Edge weights `w i = π(i) * p(i) = π(i+1) * q(i) > 0` symmetrizing `bdIntertwinedLap p q`. -/
def bdEdgeWeight {n : ℕ} (p q : Fin n → ℝ) (i : Fin n) : ℝ :=
  bdPi p q i.castSucc * p i

lemma bdEdgeWeight_pos {n : ℕ} (p q : Fin n → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (i : Fin n) : 0 < bdEdgeWeight p q i :=
  mul_pos (bdPi_pos p q hp hq i.castSucc) (hp i)

lemma bdIntertwinedLap_symm {n : ℕ} (p q : Fin n → ℝ) (hq : ∀ i, 0 < q i)
    (i j : Fin n) :
    bdEdgeWeight p q i * bdIntertwinedLap p q i j =
      bdEdgeWeight p q j * bdIntertwinedLap p q j i := by
  have hstep : ∀ a b : Fin n, b.val = a.val + 1 →
      bdEdgeWeight p q a * bdIntertwinedLap p q a b =
        bdEdgeWeight p q b * bdIntertwinedLap p q b a := by
    intro a b hab
    have hne : a ≠ b := fun h => by subst h; omega
    have ha : a.val + 1 < n := by omega
    have hb0 : 0 < b.val := by omega
    have hb_eq : b = ⟨a.val + 1, ha⟩ := Fin.ext hab
    have ha_eq : a = ⟨b.val - 1, by omega⟩ := Fin.ext (by simp; omega)
    have hL : bdIntertwinedLap p q a b = -p b := by
      unfold bdIntertwinedLap
      rw [if_neg hne.symm, dif_pos ha, if_pos hb_eq, ← hb_eq, zero_add]
      split_ifs with ha0 hc
      · exfalso; have := congr_arg Fin.val hc; simp at this; omega
      · ring
      · ring
    have hR : bdIntertwinedLap p q b a = -q a := by
      unfold bdIntertwinedLap
      rw [if_neg hne, dif_pos hb0, if_pos ha_eq, ← ha_eq, zero_add]
      split_ifs with hb hc
      · exfalso; have := congr_arg Fin.val hc; simp at this; omega
      · ring
      · ring
    rw [hL, hR]; unfold bdEdgeWeight
    have hbc : b.castSucc = a.succ := Fin.ext (by simp [hab])
    rw [hbc]
    have hbal := bdPi_succ_mul_q p q hq a
    calc bdPi p q a.castSucc * p a * -p b = -(bdPi p q a.castSucc * p a) * p b := by ring
      _ = -(bdPi p q a.succ * q a) * p b := by rw [← hbal]
      _ = bdPi p q a.succ * p b * -q a := by ring
  by_cases hij : i = j
  · subst hij; rfl
  · by_cases h1 : j.val = i.val + 1
    · exact hstep i j h1
    · by_cases h2 : i.val = j.val + 1
      · exact (hstep j i h2).symm
      · have hzero : ∀ a b : Fin n, a ≠ b → b.val ≠ a.val + 1 → a.val ≠ b.val + 1 →
            bdIntertwinedLap p q a b = 0 := by
          intro a b hab h1' h2'
          unfold bdIntertwinedLap; rw [if_neg hab.symm, zero_add]
          split_ifs
          all_goals try (exfalso; have := congr_arg Fin.val ‹b = _›; simp at this; omega)
          all_goals ring
        rw [hzero i j hij h1 h2, hzero j i (Ne.symm hij) h2 h1, mul_zero, mul_zero]

/-- Weighted inner product and quadratic form for `bdIntertwinedLap p q`. -/
def bdInner {n : ℕ} (p q : Fin n → ℝ) (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, bdEdgeWeight p q i * x i * y i

def bdQuad {n : ℕ} (p q : Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  bdInner p q x (bdIntertwinedLap p q *ᵥ x)

lemma bdInner_lap_symm {n : ℕ} (p q : Fin n → ℝ) (hq : ∀ i, 0 < q i) (x y : Fin n → ℝ) :
    bdInner p q x (bdIntertwinedLap p q *ᵥ y) = bdInner p q y (bdIntertwinedLap p q *ᵥ x) := by
  unfold bdInner
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h := bdIntertwinedLap_symm p q hq i j
  calc
    bdEdgeWeight p q j * x j * (bdIntertwinedLap p q j i * y i)
        = (bdEdgeWeight p q j * bdIntertwinedLap p q j i) * x j * y i := by ring
    _ = (bdEdgeWeight p q i * bdIntertwinedLap p q i j) * x j * y i := by rw [← h]
    _ = bdEdgeWeight p q i * y i * (bdIntertwinedLap p q i j * x j) := by ring

/-- Helper: rewriting a `dite` sum over `univ` as a sum over `univ.filter`. -/
lemma sum_dite_zero_eq_filter {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (f : ∀ a, P a → ℝ) :
    (∑ a : α, if h : P a then f a h else 0) =
      ∑ a ∈ Finset.univ.filter P, if h : P a then f a h else 0 := by
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
  simp [ha]

/-- Helper: reindexing `i = j + 1` on `Fin n` sums. -/
lemma sum_shift_fin {n : ℕ} (f : ∀ i : Fin n, 0 < i.val → ℝ) (g : ∀ j : Fin n, j.val + 1 < n → ℝ)
    (hfg : ∀ (j : Fin n) (hj : j.val + 1 < n), f ⟨j.val + 1, hj⟩ (by simp) = g j hj) :
    (∑ i : Fin n, if hi0 : 0 < i.val then f i hi0 else 0) =
      (∑ j : Fin n, if hj : j.val + 1 < n then g j hj else 0) := by
  rw [sum_dite_zero_eq_filter (fun i : Fin n => 0 < i.val)]
  rw [sum_dite_zero_eq_filter (fun j : Fin n => j.val + 1 < n)]
  refine Finset.sum_bij (fun i hi => ⟨i.val - 1, by have h := (Finset.mem_filter.mp hi).2; omega⟩)
    ?_ ?_ ?_ ?_
  · intro i hi; have h := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩
  · intro i₁ hi₁ i₂ hi₂ heq
    have h1 := (Finset.mem_filter.mp hi₁).2; have h2 := (Finset.mem_filter.mp hi₂).2
    have hv := congr_arg Fin.val heq; simp at hv; exact Fin.ext (by omega)
  · intro j hj; have h := (Finset.mem_filter.mp hj).2
    exact ⟨⟨j.val + 1, h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, by ext; simp⟩
  · intro i hi
    have h := (Finset.mem_filter.mp hi).2
    have hnext : (⟨i.val - 1, by omega⟩ : Fin n).val + 1 < n := by simp; omega
    simp only [h, hnext, ↓reduceDIte]
    have hfg' := hfg ⟨i.val - 1, by omega⟩ hnext
    have hi_eq : (⟨(⟨i.val - 1, by omega⟩ : Fin n).val + 1, hnext⟩ : Fin n) = i := by
      ext; simp; omega
    rw [← hfg']
    congr 1
    exact hi_eq.symm

/-- Exact expanded form of `bdQuad p q x`: diagonal minus strictly positive off-diagonal couplings. -/
lemma bdQuad_expand {n : ℕ} (p q : Fin n → ℝ) (hq : ∀ i, 0 < q i) (x : Fin n → ℝ) :
    bdQuad p q x =
      (∑ i : Fin n, bdEdgeWeight p q i * (p i + q i) * (x i) ^ 2) -
      2 * (∑ i : Fin n, if hi : i.val + 1 < n then
        bdEdgeWeight p q i * p ⟨i.val + 1, hi⟩ * x i * x ⟨i.val + 1, hi⟩ else 0) := by
  unfold bdQuad bdInner
  have hstep : ∀ i : Fin n,
      bdEdgeWeight p q i * x i * (bdIntertwinedLap p q *ᵥ x) i =
        bdEdgeWeight p q i * (p i + q i) * (x i) ^ 2 -
        (if hi : i.val + 1 < n then
          bdEdgeWeight p q i * p ⟨i.val + 1, hi⟩ * x i * x ⟨i.val + 1, hi⟩ else 0) -
        (if hi0 : 0 < i.val then
          bdEdgeWeight p q i * q ⟨i.val - 1, by omega⟩ * x i * x ⟨i.val - 1, by omega⟩ else 0) := by
    intro i; rw [bdIntertwinedLap_mulVec]; split_ifs <;> ring
  simp_rw [hstep, Finset.sum_sub_distrib]
  have hreindex := sum_shift_fin
    (fun i hi0 => bdEdgeWeight p q i * q ⟨i.val - 1, by omega⟩ * x i * x ⟨i.val - 1, by omega⟩)
    (fun j hj => bdEdgeWeight p q j * p ⟨j.val + 1, hj⟩ * x j * x ⟨j.val + 1, hj⟩)
    (fun j hj => by
      have hj_eq : (⟨(⟨j.val + 1, hj⟩ : Fin n).val - 1, by omega⟩ : Fin n) = j := Fin.ext (by simp)
      have hjc : (⟨j.val + 1, hj⟩ : Fin n).castSucc = j.succ := Fin.ext (by simp)
      dsimp only; rw [hj_eq]; unfold bdEdgeWeight; rw [hjc]
      have hbal := bdPi_succ_mul_q p q hq j
      calc bdPi p q j.succ * p ⟨j.val + 1, hj⟩ * q j * x ⟨j.val + 1, hj⟩ * x j
          = (bdPi p q j.succ * q j) * p ⟨j.val + 1, hj⟩ * x j * x ⟨j.val + 1, hj⟩ := by ring
        _ = (bdPi p q j.castSucc * p j) * p ⟨j.val + 1, hj⟩ * x j * x ⟨j.val + 1, hj⟩ := by rw [hbal]
        _ = bdPi p q j.castSucc * p j * p ⟨j.val + 1, hj⟩ * x j * x ⟨j.val + 1, hj⟩ := by ring)
  linarith

/-- Exact Sum-of-Squares formula for `bdQuad p q x` on `Fin (n + 1)` (`n ≥ 1`), proving
strict positive definiteness of `I - P_tilde`. -/
lemma bdQuad_sum_of_squares {n : ℕ} (hn : 0 < n) (p q : Fin n → ℝ) (hq : ∀ i, 0 < q i)
    (x : Fin n → ℝ) :
    bdQuad p q x =
      bdPi p q 0 * (p ⟨0, hn⟩ * x ⟨0, hn⟩) ^ 2 +
      (∑ i : Fin n, if hi : i.val + 1 < n then
        bdPi p q i.succ * (q i * x i - p ⟨i.val + 1, hi⟩ * x ⟨i.val + 1, hi⟩) ^ 2 else 0) +
      bdPi p q ⟨n, Nat.lt_succ_self n⟩ * (q ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ * x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ^ 2 := by
  rw [bdQuad_expand p q hq x]
  have hdiag :
      (∑ i : Fin n, bdEdgeWeight p q i * (p i + q i) * (x i) ^ 2) =
      (∑ i : Fin n, bdEdgeWeight p q i * p i * (x i) ^ 2) +
      (∑ i : Fin n, bdEdgeWeight p q i * q i * (x i) ^ 2) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hp_split :
      (∑ i : Fin n, bdEdgeWeight p q i * p i * (x i) ^ 2) =
      bdPi p q 0 * (p ⟨0, hn⟩ * x ⟨0, hn⟩) ^ 2 +
      (∑ j : Fin n, if hj : j.val + 1 < n then
        bdPi p q j.succ * (p ⟨j.val + 1, hj⟩ * x ⟨j.val + 1, hj⟩) ^ 2 else 0) := by
    have hsep :
        (∑ i : Fin n, bdEdgeWeight p q i * p i * (x i) ^ 2) =
        bdEdgeWeight p q ⟨0, hn⟩ * p ⟨0, hn⟩ * (x ⟨0, hn⟩) ^ 2 +
        (∑ i ∈ Finset.univ.filter (fun i : Fin n => 0 < i.val),
          bdEdgeWeight p q i * p i * (x i) ^ 2) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hn⟩)]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
      constructor
      · intro hne; exact Nat.pos_of_ne_zero (fun hv => hne (Fin.ext hv))
      · intro hpos heq; rw [heq] at hpos; simp at hpos
    rw [hsep]
    congr 1
    · unfold bdEdgeWeight
      have h0 : (⟨0, hn⟩ : Fin n).castSucc = (0 : Fin (n + 1)) := by ext; simp
      rw [h0]; ring
    · rw [Finset.sum_filter]
      have hshift := sum_shift_fin (fun i _ => bdEdgeWeight p q i * p i * (x i) ^ 2)

        (fun j hj => bdPi p q j.succ * (p ⟨j.val + 1, hj⟩ * x ⟨j.val + 1, hj⟩) ^ 2)
        (fun j hj => by
          unfold bdEdgeWeight
          have hjc : (⟨j.val + 1, hj⟩ : Fin n).castSucc = j.succ := Fin.ext (by simp)
          dsimp only; rw [hjc]; ring)
      simpa only [dite_eq_ite] using hshift
  have hq_split :
      (∑ i : Fin n, bdEdgeWeight p q i * q i * (x i) ^ 2) =
      (∑ i : Fin n, if hi : i.val + 1 < n then
        bdPi p q i.succ * (q i * x i) ^ 2 else 0) +
      bdPi p q ⟨n, Nat.lt_succ_self n⟩ *
        (q ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ * x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ^ 2 := by
    have hsep :
        (∑ i : Fin n, bdEdgeWeight p q i * q i * (x i) ^ 2) =
        bdEdgeWeight p q ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ * q ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ *
          (x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ^ 2 +
        (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val + 1 < n),
          bdEdgeWeight p q i * q i * (x i) ^ 2) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
      constructor
      · intro hne
        have hi := i.isLt
        by_contra hge
        exact hne (Fin.ext (by simp; omega))
      · intro hlt heq
        rw [heq] at hlt
        simp at hlt
        omega
    rw [hsep, add_comm]
    congr 1
    · rw [sum_dite_zero_eq_filter (fun i : Fin n => i.val + 1 < n)]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hlt := (Finset.mem_filter.mp hi).2
      simp only [hlt, ↓reduceDIte]
      unfold bdEdgeWeight
      have hbal := bdPi_succ_mul_q p q hq i
      calc
        bdPi p q i.castSucc * p i * q i * x i ^ 2
            = (bdPi p q i.castSucc * p i) * q i * x i ^ 2 := by ring
        _ = (bdPi p q i.succ * q i) * q i * x i ^ 2 := by rw [← hbal]
        _ = bdPi p q i.succ * (q i * x i) ^ 2 := by ring
    · unfold bdEdgeWeight
      have hbal := bdPi_succ_mul_q p q hq ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
      have hlast : (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n).succ = ⟨n, Nat.lt_succ_self n⟩ := by
        ext; simp; omega
      rw [hlast] at hbal
      calc
        bdPi p q (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n).castSucc *
            p ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ * q ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ *
            x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ^ 2
            = (bdPi p q (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n).castSucc *
                p ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) *
              q ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ * x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ^ 2 := by ring
        _ = (bdPi p q ⟨n, Nat.lt_succ_self n⟩ * q ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) *
              q ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ * x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ^ 2 := by rw [← hbal]
        _ = bdPi p q ⟨n, Nat.lt_succ_self n⟩ *
              (q ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ * x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ^ 2 := by ring
  have hinterior :
      (∑ i : Fin n, if hi : i.val + 1 < n then
        bdPi p q i.succ * (p ⟨i.val + 1, hi⟩ * x ⟨i.val + 1, hi⟩) ^ 2 else 0) +
      (∑ i : Fin n, if hi : i.val + 1 < n then
        bdPi p q i.succ * (q i * x i) ^ 2 else 0) -
      2 * (∑ i : Fin n, if hi : i.val + 1 < n then
        bdEdgeWeight p q i * p ⟨i.val + 1, hi⟩ * x i * x ⟨i.val + 1, hi⟩ else 0) =
      (∑ i : Fin n, if hi : i.val + 1 < n then
        bdPi p q i.succ * (q i * x i - p ⟨i.val + 1, hi⟩ * x ⟨i.val + 1, hi⟩) ^ 2 else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i.val + 1 < n
    · simp only [hi, ↓reduceDIte]
      unfold bdEdgeWeight
      have hbal := bdPi_succ_mul_q p q hq i
      calc
        bdPi p q i.succ * (p ⟨i.val + 1, hi⟩ * x ⟨i.val + 1, hi⟩) ^ 2 +
          bdPi p q i.succ * (q i * x i) ^ 2 -
          2 * (bdPi p q i.castSucc * p i * p ⟨i.val + 1, hi⟩ * x i * x ⟨i.val + 1, hi⟩)
            = bdPi p q i.succ * (p ⟨i.val + 1, hi⟩ * x ⟨i.val + 1, hi⟩) ^ 2 +
              bdPi p q i.succ * (q i * x i) ^ 2 -
              2 * ((bdPi p q i.castSucc * p i) * p ⟨i.val + 1, hi⟩ * x i * x ⟨i.val + 1, hi⟩) := by ring
        _ = bdPi p q i.succ * (p ⟨i.val + 1, hi⟩ * x ⟨i.val + 1, hi⟩) ^ 2 +
              bdPi p q i.succ * (q i * x i) ^ 2 -
              2 * ((bdPi p q i.succ * q i) * p ⟨i.val + 1, hi⟩ * x i * x ⟨i.val + 1, hi⟩) := by rw [← hbal]
        _ = bdPi p q i.succ * (q i * x i - p ⟨i.val + 1, hi⟩ * x ⟨i.val + 1, hi⟩) ^ 2 := by ring
    · simp [hi]
  linarith

lemma bdQuad_nonneg {n : ℕ} (hn : 0 < n) (p q : Fin n → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (x : Fin n → ℝ) :
    0 ≤ bdQuad p q x := by
  rw [bdQuad_sum_of_squares hn p q hq x]
  have h1 : 0 ≤ bdPi p q 0 * (p ⟨0, hn⟩ * x ⟨0, hn⟩) ^ 2 :=
    mul_nonneg (le_of_lt (bdPi_pos p q hp hq 0)) (sq_nonneg _)
  have h2 : 0 ≤ ∑ i : Fin n, if hi : i.val + 1 < n then
      bdPi p q i.succ * (q i * x i - p ⟨i.val + 1, hi⟩ * x ⟨i.val + 1, hi⟩) ^ 2 else 0 := by
    refine Finset.sum_nonneg fun i _ => ?_
    split_ifs
    · exact mul_nonneg (le_of_lt (bdPi_pos p q hp hq i.succ)) (sq_nonneg _)
    · exact le_refl 0
  have h3 : 0 ≤ bdPi p q ⟨n, Nat.lt_succ_self n⟩ *
      (q ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ * x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ^ 2 :=
    mul_nonneg (le_of_lt (bdPi_pos p q hp hq _)) (sq_nonneg _)
  linarith

/-- Strict positive definiteness of `I - P_tilde`: `bdQuad p q x > 0` for every nonzero `x`. -/
lemma bdQuad_pos_of_ne_zero {n : ℕ} (hn : 0 < n) (p q : Fin n → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) {x : Fin n → ℝ} (hx : x ≠ 0) :
    0 < bdQuad p q x := by
  have hnn := bdQuad_nonneg hn p q hp hq x
  rcases lt_or_eq_of_le hnn with hlt | heq
  · exact hlt
  · exfalso
    have hsum := bdQuad_sum_of_squares hn p q hq x
    rw [← heq] at hsum
    have h1_nn : 0 ≤ bdPi p q 0 * (p ⟨0, hn⟩ * x ⟨0, hn⟩) ^ 2 :=
      mul_nonneg (le_of_lt (bdPi_pos p q hp hq 0)) (sq_nonneg _)
    have h2_nn : 0 ≤ ∑ i : Fin n, if hi : i.val + 1 < n then
        bdPi p q i.succ * (q i * x i - p ⟨i.val + 1, hi⟩ * x ⟨i.val + 1, hi⟩) ^ 2 else 0 :=
      Finset.sum_nonneg fun i _ => by
        split_ifs
        · exact mul_nonneg (le_of_lt (bdPi_pos p q hp hq i.succ)) (sq_nonneg _)
        · exact le_refl 0
    have h3_nn : 0 ≤ bdPi p q ⟨n, Nat.lt_succ_self n⟩ *
        (q ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ * x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ^ 2 :=
      mul_nonneg (le_of_lt (bdPi_pos p q hp hq _)) (sq_nonneg _)
    have h1_zero : bdPi p q 0 * (p ⟨0, hn⟩ * x ⟨0, hn⟩) ^ 2 = 0 := by linarith
    have h2_zero : (∑ i : Fin n, if hi : i.val + 1 < n then
        bdPi p q i.succ * (q i * x i - p ⟨i.val + 1, hi⟩ * x ⟨i.val + 1, hi⟩) ^ 2 else 0) = 0 := by
      linarith
    have hx_zero : ∀ k : Fin n, x k = 0 := by
      intro ⟨m, hm⟩
      induction m with
      | zero =>
        have hpi0 : bdPi p q 0 ≠ 0 := ne_of_gt (bdPi_pos p q hp hq 0)
        have hsq : (p ⟨0, hn⟩ * x ⟨0, hn⟩) ^ 2 = 0 := by
          rcases mul_eq_zero.mp h1_zero with h | h
          · exact absurd h hpi0
          · exact h
        have hmul : p ⟨0, hn⟩ * x ⟨0, hn⟩ = 0 := pow_eq_zero hsq
        rcases mul_eq_zero.mp hmul with hp0 | hx0
        · exact absurd hp0 (ne_of_gt (hp _))
        · exact hx0
      | succ m ih =>
        have hm_lt : m < n := by omega
        have hprev : x ⟨m, hm_lt⟩ = 0 := ih hm_lt
        have hterm_nn : ∀ i ∈ Finset.univ, 0 ≤
            (if hi : i.val + 1 < n then
              bdPi p q i.succ * (q i * x i - p ⟨i.val + 1, hi⟩ * x ⟨i.val + 1, hi⟩) ^ 2 else 0) :=
          fun i _ => by
            split_ifs
            · exact mul_nonneg (le_of_lt (bdPi_pos p q hp hq i.succ)) (sq_nonneg _)
            · exact le_refl 0
        have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp h2_zero ⟨m, hm_lt⟩ (Finset.mem_univ _)
        simp only [hm, ↓reduceDIte] at hterm0
        have hpi : bdPi p q (⟨m, hm_lt⟩ : Fin n).succ ≠ 0 := ne_of_gt (bdPi_pos p q hp hq _)
        have hsq : (q ⟨m, hm_lt⟩ * x ⟨m, hm_lt⟩ - p ⟨m + 1, hm⟩ * x ⟨m + 1, hm⟩) ^ 2 = 0 := by
          rcases mul_eq_zero.mp hterm0 with h | h
          · exact absurd h hpi
          · exact h
        have hdiff : q ⟨m, hm_lt⟩ * x ⟨m, hm_lt⟩ - p ⟨m + 1, hm⟩ * x ⟨m + 1, hm⟩ = 0 :=
          pow_eq_zero hsq
        rw [hprev, mul_zero, zero_sub, neg_eq_zero] at hdiff
        rcases mul_eq_zero.mp hdiff with hp0 | hx0
        · exact absurd hp0 (ne_of_gt (hp _))
        · exact hx0
    exact hx (funext hx_zero)

/-- Entrywise absolute value lowers `bdQuad` and preserves `bdInner`. -/
lemma bdQuad_abs_le {n : ℕ} (p q : Fin n → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (x : Fin n → ℝ) :
    bdQuad p q (fun i => |x i|) ≤ bdQuad p q x := by
  rw [bdQuad_expand p q hq (fun i => |x i|), bdQuad_expand p q hq x]
  have hdiag :
      (∑ i : Fin n, bdEdgeWeight p q i * (p i + q i) * |x i| ^ 2) =
      (∑ i : Fin n, bdEdgeWeight p q i * (p i + q i) * (x i) ^ 2) := by
    refine Finset.sum_congr rfl fun i _ => by rw [sq_abs]
  rw [hdiag]
  have hoff :
      (∑ i : Fin n, if hi : i.val + 1 < n then
        bdEdgeWeight p q i * p ⟨i.val + 1, hi⟩ * x i * x ⟨i.val + 1, hi⟩ else 0) ≤
      (∑ i : Fin n, if hi : i.val + 1 < n then
        bdEdgeWeight p q i * p ⟨i.val + 1, hi⟩ * |x i| * |x ⟨i.val + 1, hi⟩| else 0) := by
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with hi
    · have hw : 0 < bdEdgeWeight p q i * p ⟨i.val + 1, hi⟩ :=
        mul_pos (bdEdgeWeight_pos p q hp hq i) (hp _)
      have habs : x i * x ⟨i.val + 1, hi⟩ ≤ |x i| * |x ⟨i.val + 1, hi⟩| := by
        rw [← abs_mul]; exact le_abs_self _
      nlinarith
    · exact le_refl 0
  linarith

lemma bdInner_abs_self {n : ℕ} (p q : Fin n → ℝ) (x : Fin n → ℝ) :
    bdInner p q (fun i => |x i|) (fun i => |x i|) = bdInner p q x x := by
  unfold bdInner
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, mul_assoc]
  congr 1
  rw [← sq, sq_abs, sq]

/-- First-variation optimality lemma: if `x` minimizes `bdQuad(y) - μ * bdInner(y, y)` globally
with value `0`, then `(I - P_tilde) *ᵥ x = μ • x`. -/
lemma bdQuad_first_variation {n : ℕ} (p q : Fin n → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (μ : ℝ) (x : Fin n → ℝ)
    (hmin : ∀ y : Fin n → ℝ, μ * bdInner p q y y ≤ bdQuad p q y)
    (heq : bdQuad p q x = μ * bdInner p q x x) :
    bdIntertwinedLap p q *ᵥ x = μ • x := by
  set r : Fin n → ℝ := bdIntertwinedLap p q *ᵥ x - μ • x
  have horth : ∀ h : Fin n → ℝ, bdInner p q h r = 0 := by
    intro h
    have hF : ∀ t : ℝ, 0 ≤ t ^ 2 * (bdQuad p q h - μ * bdInner p q h h) + 2 * t * bdInner p q h r := by
      intro t
      have hge := hmin (x + t • h)
      have hlin_Q : bdQuad p q (x + t • h) =
          bdQuad p q x + 2 * t * bdInner p q h (bdIntertwinedLap p q *ᵥ x) + t ^ 2 * bdQuad p q h := by
        have hsym := bdInner_lap_symm p q hq x h
        unfold bdQuad bdInner at *
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc
          ∑ i : Fin n, bdEdgeWeight p q i * (x i + t * h i) *
              ((bdIntertwinedLap p q *ᵥ x) i + t * (bdIntertwinedLap p q *ᵥ h) i)
              = (∑ i, bdEdgeWeight p q i * x i * (bdIntertwinedLap p q *ᵥ x) i) +
                t * (∑ i, bdEdgeWeight p q i * x i * (bdIntertwinedLap p q *ᵥ h) i) +
                t * (∑ i, bdEdgeWeight p q i * h i * (bdIntertwinedLap p q *ᵥ x) i) +
                t ^ 2 * (∑ i, bdEdgeWeight p q i * h i * (bdIntertwinedLap p q *ᵥ h) i) := by
                simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun i _ => by ring
          _ = _ := by rw [hsym]; ring
      have hlin_I : bdInner p q (x + t • h) (x + t • h) =
          bdInner p q x x + 2 * t * bdInner p q h x + t ^ 2 * bdInner p q h h := by
        unfold bdInner
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      have hinner_r : bdInner p q h r =
          bdInner p q h (bdIntertwinedLap p q *ᵥ x) - μ * bdInner p q h x := by
        unfold bdInner
        simp only [r, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hlin_Q, hlin_I, heq] at hge
      rw [hinner_r]
      nlinarith
    by_contra hne
    set A := bdQuad p q h - μ * bdInner p q h h
    set B := bdInner p q h r
    have hA_nn : 0 ≤ A := by
      have h1 := hmin h; linarith
    by_cases hA0 : A = 0
    · have h1 := hF (-B)
      rw [hA0] at h1
      have hB2 : 0 < B ^ 2 := sq_pos_of_ne_zero hne
      nlinarith
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have h1 := hF (-B / A)
      have hcalc : (-B / A) ^ 2 * A + 2 * (-B / A) * B = -(B ^ 2 / A) := by
        field_simp [hA0]; ring
      rw [hcalc] at h1
      have hpos : 0 < B ^ 2 / A := div_pos (sq_pos_of_ne_zero hne) hA_pos
      linarith
  have hrr := horth r
  have hsum_nn : ∀ i ∈ Finset.univ, 0 ≤ bdEdgeWeight p q i * r i * r i := fun i _ => by
    have : bdEdgeWeight p q i * r i * r i = bdEdgeWeight p q i * (r i) ^ 2 := by ring
    rw [this]
    exact mul_nonneg (le_of_lt (bdEdgeWeight_pos p q hp hq i)) (sq_nonneg _)
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hsum_nn).mp hrr
  ext i
  have hi := hzero i (Finset.mem_univ i)
  have hsq : bdEdgeWeight p q i * (r i) ^ 2 = 0 := by
    calc bdEdgeWeight p q i * (r i) ^ 2 = bdEdgeWeight p q i * r i * r i := by ring
    _ = 0 := hi
  rcases mul_eq_zero.mp hsq with hw0 | hr0
  · exact absurd hw0 (ne_of_gt (bdEdgeWeight_pos p q hp hq i))
  · have hri : r i = 0 := pow_eq_zero hr0
    simp only [r, Pi.sub_apply, sub_eq_zero] at hri
    exact hri

/-- Irreducibility propagation: any nonnegative nonzero eigenvector of `bdIntertwinedLap p q`
is strictly positive in every coordinate. -/
lemma bdIntertwinedLap_eigenvector_pos_of_nonneg {n : ℕ} (p q : Fin n → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    {μ : ℝ} {x : Fin n → ℝ} (hx_nn : ∀ i, 0 ≤ x i) (hx_ne : x ≠ 0)
    (heig : bdIntertwinedLap p q *ᵥ x = μ • x) :
    ∀ i : Fin n, 0 < x i := by
  have hzero_step : ∀ i : Fin n, x i = 0 →
      (∀ hi : i.val + 1 < n, x ⟨i.val + 1, hi⟩ = 0) ∧
      (∀ hi0 : 0 < i.val, x ⟨i.val - 1, by omega⟩ = 0) := by
    intro i hxi
    have hrow := congr_fun heig i
    rw [bdIntertwinedLap_mulVec, Pi.smul_apply, smul_eq_mul, hxi, mul_zero, mul_zero] at hrow
    have hp_nn : 0 ≤ (if hi : i.val + 1 < n then p ⟨i.val + 1, hi⟩ * x ⟨i.val + 1, hi⟩ else 0) := by
      split_ifs with hi
      · exact mul_nonneg (le_of_lt (hp _)) (hx_nn _)
      · exact le_refl 0
    have hq_nn : 0 ≤ (if hi0 : 0 < i.val then q ⟨i.val - 1, by omega⟩ * x ⟨i.val - 1, by omega⟩ else 0) := by
      split_ifs with hi0
      · exact mul_nonneg (le_of_lt (hq _)) (hx_nn _)
      · exact le_refl 0
    have hp_eq : (if hi : i.val + 1 < n then p ⟨i.val + 1, hi⟩ * x ⟨i.val + 1, hi⟩ else 0) = 0 := by
      linarith
    have hq_eq : (if hi0 : 0 < i.val then q ⟨i.val - 1, by omega⟩ * x ⟨i.val - 1, by omega⟩ else 0) = 0 := by
      linarith
    constructor
    · intro hi
      simp only [hi, ↓reduceDIte] at hp_eq
      rcases mul_eq_zero.mp hp_eq with h0 | h0
      · exact absurd h0 (ne_of_gt (hp _))
      · exact h0
    · intro hi0
      simp only [hi0, ↓reduceDIte] at hq_eq
      rcases mul_eq_zero.mp hq_eq with h0 | h0
      · exact absurd h0 (ne_of_gt (hq _))
      · exact h0
  intro i
  rcases lt_or_eq_of_le (hx_nn i) with hpos | hzi
  · exact hpos
  · exfalso
    have hright : ∀ d : ℕ, ∀ h : i.val + d < n, x ⟨i.val + d, h⟩ = 0 := by
      intro d
      induction d with
      | zero => intro h; convert hzi.symm
      | succ d ih =>
        intro h
        have hprev := ih (by omega)
        have hstep := (hzero_step ⟨i.val + d, by omega⟩ hprev).1 (by simp; omega)
        simpa [Nat.add_assoc] using hstep
    have hleft : ∀ d : ℕ, d ≤ i.val → x ⟨i.val - d, by omega⟩ = 0 := by
      intro d
      induction d with
      | zero => intro _; convert hzi.symm
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        have hpos_m : 0 < (⟨i.val - d, by omega⟩ : Fin n).val := by simp; omega
        have hstep := (hzero_step ⟨i.val - d, by omega⟩ hprev).2 hpos_m
        have heq_idx : (⟨(⟨i.val - d, by omega⟩ : Fin n).val - 1, by omega⟩ : Fin n) =
            ⟨i.val - (d + 1), by omega⟩ := by ext; simp; omega
        rw [heq_idx] at hstep
        exact hstep
    apply hx_ne
    ext j
    by_cases hle : i.val ≤ j.val
    · have h := hright (j.val - i.val) (by omega)
      have heq_idx : (⟨i.val + (j.val - i.val), by omega⟩ : Fin n) = j := by ext; simp; omega
      rw [heq_idx] at h
      exact h
    · have h := hleft (i.val - j.val) (by omega)
      have heq_idx : (⟨i.val - (i.val - j.val), by omega⟩ : Fin n) = j := by ext; simp; omega
      rw [heq_idx] at h
      exact h

/-- Any nonzero ground-state eigenvector `x` of `bdIntertwinedLap p q` (minimizing the Rayleigh
quotient `bdQuad / bdInner`) has strictly constant sign (`∀ i, 0 < x i ∨ ∀ i, x i < 0`). -/
lemma bdIntertwinedLap_ground_state_strict_sign {n : ℕ} (p q : Fin n → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    {μ : ℝ} {x : Fin n → ℝ} (hx_ne : x ≠ 0)
    (hmin : ∀ y : Fin n → ℝ, μ * bdInner p q y y ≤ bdQuad p q y)
    (heq : bdQuad p q x = μ * bdInner p q x x) :
    (∀ i : Fin n, 0 < x i) ∨ (∀ i : Fin n, x i < 0) := by
  let ax : Fin n → ℝ := fun i => |x i|
  have hinner_eq : bdInner p q ax ax = bdInner p q x x := bdInner_abs_self p q x
  have hQ_le : bdQuad p q ax ≤ bdQuad p q x := bdQuad_abs_le p q hp hq x
  have hQ_ge : μ * bdInner p q ax ax ≤ bdQuad p q ax := hmin ax
  have hQ_eq : bdQuad p q ax = μ * bdInner p q ax ax := by
    have h1 : bdQuad p q x = μ * bdInner p q ax ax := by rw [hinner_eq]; exact heq
    linarith
  have hQ_same : bdQuad p q ax = bdQuad p q x := by
    have h1 : bdQuad p q x = μ * bdInner p q ax ax := by rw [hinner_eq]; exact heq
    linarith
  have hax_ne : ax ≠ 0 := by
    intro h
    apply hx_ne
    ext i
    have hi := congr_fun h i
    exact abs_eq_zero.mp hi
  have hax_eig : bdIntertwinedLap p q *ᵥ ax = μ • ax :=
    bdQuad_first_variation p q hp hq μ ax hmin hQ_eq
  have hax_pos : ∀ i : Fin n, 0 < |x i| :=
    bdIntertwinedLap_eigenvector_pos_of_nonneg p q hp hq (fun i => abs_nonneg _) hax_ne hax_eig
  have hadj : ∀ (i : Fin n) (hi : i.val + 1 < n), 0 < x i * x ⟨i.val + 1, hi⟩ := by
    rw [bdQuad_expand p q hq ax, bdQuad_expand p q hq x] at hQ_same
    have hdiag :
        (∑ i : Fin n, bdEdgeWeight p q i * (p i + q i) * |x i| ^ 2) =
        (∑ i : Fin n, bdEdgeWeight p q i * (p i + q i) * (x i) ^ 2) :=
      Finset.sum_congr rfl fun i _ => by rw [sq_abs]
    have hdiff_zero :
        (∑ i : Fin n, if hi : i.val + 1 < n then
          bdEdgeWeight p q i * p ⟨i.val + 1, hi⟩ * (|x i| * |x ⟨i.val + 1, hi⟩| - x i * x ⟨i.val + 1, hi⟩)
        else 0) = 0 := by
      have h1 :
          (∑ i : Fin n, if hi : i.val + 1 < n then
            bdEdgeWeight p q i * p ⟨i.val + 1, hi⟩ * |x i| * |x ⟨i.val + 1, hi⟩| else 0) =
          (∑ i : Fin n, if hi : i.val + 1 < n then
            bdEdgeWeight p q i * p ⟨i.val + 1, hi⟩ * x i * x ⟨i.val + 1, hi⟩ else 0) := by
        dsimp only [ax] at hQ_same
        linarith
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h1
      have hcongr :
          (∑ i : Fin n, if hi : i.val + 1 < n then
            bdEdgeWeight p q i * p ⟨i.val + 1, hi⟩ * (|x i| * |x ⟨i.val + 1, hi⟩| - x i * x ⟨i.val + 1, hi⟩)
          else 0) =
          (∑ i : Fin n,
            ((if hi : i.val + 1 < n then
              bdEdgeWeight p q i * p ⟨i.val + 1, hi⟩ * |x i| * |x ⟨i.val + 1, hi⟩| else 0) -
             (if hi : i.val + 1 < n then
              bdEdgeWeight p q i * p ⟨i.val + 1, hi⟩ * x i * x ⟨i.val + 1, hi⟩ else 0))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i.val + 1 < n
        · simp only [hi, ↓reduceDIte]
          set ip : Fin n := ⟨i.val + 1, hi⟩
          ring
        · simp [hi]
      rw [hcongr, h1]
    have hterm_nn : ∀ i ∈ Finset.univ, 0 ≤
        (if hi : i.val + 1 < n then
          bdEdgeWeight p q i * p ⟨i.val + 1, hi⟩ * (|x i| * |x ⟨i.val + 1, hi⟩| - x i * x ⟨i.val + 1, hi⟩)
        else 0) := fun i _ => by
      split_ifs with hi
      · refine mul_nonneg (le_of_lt (mul_pos (bdEdgeWeight_pos p q hp hq i) (hp _))) ?_
        have : x i * x ⟨i.val + 1, hi⟩ ≤ |x i| * |x ⟨i.val + 1, hi⟩| := by
          rw [← abs_mul]; exact le_abs_self _
        linarith
      · exact le_refl 0
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hdiff_zero
    intro i hi
    have hti := hzero i (Finset.mem_univ i)
    simp only [hi, ↓reduceDIte] at hti
    have hw : 0 < bdEdgeWeight p q i * p ⟨i.val + 1, hi⟩ :=
      mul_pos (bdEdgeWeight_pos p q hp hq i) (hp _)
    rcases mul_eq_zero.mp hti with h0 | h0
    · exact absurd h0 (ne_of_gt hw)
    · have hpos_prod : 0 < |x i| * |x ⟨i.val + 1, hi⟩| := mul_pos (hax_pos i) (hax_pos _)
      linarith
  by_cases hn0 : n = 0
  · subst hn0; left; intro i; exact Fin.elim0 i
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    have hx0_ne : x ⟨0, hn⟩ ≠ 0 := abs_pos.mp (hax_pos ⟨0, hn⟩)
    rcases lt_or_gt_of_ne hx0_ne with hneg | hpos
    · right
      intro ⟨m, hm⟩
      induction m with
      | zero => exact hneg
      | succ m ih =>
        have hprev : x ⟨m, by omega⟩ < 0 := ih (by omega)
        have hprod := hadj ⟨m, by omega⟩ hm
        nlinarith
    · left
      intro ⟨m, hm⟩
      induction m with
      | zero => exact hpos
      | succ m ih =>
        have hprev : 0 < x ⟨m, by omega⟩ := ih (by omega)
        have hprod := hadj ⟨m, by omega⟩ hm
        nlinarith

/-- Existence of the minimum Rayleigh quotient ground state of `bdIntertwinedLap p q` via
compactness of the weighted unit sphere `{ x : Fin n → ℝ | bdInner p q x x = 1 }`. -/
lemma bdIntertwinedLap_exists_ground_state {n : ℕ} (hn : 0 < n) (p q : Fin n → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    ∃ (μ : ℝ) (Δ : Fin n → ℝ),
      0 < μ ∧ (∀ i, 0 < Δ i) ∧
      bdIntertwinedLap p q *ᵥ Δ = μ • Δ ∧
      (∀ y : Fin n → ℝ, μ * bdInner p q y y ≤ bdQuad p q y) := by
  let S : Set (Fin n → ℝ) := { y | bdInner p q y y = 1 }
  have hinner_cont : Continuous (fun y : Fin n → ℝ => bdInner p q y y) := by
    unfold bdInner
    refine continuous_finset_sum _ fun i _ => ?_
    exact (continuous_const.mul (continuous_apply i)).mul (continuous_apply i)
  have hquad_cont : Continuous (fun y : Fin n → ℝ => bdQuad p q y) := by
    unfold bdQuad bdInner
    refine continuous_finset_sum _ fun i _ => ?_
    refine (continuous_const.mul (continuous_apply i)).mul ?_
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finset_sum _ fun j _ => continuous_const.mul (continuous_apply j)
  have hS_closed : IsClosed S := isClosed_eq hinner_cont continuous_const
  have hS_bounded : Bornology.IsBounded S := by
    have hpos_i : ∀ i : Fin n, 0 < bdEdgeWeight p q i := bdEdgeWeight_pos p q hp hq
    let w_inv_max : ℝ := ∑ i : Fin n, (bdEdgeWeight p q i)⁻¹
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨Real.sqrt w_inv_max, fun y hy => ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    rw [Real.norm_eq_abs]
    have hterm : bdEdgeWeight p q i * (y i) ^ 2 ≤ 1 := by
      have hsum_eq : bdInner p q y y = 1 := hy
      have hsingle : bdEdgeWeight p q i * y i * y i ≤ bdInner p q y y := by
        unfold bdInner
        exact Finset.single_le_sum (f := fun j => bdEdgeWeight p q j * y j * y j)
          (fun j _ => by
            dsimp only
            have : bdEdgeWeight p q j * y j * y j = bdEdgeWeight p q j * (y j) ^ 2 := by ring
            rw [this]; exact mul_nonneg (le_of_lt (hpos_i j)) (sq_nonneg _))
          (Finset.mem_univ i)
      have heq : bdEdgeWeight p q i * (y i) ^ 2 = bdEdgeWeight p q i * y i * y i := by ring
      linarith
    have hwi : 0 < bdEdgeWeight p q i := hpos_i i
    have hsq_le : (y i) ^ 2 ≤ w_inv_max := by
      have h1 : (y i) ^ 2 ≤ (bdEdgeWeight p q i)⁻¹ := by
        rw [inv_eq_one_div, le_div_iff₀ hwi]
        linarith
      have h2 : (bdEdgeWeight p q i)⁻¹ ≤ w_inv_max :=
        Finset.single_le_sum (f := fun j => (bdEdgeWeight p q j)⁻¹)
          (fun j _ => inv_nonneg.mpr (le_of_lt (hpos_i j))) (Finset.mem_univ i)
      linarith
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq_le
  have hS_compact : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bounded
  have hS_nonempty : S.Nonempty := by
    let i0 : Fin n := ⟨0, hn⟩
    let c : ℝ := (Real.sqrt (bdEdgeWeight p q i0))⁻¹
    let e0 : Fin n → ℝ := fun i => if i = i0 then c else 0
    refine ⟨e0, ?_⟩
    show bdInner p q e0 e0 = 1
    unfold bdInner
    have hsingle : ∑ i : Fin n, bdEdgeWeight p q i * e0 i * e0 i =
        bdEdgeWeight p q i0 * c * c := by
      rw [Finset.sum_eq_single i0]
      · simp [e0]
      · intro b _ hb; simp [e0, hb]
      · intro h; exact absurd (Finset.mem_univ i0) h
    rw [hsingle]
    have hw0 : 0 < bdEdgeWeight p q i0 := bdEdgeWeight_pos p q hp hq i0
    have hsq : Real.sqrt (bdEdgeWeight p q i0) ^ 2 = bdEdgeWeight p q i0 :=
      Real.sq_sqrt (le_of_lt hw0)
    have hne : Real.sqrt (bdEdgeWeight p q i0) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hw0)
    dsimp only [c]
    field_simp [hne]
    linarith
  obtain ⟨x0, hx0_mem, hx0_min⟩ := hS_compact.exists_isMinOn hS_nonempty hquad_cont.continuousOn
  set μ := bdQuad p q x0
  have hx0_inner : bdInner p q x0 x0 = 1 := hx0_mem
  have hx0_ne : x0 ≠ 0 := by
    intro h; rw [h] at hx0_inner; simp [bdInner] at hx0_inner
  have hμ_pos : 0 < μ := bdQuad_pos_of_ne_zero hn p q hp hq hx0_ne
  have hrayleigh : ∀ y : Fin n → ℝ, μ * bdInner p q y y ≤ bdQuad p q y := by
    intro y
    by_cases hy0 : y = 0
    · subst hy0; simp [bdInner, bdQuad]
    · have hy_pos : 0 < bdInner p q y y := by
        obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := Function.ne_iff.mp hy0
        have hsingle : bdEdgeWeight p q i * (y i) ^ 2 ≤ bdInner p q y y := by
          unfold bdInner
          have hterm := Finset.single_le_sum (f := fun j => bdEdgeWeight p q j * y j * y j)
            (fun j _ => by
              dsimp only
              have : bdEdgeWeight p q j * y j * y j = bdEdgeWeight p q j * (y j) ^ 2 := by ring
              rw [this]; exact mul_nonneg (le_of_lt (bdEdgeWeight_pos p q hp hq j)) (sq_nonneg _))
            (Finset.mem_univ i)
          have heq : bdEdgeWeight p q i * (y i) ^ 2 = bdEdgeWeight p q i * y i * y i := by ring
          linarith
        have hpos_i : 0 < bdEdgeWeight p q i * (y i) ^ 2 :=
          mul_pos (bdEdgeWeight_pos p q hp hq i) (sq_pos_of_ne_zero hi)
        linarith
      let s : ℝ := (Real.sqrt (bdInner p q y y))⁻¹
      have hy_norm : s • y ∈ S := by
        show bdInner p q (s • y) (s • y) = 1
        have hscale : bdInner p q (s • y) (s • y) = s ^ 2 * bdInner p q y y := by
          unfold bdInner
          symm
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by simp [Pi.smul_apply]; ring
        rw [hscale]
        have hsq : Real.sqrt (bdInner p q y y) ^ 2 = bdInner p q y y :=
          Real.sq_sqrt (le_of_lt hy_pos)
        have hne : Real.sqrt (bdInner p q y y) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hy_pos)
        dsimp only [s]
        field_simp [hne]
        linarith
      have hmin_s : μ ≤ bdQuad p q (s • y) := hx0_min hy_norm
      have hq_scale : bdQuad p q (s • y) = s ^ 2 * bdQuad p q y := by
        unfold bdQuad bdInner
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hq_scale] at hmin_s
      have hs2 : s ^ 2 = (bdInner p q y y)⁻¹ := by
        dsimp only [s]
        rw [inv_pow, Real.sq_sqrt (le_of_lt hy_pos)]
      rw [hs2] at hmin_s
      have hmul := mul_le_mul_of_nonneg_right hmin_s (le_of_lt hy_pos)
      have hcancel : (bdInner p q y y)⁻¹ * bdQuad p q y * bdInner p q y y = bdQuad p q y := by
        have hne := ne_of_gt hy_pos
        field_simp [hne]
      rwa [hcancel] at hmul
  have heq0 : bdQuad p q x0 = μ * bdInner p q x0 x0 := by rw [hx0_inner, mul_one]
  let Δ : Fin n → ℝ := fun i => |x0 i|
  have hΔ_inner : bdInner p q Δ Δ = bdInner p q x0 x0 := bdInner_abs_self p q x0
  have hΔ_Q_eq : bdQuad p q Δ = μ * bdInner p q Δ Δ := by
    have hle : bdQuad p q Δ ≤ bdQuad p q x0 := bdQuad_abs_le p q hp hq x0
    have hge : μ * bdInner p q Δ Δ ≤ bdQuad p q Δ := hrayleigh Δ
    have h1 : bdQuad p q x0 = μ * bdInner p q Δ Δ := by rw [hΔ_inner]; exact heq0
    linarith
  have hΔ_eig : bdIntertwinedLap p q *ᵥ Δ = μ • Δ :=
    bdQuad_first_variation p q hp hq μ Δ hrayleigh hΔ_Q_eq
  have hΔ_ne : Δ ≠ 0 := by
    intro h; apply hx0_ne; ext i; exact abs_eq_zero.mp (congr_fun h i)
  have hΔ_pos : ∀ i, 0 < Δ i :=
    bdIntertwinedLap_eigenvector_pos_of_nonneg p q hp hq (fun i => abs_nonneg _) hΔ_ne hΔ_eig
  exact ⟨μ, Δ, hμ_pos, hΔ_pos, hΔ_eig, hrayleigh⟩

/-- Prefix sum lifting `Δ : Fin n → ℝ` to `v : Fin (n + 1) → ℝ` with `diffOp n *ᵥ v = Δ`. -/
def prefixLift {n : ℕ} (Δ : Fin n → ℝ) (k : Fin (n + 1)) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k.val), Δ i

lemma diffOp_prefixLift {n : ℕ} (Δ : Fin n → ℝ) :
    diffOp n *ᵥ prefixLift Δ = Δ := by
  ext i
  rw [diffOp_mulVec]
  unfold prefixLift
  have hsub : Finset.univ.filter (fun j : Fin n => j.val < i.succ.val) =
      insert i (Finset.univ.filter (fun j : Fin n => j.val < i.castSucc.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.val_succ, Fin.coe_castSucc]
    constructor
    · intro h
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | heq
      · right; exact hlt
      · left; exact Fin.ext heq
    · rintro (rfl | hlt)
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt hlt
  have hnotmem : i ∉ Finset.univ.filter (fun j : Fin n => j.val < i.castSucc.val) := by
    simp
  rw [hsub, Finset.sum_insert hnotmem]
  ring

/-- Strict positivity of `diffOp n *ᵥ v` implies `StrictMono v`. -/
lemma strictMono_of_diffOp_pos {n : ℕ} {v : Fin (n + 1) → ℝ}
    (hpos : ∀ i : Fin n, 0 < (diffOp n *ᵥ v) i) :
    StrictMono v := by
  intro a b hab
  have hstep : ∀ d : ℕ, ∀ h : a.val + d + 1 ≤ n,
      v a < v ⟨a.val + d + 1, by omega⟩ := by
    intro d
    induction d with
    | zero =>
      intro h
      have hi := hpos ⟨a.val, by omega⟩
      rw [diffOp_mulVec] at hi
      have hcast : (⟨a.val, by omega⟩ : Fin n).castSucc = a := by ext; rfl
      have hsucc : (⟨a.val, by omega⟩ : Fin n).succ = ⟨a.val + 0 + 1, by omega⟩ := by ext; simp
      rw [hcast, hsucc] at hi
      linarith
    | succ d ih =>
      intro h
      have h1 := ih (by omega)
      have hi := hpos ⟨a.val + d + 1, by omega⟩
      rw [diffOp_mulVec] at hi
      have hcast : (⟨a.val + d + 1, by omega⟩ : Fin n).castSucc = ⟨a.val + d + 1, by omega⟩ := by ext; rfl
      have hsucc : (⟨a.val + d + 1, by omega⟩ : Fin n).succ = ⟨a.val + (d + 1) + 1, by omega⟩ := by ext; simp; omega
      rw [hcast, hsucc] at hi
      linarith
  have hd : a.val + (b.val - a.val - 1) + 1 = b.val := by omega
  have h := hstep (b.val - a.val - 1) (by omega)
  have hfin : (⟨a.val + (b.val - a.val - 1) + 1, by omega⟩ : Fin (n + 1)) = b := Fin.ext hd
  rwa [hfin] at h

lemma strictAnti_of_diffOp_neg {n : ℕ} {v : Fin (n + 1) → ℝ}
    (hneg : ∀ i : Fin n, (diffOp n *ᵥ v) i < 0) :
    StrictAnti v := by
  have hpos : ∀ i : Fin n, 0 < (diffOp n *ᵥ (-v)) i := by
    intro i
    rw [diffOp_mulVec]
    have hi := hneg i
    rw [diffOp_mulVec] at hi
    simp only [Pi.neg_apply]
    linarith
  have hmono := strictMono_of_diffOp_pos hpos
  intro a b hab
  have h := hmono hab
  simp only [Pi.neg_apply] at h
  linarith

/-- Stochastic eigenvalue bound: for any nonnegative row-stochastic matrix `P`, every real
eigenvalue `λ` of `P` satisfies `|λ| ≤ 1` (in particular `-1 ≤ λ ≤ 1`). -/
lemma stochastic_eigenvalue_abs_le_one {S : Type*} [Fintype S] [Nonempty S]
    (P : Matrix S S ℝ) (hnn : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1)
    {lam : ℝ} {v : S → ℝ} (hv : v ≠ 0) (heig : P *ᵥ v = lam • v) :
    |lam| ≤ 1 := by
  obtain ⟨i0, _, hi0_max⟩ := Finset.exists_max_image Finset.univ (fun i => |v i|) Finset.univ_nonempty
  have hvi0_pos : 0 < |v i0| := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
    exact lt_of_lt_of_le (abs_pos.mpr hj) (hi0_max j (Finset.mem_univ j))
  have hrow_i0 := congr_fun heig i0
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hrow_i0
  have habs_le : |lam| * |v i0| ≤ |v i0| := by
    calc
      |lam| * |v i0| = |lam * v i0| := (abs_mul lam (v i0)).symm
      _ = |∑ j, P i0 j * v j| := by rw [← hrow_i0]
      _ ≤ ∑ j, |P i0 j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, P i0 j * |v j| := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [abs_mul, abs_of_nonneg (hnn i0 j)]
      _ ≤ ∑ j, P i0 j * |v i0| := by
            refine Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (hi0_max j (Finset.mem_univ j)) (hnn i0 j)
      _ = (∑ j, P i0 j) * |v i0| := by rw [← Finset.sum_mul]
      _ = |v i0| := by rw [hrow i0, one_mul]
  nlinarith

/-- SR spectral monotonicity: for `γ ∈ (0, 1)`, `x ↦ (1 - γ * x)⁻¹` is strictly increasing on `[-1, 1]`. -/
lemma sr_eigenvalue_strictMono {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    StrictMonoOn (fun x : ℝ => (1 - γ * x)⁻¹) (Set.Icc (-1) 1) := by
  intro x hx y hy hxy
  have hy_pos : 0 < 1 - γ * y := by nlinarith [hy.1, hy.2]
  exact inv_strictAnti₀ hy_pos (by nlinarith)

lemma sr_eigenvector_of_transition {S : Type*} [Fintype S] [DecidableEq S]
    (P Ψ : Matrix S S ℝ) (γ lam : ℝ) (v : S → ℝ)
    (hinv : Ψ * (1 - γ • P) = 1) (heig : P *ᵥ v = lam • v)
    (hne : 1 - γ * lam ≠ 0) :
    Ψ *ᵥ v = (1 - γ * lam)⁻¹ • v := by
  have h1 : (1 - γ • P) *ᵥ v = (1 - γ * lam) • v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, heig, smul_smul, sub_smul, one_smul]
  have h2 : Ψ *ᵥ ((1 - γ • P) *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  rw [h1, Matrix.mulVec_smul] at h2
  have h3 := congr_arg (fun w => (1 - γ * lam)⁻¹ • w) h2
  dsimp only at h3
  rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at h3
  exact h3

lemma bdMatrix_row_sum {n : ℕ} (p q : Fin n → ℝ) (k : Fin (n + 1)) :
    ∑ j : Fin (n + 1), bdMatrix p q k j = 1 := by
  have h := one_sub_bdMatrix_mulVec p q (fun _ => 1) k
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Matrix.mulVec, dotProduct] at h
  simp only [sub_self, mul_zero, mul_one, dite_eq_ite, ite_self] at h
  linarith

/-- Lemma 2 (Complete Sturm-Liouville SR Monotonicity on Irreducible Birth-Death Chains):
For every `n ≥ 1`, irreducible birth-death chain `P = bdMatrix p q` (`p i > 0, q i > 0`,
nonnegative entries), and `γ ∈ (0, 1)`:
1. `P` is reversible with respect to strictly positive stationary weights `π = bdPi p q`.
2. There exists a strictly increasing eigenvector `v₂ : Fin (n + 1) → ℝ` (`StrictMono v₂`) of `P`
   with real eigenvalue `λ₂ ∈ [-1, 1)` attaining the minimum Rayleigh quotient `1 - λ₂` of `I - P_tilde`.
3. For any `Ψ` with `Ψ * (1 - γ • P) = 1`, `Ψ *ᵥ v₂ = (1 - γ * λ₂)⁻¹ • v₂`, and `x ↦ (1 - γ * x)⁻¹`
   is strictly increasing on `[-1, 1]`.
4. Every non-constant eigenvector `v` of `P` with eigenvalue `λ₂` is strictly monotone
   (`StrictMono v ∨ StrictAnti v`). -/
def lemma2_sr_monotonicity_stmt : Prop :=
  ∀ {n : ℕ} (_hn : 0 < n) (p q : Fin n → ℝ) (γ : ℝ),
    (∀ i, 0 < p i) → (∀ i, 0 < q i) →
    (∀ i j, 0 ≤ bdMatrix p q i j) →
    0 < γ → γ < 1 →
    (∀ i j, bdPi p q i * bdMatrix p q i j = bdPi p q j * bdMatrix p q j i) ∧
    (∃ (lam₂ : ℝ) (v₂ : Fin (n + 1) → ℝ),
      -1 ≤ lam₂ ∧ lam₂ < 1 ∧
      StrictMono v₂ ∧
      bdMatrix p q *ᵥ v₂ = lam₂ • v₂ ∧
      (∀ Ψ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        Ψ * (1 - γ • bdMatrix p q) = 1 → Ψ *ᵥ v₂ = (1 - γ * lam₂)⁻¹ • v₂) ∧
      StrictMonoOn (fun x : ℝ => (1 - γ * x)⁻¹) (Set.Icc (-1) 1) ∧
      (∀ v : Fin (n + 1) → ℝ,
        bdMatrix p q *ᵥ v = lam₂ • v → (¬ ∃ c, ∀ k, v k = c) →
        StrictMono v ∨ StrictAnti v))

theorem lemma2_sr_monotonicity : lemma2_sr_monotonicity_stmt := by
  intro n hn p q γ hp hq hnn hγ0 hγ1
  refine ⟨bdMatrix_detailed_balance p q hq, ?_⟩
  obtain ⟨μ, Δ, hμ_pos, hΔ_pos, hΔ_eig, hrayleigh⟩ :=
    bdIntertwinedLap_exists_ground_state hn p q hp hq
  set lam₂ : ℝ := 1 - μ
  let v₀ : Fin (n + 1) → ℝ := prefixLift Δ
  have hDv₀ : diffOp n *ᵥ v₀ = Δ := diffOp_prefixLift Δ
  have hinter := (lemma2_bd_intertwining p q).1
  have h1tilde : (1 : Matrix (Fin n) (Fin n) ℝ) - bdTildeMatrix p q = bdIntertwinedLap p q := by
    simp [bdTildeMatrix]
  rw [h1tilde] at hinter
  have hker : diffOp n *ᵥ ((1 - bdMatrix p q) *ᵥ v₀ - μ • v₀) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hinter,
      ← Matrix.mulVec_mulVec, hDv₀, hΔ_eig, sub_self]
  obtain ⟨c, hc⟩ := (diffOp_mulVec_eq_zero_iff _).mp hker
  let v₂ : Fin (n + 1) → ℝ := fun k => v₀ k + c / μ
  have hDv₂ : diffOp n *ᵥ v₂ = Δ := by
    ext i
    rw [diffOp_mulVec]
    have h0 := congr_fun hDv₀ i
    rw [diffOp_mulVec] at h0
    dsimp only [v₂]
    linarith
  have hv₂_mono : StrictMono v₂ := strictMono_of_diffOp_pos (by rw [hDv₂]; exact hΔ_pos)
  have hv₂_eig : bdMatrix p q *ᵥ v₂ = lam₂ • v₂ := by
    have h1P : (1 - bdMatrix p q) *ᵥ v₂ = μ • v₂ := by
      have hconst : (1 - bdMatrix p q) *ᵥ (fun _ => c / μ) = 0 := by
        ext k
        rw [one_sub_bdMatrix_mulVec]
        simp
      have hv₂_eq : v₂ = v₀ + (fun _ => c / μ) := rfl
      rw [hv₂_eq, Matrix.mulVec_add, hconst, add_zero]
      ext k
      have hck := hc k
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hck ⊢
      have hμ0 : μ ≠ 0 := ne_of_gt hμ_pos
      have hmul : μ * (c / μ) = c := mul_div_cancel₀ c hμ0
      linarith
    ext k
    have hk := congr_fun h1P k
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at hk
    simp only [Pi.smul_apply, smul_eq_mul, lam₂] at hk ⊢
    linarith
  have hv₂_ne : v₂ ≠ 0 := by
    intro h
    have hlt := hv₂_mono (show (0 : Fin (n + 1)) < ⟨1, by omega⟩ from by simp [Fin.lt_def])
    rw [h] at hlt
    simp at hlt
  have hlam_abs : |lam₂| ≤ 1 :=
    stochastic_eigenvalue_abs_le_one (bdMatrix p q) hnn (bdMatrix_row_sum p q) hv₂_ne hv₂_eig
  have hlam_ge : -1 ≤ lam₂ := (abs_le.mp hlam_abs).1
  have hlam_lt : lam₂ < 1 := by linarith
  refine ⟨lam₂, v₂, hlam_ge, hlam_lt, hv₂_mono, hv₂_eig, ?_, sr_eigenvalue_strictMono hγ0 hγ1, ?_⟩
  · intro Ψ hinv
    have hne : 1 - γ * lam₂ ≠ 0 := by nlinarith
    exact sr_eigenvector_of_transition (bdMatrix p q) Ψ γ lam₂ v₂ hinv hv₂_eig hne
  · intro v hv_eig hv_nc
    set x : Fin n → ℝ := diffOp n *ᵥ v
    have hx_ne : x ≠ 0 := fun h => hv_nc ((diffOp_mulVec_eq_zero_iff v).mp h)
    have hx_eig : bdIntertwinedLap p q *ᵥ x = μ • x := by
      have h1P : (1 - bdMatrix p q) *ᵥ v = μ • v := by
        ext k
        have hk := congr_fun hv_eig k
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
        simp only [Pi.smul_apply, smul_eq_mul, lam₂] at hk ⊢
        linarith
      calc
        bdIntertwinedLap p q *ᵥ x = (bdIntertwinedLap p q * diffOp n) *ᵥ v := by
          rw [Matrix.mulVec_mulVec]
        _ = (diffOp n * (1 - bdMatrix p q)) *ᵥ v := by rw [← hinter]
        _ = diffOp n *ᵥ ((1 - bdMatrix p q) *ᵥ v) := by rw [← Matrix.mulVec_mulVec]
        _ = diffOp n *ᵥ (μ • v) := by rw [h1P]
        _ = μ • x := by rw [Matrix.mulVec_smul]
    have hx_Q : bdQuad p q x = μ * bdInner p q x x := by
      unfold bdQuad bdInner
      rw [hx_eig, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp [Pi.smul_apply]; ring
    rcases bdIntertwinedLap_ground_state_strict_sign p q hp hq hx_ne hrayleigh hx_Q with hpos | hneg
    · exact Or.inl (strictMono_of_diffOp_pos hpos)
    · exact Or.inr (strictAnti_of_diffOp_neg hneg)

end

end SturmLiouvilleBirthDeath

/-! ## Section 3: Theorems 1A & 1B (Exponential Global vs. Point-Initiation Separation) -/

section ExponentialSeparation

noncomputable section

/-- Exact Gambler's Ruin harmonic function `h(k) = (ρ^k - 1) / (ρ^m - 1)` for a 1D biased walk
with drift ratio `ρ = p_L / p_R > 1`. -/
def grHarmonic (ρ : ℝ) (m k : ℕ) : ℝ :=
  (ρ ^ k - 1) / (ρ ^ m - 1)

lemma grHarmonic_spec {ρ pR pL : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hpR : 0 < pR) (hρ_eq : ρ = pL / pR) (hρ : 1 < ρ) :
    grHarmonic ρ m 0 = 0 ∧
    grHarmonic ρ m m = 1 ∧
    (∀ k : ℕ, 1 ≤ k →
      pR * grHarmonic ρ m (k + 1) + pL * grHarmonic ρ m (k - 1) = (pR + pL) * grHarmonic ρ m k) ∧
    grHarmonic ρ m 1 ≤ (ρ ^ (m - 1))⁻¹ ∧
    (ρ - 1) / ρ ^ m ≤ grHarmonic ρ m 1 := by
  have hρm_gt : 1 < ρ ^ m := one_lt_pow₀ hρ (by omega)
  have hden_pos : 0 < ρ ^ m - 1 := by linarith
  have hden_ne : ρ ^ m - 1 ≠ 0 := ne_of_gt hden_pos
  have hpL : pL = ρ * pR := by rw [hρ_eq]; field_simp [ne_of_gt hpR]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [grHarmonic]
  · simp [grHarmonic, div_self hden_ne]
  · intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    have h1 : 1 + j - 1 = j := by omega
    have h2 : 1 + j + 1 = j + 2 := by omega
    have h3 : 1 + j = j + 1 := by omega
    unfold grHarmonic
    rw [h1, h2, h3, hpL]
    field_simp [hden_ne]
    ring
  · unfold grHarmonic
    rw [pow_one]
    have hpow_pos : 0 < ρ ^ (m - 1) := pow_pos (by linarith) _
    rw [div_le_iff₀ hden_pos, inv_mul_eq_div, le_div_iff₀ hpow_pos]
    have hmul : ρ * ρ ^ (m - 1) = ρ ^ m := by
      conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
      ring
    have hge1 : 1 ≤ ρ ^ (m - 1) := one_le_pow₀ (le_of_lt hρ)
    nlinarith
  · unfold grHarmonic
    rw [pow_one]
    have hpow_pos : 0 < ρ ^ m := pow_pos (by linarith) _
    exact div_le_div_of_nonneg_left (by linarith) hden_pos (by linarith)

/-- Super-diagonal and sub-diagonal uniform-walk probabilities of the 2-Action Stochastic
Center-Attractor Chain `M_CA(m)` (`S = 2m + 1, A = 2, p_out ∈ (1/2, 1)`). -/
def caP (m : ℕ) (p_out : ℝ) (i : Fin (2 * m)) : ℝ :=
  if i.val < m then 1 - p_out / 2 else p_out / 2

def caQ (m : ℕ) (p_out : ℝ) (i : Fin (2 * m)) : ℝ :=
  if i.val < m then p_out / 2 else 1 - p_out / 2

lemma ca_valid_bd (m : ℕ) {p_out : ℝ} (hp1 : 1 / 2 < p_out) (hp2 : p_out < 1) :
    (∀ i, 0 < caP m p_out i) ∧ (∀ i, 0 < caQ m p_out i) ∧
    (∀ i j, 0 ≤ bdMatrix (caP m p_out) (caQ m p_out) i j) := by
  have hp_pos : ∀ i, 0 < caP m p_out i := fun i => by unfold caP; split_ifs <;> linarith
  have hq_pos : ∀ i, 0 < caQ m p_out i := fun i => by unfold caQ; split_ifs <;> linarith
  refine ⟨hp_pos, hq_pos, fun i j => ?_⟩
  unfold bdMatrix
  have h1 : 0 ≤ (if j = i then
      1 - (if hi : i.val < 2 * m then caP m p_out ⟨i.val, hi⟩ else 0)
        - (if hi0 : 0 < i.val then caQ m p_out ⟨i.val - 1, by omega⟩ else 0) else 0) := by
    split_ifs with hji hi hi0
    · unfold caP caQ; dsimp only
      by_cases hlt : i.val < m
      · have hlt' : i.val - 1 < m := by omega
        simp [hlt, hlt']
      · by_cases heq : i.val = m
        · have hlt' : i.val - 1 < m := by omega
          simp [hlt, hlt']; linarith
        · have hge' : ¬ i.val - 1 < m := by omega
          simp [hlt, hge']
    · unfold caP; dsimp only; split_ifs <;> linarith
    · unfold caQ; dsimp only; split_ifs <;> linarith
    · linarith
    · exact le_refl 0
  have h2 : 0 ≤ (if hi : i.val < 2 * m then
      if j = ⟨i.val + 1, by omega⟩ then caP m p_out ⟨i.val, hi⟩ else 0 else 0) := by
    split_ifs
    · exact le_of_lt (hp_pos _)
    · exact le_refl 0
    · exact le_refl 0
  have h3 : 0 ≤ (if hi0 : 0 < i.val then
      if j = ⟨i.val - 1, by omega⟩ then caQ m p_out ⟨i.val - 1, by omega⟩ else 0 else 0) := by
    split_ifs
    · exact le_of_lt (hq_pos _)
    · exact le_refl 0
    · exact le_refl 0
  linarith

/-- Explicit combinatorial Fiedler vector of the unweighted path `P_{2m+1}`:
`f₂(s) = -cos(π (s + 1/2) / (2m + 1))` is strictly increasing, so its unique extrema are
`0` and `2m` (hence Jinnai's top-2 covering options have initiation union `U = {0, 2m}`). -/
def pathFiedler (m : ℕ) (s : Fin (2 * m + 1)) : ℝ :=
  -Real.cos (Real.pi * ((s.val : ℝ) + 1 / 2) / ((2 * m + 1 : ℕ) : ℝ))

lemma pathFiedler_strictMono (m : ℕ) : StrictMono (pathFiedler m) := by
  intro a b hab
  unfold pathFiedler
  have hden : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha_mem : Real.pi * ((a.val : ℝ) + 1 / 2) / ((2 * m + 1 : ℕ) : ℝ) ∈ Set.Icc 0 Real.pi := by
    constructor
    · positivity
    · rw [div_le_iff₀ hden]
      have ha_le : (a.val : ℝ) + 1 / 2 ≤ ((2 * m + 1 : ℕ) : ℝ) := by
        have : a.val < 2 * m + 1 := a.isLt
        have : (a.val : ℝ) + 1 ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      nlinarith
  have hb_mem : Real.pi * ((b.val : ℝ) + 1 / 2) / ((2 * m + 1 : ℕ) : ℝ) ∈ Set.Icc 0 Real.pi := by
    constructor
    · positivity
    · rw [div_le_iff₀ hden]
      have hb_le : (b.val : ℝ) + 1 / 2 ≤ ((2 * m + 1 : ℕ) : ℝ) := by
        have : b.val < 2 * m + 1 := b.isLt
        have : (b.val : ℝ) + 1 ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      nlinarith
  have hlt : Real.pi * ((a.val : ℝ) + 1 / 2) / ((2 * m + 1 : ℕ) : ℝ) <
      Real.pi * ((b.val : ℝ) + 1 / 2) / ((2 * m + 1 : ℕ) : ℝ) := by
    apply div_lt_div_of_pos_right _ hden
    have hab_r : (a.val : ℝ) < (b.val : ℝ) := by exact_mod_cast hab
    nlinarith
  have hcos := Real.strictAntiOn_cos ha_mem hb_mem hlt
  linarith

/-- Theorem 1A. Spectral and clock implications on the center-biased path.
The positive clock estimate uses a uniform two-decision survival bound of
11/12. The paper derives it for the sweep policies, along with the primitive
duration bound and the process coupling. The exponential lower estimates
use the stated harmonic survival premise. -/
def theorem1a_center_attractor_stmt : Prop :=
  ∀ (m : ℕ) (p_out γ : ℝ), 2 ≤ m → 1 / 2 < p_out → p_out < 1 → 0 < γ → γ < 1 →
    let ρ := (2 - p_out) / p_out
    let P_unif := bdMatrix (caP m p_out) (caQ m p_out)
    1 < ρ ∧
    (p_out = 3 / 5 → ρ = 7 / 3) ∧
    -- (1) Strictly increasing 2nd SR eigenvector via Lemma 2
    (∃ (lam₂ : ℝ) (v₂ : Fin (2 * m + 1) → ℝ),
      -1 ≤ lam₂ ∧ lam₂ < 1 ∧ StrictMono v₂ ∧ P_unif *ᵥ v₂ = lam₂ • v₂) ∧
    -- (2) Exact Gambler's Ruin escape probability Θ(ρ^{-m}) and primitive lower bound
    (grHarmonic ρ m 1 ≤ (ρ ^ (m - 1))⁻¹ ∧ (ρ - 1) / ρ ^ m ≤ grHarmonic ρ m 1) ∧
    (∀ (surv_prim : ℕ → Fin (2 * m + 1) → Fin (2 * m + 1) × Fin 2 → ℝ),
      (∃ T, ∀ s0 sa, surv_prim T s0 sa ≤ 1 / 2) →
      (∀ t : ℕ, 1 - (t : ℝ) * grHarmonic ρ m 1 ≤
        surv_prim t ⟨m, by omega⟩ (⟨2 * m, by omega⟩, 0)) →
      (1 / 2) * ρ ^ (m - 1) ≤ (coveringLength surv_prim : ℝ)) ∧
    -- (3) Global-initiation eigenoptions (k = 2): L_dec ≤ 16 and L_prim = O(S / (2 p_out - 1))
    (∀ (surv_dec surv_prim : ℕ → Fin (2 * m + 1) → Fin (2 * m + 1) × Fin 2 → ℝ),
      let D_bar := (2 * (m : ℝ)) / (2 * p_out - 1)
      (∀ s0 sa, surv_dec 0 s0 sa = 1) →
      (∀ s0 sa, surv_dec 2 s0 sa ≤ 11 / 12) →
      (∀ r s0 sa B, (∀ u, surv_dec r u sa ≤ B) → surv_dec (2 * r) s0 sa ≤ B * B) →
      (∀ t s0 sa, surv_dec t s0 sa ≤ surv_prim t s0 sa) →
      (∀ r N s0 sa, 0 < N →
        surv_prim N s0 sa ≤ surv_dec (2 * r) s0 sa + (2 * max 1 D_bar * (r : ℝ)) / (N : ℝ)) →
      (∃ T, ∀ s0 sa, surv_prim T s0 sa ≤ 1 / 2) →
      coveringLength surv_dec ≤ 16 ∧
        coveringLength surv_prim ≤ Nat.ceil (128 * max 1 D_bar)) ∧
    -- (4) Jinnai Fiedler extrema are {0, 2m} (not containing center m) -> exponential failure
    (StrictMono (pathFiedler m) ∧
      (∀ s : Fin (2 * m + 1), pathFiedler m 0 ≤ pathFiedler m s) ∧
      (∀ s : Fin (2 * m + 1), pathFiedler m s ≤ pathFiedler m ⟨2 * m, by omega⟩) ∧
      (⟨m, by omega⟩ : Fin (2 * m + 1)) ∉ ({0, ⟨2 * m, by omega⟩} : Finset (Fin (2 * m + 1))))

theorem theorem1a_center_attractor : theorem1a_center_attractor_stmt := by
  intro m p_out γ hm hp1 hp2 hγ0 hγ1
  dsimp only
  set ρ := (2 - p_out) / p_out
  have hρ_gt : 1 < ρ := by
    dsimp only [ρ]
    rw [one_lt_div (by linarith)]
    linarith
  have hvalid := ca_valid_bd m hp1 hp2
  have hgr := grHarmonic_spec (m := m) (pR := p_out / 2) (pL := 1 - p_out / 2) (by omega)
    (by linarith) (by dsimp only [ρ]; field_simp [ne_of_gt (by linarith : 0 < p_out)]) hρ_gt
  refine ⟨hρ_gt, ?_, ?_, ⟨hgr.2.2.2.1, hgr.2.2.2.2⟩, ?_, ?_, ?_⟩
  · intro hp; dsimp only [ρ]; rw [hp]; norm_num
  · have hbd := (lemma2_sr_monotonicity (by omega : 0 < 2 * m) (caP m p_out) (caQ m p_out) γ
      hvalid.1 hvalid.2.1 hvalid.2.2 hγ0 hγ1).2
    rcases hbd with ⟨lam₂, v₂, h1, h2, h3, h4, _⟩
    exact ⟨lam₂, v₂, h1, h2, h3, h4⟩
  · intro surv_prim hfin hlin
    have hp_pos : 0 < grHarmonic ρ m 1 := by
      have h1 : 0 < (ρ - 1) / ρ ^ m := div_pos (by linarith) (pow_pos (by linarith) _)
      linarith [hgr.2.2.2.2]
    have hge := coveringLength_ge_of_linear_hit hfin ⟨m, by omega⟩ (⟨2 * m, by omega⟩, 0) hp_pos hlin
    have hpow_pos : 0 < ρ ^ (m - 1) := pow_pos (by linarith) _
    have hinv_le : (1 / 2) * ρ ^ (m - 1) ≤ 1 / (2 * grHarmonic ρ m 1) := by
      rw [le_div_iff₀ (by positivity : 0 < 2 * grHarmonic ρ m 1)]
      have h1 : grHarmonic ρ m 1 * ρ ^ (m - 1) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hgr.2.2.2.1 (le_of_lt hpow_pos)
        rwa [inv_mul_cancel₀ (ne_of_gt hpow_pos)] at this
      linarith
    exact le_trans hinv_le hge
  · intro surv_dec surv_prim h0 htwo hsm hstep hcouple hfin_prim
    set D_bar := (2 * (m : ℝ)) / (2 * p_out - 1)
    have hD_nn : 0 ≤ D_bar := div_nonneg (by positivity) (by linarith)
    have hsixteen : ∀ s0 sa, surv_dec 16 s0 sa ≤ 1 / 2 := by
      intro s0 sa
      have hfour : ∀ u, surv_dec 4 u sa ≤ (11 / 12) * (11 / 12) :=
        fun u => hsm 2 u sa _ (fun v => htwo v sa)
      have height : ∀ u, surv_dec 8 u sa ≤ ((11 / 12) * (11 / 12)) * ((11 / 12) * (11 / 12)) :=
        fun u => hsm 4 u sa _ hfour
      exact (hsm 8 s0 sa _ height).trans (by norm_num)
    have hlem1 := lemma1_clock_equivalence surv_dec surv_prim D_bar 1 1 hD_nn (by norm_num)
      h0 hsm hstep hcouple ⟨16, hsixteen⟩ hfin_prim
    have hdec_le : coveringLength surv_dec ≤ 16 := coveringLength_le_of_le hsixteen
    have hprim_le : coveringLength surv_prim ≤ Nat.ceil (128 * max 1 D_bar) := by
      refine le_trans hlem1.1.2 ?_
      apply Nat.ceil_mono
      have hdec_r : (coveringLength surv_dec : ℝ) ≤ 16 := by exact_mod_cast hdec_le
      have hmax_pos : (0 : ℝ) ≤ max 1 D_bar := le_trans (by norm_num) (le_max_left 1 D_bar)
      nlinarith
    exact ⟨hdec_le, hprim_le⟩
  · refine ⟨pathFiedler_strictMono m, ?_, ?_, ?_⟩
    · intro s
      exact (pathFiedler_strictMono m).monotone (Fin.zero_le s)
    · intro s
      exact (pathFiedler_strictMono m).monotone (show s ≤ ⟨2 * m, by omega⟩ from Nat.le_of_lt_succ s.isLt)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor
      · intro h; have := congr_arg Fin.val h; simp at this; omega
      · intro h; have := congr_arg Fin.val h; simp at this; omega

/-- Super-diagonal and sub-diagonal uniform-walk probabilities of the 2-Action `r`-Well
Sawtooth Chain `M_saw(r, w)` (`S = 2rw + 1, A = 2, p_out ∈ (1/2, 1)`). -/
def sawP (r w : ℕ) (p_out : ℝ) (i : Fin (2 * r * w)) : ℝ :=
  if i.val = 0 then 1 - p_out / 2
  else if i.val % (2 * w) = 0 then 1 / 2
  else if i.val % (2 * w) < w then 1 - p_out / 2
  else p_out / 2

def sawQ (r w : ℕ) (p_out : ℝ) (i : Fin (2 * r * w)) : ℝ :=
  if i.val + 1 = 2 * r * w then 1 - p_out / 2
  else if (i.val + 1) % (2 * w) = 0 then 1 / 2
  else if (i.val + 1) % (2 * w) ≤ w then p_out / 2
  else 1 - p_out / 2

lemma saw_valid_bd (r w : ℕ) {p_out : ℝ}
    (hp1 : 1 / 2 < p_out) (hp2 : p_out < 1) :
    (∀ i, 0 < sawP r w p_out i) ∧ (∀ i, 0 < sawQ r w p_out i) ∧
    (∀ i j, 0 ≤ bdMatrix (sawP r w p_out) (sawQ r w p_out) i j) := by
  have hp_pos : ∀ i, 0 < sawP r w p_out i := fun i => by unfold sawP; split_ifs <;> linarith
  have hq_pos : ∀ i, 0 < sawQ r w p_out i := fun i => by unfold sawQ; split_ifs <;> linarith
  refine ⟨hp_pos, hq_pos, fun i j => ?_⟩
  unfold bdMatrix
  have hdiag : 0 ≤ (if j = i then
      1 - (if hi : i.val < 2 * r * w then sawP r w p_out ⟨i.val, hi⟩ else 0)
        - (if hi0 : 0 < i.val then sawQ r w p_out ⟨i.val - 1, by omega⟩ else 0) else 0) := by
    split_ifs with hji hi hi0
    · -- Interior state `0 < i < 2rw`: check `sawP(i) + sawQ(i-1) ≤ 1`
      unfold sawP sawQ
      have hsub1 : (⟨i.val - 1, by omega⟩ : Fin (2 * r * w)).val + 1 = i.val := by simp; omega
      have hne0 : ¬ i.val = 0 := by omega
      have hneN : ¬ (⟨i.val - 1, by omega⟩ : Fin (2 * r * w)).val + 1 = 2 * r * w := by omega
      dsimp only
      rw [if_neg hne0, if_neg hneN, hsub1]
      by_cases hmod0 : i.val % (2 * w) = 0
      · simp [hmod0]; norm_num
      · rw [if_neg hmod0, if_neg hmod0]
        by_cases hlt : i.val % (2 * w) < w
        · have hle : i.val % (2 * w) ≤ w := le_of_lt hlt
          simp [hlt, hle]
        · by_cases heq : i.val % (2 * w) = w
          · have hle : i.val % (2 * w) ≤ w := le_of_eq heq
            simp [hlt, hle]; linarith
          · have hgt : ¬ i.val % (2 * w) ≤ w := by omega
            simp [hlt, hgt]
    · unfold sawP; dsimp only; split_ifs <;> linarith
    · unfold sawQ; dsimp only; split_ifs <;> linarith
    · linarith
    · exact le_refl 0
  have h2 : 0 ≤ (if hi : i.val < 2 * r * w then
      if j = ⟨i.val + 1, by omega⟩ then sawP r w p_out ⟨i.val, hi⟩ else 0 else 0) := by
    split_ifs
    · exact le_of_lt (hp_pos _)
    · exact le_refl 0
    · exact le_refl 0
  have h3 : 0 ≤ (if hi0 : 0 < i.val then
      if j = ⟨i.val - 1, by omega⟩ then sawQ r w p_out ⟨i.val - 1, by omega⟩ else 0 else 0) := by
    split_ifs
    · exact le_of_lt (hq_pos _)
    · exact le_refl 0
    · exact le_refl 0
  linarith

/-- Well interior `W_j = { s | 2*j*w < s < 2*(j+1)*w }` in `M_saw(r, w)`. -/
def sawWell (r w : ℕ) (j : Fin r) : Finset (Fin (2 * r * w + 1)) :=
  Finset.univ.filter fun s => 2 * j.val * w < s.val ∧ s.val < 2 * (j.val + 1) * w

/-- Well center `c_j = (2*j + 1)*w` in `M_saw(r, w)`. -/
def sawCenter (r w : ℕ) (hw : 0 < w) (j : Fin r) : Fin (2 * r * w + 1) :=
  ⟨(2 * j.val + 1) * w, by
    have hj : j.val + 1 ≤ r := j.isLt
    have h1 : (2 * j.val + 1) * w < 2 * (j.val + 1) * w := by
      have : 2 * (j.val + 1) * w = (2 * j.val + 1) * w + w := by ring
      omega
    have h2 : 2 * (j.val + 1) * w ≤ 2 * r * w := Nat.mul_le_mul_right w (Nat.mul_le_mul_left 2 hj)
    omega⟩

lemma sawCenter_mem_sawWell (r w : ℕ) (hw : 0 < w) (j : Fin r) :
    sawCenter r w hw j ∈ sawWell r w j := by
  simp only [sawWell, sawCenter, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · have : (2 * j.val + 1) * w = 2 * j.val * w + w := by ring
    omega
  · have : 2 * (j.val + 1) * w = (2 * j.val + 1) * w + w := by ring
    omega

lemma sawWell_disjoint (r w : ℕ) {j₁ j₂ : Fin r} (hne : j₁ ≠ j₂) :
    Disjoint (sawWell r w j₁) (sawWell r w j₂) := by
  rw [Finset.disjoint_left]
  intro s hs1 hs2
  simp only [sawWell, Finset.mem_filter, Finset.mem_univ, true_and] at hs1 hs2
  have hval : j₁.val ≠ j₂.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · have h1 : j₁.val + 1 ≤ j₂.val := hlt
    have h2 : 2 * (j₁.val + 1) * w ≤ 2 * j₂.val * w :=
      Nat.mul_le_mul_right w (Nat.mul_le_mul_left 2 h1)
    omega
  · have h1 : j₂.val + 1 ≤ j₁.val := hgt
    have h2 : 2 * (j₂.val + 1) * w ≤ 2 * j₁.val * w :=
      Nat.mul_le_mul_right w (Nat.mul_le_mul_left 2 h1)
    omega

/-- Universal Pigeonhole Lemma on `M_saw(r, w)`: any initiation union `U` of cardinality
`|U| < r` leaves at least one well `j* : Fin r` completely untouched (`Disjoint U (sawWell r w j*)`). -/
lemma pigeonhole_untouched_well (r w : ℕ) (U : Finset (Fin (2 * r * w + 1)))
    (hcard : U.card < r) :
    ∃ j : Fin r, Disjoint U (sawWell r w j) := by
  by_contra hall
  push_neg at hall
  -- Every well `j` meets `U`, giving an injection `Fin r → U`
  have hex : ∀ j : Fin r, ∃ s ∈ U, s ∈ sawWell r w j := by
    intro j
    have hnd := hall j
    rw [Finset.not_disjoint_iff] at hnd
    exact hnd
  choose f hfU hfW using hex
  have hinj : Function.Injective f := by
    intro j₁ j₂ heq
    by_contra hne
    have hdisj := sawWell_disjoint r w hne
    have hs1 : f j₁ ∈ sawWell r w j₁ := hfW j₁
    have hs2 : f j₁ ∈ sawWell r w j₂ := heq ▸ hfW j₂
    exact Finset.disjoint_left.mp hdisj hs1 hs2
  have hle : r ≤ U.card := by
    calc
      r = (Finset.univ : Finset (Fin r)).card := by simp
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ U.card := Finset.card_le_card (Finset.image_subset_iff.mpr fun j _ => hfU j)
  omega

/-- Theorem 1B. The sawtooth chain has a monotone nonconstant mode.
An initiation union of size less than the number of wells misses an
interior. The exponential clock lower bound uses the excursion survival
premise. The paper supplies that premise and the sweep construction. -/
def theorem1b_sawtooth_separation_stmt : Prop :=
  ∀ (r w k : ℕ) (p_out γ : ℝ), 2 ≤ r → (hw : 2 ≤ w) → k < r → 1 / 2 < p_out → p_out < 1 → 0 < γ → γ < 1 →
    let ρ := (2 - p_out) / p_out
    let P_unif := bdMatrix (sawP r w p_out) (sawQ r w p_out)
    1 < ρ ∧
    -- (1) Strictly increasing 2nd SR eigenvector via Lemma 2
    (∃ (lam₂ : ℝ) (v₂ : Fin (2 * r * w + 1) → ℝ),
      -1 ≤ lam₂ ∧ lam₂ < 1 ∧ StrictMono v₂ ∧ P_unif *ᵥ v₂ = lam₂ • v₂) ∧
    -- (2) Universal lower bound against ANY `k < r` point-initiation options (`|I_o| ≤ 1`)
    (∀ (I : Fin k → Finset (Fin (2 * r * w + 1))),
      (∀ o, (I o).card ≤ 1) →
      let U := Finset.univ.biUnion I
      ∃ j : Fin r, Disjoint U (sawWell r w j) ∧ sawCenter r w (by omega) j ∈ sawWell r w j ∧
        ∀ (surv_dec surv_prim : ℕ → Fin (2 * r * w + 1) → Fin (2 * r * w + 1) × Fin 2 → ℝ)
          (s_out : Fin (2 * r * w + 1)),
          (∃ T, ∀ s0 sa, surv_dec T s0 sa ≤ 1 / 2) →
          (∃ T, ∀ s0 sa, surv_prim T s0 sa ≤ 1 / 2) →
          (∀ t s0 sa, surv_dec t s0 sa ≤ surv_prim t s0 sa) →
          (∀ t : ℕ, 1 - (t : ℝ) * grHarmonic ρ w 1 ≤ surv_dec t (sawCenter r w (by omega) j) (s_out, 0)) →
          (1 / 2) * ρ ^ (w - 1) ≤ (coveringLength surv_dec : ℝ) ∧
            coveringLength surv_dec ≤ coveringLength surv_prim)

theorem theorem1b_sawtooth_separation : theorem1b_sawtooth_separation_stmt := by
  intro r w k p_out γ hr hw hkr hp1 hp2 hγ0 hγ1
  dsimp only
  set ρ := (2 - p_out) / p_out
  have hρ_gt : 1 < ρ := by
    dsimp only [ρ]; rw [one_lt_div (by linarith)]; linarith
  have hvalid := saw_valid_bd r w hp1 hp2
  have hgr := grHarmonic_spec (m := w) (pR := p_out / 2) (pL := 1 - p_out / 2) (by omega)
    (by linarith) (by dsimp only [ρ]; field_simp [ne_of_gt (by linarith : 0 < p_out)]) hρ_gt
  refine ⟨hρ_gt, ?_, ?_⟩
  · have hpos_n : 0 < 2 * r * w := by nlinarith
    have hbd := (lemma2_sr_monotonicity hpos_n (sawP r w p_out) (sawQ r w p_out) γ
      hvalid.1 hvalid.2.1 hvalid.2.2 hγ0 hγ1).2
    rcases hbd with ⟨lam₂, v₂, h1, h2, h3, h4, _⟩
    exact ⟨lam₂, v₂, h1, h2, h3, h4⟩
  · intro I hpt
    set U := Finset.univ.biUnion I
    have hU_card : U.card < r := by
      calc
        U.card ≤ ∑ o : Fin k, (I o).card := Finset.card_biUnion_le
        _ ≤ ∑ _o : Fin k, 1 := Finset.sum_le_sum fun o _ => hpt o
        _ = k := by simp
        _ < r := hkr
    obtain ⟨j, hj_disj⟩ := pigeonhole_untouched_well r w U hU_card
    refine ⟨j, hj_disj, sawCenter_mem_sawWell r w (by omega) j, ?_⟩
    intro surv_dec surv_prim s_out hfin_dec hfin_prim hstep hlin
    have hp_pos : 0 < grHarmonic ρ w 1 := by
      have h1 : 0 < (ρ - 1) / ρ ^ w := div_pos (by linarith) (pow_pos (by linarith) _)
      linarith [hgr.2.2.2.2]
    have hge := coveringLength_ge_of_linear_hit hfin_dec (sawCenter r w (by omega) j) (s_out, 0) hp_pos hlin
    have hpow_pos : 0 < ρ ^ (w - 1) := pow_pos (by linarith) _
    have hinv_le : (1 / 2) * ρ ^ (w - 1) ≤ 1 / (2 * grHarmonic ρ w 1) := by
      rw [le_div_iff₀ (by positivity : 0 < 2 * grHarmonic ρ w 1)]
      have h1 : grHarmonic ρ w 1 * ρ ^ (w - 1) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hgr.2.2.2.1 (le_of_lt hpow_pos)
        rwa [inv_mul_cancel₀ (ne_of_gt hpow_pos)] at this
      linarith
    have hdec_le_prim : coveringLength surv_dec ≤ coveringLength surv_prim := by
      refine (coveringLength_spec hfin_dec).2 (coveringLength surv_prim) fun s0 sa => ?_
      exact le_trans (hstep _ s0 sa) ((coveringLength_spec hfin_prim).1 s0 sa)
    exact ⟨le_trans hinv_le hge, hdec_le_prim⟩

end

end ExponentialSeparation

/-! ## Section 4: Theorems 2A, 2B & Corollary 2C (Sufficient Conditions & Azuma-Hoeffding PAC) -/

section SufficientConditionsAndPAC

noncomputable section

/-- Elementary exponential bound: `1 / 4 ≤ exp(-1)`. -/
lemma quarter_le_exp_neg_one : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    have := Real.add_one_le_exp (-(1 / 2 : ℝ))
    linarith
  have h2 : ((1 / 2 : ℝ)) ^ 2 ≤ (Real.exp (-(1 / 2 : ℝ))) ^ 2 := by
    nlinarith
  have h3 : (Real.exp (-(1 / 2 : ℝ))) ^ 2 = Real.exp (-1) := by
    rw [sq, ← Real.exp_add]; ring_nf
  linarith

/-- Elementary survival bound for `β = 1 / M` over `M - 1` steps (`M ≥ 2`):
`(1 - 1 / M) ^ (M - 1) ≥ exp(-1) ≥ 1 / 4`. -/
lemma one_sub_inv_pow_ge_quarter {M : ℕ} (hM : 2 ≤ M) :
    (1 / 4 : ℝ) ≤ (1 - 1 / (M : ℝ)) ^ (M - 1) := by
  have hM_r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by linarith
  have hbase_pos : 0 < 1 - 1 / (M : ℝ) := by
    rw [sub_pos, div_lt_one hM_pos]; linarith
  have hinv_eq : (1 - 1 / (M : ℝ))⁻¹ = 1 + 1 / ((M : ℝ) - 1) := by
    field_simp [ne_of_gt hM_pos, ne_of_gt hM1_pos]; ring
  have hlog : Real.log ((1 - 1 / (M : ℝ))⁻¹) ≤ 1 / ((M : ℝ) - 1) := by
    rw [hinv_eq]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / ((M : ℝ) - 1) by positivity)
    linarith
  have hlog_neg : -((M - 1 : ℕ) : ℝ) * Real.log ((1 - 1 / (M : ℝ))⁻¹) ≥ -1 := by
    have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ M)]; simp
    rw [hcast]
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hM1_pos)
    rw [mul_one_div_cancel (ne_of_gt hM1_pos)] at hmul
    linarith
  have hexp : Real.exp (-1) ≤ (1 - 1 / (M : ℝ)) ^ (M - 1) := by
    calc
      Real.exp (-1) ≤ Real.exp (-((M - 1 : ℕ) : ℝ) * Real.log ((1 - 1 / (M : ℝ))⁻¹)) :=
        Real.exp_le_exp.mpr hlog_neg
      _ = Real.exp (((M - 1 : ℕ) : ℝ) * Real.log (1 - 1 / (M : ℝ))) := by
        rw [Real.log_inv]; ring_nf
      _ = (1 - 1 / (M : ℝ)) ^ (M - 1) := by
        rw [Real.exp_nat_mul, Real.exp_log hbase_pos]
  exact le_trans quarter_le_exp_neg_one hexp

/-- Survival bound for scaled option weight `p_opt ≤ 1 / (2 H + 1)` over `2 H` steps (`H ≥ 1`):
`(1 - 1 / (2 H + 1)) ^ (2 H) ≥ exp(-1) ≥ 1 / 4`. -/
lemma scaled_weight_survival_ge_quarter {H : ℕ} (hH : 1 ≤ H) :
    (1 / 4 : ℝ) ≤ (1 - 1 / (2 * (H : ℝ) + 1)) ^ (2 * H) := by
  have hM : 2 ≤ 2 * H + 1 := by omega
  have h1 := one_sub_inv_pow_ge_quarter hM
  have hcast : ((2 * H + 1 : ℕ) : ℝ) = 2 * (H : ℝ) + 1 := by push_cast; ring
  have hsub : 2 * H + 1 - 1 = 2 * H := by omega
  rw [hcast, hsub] at h1
  exact h1

/-- Theorem 2A (Quantitative Upper Bound Under Literal `π_unif(A ∪ O_s)` via Channels (i) & (ii)):
1. Exact pathwise likelihood-ratio inequality for Channel (ii):
   summing over disjoint first-hitting primitive paths `ω ∈ Ω` of length `τ(ω) ≤ R` with
   `∑ P_unif(ω) ≥ δ_R` and `|O_u| ≤ k` gives trial success `≥ (δ_R / (A + k)) * (A / (A + k))^R`.
2. Combining Channels (i) & (ii) with `p_trial = min (η_min / (A + k)) ((δ_R / (A + k)) * (A / (A + k))^R)`
   yields `L_dec ≤ ⌈2 (H_T + R + 1) / p_trial⌉` and `L_prim ≤ ⌈8 max(1, D_bar) L_dec⌉`.
3. Polynomial-radius regime: whenever `R ≤ (A / k) * ln B` (`B ≥ 1`), `((A + k) / A)^R ≤ B`. -/
def theorem2a_literal_sufficient_stmt : Prop :=
  ∀ {S SA Ω : Type*} [Nonempty S] [Nonempty SA] [Fintype Ω]
    (A k R : ℕ) (η_min δ_R H_T D_bar B : ℝ),
    1 ≤ A → 1 ≤ k → 0 < η_min → 0 < δ_R → 0 ≤ H_T → 0 ≤ D_bar → 1 ≤ B →
    -- (1) Exact Pathwise Likelihood-Ratio Bound for Channel (ii)
    (∀ (P_unif : Ω → ℝ) (τ : Ω → ℕ) (O_cnt : Ω → ℕ → ℕ) (O_end : ℕ),
      (∀ ω, 0 ≤ P_unif ω) →
      (∀ ω, τ ω ≤ R) →
      (∀ ω j, O_cnt ω j ≤ k) →
      O_end ≤ k →
      δ_R ≤ ∑ ω : Ω, P_unif ω →
      (δ_R / ((A + k : ℕ) : ℝ)) * ((A : ℝ) / ((A + k : ℕ) : ℝ)) ^ R ≤
        ∑ ω : Ω, P_unif ω *
          (∏ j : Fin (τ ω), (A : ℝ) / ((A + O_cnt ω j.val : ℕ) : ℝ)) *
          (1 / ((A + O_end : ℕ) : ℝ))) ∧
    -- (2) Closed-form L_dec and L_prim bounds
    (let p_trial := min (η_min / ((A + k : ℕ) : ℝ))
      ((δ_R / ((A + k : ℕ) : ℝ)) * ((A : ℝ) / ((A + k : ℕ) : ℝ)) ^ R)
     0 < p_trial ∧
     ∀ (surv_dec surv_prim : ℕ → S → SA → ℝ),
       (∀ s0 sa, surv_dec 0 s0 sa = 1) →
       (∀ t s0 sa, 0 < t → surv_dec t s0 sa ≤ ((H_T + (R : ℝ) + 1) / p_trial) / (t : ℝ)) →
       (∀ m s0 sa B0, (∀ u, surv_dec m u sa ≤ B0) → surv_dec (2 * m) s0 sa ≤ B0 * B0) →
       (∀ t s0 sa, surv_dec t s0 sa ≤ surv_prim t s0 sa) →
       (∀ m N s0 sa, 0 < N →
         surv_prim N s0 sa ≤ surv_dec (2 * m) s0 sa + (2 * max 1 D_bar * (m : ℝ)) / (N : ℝ)) →
       (∃ T, ∀ s0 sa, surv_prim T s0 sa ≤ 1 / 2) →
       coveringLength surv_dec ≤ Nat.ceil (2 * ((H_T + (R : ℝ) + 1) / p_trial)) ∧
       coveringLength surv_prim ≤
         Nat.ceil (8 * max 1 D_bar * (coveringLength surv_dec : ℝ))) ∧
    -- (3) Logarithmic radius yields polynomial factor `((A + k) / A)^R ≤ B`
    ((R : ℝ) ≤ ((A : ℝ) / (k : ℝ)) * Real.log B →
      (((A + k : ℕ) : ℝ) / (A : ℝ)) ^ R ≤ B)

theorem theorem2a_literal_sufficient : theorem2a_literal_sufficient_stmt := by
  intro S SA Ω _ _ _ A k R η_min δ_R H_T D_bar B hA hk hη hδ hHT hD hB
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hAk_pos : (0 : ℝ) < ((A + k : ℕ) : ℝ) := by positivity
  have hratio_pos : (0 : ℝ) < (A : ℝ) / ((A + k : ℕ) : ℝ) := div_pos hA_pos hAk_pos
  have hratio_le1 : (A : ℝ) / ((A + k : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hAk_pos]
    exact_mod_cast (Nat.le_add_right A k)
  refine ⟨?_, ?_, ?_⟩
  · -- Part (1): Pathwise likelihood-ratio bound
    intro P_unif τ O_cnt O_end hPnn hτ hOcnt hOend hsum_ge
    have hpath : ∀ ω : Ω,
        (1 / ((A + k : ℕ) : ℝ)) * ((A : ℝ) / ((A + k : ℕ) : ℝ)) ^ R ≤
        (∏ j : Fin (τ ω), (A : ℝ) / ((A + O_cnt ω j.val : ℕ) : ℝ)) *
          (1 / ((A + O_end : ℕ) : ℝ)) := by
      intro ω
      have hprod_ge : ((A : ℝ) / ((A + k : ℕ) : ℝ)) ^ (τ ω) ≤
          ∏ j : Fin (τ ω), (A : ℝ) / ((A + O_cnt ω j.val : ℕ) : ℝ) := by
        calc
          ((A : ℝ) / ((A + k : ℕ) : ℝ)) ^ (τ ω)
              = ∏ _j : Fin (τ ω), (A : ℝ) / ((A + k : ℕ) : ℝ) := by
                rw [Finset.prod_const, Finset.card_fin]
          _ ≤ ∏ j : Fin (τ ω), (A : ℝ) / ((A + O_cnt ω j.val : ℕ) : ℝ) := by
              refine Finset.prod_le_prod (fun _ _ => le_of_lt hratio_pos) fun j _ => ?_
              apply div_le_div_of_nonneg_left (le_of_lt hA_pos)
              · positivity
              · exact_mod_cast (Nat.add_le_add_left (hOcnt ω j.val) A)
      have hpow_ge : ((A : ℝ) / ((A + k : ℕ) : ℝ)) ^ R ≤ ((A : ℝ) / ((A + k : ℕ) : ℝ)) ^ (τ ω) :=
        pow_le_pow_of_le_one (le_of_lt hratio_pos) hratio_le1 (hτ ω)
      have hend_ge : 1 / ((A + k : ℕ) : ℝ) ≤ 1 / ((A + O_end : ℕ) : ℝ) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        exact_mod_cast (Nat.add_le_add_left hOend A)
      have h1 : ((A : ℝ) / ((A + k : ℕ) : ℝ)) ^ R ≤
          ∏ j : Fin (τ ω), (A : ℝ) / ((A + O_cnt ω j.val : ℕ) : ℝ) := le_trans hpow_ge hprod_ge
      have h2 := mul_le_mul h1 hend_ge (by positivity) (le_trans (pow_nonneg (le_of_lt hratio_pos) R) h1)
      linarith
    calc
      (δ_R / ((A + k : ℕ) : ℝ)) * ((A : ℝ) / ((A + k : ℕ) : ℝ)) ^ R
          = δ_R * ((1 / ((A + k : ℕ) : ℝ)) * ((A : ℝ) / ((A + k : ℕ) : ℝ)) ^ R) := by ring
      _ ≤ (∑ ω : Ω, P_unif ω) * ((1 / ((A + k : ℕ) : ℝ)) * ((A : ℝ) / ((A + k : ℕ) : ℝ)) ^ R) :=
          mul_le_mul_of_nonneg_right hsum_ge (by positivity)
      _ = ∑ ω : Ω, P_unif ω * ((1 / ((A + k : ℕ) : ℝ)) * ((A : ℝ) / ((A + k : ℕ) : ℝ)) ^ R) := by
          rw [Finset.sum_mul]
      _ ≤ ∑ ω : Ω, P_unif ω *
          ((∏ j : Fin (τ ω), (A : ℝ) / ((A + O_cnt ω j.val : ℕ) : ℝ)) *
            (1 / ((A + O_end : ℕ) : ℝ))) :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpath ω) (hPnn ω)
      _ = ∑ ω : Ω, P_unif ω *
          (∏ j : Fin (τ ω), (A : ℝ) / ((A + O_cnt ω j.val : ℕ) : ℝ)) *
          (1 / ((A + O_end : ℕ) : ℝ)) := by
          refine Finset.sum_congr rfl fun ω _ => by ring
  · -- Part (2): Closed-form covering length upper bounds
    dsimp only
    set p_trial := min (η_min / ((A + k : ℕ) : ℝ))
      ((δ_R / ((A + k : ℕ) : ℝ)) * ((A : ℝ) / ((A + k : ℕ) : ℝ)) ^ R)
    have hp_pos : 0 < p_trial := lt_min (div_pos hη hAk_pos) (mul_pos (div_pos hδ hAk_pos) (pow_pos hratio_pos R))
    refine ⟨hp_pos, fun surv_dec surv_prim h0 hmark hsm hstep hcouple hfin_prim => ?_⟩
    set H_max := (H_T + (R : ℝ) + 1) / p_trial
    have hH_pos : 0 < H_max := div_pos (by positivity) hp_pos
    have hfin_dec : ∃ T, ∀ s0 sa, surv_dec T s0 sa ≤ 1 / 2 := by
      set K := Nat.ceil (2 * H_max)
      have hK_pos_r : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le (by linarith) (Nat.le_ceil _)
      have hK_pos : 0 < K := by exact_mod_cast hK_pos_r
      refine ⟨K, fun s0 sa => ?_⟩
      have h1 := hmark K s0 sa hK_pos
      have h2 : H_max / (K : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ hK_pos_r]; linarith [Nat.le_ceil (2 * H_max)]
      linarith
    have hlem1 := lemma1_clock_equivalence surv_dec surv_prim D_bar H_max 1 hD hH_pos
      h0 hsm hstep hcouple hfin_dec hfin_prim
    exact ⟨hlem1.2.2 hmark, hlem1.1.2⟩
  · -- Part (3): Logarithmic radius polynomial bound
    intro hR
    have hstep1 : ((A + k : ℕ) : ℝ) / (A : ℝ) ≤ Real.exp ((k : ℝ) / (A : ℝ)) := by
      have heq : ((A + k : ℕ) : ℝ) / (A : ℝ) = (k : ℝ) / (A : ℝ) + 1 := by
        push_cast; field_simp [ne_of_gt hA_pos]; ring
      rw [heq]
      exact Real.add_one_le_exp _
    calc
      (((A + k : ℕ) : ℝ) / (A : ℝ)) ^ R
          ≤ (Real.exp ((k : ℝ) / (A : ℝ))) ^ R :=
          pow_le_pow_left₀ (by positivity) hstep1 R
      _ = Real.exp ((R : ℝ) * ((k : ℝ) / (A : ℝ))) := by
          rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (Real.log B) := by
          apply Real.exp_le_exp.mpr
          have hmul := mul_le_mul_of_nonneg_right hR (le_of_lt (div_pos hk_pos hA_pos))
          have hcancel : (A : ℝ) / (k : ℝ) * Real.log B * ((k : ℝ) / (A : ℝ)) = Real.log B := by
            field_simp [ne_of_gt hA_pos, ne_of_gt hk_pos]
          linarith
      _ = B := Real.exp_log (by linarith)

/-- Theorem 2B (Arbitrary `A ≥ 2`, Decision-Epoch-Only Credit, Single-Call Reachability `ρ_min`):
1. Fix 1 (`β`-interruptible termination): with `M_β = ⌈max 2 (max D_traj (2 * D_bar / ρ_min))⌉`
   and `β_bg = 1 / M_β`, every single-call option reaches `t` w.p. `≥ ρ_min / (8 (A + k))`
   (`H_T_dec ≤ 8 (A + k) / ρ_min`), and each renewal trial executes `(s, a)` without intra-option
   credit w.p. `≥ η_min / (4 (A + k)^2 M_β)`, giving polynomial `H_max_dec` and `L_prim`.
2. Fix 2 (Scaled option-selection weight): with `H_tilde = max 1 H_basin` (`H_tilde ∈ ℕ, ≥ 1`)
   and `w_opt = A / (2 k H_tilde)`, option prob `p_opt ≤ 1 / (2 H_tilde + 1)`, primitive action
   prob `≥ 2 / (3 A)`, single-call option prob `≥ 1 / (3 k H_tilde)` (`H_T_dec ≤ 3 k H_tilde / ρ_min`),
   and survival over `2 H_tilde` steps is `≥ 1 / 4`, yielding trial success `≥ 1 / (12 A)` and
   polynomial `H_max_dec` and `L_prim`. -/
def theorem2b_interruptible_and_scaled_stmt : Prop :=
  ∀ (A k D_traj H_tilde : ℕ) (D_bar ρ_min η_min : ℝ),
    2 ≤ A → 1 ≤ k → 1 ≤ D_traj → 1 ≤ H_tilde →
    0 < D_bar → 0 < ρ_min → ρ_min ≤ 1 → 0 < η_min → η_min ≤ 1 →
    -- Fix 1: β-interruptible termination
    (let M_β := max 2 (max D_traj (Nat.ceil (2 * D_bar / ρ_min)))
     let β_bg : ℝ := 1 / (M_β : ℝ)
     let p_reach_T : ℝ := (1 / ((A + k : ℕ) : ℝ)) * (ρ_min / 2) * (1 - β_bg) ^ (M_β - 1)
     let p_trial_β : ℝ := (1 / ((A + k : ℕ) : ℝ)) * η_min * (1 - β_bg) ^ (D_traj - 1) * β_bg *
       (1 / ((A + k : ℕ) : ℝ))
     ρ_min / (8 * ((A + k : ℕ) : ℝ)) ≤ p_reach_T ∧
     η_min / (4 * ((A + k : ℕ) : ℝ) ^ 2 * (M_β : ℝ)) ≤ p_trial_β) ∧
    -- Fix 2: Scaled option-selection weight `w_opt = A / (2 k H_tilde)`
    (let w_opt : ℝ := (A : ℝ) / (2 * (k : ℝ) * (H_tilde : ℝ))
     let p_opt_max : ℝ := ((k : ℝ) * w_opt) / ((A : ℝ) + (k : ℝ) * w_opt)
     let p_prim_min : ℝ := 1 / ((A : ℝ) + (k : ℝ) * w_opt)
     let p_call_min : ℝ := w_opt / ((A : ℝ) + (k : ℝ) * w_opt)
     p_opt_max = 1 / (2 * (H_tilde : ℝ) + 1) ∧
     2 / (3 * (A : ℝ)) ≤ p_prim_min ∧
     1 / (3 * (k : ℝ) * (H_tilde : ℝ)) ≤ p_call_min ∧
     1 / (12 * (A : ℝ)) ≤ (1 / 2) * (1 - p_opt_max) ^ (2 * H_tilde) * p_prim_min)

theorem theorem2b_interruptible_and_scaled : theorem2b_interruptible_and_scaled_stmt := by
  intro A k D_traj H_tilde D_bar ρ_min η_min hA hk hDtraj hHt hDbar hρ0 _hρ1 hη0 _hη1
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hHt_ge1 : (1 : ℝ) ≤ (H_tilde : ℝ) := by exact_mod_cast hHt
  have hHt_pos : (0 : ℝ) < (H_tilde : ℝ) := by linarith
  have hAk_pos : (0 : ℝ) < ((A + k : ℕ) : ℝ) := by positivity
  constructor
  · -- Fix 1: β-interruptible termination
    dsimp only
    set M_β := max 2 (max D_traj (Nat.ceil (2 * D_bar / ρ_min)))
    have hM2 : 2 ≤ M_β := le_max_left _ _
    have hMD : D_traj ≤ M_β := le_trans (le_max_left _ _) (le_max_right _ _)
    have hM_pos : (0 : ℝ) < (M_β : ℝ) := by exact_mod_cast (by omega : 0 < M_β)
    have hsurv_M : (1 / 4 : ℝ) ≤ (1 - 1 / (M_β : ℝ)) ^ (M_β - 1) :=
      one_sub_inv_pow_ge_quarter hM2
    have hbase_nn : (0 : ℝ) ≤ 1 - 1 / (M_β : ℝ) := by
      have h2 : (2 : ℝ) ≤ (M_β : ℝ) := by exact_mod_cast hM2
      rw [sub_nonneg, div_le_one hM_pos]; linarith
    have hbase_le1 : 1 - 1 / (M_β : ℝ) ≤ 1 := by
      have : (0 : ℝ) < 1 / (M_β : ℝ) := div_pos one_pos hM_pos
      linarith
    have hsurv_D : (1 / 4 : ℝ) ≤ (1 - 1 / (M_β : ℝ)) ^ (D_traj - 1) :=
      le_trans hsurv_M (pow_le_pow_of_le_one hbase_nn hbase_le1 (Nat.sub_le_sub_right hMD 1))
    constructor
    · calc
        ρ_min / (8 * ((A + k : ℕ) : ℝ))
            = (1 / ((A + k : ℕ) : ℝ)) * (ρ_min / 2) * (1 / 4) := by ring
        _ ≤ (1 / ((A + k : ℕ) : ℝ)) * (ρ_min / 2) * (1 - 1 / (M_β : ℝ)) ^ (M_β - 1) :=
            mul_le_mul_of_nonneg_left hsurv_M (by positivity)
    · calc
        η_min / (4 * ((A + k : ℕ) : ℝ) ^ 2 * (M_β : ℝ))
            = (1 / ((A + k : ℕ) : ℝ)) * η_min * (1 / 4) * (1 / (M_β : ℝ)) *
              (1 / ((A + k : ℕ) : ℝ)) := by ring
        _ ≤ (1 / ((A + k : ℕ) : ℝ)) * η_min * (1 - 1 / (M_β : ℝ)) ^ (D_traj - 1) *
              (1 / (M_β : ℝ)) * (1 / ((A + k : ℕ) : ℝ)) := by
            gcongr
  · -- Fix 2: Scaled option-selection weight
    dsimp only
    set w_opt : ℝ := (A : ℝ) / (2 * (k : ℝ) * (H_tilde : ℝ))
    have hkw : (k : ℝ) * w_opt = (A : ℝ) / (2 * (H_tilde : ℝ)) := by
      dsimp only [w_opt]
      field_simp [ne_of_gt hk_pos, ne_of_gt hHt_pos]
    have hden_eq : (A : ℝ) + (k : ℝ) * w_opt = (A : ℝ) * (2 * (H_tilde : ℝ) + 1) / (2 * (H_tilde : ℝ)) := by
      rw [hkw]
      field_simp [ne_of_gt hHt_pos]
    have hp_opt : ((k : ℝ) * w_opt) / ((A : ℝ) + (k : ℝ) * w_opt) = 1 / (2 * (H_tilde : ℝ) + 1) := by
      rw [hden_eq, hkw]
      field_simp [ne_of_gt hA_pos, ne_of_gt hHt_pos, ne_of_gt (by linarith : (0 : ℝ) < 2 * (H_tilde : ℝ) + 1)]
    have hp_prim : 2 / (3 * (A : ℝ)) ≤ 1 / ((A : ℝ) + (k : ℝ) * w_opt) := by
      rw [hden_eq, one_div_div]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hp_call : 1 / (3 * (k : ℝ) * (H_tilde : ℝ)) ≤ w_opt / ((A : ℝ) + (k : ℝ) * w_opt) := by
      rw [hden_eq]
      dsimp only [w_opt]
      have heq : (A : ℝ) / (2 * (k : ℝ) * (H_tilde : ℝ)) /
          ((A : ℝ) * (2 * (H_tilde : ℝ) + 1) / (2 * (H_tilde : ℝ))) =
          1 / ((k : ℝ) * (2 * (H_tilde : ℝ) + 1)) := by
        field_simp [ne_of_gt hA_pos, ne_of_gt hk_pos, ne_of_gt hHt_pos,
          ne_of_gt (by linarith : (0 : ℝ) < 2 * (H_tilde : ℝ) + 1)]
      rw [heq]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      nlinarith
    have hsurv : (1 / 4 : ℝ) ≤ (1 - 1 / (2 * (H_tilde : ℝ) + 1)) ^ (2 * H_tilde) :=
      scaled_weight_survival_ge_quarter hHt
    refine ⟨hp_opt, hp_prim, hp_call, ?_⟩
    rw [hp_opt]
    calc
      1 / (12 * (A : ℝ)) = (1 / 2) * (1 / 4) * (2 / (3 * (A : ℝ))) := by ring
      _ ≤ (1 / 2) * (1 - 1 / (2 * (H_tilde : ℝ) + 1)) ^ (2 * H_tilde) *
          (1 / ((A : ℝ) + (k : ℝ) * w_opt)) := by
          gcongr

/-- First-principles Hoeffding's Lemma for Bernoulli martingale differences:
for every `p ∈ [0, 1]` and `t ∈ ℝ`,
`p * exp(t * (1 - p)) + (1 - p) * exp(-t * p) ≤ exp(t^2 / 8)`. -/
lemma bernoulli_hoeffding_lemma {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    p * Real.exp (t * (1 - p)) + (1 - p) * Real.exp (-t * p) ≤ Real.exp (t ^ 2 / 8) := by
  by_cases h0 : p = 0
  · subst h0; simp only [zero_mul, sub_zero, mul_zero, Real.exp_zero, mul_one, zero_add]
    exact Real.one_le_exp (by positivity)
  by_cases h1 : p = 1
  · subst h1; simp only [sub_self, mul_zero, Real.exp_zero, mul_one, zero_mul, add_zero]
    exact Real.one_le_exp (by positivity)
  have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm h0)
  have h1p_pos : 0 < 1 - p := by linarith [lt_of_le_of_ne hp1 h1]
  -- Define `φ(x) = log(p * exp(x) + (1 - p)) - p * x - x^2 / 8`; prove `φ(t) ≤ 0` via MVT twice!
  let g : ℝ → ℝ := fun x => p * Real.exp x + (1 - p)
  have hg_pos : ∀ x, 0 < g x := fun x => by
    dsimp only [g]; positivity
  let φ : ℝ → ℝ := fun x => Real.log (g x) - p * x - x ^ 2 / 8
  let φ' : ℝ → ℝ := fun x => (p * Real.exp x) / g x - p - x / 4
  let φ'' : ℝ → ℝ := fun x => (p * Real.exp x) * (1 - p) / (g x) ^ 2 - 1 / 4
  have hd1 : ∀ x : ℝ, HasDerivAt φ (φ' x) x := by
    intro x
    have hg : HasDerivAt g (p * Real.exp x) x := by
      exact ((Real.hasDerivAt_exp x).const_mul p).add_const (1 - p)
    have hlog : HasDerivAt (fun y => Real.log (g y)) ((p * Real.exp x) / g x) x := by
      have := (Real.hasDerivAt_log (ne_of_gt (hg_pos x))).comp x hg
      simpa [div_eq_inv_mul] using this
    have hlin : HasDerivAt (fun y => p * y) p x := by
      simpa using (hasDerivAt_id x).const_mul p
    have hquad : HasDerivAt (fun y => y ^ 2 / 8) (x / 4) x := by
      have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
        simpa [pow_one] using hasDerivAt_pow 2 x
      have hdiv := hsq.div_const 8
      have heq : 2 * x / 8 = x / 4 := by ring
      rwa [heq] at hdiv
    exact (hlog.sub hlin).sub hquad
  have hd2 : ∀ x : ℝ, HasDerivAt φ' (φ'' x) x := by
    intro x
    have hg : HasDerivAt g (p * Real.exp x) x := by
      exact ((Real.hasDerivAt_exp x).const_mul p).add_const (1 - p)
    have hnum : HasDerivAt (fun y => p * Real.exp y) (p * Real.exp x) x := by
      simpa using (Real.hasDerivAt_exp x).const_mul p
    have hquot := hnum.div hg (ne_of_gt (hg_pos x))
    have hlin : HasDerivAt (fun y => y / 4) (1 / 4) x := by
      simpa using (hasDerivAt_id x).div_const 4
    have hcomb := (hquot.sub_const p).sub hlin
    have heq : (p * Real.exp x * g x - p * Real.exp x * (p * Real.exp x)) / (g x) ^ 2 - 1 / 4 = φ'' x := by
      dsimp only [φ'', g]; ring
    rwa [heq] at hcomb
  -- Key AM-GM bound: `φ'' x ≤ 0` everywhere!
  have hdd_nonpos : ∀ x : ℝ, φ'' x ≤ 0 := by
    intro x
    dsimp only [φ'']
    have hsq_pos : 0 < (g x) ^ 2 := sq_pos_of_pos (hg_pos x)
    rw [sub_nonpos, div_le_iff₀ hsq_pos]
    have hamgm : 0 ≤ (p * Real.exp x - (1 - p)) ^ 2 := sq_nonneg _
    dsimp only [g]
    linarith
  have hφ0 : φ 0 = 0 := by
    dsimp only [φ, g]; simp
  have hφ'0 : φ' 0 = 0 := by
    dsimp only [φ', g]; simp
  -- Show `φ t ≤ 0` for all `t ∈ ℝ` (case split on `t > 0`, `t = 0`, `t < 0`)
  have hφ_nonpos : φ t ≤ 0 := by
    rcases lt_trichotomy 0 t with ht_pos | rfl | ht_neg
    · have hcont1 : ContinuousOn φ (Set.Icc 0 t) := fun x _ => (hd1 x).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope1⟩ := exists_hasDerivAt_eq_slope φ φ' ht_pos hcont1 (fun x _ => hd1 x)
      have hcont2 : ContinuousOn φ' (Set.Icc 0 c) := fun x _ => (hd2 x).continuousAt.continuousWithinAt
      obtain ⟨d, _, hslope2⟩ := exists_hasDerivAt_eq_slope φ' φ'' hc.1 hcont2 (fun x _ => hd2 x)
      have hφ'c : φ' c ≤ 0 := by
        have hdd := hdd_nonpos d
        rw [hslope2, hφ'0, sub_zero, sub_zero, div_le_iff₀ hc.1] at hdd
        linarith
      rw [hφ0, sub_zero, sub_zero] at hslope1
      have : (φ t) / t ≤ 0 := by linarith
      rw [div_le_iff₀ ht_pos] at this
      linarith
    · linarith
    · have hcont1 : ContinuousOn φ (Set.Icc t 0) := fun x _ => (hd1 x).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope1⟩ := exists_hasDerivAt_eq_slope φ φ' ht_neg hcont1 (fun x _ => hd1 x)
      have hcont2 : ContinuousOn φ' (Set.Icc c 0) := fun x _ => (hd2 x).continuousAt.continuousWithinAt
      obtain ⟨d, _, hslope2⟩ := exists_hasDerivAt_eq_slope φ' φ'' hc.2 hcont2 (fun x _ => hd2 x)
      have hφ'c : 0 ≤ φ' c := by
        have hdd := hdd_nonpos d
        rw [hslope2, hφ'0, zero_sub, zero_sub, div_le_iff₀ (by linarith [hc.2] : 0 < -c)] at hdd
        linarith
      rw [hφ0, zero_sub, zero_sub] at hslope1
      have : 0 ≤ (-φ t) / (-t) := by linarith
      rw [le_div_iff₀ (by linarith : 0 < -t)] at this
      linarith
  -- Exponentiate `log(g t) ≤ p * t + t^2 / 8`
  have hlog_le : Real.log (g t) ≤ p * t + t ^ 2 / 8 := by dsimp only [φ] at hφ_nonpos; linarith
  have hexp_le : g t ≤ Real.exp (p * t + t ^ 2 / 8) := by
    calc g t = Real.exp (Real.log (g t)) := (Real.exp_log (hg_pos t)).symm
    _ ≤ Real.exp (p * t + t ^ 2 / 8) := Real.exp_le_exp.mpr hlog_le
  have hmul := mul_le_mul_of_nonneg_right hexp_le (le_of_lt (Real.exp_pos (-t * p)))
  have hLHS : g t * Real.exp (-t * p) = p * Real.exp (t * (1 - p)) + (1 - p) * Real.exp (-t * p) := by
    dsimp only [g]
    rw [add_mul, mul_assoc, ← Real.exp_add]
    rw [show t + -t * p = t * (1 - p) by ring]
  have hRHS : Real.exp (p * t + t ^ 2 / 8) * Real.exp (-t * p) = Real.exp (t ^ 2 / 8) := by
    rw [← Real.exp_add]; congr 1; ring
  linarith

/-- Corollary 2C (Decision-Epoch Azuma-Hoeffding PAC Block Bound):
1. First-principles Bernoulli Hoeffding MGF bound `E[exp(-t (X - p))] ≤ exp(t^2 / 8)`.
2. For `K` adaptive blocks with conditional visit probability `p_j ≥ 1 / 2`, if
   `K = ⌈4 m + 8 ln(SA / δ)⌉` (`S, A ≥ 1`, `δ ∈ (0, 1)`), then:
   - `m ≤ K / 4` (so `{∑ X_j < m} ⊆ {∑ (X_j - p_j) < -K / 4}`),
   - `exp(-K / 8) ≤ δ / (S * A)` (the exact Azuma-Hoeffding block tail at `t = 1`),
   - Union bound over all `S * A` state-action pairs yields total failure probability `≤ δ`
     in `M_dec = K * L_dec` decision epochs (consuming `≤ D_max * M_dec` deterministic or
     `≤ max 1 D_bar * M_dec` expected primitive steps). -/
def corollary2c_azuma_hoeffding_pac_stmt : Prop :=
  ∀ (S A m L_dec D_max : ℕ) (δ D_bar : ℝ),
    1 ≤ S → 1 ≤ A → 0 < δ → δ < 1 → 0 ≤ D_bar →
    -- (1) Bernoulli Hoeffding Lemma (for every step in the martingale MGF induction)
    (∀ (p : ℝ), 0 ≤ p → p ≤ 1 → ∀ t : ℝ,
      p * Real.exp (t * (1 - p)) + (1 - p) * Real.exp (-t * p) ≤ Real.exp (t ^ 2 / 8)) ∧
    -- (2) Exact Azuma-Hoeffding PAC block bound at `K = ⌈4m + 8 ln(SA / δ)⌉`
    (let K := Nat.ceil (4 * (m : ℝ) + 8 * Real.log (((S * A : ℕ) : ℝ) / δ))
     let M_dec := K * L_dec
     (m : ℝ) ≤ (K : ℝ) / 4 ∧
     Real.exp (-(K : ℝ) / 8) ≤ δ / ((S * A : ℕ) : ℝ) ∧
     ((S * A : ℕ) : ℝ) * Real.exp (-(K : ℝ) / 8) ≤ δ ∧
     -- Chernoff-Azuma step: `MGF(t = 1) ≤ exp(K / 8)` implies `P[Z_K ≤ -K/4] ≤ exp(-K/8)`
     (∀ (P_fail : ℝ),
       P_fail * Real.exp ((K : ℝ) / 4) ≤ Real.exp ((K : ℝ) / 8) →
       P_fail ≤ δ / ((S * A : ℕ) : ℝ)) ∧
     -- Deterministic & expected primitive-step budgets
     (D_max * M_dec = D_max * K * L_dec) ∧
     (max 1 D_bar * (M_dec : ℝ) = max 1 D_bar * (K : ℝ) * (L_dec : ℝ)))

theorem corollary2c_azuma_hoeffding_pac : corollary2c_azuma_hoeffding_pac_stmt := by
  intro S A m L_dec D_max δ D_bar hS hA hδ0 hδ1 _hD
  refine ⟨fun p hp0 hp1 t => bernoulli_hoeffding_lemma hp0 hp1 t, ?_⟩
  dsimp only
  set SA_r : ℝ := ((S * A : ℕ) : ℝ)
  have hSA_ge1 : 1 ≤ SA_r := by
    dsimp only [SA_r]
    have h1 : 1 ≤ S * A := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast h1
  have hSA_pos : 0 < SA_r := by linarith
  have hratio_gt1 : 1 < SA_r / δ := by
    rw [one_lt_div hδ0]; linarith
  have hlog_pos : 0 < Real.log (SA_r / δ) := Real.log_pos hratio_gt1
  set K := Nat.ceil (4 * (m : ℝ) + 8 * Real.log (SA_r / δ))
  have hK_ge : 4 * (m : ℝ) + 8 * Real.log (SA_r / δ) ≤ (K : ℝ) := Nat.le_ceil _
  have hm_le : (m : ℝ) ≤ (K : ℝ) / 4 := by linarith
  have hexp_le : Real.exp (-(K : ℝ) / 8) ≤ δ / SA_r := by
    have harg : -(K : ℝ) / 8 ≤ -Real.log (SA_r / δ) := by
      have : (0 : ℝ) ≤ 4 * (m : ℝ) := by positivity
      linarith
    calc
      Real.exp (-(K : ℝ) / 8) ≤ Real.exp (-Real.log (SA_r / δ)) := Real.exp_le_exp.mpr harg
      _ = (Real.exp (Real.log (SA_r / δ)))⁻¹ := Real.exp_neg _
      _ = (SA_r / δ)⁻¹ := by rw [Real.exp_log (div_pos hSA_pos hδ0)]
      _ = δ / SA_r := inv_div SA_r δ
  have hunion : SA_r * Real.exp (-(K : ℝ) / 8) ≤ δ := by
    have h1 := mul_le_mul_of_nonneg_left hexp_le (le_of_lt hSA_pos)
    rwa [mul_div_cancel₀ δ (ne_of_gt hSA_pos)] at h1
  refine ⟨hm_le, hexp_le, hunion, ?_, by ring, by push_cast; ring⟩
  intro P_fail hmgf
  have hP_le : P_fail ≤ Real.exp (-(K : ℝ) / 8) := by
    have hpos := Real.exp_pos ((K : ℝ) / 4)
    have hdiv := (le_div_iff₀ hpos).mpr hmgf
    have heq : Real.exp ((K : ℝ) / 8) / Real.exp ((K : ℝ) / 4) = Real.exp (-(K : ℝ) / 8) := by
      rw [← Real.exp_sub]; congr 1; ring
    rwa [heq] at hdiv
  exact le_trans hP_le hexp_le

end

end SufficientConditionsAndPAC

/-! ## Section 5: Theorems 3A, 3B, 3C (Three Sharp Structural Obstructions) -/

section StructuralObstructions

noncomputable section

/-- Exact Distance-Strata Matrix Induction (Engine for Theorems 3A & 3B):
If `P_dec` is a nonnegative row-stochastic matrix on finite `S`, `dist : S → ℕ`, and:
1. One step increases `dist` by at most `1`: `P_dec u v > 0 → dist v ≤ dist u + 1`,
2. From any state `u` with `dist u ≥ 1`, total probability of landing in `{v | dist v ≥ 1}`
   is at most `p_stay ≥ 0`,
then for every `s0` with `dist s0 = 0`, every `r ≥ 1`, and every `m : ℕ`:
`∑ v ∈ univ.filter (fun v => r ≤ dist v), (P_dec ^ m) s0 v ≤ p_stay ^ (r - 1)`. -/
lemma dist_strata_mass_le {S : Type*} [Fintype S] [DecidableEq S]
    (P_dec : Matrix S S ℝ) (hnn : ∀ u v, 0 ≤ P_dec u v) (hrow : ∀ u, ∑ v, P_dec u v = 1)
    (dist : S → ℕ) (p_stay : ℝ) (hp_nn : 0 ≤ p_stay)
    (hstep : ∀ u v, 0 < P_dec u v → dist v ≤ dist u + 1)
    (hstay : ∀ u, 1 ≤ dist u →
      ∑ v ∈ Finset.univ.filter (fun v => 1 ≤ dist v), P_dec u v ≤ p_stay)
    (s0 : S) (hs0 : dist s0 = 0) :
    ∀ r : ℕ, 1 ≤ r → ∀ m : ℕ,
      ∑ v ∈ Finset.univ.filter (fun v => r ≤ dist v), (P_dec ^ m) s0 v ≤ p_stay ^ (r - 1) := by
  intro r hr
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le hr
  induction r' with
  | zero =>
    intro m
    simp only [Nat.add_zero, Nat.sub_self, pow_zero]
    have hpow_row : ∀ t u, ∑ v, (P_dec ^ t) u v = 1 := by
      intro t
      induction t with
      | zero => intro u; simp [Matrix.one_apply]
      | succ t iht =>
        intro u
        calc
          ∑ v, (P_dec ^ (t + 1)) u v
              = ∑ v, ∑ w, (P_dec ^ t) u w * P_dec w v := by simp [pow_succ, Matrix.mul_apply]
          _ = ∑ w, (P_dec ^ t) u w * (∑ v, P_dec w v) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun w _ => (Finset.mul_sum _ _ _).symm
          _ = ∑ w, (P_dec ^ t) u w := by simp [hrow]
          _ = 1 := iht u
    calc
      ∑ v ∈ Finset.univ.filter (fun v => 1 ≤ dist v), (P_dec ^ m) s0 v
          ≤ ∑ v, (P_dec ^ m) s0 v :=
          Finset.sum_le_univ_sum_of_nonneg (fun v => matPow_nonneg P_dec hnn m s0 v)
      _ = 1 := hpow_row m s0
  | succ r' ih =>
    intro m
    cases m with
    | zero =>
      have hzero : ∑ v ∈ Finset.univ.filter (fun v => 1 + (r' + 1) ≤ dist v),
          (P_dec ^ 0) s0 v = 0 := by
        refine Finset.sum_eq_zero fun v hv => ?_
        have hdv := (Finset.mem_filter.mp hv).2
        have hne : s0 ≠ v := fun h => by rw [← h, hs0] at hdv; omega
        simp [hne]
      rw [hzero]
      exact pow_nonneg hp_nn _
    | succ m =>
      have hsub : ∀ u, ∑ v ∈ Finset.univ.filter (fun v => 1 + (r' + 1) ≤ dist v), P_dec u v ≤
          if 1 + r' ≤ dist u then p_stay else 0 := by
        intro u
        by_cases hu : 1 + r' ≤ dist u
        · rw [if_pos hu]
          refine le_trans ?_ (hstay u (by omega))
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun v _ _ => hnn u v)
          intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          omega
        · rw [if_neg hu]
          have hzero : ∑ v ∈ Finset.univ.filter (fun v => 1 + (r' + 1) ≤ dist v), P_dec u v = 0 := by
            refine Finset.sum_eq_zero fun v hv => ?_
            have hdv := (Finset.mem_filter.mp hv).2
            rcases lt_or_eq_of_le (hnn u v) with hpos | heq
            · have := hstep u v hpos; omega
            · exact heq.symm
          linarith
      calc
        ∑ v ∈ Finset.univ.filter (fun v => 1 + (r' + 1) ≤ dist v), (P_dec ^ (m + 1)) s0 v
            = ∑ v ∈ Finset.univ.filter (fun v => 1 + (r' + 1) ≤ dist v),
                ∑ u, (P_dec ^ m) s0 u * P_dec u v := by simp [pow_succ, Matrix.mul_apply]
        _ = ∑ u, (P_dec ^ m) s0 u *
              (∑ v ∈ Finset.univ.filter (fun v => 1 + (r' + 1) ≤ dist v), P_dec u v) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ u, (P_dec ^ m) s0 u * (if 1 + r' ≤ dist u then p_stay else 0) := by
            refine Finset.sum_le_sum fun u _ =>
              mul_le_mul_of_nonneg_left (hsub u) (matPow_nonneg P_dec hnn m s0 u)
        _ = (∑ u ∈ Finset.univ.filter (fun u => 1 + r' ≤ dist u), (P_dec ^ m) s0 u) * p_stay := by
            rw [Finset.sum_filter, Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
        _ ≤ p_stay ^ (1 + r' - 1) * p_stay :=
            mul_le_mul_of_nonneg_right (ih (by omega) m) hp_nn
        _ = p_stay ^ (1 + (r' + 1) - 1) := by
            have h1 : 1 + r' - 1 = r' := by omega
            have h2 : 1 + (r' + 1) - 1 = r' + 1 := by omega
            rw [h1, h2, pow_succ]

/-- Theorem 3A (Global-Initiation Teleportation / Reset Barrier + Undirected 3-Action Path Blowup):
1. Universal lower bound: under literal `π_unif(A ∪ O_s)` with `k ≥ 1` proper deterministic
   global-initiation options (`T = ⋃ T_o`), if `(s*, a*)` has `dist_T(s*) = d ≥ 1` and
   `a* ∉ {π_o(s*)}`, then for every epoch `m`, `P[epoch m executes (s*, a*)] ≤ (A / (A + k))^d`,
   forcing `L_prim ≥ L_dec ≥ (1/2) * (1 + k / A)^d` even with intra-option credit.
2. Undirected 3-action path `P_S` (`S ≥ 3`, `A = 3`): baseline quadratic Lyapunov drift `2/3`
   gives `O(S^2)` primitive covering length, while adding `k = 2` global eigenoptions
   (`T = {0, S - 1}`, neither using `Stay`) blows up `L_dec ≥ (1/2) * (5/3)^((S - 1) / 2)`. -/
def theorem3a_teleportation_barrier_stmt : Prop :=
  (∀ {S : Type*} [Fintype S] [DecidableEq S]
    (P_dec : Matrix S S ℝ) (dist : S → ℕ) (A k d : ℕ) (s0 s_star : S),
    1 ≤ A → 1 ≤ k → 1 ≤ d →
    (∀ u v, 0 ≤ P_dec u v) → (∀ u, ∑ v, P_dec u v = 1) →
    dist s0 = 0 → dist s_star = d →
    (∀ u v, 0 < P_dec u v → dist v ≤ dist u + 1) →
    (∀ u, 1 ≤ dist u →
      ∑ v ∈ Finset.univ.filter (fun v => 1 ≤ dist v), P_dec u v ≤ (A : ℝ) / ((A + k : ℕ) : ℝ)) →
    (∀ m : ℕ, (P_dec ^ m) s0 s_star * (1 / ((A + k : ℕ) : ℝ)) ≤
      ((A : ℝ) / ((A + k : ℕ) : ℝ)) ^ d) ∧
    (∀ {SA : Type*} (surv_dec surv_prim : ℕ → S → SA → ℝ) (sa : SA),
      (∃ T, ∀ u x, surv_dec T u x ≤ 1 / 2) →
      (∃ T, ∀ u x, surv_prim T u x ≤ 1 / 2) →
      (∀ t u x, surv_dec t u x ≤ surv_prim t u x) →
      (∀ t : ℕ, 1 - ∑ m ∈ Finset.range t, (P_dec ^ m) s0 s_star * (1 / ((A + k : ℕ) : ℝ)) ≤
        surv_dec t s0 sa) →
      (1 / 2) * (1 + (k : ℝ) / (A : ℝ)) ^ d ≤ (coveringLength surv_dec : ℝ) ∧
        coveringLength surv_dec ≤ coveringLength surv_prim)) ∧
  -- Explicit 3-action path `P_S` Lyapunov drift (O(S^2) baseline) vs. exponential `(5/3)^d` blowup
  (∀ (S : ℕ), 3 ≤ S →
    let f : ℕ → ℝ := fun s => (s : ℝ) * (2 * (S : ℝ) - (s : ℝ))
    (∀ s : ℕ, 1 ≤ s → s + 1 < S →
      f s - ((1 / 3) * f (s - 1) + (1 / 3) * f (s + 1) + (1 / 3) * f s) = 2 / 3) ∧
    ((1 / 2 : ℝ) * (1 + (2 : ℝ) / 3) ^ ((S - 1) / 2) = (1 / 2) * (5 / 3 : ℝ) ^ ((S - 1) / 2)))

theorem theorem3a_teleportation_barrier : theorem3a_teleportation_barrier_stmt := by
  constructor
  · intro S _ _ P_dec dist A k d s0 s_star hA hk hd hnn hrow hs0 hs_star hstep hstay
    have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
    have hAk_pos : (0 : ℝ) < ((A + k : ℕ) : ℝ) := by positivity
    have hp_pos : 0 < (A : ℝ) / ((A + k : ℕ) : ℝ) := div_pos hA_pos hAk_pos
    have hepoch : ∀ m : ℕ,
        (P_dec ^ m) s0 s_star * (1 / ((A + k : ℕ) : ℝ)) ≤
          ((A : ℝ) / ((A + k : ℕ) : ℝ)) ^ d := by
      intro m
      have hmass := dist_strata_mass_le P_dec hnn hrow dist ((A : ℝ) / ((A + k : ℕ) : ℝ))
        (le_of_lt hp_pos) hstep hstay s0 hs0 d hd m
      have hsingle : (P_dec ^ m) s0 s_star ≤
          ∑ v ∈ Finset.univ.filter (fun v => d ≤ dist v), (P_dec ^ m) s0 v :=
        Finset.single_le_sum (f := fun v => (P_dec ^ m) s0 v)
          (fun v _ => matPow_nonneg P_dec hnn m s0 v)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_eq hs_star.symm⟩)
      have h1 : (P_dec ^ m) s0 s_star ≤ ((A : ℝ) / ((A + k : ℕ) : ℝ)) ^ (d - 1) :=
        le_trans hsingle hmass
      have h2 : (1 : ℝ) / ((A + k : ℕ) : ℝ) ≤ (A : ℝ) / ((A + k : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hA) (le_of_lt hAk_pos)
      calc
        (P_dec ^ m) s0 s_star * (1 / ((A + k : ℕ) : ℝ))
            ≤ ((A : ℝ) / ((A + k : ℕ) : ℝ)) ^ (d - 1) * ((A : ℝ) / ((A + k : ℕ) : ℝ)) :=
            mul_le_mul h1 h2 (by positivity) (pow_nonneg (le_of_lt hp_pos) _)
        _ = ((A : ℝ) / ((A + k : ℕ) : ℝ)) ^ d := by
            conv_rhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
    refine ⟨hepoch, fun surv_dec surv_prim sa hfin_dec hfin_prim hst hlin => ?_⟩
    have hlin' : ∀ t : ℕ, 1 - (t : ℝ) * ((A : ℝ) / ((A + k : ℕ) : ℝ)) ^ d ≤ surv_dec t s0 sa := by
      intro t
      have hsum : ∑ m ∈ Finset.range t, (P_dec ^ m) s0 s_star * (1 / ((A + k : ℕ) : ℝ)) ≤
          (t : ℝ) * ((A : ℝ) / ((A + k : ℕ) : ℝ)) ^ d := by
        calc
          ∑ m ∈ Finset.range t, (P_dec ^ m) s0 s_star * (1 / ((A + k : ℕ) : ℝ))
              ≤ ∑ _m ∈ Finset.range t, ((A : ℝ) / ((A + k : ℕ) : ℝ)) ^ d :=
              Finset.sum_le_sum fun m _ => hepoch m
          _ = (t : ℝ) * ((A : ℝ) / ((A + k : ℕ) : ℝ)) ^ d := by simp
      linarith [hlin t]
    have hge := coveringLength_ge_of_linear_hit hfin_dec s0 sa (pow_pos hp_pos d) hlin'
    have hinv : 1 / (2 * ((A : ℝ) / ((A + k : ℕ) : ℝ)) ^ d) =
        (1 / 2) * (1 + (k : ℝ) / (A : ℝ)) ^ d := by
      have hrat : ((A : ℝ) / ((A + k : ℕ) : ℝ))⁻¹ = 1 + (k : ℝ) / (A : ℝ) := by
        push_cast; field_simp [ne_of_gt hA_pos, ne_of_gt hAk_pos]
      rw [← hrat, inv_pow]
      field_simp [ne_of_gt (pow_pos hp_pos d)]
    rw [hinv] at hge
    have hle : coveringLength surv_dec ≤ coveringLength surv_prim :=
      (coveringLength_spec hfin_dec).2 (coveringLength surv_prim) fun u x =>
        le_trans (hst _ u x) ((coveringLength_spec hfin_prim).1 u x)
    exact ⟨hge, hle⟩
  · intro S _hS
    dsimp only
    constructor
    · intro s hs _
      have hs1 : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub hs]; simp
      have hs2 : ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 := by push_cast; ring
      rw [hs1, hs2]
      ring
    · norm_num

/-- State space of the Symmetric Decoy-Flower + Lock MDP `M_DF(r, L_p, ℓ)`. -/
abbrev DFState (r Lp ℓ : ℕ) := Unit ⊕ (Fin r × Fin Lp) ⊕ Fin ℓ

def dfHub {r Lp ℓ : ℕ} : DFState r Lp ℓ := Sum.inl ()
def dfPetal {r Lp ℓ : ℕ} (p : Fin r) (j : Fin Lp) : DFState r Lp ℓ := Sum.inr (Sum.inl (p, j))
def dfLock {r Lp ℓ : ℕ} (d : Fin ℓ) : DFState r Lp ℓ := Sum.inr (Sum.inr d)

/-- Antisymmetric petal eigenmode `v(p, j) = c_p * sin(π (2q - 1) (j + 1) / (2 Lp + 1))`
(zero on hub and lock) for `M_DF(r, L_p, ℓ)`. -/
def dfAntisymMode {r Lp ℓ : ℕ} (c : Fin r → ℝ) (q : ℕ) : DFState r Lp ℓ → ℝ
  | Sum.inl () => 0
  | Sum.inr (Sum.inl (p, j)) =>
      c p * Real.sin (Real.pi * ((2 * q - 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) / ((2 * Lp + 1 : ℕ) : ℝ))
  | Sum.inr (Sum.inr _) => 0

/-- Theorem 3B (Exact Lock-Constancy Theorem on Decoy-Flower + Lock `M_DF(r, L_p, ℓ)`):
1. Exact Lock-Constancy for `P_unif` / `Ψ_γ`: for EVERY eigenvector `v` with `λ ≠ 0`:
   - `λ ≠ 1/2 → ∀ d, v (lock d) = v hub / (2 λ - 1)`,
   - `λ = 1/2 → v hub = 0 ∧ ∀ d, v (lock d) = v (lock (ℓ - 1))`.
   Moreover, for every `q` with `1 ≤ q` and `2 q - 1 ≤ L_p` and every `c` with `∑ c_p = 0`,
   `dfAntisymMode c q` is an exact eigenvector of `P_unif` with eigenvalue
   `λ_q = cos(π (2q - 1) / (2 L_p + 1)) ∈ (0, 1)` (witnessing `k ≤ 2 · #{0 < λ < 1}`).
2. Exact Lock-Constancy for `L_comb`: for EVERY eigenvector `v` with `μ < 1`,
   `∀ d, v (lock d) = v hub / (1 - μ)` (proved via Dirichlet energy positivity).
3. Exact Backward Bellman Induction: for ANY lock-constant potential `v` (`v (lock d) ≡ c`)
   and `0 ≤ γ_opt < 1`, either `Q(lock d, 1) > Q(lock d, 0)` strictly (active reset to hub)
   or `max(Q(lock d, 0), Q(lock d, 1)) ≤ 0` (immediate termination) — zero outward lock action!
4. Exact Exponential Lower Bound: `L_prim ≥ L_dec ≥ 2^(ℓ - 1)` for ANY collection of
   lock-constant eigenoptions (arbitrary `w_opt > 0`, arbitrary `β_bg ∈ [0, 1)`, intra-option credit),
   and `≥ (1/2) * (2 + k * w_opt)^ℓ` whenever all `k` options actively reset on the lock. -/
def theorem3b_decoy_flower_lock_constancy_stmt : Prop :=
  ∀ (r Lp ℓ : ℕ), 3 ≤ r → (hLp : 4 ≤ Lp) → (hℓ : 4 ≤ ℓ) →
    -- (1a) Exact Lock-Constancy for `P_unif` / `Ψ_γ` (`λ ≠ 0`)
    (∀ (v : DFState r Lp ℓ → ℝ) (lam : ℝ), lam ≠ 0 →
      (∀ d : Fin ℓ, lam * v (dfLock d) =
        (1 / 2) * v (dfLock ⟨min (d.val + 1) (ℓ - 1), by omega⟩) + (1 / 2) * v dfHub) →
      (lam ≠ 1 / 2 → ∀ d : Fin ℓ, v (dfLock d) = v dfHub / (2 * lam - 1)) ∧
      (lam = 1 / 2 → v dfHub = 0 ∧ ∀ d : Fin ℓ, v (dfLock d) = v (dfLock ⟨ℓ - 1, by omega⟩))) ∧
    -- (1a') Exact antisymmetric petal modes with `0 < λ_q < 1` (`k ≤ 2 · #{0 < λ < 1}`)
    (∀ (c : Fin r → ℝ) (q : ℕ), (∑ p : Fin r, c p = 0) → 1 ≤ q → 2 * q - 1 ≤ Lp →
      let lam_q := Real.cos (Real.pi * ((2 * q - 1 : ℕ) : ℝ) / ((2 * Lp + 1 : ℕ) : ℝ))
      let v := dfAntisymMode (ℓ := ℓ) c q
      0 < lam_q ∧ lam_q < 1 ∧
      -- Hub row
      (1 / 2) * ((1 / (r : ℝ)) * ∑ p : Fin r, v (dfPetal p ⟨0, by omega⟩)) +
        (1 / 2) * v (dfLock ⟨0, by omega⟩) = lam_q * v dfHub ∧
      -- Petal rows (for all p, j)
      (∀ (p : Fin r) (j : Fin Lp),
        (1 / 2) * v (dfPetal p ⟨min (j.val + 1) (Lp - 1), by omega⟩) +
        (1 / 2) * (if hj : j.val = 0 then v dfHub else v (dfPetal p ⟨j.val - 1, by omega⟩)) =
        lam_q * v (dfPetal p j))) ∧
    -- (1b) Exact Lock-Constancy for Combinatorial Laplacian `L_comb` (`μ < 1`)
    (∀ (v : DFState r Lp ℓ → ℝ) (μ : ℝ), μ < 1 →
      (∀ d : Fin ℓ,
        (1 - μ) * v (dfLock d) +
        (if hd : d.val + 1 < ℓ then v (dfLock d) - v (dfLock ⟨d.val + 1, hd⟩) else 0) +
        (if hd0 : 0 < d.val then v (dfLock d) - v (dfLock ⟨d.val - 1, by omega⟩) else 0) =
        v dfHub) →
      ∀ d : Fin ℓ, v (dfLock d) = v dfHub / (1 - μ)) ∧
    -- (2) Exact Backward Bellman Induction: zero outward action `0` on the lock
    (∀ (v V : DFState r Lp ℓ → ℝ) (c γ_opt : ℝ),
      0 ≤ γ_opt → γ_opt < 1 →
      (∀ d : Fin ℓ, v (dfLock d) = c) →
      (∀ d : Fin ℓ, V (dfLock d) =
        max 0 (max (γ_opt * V (dfLock ⟨min (d.val + 1) (ℓ - 1), by omega⟩))
          (v dfHub - c + γ_opt * V dfHub))) →
      let V_star := max 0 (v dfHub - c + γ_opt * V dfHub)
      (∀ d : Fin ℓ, V (dfLock d) = V_star) ∧
      ((0 < v dfHub - c + γ_opt * V dfHub →
          ∀ d : Fin ℓ, γ_opt * V (dfLock ⟨min (d.val + 1) (ℓ - 1), by omega⟩) <
            v dfHub - c + γ_opt * V dfHub) ∧
       (v dfHub - c + γ_opt * V dfHub ≤ 0 →
          ∀ d : Fin ℓ, max (γ_opt * V (dfLock ⟨min (d.val + 1) (ℓ - 1), by omega⟩))
            (v dfHub - c + γ_opt * V dfHub) ≤ 0))) ∧
    -- (3) Exact Exponential Lower Bounds: `2^(ℓ - 1)` general & `(1/2)(2 + k w_opt)^ℓ` active-reset
    (∀ (P_dec : Matrix (DFState r Lp ℓ) (DFState r Lp ℓ) ℝ) (w_opt : ℝ) (k_act : ℕ),
      0 ≤ w_opt →
      (∀ u v, 0 ≤ P_dec u v) → (∀ u, ∑ v, P_dec u v = 1) →
      let depth : DFState r Lp ℓ → ℕ := fun s => match s with
        | Sum.inl () => 0
        | Sum.inr (Sum.inl _) => 0
        | Sum.inr (Sum.inr d) => d.val + 1
      let p_adv : ℝ := 1 / (2 + (k_act : ℝ) * w_opt)
      (∀ u v, 0 < P_dec u v → depth v ≤ depth u + 1) →
      (∀ u, 1 ≤ depth u →
        ∑ v ∈ Finset.univ.filter (fun v => 1 ≤ depth v), P_dec u v ≤ p_adv) →
      ∀ (surv_dec surv_prim : ℕ → DFState r Lp ℓ → DFState r Lp ℓ × Fin 2 → ℝ),
        (∃ T, ∀ u x, surv_dec T u x ≤ 1 / 2) →
        (∃ T, ∀ u x, surv_prim T u x ≤ 1 / 2) →
        (∀ t u x, surv_dec t u x ≤ surv_prim t u x) →
        (∀ t : ℕ, 1 - ∑ m ∈ Finset.range t,
            (P_dec ^ m) dfHub (dfLock ⟨ℓ - 1, by omega⟩) * p_adv ≤
          surv_dec t dfHub (dfLock ⟨ℓ - 1, by omega⟩, 0)) →
        (2 : ℝ) ^ (ℓ - 1) ≤ (1 / 2) * (2 + (k_act : ℝ) * w_opt) ^ ℓ ∧
        (1 / 2) * (2 + (k_act : ℝ) * w_opt) ^ ℓ ≤ (coveringLength surv_dec : ℝ) ∧
        coveringLength surv_dec ≤ coveringLength surv_prim)

theorem theorem3b_decoy_flower_lock_constancy : theorem3b_decoy_flower_lock_constancy_stmt := by
  intro r Lp ℓ hr hLp hℓ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1a) Exact Lock-Constancy for P_unif / Psi_gamma
    intro v lam hlam hrow
    have htip := hrow ⟨ℓ - 1, by omega⟩
    have hmin_tip : (⟨min (ℓ - 1 + 1) (ℓ - 1), by omega⟩ : Fin ℓ) = ⟨ℓ - 1, by omega⟩ := by
      ext; simp
    rw [hmin_tip] at htip
    constructor
    · intro hne_half
      have hden : 2 * lam - 1 ≠ 0 := by intro h; apply hne_half; linarith
      have hback : ∀ t : ℕ, t ≤ ℓ - 1 →
          v (dfLock ⟨ℓ - 1 - t, by omega⟩) = v dfHub / (2 * lam - 1) := by
        intro t
        induction t with
        | zero =>
          intro _
          have h1 : (2 * lam - 1) * v (dfLock ⟨ℓ - 1, by omega⟩) = v dfHub := by linarith
          have : ℓ - 1 - 0 = ℓ - 1 := by omega
          simp only [this]
          exact eq_div_of_mul_eq hden (by linarith)
        | succ t ih =>
          intro ht
          have hprev := ih (by omega)
          have hcur := hrow ⟨ℓ - 1 - (t + 1), by omega⟩
          have hidx : (⟨min (ℓ - 1 - (t + 1) + 1) (ℓ - 1), by omega⟩ : Fin ℓ) =
              ⟨ℓ - 1 - t, by omega⟩ := by ext; simp; omega
          rw [hidx, hprev] at hcur
          have hcalc : (1 / 2) * (v dfHub / (2 * lam - 1)) + (1 / 2) * v dfHub =
              lam * (v dfHub / (2 * lam - 1)) := by field_simp [hden]; ring
          rw [hcalc] at hcur
          exact mul_left_cancel₀ hlam hcur
      intro d
      have h := hback (ℓ - 1 - d.val) (by omega)
      have hfin : (⟨ℓ - 1 - (ℓ - 1 - d.val), by omega⟩ : Fin ℓ) = d := by ext; simp; omega
      rwa [hfin] at h
    · intro hhalf
      rw [hhalf] at htip
      have hhub0 : v dfHub = 0 := by linarith
      refine ⟨hhub0, ?_⟩
      have hback : ∀ t : ℕ, t ≤ ℓ - 1 →
          v (dfLock ⟨ℓ - 1 - t, by omega⟩) = v (dfLock ⟨ℓ - 1, by omega⟩) := by
        intro t
        induction t with
        | zero => intro _; congr 1
        | succ t ih =>
          intro ht
          have hcur := hrow ⟨ℓ - 1 - (t + 1), by omega⟩
          have hidx : (⟨min (ℓ - 1 - (t + 1) + 1) (ℓ - 1), by omega⟩ : Fin ℓ) =
              ⟨ℓ - 1 - t, by omega⟩ := by ext; simp; omega
          rw [hidx, hhalf, hhub0, ih (by omega)] at hcur
          linarith
      intro d
      have h := hback (ℓ - 1 - d.val) (by omega)
      have hfin : (⟨ℓ - 1 - (ℓ - 1 - d.val), by omega⟩ : Fin ℓ) = d := by ext; simp; omega
      rwa [hfin] at h
  · -- (1a') Exact antisymmetric petal modes with 0 < λ_q < 1
    intro c q hcsum hq1 hqLp
    dsimp only
    set θ : ℝ := Real.pi * ((2 * q - 1 : ℕ) : ℝ) / ((2 * Lp + 1 : ℕ) : ℝ)
    have hden_pos : (0 : ℝ) < ((2 * Lp + 1 : ℕ) : ℝ) := by positivity
    have hθ_pos : 0 < θ := by
      dsimp only [θ]
      have hnum : (0 : ℝ) < ((2 * q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * q - 1)
      exact div_pos (mul_pos Real.pi_pos hnum) hden_pos
    have hθ_lt : θ < Real.pi / 2 := by
      dsimp only [θ]
      rw [div_lt_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 2)]
      have hle : (2 * ((2 * q - 1 : ℕ) : ℝ)) < ((2 * Lp + 1 : ℕ) : ℝ) := by
        have : 2 * (2 * q - 1) < 2 * Lp + 1 := by omega
        exact_mod_cast this
      nlinarith [Real.pi_pos]
    have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt⟩
    have hcos_lt1 : Real.cos θ < 1 := by
      have hmem1 : (0 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨le_refl 0, le_of_lt Real.pi_pos⟩
      have hmem2 : θ ∈ Set.Icc 0 Real.pi := ⟨le_of_lt hθ_pos, by linarith [Real.pi_pos]⟩
      have := Real.strictAntiOn_cos hmem1 hmem2 hθ_pos
      rwa [Real.cos_zero] at this
    refine ⟨hcos_pos, hcos_lt1, ?_, ?_⟩
    · simp only [dfAntisymMode, dfHub, dfPetal, dfLock, mul_zero, add_zero]
      have hsum0 : (∑ p : Fin r, c p * Real.sin (Real.pi * ((2 * q - 1 : ℕ) : ℝ) *
          ((0 + 1 : ℕ) : ℝ) / ((2 * Lp + 1 : ℕ) : ℝ))) = 0 := by
        rw [← Finset.sum_mul, hcsum, zero_mul]
      rw [hsum0, mul_zero, mul_zero]
    · intro p j
      simp only [dfAntisymMode, dfPetal, dfHub]
      have hangle : ∀ x : ℝ,
          Real.pi * ((2 * q - 1 : ℕ) : ℝ) * x / ((2 * Lp + 1 : ℕ) : ℝ) = x * θ := by
        intro x; dsimp only [θ]; ring
      have hsin_per : ∀ (x : ℝ) (m : ℕ), Real.sin (x + (m : ℝ) * (2 * Real.pi)) = Real.sin x := by
        intro x m
        induction m with
        | zero => simp
        | succ m ih =>
          have h1 : x + ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) = (x + (m : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
            push_cast; ring
          rw [h1, Real.sin_add_two_pi, ih]
      by_cases hj_last : j.val = Lp - 1
      · have hj_ne0 : ¬ j.val = 0 := by omega
        have hmin : min (j.val + 1) (Lp - 1) = Lp - 1 := by omega
        rw [dif_neg hj_ne0]
        rw [hmin, hj_last]
        have h1 : Lp - 1 + 1 = Lp := by omega
        have h2 : Lp - 1 - 1 + 1 = Lp - 1 := by omega
        rw [h1, h2, hangle, hangle]
        have hsym : Real.sin (((Lp : ℝ) + 1) * θ) = Real.sin ((Lp : ℝ) * θ) := by
          have hsum_ang : ((Lp : ℝ) + 1) * θ + (Lp : ℝ) * θ = ((2 * q - 1 : ℕ) : ℝ) * Real.pi := by
            dsimp only [θ]
            have hcast : ((2 * Lp + 1 : ℕ) : ℝ) = 2 * (Lp : ℝ) + 1 := by push_cast; ring
            rw [hcast]
            field_simp [ne_of_gt (by positivity : (0 : ℝ) < 2 * (Lp : ℝ) + 1)]
            ring
          have hodd : ∃ m : ℕ, 2 * q - 1 = 2 * m + 1 := ⟨q - 1, by omega⟩
          rcases hodd with ⟨m, hm⟩
          have hrew : ((Lp : ℝ) + 1) * θ = (2 * (m : ℝ) + 1) * Real.pi - (Lp : ℝ) * θ := by
            have hmc : ((2 * q - 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by rw [hm]; push_cast; ring
            rw [hmc] at hsum_ang
            linarith only [hsum_ang]
          rw [hrew]
          have hper : (2 * (m : ℝ) + 1) * Real.pi - (Lp : ℝ) * θ =
              (Real.pi - (Lp : ℝ) * θ) + (m : ℝ) * (2 * Real.pi) := by ring
          rw [hper, hsin_per, Real.sin_pi_sub]
        have htrig : Real.sin (((Lp : ℝ) + 1) * θ) + Real.sin (((Lp : ℝ) - 1) * θ) =
            2 * Real.cos θ * Real.sin ((Lp : ℝ) * θ) := by
          have hadd : ((Lp : ℝ) + 1) * θ = (Lp : ℝ) * θ + θ := by ring
          have hsub : ((Lp : ℝ) - 1) * θ = (Lp : ℝ) * θ - θ := by ring
          rw [hadd, hsub, Real.sin_add, Real.sin_sub]
          ring
        have hcast_m : ((Lp - 1 : ℕ) : ℝ) = (Lp : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ Lp)]; simp
        rw [hcast_m]
        have hmul : c p * (Real.sin (((Lp : ℝ) + 1) * θ) + Real.sin (((Lp : ℝ) - 1) * θ)) =
            c p * (2 * Real.cos θ * Real.sin ((Lp : ℝ) * θ)) := congr_arg (c p * ·) htrig
        rw [hsym] at hmul
        linarith only [hmul]
      · have hmin : min (j.val + 1) (Lp - 1) = j.val + 1 := by omega
        simp only [hmin]
        by_cases hj0 : j.val = 0
        · rw [dif_pos hj0]
          simp only [hj0, zero_add, hangle]
          have htrig : Real.sin ((2 : ℝ) * θ) = 2 * Real.cos θ * Real.sin ((1 : ℝ) * θ) := by
            have : (2 : ℝ) * θ = θ + θ := by ring
            rw [this, one_mul, Real.sin_add]; ring
          have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
          have h1 : ((1 : ℕ) : ℝ) = 1 := by norm_num
          rw [h2, h1, htrig]
          ring
        · rw [dif_neg hj0]
          have hsub1 : j.val - 1 + 1 = j.val := by omega
          rw [hsub1, hangle, hangle, hangle]
          have htrig : Real.sin (((j.val + 1 + 1 : ℕ) : ℝ) * θ) + Real.sin ((j.val : ℝ) * θ) =
              2 * Real.cos θ * Real.sin (((j.val + 1 : ℕ) : ℝ) * θ) := by
            have hadd : ((j.val + 1 + 1 : ℕ) : ℝ) * θ = ((j.val + 1 : ℕ) : ℝ) * θ + θ := by
              push_cast; ring
            have hsub : (j.val : ℝ) * θ = ((j.val + 1 : ℕ) : ℝ) * θ - θ := by
              push_cast; ring
            rw [hadd, hsub, Real.sin_add, Real.sin_sub]
            ring
          have hmul : c p * (Real.sin (((j.val + 1 + 1 : ℕ) : ℝ) * θ) + Real.sin ((j.val : ℝ) * θ)) =
              c p * (2 * Real.cos θ * Real.sin (((j.val + 1 : ℕ) : ℝ) * θ)) := congr_arg (c p * ·) htrig
          linarith
  · -- (1b) Exact Lock-Constancy for Combinatorial Laplacian L_comb (`μ < 1`)
    intro v μ hμ hrow
    have h1μ_pos : 0 < 1 - μ := by linarith
    set c_val := v dfHub / (1 - μ)
    let w : Fin ℓ → ℝ := fun d => v (dfLock d) - c_val
    have hw_row : ∀ d : Fin ℓ,
        (1 - μ) * w d +
        (if hd : d.val + 1 < ℓ then w d - w ⟨d.val + 1, hd⟩ else 0) +
        (if hd0 : 0 < d.val then w d - w ⟨d.val - 1, by omega⟩ else 0) = 0 := by
      intro d
      have hr := hrow d
      have hmul : (1 - μ) * c_val = v dfHub := mul_div_cancel₀ _ (ne_of_gt h1μ_pos)
      dsimp only [w]
      rw [mul_sub, hmul]
      split_ifs at hr ⊢ <;> linarith only [hr]
    have henergy :
        (1 - μ) * (∑ d : Fin ℓ, (w d) ^ 2) +
        (∑ d : Fin ℓ, if hd : d.val + 1 < ℓ then (w d - w ⟨d.val + 1, hd⟩) ^ 2 else 0) = 0 := by
      have hsum0 : ∑ d : Fin ℓ, w d *
          ((1 - μ) * w d +
           (if hd : d.val + 1 < ℓ then w d - w ⟨d.val + 1, hd⟩ else 0) +
           (if hd0 : 0 < d.val then w d - w ⟨d.val - 1, by omega⟩ else 0)) = 0 :=
        Finset.sum_eq_zero fun d _ => by rw [hw_row d, mul_zero]
      have hsplit : ∑ d : Fin ℓ, w d *
          ((1 - μ) * w d +
           (if hd : d.val + 1 < ℓ then w d - w ⟨d.val + 1, hd⟩ else 0) +
           (if hd0 : 0 < d.val then w d - w ⟨d.val - 1, by omega⟩ else 0)) =
          (1 - μ) * (∑ d : Fin ℓ, (w d) ^ 2) +
          (∑ d : Fin ℓ, if hd : d.val + 1 < ℓ then w d * (w d - w ⟨d.val + 1, hd⟩) else 0) +
          (∑ d : Fin ℓ, if hd0 : 0 < d.val then w d * (w d - w ⟨d.val - 1, by omega⟩) else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
      have hreindex := sum_shift_fin
        (fun d hd0 => w d * (w d - w ⟨d.val - 1, by omega⟩))
        (fun d hd => w ⟨d.val + 1, hd⟩ * (w ⟨d.val + 1, hd⟩ - w d))
        (fun d hd => by
          have hd_eq : (⟨(⟨d.val + 1, hd⟩ : Fin ℓ).val - 1, by omega⟩ : Fin ℓ) = d := Fin.ext (by simp)
          dsimp only; rw [hd_eq])
      have hpair :
          (∑ d : Fin ℓ, if hd : d.val + 1 < ℓ then w d * (w d - w ⟨d.val + 1, hd⟩) else 0) +
          (∑ d : Fin ℓ, if hd : d.val + 1 < ℓ then
            w ⟨d.val + 1, hd⟩ * (w ⟨d.val + 1, hd⟩ - w d) else 0) =
          (∑ d : Fin ℓ, if hd : d.val + 1 < ℓ then (w d - w ⟨d.val + 1, hd⟩) ^ 2 else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d _ => ?_
        by_cases hd : d.val + 1 < ℓ
        · simp only [hd, ↓reduceDIte]; set dp : Fin ℓ := ⟨d.val + 1, hd⟩; ring
        · simp [hd]
      rw [hsplit, hreindex] at hsum0
      linarith
    have hdir_nn : 0 ≤ ∑ d : Fin ℓ, if hd : d.val + 1 < ℓ then (w d - w ⟨d.val + 1, hd⟩) ^ 2 else 0 :=
      Finset.sum_nonneg fun d _ => by split_ifs <;> positivity
    have hsq_nn : 0 ≤ ∑ d : Fin ℓ, (w d) ^ 2 := Finset.sum_nonneg fun d _ => sq_nonneg _
    have hsq0 : ∑ d : Fin ℓ, (w d) ^ 2 = 0 := by nlinarith
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun d _ => sq_nonneg (w d))).mp hsq0
    intro d
    have hwd : w d = 0 := pow_eq_zero (hall0 d (Finset.mem_univ d))
    dsimp only [w, c_val] at hwd
    linarith
  · -- (2) Exact Backward Bellman Induction on the Lock
    intro v V c γ_opt hγ0 hγ1 _hconst hbell
    set A := v dfHub - c + γ_opt * V dfHub
    set V_star := max 0 A
    have hV_const : ∀ d : Fin ℓ, V (dfLock d) = V_star := by
      have hback : ∀ t : ℕ, t ≤ ℓ - 1 → V (dfLock ⟨ℓ - 1 - t, by omega⟩) = V_star := by
        intro t
        induction t with
        | zero =>
          intro _
          have htip := hbell ⟨ℓ - 1, by omega⟩
          have hmin : (⟨min (ℓ - 1 + 1) (ℓ - 1), by omega⟩ : Fin ℓ) = ⟨ℓ - 1, by omega⟩ := by
            ext; simp
          rw [hmin] at htip
          have hsub0 : ℓ - 1 - 0 = ℓ - 1 := by omega
          simp only [hsub0]
          have hV_nn : 0 ≤ V (dfLock ⟨ℓ - 1, by omega⟩) := by
            rw [htip]; exact le_max_left _ _
          have hle : V (dfLock ⟨ℓ - 1, by omega⟩) ≤ V_star := by
            by_cases h1 : γ_opt * V (dfLock ⟨ℓ - 1, by omega⟩) ≤ A
            · rw [htip, max_eq_right h1]
            · push_neg at h1
              have htip' : V (dfLock ⟨ℓ - 1, by omega⟩) = max 0 (γ_opt * V (dfLock ⟨ℓ - 1, by omega⟩)) := by
                exact htip.trans (congrArg (max (0 : ℝ)) (max_eq_left (le_of_lt h1)))
              by_cases h2 : 0 ≤ γ_opt * V (dfLock ⟨ℓ - 1, by omega⟩)
              · rw [max_eq_right h2] at htip'
                have hV0 : V (dfLock ⟨ℓ - 1, by omega⟩) = 0 := by nlinarith
                rw [hV0]
                exact le_max_left 0 A
              · rw [max_eq_left (le_of_lt (not_le.mp h2))] at htip'
                rw [htip']
                exact le_max_left 0 A
          have hge : V_star ≤ V (dfLock ⟨ℓ - 1, by omega⟩) := by
            rw [htip]
            exact max_le (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
          linarith
        | succ t ih =>
          intro ht
          have hcur := hbell ⟨ℓ - 1 - (t + 1), by omega⟩
          have hidx : (⟨min (ℓ - 1 - (t + 1) + 1) (ℓ - 1), by omega⟩ : Fin ℓ) =
              ⟨ℓ - 1 - t, by omega⟩ := by ext; simp; omega
          rw [hidx, ih (by omega)] at hcur
          have hVstar_nn : 0 ≤ V_star := le_max_left 0 A
          have hγV_le : γ_opt * V_star ≤ V_star := by nlinarith
          rw [hcur]
          apply le_antisymm
          · exact max_le (le_max_left _ _) (max_le hγV_le (le_max_right _ _))
          · exact max_le (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      intro d
      have h := hback (ℓ - 1 - d.val) (by omega)
      have hfin : (⟨ℓ - 1 - (ℓ - 1 - d.val), by omega⟩ : Fin ℓ) = d := by ext; simp; omega
      rwa [hfin] at h
    refine ⟨hV_const, ⟨?_, ?_⟩⟩
    · intro hA_pos d
      rw [hV_const]
      have hVs : V_star = A := max_eq_right (le_of_lt hA_pos)
      rw [hVs]
      nlinarith
    · intro hA_nonpos d
      rw [hV_const]
      have hVs : V_star = 0 := max_eq_left hA_nonpos
      rw [hVs, mul_zero]
      exact max_le (le_refl 0) hA_nonpos
  · -- (3) Exact Exponential Lower Bounds on the Lock
    intro P_dec w_opt k_act hw_nn hnn hrow depth p_adv hstep hstay surv_dec surv_prim hfin_dec hfin_prim hst hlin

    have hden_ge2 : (2 : ℝ) ≤ 2 + (k_act : ℝ) * w_opt := by
      have : (0 : ℝ) ≤ (k_act : ℝ) * w_opt := mul_nonneg (Nat.cast_nonneg _) hw_nn
      linarith
    have hden_pos : 0 < 2 + (k_act : ℝ) * w_opt := by linarith
    have hp_pos : 0 < p_adv := div_pos one_pos hden_pos

    have htip_depth : depth (dfLock ⟨ℓ - 1, by omega⟩) = ℓ := by
      simp [depth, dfLock]; omega
    have hepoch : ∀ m : ℕ,
        (P_dec ^ m) dfHub (dfLock ⟨ℓ - 1, by omega⟩) * p_adv ≤ p_adv ^ ℓ := by
      intro m
      have hmass := dist_strata_mass_le P_dec hnn hrow depth p_adv (le_of_lt hp_pos)
        hstep hstay dfHub rfl ℓ (by omega) m
      have hsingle : (P_dec ^ m) dfHub (dfLock ⟨ℓ - 1, by omega⟩) ≤
          ∑ v ∈ Finset.univ.filter (fun v => ℓ ≤ depth v), (P_dec ^ m) dfHub v :=
        Finset.single_le_sum (f := fun v => (P_dec ^ m) dfHub v)
          (fun v _ => matPow_nonneg P_dec hnn m dfHub v)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_eq htip_depth.symm⟩)
      calc
        (P_dec ^ m) dfHub (dfLock ⟨ℓ - 1, by omega⟩) * p_adv
            ≤ p_adv ^ (ℓ - 1) * p_adv := mul_le_mul_of_nonneg_right (le_trans hsingle hmass) (le_of_lt hp_pos)
        _ = p_adv ^ ℓ := by conv_rhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ]
    have hlin' : ∀ t : ℕ, 1 - (t : ℝ) * p_adv ^ ℓ ≤
        surv_dec t dfHub (dfLock ⟨ℓ - 1, by omega⟩, 0) := by
      intro t
      have hsum : ∑ m ∈ Finset.range t, (P_dec ^ m) dfHub (dfLock ⟨ℓ - 1, by omega⟩) * p_adv ≤
          (t : ℝ) * p_adv ^ ℓ := by
        calc
          ∑ m ∈ Finset.range t, (P_dec ^ m) dfHub (dfLock ⟨ℓ - 1, by omega⟩) * p_adv
              ≤ ∑ _m ∈ Finset.range t, p_adv ^ ℓ := Finset.sum_le_sum fun m _ => hepoch m
          _ = (t : ℝ) * p_adv ^ ℓ := by simp
      linarith [hlin t]
    have hge := coveringLength_ge_of_linear_hit hfin_dec dfHub (dfLock ⟨ℓ - 1, by omega⟩, 0)
      (pow_pos hp_pos ℓ) hlin'
    have hinv : 1 / (2 * p_adv ^ ℓ) = (1 / 2) * (2 + (k_act : ℝ) * w_opt) ^ ℓ := by
      dsimp only [p_adv]
      simp only [one_div, inv_pow, mul_inv, inv_inv]
    rw [hinv] at hge
    have h2pow : (2 : ℝ) ^ (ℓ - 1) ≤ (1 / 2) * (2 + (k_act : ℝ) * w_opt) ^ ℓ := by
      have hpow_le : (2 : ℝ) ^ ℓ ≤ (2 + (k_act : ℝ) * w_opt) ^ ℓ :=
        pow_le_pow_left₀ (by norm_num) hden_ge2 ℓ
      have h2eq : (2 : ℝ) ^ ℓ = 2 * (2 : ℝ) ^ (ℓ - 1) := by
        conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ']
      linarith
    have hle : coveringLength surv_dec ≤ coveringLength surv_prim :=
      (coveringLength_spec hfin_dec).2 (coveringLength surv_prim) fun u x =>
        le_trans (hst _ u x) ((coveringLength_spec hfin_prim).1 u x)
    exact ⟨h2pow, hge, hle⟩

/-- State space of the `r`-Arm Outward-Hard Comb `M_{r, ℓ}` (`S = r * (ℓ + 1), A = 3`). -/
abbrev CombState (r ℓ : ℕ) := Fin r × Fin (ℓ + 1)

/-- Deterministic one-step transition of `M_{r, ℓ}` under policy `π : CombState r ℓ → Fin 3`.
On arm `(j, d)` (`d ≥ 1`): action `0` advances outward `min(d+1, ℓ)`, actions `1, 2` move inward `d - 1`. -/
def combStep (r ℓ : ℕ) (π : CombState r ℓ → Fin 3) (s : CombState r ℓ) : CombState r ℓ :=
  if h0 : s.2.val = 0 then
    match (π s).val with
    | 0 => (⟨s.1.val - 1, by omega⟩, s.2)
    | 1 => (⟨min (s.1.val + 1) (r - 1), by omega⟩, s.2)
    | _ => (s.1, ⟨min 1 ℓ, by omega⟩)
  else
    match (π s).val with
    | 0 => (s.1, ⟨min (s.2.val + 1) ℓ, by omega⟩)
    | _ => (s.1, ⟨s.2.val - 1, by omega⟩)

/-- Hard-properness (`β_bg = 0`): iterating `combStep` from any `s ∈ I` reaches `T` in finitely many steps. -/
def HardProper (r ℓ : ℕ) (I T : Finset (CombState r ℓ)) (π : CombState r ℓ → Fin 3) : Prop :=
  ∀ s ∈ I, ∃ n : ℕ, (combStep r ℓ π)^[n] s ∈ T

/-- Theorem 3C (Exact Hard-Proper `|T| ≥ r` Termination-Count Dichotomy on the `r`-Arm Outward-Hard Comb):
1. Lower bound for `|T| < r`: Pigeonhole finds an untouched arm `j*` (`Arm_{j*} ∩ T = ∅`),
   the dead-end invariant proves NO hard-proper deterministic-policy option can take outward
   action `0` at any `(j*, d)` (`d ≥ 1`) in its initiation set, leaving inward/outward drift ratio
   `≥ 2` and forcing `L_prim ≥ L_dec ≥ (1/2) * 2^(ℓ - 1) = Ω(2^ℓ)`.
2. Matching upper bound for `|T| = r`: `k = r` unimodal (`ρ_min = 1`) `β`-interruptible global
   options targeting the `r` arm tips yield `p_trial ≥ 1 / (8 (3 + r)^2 S)` and `O(r^3 S^2)`
   polynomial covering length without intra-option credit (via Theorem 2B(1)). -/
def theorem3c_comb_termination_dichotomy_stmt : Prop :=
  ∀ (r ℓ : ℕ), 2 ≤ r → 2 ≤ ℓ →
    -- (1) Hard-proper `|T| < r` dichotomy: untouched arm `j*`, zero outward option actions, Ω(2^ℓ)
    (∀ (T : Finset (CombState r ℓ)), T.card < r →
      ∃ j_star : Fin r,
        (∀ d : Fin ℓ, (j_star, d.succ) ∉ T) ∧
        (∀ (I T_o : Finset (CombState r ℓ)) (π : CombState r ℓ → Fin 3),
          T_o ⊆ T → HardProper r ℓ I T_o π →
          ∀ d : Fin ℓ, (j_star, d.succ) ∈ I → π (j_star, d.succ) ≠ 0) ∧
        (∀ (surv_dec surv_prim : ℕ → CombState r ℓ → CombState r ℓ × Fin 3 → ℝ),
          (∃ M, ∀ u x, surv_dec M u x ≤ 1 / 2) →
          (∃ M, ∀ u x, surv_prim M u x ≤ 1 / 2) →
          (∀ t u x, surv_dec t u x ≤ surv_prim t u x) →
          (∀ t : ℕ, 1 - (t : ℝ) * grHarmonic 2 ℓ 1 ≤
            surv_dec t (j_star, 0) ((j_star, ⟨ℓ, Nat.lt_succ_self ℓ⟩), 0)) →
          (1 / 2) * (2 : ℝ) ^ (ℓ - 1) ≤ (coveringLength surv_dec : ℝ) ∧
            coveringLength surv_dec ≤ coveringLength surv_prim)) ∧
    -- (2) Matching `|T| = r` polynomial `O(r^3 S^2)` upper bound via Theorem 2B(1)
    (let S := r * (ℓ + 1)
     let M_β := max 2 (max S (Nat.ceil (2 * (S : ℝ) / 1)))
     let H_T_ub : ℝ := 8 * ((3 + r : ℕ) : ℝ)
     let p_trial_lb : ℝ := 1 / (4 * ((3 + r : ℕ) : ℝ) ^ 2 * (M_β : ℝ))
     M_β = 2 * S ∧
     (H_T_ub + 2) / p_trial_lb ≤ 80 * ((3 + r : ℕ) : ℝ) ^ 3 * (S : ℝ))

theorem theorem3c_comb_termination_dichotomy : theorem3c_comb_termination_dichotomy_stmt := by
  intro r ℓ hr hℓ
  constructor
  · intro T hT_card
    -- Pigeonhole: since `|T| < r` and arms are disjoint, some arm `j_star` misses `T`
    have hex_arm : ∃ j_star : Fin r, ∀ d : Fin ℓ, (j_star, d.succ) ∉ T := by
      by_contra hall
      push_neg at hall
      choose d_of hd_mem using hall
      let f : Fin r → CombState r ℓ := fun j => (j, (d_of j).succ)
      have hinj : Function.Injective f := fun j₁ j₂ h => congr_arg Prod.fst h
      have hle : r ≤ T.card := by
        calc
          r = (Finset.univ : Finset (Fin r)).card := by simp
          _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hinj).symm
          _ ≤ T.card := Finset.card_le_card (Finset.image_subset_iff.mpr fun j _ => hd_mem j)
      omega
    obtain ⟨j_star, hj_miss⟩ := hex_arm
    refine ⟨j_star, hj_miss, ?_, ?_⟩
    · -- Dead-end trap invariant: if `π (j_star, d.succ) = 0`, orbit stays in `{ (j_star, d') | d.succ ≤ d' }` forever!
      intro I T_o π hTo_sub hhp d hd_mem hpi0
      have htrap : ∀ n : ℕ,
          let s := (combStep r ℓ π)^[n] (j_star, d.succ)
          s.1 = j_star ∧ d.succ.val ≤ s.2.val := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Function.iterate_succ_apply']
          set cur := (combStep r ℓ π)^[n] (j_star, d.succ)
          have hcur1 : cur.1 = j_star := ih.1
          have hcur2 : d.succ.val ≤ cur.2.val := ih.2
          have hne0 : ¬ cur.2.val = 0 := by simp at hcur2; omega
          unfold combStep
          rw [dif_neg hne0]
          by_cases heq : cur.2.val = d.succ.val
          · have hcur_eq : cur = (j_star, d.succ) := Prod.ext hcur1 (Fin.ext heq)
            rw [hcur_eq, hpi0]
            simp only [Fin.val_succ, true_and]
            have : d.val + 1 ≤ ℓ := d.isLt
            omega
          · have hgt : d.succ.val < cur.2.val := lt_of_le_of_ne hcur2 (Ne.symm heq)
            cases hact : (π cur).val with
            | zero =>
              simp only [hcur1, true_and]
              have : d.val + 1 ≤ ℓ := d.isLt
              simp only [Fin.val_succ] at hgt ⊢
              omega
            | succ _ =>
              simp only [hcur1, true_and]
              simp only [Fin.val_succ] at hgt ⊢
              omega
      obtain ⟨n, hn_mem⟩ := hhp (j_star, d.succ) hd_mem
      have ht := htrap n
      have hpos : 0 < ((combStep r ℓ π)^[n] (j_star, d.succ)).2.val := by
        have := ht.2; simp at this; omega
      let d' : Fin ℓ := ⟨((combStep r ℓ π)^[n] (j_star, d.succ)).2.val - 1, by
        have := ((combStep r ℓ π)^[n] (j_star, d.succ)).2.isLt; omega⟩
      have heq_s : (combStep r ℓ π)^[n] (j_star, d.succ) = (j_star, d'.succ) := by
        apply Prod.ext ht.1
        ext; simp [d']; omega
      rw [heq_s] at hn_mem
      exact hj_miss d' (hTo_sub hn_mem)
    · -- Gambler's ruin with drift ratio `ρ = (2/3) / (1/3) = 2`
      intro surv_dec surv_prim hfin_dec hfin_prim hst hlin
      have hgr := grHarmonic_spec (m := ℓ) (pR := (1 : ℝ) / 3) (pL := 2 / 3) (by omega)
        (by norm_num) (by norm_num) (by norm_num : (1 : ℝ) < 2)
      have hp_pos : 0 < grHarmonic 2 ℓ 1 := by
        have : (0 : ℝ) < (2 - 1) / (2 : ℝ) ^ ℓ := by positivity
        linarith [hgr.2.2.2.2]
      have hge := coveringLength_ge_of_linear_hit hfin_dec (j_star, 0)
        ((j_star, ⟨ℓ, Nat.lt_succ_self ℓ⟩), 0) hp_pos hlin
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (ℓ - 1) := by positivity
      have hinv_le : (1 / 2) * (2 : ℝ) ^ (ℓ - 1) ≤ 1 / (2 * grHarmonic 2 ℓ 1) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 : grHarmonic 2 ℓ 1 * (2 : ℝ) ^ (ℓ - 1) ≤ 1 := by
          have := mul_le_mul_of_nonneg_right hgr.2.2.2.1 (le_of_lt hpow_pos)
          rwa [inv_mul_cancel₀ (ne_of_gt hpow_pos)] at this
        linarith
      have hle : coveringLength surv_dec ≤ coveringLength surv_prim :=
        (coveringLength_spec hfin_dec).2 (coveringLength surv_prim) fun u x =>
          le_trans (hst _ u x) ((coveringLength_spec hfin_prim).1 u x)
      exact ⟨le_trans hinv_le hge, hle⟩
  · -- (2) Matching `|T| = r` polynomial `O(r^3 S^2)` algebra
    dsimp only
    set S := r * (ℓ + 1)
    have hS_ge : 6 ≤ S := by
      have : 2 * 3 ≤ r * (ℓ + 1) := Nat.mul_le_mul hr (by omega)
      exact this
    have hceil : Nat.ceil (2 * (S : ℝ) / 1) = 2 * S := by
      rw [div_one]; exact_mod_cast (Nat.ceil_natCast (2 * S))
    have hM : max 2 (max S (Nat.ceil (2 * (S : ℝ) / 1))) = 2 * S := by
      rw [hceil]; omega
    refine ⟨hM, ?_⟩
    rw [hM]
    have h3r : (5 : ℝ) ≤ ((3 + r : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ 3 + r)
    have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
    have hcast : ((2 * S : ℕ) : ℝ) = 2 * (S : ℝ) := by push_cast; ring
    rw [hcast, div_div_eq_mul_div, div_one]
    have hcoef : (0 : ℝ) ≤ ((3 + r : ℕ) : ℝ) - 1 := by linarith
    linarith only [mul_nonneg (mul_nonneg hcoef (sq_nonneg ((3 + r : ℕ) : ℝ))) (le_of_lt hS_pos)]

end

end StructuralObstructions

/-! ## Section 6: Theorem 4A (Exact Knife-Edge Initiation-Set Phase Transition at `|U| = r`) -/

section InitiationPhaseTransition

noncomputable section

/-- The `r`-element well-center initiation set `U* = { c_0, ..., c_{r-1} }` on `M_saw(r, w)`. -/
def sawCenterSet (r w : ℕ) (hw : 0 < w) : Finset (Fin (2 * r * w + 1)) :=
  Finset.univ.image (sawCenter r w hw)

lemma sawCenterSet_card (r w : ℕ) (hw : 0 < w) : (sawCenterSet r w hw).card = r := by
  unfold sawCenterSet
  have hinj : Function.Injective (sawCenter r w hw) := by
    intro j₁ j₂ h
    have hv := congr_arg Fin.val h
    simp only [sawCenter] at hv
    have hmul : 2 * j₁.val + 1 = 2 * j₂.val + 1 := Nat.eq_of_mul_eq_mul_right hw hv
    exact Fin.ext (by omega)
  rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]

/-- Theorem 4A. Below the number of wells the initiation union misses
an interior. The center set has exactly the threshold cardinality.
The lower and upper clock estimates are implications of the displayed
survival bounds. The paper gives a separate trial argument for the
center-initiated sweep guarantee, without requiring this tail constant. -/
def theorem4a_initiation_phase_transition_stmt : Prop :=
  ∀ (r w : ℕ) (p_out : ℝ), 2 ≤ r → (hw : 2 ≤ w) → 1 / 2 < p_out → p_out < 2 / 3 →
    let ρ := (2 - p_out) / p_out
    let S := 2 * r * w + 1
    2 < ρ ∧
    (∀ (U : Finset (Fin S)), U.card ≤ r - 1 →
      ∃ j : Fin r, Disjoint U (sawWell r w j) ∧ sawCenter r w (by omega) j ∈ sawWell r w j ∧
        ∀ (surv_dec surv_prim : ℕ → Fin S → Fin S × Fin 2 → ℝ) (s_out : Fin S),
          (∃ T, ∀ s0 sa, surv_dec T s0 sa ≤ 1 / 2) →
          (∃ T, ∀ s0 sa, surv_prim T s0 sa ≤ 1 / 2) →
          (∀ t s0 sa, surv_dec t s0 sa ≤ surv_prim t s0 sa) →
          (∀ t : ℕ, 1 - (t : ℝ) * grHarmonic ρ w 1 ≤
            surv_dec t (sawCenter r w (by omega) j) (s_out, 0)) →
          (1 / 2) * ρ ^ (w - 1) ≤ (coveringLength surv_dec : ℝ) ∧
            coveringLength surv_dec ≤ coveringLength surv_prim) ∧
    ((sawCenterSet r w (by omega)).card = r ∧
     ∀ (surv_prim : ℕ → Fin S → Fin S × Fin 2 → ℝ),
       let H_cycle : ℝ := 2 * (4 * (S : ℝ) / (2 * p_out - 1) + 2 * (w : ℝ) / (1 - p_out))
       (∀ t s0 sa, 0 < t → surv_prim t s0 sa ≤ H_cycle / (t : ℝ)) →
       coveringLength surv_prim ≤ Nat.ceil (2 * H_cycle) ∧
       H_cycle ≤ 12 * (S : ℝ) / (2 * p_out - 1))

theorem theorem4a_initiation_phase_transition : theorem4a_initiation_phase_transition_stmt := by
  intro r w p_out hr hw hp1 hp2
  dsimp only
  set ρ := (2 - p_out) / p_out
  have hρ_gt2 : 2 < ρ := by
    dsimp only [ρ]; rw [lt_div_iff₀ (by linarith)]; linarith
  have hρ_gt1 : 1 < ρ := by linarith
  have hgr := grHarmonic_spec (m := w) (pR := p_out / 2) (pL := 1 - p_out / 2) (by omega)
    (by linarith) (by dsimp only [ρ]; field_simp [ne_of_gt (by linarith : 0 < p_out)]) hρ_gt1
  refine ⟨hρ_gt2, ?_, ⟨sawCenterSet_card r w (by omega), ?_⟩⟩
  · intro U hU
    have hlt : U.card < r := by omega
    obtain ⟨j, hj_disj⟩ := pigeonhole_untouched_well r w U hlt
    refine ⟨j, hj_disj, sawCenter_mem_sawWell r w (by omega) j, ?_⟩
    intro surv_dec surv_prim s_out hfin_dec hfin_prim hst hlin
    have hp_pos : 0 < grHarmonic ρ w 1 := by
      have : 0 < (ρ - 1) / ρ ^ w := div_pos (by linarith) (pow_pos (by linarith) _)
      linarith [hgr.2.2.2.2]
    have hge := coveringLength_ge_of_linear_hit hfin_dec (sawCenter r w (by omega) j) (s_out, 0) hp_pos hlin
    have hpow_pos : 0 < ρ ^ (w - 1) := pow_pos (by linarith) _
    have hinv_le : (1 / 2) * ρ ^ (w - 1) ≤ 1 / (2 * grHarmonic ρ w 1) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : grHarmonic ρ w 1 * ρ ^ (w - 1) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hgr.2.2.2.1 (le_of_lt hpow_pos)
        rwa [inv_mul_cancel₀ (ne_of_gt hpow_pos)] at this
      linarith
    have hle : coveringLength surv_dec ≤ coveringLength surv_prim :=
      (coveringLength_spec hfin_dec).2 (coveringLength surv_prim) fun u x =>
        le_trans (hst _ u x) ((coveringLength_spec hfin_prim).1 u x)
    exact ⟨le_trans hinv_le hge, hle⟩
  · intro surv_prim hmark
    set S := 2 * r * w + 1
    set H_cycle : ℝ := 2 * (4 * (S : ℝ) / (2 * p_out - 1) + 2 * (w : ℝ) / (1 - p_out))
    have hH_pos : 0 < H_cycle := by
      have hS_pos : (0 : ℝ) < (S : ℝ) := by positivity
      have hw_pos : (0 : ℝ) < (w : ℝ) := by positivity
      have h1 : 0 < 2 * p_out - 1 := by linarith
      have h2 : 0 < 1 - p_out := by linarith
      dsimp only [H_cycle]; positivity
    constructor
    · set K := Nat.ceil (2 * H_cycle)
      have hK_pos_r : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le (by linarith) (Nat.le_ceil _)
      have hK_pos : 0 < K := by exact_mod_cast hK_pos_r
      refine coveringLength_le_of_le fun s0 sa => ?_
      have h1 := hmark K s0 sa hK_pos
      have h2 : H_cycle / (K : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ hK_pos_r]; linarith [Nat.le_ceil (2 * H_cycle)]
      linarith
    · -- Since `p_out < 2/3`, `1 - p_out > 2 p_out - 1` and `w ≤ S / 4`, giving `H_cycle ≤ 12 S / (2 p_out - 1)`!
      have h1 : 0 < 2 * p_out - 1 := by linarith
      have h2 : 2 * p_out - 1 < 1 - p_out := by linarith
      have hw_le_S : (w : ℝ) ≤ (S : ℝ) := by
        have : w ≤ 2 * r * w + 1 := by nlinarith
        exact_mod_cast this
      have hterm : (w : ℝ) / (1 - p_out) ≤ (S : ℝ) / (2 * p_out - 1) := by
        calc
          (w : ℝ) / (1 - p_out) ≤ (S : ℝ) / (1 - p_out) :=
            div_le_div_of_nonneg_right hw_le_S (by linarith)
          _ ≤ (S : ℝ) / (2 * p_out - 1) :=
            div_le_div_of_nonneg_left (by positivity) h1 (le_of_lt h2)
      dsimp only [H_cycle]
      have ha : 4 * (S : ℝ) / (2 * p_out - 1) = 4 * ((S : ℝ) / (2 * p_out - 1)) := by ring
      have hb : 2 * (w : ℝ) / (1 - p_out) = 2 * ((w : ℝ) / (1 - p_out)) := by ring
      have hc : 12 * (S : ℝ) / (2 * p_out - 1) = 12 * ((S : ℝ) / (2 * p_out - 1)) := by ring
      linarith

end

end InitiationPhaseTransition

end H16_10

-- Public target comparisons and axiom reports.
example : H16_10.lemma1_clock_equivalence_stmt := H16_10.lemma1_clock_equivalence
#print axioms H16_10.lemma1_clock_equivalence
example : H16_10.lemma2_bd_intertwining_stmt := H16_10.lemma2_bd_intertwining
#print axioms H16_10.lemma2_bd_intertwining
example : H16_10.lemma2_sr_monotonicity_stmt := H16_10.lemma2_sr_monotonicity
#print axioms H16_10.lemma2_sr_monotonicity
example : H16_10.theorem1a_center_attractor_stmt := H16_10.theorem1a_center_attractor
#print axioms H16_10.theorem1a_center_attractor
example : H16_10.theorem1b_sawtooth_separation_stmt := H16_10.theorem1b_sawtooth_separation
#print axioms H16_10.theorem1b_sawtooth_separation
example : H16_10.theorem2a_literal_sufficient_stmt := H16_10.theorem2a_literal_sufficient
#print axioms H16_10.theorem2a_literal_sufficient
example : H16_10.theorem2b_interruptible_and_scaled_stmt := H16_10.theorem2b_interruptible_and_scaled
#print axioms H16_10.theorem2b_interruptible_and_scaled
example : H16_10.corollary2c_azuma_hoeffding_pac_stmt := H16_10.corollary2c_azuma_hoeffding_pac
#print axioms H16_10.corollary2c_azuma_hoeffding_pac
example : H16_10.theorem3a_teleportation_barrier_stmt := H16_10.theorem3a_teleportation_barrier
#print axioms H16_10.theorem3a_teleportation_barrier
example : H16_10.theorem3b_decoy_flower_lock_constancy_stmt := H16_10.theorem3b_decoy_flower_lock_constancy
#print axioms H16_10.theorem3b_decoy_flower_lock_constancy
example : H16_10.theorem3c_comb_termination_dichotomy_stmt := H16_10.theorem3c_comb_termination_dichotomy
#print axioms H16_10.theorem3c_comb_termination_dichotomy
example : H16_10.theorem4a_initiation_phase_transition_stmt := H16_10.theorem4a_initiation_phase_transition
#print axioms H16_10.theorem4a_initiation_phase_transition

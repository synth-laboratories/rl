import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace FrontierRL.CommittedNegativeInspection582

open Finset

noncomputable section

-- Section 1: Exact Problem Model (matching FRL-582 specification verbatim)

structure ContractInstance where
  n : ℕ
  m : ℕ
  r : ℕ
  q0 : Fin n → Fin m → ℚ
  qk : Fin m → Fin n → Fin r → ℚ
  c : Fin n → ℚ
  gamma : Fin m → ℚ
  R : Fin m → Fin r → ℚ
  tau : ℚ

def ValidInstance (J : ContractInstance) : Prop :=
  0 < J.n ∧
  0 < J.m ∧
  0 < J.r ∧
  (∀ i k, 0 ≤ J.q0 i k) ∧
  (∀ i, (∑ k : Fin J.m, J.q0 i k) = 1) ∧
  (∀ (i i' : Fin J.n), i < i' → ∀ (a b : Fin J.m), a < b →
    J.q0 i b * J.q0 i' a ≤ J.q0 i a * J.q0 i' b) ∧
  (∀ k i j, 0 ≤ J.qk k i j) ∧
  (∀ k i, (∑ j : Fin J.r, J.qk k i j) = 1) ∧
  (∀ k (i i' : Fin J.n), i < i' → ∀ (a b : Fin J.r), a < b →
    J.qk k i b * J.qk k i' a ≤ J.qk k i a * J.qk k i' b) ∧
  (∀ i, 0 ≤ J.c i) ∧
  (∀ (i i' : Fin J.n), i ≤ i' → J.c i ≤ J.c i') ∧
  (∀ k, 0 ≤ J.gamma k)

structure Contract (m r : ℕ) where
  p : Fin m → ℝ
  s : Fin m → ℝ
  t : Fin m → Fin r → ℝ

def FeasibleContract {m r : ℕ} (C : Contract m r) : Prop :=
  (∀ k, 0 ≤ C.p k ∧ C.p k ≤ 1) ∧
  (∀ k, 0 ≤ C.s k) ∧
  (∀ k j, 0 ≤ C.t k j ∧ C.t k j ≤ C.s k)

def DeterministicRationalContract {m r : ℕ} (C : Contract m r) : Prop :=
  (∀ k, C.p k = 0 ∨ C.p k = 1) ∧
  (∃ sQ : Fin m → ℚ, ∀ k, C.s k = (sQ k : ℝ)) ∧
  (∃ tQ : Fin m → Fin r → ℚ, ∀ k j, C.t k j = (tQ k j : ℝ))

def expReward (J : ContractInstance) (i : Fin J.n) : ℝ :=
  ∑ k : Fin J.m, ∑ j : Fin J.r, (J.q0 i k : ℝ) * (J.qk k i j : ℝ) * (J.R k j : ℝ)

def expPay (J : ContractInstance) (C : Contract J.m J.r) (i : Fin J.n) : ℝ :=
  ∑ k : Fin J.m, (J.q0 i k : ℝ) *
    ((1 - C.p k) * C.s k + C.p k * ∑ j : Fin J.r, (J.qk k i j : ℝ) * C.t k j)

def expInsp (J : ContractInstance) (C : Contract J.m J.r) (i : Fin J.n) : ℝ :=
  ∑ k : Fin J.m, (J.q0 i k : ℝ) * (J.gamma k : ℝ) * C.p k

def expCost (J : ContractInstance) (C : Contract J.m J.r) (i : Fin J.n) : ℝ :=
  expPay J C i + expInsp J C i

def actionUtility (J : ContractInstance) (C : Contract J.m J.r) (i : Fin J.n) : ℝ :=
  expReward J i - expCost J C i

def providerPayoff (J : ContractInstance) (C : Contract J.m J.r) (i : Fin J.n) : ℝ :=
  expPay J C i - (J.c i : ℝ)

def IsBestResponse (J : ContractInstance) (C : Contract J.m J.r) (i : Fin J.n) : Prop :=
  ∀ i' : Fin J.n, providerPayoff J C i' ≤ providerPayoff J C i

def bestResponses (J : ContractInstance) (C : Contract J.m J.r) : Finset (Fin J.n) :=
  letI := Classical.decPred (IsBestResponse J C)
  Finset.univ.filter (fun i => IsBestResponse J C i)

lemma mem_bestResponses {J : ContractInstance} {C : Contract J.m J.r} {i : Fin J.n} :
    i ∈ bestResponses J C ↔ IsBestResponse J C i := by
  classical
  simp [bestResponses]

lemma bestResponses_nonempty (J : ContractInstance) (hn : 0 < J.n) (C : Contract J.m J.r) :
    (bestResponses J C).Nonempty := by
  have huniv : (Finset.univ : Finset (Fin J.n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (providerPayoff J C) huniv
  refine ⟨i, mem_bestResponses.mpr ?_⟩
  intro i'
  exact hi i' (Finset.mem_univ i')

def inducedUtility (J : ContractInstance) (C : Contract J.m J.r) : ℝ :=
  letI := Classical.dec (bestResponses J C).Nonempty
  if h : (bestResponses J C).Nonempty then
    (bestResponses J C).sup' h (fun i => actionUtility J C i)
  else 0

lemma actionUtility_le_inducedUtility {J : ContractInstance} {C : Contract J.m J.r} {i : Fin J.n}
    (hi : IsBestResponse J C i) :
    actionUtility J C i ≤ inducedUtility J C := by
  have hmem : i ∈ bestResponses J C := mem_bestResponses.mpr hi
  have hne : (bestResponses J C).Nonempty := ⟨i, hmem⟩
  unfold inducedUtility
  rw [dif_pos hne]
  exact Finset.le_sup' (fun j => actionUtility J C j) hmem

lemma inducedUtility_le_of_forall {J : ContractInstance} (hn : 0 < J.n)
    {C : Contract J.m J.r} {B : ℝ}
    (hB : ∀ i : Fin J.n, IsBestResponse J C i → actionUtility J C i ≤ B) :
    inducedUtility J C ≤ B := by
  have hne := bestResponses_nonempty J hn C
  unfold inducedUtility
  rw [dif_pos hne]
  refine Finset.sup'_le hne _ ?_
  intro i hi
  exact hB i (mem_bestResponses.mp hi)

lemma exists_bestResponse_eq_inducedUtility {J : ContractInstance} (hn : 0 < J.n)
    (C : Contract J.m J.r) :
    ∃ i : Fin J.n, IsBestResponse J C i ∧ inducedUtility J C = actionUtility J C i := by
  have hne := bestResponses_nonempty J hn C
  obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup' hne (fun j => actionUtility J C j)
  refine ⟨i, mem_bestResponses.mp hi, ?_⟩
  unfold inducedUtility
  rw [dif_pos hne]
  exact hmax

lemma inducedUtility_lt_of_forall {J : ContractInstance} (hn : 0 < J.n)
    {C : Contract J.m J.r} {B : ℝ}
    (hB : ∀ i : Fin J.n, IsBestResponse J C i → actionUtility J C i < B) :
    inducedUtility J C < B := by
  obtain ⟨i, hi, heq⟩ := exists_bestResponse_eq_inducedUtility hn C
  rw [heq]
  exact hB i hi

lemma expPay_nonneg {J : ContractInstance} (hV : ValidInstance J)
    {C : Contract J.m J.r} (hC : FeasibleContract C) (i : Fin J.n) :
    0 ≤ expPay J C i := by
  rcases hV with ⟨_, _, _, hq0_nn, _, _, hqk_nn, _, _, _, _, _⟩
  rcases hC with ⟨hp, hs, ht⟩
  unfold expPay
  refine Finset.sum_nonneg ?_
  intro k _
  have hq0 : (0 : ℝ) ≤ (J.q0 i k : ℝ) := by exact_mod_cast hq0_nn i k
  have h1 : 0 ≤ (1 - C.p k) * C.s k := mul_nonneg (sub_nonneg.mpr (hp k).2) (hs k)
  have h2 : 0 ≤ C.p k * ∑ j : Fin J.r, (J.qk k i j : ℝ) * C.t k j := by
    refine mul_nonneg (hp k).1 (Finset.sum_nonneg ?_)
    intro j _
    exact mul_nonneg (by exact_mod_cast hqk_nn k i j) (ht k j).1
  exact mul_nonneg hq0 (add_nonneg h1 h2)

lemma expInsp_nonneg {J : ContractInstance} (hV : ValidInstance J)
    {C : Contract J.m J.r} (hC : FeasibleContract C) (i : Fin J.n) :
    0 ≤ expInsp J C i := by
  rcases hV with ⟨_, _, _, hq0_nn, _, _, _, _, _, _, _, hgamma_nn⟩
  rcases hC with ⟨hp, _, _⟩
  unfold expInsp
  refine Finset.sum_nonneg ?_
  intro k _
  have hq0 : (0 : ℝ) ≤ (J.q0 i k : ℝ) := by exact_mod_cast hq0_nn i k
  have hg : (0 : ℝ) ≤ (J.gamma k : ℝ) := by exact_mod_cast hgamma_nn k
  exact mul_nonneg (mul_nonneg hq0 hg) (hp k).1

-- Proposition 1 algebraic core: finite disjunction of real quadratic systems
theorem quadratic_existential_equiv (J : ContractInstance) (hn : 0 < J.n) :
    (∃ C : Contract J.m J.r, FeasibleContract C ∧ (J.tau : ℝ) ≤ inducedUtility J C) ↔
    (∃ iStar : Fin J.n, ∃ C : Contract J.m J.r,
      FeasibleContract C ∧ IsBestResponse J C iStar ∧ (J.tau : ℝ) ≤ actionUtility J C iStar) := by
  constructor
  · rintro ⟨C, hC, hU⟩
    obtain ⟨iStar, hBR, heq⟩ := exists_bestResponse_eq_inducedUtility hn C
    exact ⟨iStar, C, hC, hBR, heq ▸ hU⟩
  · rintro ⟨iStar, C, hC, hBR, hU⟩
    exact ⟨C, hC, le_trans hU (actionUtility_le_inducedUtility hBR)⟩

-- Section 2: Utility Helpers (Rational Size Bounds and Signal Sum Decomposition)

def RatBounded (q : ℚ) (N D : ℕ) : Prop :=
  q.num.natAbs ≤ N ∧ q.den ≤ D

lemma ratBounded_of_eq_div (q : ℚ) (a : ℤ) (b : ℕ) (hb : 0 < b)
    (hq : q = (a : ℚ) / (b : ℚ)) :
    RatBounded q a.natAbs b := by
  have hb_ne_nat : b ≠ 0 := Nat.ne_of_gt hb
  have hb_ne_q : (b : ℚ) ≠ 0 := by exact_mod_cast hb_ne_nat
  have hden_ne_q : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have hq_canon : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  have hcross_q : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    have h1 : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := hq_canon.symm.trans hq
    field_simp [hden_ne_q, hb_ne_q] at h1
    linarith
  have hcross_z : q.num * (b : ℤ) = a * (q.den : ℤ) := by
    exact_mod_cast hcross_q
  have hcross_nat : q.num.natAbs * b = a.natAbs * q.den := by
    have h := congrArg Int.natAbs hcross_z
    simpa [Int.natAbs_mul] using h
  have hdvd : q.den ∣ b := by
    have h1 : q.den ∣ q.num.natAbs * b := ⟨a.natAbs, by rw [hcross_nat, mul_comm]⟩
    exact q.reduced.symm.dvd_of_dvd_mul_left h1
  have hden_le : q.den ≤ b := Nat.le_of_dvd hb hdvd
  have hnum_le : q.num.natAbs ≤ a.natAbs := by
    have hmul : q.num.natAbs * b ≤ a.natAbs * b := by
      rw [hcross_nat]
      exact Nat.mul_le_mul_left a.natAbs hden_le
    exact Nat.le_of_mul_le_mul_right hmul hb
  exact ⟨hnum_le, hden_le⟩

lemma ratBounded_mono {q : ℚ} {N₁ N₂ D₁ D₂ : ℕ}
    (h : RatBounded q N₁ D₁) (hN : N₁ ≤ N₂) (hD : D₁ ≤ D₂) :
    RatBounded q N₂ D₂ :=
  ⟨le_trans h.1 hN, le_trans h.2 hD⟩

lemma sum_fin_signals {α : Type*} [AddCommMonoid α] (M : ℕ) (f : Fin (2 * M + 2) → α) :
    (∑ k : Fin (2 * M + 2), f k) =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ +
      ∑ v : Fin M, (f ⟨2 * v.1 + 2, by omega⟩ + f ⟨2 * v.1 + 3, by omega⟩) := by
  induction M with
  | zero =>
    rw [Fin.sum_univ_two]
    simp
  | succ M ih =>
    have hsplit : ∀ g : Fin (2 * M + 4) → α,
        (∑ k : Fin (2 * M + 4), g k) =
          (∑ k : Fin (2 * M + 2), g ⟨k.1, by omega⟩) +
          (g ⟨2 * M + 2, by omega⟩ + g ⟨2 * M + 3, by omega⟩) := by
      intro g
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, add_assoc]
      rfl
    have hcast : 2 * (M + 1) + 2 = 2 * M + 4 := by omega
    have h1 := hsplit (fun k => f ⟨k.1, by omega⟩)
    have h2 : (∑ k : Fin (2 * (M + 1) + 2), f k) =
        ∑ k : Fin (2 * M + 4), f ⟨k.1, by omega⟩ := by
      refine Finset.sum_equiv (finCongr hcast) ?_ ?_
      · intro x
        simp
      · intro x _
        rfl
    rw [h2, h1, ih (fun k => f ⟨k.1, by omega⟩)]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last, add_assoc]

-- Section 3: Core Algebraic Lemmas (Lemmas 1, 2, and 3)

def Phi (y : ℝ) : ℝ :=
  if |y| ≤ 1 then 2 * Real.sqrt |y| - |y| / 2 else 1 + |y| / 2

-- Lemma 1: Single-Signal Cost Lower Bound
lemma single_signal_cost_lower_bound {p s t0 t1 : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs : 0 ≤ s)
    (ht0_lo : 0 ≤ t0) (ht0_hi : t0 ≤ s)
    (ht1_lo : 0 ≤ t1) (ht1_hi : t1 ≤ s) :
    let x0 := p * (s - t0)
    let x1 := p * (s - t1)
    Phi (x0 - x1) ≤ s - (x0 + x1) / 2 + p := by
  dsimp only
  set x0 := p * (s - t0)
  set x1 := p * (s - t1)
  set y := x0 - x1
  set mu := min x0 x1
  set s' := s - mu
  have hx0_nn : 0 ≤ x0 := mul_nonneg hp0 (sub_nonneg.mpr ht0_hi)
  have hx1_nn : 0 ≤ x1 := mul_nonneg hp0 (sub_nonneg.mpr ht1_hi)
  have hx0_le_ps : x0 ≤ p * s := by nlinarith
  have hx1_le_ps : x1 ≤ p * s := by nlinarith
  have hx0_le_s : x0 ≤ s := by nlinarith
  have hmu_nn : 0 ≤ mu := le_min hx0_nn hx1_nn
  have hs'_nn : 0 ≤ s' := sub_nonneg.mpr (le_trans (min_le_left x0 x1) hx0_le_s)
  have habs_eq : |y| = max x0 x1 - mu := by
    rcases le_total x0 x1 with h | h
    · have hmax : max x0 x1 = x1 := max_eq_right h
      have hmin : mu = x0 := min_eq_left h
      rw [hmax, hmin, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · have hmax : max x0 x1 = x0 := max_eq_left h
      have hmin : mu = x1 := min_eq_right h
      rw [hmax, hmin, abs_of_nonneg (sub_nonneg.mpr h)]
  have hsum_eq : x0 + x1 = max x0 x1 + mu := by
    rcases le_total x0 x1 with h | h
    · rw [max_eq_right h, show mu = x0 from min_eq_left h]; ring
    · rw [max_eq_left h, show mu = x1 from min_eq_right h]
  have hlhs_eq : s - (x0 + x1) / 2 + p = s' + p - |y| / 2 := by
    have h1 : s' = s - mu := rfl
    linarith
  have hps'_ge : |y| ≤ p * s' := by
    have hmax_le : max x0 x1 ≤ p * s := max_le hx0_le_ps hx1_le_ps
    have hp_mu : p * mu ≤ mu := by nlinarith
    have h1 : p * s' = p * s - p * mu := by dsimp only [s']; ring
    linarith
  rw [hlhs_eq]
  unfold Phi
  split_ifs with hy
  · have hsq : 0 ≤ (Real.sqrt s' - Real.sqrt p) ^ 2 := sq_nonneg _
    have hamgm : 2 * Real.sqrt (p * s') ≤ s' + p := by
      have h1 : (Real.sqrt s' - Real.sqrt p) ^ 2 =
          s' + p - 2 * (Real.sqrt s' * Real.sqrt p) := by
        rw [sub_sq, Real.sq_sqrt hs'_nn, Real.sq_sqrt hp0]
        ring
      have h2 : Real.sqrt (p * s') = Real.sqrt s' * Real.sqrt p := by
        rw [mul_comm, Real.sqrt_mul hs'_nn]
      linarith
    have hsqrt_le : Real.sqrt |y| ≤ Real.sqrt (p * s') := Real.sqrt_le_sqrt hps'_ge
    linarith
  · push_neg at hy
    have hp_pos : 0 < p := by
      by_contra hnp
      have hp0' : p = 0 := le_antisymm (le_of_not_gt hnp) hp0
      rw [hp0', zero_mul] at hps'_ge
      linarith
    have hprod_nn : 0 ≤ p * (s' + p - 1 - |y|) := by
      have hid : p * (s' + p - 1 - |y|) = (p * s' - |y|) + (1 - p) * (|y| - p) := by ring
      rw [hid]
      have h1 : 0 ≤ p * s' - |y| := sub_nonneg.mpr hps'_ge
      have h2 : 0 ≤ (1 - p) * (|y| - p) := mul_nonneg (sub_nonneg.mpr hp1) (by linarith)
      linarith
    have hsp : 1 + |y| ≤ s' + p := by
      nlinarith
    linarith

-- Lemma 2(1): Linear coercivity
lemma phi_linear_coercivity (z : ℝ) : |z| / 2 ≤ Phi z := by
  unfold Phi
  split_ifs with hz
  · have hz_nn : 0 ≤ |z| := abs_nonneg z
    have hle_sqrt : |z| ≤ Real.sqrt |z| := by
      have h1 : |z| ^ 2 ≤ |z| := by nlinarith
      calc |z| = Real.sqrt (|z| ^ 2) := (Real.sqrt_sq hz_nn).symm
        _ ≤ Real.sqrt |z| := Real.sqrt_le_sqrt h1
    linarith
  · linarith [abs_nonneg z]

lemma phi_nonneg (z : ℝ) : 0 ≤ Phi z :=
  le_trans (by linarith [abs_nonneg z]) (phi_linear_coercivity z)

-- Lemma 2(2): Anchor bound at z = 32
lemma phi_anchor_bound (z : ℝ) :
    17 - (17 : ℝ) / 32 * max (32 - z) 0 ≤ Phi z := by
  by_cases h32 : 32 ≤ z
  · have hmax : max (32 - z) 0 = 0 := max_eq_right (by linarith)
    have habs : |z| = z := abs_of_nonneg (by linarith)
    have hgt1 : ¬ |z| ≤ 1 := by linarith
    rw [hmax]
    unfold Phi
    rw [if_neg hgt1, habs]
    linarith
  · push_neg at h32
    have hmax : max (32 - z) 0 = 32 - z := max_eq_left (by linarith)
    rw [hmax]
    have hlin : 17 - (17 : ℝ) / 32 * (32 - z) = (17 : ℝ) / 32 * z := by ring
    rw [hlin]
    by_cases h1 : 1 < z
    · have habs : |z| = z := abs_of_nonneg (by linarith)
      have hgt1 : ¬ |z| ≤ 1 := by linarith
      unfold Phi
      rw [if_neg hgt1, habs]
      linarith
    · push_neg at h1
      by_cases h0 : 0 ≤ z
      · have habs : |z| = z := abs_of_nonneg h0
        have hle1 : |z| ≤ 1 := by linarith
        unfold Phi
        rw [if_pos hle1, habs]
        have hle_sqrt : z ≤ Real.sqrt z := by
          have hsq : z ^ 2 ≤ z := by nlinarith
          calc z = Real.sqrt (z ^ 2) := (Real.sqrt_sq h0).symm
            _ ≤ Real.sqrt z := Real.sqrt_le_sqrt hsq
        linarith
      · push_neg at h0
        have hneg : (17 : ℝ) / 32 * z ≤ 0 := by linarith
        exact le_trans hneg (phi_nonneg z)

-- Lemma 2(3): Strict concavity margin on [-1, 1]
lemma phi_concavity_margin {z : ℝ} (hz : |z| ≤ 1) :
    (3 : ℝ) / 2 * |z| + (1 : ℝ) / 2 * min |z| (1 - |z|) ≤ Phi z := by
  unfold Phi
  rw [if_pos hz]
  set u := |z|
  set t := Real.sqrt u
  have hu0 : 0 ≤ u := abs_nonneg z
  have ht0 : 0 ≤ t := Real.sqrt_nonneg u
  have ht_sq : t ^ 2 = u := Real.sq_sqrt hu0
  have ht1 : t ≤ 1 := by
    have : t ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hz
    simpa using this
  by_cases hhalf : u ≤ 1 / 2
  · have hmin : min u (1 - u) = u := min_eq_left (by linarith)
    rw [hmin]
    have h1mt : 1 / 4 ≤ 1 - t := by
      have hprod : (1 - t) * (1 + t) = 1 - u := by nlinarith
      nlinarith
    have hu_le_t : u ≤ t := by nlinarith
    nlinarith
  · push_neg at hhalf
    have hmin : min u (1 - u) = 1 - u := min_eq_right (by linarith)
    rw [hmin]
    have ht_gt : 1 / 2 < t := by nlinarith
    have h1 : 1 - u = (1 - t) * (1 + t) := by nlinarith
    nlinarith

-- Lemma 2(4): Super-unit tail
lemma phi_super_unit_tail {z : ℝ} (hz : 1 < |z|) :
    Phi z = (3 : ℝ) / 2 + (1 : ℝ) / 2 * (|z| - 1) := by
  unfold Phi
  rw [if_neg (not_le.mpr hz)]
  ring

-- Lemma 3(a): Quantitative pair excess nonnegativity
lemma pair_excess_nonneg {a b eta : ℝ} (heta : 0 ≤ eta) (hab : 1 - eta ≤ a + b) :
    0 ≤ Phi a + Phi b - ((3 : ℝ) / 2 - (3 : ℝ) / 2 * eta) := by
  by_cases ha : 1 < |a|
  · have hPa := phi_super_unit_tail ha
    have hPb := phi_nonneg b
    linarith
  · push_neg at ha
    by_cases hb : 1 < |b|
    · have hPb := phi_super_unit_tail hb
      have hPa := phi_nonneg a
      linarith
    · push_neg at hb
      have hPa := phi_concavity_margin ha
      have hPb := phi_concavity_margin hb
      have hmin_a : 0 ≤ min |a| (1 - |a|) := le_min (abs_nonneg a) (by linarith)
      have hmin_b : 0 ≤ min |b| (1 - |b|) := le_min (abs_nonneg b) (by linarith)
      have ha_le : a ≤ |a| := le_abs_self a
      have hb_le : b ≤ |b| := le_abs_self b
      linarith

-- Lemma 3(b): Quantitative binary rounding bound
lemma pair_binary_rounding {a b eta : ℝ} (heta : 0 ≤ eta) (hab : 1 - eta ≤ a + b) :
    let delta := Phi a + Phi b - ((3 : ℝ) / 2 - (3 : ℝ) / 2 * eta)
    min |a| |a - 1| ≤ 2 * delta + eta := by
  dsimp only
  set delta := Phi a + Phi b - ((3 : ℝ) / 2 - (3 : ℝ) / 2 * eta) with hdelta
  have hdelta_nn : 0 ≤ delta := pair_excess_nonneg heta hab
  by_cases ha0 : a < 0
  · have hmin_eq : min |a| |a - 1| = |a| := by
      rw [abs_of_neg ha0, abs_of_neg (by linarith)]
      exact min_eq_left (by linarith)
    rw [hmin_eq]
    by_cases hb1 : 1 ≤ |b|
    · have hPb : (3 : ℝ) / 2 ≤ Phi b := by
        rcases eq_or_lt_of_le hb1 with hbeq | hblt
        · unfold Phi
          rw [if_pos (le_of_eq hbeq.symm), ← hbeq]
          norm_num
        · rw [phi_super_unit_tail hblt]
          linarith
      have hPa := phi_linear_coercivity a
      linarith
    · push_neg at hb1
      have hb_lt : b < 1 := lt_of_le_of_lt (le_abs_self b) hb1
      rw [abs_of_neg ha0]
      linarith
  · push_neg at ha0
    by_cases ha1 : 1 < a
    · have habs_a : |a| = a := abs_of_nonneg ha0
      have hmin_eq : min |a| |a - 1| = a - 1 := by
        rw [habs_a, abs_of_pos (by linarith)]
        exact min_eq_right (by linarith)
      rw [hmin_eq]
      have hPa : Phi a = (3 : ℝ) / 2 + (1 : ℝ) / 2 * (a - 1) := by
        have h1 : 1 < |a| := by rwa [habs_a]
        simpa [habs_a] using phi_super_unit_tail h1
      have hPb := phi_nonneg b
      linarith
    · push_neg at ha1
      have habs_a : |a| = a := abs_of_nonneg ha0
      have habs_a1 : |a - 1| = 1 - a := by
        rw [abs_of_nonpos (by linarith)]
        ring
      have hle_a : |a| ≤ 1 := by linarith
      have hPa : (3 : ℝ) / 2 * a + (1 : ℝ) / 2 * min a (1 - a) ≤ Phi a := by
        simpa [habs_a] using phi_concavity_margin hle_a
      rw [habs_a, habs_a1]
      by_cases hb1 : |b| ≤ 1
      · have hPb := phi_concavity_margin hb1
        have hmin_b : 0 ≤ min |b| (1 - |b|) := le_min (abs_nonneg b) (by linarith)
        have hb_le : b ≤ |b| := le_abs_self b
        linarith
      · push_neg at hb1
        have hPb := phi_super_unit_tail hb1
        linarith

-- Section 4: Exact Cover by 3-Sets (X3C) and Explicit Polynomial-Time Reduction

structure X3CInstance where
  q : ℕ
  M : ℕ
  sets : Fin M → Finset (Fin (3 * q))
  card_eq_three : ∀ v : Fin M, (sets v).card = 3

def HasExactCover (I : X3CInstance) : Prop :=
  ∃ S : Finset (Fin I.M), ∀ u : Fin (3 * I.q),
    (S.filter (fun v => u ∈ I.sets v)).card = 1

lemma hasExactCover_iff_indicator (I : X3CInstance) :
    HasExactCover I ↔
      ∃ z : Fin I.M → ℕ, (∀ v, z v = 0 ∨ z v = 1) ∧
        ∀ u : Fin (3 * I.q), (∑ v : Fin I.M, if u ∈ I.sets v then z v else 0) = 1 := by
  constructor
  · rintro ⟨S, hS⟩
    refine ⟨fun v => if v ∈ S then 1 else 0, ?_, ?_⟩
    · intro v
      dsimp only
      split_ifs <;> simp
    · intro u
      have hrewrite :
          (∑ v : Fin I.M, if u ∈ I.sets v then (if v ∈ S then 1 else 0) else 0) =
            ∑ v ∈ S.filter (fun v => u ∈ I.sets v), 1 := by
        rw [Finset.sum_filter, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => v ∈ S)]
        have hzero :
            (∑ x ∈ Finset.univ.filter (fun v => ¬ v ∈ S),
              if u ∈ I.sets x then (if x ∈ S then 1 else 0) else 0) = 0 := by
          refine Finset.sum_eq_zero ?_
          intro x hx
          have hns : x ∉ S := (Finset.mem_filter.mp hx).2
          simp [hns]
        rw [hzero, add_zero]
        have hdom : Finset.univ.filter (fun v => v ∈ S) = S := by
          ext x; simp
        rw [hdom]
        refine Finset.sum_congr rfl ?_
        intro x hx
        simp [hx]
      rw [hrewrite, ← Finset.card_eq_sum_ones]
      exact hS u
  · rintro ⟨z, hz01, hsum⟩
    refine ⟨Finset.univ.filter (fun v => z v = 1), ?_⟩
    intro u
    have hrewrite :
        ((Finset.univ.filter (fun v => z v = 1)).filter (fun v => u ∈ I.sets v)).card =
          ∑ v : Fin I.M, if u ∈ I.sets v then z v else 0 := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro v _
      rcases hz01 v with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hrewrite]
    exact hsum u

lemma hasExactCover_of_q_zero {I : X3CInstance} (hq : I.q = 0) : HasExactCover I := by
  refine ⟨∅, ?_⟩
  intro u
  have : u.1 < 3 * I.q := u.2
  omega

lemma not_hasExactCover_of_M_lt_q {I : X3CInstance} (hMq : I.M < I.q) : ¬ HasExactCover I := by
  rintro ⟨S, hS⟩
  have h1 : 3 * I.q = ∑ u : Fin (3 * I.q), (S.filter (fun v => u ∈ I.sets v)).card := by
    simp [hS]
  have h2 : (∑ u : Fin (3 * I.q), (S.filter (fun v => u ∈ I.sets v)).card) =
      ∑ v ∈ S, (I.sets v).card := by
    calc (∑ u : Fin (3 * I.q), (S.filter (fun v => u ∈ I.sets v)).card)
        = ∑ u : Fin (3 * I.q), ∑ v ∈ S, if u ∈ I.sets v then 1 else 0 := by
          refine Finset.sum_congr rfl ?_
          intro u _
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      _ = ∑ v ∈ S, ∑ u : Fin (3 * I.q), if u ∈ I.sets v then 1 else 0 := Finset.sum_comm
      _ = ∑ v ∈ S, (I.sets v).card := by
          refine Finset.sum_congr rfl ?_
          intro v _
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          congr 1
          ext u
          simp
  have h3 : (∑ v ∈ S, (I.sets v).card) = 3 * S.card := by
    simp [I.card_eq_three, mul_comm]
  have h4 : S.card ≤ I.M := by
    calc S.card ≤ (Finset.univ : Finset (Fin I.M)).card := Finset.card_le_univ S
      _ = I.M := Fintype.card_fin I.M
  omega

-- Main-case dimensions and index constructors

def redL (I : X3CInstance) : ℕ := I.M + 3 * I.q

def sigReward (M : ℕ) : Fin (2 * M + 2) := ⟨0, by omega⟩
def sigAnchor (M : ℕ) : Fin (2 * M + 2) := ⟨1, by omega⟩
def posSig {M : ℕ} (v : Fin M) : Fin (2 * M + 2) := ⟨2 * v.1 + 2, by omega⟩
def negSig {M : ℕ} (v : Fin M) : Fin (2 * M + 2) := ⟨2 * v.1 + 3, by omega⟩

def lowerAct (I : X3CInstance) (ℓ : Fin (redL I + 1)) : Fin (2 * redL I + 3) := ⟨ℓ.1, by omega⟩
def targetAct (I : X3CInstance) : Fin (2 * redL I + 3) := ⟨redL I + 1, by omega⟩
def upperAct (I : X3CInstance) (ℓ : Fin (redL I + 1)) : Fin (2 * redL I + 3) :=
  ⟨2 * redL I + 2 - ℓ.1, by omega⟩

-- Incidence matrix W0 (0/1 natural-valued) and cumulative suffix weights uWeight

def W0Nat (I : X3CInstance) (r : ℕ) (k : Fin (2 * I.M + 2)) : ℕ :=
  if hk : k.1 < 2 then 0
  else if hr : r < I.M then
    if (k.1 - 2) / 2 = r then 1 else 0
  else if hr2 : r < redL I then
    if k.1 % 2 = 0 then
      let v : Fin I.M := ⟨(k.1 - 2) / 2, by omega⟩
      let u : Fin (3 * I.q) := ⟨r - I.M, by dsimp only [redL] at hr2; omega⟩
      if u ∈ I.sets v then 1 else 0
    else 0
  else 0

lemma W0Nat_sigReward (I : X3CInstance) (r : ℕ) : W0Nat I r (sigReward I.M) = 0 := by
  simp [W0Nat, sigReward]

lemma W0Nat_sigAnchor (I : X3CInstance) (r : ℕ) : W0Nat I r (sigAnchor I.M) = 0 := by
  simp [W0Nat, sigAnchor]

lemma W0Nat_posSig_lt_M (I : X3CInstance) {r : ℕ} (hr : r < I.M) (v : Fin I.M) :
    W0Nat I r (posSig v) = if v.1 = r then 1 else 0 := by
  have hk : ¬ (2 * v.1 + 2 < 2) := by omega
  simp [W0Nat, posSig, hk, hr]

lemma W0Nat_negSig_lt_M (I : X3CInstance) {r : ℕ} (hr : r < I.M) (v : Fin I.M) :
    W0Nat I r (negSig v) = if v.1 = r then 1 else 0 := by
  have hk : ¬ (2 * v.1 + 3 < 2) := by omega
  have hdiv : (2 * v.1 + 1) / 2 = v.1 := by omega
  simp [W0Nat, negSig, hk, hr, hdiv]

lemma W0Nat_posSig_elem (I : X3CInstance) (u : Fin (3 * I.q)) (v : Fin I.M) :
    W0Nat I (I.M + u.1) (posSig v) = if u ∈ I.sets v then 1 else 0 := by
  have hk : ¬ (2 * v.1 + 2 < 2) := by omega
  have hr1 : ¬ (I.M + u.1 < I.M) := by omega
  have hr2 : I.M + u.1 < redL I := by dsimp only [redL]; omega
  have hmod : (2 * v.1 + 2) % 2 = 0 := by omega
  simp [W0Nat, posSig, hk, hr1, hr2, hmod]

lemma W0Nat_negSig_elem (I : X3CInstance) (u : Fin (3 * I.q)) (v : Fin I.M) :
    W0Nat I (I.M + u.1) (negSig v) = 0 := by
  have hk : ¬ (2 * v.1 + 3 < 2) := by omega
  have hr1 : ¬ (I.M + u.1 < I.M) := by omega
  have hr2 : I.M + u.1 < redL I := by dsimp only [redL]; omega
  simp [W0Nat, negSig, hk, hr1, hr2]

def uCount (I : X3CInstance) (ℓ : ℕ) (k : Fin (2 * I.M + 2)) : ℕ :=
  ∑ h ∈ Finset.Ico ℓ (redL I), W0Nat I h k

lemma uCount_end (I : X3CInstance) (k : Fin (2 * I.M + 2)) :
    uCount I (redL I) k = 0 := by
  simp [uCount]

lemma uCount_succ (I : X3CInstance) {ℓ : ℕ} (hℓ : ℓ < redL I) (k : Fin (2 * I.M + 2)) :
    uCount I ℓ k = W0Nat I ℓ k + uCount I (ℓ + 1) k := by
  unfold uCount
  exact Finset.sum_eq_sum_Ico_succ_bot hℓ (fun h => W0Nat I h k)

lemma uCount_antitone (I : X3CInstance) {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) (k : Fin (2 * I.M + 2)) :
    uCount I ℓ₂ k ≤ uCount I ℓ₁ k := by
  unfold uCount
  refine Finset.sum_le_sum_of_subset ?_
  intro x hx
  simp only [Finset.mem_Ico] at hx ⊢
  omega

lemma uCount_zero_le_four (I : X3CInstance) (k : Fin (2 * I.M + 2)) :
    uCount I 0 k ≤ 4 := by
  by_cases hk : k.1 < 2
  · have hzero : uCount I 0 k = 0 := by
      unfold uCount
      refine Finset.sum_eq_zero ?_
      intro h _
      simp [W0Nat, hk]
    omega
  · have hsplit : uCount I 0 k =
        (∑ h ∈ Finset.Ico 0 I.M, W0Nat I h k) +
        (∑ h ∈ Finset.Ico I.M (redL I), W0Nat I h k) := by
      unfold uCount
      have hle : I.M ≤ redL I := by dsimp only [redL]; omega
      exact (Finset.sum_Ico_consecutive (fun h => W0Nat I h k) (Nat.zero_le I.M) hle).symm
    set v : Fin I.M := ⟨(k.1 - 2) / 2, by omega⟩
    have hpart1 : (∑ h ∈ Finset.Ico 0 I.M, W0Nat I h k) = 1 := by
      have hcongr : (∑ h ∈ Finset.Ico 0 I.M, W0Nat I h k) =
          ∑ h ∈ Finset.Ico 0 I.M, if h = v.1 then 1 else 0 := by
        refine Finset.sum_congr rfl ?_
        intro h hh
        have hlt : h < I.M := (Finset.mem_Ico.mp hh).2
        simp [W0Nat, hk, hlt, v, eq_comm]
      rw [hcongr, Finset.sum_ite_eq']
      simp [v.2]
    have hpart2 : (∑ h ∈ Finset.Ico I.M (redL I), W0Nat I h k) ≤ 3 := by
      by_cases hmod : k.1 % 2 = 0
      · have hshift : (∑ h ∈ Finset.Ico I.M (redL I), W0Nat I h k) =
            ∑ u : Fin (3 * I.q), if u ∈ I.sets v then 1 else 0 := by
          have hico : (∑ h ∈ Finset.Ico I.M (redL I), W0Nat I h k) =
              ∑ j ∈ Finset.Ico 0 (3 * I.q), W0Nat I (j + I.M) k := by
            symm
            rw [Finset.sum_Ico_add' (fun h => W0Nat I h k) 0 (3 * I.q) I.M]
            simp [redL, add_comm]
          rw [hico, Nat.Ico_zero_eq_range,
            ← Fin.sum_univ_eq_sum_range (fun j => W0Nat I (j + I.M) k) (3 * I.q)]
          refine Finset.sum_congr rfl ?_
          intro u _
          have hr1 : ¬ (u.1 + I.M < I.M) := by omega
          have hr2 : u.1 + I.M < redL I := by dsimp only [redL]; omega
          simp [W0Nat, hk, hr1, hr2, hmod, v]
        rw [hshift]
        have hcard : (∑ u : Fin (3 * I.q), if u ∈ I.sets v then 1 else 0) = (I.sets v).card := by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          congr 1
          ext u
          simp
        rw [hcard, I.card_eq_three v]
      · have hzero : (∑ h ∈ Finset.Ico I.M (redL I), W0Nat I h k) = 0 := by
          refine Finset.sum_eq_zero ?_
          intro h hh
          have hr1 : ¬ (h < I.M) := by
            have := (Finset.mem_Ico.mp hh).1
            omega
          have hr2 : h < redL I := (Finset.mem_Ico.mp hh).2
          simp [W0Nat, hk, hr1, hr2, hmod]
        omega
    omega

lemma uCount_le_four (I : X3CInstance) (ℓ : ℕ) (k : Fin (2 * I.M + 2)) :
    uCount I ℓ k ≤ 4 :=
  le_trans (uCount_antitone I (Nat.zero_le ℓ) k) (uCount_zero_le_four I k)

def uWeight (I : X3CInstance) (ℓ : ℕ) (k : Fin (2 * I.M + 2)) : ℚ :=
  (uCount I ℓ k : ℚ) / 16

lemma uWeight_nonneg (I : X3CInstance) (ℓ : ℕ) (k : Fin (2 * I.M + 2)) :
    0 ≤ uWeight I ℓ k := by
  unfold uWeight
  positivity

lemma uWeight_le_quarter (I : X3CInstance) (ℓ : ℕ) (k : Fin (2 * I.M + 2)) :
    uWeight I ℓ k ≤ 1 / 4 := by
  unfold uWeight
  have h : (uCount I ℓ k : ℚ) ≤ 4 := by exact_mod_cast uCount_le_four I ℓ k
  linarith

lemma uWeight_end (I : X3CInstance) (k : Fin (2 * I.M + 2)) :
    uWeight I (redL I) k = 0 := by
  simp [uWeight, uCount_end]

lemma uWeight_sub_succ (I : X3CInstance) {ℓ : ℕ} (hℓ : ℓ < redL I) (k : Fin (2 * I.M + 2)) :
    uWeight I ℓ k - uWeight I (ℓ + 1) k = (W0Nat I ℓ k : ℚ) / 16 := by
  unfold uWeight
  have h := uCount_succ I hℓ k
  have hq : (uCount I ℓ k : ℚ) = (W0Nat I ℓ k : ℚ) + (uCount I (ℓ + 1) k : ℚ) := by
    exact_mod_cast h
  linarith

lemma uWeight_antitone (I : X3CInstance) {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) (k : Fin (2 * I.M + 2)) :
    uWeight I ℓ₂ k ≤ uWeight I ℓ₁ k := by
  unfold uWeight
  have hq : (uCount I ℓ₂ k : ℚ) ≤ (uCount I ℓ₁ k : ℚ) := by
    exact_mod_cast uCount_antitone I h k
  linarith

-- Main reduction instance reduceX3CMain

def qk0Main (I : X3CInstance) (k : Fin (2 * I.M + 2)) (i : Fin (2 * redL I + 3)) : ℚ :=
  if k.1 = 0 then
    if i.1 ≤ redL I then 1 / 2 + 1 / (128 * (I.M : ℚ)) else 1 / 2
  else if k.1 = 1 then
    if i.1 ≤ redL I then 7 / 8
    else if i.1 = redL I + 1 then 1 / 2
    else 1 / 8
  else
    if i.1 ≤ redL I then 1 / 2 + uWeight I i.1 k
    else if i.1 = redL I + 1 then 1 / 2
    else 1 / 2 - uWeight I (2 * redL I + 2 - i.1) k

def reduceX3CMain (I : X3CInstance) : ContractInstance where
  n := 2 * redL I + 3
  m := 2 * I.M + 2
  r := 2
  q0 := fun _ k => if k.1 < 2 then 1 / 4 else 1 / (4 * (I.M : ℚ))
  qk := fun k i j => if j.1 = 0 then qk0Main I k i else 1 - qk0Main I k i
  c := fun i =>
    if i.1 ≤ redL I then (i.1 : ℚ) / (64 * (I.M : ℚ))
    else if i.1 = redL I + 1 then 3 + (redL I : ℚ) / (64 * (I.M : ℚ))
    else 6 + ((i.1 - 2 : ℕ) : ℚ) / (64 * (I.M : ℚ))
  gamma := fun _ => 1
  R := fun k j => if k.1 = 0 ∧ j.1 = 1 then 3072 * (I.M : ℚ) else 0
  tau := (3072 * (I.M : ℚ) - 37) / 8

-- Lemma 4: Validity, strict positivity, monotonicity, and rational bounds for reduceX3CMain

lemma qk0Main_bounds (I : X3CInstance) (hM : 1 ≤ I.M)
    (k : Fin (2 * I.M + 2)) (i : Fin (2 * redL I + 3)) :
    0 < qk0Main I k i ∧ qk0Main I k i < 1 := by
  have hMq : (1 : ℚ) ≤ (I.M : ℚ) := by exact_mod_cast hM
  unfold qk0Main
  split_ifs with hk0 hi0 hk1 hi1 hi1' hi2 hi2'
  · have heps_pos : (0 : ℚ) < 1 / (128 * (I.M : ℚ)) := by positivity
    have heps_le : 1 / (128 * (I.M : ℚ)) ≤ 1 / 128 := by
      have h1 : (128 : ℚ) ≤ 128 * (I.M : ℚ) := by linarith
      exact one_div_le_one_div_of_le (by norm_num) h1
    constructor <;> linarith
  · constructor <;> norm_num
  · constructor <;> norm_num
  · constructor <;> norm_num
  · constructor <;> norm_num
  · have h1 := uWeight_nonneg I i.1 k
    have h2 := uWeight_le_quarter I i.1 k
    constructor <;> linarith
  · constructor <;> norm_num
  · have h1 := uWeight_nonneg I (2 * redL I + 2 - i.1) k
    have h2 := uWeight_le_quarter I (2 * redL I + 2 - i.1) k
    constructor <;> linarith

lemma qk0Main_antitone (I : X3CInstance) (hM : 1 ≤ I.M)
    (k : Fin (2 * I.M + 2)) {i i' : Fin (2 * redL I + 3)} (hii' : i ≤ i') :
    qk0Main I k i' ≤ qk0Main I k i := by
  have hMq : (0 : ℚ) < (I.M : ℚ) := by exact_mod_cast (show 0 < I.M by omega)
  have hle_val : i.1 ≤ i'.1 := hii'
  unfold qk0Main
  by_cases hk0 : k.1 = 0
  · simp only [hk0, ↓reduceIte]
    split_ifs with h1 h2 h3
    · exact le_rfl
    · omega
    · have : (0 : ℚ) < 1 / (128 * (I.M : ℚ)) := by positivity
      linarith
    · exact le_rfl
  · by_cases hk1 : k.1 = 1
    · rw [if_neg hk0, if_pos hk1, if_neg hk0, if_pos hk1]
      split_ifs <;> first | omega | norm_num
    · rw [if_neg hk0, if_neg hk1, if_neg hk0, if_neg hk1]
      split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
      · have := uWeight_antitone I hle_val k
        linarith
      · omega
      · omega
      · have := uWeight_nonneg I i.1 k
        linarith
      · exact le_rfl
      · omega
      · have := uWeight_nonneg I (2 * redL I + 2 - i'.1) k
        have := uWeight_nonneg I i.1 k
        linarith
      · have := uWeight_nonneg I (2 * redL I + 2 - i'.1) k
        linarith
      · have hrev : 2 * redL I + 2 - i'.1 ≤ 2 * redL I + 2 - i.1 := by omega
        have := uWeight_antitone I hrev k
        linarith

lemma reduceX3CMain_strict_pos (I : X3CInstance) (hM : 1 ≤ I.M) :
    (∀ i k, 0 < (reduceX3CMain I).q0 i k) ∧
    (∀ k i j, 0 < (reduceX3CMain I).qk k i j) := by
  have hMq : (0 : ℚ) < (I.M : ℚ) := by exact_mod_cast (show 0 < I.M by omega)
  constructor
  · intro i k
    dsimp only [reduceX3CMain]
    split_ifs
    · norm_num
    · positivity
  · intro k i j
    dsimp only [reduceX3CMain]
    have ⟨hpos, hlt1⟩ := qk0Main_bounds I hM k i
    split_ifs <;> linarith

lemma reduceX3CMain_costs_strict_mono (I : X3CInstance) (hM : 1 ≤ I.M) :
    (reduceX3CMain I).c ⟨0, by dsimp [reduceX3CMain]; omega⟩ = 0 ∧
    (∀ i i' : Fin (reduceX3CMain I).n, i < i' →
      (reduceX3CMain I).c i < (reduceX3CMain I).c i') := by
  have hMq : (0 : ℚ) < (I.M : ℚ) := by exact_mod_cast (show 0 < I.M by omega)
  have hden : (0 : ℚ) < 64 * (I.M : ℚ) := by positivity
  constructor
  · dsimp only [reduceX3CMain]
    simp
  · intro i i' hii'
    have hlt : i.1 < i'.1 := hii'
    dsimp only [reduceX3CMain]
    split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
    · have hq : (i.1 : ℚ) < (i'.1 : ℚ) := by exact_mod_cast hlt
      exact div_lt_div_of_pos_right hq hden
    · have hq : (i.1 : ℚ) ≤ (redL I : ℚ) := by exact_mod_cast h1
      have hdiv : (i.1 : ℚ) / (64 * (I.M : ℚ)) ≤ (redL I : ℚ) / (64 * (I.M : ℚ)) :=
        div_le_div_of_nonneg_right hq (le_of_lt hden)
      linarith
    · have hq : (i.1 : ℚ) ≤ ((i'.1 - 2 : ℕ) : ℚ) := by exact_mod_cast (show i.1 ≤ i'.1 - 2 by omega)
      have hdiv : (i.1 : ℚ) / (64 * (I.M : ℚ)) ≤ ((i'.1 - 2 : ℕ) : ℚ) / (64 * (I.M : ℚ)) :=
        div_le_div_of_nonneg_right hq (le_of_lt hden)
      linarith
    · omega
    · omega
    · have hq : (redL I : ℚ) ≤ ((i'.1 - 2 : ℕ) : ℚ) := by
        exact_mod_cast (show redL I ≤ i'.1 - 2 by omega)
      have hdiv : (redL I : ℚ) / (64 * (I.M : ℚ)) ≤ ((i'.1 - 2 : ℕ) : ℚ) / (64 * (I.M : ℚ)) :=
        div_le_div_of_nonneg_right hq (le_of_lt hden)
      linarith
    · omega
    · omega
    · have hq : ((i.1 - 2 : ℕ) : ℚ) < ((i'.1 - 2 : ℕ) : ℚ) := by
        exact_mod_cast (show i.1 - 2 < i'.1 - 2 by omega)
      have hdiv : ((i.1 - 2 : ℕ) : ℚ) / (64 * (I.M : ℚ)) <
          ((i'.1 - 2 : ℕ) : ℚ) / (64 * (I.M : ℚ)) :=
        div_lt_div_of_pos_right hq hden
      linarith

lemma reduceX3CMain_rewards_nonneg_mono (I : X3CInstance) :
    (∀ k j, 0 ≤ (reduceX3CMain I).R k j) ∧
    (∀ k (j j' : Fin (reduceX3CMain I).r), j ≤ j' →
      (reduceX3CMain I).R k j ≤ (reduceX3CMain I).R k j') := by
  constructor
  · intro k j
    dsimp only [reduceX3CMain]
    split_ifs
    · positivity
    · exact le_rfl
  · intro k j j' hjj'
    dsimp only [reduceX3CMain]
    split_ifs with h1 h2
    · exact le_rfl
    · have hle : j.1 ≤ j'.1 := hjj'
      have hj'lt : j'.1 < 2 := j'.2
      omega
    · positivity
    · exact le_rfl

lemma reduceX3CMain_valid (I : X3CInstance) (hM : 1 ≤ I.M) :
    ValidInstance (reduceX3CMain I) := by
  have ⟨hq0_pos, hqk_pos⟩ := reduceX3CMain_strict_pos I hM
  have ⟨hc0, hc_strict⟩ := reduceX3CMain_costs_strict_mono I hM
  have hM_ne : (I.M : ℚ) ≠ 0 := by exact_mod_cast (show I.M ≠ 0 by omega)
  refine ⟨by dsimp [reduceX3CMain]; omega, by dsimp [reduceX3CMain]; omega,
    by dsimp [reduceX3CMain]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i k; exact le_of_lt (hq0_pos i k)
  · intro i
    dsimp only [reduceX3CMain]
    rw [sum_fin_signals I.M]
    simp only [Nat.zero_lt_two, Nat.one_lt_two, ↓reduceIte]
    have hsum :
        (∑ v : Fin I.M,
          ((if 2 * v.1 + 2 < 2 then (1 : ℚ) / 4 else 1 / (4 * (I.M : ℚ))) +
           (if 2 * v.1 + 3 < 2 then (1 : ℚ) / 4 else 1 / (4 * (I.M : ℚ))))) =
        (I.M : ℚ) * (1 / (4 * (I.M : ℚ)) + 1 / (4 * (I.M : ℚ))) := by
      calc (∑ v : Fin I.M,
              ((if 2 * v.1 + 2 < 2 then (1 : ℚ) / 4 else 1 / (4 * (I.M : ℚ))) +
               (if 2 * v.1 + 3 < 2 then (1 : ℚ) / 4 else 1 / (4 * (I.M : ℚ)))))
          = ∑ _v : Fin I.M, (1 / (4 * (I.M : ℚ)) + 1 / (4 * (I.M : ℚ))) := by
            refine Finset.sum_congr rfl ?_
            intro v _
            have h1 : ¬ (2 * v.1 + 2 < 2) := by omega
            have h2 : ¬ (2 * v.1 + 3 < 2) := by omega
            rw [if_neg h1, if_neg h2]
        _ = (I.M : ℚ) * (1 / (4 * (I.M : ℚ)) + 1 / (4 * (I.M : ℚ))) := by simp; ring
    rw [hsum]
    field_simp [hM_ne]
    ring
  · intro i i' _ a b _
    dsimp only [reduceX3CMain]
    rw [mul_comm]
  · intro k i j; exact le_of_lt (hqk_pos k i j)
  · intro k i
    dsimp only [reduceX3CMain]
    rw [Fin.sum_univ_two]
    simp
  · intro k i i' hii' a b hab
    dsimp only [reduceX3CMain] at a b hab ⊢
    have ha0 : a.1 = 0 := by have := a.2; have := b.2; have : a.1 < b.1 := hab; omega
    have hb1 : b.1 = 1 := by have := a.2; have := b.2; have : a.1 < b.1 := hab; omega
    simp only [ha0, hb1, ↓reduceIte, one_ne_zero]
    have hanti := qk0Main_antitone I hM k (le_of_lt hii')
    nlinarith
  · intro i
    rcases eq_or_lt_of_le (Nat.zero_le i.1) with h0 | hpos
    · have hi0 : i = ⟨0, by dsimp [reduceX3CMain]; omega⟩ := Fin.ext h0.symm
      rw [hi0, hc0]
    · have hlt : (⟨0, by dsimp [reduceX3CMain]; omega⟩ : Fin (reduceX3CMain I).n) < i := hpos
      have := hc_strict _ i hlt
      linarith
  · intro i i' hii'
    rcases eq_or_lt_of_le hii' with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (hc_strict i i' hlt)
  · intro k
    dsimp only [reduceX3CMain]
    norm_num

-- Rational numerator and denominator bounds for reduceX3CMain (Lemma 4(6))
lemma reduceX3CMain_rat_bounds (I : X3CInstance) (hM : 1 ≤ I.M) :
    let J := reduceX3CMain I
    let N := max (3072 * I.M) (384 * I.M + 2 * redL I)
    let D := 128 * I.M
    (∀ i k, RatBounded (J.q0 i k) N D) ∧
    (∀ k i j, RatBounded (J.qk k i j) N D) ∧
    (∀ i, RatBounded (J.c i) N D) ∧
    (∀ k, RatBounded (J.gamma k) N D) ∧
    (∀ k j, RatBounded (J.R k j) N D) ∧
    RatBounded J.tau N D := by
  dsimp only
  set N := max (3072 * I.M) (384 * I.M + 2 * redL I)
  set D := 128 * I.M
  have hM_ne : (I.M : ℚ) ≠ 0 := by exact_mod_cast (show I.M ≠ 0 by omega)
  have h128M : 0 < 128 * I.M := by omega
  have h64M : 0 < 64 * I.M := by omega
  have h4M : 0 < 4 * I.M := by omega
  have hN_ge1 : 3072 * I.M ≤ N := le_max_left _ _
  have hN_ge2 : 384 * I.M + 2 * redL I ≤ N := le_max_right _ _
  have hqk0_bd : ∀ k i, RatBounded (qk0Main I k i) (128 * I.M) D ∧
      RatBounded (1 - qk0Main I k i) (128 * I.M) D := by
    intro k i
    unfold qk0Main
    split_ifs with hk0 hi0 hk1 hi1 hi1' hi2 hi2'
    · constructor
      · have heq : (1 : ℚ) / 2 + 1 / (128 * (I.M : ℚ)) =
            (((64 * I.M + 1 : ℕ) : ℤ) : ℚ) / ((128 * I.M : ℕ) : ℚ) := by
          push_cast; field_simp [hM_ne]; ring
        have h := ratBounded_of_eq_div _ (64 * I.M + 1 : ℕ) (128 * I.M) h128M heq
        exact ratBounded_mono h (by simp; omega) le_rfl
      · have heq : 1 - ((1 : ℚ) / 2 + 1 / (128 * (I.M : ℚ))) =
            (((64 * I.M - 1 : ℕ) : ℤ) : ℚ) / ((128 * I.M : ℕ) : ℚ) := by
          have hsub : ((64 * I.M - 1 : ℕ) : ℚ) = 64 * (I.M : ℚ) - 1 := by
            have : 1 ≤ 64 * I.M := by omega
            rw [Nat.cast_sub this]; push_cast; ring
          rw [Int.cast_natCast, hsub]; push_cast; field_simp [hM_ne]; ring
        have h := ratBounded_of_eq_div _ (64 * I.M - 1 : ℕ) (128 * I.M) h128M heq
        exact ratBounded_mono h (by simp; omega) le_rfl
    · constructor
      · have h := ratBounded_of_eq_div ((1 : ℚ) / 2) 1 2 (by omega) (by norm_num)
        exact ratBounded_mono h (by simp; omega) (by omega)
      · have h := ratBounded_of_eq_div (1 - (1 : ℚ) / 2) 1 2 (by omega) (by norm_num)
        exact ratBounded_mono h (by simp; omega) (by omega)
    · constructor
      · have h := ratBounded_of_eq_div ((7 : ℚ) / 8) 7 8 (by omega) (by norm_num)
        exact ratBounded_mono h (by simp; omega) (by omega)
      · have h := ratBounded_of_eq_div (1 - (7 : ℚ) / 8) 1 8 (by omega) (by norm_num)
        exact ratBounded_mono h (by simp; omega) (by omega)
    · constructor
      · have h := ratBounded_of_eq_div ((1 : ℚ) / 2) 1 2 (by omega) (by norm_num)
        exact ratBounded_mono h (by simp; omega) (by omega)
      · have h := ratBounded_of_eq_div (1 - (1 : ℚ) / 2) 1 2 (by omega) (by norm_num)
        exact ratBounded_mono h (by simp; omega) (by omega)
    · constructor
      · have h := ratBounded_of_eq_div ((1 : ℚ) / 8) 1 8 (by omega) (by norm_num)
        exact ratBounded_mono h (by simp; omega) (by omega)
      · have h := ratBounded_of_eq_div (1 - (1 : ℚ) / 8) 7 8 (by omega) (by norm_num)
        exact ratBounded_mono h (by simp; omega) (by omega)
    · set c := uCount I i.1 k
      have hc4 : c ≤ 4 := uCount_le_four I i.1 k
      constructor
      · have heq : (1 : ℚ) / 2 + uWeight I i.1 k = (((8 + c : ℕ) : ℤ) : ℚ) / ((16 : ℕ) : ℚ) := by
          unfold uWeight; push_cast; ring
        have h := ratBounded_of_eq_div _ (8 + c : ℕ) 16 (by omega) heq
        exact ratBounded_mono h (by simp; omega) (by omega)
      · have heq : 1 - ((1 : ℚ) / 2 + uWeight I i.1 k) =
            (((8 - c : ℕ) : ℤ) : ℚ) / ((16 : ℕ) : ℚ) := by
          unfold uWeight
          have hsub : ((8 - c : ℕ) : ℚ) = 8 - (c : ℚ) := by
            rw [Nat.cast_sub (by omega)]; norm_num
          rw [Int.cast_natCast, hsub]; push_cast; ring
        have h := ratBounded_of_eq_div _ (8 - c : ℕ) 16 (by omega) heq
        exact ratBounded_mono h (by simp; omega) (by omega)
    · constructor
      · have h := ratBounded_of_eq_div ((1 : ℚ) / 2) 1 2 (by omega) (by norm_num)
        exact ratBounded_mono h (by simp; omega) (by omega)
      · have h := ratBounded_of_eq_div (1 - (1 : ℚ) / 2) 1 2 (by omega) (by norm_num)
        exact ratBounded_mono h (by simp; omega) (by omega)
    · set c := uCount I (2 * redL I + 2 - i.1) k
      have hc4 : c ≤ 4 := uCount_le_four I (2 * redL I + 2 - i.1) k
      constructor
      · have heq : (1 : ℚ) / 2 - uWeight I (2 * redL I + 2 - i.1) k =
            (((8 - c : ℕ) : ℤ) : ℚ) / ((16 : ℕ) : ℚ) := by
          unfold uWeight
          have hsub : ((8 - c : ℕ) : ℚ) = 8 - (c : ℚ) := by
            rw [Nat.cast_sub (by omega)]; norm_num
          rw [Int.cast_natCast, hsub]; push_cast; ring
        have h := ratBounded_of_eq_div _ (8 - c : ℕ) 16 (by omega) heq
        exact ratBounded_mono h (by simp; omega) (by omega)
      · have heq : 1 - ((1 : ℚ) / 2 - uWeight I (2 * redL I + 2 - i.1) k) =
            (((8 + c : ℕ) : ℤ) : ℚ) / ((16 : ℕ) : ℚ) := by
          unfold uWeight; push_cast; ring
        have h := ratBounded_of_eq_div _ (8 + c : ℕ) 16 (by omega) heq
        exact ratBounded_mono h (by simp; omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i k
    dsimp only [reduceX3CMain]
    split_ifs
    · have h := ratBounded_of_eq_div ((1 : ℚ) / 4) 1 4 (by omega) (by norm_num)
      exact ratBounded_mono h (by simp; omega) (by omega)
    · have heq : (1 : ℚ) / (4 * (I.M : ℚ)) = ((1 : ℤ) : ℚ) / ((4 * I.M : ℕ) : ℚ) := by
        push_cast; rfl
      have h := ratBounded_of_eq_div _ 1 (4 * I.M) h4M heq
      exact ratBounded_mono h (by simp; omega) (by omega)
  · intro k i j
    dsimp only [reduceX3CMain]
    split_ifs
    · exact ratBounded_mono (hqk0_bd k i).1 (by omega) le_rfl
    · exact ratBounded_mono (hqk0_bd k i).2 (by omega) le_rfl
  · intro i
    dsimp only [reduceX3CMain]
    have hi_lt : i.1 < 2 * redL I + 3 := i.2
    split_ifs with h1 h2
    · have heq : (i.1 : ℚ) / (64 * (I.M : ℚ)) = ((i.1 : ℤ) : ℚ) / ((64 * I.M : ℕ) : ℚ) := by
        push_cast; rfl
      have h := ratBounded_of_eq_div _ i.1 (64 * I.M) h64M heq
      exact ratBounded_mono h (by simp; omega) (by omega)
    · have heq : 3 + (redL I : ℚ) / (64 * (I.M : ℚ)) =
          (((192 * I.M + redL I : ℕ) : ℤ) : ℚ) / ((64 * I.M : ℕ) : ℚ) := by
        push_cast; field_simp [hM_ne]; ring
      have h := ratBounded_of_eq_div _ (192 * I.M + redL I : ℕ) (64 * I.M) h64M heq
      exact ratBounded_mono h (by simp; omega) (by omega)
    · have heq : 6 + ((i.1 - 2 : ℕ) : ℚ) / (64 * (I.M : ℚ)) =
          (((384 * I.M + (i.1 - 2) : ℕ) : ℤ) : ℚ) / ((64 * I.M : ℕ) : ℚ) := by
        push_cast; field_simp [hM_ne]; ring
      have h := ratBounded_of_eq_div _ (384 * I.M + (i.1 - 2) : ℕ) (64 * I.M) h64M heq
      exact ratBounded_mono h (by simp; omega) (by omega)
  · intro k
    dsimp only [reduceX3CMain]
    have h := ratBounded_of_eq_div (1 : ℚ) 1 1 (by omega) (by norm_num)
    exact ratBounded_mono h (by simp; omega) (by omega)
  · intro k j
    dsimp only [reduceX3CMain]
    split_ifs
    · have heq : 3072 * (I.M : ℚ) = (((3072 * I.M : ℕ) : ℤ) : ℚ) / ((1 : ℕ) : ℚ) := by
        push_cast; ring
      have h := ratBounded_of_eq_div _ (3072 * I.M : ℕ) 1 (by omega) heq
      exact ratBounded_mono h (by simp; omega) (by omega)
    · have h := ratBounded_of_eq_div (0 : ℚ) 0 1 (by omega) (by norm_num)
      exact ratBounded_mono h (by simp) (by omega)
  · dsimp only [reduceX3CMain]
    have heq : (3072 * (I.M : ℚ) - 37) / 8 =
        (((3072 * I.M - 37 : ℕ) : ℤ) : ℚ) / ((8 : ℕ) : ℚ) := by
      have hsub : ((3072 * I.M - 37 : ℕ) : ℚ) = 3072 * (I.M : ℚ) - 37 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [Int.cast_natCast, hsub]; norm_num
    have h := ratBounded_of_eq_div _ (3072 * I.M - 37 : ℕ) 8 (by omega) heq
    exact ratBounded_mono h (by simp; omega) (by omega)

-- Degenerate constant-size instance (uniformly r = 2, gamma = 1) and full reduction reduceX3C

def degenerateInstance (tauVal : ℚ) : ContractInstance where
  n := 1
  m := 1
  r := 2
  q0 := fun _ _ => 1
  qk := fun _ _ _ => 1 / 2
  c := fun _ => 0
  gamma := fun _ => 1
  R := fun _ _ => 0
  tau := tauVal

lemma degenerateInstance_valid (tauVal : ℚ) : ValidInstance (degenerateInstance tauVal) := by
  refine ⟨by dsimp [degenerateInstance]; omega, by dsimp [degenerateInstance]; omega,
    by dsimp [degenerateInstance]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _; dsimp [degenerateInstance]; norm_num
  · intro _; dsimp [degenerateInstance]; simp
  · intro i i' h; dsimp [degenerateInstance] at i i' h
    have := i.2; have := i'.2; have : i.1 < i'.1 := h; omega
  · intro _ _ _; dsimp [degenerateInstance]; norm_num
  · intro _ _; dsimp [degenerateInstance]; rw [Fin.sum_univ_two]; norm_num
  · intro _ i i' h; dsimp [degenerateInstance] at i i' h
    have := i.2; have := i'.2; have : i.1 < i'.1 := h; omega
  · intro _; dsimp [degenerateInstance]; exact le_rfl
  · intro _ _ _; dsimp [degenerateInstance]; exact le_rfl
  · intro _; dsimp [degenerateInstance]; norm_num

lemma degenerateInstance_utility_le_zero (tauVal : ℚ)
    {C : Contract (degenerateInstance tauVal).m (degenerateInstance tauVal).r}
    (hC : FeasibleContract C) :
    inducedUtility (degenerateInstance tauVal) C ≤ 0 := by
  have hV := degenerateInstance_valid tauVal
  refine inducedUtility_le_of_forall (by dsimp [degenerateInstance]; omega) ?_
  intro i _
  have hR : expReward (degenerateInstance tauVal) i = 0 := by
    simp [expReward, degenerateInstance]
  have hP := expPay_nonneg hV hC i
  have hI := expInsp_nonneg hV hC i
  unfold actionUtility expCost
  linarith

lemma degenerateInstance_zero_witness :
    ∃ C : Contract (degenerateInstance 0).m (degenerateInstance 0).r,
      FeasibleContract C ∧ DeterministicRationalContract C ∧
      inducedUtility (degenerateInstance 0) C = (degenerateInstance 0).tau := by
  let C : Contract 1 2 := { p := fun _ => 0, s := fun _ => 0, t := fun _ _ => 0 }
  have hC : FeasibleContract C := by
    refine ⟨fun _ => ⟨le_rfl, by norm_num⟩, fun _ => le_rfl, fun _ _ => ⟨le_rfl, le_rfl⟩⟩
  have hD : DeterministicRationalContract C := by
    refine ⟨fun _ => Or.inl rfl, ⟨fun _ => 0, fun _ => by simp [C]⟩,
      ⟨fun _ _ => 0, fun _ _ => by simp [C]⟩⟩
  have hBR : IsBestResponse (degenerateInstance 0) C ⟨0, by decide⟩ := by
    intro i'
    have : i' = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp i'.2)
    rw [this]
  have hU_ge : 0 ≤ inducedUtility (degenerateInstance 0) C := by
    have hact : actionUtility (degenerateInstance 0) C ⟨0, by decide⟩ = 0 := by
      simp [actionUtility, expReward, expCost, expPay, expInsp, degenerateInstance, C]
    rw [← hact]
    exact actionUtility_le_inducedUtility hBR
  have hU_le : inducedUtility (degenerateInstance 0) C ≤ 0 :=
    degenerateInstance_utility_le_zero 0 hC
  refine ⟨C, hC, hD, ?_⟩
  have htau : ((degenerateInstance 0).tau : ℝ) = 0 := by simp [degenerateInstance]
  linarith

def reduceX3C (I : X3CInstance) : ContractInstance :=
  if I.q = 0 then degenerateInstance 0
  else if I.M < I.q then degenerateInstance 1
  else reduceX3CMain I

lemma reduceX3C_valid_and_structure (I : X3CInstance) :
    let J := reduceX3C I
    ValidInstance J ∧
    J.r = 2 ∧
    J.n ≤ 8 * I.M + 3 ∧
    J.m ≤ 2 * I.M + 2 ∧
    (∀ k, J.gamma k = 1) ∧
    (∀ i k, 0 < J.q0 i k) ∧
    (∀ k i j, 0 < J.qk k i j) ∧
    (∀ k j, 0 ≤ J.R k j) ∧
    (∀ k (j j' : Fin J.r), j ≤ j' → J.R k j ≤ J.R k j') ∧
    (∀ i k, RatBounded (J.q0 i k) (max 1 (3072 * I.M)) (max 2 (128 * I.M))) ∧
    (∀ k i j, RatBounded (J.qk k i j) (max 1 (3072 * I.M)) (max 2 (128 * I.M))) ∧
    (∀ i, RatBounded (J.c i) (max 1 (3072 * I.M)) (max 2 (128 * I.M))) ∧
    (∀ k, RatBounded (J.gamma k) (max 1 (3072 * I.M)) (max 2 (128 * I.M))) ∧
    (∀ k j, RatBounded (J.R k j) (max 1 (3072 * I.M)) (max 2 (128 * I.M))) ∧
    RatBounded J.tau (max 1 (3072 * I.M)) (max 2 (128 * I.M)) := by
  dsimp only
  by_cases hq0 : I.q = 0
  · have hJ : reduceX3C I = degenerateInstance 0 := by simp [reduceX3C, hq0]
    rw [hJ]
    refine ⟨degenerateInstance_valid 0, rfl, by dsimp [degenerateInstance]; omega,
      by dsimp [degenerateInstance]; omega, fun _ => rfl,
      fun _ _ => by dsimp [degenerateInstance]; norm_num,
      fun _ _ _ => by dsimp [degenerateInstance]; norm_num,
      fun _ _ => by dsimp [degenerateInstance]; exact le_rfl,
      fun _ _ _ _ => by dsimp [degenerateInstance]; exact le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ _; exact ratBounded_mono
        (ratBounded_of_eq_div (1 : ℚ) 1 1 (by omega) (by norm_num)) (by simp) (by omega)
    · intro _ _ _; exact ratBounded_mono
        (ratBounded_of_eq_div ((1 : ℚ) / 2) 1 2 (by omega) (by norm_num)) (by simp) (by omega)
    · intro _; exact ratBounded_mono
        (ratBounded_of_eq_div (0 : ℚ) 0 1 (by omega) (by norm_num)) (by simp) (by omega)
    · intro _; exact ratBounded_mono
        (ratBounded_of_eq_div (1 : ℚ) 1 1 (by omega) (by norm_num)) (by simp) (by omega)
    · intro _ _; exact ratBounded_mono
        (ratBounded_of_eq_div (0 : ℚ) 0 1 (by omega) (by norm_num)) (by simp) (by omega)
    · exact ratBounded_mono
        (ratBounded_of_eq_div (0 : ℚ) 0 1 (by omega) (by norm_num)) (by simp) (by omega)
  · by_cases hMq : I.M < I.q
    · have hJ : reduceX3C I = degenerateInstance 1 := by simp [reduceX3C, hq0, hMq]
      rw [hJ]
      refine ⟨degenerateInstance_valid 1, rfl, by dsimp [degenerateInstance]; omega,
        by dsimp [degenerateInstance]; omega, fun _ => rfl,
        fun _ _ => by dsimp [degenerateInstance]; norm_num,
        fun _ _ _ => by dsimp [degenerateInstance]; norm_num,
        fun _ _ => by dsimp [degenerateInstance]; exact le_rfl,
        fun _ _ _ _ => by dsimp [degenerateInstance]; exact le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro _ _; exact ratBounded_mono
          (ratBounded_of_eq_div (1 : ℚ) 1 1 (by omega) (by norm_num)) (by simp) (by omega)
      · intro _ _ _; exact ratBounded_mono
          (ratBounded_of_eq_div ((1 : ℚ) / 2) 1 2 (by omega) (by norm_num)) (by simp) (by omega)
      · intro _; exact ratBounded_mono
          (ratBounded_of_eq_div (0 : ℚ) 0 1 (by omega) (by norm_num)) (by simp) (by omega)
      · intro _; exact ratBounded_mono
          (ratBounded_of_eq_div (1 : ℚ) 1 1 (by omega) (by norm_num)) (by simp) (by omega)
      · intro _ _; exact ratBounded_mono
          (ratBounded_of_eq_div (0 : ℚ) 0 1 (by omega) (by norm_num)) (by simp) (by omega)
      · exact ratBounded_mono
          (ratBounded_of_eq_div (1 : ℚ) 1 1 (by omega) (by norm_num)) (by simp) (by omega)
    · have hJ : reduceX3C I = reduceX3CMain I := by simp [reduceX3C, hq0, hMq]
      rw [hJ]
      have hM1 : 1 ≤ I.M := by omega
      have hL : redL I ≤ 4 * I.M := by dsimp [redL]; omega
      have hN_le : max (3072 * I.M) (384 * I.M + 2 * redL I) ≤ max 1 (3072 * I.M) := by omega
      have hD_le : 128 * I.M ≤ max 2 (128 * I.M) := le_max_right _ _
      have ⟨hq0p, hqkp⟩ := reduceX3CMain_strict_pos I hM1
      have ⟨hRnn, hRmono⟩ := reduceX3CMain_rewards_nonneg_mono I
      have ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩ := reduceX3CMain_rat_bounds I hM1
      refine ⟨reduceX3CMain_valid I hM1, rfl, by dsimp [reduceX3CMain]; omega,
        by dsimp [reduceX3CMain]; omega, fun _ => rfl, hq0p, hqkp, hRnn, hRmono,
        fun i k => ratBounded_mono (hb1 i k) hN_le hD_le,
        fun k i j => ratBounded_mono (hb2 k i j) hN_le hD_le,
        fun i => ratBounded_mono (hb3 i) hN_le hD_le,
        fun k => ratBounded_mono (hb4 k) hN_le hD_le,
        fun k j => ratBounded_mono (hb5 k j) hN_le hD_le,
        ratBounded_mono hb6 hN_le hD_le⟩

-- Section 5.2: Expected Rewards, Deduction Coordinates, and Exact IC Transfer Differences

lemma expReward_main_lower (I : X3CInstance) (hM : 1 ≤ I.M)
    {i : Fin (2 * redL I + 3)} (hi : i.1 ≤ redL I) :
    expReward (reduceX3CMain I) i = 384 * (I.M : ℝ) - 6 := by
  have hMr : (I.M : ℝ) ≠ 0 := by exact_mod_cast (show I.M ≠ 0 by omega)
  unfold expReward
  change (∑ k : Fin (2 * I.M + 2),
      ∑ j : Fin (reduceX3CMain I).r,
        ((reduceX3CMain I).q0 i k : ℝ) * ((reduceX3CMain I).qk k i j : ℝ) *
          ((reduceX3CMain I).R k j : ℝ)) = _
  rw [Finset.sum_eq_single (sigReward I.M)]
  · dsimp only [reduceX3CMain, sigReward]
    rw [Fin.sum_univ_two]
    simp only [qk0Main, Fin.val_zero, Fin.val_one, Nat.zero_lt_two, ↓reduceIte,
      zero_ne_one, one_ne_zero, and_false, and_true, hi]
    push_cast
    field_simp [hMr]
    ring
  · intro k _ hk
    have hk0 : k.1 ≠ 0 := fun h0 => hk (Fin.ext h0)
    refine Finset.sum_eq_zero ?_
    intro j _
    simp [reduceX3CMain, hk0]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

lemma expReward_main_high (I : X3CInstance)
    {i : Fin (2 * redL I + 3)} (hi : redL I + 1 ≤ i.1) :
    expReward (reduceX3CMain I) i = 384 * (I.M : ℝ) := by
  have hnotle : ¬ (i.1 ≤ redL I) := by omega
  unfold expReward
  change (∑ k : Fin (2 * I.M + 2),
      ∑ j : Fin (reduceX3CMain I).r,
        ((reduceX3CMain I).q0 i k : ℝ) * ((reduceX3CMain I).qk k i j : ℝ) *
          ((reduceX3CMain I).R k j : ℝ)) = _
  rw [Finset.sum_eq_single (sigReward I.M)]
  · dsimp only [reduceX3CMain, sigReward]
    rw [Fin.sum_univ_two]
    simp only [qk0Main, Fin.val_zero, Fin.val_one, Nat.zero_lt_two, ↓reduceIte,
      zero_ne_one, one_ne_zero, and_false, and_true, hnotle]
    push_cast
    ring
  · intro k _ hk
    have hk0 : k.1 ≠ 0 := fun h0 => hk (Fin.ext h0)
    refine Finset.sum_eq_zero ?_
    intro j _
    simp [reduceX3CMain, hk0]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

def deductX {m : ℕ} (C : Contract m 2) (k : Fin m) (j : Fin 2) : ℝ :=
  C.p k * (C.s k - C.t k j)

def deductY {m : ℕ} (C : Contract m 2) (k : Fin m) : ℝ :=
  deductX C k 0 - deductX C k 1

lemma qk0Main_target (I : X3CInstance) (k : Fin (2 * I.M + 2)) :
    qk0Main I k (targetAct I) = 1 / 2 := by
  have hnotle : ¬ (redL I + 1 ≤ redL I) := by omega
  simp [qk0Main, targetAct, hnotle]

lemma expPay_main_deduct (I : X3CInstance) (C : Contract (2 * I.M + 2) 2)
    (i : Fin (2 * redL I + 3)) :
    expPay (reduceX3CMain I) C i =
      ∑ k : Fin (2 * I.M + 2),
        ((reduceX3CMain I).q0 i k : ℝ) *
          (C.s k - (qk0Main I k i : ℝ) * deductX C k 0 -
            (1 - (qk0Main I k i : ℝ)) * deductX C k 1) := by
  unfold expPay
  dsimp only [reduceX3CMain]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero, deductX]
  push_cast
  ring

lemma expPay_main_target_sub (I : X3CInstance)
    (C : Contract (2 * I.M + 2) 2)
    (i : Fin (2 * redL I + 3)) :
    expPay (reduceX3CMain I) C (targetAct I) - expPay (reduceX3CMain I) C i =
      ∑ k : Fin (2 * I.M + 2),
        ((reduceX3CMain I).q0 (targetAct I) k : ℝ) *
          ((qk0Main I k i : ℝ) - 1 / 2) * deductY C k := by
  rw [expPay_main_deduct I C (targetAct I), expPay_main_deduct I C i, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro k _
  have hq0_eq : (reduceX3CMain I).q0 i k = (reduceX3CMain I).q0 (targetAct I) k := rfl
  have hqt : (qk0Main I k (targetAct I) : ℝ) = 1 / 2 := by
    rw [qk0Main_target]
    norm_num
  rw [hq0_eq, hqt]
  unfold deductY
  ring

def B_ell (I : X3CInstance) (ℓ : ℕ) : ℝ :=
  3 + ((redL I - ℓ : ℕ) : ℝ) / (64 * (I.M : ℝ))

def S_ell (I : X3CInstance) (y : Fin (2 * I.M + 2) → ℝ) (ℓ : ℕ) : ℝ :=
  (3 : ℝ) / 32 * y (sigAnchor I.M) +
  (1 / (4 * (I.M : ℝ))) *
    ∑ v : Fin I.M,
      ((uWeight I ℓ (posSig v) : ℝ) * y (posSig v) +
       (uWeight I ℓ (negSig v) : ℝ) * y (negSig v))

lemma S_ell_end (I : X3CInstance) (y : Fin (2 * I.M + 2) → ℝ) :
    S_ell I y (redL I) = (3 : ℝ) / 32 * y (sigAnchor I.M) := by
  unfold S_ell
  have hzero : (∑ v : Fin I.M,
      ((uWeight I (redL I) (posSig v) : ℝ) * y (posSig v) +
       (uWeight I (redL I) (negSig v) : ℝ) * y (negSig v))) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro v _
    simp [uWeight_end]
  rw [hzero, mul_zero, add_zero]

lemma S_ell_sub_succ (I : X3CInstance) (y : Fin (2 * I.M + 2) → ℝ) {ℓ : ℕ} (hℓ : ℓ < redL I) :
    S_ell I y ℓ - S_ell I y (ℓ + 1) =
      (1 / (64 * (I.M : ℝ))) *
        ∑ v : Fin I.M,
          ((W0Nat I ℓ (posSig v) : ℝ) * y (posSig v) +
           (W0Nat I ℓ (negSig v) : ℝ) * y (negSig v)) := by
  unfold S_ell
  have hdiff :
      (∑ v : Fin I.M,
          ((uWeight I ℓ (posSig v) : ℝ) * y (posSig v) +
           (uWeight I ℓ (negSig v) : ℝ) * y (negSig v))) -
      (∑ v : Fin I.M,
          ((uWeight I (ℓ + 1) (posSig v) : ℝ) * y (posSig v) +
           (uWeight I (ℓ + 1) (negSig v) : ℝ) * y (negSig v))) =
      (1 / 16 : ℝ) *
        ∑ v : Fin I.M,
          ((W0Nat I ℓ (posSig v) : ℝ) * y (posSig v) +
           (W0Nat I ℓ (negSig v) : ℝ) * y (negSig v)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro v _
    have hp : (uWeight I ℓ (posSig v) : ℝ) - (uWeight I (ℓ + 1) (posSig v) : ℝ) =
        (W0Nat I ℓ (posSig v) : ℝ) / 16 := by
      have h := congrArg (Rat.cast : ℚ → ℝ) (uWeight_sub_succ I hℓ (posSig v))
      simpa using h
    have hn : (uWeight I ℓ (negSig v) : ℝ) - (uWeight I (ℓ + 1) (negSig v) : ℝ) =
        (W0Nat I ℓ (negSig v) : ℝ) / 16 := by
      have h := congrArg (Rat.cast : ℚ → ℝ) (uWeight_sub_succ I hℓ (negSig v))
      simpa using h
    calc (uWeight I ℓ (posSig v) : ℝ) * y (posSig v) +
            (uWeight I ℓ (negSig v) : ℝ) * y (negSig v) -
          ((uWeight I (ℓ + 1) (posSig v) : ℝ) * y (posSig v) +
            (uWeight I (ℓ + 1) (negSig v) : ℝ) * y (negSig v))
        = ((uWeight I ℓ (posSig v) : ℝ) - (uWeight I (ℓ + 1) (posSig v) : ℝ)) * y (posSig v) +
          ((uWeight I ℓ (negSig v) : ℝ) - (uWeight I (ℓ + 1) (negSig v) : ℝ)) * y (negSig v) := by
          ring
      _ = ((W0Nat I ℓ (posSig v) : ℝ) / 16) * y (posSig v) +
          ((W0Nat I ℓ (negSig v) : ℝ) / 16) * y (negSig v) := by rw [hp, hn]
      _ = (1 / 16 : ℝ) * ((W0Nat I ℓ (posSig v) : ℝ) * y (posSig v) +
          (W0Nat I ℓ (negSig v) : ℝ) * y (negSig v)) := by ring
  calc (3 / 32 * y (sigAnchor I.M) +
          1 / (4 * (I.M : ℝ)) *
            ∑ v : Fin I.M,
              ((uWeight I ℓ (posSig v) : ℝ) * y (posSig v) +
               (uWeight I ℓ (negSig v) : ℝ) * y (negSig v))) -
        (3 / 32 * y (sigAnchor I.M) +
          1 / (4 * (I.M : ℝ)) *
            ∑ v : Fin I.M,
              ((uWeight I (ℓ + 1) (posSig v) : ℝ) * y (posSig v) +
               (uWeight I (ℓ + 1) (negSig v) : ℝ) * y (negSig v)))
      = (1 / (4 * (I.M : ℝ))) *
          ((∑ v : Fin I.M,
              ((uWeight I ℓ (posSig v) : ℝ) * y (posSig v) +
               (uWeight I ℓ (negSig v) : ℝ) * y (negSig v))) -
           (∑ v : Fin I.M,
              ((uWeight I (ℓ + 1) (posSig v) : ℝ) * y (posSig v) +
               (uWeight I (ℓ + 1) (negSig v) : ℝ) * y (negSig v)))) := by ring
    _ = (1 / (4 * (I.M : ℝ))) * ((1 / 16 : ℝ) *
          ∑ v : Fin I.M,
            ((W0Nat I ℓ (posSig v) : ℝ) * y (posSig v) +
             (W0Nat I ℓ (negSig v) : ℝ) * y (negSig v))) := by rw [hdiff]
    _ = (1 / (64 * (I.M : ℝ))) *
          ∑ v : Fin I.M,
            ((W0Nat I ℓ (posSig v) : ℝ) * y (posSig v) +
             (W0Nat I ℓ (negSig v) : ℝ) * y (negSig v)) := by ring

lemma B_ell_end (I : X3CInstance) : B_ell I (redL I) = 3 := by
  simp [B_ell]

lemma B_ell_sub_succ (I : X3CInstance) {ℓ : ℕ} (hℓ : ℓ < redL I) :
    B_ell I ℓ - B_ell I (ℓ + 1) = 1 / (64 * (I.M : ℝ)) := by
  unfold B_ell
  have hnat : redL I - ℓ = (redL I - (ℓ + 1)) + 1 := by omega
  rw [hnat]
  push_cast
  ring

lemma expPay_main_target_sub_lower (I : X3CInstance)
    (C : Contract (2 * I.M + 2) 2)
    (ℓ : Fin (redL I + 1)) :
    expPay (reduceX3CMain I) C (targetAct I) - expPay (reduceX3CMain I) C (lowerAct I ℓ) =
      (1 / (512 * (I.M : ℝ))) * deductY C (sigReward I.M) + S_ell I (deductY C) ℓ.1 := by
  rw [expPay_main_target_sub, sum_fin_signals I.M]
  have hℓle : ℓ.1 ≤ redL I := Nat.lt_succ_iff.mp ℓ.2
  have hterm0 : ((reduceX3CMain I).q0 (targetAct I) (sigReward I.M) : ℝ) *
      ((qk0Main I (sigReward I.M) (lowerAct I ℓ) : ℝ) - 1 / 2) * deductY C (sigReward I.M) =
      (1 / (512 * (I.M : ℝ))) * deductY C (sigReward I.M) := by
    simp only [reduceX3CMain, qk0Main, lowerAct, sigReward, Nat.zero_lt_two, ↓reduceIte, hℓle]
    push_cast
    ring
  have hterm1 : ((reduceX3CMain I).q0 (targetAct I) (sigAnchor I.M) : ℝ) *
      ((qk0Main I (sigAnchor I.M) (lowerAct I ℓ) : ℝ) - 1 / 2) * deductY C (sigAnchor I.M) =
      (3 : ℝ) / 32 * deductY C (sigAnchor I.M) := by
    simp only [reduceX3CMain, qk0Main, lowerAct, sigAnchor, Nat.one_lt_two, one_ne_zero,
      ↓reduceIte, hℓle]
    push_cast
    ring
  have hrest :
      (∑ v : Fin I.M,
        (((reduceX3CMain I).q0 (targetAct I) (posSig v) : ℝ) *
            ((qk0Main I (posSig v) (lowerAct I ℓ) : ℝ) - 1 / 2) *
            deductY C (posSig v) +
         ((reduceX3CMain I).q0 (targetAct I) (negSig v) : ℝ) *
            ((qk0Main I (negSig v) (lowerAct I ℓ) : ℝ) - 1 / 2) *
            deductY C (negSig v))) =
      (1 / (4 * (I.M : ℝ))) *
        ∑ v : Fin I.M,
          ((uWeight I ℓ.1 (posSig v) : ℝ) * deductY C (posSig v) +
           (uWeight I ℓ.1 (negSig v) : ℝ) * deductY C (negSig v)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro v _
    have hp_lt : ¬ (2 * v.1 + 2 < 2) := by omega
    have hp_0 : 2 * v.1 + 2 ≠ 0 := by omega
    have hp_1 : 2 * v.1 + 2 ≠ 1 := by omega
    have hn_lt : ¬ (2 * v.1 + 3 < 2) := by omega
    have hn_0 : 2 * v.1 + 3 ≠ 0 := by omega
    have hn_1 : 2 * v.1 + 3 ≠ 1 := by omega
    simp only [reduceX3CMain, qk0Main, lowerAct, posSig, negSig, hp_lt, hp_0, hp_1,
      hn_lt, hn_0, hn_1, hℓle, ↓reduceIte]
    push_cast
    ring
  change ((reduceX3CMain I).q0 (targetAct I) (sigReward I.M) : ℝ) *
        ((qk0Main I (sigReward I.M) (lowerAct I ℓ) : ℝ) - 1 / 2) * deductY C (sigReward I.M) +
      ((reduceX3CMain I).q0 (targetAct I) (sigAnchor I.M) : ℝ) *
        ((qk0Main I (sigAnchor I.M) (lowerAct I ℓ) : ℝ) - 1 / 2) * deductY C (sigAnchor I.M) +
      (∑ v : Fin I.M,
        (((reduceX3CMain I).q0 (targetAct I) (posSig v) : ℝ) *
            ((qk0Main I (posSig v) (lowerAct I ℓ) : ℝ) - 1 / 2) *
            deductY C (posSig v) +
         ((reduceX3CMain I).q0 (targetAct I) (negSig v) : ℝ) *
            ((qk0Main I (negSig v) (lowerAct I ℓ) : ℝ) - 1 / 2) *
            deductY C (negSig v))) = _
  rw [hterm0, hterm1, hrest]
  unfold S_ell
  ring

lemma expPay_main_target_sub_upper (I : X3CInstance)
    (C : Contract (2 * I.M + 2) 2)
    (ℓ : Fin (redL I + 1)) :
    expPay (reduceX3CMain I) C (targetAct I) - expPay (reduceX3CMain I) C (upperAct I ℓ) =
      - S_ell I (deductY C) ℓ.1 := by
  rw [expPay_main_target_sub, sum_fin_signals I.M]
  have hℓle : ℓ.1 ≤ redL I := Nat.lt_succ_iff.mp ℓ.2
  have hnotle : ¬ (2 * redL I + 2 - ℓ.1 ≤ redL I) := by omega
  have hnotmid : 2 * redL I + 2 - ℓ.1 ≠ redL I + 1 := by omega
  have hrev : 2 * redL I + 2 - (2 * redL I + 2 - ℓ.1) = ℓ.1 := by omega
  have hterm0 : ((reduceX3CMain I).q0 (targetAct I) (sigReward I.M) : ℝ) *
      ((qk0Main I (sigReward I.M) (upperAct I ℓ) : ℝ) - 1 / 2) * deductY C (sigReward I.M) = 0 := by
    simp only [reduceX3CMain, qk0Main, upperAct, sigReward, Nat.zero_lt_two, ↓reduceIte, hnotle]
    push_cast
    ring
  have hterm1 : ((reduceX3CMain I).q0 (targetAct I) (sigAnchor I.M) : ℝ) *
      ((qk0Main I (sigAnchor I.M) (upperAct I ℓ) : ℝ) - 1 / 2) * deductY C (sigAnchor I.M) =
      -((3 : ℝ) / 32 * deductY C (sigAnchor I.M)) := by
    simp only [reduceX3CMain, qk0Main, upperAct, sigAnchor, Nat.one_lt_two, one_ne_zero,
      ↓reduceIte, hnotle, hnotmid]
    push_cast
    ring
  have hrest :
      (∑ v : Fin I.M,
        (((reduceX3CMain I).q0 (targetAct I) (posSig v) : ℝ) *
            ((qk0Main I (posSig v) (upperAct I ℓ) : ℝ) - 1 / 2) *
            deductY C (posSig v) +
         ((reduceX3CMain I).q0 (targetAct I) (negSig v) : ℝ) *
            ((qk0Main I (negSig v) (upperAct I ℓ) : ℝ) - 1 / 2) *
            deductY C (negSig v))) =
      -((1 / (4 * (I.M : ℝ))) *
        ∑ v : Fin I.M,
          ((uWeight I ℓ.1 (posSig v) : ℝ) * deductY C (posSig v) +
           (uWeight I ℓ.1 (negSig v) : ℝ) * deductY C (negSig v))) := by
    rw [← neg_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro v _
    have hp_lt : ¬ (2 * v.1 + 2 < 2) := by omega
    have hp_0 : 2 * v.1 + 2 ≠ 0 := by omega
    have hp_1 : 2 * v.1 + 2 ≠ 1 := by omega
    have hn_lt : ¬ (2 * v.1 + 3 < 2) := by omega
    have hn_0 : 2 * v.1 + 3 ≠ 0 := by omega
    have hn_1 : 2 * v.1 + 3 ≠ 1 := by omega
    simp only [reduceX3CMain, qk0Main, upperAct, posSig, negSig, hp_lt, hp_0, hp_1,
      hn_lt, hn_0, hn_1, hnotle, hnotmid, hrev, ↓reduceIte]
    push_cast
    ring
  change ((reduceX3CMain I).q0 (targetAct I) (sigReward I.M) : ℝ) *
        ((qk0Main I (sigReward I.M) (upperAct I ℓ) : ℝ) - 1 / 2) * deductY C (sigReward I.M) +
      ((reduceX3CMain I).q0 (targetAct I) (sigAnchor I.M) : ℝ) *
        ((qk0Main I (sigAnchor I.M) (upperAct I ℓ) : ℝ) - 1 / 2) * deductY C (sigAnchor I.M) +
      (∑ v : Fin I.M,
        (((reduceX3CMain I).q0 (targetAct I) (posSig v) : ℝ) *
            ((qk0Main I (posSig v) (upperAct I ℓ) : ℝ) - 1 / 2) *
            deductY C (posSig v) +
         ((reduceX3CMain I).q0 (targetAct I) (negSig v) : ℝ) *
            ((qk0Main I (negSig v) (upperAct I ℓ) : ℝ) - 1 / 2) *
            deductY C (negSig v))) = _
  rw [hterm0, hterm1, hrest]
  unfold S_ell
  ring

lemma cost_main_target_sub_lower (I : X3CInstance) (ℓ : Fin (redL I + 1)) :
    ((reduceX3CMain I).c (targetAct I) : ℝ) - ((reduceX3CMain I).c (lowerAct I ℓ) : ℝ) =
      B_ell I ℓ.1 := by
  have hℓle : ℓ.1 ≤ redL I := Nat.lt_succ_iff.mp ℓ.2
  have hnotle : ¬ (redL I + 1 ≤ redL I) := by omega
  simp only [reduceX3CMain, targetAct, lowerAct, hnotle, hℓle, ↓reduceIte]
  unfold B_ell
  rw [Nat.cast_sub hℓle]
  push_cast
  ring

lemma cost_main_target_sub_upper (I : X3CInstance) (ℓ : Fin (redL I + 1)) :
    ((reduceX3CMain I).c (targetAct I) : ℝ) - ((reduceX3CMain I).c (upperAct I ℓ) : ℝ) =
      - B_ell I ℓ.1 := by
  have hℓle : ℓ.1 ≤ redL I := Nat.lt_succ_iff.mp ℓ.2
  have hnotle_t : ¬ (redL I + 1 ≤ redL I) := by omega
  have hnotle_u : ¬ (2 * redL I + 2 - ℓ.1 ≤ redL I) := by omega
  have hnotmid_u : 2 * redL I + 2 - ℓ.1 ≠ redL I + 1 := by omega
  simp only [reduceX3CMain, targetAct, upperAct, hnotle_t, hnotle_u, hnotmid_u, ↓reduceIte]
  unfold B_ell
  have hsub2 : 2 * redL I + 2 - ℓ.1 - 2 = redL I + (redL I - ℓ.1) := by omega
  rw [hsub2]
  push_cast
  ring

lemma W0Nat_row_sum_complement (I : X3CInstance) (y : Fin (2 * I.M + 2) → ℝ) (v₀ : Fin I.M) :
    (∑ v : Fin I.M,
      ((W0Nat I v₀.1 (posSig v) : ℝ) * y (posSig v) +
       (W0Nat I v₀.1 (negSig v) : ℝ) * y (negSig v))) =
    y (posSig v₀) + y (negSig v₀) := by
  have hcongr :
      (∑ v : Fin I.M,
        ((W0Nat I v₀.1 (posSig v) : ℝ) * y (posSig v) +
         (W0Nat I v₀.1 (negSig v) : ℝ) * y (negSig v))) =
      ∑ v : Fin I.M, if v = v₀ then y (posSig v) + y (negSig v) else 0 := by
    refine Finset.sum_congr rfl ?_
    intro v _
    rw [W0Nat_posSig_lt_M I v₀.2 v, W0Nat_negSig_lt_M I v₀.2 v]
    by_cases h : v = v₀
    · subst h; simp
    · have hne : v.1 ≠ v₀.1 := fun hval => h (Fin.ext hval)
      simp [h, hne]
  rw [hcongr]
  simp

lemma W0Nat_row_sum_elem (I : X3CInstance) (y : Fin (2 * I.M + 2) → ℝ) (u : Fin (3 * I.q)) :
    (∑ v : Fin I.M,
      ((W0Nat I (I.M + u.1) (posSig v) : ℝ) * y (posSig v) +
       (W0Nat I (I.M + u.1) (negSig v) : ℝ) * y (negSig v))) =
    ∑ v : Fin I.M, if u ∈ I.sets v then y (posSig v) else 0 := by
  refine Finset.sum_congr rfl ?_
  intro v _
  rw [W0Nat_posSig_elem I u v, W0Nat_negSig_elem I u v]
  split_ifs <;> simp

-- Section 5.4: Lemma 6 (Action Isolation, Universal Upper Bound, Quantitative Soundness)

lemma main_nontarget_utility_bound (I : X3CInstance) (hM : 1 ≤ I.M)
    {C : Contract (reduceX3CMain I).m (reduceX3CMain I).r} (hC : FeasibleContract C)
    {i : Fin (reduceX3CMain I).n} (hne : i ≠ targetAct I)
    (hBR : IsBestResponse (reduceX3CMain I) C i) :
    actionUtility (reduceX3CMain I) C i ≤ ((reduceX3CMain I).tau : ℝ) - 11 / 8 ∧
    actionUtility (reduceX3CMain I) C i <
      ((reduceX3CMain I).tau : ℝ) - 1 / (24 * (I.M : ℝ) ^ 2) := by
  have hV := reduceX3CMain_valid I hM
  have hP := expPay_nonneg hV hC i
  have hI := expInsp_nonneg hV hC i
  have htau : ((reduceX3CMain I).tau : ℝ) = 384 * (I.M : ℝ) - 37 / 8 := by
    simp [reduceX3CMain]
    ring
  have hgap : (1 : ℝ) / (24 * (I.M : ℝ) ^ 2) < 11 / 8 := by
    have hMr : (1 : ℝ) ≤ (I.M : ℝ) := by exact_mod_cast hM
    have hden : (24 : ℝ) ≤ 24 * (I.M : ℝ) ^ 2 := by nlinarith
    have hle : (1 : ℝ) / (24 * (I.M : ℝ) ^ 2) ≤ 1 / 24 :=
      one_div_le_one_div_of_le (by norm_num) hden
    linarith
  have hbound : actionUtility (reduceX3CMain I) C i ≤ ((reduceX3CMain I).tau : ℝ) - 11 / 8 := by
    by_cases hlo : i.1 ≤ redL I
    · have hR := expReward_main_lower I hM hlo
      unfold actionUtility expCost
      linarith
    · have hhi : redL I + 2 ≤ i.1 := by
        have hne_val : i.1 ≠ redL I + 1 := fun heq => hne (Fin.ext heq)
        omega
      have hR := expReward_main_high I (show redL I + 1 ≤ i.1 by omega)
      have hBR0 := hBR ⟨0, by dsimp [reduceX3CMain]; omega⟩
      have hP0 := expPay_nonneg hV hC ⟨0, by dsimp [reduceX3CMain]; omega⟩
      have hc0 : ((reduceX3CMain I).c ⟨0, by dsimp [reduceX3CMain]; omega⟩ : ℝ) = 0 := by
        simp [reduceX3CMain]
      have hci_ge : (6 : ℝ) ≤ ((reduceX3CMain I).c i : ℝ) := by
        have hnot1 : ¬ (i.1 ≤ redL I) := by omega
        have hnot2 : i.1 ≠ redL I + 1 := by omega
        simp only [reduceX3CMain, hnot1, hnot2, ↓reduceIte]
        push_cast
        have hnn : (0 : ℝ) ≤ ((i.1 - 2 : ℕ) : ℝ) / (64 * (I.M : ℝ)) := by positivity
        linarith
      unfold providerPayoff at hBR0
      unfold actionUtility expCost
      linarith
  exact ⟨hbound, by linarith⟩

lemma expCost_main_target_lower (I : X3CInstance) (hM : 1 ≤ I.M)
    {C : Contract (2 * I.M + 2) 2} (hC : FeasibleContract C) :
    (1 / 4 : ℝ) * Phi (deductY C (sigReward I.M)) +
    (1 / 4 : ℝ) * Phi (deductY C (sigAnchor I.M)) +
    (1 / (4 * (I.M : ℝ))) *
      ∑ v : Fin I.M, (Phi (deductY C (posSig v)) + Phi (deductY C (negSig v))) ≤
    expCost (reduceX3CMain I) C (targetAct I) := by
  rcases hC with ⟨hp, hs, ht⟩
  have hsingle : ∀ k : Fin (2 * I.M + 2),
      Phi (deductY C k) ≤
        C.s k - (deductX C k 0 + deductX C k 1) / 2 + C.p k := by
    intro k
    exact single_signal_cost_lower_bound (hp k).1 (hp k).2 (hs k)
      (ht k 0).1 (ht k 0).2 (ht k 1).1 (ht k 1).2
  have hcost_eq : expCost (reduceX3CMain I) C (targetAct I) =
      ∑ k : Fin (2 * I.M + 2),
        ((reduceX3CMain I).q0 (targetAct I) k : ℝ) *
          (C.s k - (deductX C k 0 + deductX C k 1) / 2 + C.p k) := by
    unfold expCost
    rw [expPay_main_deduct I C (targetAct I)]
    unfold expInsp
    change (∑ k : Fin (2 * I.M + 2),
        ((reduceX3CMain I).q0 (targetAct I) k : ℝ) *
          (C.s k - (qk0Main I k (targetAct I) : ℝ) * deductX C k 0 -
            (1 - (qk0Main I k (targetAct I) : ℝ)) * deductX C k 1)) +
      (∑ k : Fin (2 * I.M + 2),
        ((reduceX3CMain I).q0 (targetAct I) k : ℝ) * ((reduceX3CMain I).gamma k : ℝ) * C.p k) = _
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro k _
    have hqt : (qk0Main I k (targetAct I) : ℝ) = 1 / 2 := by
      rw [qk0Main_target]; norm_num
    have hgam : ((reduceX3CMain I).gamma k : ℝ) = 1 := by simp [reduceX3CMain]
    rw [hqt, hgam]
    ring
  rw [hcost_eq]
  have hsum_le :
      (∑ k : Fin (2 * I.M + 2), ((reduceX3CMain I).q0 (targetAct I) k : ℝ) * Phi (deductY C k)) ≤
      ∑ k : Fin (2 * I.M + 2),
        ((reduceX3CMain I).q0 (targetAct I) k : ℝ) *
          (C.s k - (deductX C k 0 + deductX C k 1) / 2 + C.p k) := by
    refine Finset.sum_le_sum ?_
    intro k _
    have hq0_nn : (0 : ℝ) ≤ ((reduceX3CMain I).q0 (targetAct I) k : ℝ) := by
      have := (reduceX3CMain_strict_pos I hM).1 (targetAct I) k
      exact le_of_lt (by exact_mod_cast this)
    exact mul_le_mul_of_nonneg_left (hsingle k) hq0_nn
  refine le_trans ?_ hsum_le
  rw [sum_fin_signals I.M]
  have ht0 : ((reduceX3CMain I).q0 (targetAct I) (sigReward I.M) : ℝ) *
      Phi (deductY C (sigReward I.M)) =
      (1 / 4 : ℝ) * Phi (deductY C (sigReward I.M)) := by
    simp [reduceX3CMain, sigReward]
  have ht1 : ((reduceX3CMain I).q0 (targetAct I) (sigAnchor I.M) : ℝ) *
      Phi (deductY C (sigAnchor I.M)) =
      (1 / 4 : ℝ) * Phi (deductY C (sigAnchor I.M)) := by
    simp [reduceX3CMain, sigAnchor]
  have hrest :
      (∑ v : Fin I.M,
        (((reduceX3CMain I).q0 (targetAct I) (posSig v) : ℝ) *
            Phi (deductY C (posSig v)) +
         ((reduceX3CMain I).q0 (targetAct I) (negSig v) : ℝ) *
            Phi (deductY C (negSig v)))) =
      (1 / (4 * (I.M : ℝ))) *
        ∑ v : Fin I.M, (Phi (deductY C (posSig v)) + Phi (deductY C (negSig v))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro v _
    have hp_lt : ¬ (2 * v.1 + 2 < 2) := by omega
    have hn_lt : ¬ (2 * v.1 + 3 < 2) := by omega
    simp only [reduceX3CMain, posSig, negSig, hp_lt, hn_lt, ↓reduceIte]
    push_cast
    ring
  change _ ≤ ((reduceX3CMain I).q0 (targetAct I) (sigReward I.M) : ℝ) *
      Phi (deductY C (sigReward I.M)) +
    ((reduceX3CMain I).q0 (targetAct I) (sigAnchor I.M) : ℝ) *
      Phi (deductY C (sigAnchor I.M)) +
    (∑ v : Fin I.M,
      (((reduceX3CMain I).q0 (targetAct I) (posSig v) : ℝ) *
          Phi (deductY C (posSig v)) +
       ((reduceX3CMain I).q0 (targetAct I) (negSig v) : ℝ) *
          Phi (deductY C (negSig v))))
  rw [ht0, ht1, hrest]

lemma main_target_ic_and_cost (I : X3CInstance) (hM : 1 ≤ I.M)
    {C : Contract (reduceX3CMain I).m (reduceX3CMain I).r} (hC : FeasibleContract C)
    (hBR : IsBestResponse (reduceX3CMain I) C (targetAct I)) :
    let y1 := deductY C (sigReward I.M)
    let eta := y1 / 8
    let Delta : Fin I.M → ℝ := fun v =>
      Phi (deductY C (posSig v)) + Phi (deductY C (negSig v)) - (3 / 2 - 3 / 2 * eta)
    0 ≤ y1 ∧
    (∀ v : Fin I.M, 1 - eta ≤ deductY C (posSig v) + deductY C (negSig v)) ∧
    (∀ v : Fin I.M, 0 ≤ Delta v) ∧
    (∀ u : Fin (3 * I.q),
      |(∑ v : Fin I.M, if u ∈ I.sets v then deductY C (posSig v) else 0) - 1| ≤ eta) ∧
    (37 : ℝ) / 8 + y1 / 16 + (1 / (4 * (I.M : ℝ))) * (∑ v : Fin I.M, Delta v) ≤
      expCost (reduceX3CMain I) C (targetAct I) := by
  dsimp only
  set y1 := deductY C (sigReward I.M)
  set y2 := deductY C (sigAnchor I.M)
  set eta := y1 / 8
  set Delta : Fin I.M → ℝ := fun v =>
    Phi (deductY C (posSig v)) + Phi (deductY C (negSig v)) - (3 / 2 - 3 / 2 * eta)
  have hMr_ge1 : (1 : ℝ) ≤ (I.M : ℝ) := by exact_mod_cast hM
  have hMr_pos : (0 : ℝ) < (I.M : ℝ) := by linarith
  have hMr_ne : (I.M : ℝ) ≠ 0 := ne_of_gt hMr_pos
  -- Step 1: Paired IC inequalities for all ℓ ≤ redL I
  have hS_bounds : ∀ ℓ : Fin (redL I + 1),
      B_ell I ℓ.1 - (1 / (512 * (I.M : ℝ))) * y1 ≤ S_ell I (deductY C) ℓ.1 ∧
      S_ell I (deductY C) ℓ.1 ≤ B_ell I ℓ.1 := by
    intro ℓ
    have hlo_ic := hBR (lowerAct I ℓ)
    have hhi_ic := hBR (upperAct I ℓ)
    unfold providerPayoff at hlo_ic hhi_ic
    have hpay_lo := expPay_main_target_sub_lower I C ℓ
    have hpay_hi := expPay_main_target_sub_upper I C ℓ
    have hc_lo := cost_main_target_sub_lower I ℓ
    have hc_hi := cost_main_target_sub_upper I ℓ
    constructor <;> linarith
  -- Evaluate at ℓ = redL I
  have hlast := hS_bounds ⟨redL I, by omega⟩
  rw [S_ell_end, B_ell_end] at hlast
  have hy1_nn : 0 ≤ y1 := by
    have h1 : 0 ≤ (1 / (512 * (I.M : ℝ))) * y1 := by linarith
    have hpos : (0 : ℝ) < 1 / (512 * (I.M : ℝ)) := by positivity
    nlinarith
  have heta_nn : 0 ≤ eta := by dsimp only [eta]; linarith
  have hy2_bound : max (32 - y2) 0 ≤ (1 / (48 * (I.M : ℝ))) * y1 := by
    refine max_le ?_ (by positivity)
    have h1 : 3 - (1 / (512 * (I.M : ℝ))) * y1 ≤ (3 : ℝ) / 32 * y2 := hlast.1
    have hmul : (32 : ℝ) / 3 * (3 - (1 / (512 * (I.M : ℝ))) * y1) ≤
        (32 : ℝ) / 3 * ((3 : ℝ) / 32 * y2) := by linarith
    have hident : (32 : ℝ) / 3 * (3 - (1 / (512 * (I.M : ℝ))) * y1) =
        32 - (1 / (48 * (I.M : ℝ))) * y1 := by
      field_simp [hMr_ne]
      ring
    linarith
  -- Consecutive row differences for all ℓ < redL I
  have hrow_abs : ∀ ℓ : ℕ, ℓ < redL I →
      |(∑ v : Fin I.M,
          ((W0Nat I ℓ (posSig v) : ℝ) * deductY C (posSig v) +
           (W0Nat I ℓ (negSig v) : ℝ) * deductY C (negSig v))) - 1| ≤ eta := by
    intro ℓ hℓ
    have hb1 := hS_bounds ⟨ℓ, by omega⟩
    have hb2 := hS_bounds ⟨ℓ + 1, by omega⟩
    have hSdiff := S_ell_sub_succ I (deductY C) hℓ
    have hBdiff := B_ell_sub_succ I hℓ
    set Wsum := ∑ v : Fin I.M,
      ((W0Nat I ℓ (posSig v) : ℝ) * deductY C (posSig v) +
       (W0Nat I ℓ (negSig v) : ℝ) * deductY C (negSig v))
    have hlo : 1 / (64 * (I.M : ℝ)) - (1 / (512 * (I.M : ℝ))) * y1 ≤
        (1 / (64 * (I.M : ℝ))) * Wsum := by linarith
    have hhi : (1 / (64 * (I.M : ℝ))) * Wsum ≤
        1 / (64 * (I.M : ℝ)) + (1 / (512 * (I.M : ℝ))) * y1 := by linarith
    have h64_pos : (0 : ℝ) < 64 * (I.M : ℝ) := by positivity
    have hlo' : (64 * (I.M : ℝ)) * (1 / (64 * (I.M : ℝ)) - (1 / (512 * (I.M : ℝ))) * y1) ≤
        (64 * (I.M : ℝ)) * ((1 / (64 * (I.M : ℝ))) * Wsum) :=
      mul_le_mul_of_nonneg_left hlo (le_of_lt h64_pos)
    have hhi' : (64 * (I.M : ℝ)) * ((1 / (64 * (I.M : ℝ))) * Wsum) ≤
        (64 * (I.M : ℝ)) * (1 / (64 * (I.M : ℝ)) + (1 / (512 * (I.M : ℝ))) * y1) :=
      mul_le_mul_of_nonneg_left hhi (le_of_lt h64_pos)
    have hid1 : (64 * (I.M : ℝ)) * (1 / (64 * (I.M : ℝ)) - (1 / (512 * (I.M : ℝ))) * y1) =
        1 - eta := by
      dsimp only [eta]; field_simp [hMr_ne]; ring
    have hid2 : (64 * (I.M : ℝ)) * ((1 / (64 * (I.M : ℝ))) * Wsum) = Wsum := by
      field_simp [hMr_ne]
    have hid3 : (64 * (I.M : ℝ)) * (1 / (64 * (I.M : ℝ)) + (1 / (512 * (I.M : ℝ))) * y1) =
        1 + eta := by
      dsimp only [eta]; field_simp [hMr_ne]; ring
    rw [hid1, hid2] at hlo'
    rw [hid2, hid3] at hhi'
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hpair_ge : ∀ v : Fin I.M, 1 - eta ≤ deductY C (posSig v) + deductY C (negSig v) := by
    intro v
    have hv_lt : v.1 < redL I := by dsimp [redL]; omega
    have h := hrow_abs v.1 hv_lt
    rw [W0Nat_row_sum_complement I (deductY C) v] at h
    linarith [(abs_le.mp h).1]
  have hDelta_nn : ∀ v : Fin I.M, 0 ≤ Delta v := by
    intro v
    exact pair_excess_nonneg heta_nn (hpair_ge v)
  have helem_abs : ∀ u : Fin (3 * I.q),
      |(∑ v : Fin I.M, if u ∈ I.sets v then deductY C (posSig v) else 0) - 1| ≤ eta := by
    intro u
    have hu_lt : I.M + u.1 < redL I := by dsimp [redL]; omega
    have h := hrow_abs (I.M + u.1) hu_lt
    rwa [W0Nat_row_sum_elem I (deductY C) u] at h
  -- Step 2: Cost lower bound
  have hcost_base := expCost_main_target_lower I hM hC
  have hterm1 : y1 / 8 ≤ (1 / 4 : ℝ) * Phi y1 := by
    have h1 := phi_linear_coercivity y1
    rw [abs_of_nonneg hy1_nn] at h1
    linarith
  have hterm2 : (17 : ℝ) / 4 - (17 : ℝ) / (6144 * (I.M : ℝ)) * y1 ≤ (1 / 4 : ℝ) * Phi y2 := by
    have h1 := phi_anchor_bound y2
    have h2 : (17 : ℝ) / 32 * max (32 - y2) 0 ≤ (17 : ℝ) / 32 * ((1 / (48 * (I.M : ℝ))) * y1) :=
      mul_le_mul_of_nonneg_left hy2_bound (by norm_num)
    have h3 : (1 / 4 : ℝ) * (17 - (17 : ℝ) / 32 * ((1 / (48 * (I.M : ℝ))) * y1)) =
        (17 : ℝ) / 4 - (17 : ℝ) / (6144 * (I.M : ℝ)) * y1 := by
      field_simp [hMr_ne]; ring
    linarith
  have hterm3 : (1 / (4 * (I.M : ℝ))) *
      (∑ v : Fin I.M, (Phi (deductY C (posSig v)) + Phi (deductY C (negSig v)))) =
      (3 : ℝ) / 8 - (3 : ℝ) / 64 * y1 + (1 / (4 * (I.M : ℝ))) * (∑ v : Fin I.M, Delta v) := by
    have hsum_eq :
        (∑ v : Fin I.M, (Phi (deductY C (posSig v)) + Phi (deductY C (negSig v)))) =
        (I.M : ℝ) * ((3 : ℝ) / 2 - (3 : ℝ) / 2 * eta) + ∑ v : Fin I.M, Delta v := by
      have hterm : ∀ v : Fin I.M,
          Phi (deductY C (posSig v)) + Phi (deductY C (negSig v)) =
          ((3 : ℝ) / 2 - (3 : ℝ) / 2 * eta) + Delta v := by
        intro v; dsimp only [Delta]; ring
      rw [Finset.sum_congr rfl (fun v _ => hterm v), Finset.sum_add_distrib]
      simp
      ring
    rw [hsum_eq]
    dsimp only [eta]
    field_simp [hMr_ne]
    ring
  have hcoeff : (17 : ℝ) / (6144 * (I.M : ℝ)) * y1 ≤ (17 : ℝ) / 6144 * y1 := by
    have h1 : (17 : ℝ) / (6144 * (I.M : ℝ)) ≤ (17 : ℝ) / 6144 := by
      have hden : (6144 : ℝ) ≤ 6144 * (I.M : ℝ) := by linarith
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
    exact mul_le_mul_of_nonneg_right h1 hy1_nn
  have hcost_final :
      (37 : ℝ) / 8 + y1 / 16 + (1 / (4 * (I.M : ℝ))) * (∑ v : Fin I.M, Delta v) ≤
      expCost (reduceX3CMain I) C (targetAct I) := by
    linarith
  exact ⟨hy1_nn, hpair_ge, hDelta_nn, helem_abs, hcost_final⟩

lemma main_target_utility_le_tau (I : X3CInstance) (hM : 1 ≤ I.M)
    {C : Contract (reduceX3CMain I).m (reduceX3CMain I).r} (hC : FeasibleContract C)
    (hBR : IsBestResponse (reduceX3CMain I) C (targetAct I)) :
    actionUtility (reduceX3CMain I) C (targetAct I) ≤ ((reduceX3CMain I).tau : ℝ) := by
  obtain ⟨hy1_nn, _, hDelta_nn, _, hcost⟩ := main_target_ic_and_cost I hM hC hBR
  have hsum_nn : 0 ≤ ∑ v : Fin I.M,
      (Phi (deductY C (posSig v)) + Phi (deductY C (negSig v)) -
        (3 / 2 - 3 / 2 * (deductY C (sigReward I.M) / 8))) :=
    Finset.sum_nonneg (fun v _ => hDelta_nn v)
  have hMr_nn : (0 : ℝ) ≤ 1 / (4 * (I.M : ℝ)) := by positivity
  have hprod_nn := mul_nonneg hMr_nn hsum_nn
  have hR := expReward_main_high I (i := targetAct I) (by dsimp [targetAct]; omega)
  have htau : ((reduceX3CMain I).tau : ℝ) = 384 * (I.M : ℝ) - 37 / 8 := by
    simp [reduceX3CMain]; ring
  unfold actionUtility
  linarith

lemma main_utility_le_tau (I : X3CInstance) (hM : 1 ≤ I.M)
    {C : Contract (reduceX3CMain I).m (reduceX3CMain I).r} (hC : FeasibleContract C) :
    inducedUtility (reduceX3CMain I) C ≤ ((reduceX3CMain I).tau : ℝ) := by
  refine inducedUtility_le_of_forall (by dsimp [reduceX3CMain]; omega) ?_
  intro i hBR
  by_cases hi : i = targetAct I
  · subst hi
    exact main_target_utility_le_tau I hM hC hBR
  · have h := (main_nontarget_utility_bound I hM hC hi hBR).1
    linarith

-- Lemma 6(2): Quantitative rounding to an exact cover
lemma main_target_soundness_gap (I : X3CInstance) (hM : 1 ≤ I.M)
    {C : Contract (reduceX3CMain I).m (reduceX3CMain I).r} (hC : FeasibleContract C)
    (hBR : IsBestResponse (reduceX3CMain I) C (targetAct I))
    (hU : ((reduceX3CMain I).tau : ℝ) - 1 / (24 * (I.M : ℝ) ^ 2) ≤
      actionUtility (reduceX3CMain I) C (targetAct I)) :
    HasExactCover I := by
  obtain ⟨hy1_nn, hpair_ge, hDelta_nn, helem_abs, hcost⟩ := main_target_ic_and_cost I hM hC hBR
  set y1 := deductY C (sigReward I.M)
  set eta := y1 / 8
  set delta := (1 : ℝ) / (24 * (I.M : ℝ) ^ 2)
  set Delta : Fin I.M → ℝ := fun v =>
    Phi (deductY C (posSig v)) + Phi (deductY C (negSig v)) - (3 / 2 - 3 / 2 * eta)
  have hMr_ge1 : (1 : ℝ) ≤ (I.M : ℝ) := by exact_mod_cast hM
  have hMr_pos : (0 : ℝ) < (I.M : ℝ) := by linarith
  have hMr_ne : (I.M : ℝ) ≠ 0 := ne_of_gt hMr_pos
  have hdelta_pos : 0 < delta := by positivity
  have hR := expReward_main_high I (i := targetAct I) (by dsimp [targetAct]; omega)
  have htau : ((reduceX3CMain I).tau : ℝ) = 384 * (I.M : ℝ) - 37 / 8 := by
    simp [reduceX3CMain]; ring
  have hcost_hi : expCost (reduceX3CMain I) C (targetAct I) ≤ 37 / 8 + delta := by
    unfold actionUtility at hU
    linarith
  have hsum_nn : 0 ≤ ∑ v : Fin I.M, Delta v := Finset.sum_nonneg (fun v _ => hDelta_nn v)
  have hfrac_nn : 0 ≤ (1 / (4 * (I.M : ℝ))) * (∑ v : Fin I.M, Delta v) :=
    mul_nonneg (by positivity) hsum_nn
  have heta_le : eta ≤ 2 * delta := by
    dsimp only [eta]
    linarith
  have hDelta_le : ∀ v : Fin I.M, Delta v ≤ 4 * (I.M : ℝ) * delta := by
    intro v
    have hsingle : Delta v ≤ ∑ w : Fin I.M, Delta w :=
      Finset.single_le_sum (fun w _ => hDelta_nn w) (Finset.mem_univ v)
    have h1 : (1 / (4 * (I.M : ℝ))) * Delta v ≤ delta := by
      have hmul := mul_le_mul_of_nonneg_left hsingle (show (0 : ℝ) ≤ 1 / (4 * (I.M : ℝ)) by positivity)
      linarith
    have h2 : (4 * (I.M : ℝ)) * ((1 / (4 * (I.M : ℝ))) * Delta v) ≤ (4 * (I.M : ℝ)) * delta :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : (4 * (I.M : ℝ)) * ((1 / (4 * (I.M : ℝ))) * Delta v) = Delta v := by
      field_simp [hMr_ne]
    linarith
  -- Round y_{posSig v} to {0, 1}
  letI := Classical.decPred (fun v : Fin I.M => |deductY C (posSig v) - 1| ≤ |deductY C (posSig v)|)
  let S : Finset (Fin I.M) :=
    Finset.univ.filter (fun v => |deductY C (posSig v) - 1| ≤ |deductY C (posSig v)|)
  let zR : Fin I.M → ℝ := fun v => if v ∈ S then 1 else 0
  have hround_err : ∀ v : Fin I.M, |zR v - deductY C (posSig v)| ≤ 10 * (I.M : ℝ) * delta := by
    intro v
    have heta_nn : 0 ≤ eta := by dsimp only [eta]; linarith
    have hpair : min |deductY C (posSig v)| |deductY C (posSig v) - 1| ≤ 2 * Delta v + eta := by
      simpa only [Delta] using pair_binary_rounding heta_nn (hpair_ge v)
    have hmin_eq : |zR v - deductY C (posSig v)| =
        min |deductY C (posSig v)| |deductY C (posSig v) - 1| := by
      dsimp only [zR]
      by_cases hv : v ∈ S
      · have hle : |deductY C (posSig v) - 1| ≤ |deductY C (posSig v)| := (Finset.mem_filter.mp hv).2
        rw [if_pos hv, min_eq_right hle, abs_sub_comm]
      · have hgt : |deductY C (posSig v)| < |deductY C (posSig v) - 1| := by
          have : ¬ (|deductY C (posSig v) - 1| ≤ |deductY C (posSig v)|) := by
            intro hc
            exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hc⟩)
          exact lt_of_not_ge this
        rw [if_neg hv, min_eq_left (le_of_lt hgt), zero_sub, abs_neg]
    rw [hmin_eq]
    have hDv := hDelta_le v
    have h2 : 2 * delta ≤ 2 * (I.M : ℝ) * delta := by nlinarith
    linarith
  refine ⟨S, ?_⟩
  intro u
  have hcard_eq : (((S.filter (fun v => u ∈ I.sets v)).card : ℕ) : ℝ) =
      ∑ v : Fin I.M, if u ∈ I.sets v then zR v else 0 := by
    have h1 : (S.filter (fun v => u ∈ I.sets v)).card =
        ∑ v : Fin I.M, if u ∈ I.sets v then (if v ∈ S then 1 else 0) else 0 := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => v ∈ S)]
      have hzero : (∑ x ∈ Finset.univ.filter (fun v => ¬ v ∈ S),
          if u ∈ I.sets x then (if x ∈ S then 1 else 0) else 0) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro x hx
        have hns : x ∉ S := (Finset.mem_filter.mp hx).2
        simp [hns]
      rw [hzero, add_zero]
      have hdom : Finset.univ.filter (fun v => v ∈ S) = S := by ext x; simp
      rw [hdom]
      refine Finset.sum_congr rfl ?_
      intro x hx
      simp [hx]
    rw [h1]
    push_cast
    rfl
  have habs_lt : |(((S.filter (fun v => u ∈ I.sets v)).card : ℕ) : ℝ) - 1| < 1 := by
    rw [hcard_eq]
    set ysum := ∑ v : Fin I.M, if u ∈ I.sets v then deductY C (posSig v) else 0
    set zsum := ∑ v : Fin I.M, if u ∈ I.sets v then zR v else 0
    have htri : |zsum - 1| ≤ |ysum - 1| + |zsum - ysum| := by
      have hid : zsum - 1 = (ysum - 1) + (zsum - ysum) := by ring
      rw [hid]
      exact abs_add_le (ysum - 1) (zsum - ysum)
    have hdiff_le : |zsum - ysum| ≤ (I.M : ℝ) * (10 * (I.M : ℝ) * delta) := by
      have hsub : zsum - ysum =
          ∑ v : Fin I.M, if u ∈ I.sets v then zR v - deductY C (posSig v) else 0 := by
        dsimp only [zsum, ysum]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro v _
        split_ifs <;> ring
      rw [hsub]
      calc |∑ v : Fin I.M, if u ∈ I.sets v then zR v - deductY C (posSig v) else 0|
          ≤ ∑ v : Fin I.M, |if u ∈ I.sets v then zR v - deductY C (posSig v) else 0| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _v : Fin I.M, (10 * (I.M : ℝ) * delta) := by
            refine Finset.sum_le_sum ?_
            intro v _
            split_ifs
            · exact hround_err v
            · rw [abs_zero]; positivity
        _ = (I.M : ℝ) * (10 * (I.M : ℝ) * delta) := by simp
    have hy_err := helem_abs u
    have hhalf : 12 * (I.M : ℝ) ^ 2 * delta = 1 / 2 := by
      dsimp only [delta]
      field_simp [hMr_ne]
      ring
    have h2 : 2 * delta ≤ 2 * (I.M : ℝ) ^ 2 * delta := by
      have hsq : (1 : ℝ) ≤ (I.M : ℝ) ^ 2 := by nlinarith
      nlinarith
    linarith
  set c := (S.filter (fun v => u ∈ I.sets v)).card
  by_contra hc_ne
  rcases lt_or_gt_of_ne hc_ne with hlt | hgt
  · have hc0 : c = 0 := by omega
    rw [hc0] at habs_lt
    norm_num at habs_lt
  · have hc2 : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (show 2 ≤ c by omega)
    have habs_ge : (1 : ℝ) ≤ |(c : ℝ) - 1| := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    linarith

lemma main_soundness_gap (I : X3CInstance) (hM : 1 ≤ I.M) (hno : ¬ HasExactCover I)
    {C : Contract (reduceX3CMain I).m (reduceX3CMain I).r} (hC : FeasibleContract C) :
    inducedUtility (reduceX3CMain I) C <
      ((reduceX3CMain I).tau : ℝ) - 1 / (24 * (I.M : ℝ) ^ 2) := by
  refine inducedUtility_lt_of_forall (by dsimp [reduceX3CMain]; omega) ?_
  intro i hBR
  by_cases hi : i = targetAct I
  · subst hi
    by_contra hnotlt
    push_neg at hnotlt
    exact hno (main_target_soundness_gap I hM hC hBR hnotlt)
  · exact (main_nontarget_utility_bound I hM hC hi hBR).2

-- Section 5.3: Lemma 5 (Completeness on YES instances)

def yesContract (I : X3CInstance) (S : Finset (Fin I.M)) :
    Contract (2 * I.M + 2) 2 where
  p := fun k =>
    if hk0 : k.1 = 0 then 0
    else if hk1 : k.1 = 1 then 1
    else
      let v : Fin I.M := ⟨(k.1 - 2) / 2, by omega⟩
      if k.1 % 2 = 0 then (if v ∈ S then 1 else 0)
      else (if v ∈ S then 0 else 1)
  s := fun k =>
    if hk0 : k.1 = 0 then 0
    else if hk1 : k.1 = 1 then 32
    else
      let v : Fin I.M := ⟨(k.1 - 2) / 2, by omega⟩
      if k.1 % 2 = 0 then (if v ∈ S then 1 else 0)
      else (if v ∈ S then 0 else 1)
  t := fun k j =>
    if j.1 = 0 then 0
    else if hk0 : k.1 = 0 then 0
    else if hk1 : k.1 = 1 then 32
    else
      let v : Fin I.M := ⟨(k.1 - 2) / 2, by omega⟩
      if k.1 % 2 = 0 then (if v ∈ S then 1 else 0)
      else (if v ∈ S then 0 else 1)

lemma yesContract_feasible (I : X3CInstance) (S : Finset (Fin I.M)) :
    FeasibleContract (yesContract I S) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k; dsimp only [yesContract]; split_ifs <;> constructor <;> norm_num
  · intro k; dsimp only [yesContract]; split_ifs <;> norm_num
  · intro k j; dsimp only [yesContract]; split_ifs <;> constructor <;> norm_num

lemma yesContract_detRat (I : X3CInstance) (S : Finset (Fin I.M)) :
    DeterministicRationalContract (yesContract I S) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k; dsimp only [yesContract]; split_ifs <;> simp
  · refine ⟨fun k =>
      if hk0 : k.1 = 0 then 0
      else if hk1 : k.1 = 1 then 32
      else
        let v : Fin I.M := ⟨(k.1 - 2) / 2, by omega⟩
        if k.1 % 2 = 0 then (if v ∈ S then 1 else 0)
        else (if v ∈ S then 0 else 1), ?_⟩
    intro k; dsimp only [yesContract]; split_ifs <;> norm_num
  · refine ⟨fun k j =>
      if j.1 = 0 then 0
      else if hk0 : k.1 = 0 then 0
      else if hk1 : k.1 = 1 then 32
      else
        let v : Fin I.M := ⟨(k.1 - 2) / 2, by omega⟩
        if k.1 % 2 = 0 then (if v ∈ S then 1 else 0)
        else (if v ∈ S then 0 else 1), ?_⟩
    intro k j; dsimp only [yesContract]; split_ifs <;> norm_num

lemma yesContract_deductY (I : X3CInstance) (S : Finset (Fin I.M)) :
    deductY (yesContract I S) (sigReward I.M) = 0 ∧
    deductY (yesContract I S) (sigAnchor I.M) = 32 ∧
    (∀ v : Fin I.M, deductY (yesContract I S) (posSig v) = if v ∈ S then 1 else 0) ∧
    (∀ v : Fin I.M, deductY (yesContract I S) (negSig v) = if v ∈ S then 0 else 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [deductY, deductX, yesContract, sigReward]
  · simp [deductY, deductX, yesContract, sigAnchor]
  · intro v
    have h0 : 2 * v.1 + 2 ≠ 0 := by omega
    have h1 : 2 * v.1 + 2 ≠ 1 := by omega
    have hmod : (2 * v.1 + 2) % 2 = 0 := by omega
    have hv_eq : (⟨(2 * v.1 + 2 - 2) / 2, by omega⟩ : Fin I.M) = v := Fin.ext (by dsimp only; omega)
    dsimp only [deductY, deductX, yesContract, posSig]
    simp only [h0, h1, hmod, Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceDIte, ↓reduceIte, hv_eq]
    split_ifs <;> ring
  · intro v
    have h0 : 2 * v.1 + 3 ≠ 0 := by omega
    have h1 : 2 * v.1 + 3 ≠ 1 := by omega
    have hmod : (2 * v.1 + 3) % 2 ≠ 0 := by omega
    have hv_eq : (⟨(2 * v.1 + 3 - 2) / 2, by omega⟩ : Fin I.M) = v := Fin.ext (by dsimp only; omega)
    dsimp only [deductY, deductX, yesContract, negSig]
    simp only [h0, h1, hmod, Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceDIte, ↓reduceIte, hv_eq]
    split_ifs <;> ring

lemma yesContract_S_ell_eq_B_ell (I : X3CInstance) {S : Finset (Fin I.M)}
    (hS : ∀ u : Fin (3 * I.q), (S.filter (fun v => u ∈ I.sets v)).card = 1)
    (ℓ : ℕ) (hℓ : ℓ ≤ redL I) :
    S_ell I (deductY (yesContract I S)) ℓ = B_ell I ℓ := by
  obtain ⟨_, hy2, hypos, hyneg⟩ := yesContract_deductY I S
  have hrow1 : ∀ r : ℕ, r < redL I →
      (∑ v : Fin I.M,
        ((W0Nat I r (posSig v) : ℝ) * deductY (yesContract I S) (posSig v) +
         (W0Nat I r (negSig v) : ℝ) * deductY (yesContract I S) (negSig v))) = 1 := by
    intro r hr
    by_cases hrM : r < I.M
    · let v₀ : Fin I.M := ⟨r, hrM⟩
      rw [show r = v₀.1 from rfl, W0Nat_row_sum_complement, hypos v₀, hyneg v₀]
      split_ifs <;> ring
    · let u : Fin (3 * I.q) := ⟨r - I.M, by dsimp [redL] at hr; omega⟩
      have hr_eq : r = I.M + u.1 := by dsimp [u]; omega
      rw [hr_eq, W0Nat_row_sum_elem]
      have hcard := hS u
      have hnat : (S.filter (fun v => u ∈ I.sets v)).card =
          ∑ v : Fin I.M, if u ∈ I.sets v then (if v ∈ S then 1 else 0) else 0 := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter,
          ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => v ∈ S)]
        have hzero : (∑ x ∈ Finset.univ.filter (fun v => ¬ v ∈ S),
            if u ∈ I.sets x then (if x ∈ S then 1 else 0) else 0) = 0 := by
          refine Finset.sum_eq_zero ?_
          intro x hx
          have hns : x ∉ S := (Finset.mem_filter.mp hx).2
          simp [hns]
        rw [hzero, add_zero]
        have hdom : Finset.univ.filter (fun v => v ∈ S) = S := by ext x; simp
        rw [hdom]
        refine Finset.sum_congr rfl ?_
        intro x hx
        simp [hx]
      have hreal : (∑ v : Fin I.M, if u ∈ I.sets v then deductY (yesContract I S) (posSig v) else 0) =
          (((S.filter (fun v => u ∈ I.sets v)).card : ℕ) : ℝ) := by
        rw [hnat]
        push_cast
        refine Finset.sum_congr rfl ?_
        intro v _
        rw [hypos v]
      rw [hreal, hcard]
      norm_num
  -- Downward induction on d = redL I - ℓ
  suffices h : ∀ d : ℕ, d ≤ redL I →
      S_ell I (deductY (yesContract I S)) (redL I - d) = B_ell I (redL I - d) by
    have hd := h (redL I - ℓ) (by omega)
    have hsub : redL I - (redL I - ℓ) = ℓ := by omega
    rwa [hsub] at hd
  intro d
  induction d with
  | zero =>
    intro _
    simp only [Nat.sub_zero, S_ell_end, B_ell_end, hy2]
    norm_num
  | succ d ih =>
    intro hd
    have hlt : redL I - (d + 1) < redL I := by omega
    have hsucc : redL I - (d + 1) + 1 = redL I - d := by omega
    have hSdiff := S_ell_sub_succ I (deductY (yesContract I S)) hlt
    have hBdiff := B_ell_sub_succ I hlt
    rw [hsucc] at hSdiff hBdiff
    rw [hrow1 _ hlt, mul_one] at hSdiff
    have hih := ih (by omega)
    linarith

lemma yesContract_bestResponse_target (I : X3CInstance) {S : Finset (Fin I.M)}
    (hS : ∀ u : Fin (3 * I.q), (S.filter (fun v => u ∈ I.sets v)).card = 1) :
    IsBestResponse (reduceX3CMain I) (yesContract I S) (targetAct I) := by
  obtain ⟨hy1, _, _, _⟩ := yesContract_deductY I S
  intro i
  unfold providerPayoff
  by_cases hi_lo : i.1 ≤ redL I
  · let ℓ : Fin (redL I + 1) := ⟨i.1, by omega⟩
    have hi_eq : i = lowerAct I ℓ := Fin.ext rfl
    rw [hi_eq]
    have hpay := expPay_main_target_sub_lower I (yesContract I S) ℓ
    have hcost := cost_main_target_sub_lower I ℓ
    have hSB := yesContract_S_ell_eq_B_ell I hS ℓ.1 hi_lo
    rw [hy1, mul_zero, zero_add] at hpay
    linarith
  · by_cases hi_mid : i.1 = redL I + 1
    · have hi_eq : i = targetAct I := Fin.ext hi_mid
      rw [hi_eq]
    · have hi_hi : redL I + 2 ≤ i.1 := by omega
      have hi_lt : i.1 < 2 * redL I + 3 := i.2
      let ℓ : Fin (redL I + 1) := ⟨2 * redL I + 2 - i.1, by omega⟩
      have hi_eq : i = upperAct I ℓ := Fin.ext (by dsimp [upperAct, ℓ]; omega)
      rw [hi_eq]
      have hpay := expPay_main_target_sub_upper I (yesContract I S) ℓ
      have hcost := cost_main_target_sub_upper I ℓ
      have hSB := yesContract_S_ell_eq_B_ell I hS ℓ.1 (by dsimp [ℓ]; omega)
      linarith

lemma yesContract_target_cost (I : X3CInstance) (hM : 1 ≤ I.M) (S : Finset (Fin I.M)) :
    expCost (reduceX3CMain I) (yesContract I S) (targetAct I) = (37 : ℝ) / 8 := by
  have hMr_ne : (I.M : ℝ) ≠ 0 := by exact_mod_cast (show I.M ≠ 0 by omega)
  have hcost_eq : expCost (reduceX3CMain I) (yesContract I S) (targetAct I) =
      ∑ k : Fin (2 * I.M + 2),
        ((reduceX3CMain I).q0 (targetAct I) k : ℝ) *
          ((yesContract I S).s k -
            (deductX (yesContract I S) k 0 + deductX (yesContract I S) k 1) / 2 +
            (yesContract I S).p k) := by
    unfold expCost
    rw [expPay_main_deduct I (yesContract I S) (targetAct I)]
    unfold expInsp
    change (∑ k : Fin (2 * I.M + 2),
        ((reduceX3CMain I).q0 (targetAct I) k : ℝ) *
          ((yesContract I S).s k -
            (qk0Main I k (targetAct I) : ℝ) * deductX (yesContract I S) k 0 -
            (1 - (qk0Main I k (targetAct I) : ℝ)) * deductX (yesContract I S) k 1)) +
      (∑ k : Fin (2 * I.M + 2),
        ((reduceX3CMain I).q0 (targetAct I) k : ℝ) * ((reduceX3CMain I).gamma k : ℝ) *
          (yesContract I S).p k) = _
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro k _
    have hqt : (qk0Main I k (targetAct I) : ℝ) = 1 / 2 := by
      rw [qk0Main_target]; norm_num
    have hgam : ((reduceX3CMain I).gamma k : ℝ) = 1 := by simp [reduceX3CMain]
    rw [hqt, hgam]
    ring
  rw [hcost_eq, sum_fin_signals I.M]
  have ht0 : ((reduceX3CMain I).q0 (targetAct I) (sigReward I.M) : ℝ) *
      ((yesContract I S).s (sigReward I.M) -
        (deductX (yesContract I S) (sigReward I.M) 0 +
          deductX (yesContract I S) (sigReward I.M) 1) / 2 +
        (yesContract I S).p (sigReward I.M)) = 0 := by
    simp [reduceX3CMain, yesContract, deductX, sigReward]
  have ht1 : ((reduceX3CMain I).q0 (targetAct I) (sigAnchor I.M) : ℝ) *
      ((yesContract I S).s (sigAnchor I.M) -
        (deductX (yesContract I S) (sigAnchor I.M) 0 +
          deductX (yesContract I S) (sigAnchor I.M) 1) / 2 +
        (yesContract I S).p (sigAnchor I.M)) = (17 : ℝ) / 4 := by
    simp [reduceX3CMain, yesContract, deductX, sigAnchor]
    norm_num
  have hrest :
      (∑ v : Fin I.M,
        (((reduceX3CMain I).q0 (targetAct I) (posSig v) : ℝ) *
            ((yesContract I S).s (posSig v) -
              (deductX (yesContract I S) (posSig v) 0 +
                deductX (yesContract I S) (posSig v) 1) / 2 +
              (yesContract I S).p (posSig v)) +
         ((reduceX3CMain I).q0 (targetAct I) (negSig v) : ℝ) *
            ((yesContract I S).s (negSig v) -
              (deductX (yesContract I S) (negSig v) 0 +
                deductX (yesContract I S) (negSig v) 1) / 2 +
              (yesContract I S).p (negSig v)))) = (3 : ℝ) / 8 := by
    have hterm : ∀ v : Fin I.M,
        ((reduceX3CMain I).q0 (targetAct I) (posSig v) : ℝ) *
            ((yesContract I S).s (posSig v) -
              (deductX (yesContract I S) (posSig v) 0 +
                deductX (yesContract I S) (posSig v) 1) / 2 +
              (yesContract I S).p (posSig v)) +
         ((reduceX3CMain I).q0 (targetAct I) (negSig v) : ℝ) *
            ((yesContract I S).s (negSig v) -
              (deductX (yesContract I S) (negSig v) 0 +
                deductX (yesContract I S) (negSig v) 1) / 2 +
              (yesContract I S).p (negSig v)) =
        (3 : ℝ) / (8 * (I.M : ℝ)) := by
      intro v
      have hp_lt : ¬ (2 * v.1 + 2 < 2) := by omega
      have hp_0 : 2 * v.1 + 2 ≠ 0 := by omega
      have hp_1 : 2 * v.1 + 2 ≠ 1 := by omega
      have hp_mod : (2 * v.1 + 2) % 2 = 0 := by omega
      have hn_lt : ¬ (2 * v.1 + 3 < 2) := by omega
      have hn_0 : 2 * v.1 + 3 ≠ 0 := by omega
      have hn_1 : 2 * v.1 + 3 ≠ 1 := by omega
      have hn_mod : (2 * v.1 + 3) % 2 ≠ 0 := by omega
      have hv1 : (⟨(2 * v.1 + 2 - 2) / 2, by omega⟩ : Fin I.M) = v := Fin.ext (by dsimp only; omega)
      have hv2 : (⟨(2 * v.1 + 3 - 2) / 2, by omega⟩ : Fin I.M) = v := Fin.ext (by dsimp only; omega)
      dsimp only [reduceX3CMain, yesContract, deductX, posSig, negSig]
      simp only [hp_lt, hp_0, hp_1, hp_mod, hn_lt, hn_0, hn_1, hn_mod,
        Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceDIte, ↓reduceIte, hv1, hv2]
      push_cast
      split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun v _ => hterm v)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hMr_ne]
  change ((reduceX3CMain I).q0 (targetAct I) (sigReward I.M) : ℝ) *
      ((yesContract I S).s (sigReward I.M) -
        (deductX (yesContract I S) (sigReward I.M) 0 +
          deductX (yesContract I S) (sigReward I.M) 1) / 2 +
        (yesContract I S).p (sigReward I.M)) +
    ((reduceX3CMain I).q0 (targetAct I) (sigAnchor I.M) : ℝ) *
      ((yesContract I S).s (sigAnchor I.M) -
        (deductX (yesContract I S) (sigAnchor I.M) 0 +
          deductX (yesContract I S) (sigAnchor I.M) 1) / 2 +
        (yesContract I S).p (sigAnchor I.M)) +
    (∑ v : Fin I.M,
      (((reduceX3CMain I).q0 (targetAct I) (posSig v) : ℝ) *
          ((yesContract I S).s (posSig v) -
            (deductX (yesContract I S) (posSig v) 0 +
              deductX (yesContract I S) (posSig v) 1) / 2 +
            (yesContract I S).p (posSig v)) +
       ((reduceX3CMain I).q0 (targetAct I) (negSig v) : ℝ) *
          ((yesContract I S).s (negSig v) -
            (deductX (yesContract I S) (negSig v) 0 +
              deductX (yesContract I S) (negSig v) 1) / 2 +
            (yesContract I S).p (negSig v)))) = _
  rw [ht0, ht1, hrest]
  norm_num

-- Lemma 5: Completeness and Exact Attainment for reduceX3CMain
theorem main_completeness (I : X3CInstance) (hM : 1 ≤ I.M) (hyes : HasExactCover I) :
    (∃ C : Contract (reduceX3CMain I).m (reduceX3CMain I).r,
      FeasibleContract C ∧ DeterministicRationalContract C ∧
      inducedUtility (reduceX3CMain I) C = ((reduceX3CMain I).tau : ℝ)) ∧
    IsGreatest
      {u : ℝ | ∃ C : Contract (reduceX3CMain I).m (reduceX3CMain I).r,
        FeasibleContract C ∧ u = inducedUtility (reduceX3CMain I) C}
      ((reduceX3CMain I).tau : ℝ) := by
  rcases hyes with ⟨S, hS⟩
  have hfeas := yesContract_feasible I S
  have hdet := yesContract_detRat I S
  have hBR := yesContract_bestResponse_target I hS
  have hact : actionUtility (reduceX3CMain I) (yesContract I S) (targetAct I) =
      ((reduceX3CMain I).tau : ℝ) := by
    unfold actionUtility
    rw [expReward_main_high I (i := targetAct I) (by dsimp [targetAct]; omega),
      yesContract_target_cost I hM S]
    simp [reduceX3CMain]
    ring
  have hge : ((reduceX3CMain I).tau : ℝ) ≤ inducedUtility (reduceX3CMain I) (yesContract I S) := by
    rw [← hact]
    exact actionUtility_le_inducedUtility hBR
  have hle : inducedUtility (reduceX3CMain I) (yesContract I S) ≤ ((reduceX3CMain I).tau : ℝ) :=
    main_utility_le_tau I hM hfeas
  have heq : inducedUtility (reduceX3CMain I) (yesContract I S) = ((reduceX3CMain I).tau : ℝ) :=
    le_antisymm hle hge
  refine ⟨⟨yesContract I S, hfeas, hdet, heq⟩, ?_, ?_⟩
  · exact ⟨yesContract I S, hfeas, heq.symm⟩
  · rintro u ⟨C, hC, rfl⟩
    exact main_utility_le_tau I hM hC

-- Section 5.5: Theorem 1 and Corollary 2 for Full Reduction reduceX3C

def supUtility (J : ContractInstance) : ℝ :=
  sSup {u : ℝ | ∃ C : Contract J.m J.r, FeasibleContract C ∧ u = inducedUtility J C}

lemma zeroContract_feasible (m r : ℕ) :
    FeasibleContract ({ p := fun _ => 0, s := fun _ => 0, t := fun _ _ => 0 } : Contract m r) :=
  ⟨fun _ => ⟨le_rfl, by norm_num⟩, fun _ => le_rfl, fun _ _ => ⟨le_rfl, le_rfl⟩⟩

theorem full_reduction_complete_sound_gap (I : X3CInstance) :
    let J := reduceX3C I
    (HasExactCover I ↔
      ∃ C : Contract J.m J.r, FeasibleContract C ∧ (J.tau : ℝ) ≤ inducedUtility J C) ∧
    (HasExactCover I →
      (∃ C : Contract J.m J.r, FeasibleContract C ∧ DeterministicRationalContract C ∧
        inducedUtility J C = (J.tau : ℝ)) ∧
      (∀ C : Contract J.m J.r, FeasibleContract C → inducedUtility J C ≤ (J.tau : ℝ)) ∧
      supUtility J = (J.tau : ℝ)) ∧
    (¬ HasExactCover I →
      (∀ C : Contract J.m J.r, FeasibleContract C →
        inducedUtility J C < (J.tau : ℝ) - 1 / (6 * (J.m : ℝ) ^ 2)) ∧
      supUtility J < (J.tau : ℝ) - 1 / (6 * (J.m : ℝ) ^ 2)) ∧
    (∀ Uhat : ℝ,
      |Uhat - supUtility J| ≤ 1 / (12 * (J.m : ℝ) ^ 2) →
      (HasExactCover I ↔ (J.tau : ℝ) - 1 / (12 * (J.m : ℝ) ^ 2) ≤ Uhat)) := by
  dsimp only
  have hcore :
      (HasExactCover I →
        (∃ C : Contract (reduceX3C I).m (reduceX3C I).r,
          FeasibleContract C ∧ DeterministicRationalContract C ∧
          inducedUtility (reduceX3C I) C = ((reduceX3C I).tau : ℝ)) ∧
        (∀ C : Contract (reduceX3C I).m (reduceX3C I).r,
          FeasibleContract C → inducedUtility (reduceX3C I) C ≤ ((reduceX3C I).tau : ℝ)) ∧
        supUtility (reduceX3C I) = ((reduceX3C I).tau : ℝ)) ∧
      (¬ HasExactCover I →
        (∀ C : Contract (reduceX3C I).m (reduceX3C I).r, FeasibleContract C →
          inducedUtility (reduceX3C I) C <
            ((reduceX3C I).tau : ℝ) - 1 / (6 * ((reduceX3C I).m : ℝ) ^ 2)) ∧
        supUtility (reduceX3C I) <
          ((reduceX3C I).tau : ℝ) - 1 / (6 * ((reduceX3C I).m : ℝ) ^ 2)) := by
    by_cases hq0 : I.q = 0
    · have hJ : reduceX3C I = degenerateInstance 0 := by simp [reduceX3C, hq0]
      rw [hJ]
      have hyes : HasExactCover I := hasExactCover_of_q_zero hq0
      constructor
      · intro _
        obtain ⟨C, hC, hD, heq⟩ := degenerateInstance_zero_witness
        have hle : ∀ C' : Contract (degenerateInstance 0).m (degenerateInstance 0).r,
            FeasibleContract C' → inducedUtility (degenerateInstance 0) C' ≤
              ((degenerateInstance 0).tau : ℝ) := by
          intro C' hC'
          have := degenerateInstance_utility_le_zero 0 hC'
          simpa [degenerateInstance] using this
        have hgreat : IsGreatest
            {u : ℝ | ∃ C' : Contract (degenerateInstance 0).m (degenerateInstance 0).r,
              FeasibleContract C' ∧ u = inducedUtility (degenerateInstance 0) C'}
            ((degenerateInstance 0).tau : ℝ) := by
          refine ⟨⟨C, hC, heq.symm⟩, ?_⟩
          rintro u ⟨C', hC', rfl⟩
          exact hle C' hC'
        exact ⟨⟨C, hC, hD, heq⟩, hle, hgreat.csSup_eq⟩
      · intro hno
        exact False.elim (hno hyes)
    · by_cases hMq : I.M < I.q
      · have hJ : reduceX3C I = degenerateInstance 1 := by simp [reduceX3C, hq0, hMq]
        rw [hJ]
        have hno : ¬ HasExactCover I := not_hasExactCover_of_M_lt_q hMq
        constructor
        · intro hyes
          exact False.elim (hno hyes)
        · intro _
          have hbound : ∀ C : Contract (degenerateInstance 1).m (degenerateInstance 1).r,
              FeasibleContract C → inducedUtility (degenerateInstance 1) C ≤ 0 :=
            fun _ hC => degenerateInstance_utility_le_zero 1 hC
          have hgap_pos : (0 : ℝ) <
              ((degenerateInstance 1).tau : ℝ) - 1 / (6 * ((degenerateInstance 1).m : ℝ) ^ 2) := by
            simp [degenerateInstance]
            norm_num
          have hne : {u : ℝ | ∃ C : Contract (degenerateInstance 1).m (degenerateInstance 1).r,
              FeasibleContract C ∧ u = inducedUtility (degenerateInstance 1) C}.Nonempty :=
            ⟨_, _, zeroContract_feasible _ _, rfl⟩
          have hsup_le : supUtility (degenerateInstance 1) ≤ 0 := by
            refine csSup_le hne ?_
            rintro u ⟨C, hC, rfl⟩
            exact hbound C hC
          exact ⟨fun C hC => lt_of_le_of_lt (hbound C hC) hgap_pos, lt_of_le_of_lt hsup_le hgap_pos⟩
      · have hJ : reduceX3C I = reduceX3CMain I := by simp [reduceX3C, hq0, hMq]
        rw [hJ]
        have hM1 : 1 ≤ I.M := by omega
        constructor
        · intro hyes
          obtain ⟨hwit, hgreat⟩ := main_completeness I hM1 hyes
          exact ⟨hwit, fun _ hC => main_utility_le_tau I hM1 hC, hgreat.csSup_eq⟩
        · intro hno
          have hgap_strict :
              (1 : ℝ) / (6 * ((reduceX3CMain I).m : ℝ) ^ 2) < 1 / (24 * (I.M : ℝ) ^ 2) := by
            have hMr : (1 : ℝ) ≤ (I.M : ℝ) := by exact_mod_cast hM1
            have hm_eq : ((reduceX3CMain I).m : ℝ) = 2 * (I.M : ℝ) + 2 := by
              dsimp [reduceX3CMain]; push_cast; ring
            rw [hm_eq]
            have hden : 24 * (I.M : ℝ) ^ 2 < 6 * (2 * (I.M : ℝ) + 2) ^ 2 := by nlinarith
            exact one_div_lt_one_div_of_lt (by positivity) hden
          have hne : {u : ℝ | ∃ C : Contract (reduceX3CMain I).m (reduceX3CMain I).r,
              FeasibleContract C ∧ u = inducedUtility (reduceX3CMain I) C}.Nonempty :=
            ⟨_, _, zeroContract_feasible _ _, rfl⟩
          have hsup_le : supUtility (reduceX3CMain I) ≤
              ((reduceX3CMain I).tau : ℝ) - 1 / (24 * (I.M : ℝ) ^ 2) := by
            refine csSup_le hne ?_
            rintro u ⟨C, hC, rfl⟩
            exact le_of_lt (main_soundness_gap I hM1 hno hC)
          refine ⟨fun C hC => ?_, by linarith⟩
          have h1 := main_soundness_gap I hM1 hno hC
          linarith
  obtain ⟨hyes_part, hno_part⟩ := hcore
  have hiff : HasExactCover I ↔
      ∃ C : Contract (reduceX3C I).m (reduceX3C I).r,
        FeasibleContract C ∧ ((reduceX3C I).tau : ℝ) ≤ inducedUtility (reduceX3C I) C := by
    constructor
    · intro hyes
      obtain ⟨⟨C, hC, _, heq⟩, _, _⟩ := hyes_part hyes
      exact ⟨C, hC, le_of_eq heq.symm⟩
    · rintro ⟨C, hC, hge⟩
      by_contra hno
      have hlt := (hno_part hno).1 C hC
      have hpos : (0 : ℝ) < 1 / (6 * ((reduceX3C I).m : ℝ) ^ 2) := by
        have hm := (reduceX3C_valid_and_structure I).1.2.1
        have hmr : (0 : ℝ) < ((reduceX3C I).m : ℝ) := by exact_mod_cast hm
        positivity
      linarith
  have hinapprox : ∀ Uhat : ℝ,
      |Uhat - supUtility (reduceX3C I)| ≤ 1 / (12 * ((reduceX3C I).m : ℝ) ^ 2) →
      (HasExactCover I ↔
        ((reduceX3C I).tau : ℝ) - 1 / (12 * ((reduceX3C I).m : ℝ) ^ 2) ≤ Uhat) := by
    intro Uhat hUhat
    have ⟨hlo, hhi⟩ := abs_le.mp hUhat
    constructor
    · intro hyes
      have hsup := (hyes_part hyes).2.2
      linarith
    · intro hge
      by_contra hno
      have hsup := (hno_part hno).2
      have hhalf : (1 : ℝ) / (6 * ((reduceX3C I).m : ℝ) ^ 2) =
          2 * (1 / (12 * ((reduceX3C I).m : ℝ) ^ 2)) := by ring
      linarith
  exact ⟨hiff, hyes_part, hno_part, hinapprox⟩

end

end FrontierRL.CommittedNegativeInspection582

namespace FrontierRL.CommittedNegativeInspection582.Certificate

open Finset

-- Section 6: Public Certificate Statements and Checked Declarations

def singleSignalAndPhiBounds : Prop :=
  (∀ (p s t0 t1 : ℝ),
    0 ≤ p → p ≤ 1 → 0 ≤ s → 0 ≤ t0 → t0 ≤ s → 0 ≤ t1 → t1 ≤ s →
    Phi (p * (s - t0) - p * (s - t1)) ≤
      s - (p * (s - t0) + p * (s - t1)) / 2 + p) ∧
  (∀ z : ℝ, |z| / 2 ≤ Phi z) ∧
  (∀ z : ℝ, 17 - (17 : ℝ) / 32 * max (32 - z) 0 ≤ Phi z) ∧
  (∀ z : ℝ, |z| ≤ 1 → (3 : ℝ) / 2 * |z| + (1 : ℝ) / 2 * min |z| (1 - |z|) ≤ Phi z) ∧
  (∀ z : ℝ, 1 < |z| → Phi z = (3 : ℝ) / 2 + (1 : ℝ) / 2 * (|z| - 1)) ∧
  (∀ (a b eta : ℝ), 0 ≤ eta → 1 - eta ≤ a + b →
    0 ≤ Phi a + Phi b - ((3 : ℝ) / 2 - (3 : ℝ) / 2 * eta) ∧
    min |a| |a - 1| ≤ 2 * (Phi a + Phi b - ((3 : ℝ) / 2 - (3 : ℝ) / 2 * eta)) + eta)

theorem checkedSingleSignalAndPhiBounds : singleSignalAndPhiBounds :=
  ⟨fun _ _ _ _ hp0 hp1 hs ht0_lo ht0_hi ht1_lo ht1_hi =>
     single_signal_cost_lower_bound hp0 hp1 hs ht0_lo ht0_hi ht1_lo ht1_hi,
   phi_linear_coercivity,
   phi_anchor_bound,
   fun _ hz => phi_concavity_margin hz,
   fun _ hz => phi_super_unit_tail hz,
   fun _ _ _ heta hab => ⟨pair_excess_nonneg heta hab, pair_binary_rounding heta hab⟩⟩

def mainReductionValid : Prop :=
  ∀ (I : X3CInstance), 1 ≤ I.q → 1 ≤ I.M →
    let J := reduceX3CMain I
    let N := max (3072 * I.M) (384 * I.M + 2 * (I.M + 3 * I.q))
    let D := 128 * I.M
    J.n = 2 * (I.M + 3 * I.q) + 3 ∧
    J.m = 2 * I.M + 2 ∧
    J.r = 2 ∧
    ValidInstance J ∧
    (∀ i k, 0 < J.q0 i k) ∧
    (∀ k i j, 0 < J.qk k i j) ∧
    J.c ⟨0, by dsimp [J, reduceX3CMain]; omega⟩ = 0 ∧
    (∀ (i i' : Fin J.n), i < i' → J.c i < J.c i') ∧
    (∀ k, J.gamma k = 1) ∧
    (∀ k j, 0 ≤ J.R k j) ∧
    (∀ k (j j' : Fin J.r), j ≤ j' → J.R k j ≤ J.R k j') ∧
    (∀ i k, RatBounded (J.q0 i k) N D) ∧
    (∀ k i j, RatBounded (J.qk k i j) N D) ∧
    (∀ i, RatBounded (J.c i) N D) ∧
    (∀ k, RatBounded (J.gamma k) N D) ∧
    (∀ k j, RatBounded (J.R k j) N D) ∧
    RatBounded J.tau N D

theorem checkedMainReductionValid : mainReductionValid := by
  intro I _ hM
  dsimp only
  have ⟨hq0p, hqkp⟩ := reduceX3CMain_strict_pos I hM
  have ⟨hc0, hcs⟩ := reduceX3CMain_costs_strict_mono I hM
  have ⟨hRnn, hRm⟩ := reduceX3CMain_rewards_nonneg_mono I
  have ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩ := reduceX3CMain_rat_bounds I hM
  exact ⟨rfl, rfl, rfl, reduceX3CMain_valid I hM, hq0p, hqkp, hc0, hcs,
    fun _ => rfl, hRnn, hRm, hb1, hb2, hb3, hb4, hb5, hb6⟩

def mainCompleteness : Prop :=
  ∀ (I : X3CInstance), 1 ≤ I.q → 1 ≤ I.M → HasExactCover I →
    let J := reduceX3CMain I
    (∃ C : Contract J.m J.r,
      FeasibleContract C ∧ DeterministicRationalContract C ∧
      inducedUtility J C = (J.tau : ℝ)) ∧
    IsGreatest
      {u : ℝ | ∃ C : Contract J.m J.r, FeasibleContract C ∧ u = inducedUtility J C}
      (J.tau : ℝ)

theorem checkedMainCompleteness : mainCompleteness :=
  fun I _ hM hyes => main_completeness I hM hyes

def mainSoundnessGap : Prop :=
  ∀ (I : X3CInstance), 1 ≤ I.q → 1 ≤ I.M →
    let J := reduceX3CMain I
    (∀ (C : Contract J.m J.r), FeasibleContract C →
      (∀ (i : Fin J.n), i ≠ targetAct I → IsBestResponse J C i →
        actionUtility J C i ≤ (J.tau : ℝ) - 11 / 8 ∧
        actionUtility J C i < (J.tau : ℝ) - 1 / (24 * (I.M : ℝ) ^ 2)) ∧
      (IsBestResponse J C (targetAct I) →
        actionUtility J C (targetAct I) ≤ (J.tau : ℝ) ∧
        ((J.tau : ℝ) - 1 / (24 * (I.M : ℝ) ^ 2) ≤ actionUtility J C (targetAct I) →
          HasExactCover I)) ∧
      inducedUtility J C ≤ (J.tau : ℝ) ∧
      (¬ HasExactCover I →
        inducedUtility J C < (J.tau : ℝ) - 1 / (24 * (I.M : ℝ) ^ 2)))

theorem checkedMainSoundnessGap : mainSoundnessGap := by
  intro I _ hM
  dsimp only
  intro C hC
  exact ⟨fun i hne hBR => main_nontarget_utility_bound I hM hC hne hBR,
    fun hBR => ⟨main_target_utility_le_tau I hM hC hBR,
      fun hU => main_target_soundness_gap I hM hC hBR hU⟩,
    main_utility_le_tau I hM hC,
    fun hno => main_soundness_gap I hM hno hC⟩

def fullReductionTheorem : Prop :=
  ∀ (I : X3CInstance),
    let J := reduceX3C I
    ValidInstance J ∧
    J.r = 2 ∧
    J.n ≤ 8 * I.M + 3 ∧
    J.m ≤ 2 * I.M + 2 ∧
    (∀ k, J.gamma k = 1) ∧
    (∀ i k, 0 < J.q0 i k) ∧
    (∀ k i j, 0 < J.qk k i j) ∧
    (∀ k j, 0 ≤ J.R k j) ∧
    (∀ k (j j' : Fin J.r), j ≤ j' → J.R k j ≤ J.R k j') ∧
    (∀ i k, RatBounded (J.q0 i k) (max 1 (3072 * I.M)) (max 2 (128 * I.M))) ∧
    (∀ k i j, RatBounded (J.qk k i j) (max 1 (3072 * I.M)) (max 2 (128 * I.M))) ∧
    (∀ i, RatBounded (J.c i) (max 1 (3072 * I.M)) (max 2 (128 * I.M))) ∧
    (∀ k, RatBounded (J.gamma k) (max 1 (3072 * I.M)) (max 2 (128 * I.M))) ∧
    (∀ k j, RatBounded (J.R k j) (max 1 (3072 * I.M)) (max 2 (128 * I.M))) ∧
    RatBounded J.tau (max 1 (3072 * I.M)) (max 2 (128 * I.M)) ∧
    (HasExactCover I ↔
      ∃ C : Contract J.m J.r, FeasibleContract C ∧ (J.tau : ℝ) ≤ inducedUtility J C) ∧
    (HasExactCover I →
      (∃ C : Contract J.m J.r, FeasibleContract C ∧ DeterministicRationalContract C ∧
        inducedUtility J C = (J.tau : ℝ)) ∧
      (∀ C : Contract J.m J.r, FeasibleContract C → inducedUtility J C ≤ (J.tau : ℝ)) ∧
      supUtility J = (J.tau : ℝ)) ∧
    (¬ HasExactCover I →
      (∀ C : Contract J.m J.r, FeasibleContract C →
        inducedUtility J C < (J.tau : ℝ) - 1 / (6 * (J.m : ℝ) ^ 2)) ∧
      supUtility J < (J.tau : ℝ) - 1 / (6 * (J.m : ℝ) ^ 2)) ∧
    (∀ Uhat : ℝ,
      |Uhat - supUtility J| ≤ 1 / (12 * (J.m : ℝ) ^ 2) →
      (HasExactCover I ↔ (J.tau : ℝ) - 1 / (12 * (J.m : ℝ) ^ 2) ≤ Uhat))

theorem checkedFullReductionTheorem : fullReductionTheorem := by
  intro I
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    reduceX3C_valid_and_structure I
  obtain ⟨h16, h17, h18, h19⟩ := full_reduction_complete_sound_gap I
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩

def quadraticPolynomialFormulation : Prop :=
  (∀ (J : ContractInstance), ValidInstance J →
    ((∃ C : Contract J.m J.r, FeasibleContract C ∧ (J.tau : ℝ) ≤ inducedUtility J C) ↔
     (∃ iStar : Fin J.n, ∃ C : Contract J.m J.r,
       FeasibleContract C ∧ IsBestResponse J C iStar ∧ (J.tau : ℝ) ≤ actionUtility J C iStar))) ∧
  (∀ (I : X3CInstance),
    HasExactCover I ↔
      ∃ z : Fin I.M → ℕ, (∀ v, z v = 0 ∨ z v = 1) ∧
        ∀ u : Fin (3 * I.q), (∑ v : Fin I.M, if u ∈ I.sets v then z v else 0) = 1)

theorem checkedQuadraticPolynomialFormulation : quadraticPolynomialFormulation :=
  ⟨fun J hV => quadratic_existential_equiv J hV.1, hasExactCover_iff_indicator⟩

end FrontierRL.CommittedNegativeInspection582.Certificate

-- Public target comparisons and axiom reports.
example : FrontierRL.CommittedNegativeInspection582.Certificate.singleSignalAndPhiBounds := FrontierRL.CommittedNegativeInspection582.Certificate.checkedSingleSignalAndPhiBounds
#print axioms FrontierRL.CommittedNegativeInspection582.Certificate.checkedSingleSignalAndPhiBounds
example : FrontierRL.CommittedNegativeInspection582.Certificate.mainReductionValid := FrontierRL.CommittedNegativeInspection582.Certificate.checkedMainReductionValid
#print axioms FrontierRL.CommittedNegativeInspection582.Certificate.checkedMainReductionValid
example : FrontierRL.CommittedNegativeInspection582.Certificate.mainCompleteness := FrontierRL.CommittedNegativeInspection582.Certificate.checkedMainCompleteness
#print axioms FrontierRL.CommittedNegativeInspection582.Certificate.checkedMainCompleteness
example : FrontierRL.CommittedNegativeInspection582.Certificate.mainSoundnessGap := FrontierRL.CommittedNegativeInspection582.Certificate.checkedMainSoundnessGap
#print axioms FrontierRL.CommittedNegativeInspection582.Certificate.checkedMainSoundnessGap
example : FrontierRL.CommittedNegativeInspection582.Certificate.fullReductionTheorem := FrontierRL.CommittedNegativeInspection582.Certificate.checkedFullReductionTheorem
#print axioms FrontierRL.CommittedNegativeInspection582.Certificate.checkedFullReductionTheorem
example : FrontierRL.CommittedNegativeInspection582.Certificate.quadraticPolynomialFormulation := FrontierRL.CommittedNegativeInspection582.Certificate.checkedQuadraticPolynomialFormulation
#print axioms FrontierRL.CommittedNegativeInspection582.Certificate.checkedQuadraticPolynomialFormulation

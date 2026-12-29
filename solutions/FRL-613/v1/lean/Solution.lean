import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Regret profiles from finite count distributions

A law records the number of times one arm was used on a reference instance.
The no-replacement term accounts for exactly the old paths surviving a
change of law. We work with their total contribution, so the argument need
not constrain what a strategy does after seeing a replacement.
-/

open Finset
namespace TailProfile
noncomputable section

structure Law (N : ℕ) where
  mass : Fin (N+1) → ℝ
  nonneg : ∀ i, 0 ≤ mass i
  total : ∑ i, mass i = 1

def pulls {N : ℕ} (w : Law N) : ℝ := ∑ i, w.mass i * (i.val : ℝ)

def missed {N : ℕ} (w : Law N) (z : ℝ) : ℝ :=
  ∑ i, w.mass i * (((N : ℝ) - i.val) * (1-z)^i.val)

def bernoulli_loss_stmt : Prop :=
  ∀ (z : ℝ), 0 ≤ z → z ≤ 1 → ∀ n : ℕ, 1 - n*z ≤ (1-z)^n

theorem bernoulli_loss : bernoulli_loss_stmt := by
  intro z hz hu n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have hm := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hu)
    have hx : 0 ≤ (n : ℝ) * z^2 := by positivity
    linarith

def path_bound_stmt : Prop :=
  ∀ (N n : ℕ) (z : ℝ), n ≤ N → 0 ≤ z → z ≤ 1 →
    (N : ℝ) - n - N*z*n ≤ ((N : ℝ)-n) * (1-z)^n

theorem path_bound : path_bound_stmt := by
  intro N n z hn hz hu
  have h : (n : ℝ) ≤ N := Nat.cast_le.mpr hn
  have h₁ := mul_le_mul_of_nonneg_left (bernoulli_loss z hz hu n) (sub_nonneg.mpr h)
  have h₂ : 0 ≤ (n : ℝ)^2 * z := by positivity
  linarith

def mean_bounds_stmt : Prop :=
  ∀ (N : ℕ) (w : Law N), 0 ≤ pulls w ∧ pulls w ≤ N

theorem mean_bounds : mean_bounds_stmt := by
  intro N w
  constructor
  · exact sum_nonneg fun i _ => mul_nonneg (w.nonneg i) (Nat.cast_nonneg _)
  · calc
      pulls w ≤ ∑ i, w.mass i * (N : ℝ) := by
        apply sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)) (w.nonneg i)
      _ = N := by rw [← sum_mul, w.total, one_mul]

def coupling_stmt : Prop :=
  ∀ (N : ℕ) (w : Law N) (z : ℝ), 0 ≤ z → z ≤ 1 →
    (N : ℝ) - pulls w - N*z*pulls w ≤ missed w z

theorem coupling : coupling_stmt := by
  intro N w z hz hu
  calc
    _ = ∑ i, w.mass i * ((N : ℝ) - i.val - N*z*i.val) := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, w.total, one_mul, pulls]
      rw [mul_sum]
      apply congrArg (fun x : ℝ => (N : ℝ) - (∑ i, w.mass i * (i.val : ℝ)) - x)
      exact sum_congr rfl fun i _ => by ring
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left
        (path_bound N i.val z (Nat.le_of_lt_succ i.isLt) hz hu) (w.nonneg i)

/-- A uniform reference arm on the all-zero instance gives the exploration floor. -/
def floor_cost_stmt : Prop :=
  ∀ (N : ℕ) (w : Law N) (K : ℝ), 2 ≤ K → K ≤ N → K * pulls w ≤ N →
    let z := K/(4*N)
    0 < z ∧ z ≤ 1 ∧ K ≤ 16 * (z * missed w z)

theorem floor_cost : floor_cost_stmt := by
  intro N w K hk hT hcount
  dsimp only
  let z := K/(4*N)
  have ht : (0:ℝ) < N := by linarith
  have kpos : 0 < K := by linarith
  have hz : 0 < z := by unfold z; positivity
  have hu : z ≤ 1 := (div_le_iff₀ (by positivity : 0 < 4*(N : ℝ))).mpr (by linarith)
  refine ⟨hz, hu, ?_⟩
  have hhalf : 2 * pulls w ≤ (N : ℝ) :=
    (mul_le_mul_of_nonneg_right hk (mean_bounds N w).1).trans hcount
  have heq : (N : ℝ)*z = K/4 := by unfold z; field_simp
  have bound := coupling N w z hz.le hu
  rw [heq] at bound
  have low : (N : ℝ)/4 ≤ missed w z := by linarith
  have mult := mul_le_mul_of_nonneg_left low hz.le
  change K ≤ 16 * (z * missed w z)
  linarith

def powerIndex (e : ℝ) := e / (1+e)

def gap (e U m : ℝ) : ℝ :=
  min (U / m ^ powerIndex e) (U ^ (1+e) / m ^ e)

def rate (e U m : ℝ) : ℝ :=
  min ((m ^ powerIndex e)⁻¹) ((U/m) ^ e)

def probability (a m : ℝ) := min 1 a / (8*m)

def exponents_stmt : Prop :=
  ∀ (e : ℝ), 0 < e → e ≤ 1 →
    0 < powerIndex e ∧ powerIndex e ≤ 1/2 ∧ powerIndex e * (1+e) = e

theorem exponents : exponents_stmt := by
  intro e he he1
  unfold powerIndex
  have hp : 0 < 1+e := by linarith
  exact ⟨by positivity, (div_le_iff₀ hp).mpr (by linarith), div_mul_cancel₀ e hp.ne'⟩

def normalize_stmt : Prop :=
  ∀ (e U m : ℝ), 0 < U → 0 < m → gap e U m = U * rate e U m

theorem normalize : normalize_stmt := by
  intro e U m hU hm
  unfold rate gap
  rw [mul_min_of_nonneg _ _ hU.le, Real.div_rpow hU.le hm.le,
      Real.rpow_add hU, Real.rpow_one]
  rw [div_eq_mul_inv U (m ^ powerIndex e), mul_div_assoc U (U^e) (m^e)]

def gap_bounds_stmt : Prop :=
  ∀ (e U m : ℝ), 0 < e → e ≤ 1 → 1 ≤ U → 1 ≤ m →
    0 < gap e U m ∧ gap e U m ≤ U

theorem gap_bounds : gap_bounds_stmt := by
  intro e U m he he1 hU hm
  have up : 0 < U := by linarith
  have mp : 0 < m := by linarith
  have hd := Real.one_le_rpow hm (exponents e he he1).1.le
  unfold gap
  exact ⟨lt_min (by positivity) (by positivity), (min_le_left _ _).trans
    (div_le_self up.le hd)⟩

def spike_range_stmt : Prop :=
  ∀ (a m : ℝ), 0 < a → 1 ≤ m →
    0 < probability a m ∧ probability a m ≤ 1

theorem spike_range : spike_range_stmt := by
  intro a m ha hm
  have hp : 0 < m := by linarith
  unfold probability
  refine ⟨div_pos (lt_min zero_lt_one ha) (by positivity), ?_⟩
  rw [div_le_iff₀ (by positivity : 0 < 8*m)]
  linarith [min_le_left (1:ℝ) a]

def spike_identity_stmt : Prop :=
  ∀ (e a z : ℝ), 0 < a → 0 < z →
    z * (2*a/z)^(1+e) = (2*a)^(1+e) / z^e

theorem spike_identity : spike_identity_stmt := by
  intro e a z ha hz
  rw [Real.div_rpow (by positivity) hz.le,
      Real.rpow_add hz, Real.rpow_one]
  have hze : 0 < z^e := Real.rpow_pos_of_pos hz _
  field_simp

def spike_small_stmt : Prop :=
  ∀ (e U m a : ℝ), 0 < e → e ≤ 1 → 1 ≤ U → 1 ≤ m →
    0 < a → a ≤ 1 → 64*a ≤ U^(1+e) / m^e →
    probability a m * (2*a / probability a m) ^ (1+e) ≤ U^(1+e)

theorem spike_small : spike_small_stmt := by
  intro e U m a _ he1 _ hm ha hu hb
  have mp : 0 < m := by linarith
  have me : 0 < m^e := Real.rpow_pos_of_pos mp _
  have hx := (le_div_iff₀ me).mp hb
  have hc : (16:ℝ)^e ≤ 16 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 16) he1
  rw [probability, min_eq_right hu]
  have hval : 2*a / (a/(8*m)) = 16*m := by field_simp; ring
  rw [hval, Real.rpow_add (by positivity : 0 < 16*m), Real.rpow_one,
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 16) mp.le]
  calc
    _ = (2*a*m^e) * (16:ℝ)^e := by field_simp; ring
    _ ≤ 2*a*m^e*16 := mul_le_mul_of_nonneg_left hc (by positivity)
    _ ≤ U ^ (1+e) := by linarith [show 0 < a*m^e by positivity]

def spike_large_stmt : Prop :=
  ∀ (e U m a : ℝ), 0 < e → e ≤ 1 → 1 ≤ U → 1 ≤ m →
    1 ≤ a → 64*a ≤ U/m^powerIndex e →
    probability a m * (2*a / probability a m) ^ (1+e) ≤ U^(1+e)

theorem spike_large : spike_large_stmt := by
  intro e U m a he he1 _ hm ha hb
  have mp : 0 < m := by linarith
  have ap : 0 < a := by linarith
  have h0 : 0 < m ^ powerIndex e := Real.rpow_pos_of_pos mp _
  have hx := (le_div_iff₀ h0).mp hb
  have hbase : 16*a*m^powerIndex e ≤ U := by
    linarith [show 0 < a*m^powerIndex e by positivity]
  have hg := Real.rpow_le_rpow (by positivity) hbase (show 0 ≤ 1+e by linarith)
  rw [Real.mul_rpow (by positivity) h0.le, ← Real.rpow_mul mp.le,
      (exponents e he he1).2.2] at hg
  rw [probability, min_eq_left ha]
  have hval : 2*a / (1/(8*m)) = 16*a*m := by field_simp; ring
  rw [hval, Real.mul_rpow (by positivity : 0 ≤ 16*a) mp.le,
      Real.rpow_add mp, Real.rpow_one]
  have hprod : 0 ≤ (16*a)^(1+e)*m^e := by positivity
  calc
    _ = (16*a)^(1+e)*m^e/8 := by field_simp
    _ ≤ U ^ (1+e) := by linarith

def spike_feasible_stmt : Prop :=
  ∀ (e U m : ℝ), 0 < e → e ≤ 1 → 1 ≤ U → 1 ≤ m →
    let a := gap e U m / 64
    let z := probability a m
    0 < a ∧ a ≤ U ∧ 0 < z ∧ z ≤ 1 ∧ z*(2*a/z)^(1+e) ≤ U^(1+e)

theorem spike_feasible : spike_feasible_stmt := by
  intro e U m he he1 hU hm
  let a := gap e U m / 64
  obtain ⟨hg, hl⟩ := gap_bounds e U m he he1 hU hm
  have ha : 0 < a := by unfold a; linarith
  obtain ⟨hp, hq⟩ := spike_range a m ha hm
  refine ⟨ha, by change a ≤ U; unfold a; linarith, hp, hq, ?_⟩
  have hval : 64*a = gap e U m := by unfold a; ring
  rcases le_total a 1 with hs | hs
  · apply spike_small e U m a he he1 hU hm ha hs
    rw [hval]
    exact min_le_right _ _
  · apply spike_large e U m a he he1 hU hm hs
    rw [hval]
    exact min_le_left _ _

/-- A certificate of hard instances. The set B lists the moment roots scored.
The family w a is the tally of a least-pulled competitor when the first
arm is the constant a and all other arms are zero. The law w0 is the
tally of a least-pulled arm when all means are zero. -/
def admissible {N : ℕ} (K : ℝ) (B : Set ℝ)
    (w0 : Law N) (w : ℝ → Law N) (F : ℝ → ℝ) : Prop :=
  K * pulls w0 ≤ N ∧
  ∀ e : ℝ, 0 < e → e ≤ 1 →
    ((∀ z : ℝ, 0 < z → z ≤ 1 → z * missed w0 z ≤ F e) ∧
    ∀ U : ℝ, U ∈ B → 1 ≤ U → ∀ a : ℝ, 0 < a → a ≤ U →
      ((K-1) * (min 1 a * pulls (w a)) ≤ F e ∧
       ∀ z : ℝ, 0 < z → z ≤ 1 → z*(2*a/z)^(1+e) ≤ U^(1+e) →
          a * missed (w a) z ≤ U * F e))

def spending {N : ℕ} (B : Set ℝ) (w : ℝ → Law N) : Set ℝ :=
  {x | ∃ U ∈ B, 1 ≤ U ∧ ∃ a : ℝ, 0 < a ∧ a ≤ U ∧ x = min 1 a * pulls (w a)}

def commonBudget {N : ℕ} (K : ℝ) (B : Set ℝ) (w : ℝ → Law N) : ℝ :=
  min ((N : ℝ)/K) (max 1 (sSup (spending B w)))

def spending_bounds_stmt : Prop :=
  ∀ (N : ℕ) (B : Set ℝ) (w : ℝ → Law N), 1 ∈ B →
    (spending B w).Nonempty ∧ BddAbove (spending B w)

theorem spending_bounds : spending_bounds_stmt := by
  intro N B w h1
  constructor
  · exact ⟨_, 1, h1, le_rfl, 1, zero_lt_one, le_rfl, rfl⟩
  · refine ⟨(N : ℝ), ?_⟩
    rintro x ⟨U, _, _, a, _, _, rfl⟩
    have h := mean_bounds N (w a)
    calc
      _ ≤ 1 * pulls (w a) := mul_le_mul_of_nonneg_right (min_le_left _ _) h.1
      _ ≤ N := by rw [one_mul]; exact h.2

def budget_bounds_stmt : Prop :=
  ∀ (N : ℕ) (K : ℝ) (B : Set ℝ) (w : ℝ → Law N), 2 ≤ K → K ≤ N →
    1 ≤ commonBudget K B w ∧ commonBudget K B w ≤ (N : ℝ)/K

theorem budget_bounds : budget_bounds_stmt := by
  intro N K B w hk ht
  have hkp : 0 < K := by linarith
  exact ⟨le_min ((le_div_iff₀ hkp).mpr (by linarith)) (le_max_left _ _), min_le_left _ _⟩

def budget_charge_stmt : Prop :=
  ∀ (N : ℕ) (K : ℝ) (B : Set ℝ) (w0 : Law N) (w : ℝ → Law N)
    (F : ℝ → ℝ) (e : ℝ), 2 ≤ K → K ≤ N → 1 ∈ B →
    admissible K B w0 w F → 0 < e → e ≤ 1 → K * commonBudget K B w ≤ 16 * F e

theorem budget_charge : budget_charge_stmt := by
  intro N K B w0 w F e hk ht h1 hh he hu
  have kp : 0 < K := by linarith
  have ksub : 0 < K-1 := by linarith
  obtain ⟨hz, hh1, hard⟩ := floor_cost N w0 K hk ht hh.1
  have hw := hh.2 e he hu
  have fb : K ≤ 16 * F e := by linarith [hw.1 _ hz hh1]
  have bnd : sSup (spending B w) ≤ F e / (K-1) := by
    refine csSup_le (spending_bounds N B w h1).1 ?_
    rintro x ⟨U, hB, hU, a, ha, hA, rfl⟩
    rw [le_div_iff₀ ksub, mul_comm]
    exact (hw.2 U hB hU a ha hA).1
  have small : K * sSup (spending B w) ≤ 16 * F e := by
    have hb := (le_div_iff₀ ksub).mp bnd
    by_cases hs : 0 ≤ sSup (spending B w)
    · have hm := mul_le_mul_of_nonneg_right hk hs
      linarith
    · linarith [mul_nonpos_of_nonneg_of_nonpos kp.le (le_of_not_ge hs)]
  apply le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) kp.le)
  rw [mul_max_of_nonneg _ _ kp.le, mul_one]
  exact max_le fb small

def sparse_arm_stmt : Prop :=
  ∀ (N : ℕ) (w : Law N) (a U m : ℝ), 0 < a → a ≤ U → 1 ≤ U → 1 ≤ m →
    min 1 a * pulls w ≤ m →
    probability a m * pulls w ≤ 1/8 ∧ a * pulls w ≤ U*m

theorem sparse_arm : sparse_arm_stmt := by
  intro N w a U m _ hA hU hm hs
  have mp : 0 < m := by linarith
  have up : 0 < U := by linarith
  constructor
  · rw [probability, div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 8*m)]
    linarith
  · rcases le_total a 1 with h | h
    · rw [min_eq_right h] at hs
      exact hs.trans (le_mul_of_one_le_left mp.le hU)
    · rw [min_eq_left h, one_mul] at hs
      exact mul_le_mul hA hs (mean_bounds N w).1 up.le

def spike_cost_stmt : Prop :=
  ∀ (N : ℕ) (w : Law N) (a U m f : ℝ), 0 < a → a ≤ U → 1 ≤ U → 1 ≤ m →
    min 1 a * pulls w ≤ m → a * missed w (probability a m) ≤ U*f →
    7/8 * N*a ≤ U*(f+m)

theorem spike_cost : spike_cost_stmt := by
  intro N w a U m f ha hA hU hm hsp hh
  obtain ⟨hz, hl⟩ := spike_range a m ha hm
  obtain ⟨hs, hgap⟩ := sparse_arm N w a U m ha hA hU hm hsp
  have hN := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg N : (0:ℝ) ≤ N)
  have hmass := coupling N w _ hz.le hl
  have hlow : 7/8 * (N : ℝ) - pulls w ≤ missed w (probability a m) := by linarith
  linarith [mul_le_mul_of_nonneg_left hlow ha.le]

def stochastic_charge_stmt : Prop :=
  ∀ (N : ℕ) (K : ℝ) (B : Set ℝ) (w0 : Law N) (w : ℝ → Law N)
    (F : ℝ → ℝ) (e U : ℝ), 2 ≤ K → K ≤ N → 1 ∈ B →
    admissible K B w0 w F → 0 < e → e ≤ 1 → U ∈ B → 1 ≤ U →
    (N : ℝ) * rate e U (commonBudget K B w) ≤ 1024 * F e

theorem stochastic_charge : stochastic_charge_stmt := by
  intro N K B w0 w F e U hk ht h1 hh he he1 hB hU
  let m := commonBudget K B w
  have kp : 0 < K := by linarith
  have up : 0 < U := by linarith
  have hm : 1 ≤ m := (budget_bounds N K B w hk ht).1
  have mp : 0 < m := by linarith
  have hc : K*m ≤ 16 * F e := budget_charge N K B w0 w F e hk ht h1 hh he he1
  have hm8 : m ≤ 8 * F e := by linarith [mul_le_mul_of_nonneg_right hk mp.le]
  have hr : rate e U m ≤ 1 := by
    have hb := (gap_bounds e U m he he1 hU hm).2
    rw [normalize e U m up mp] at hb
    exact (mul_le_mul_iff_right₀ up).mp (by simpa only [mul_one] using hb)
  change (N : ℝ) * rate e U m ≤ 1024 * F e
  by_cases hs : (N : ℝ)/K ≤ m
  · have htop := (div_le_iff₀ kp).mp hs
    linarith [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  · have hmin : max 1 (sSup (spending B w)) ≤ m := by
      exact (min_le_iff.mp (show min ((N : ℝ)/K) (max 1 (sSup (spending B w))) ≤ m
        from le_rfl)).resolve_left hs
    let a := gap e U m / 64
    obtain ⟨ha, hA, hz, hl, hx⟩ := spike_feasible e U m he he1 hU hm
    have hall : min 1 a * pulls (w a) ≤ m := by
      have hmem : min 1 a * pulls (w a) ∈ spending B w := ⟨U, hB, hU, a, ha, hA, rfl⟩
      have hsup := le_csSup (spending_bounds N B w h1).2 hmem
      exact hsup.trans ((le_max_right _ _).trans hmin)
    have htest := (hh.2 e he he1).2 U hB hU a ha hA
    have hs0 := spike_cost N (w a) a U m (F e) ha hA hU hm hall (htest.2 _ hz hl hx)
    have hgap : a = U * rate e U m / 64 := by unfold a; rw [normalize e U m up mp]
    rw [hgap] at hs0
    apply (mul_le_mul_iff_right₀ up).mp
    have hpositive : 0 < U*m := by positivity
    linarith [mul_le_mul_of_nonneg_left hm8 up.le]

/-- A common budget works across every exponent and every root in the
scored set for a policy supplying the indicated no-hit comparisons. -/
def profile_lower_stmt : Prop :=
  ∀ (N : ℕ) (K : ℝ) (B : Set ℝ) (w0 : Law N) (w : ℝ → Law N)
    (F : ℝ → ℝ), 2 ≤ K → K ≤ N → 1 ∈ B → admissible K B w0 w F →
    ∃ m : ℝ, 1 ≤ m ∧ m ≤ (N : ℝ)/K ∧
      ∀ e U : ℝ, 0 < e → e ≤ 1 → U ∈ B → 1 ≤ U →
        K*m + N * rate e U m ≤ 1040 * F e

theorem profile_lower : profile_lower_stmt := by
  intro N K B w0 w F hk ht h1 hh
  obtain ⟨hl, hu⟩ := budget_bounds N K B w hk ht
  refine ⟨commonBudget K B w, hl, hu, ?_⟩
  intro e U he he1 hB hU
  linarith [budget_charge N K B w0 w F e hk ht h1 hh he he1,
    stochastic_charge N K B w0 w F e U hk ht h1 hh he he1 hB hU]

/-- A policy may store the whole history. It samples an arm from the
distribution at its current state, then observes that arm and its reward. -/
structure Policy (k : ℕ) (State : Type) where
  act : State → Fin k → ℝ
  nonneg : ∀ s i, 0 ≤ act s i
  total : ∀ s, ∑ i, act s i = 1
  update : State → Fin k → ℝ → State

section Histories

variable {k : ℕ} {S : Type}

def hit (j i : Fin k) : ℕ := if i = j then 1 else 0

def run (π : Policy k S) (r : Fin k → ℝ) (j : Fin k) :
    ℕ → S → (ℕ → ℝ) → ℝ
  | 0, _, f => f 0
  | n+1, s, f => ∑ i, π.act s i *
      run π r j n (π.update s i (r i)) (fun l => f (l + hit j i))

def run_congr_stmt : Prop :=
  ∀ (k : ℕ) (S : Type) (π : Policy k S) (r : Fin k → ℝ) (j : Fin k)
    (n : ℕ) (s : S) (f g : ℕ → ℝ),
    (∀ l ≤ n, f l = g l) → run π r j n s f = run π r j n s g

theorem run_congr : run_congr_stmt := by
  intro d A π r j n
  induction n with
  | zero =>
    intro s f g h
    exact h 0 le_rfl
  | succ n ih =>
    intro s f g h
    rw [run, run]
    refine sum_congr rfl fun i _ => congrArg (π.act s i * ·) ?_
    apply ih
    intro l hl
    have hh : hit j i ≤ 1 := by unfold hit; split <;> decide
    exact h _ (Nat.add_le_add hl hh)

def run_constant_stmt : Prop :=
  ∀ (k : ℕ) (S : Type) (π : Policy k S) (r : Fin k → ℝ) (j : Fin k)
    (n : ℕ) (s : S) (b : ℝ), run π r j n s (fun _ => b) = b

theorem run_constant : run_constant_stmt := by
  intro d A π r j n
  induction n with
  | zero => intro s b; rfl
  | succ n ih =>
    intro s b
    rw [run]
    simp only [ih, ← sum_mul, π.total, one_mul]

def run_pos_stmt : Prop :=
  ∀ (k : ℕ) (S : Type) (π : Policy k S) (r : Fin k → ℝ) (j : Fin k)
    (n : ℕ) (s : S) (f : ℕ → ℝ), (∀ l, 0 ≤ f l) → 0 ≤ run π r j n s f

theorem run_pos : run_pos_stmt := by
  intro d A π r j n
  induction n with
  | zero => intro s f h; exact h 0
  | succ n ih =>
    intro s f h
    rw [run]
    exact sum_nonneg fun i _ => mul_nonneg (π.nonneg s i) (ih _ _ fun _ => h _)

def run_affine_stmt : Prop :=
  ∀ (k : ℕ) (S : Type) (π : Policy k S) (r : Fin k → ℝ) (j : Fin k)
    (n : ℕ) (s : S) (a b : ℝ) (f : ℕ → ℝ),
    run π r j n s (fun l => a * f l + b) = a * run π r j n s f + b

theorem run_affine : run_affine_stmt := by
  intro d A π r j n
  induction n with
  | zero => intro s a b f; rfl
  | succ n ih =>
    intro s a b f
    rw [run, run, mul_sum]
    calc
      _ = ∑ i, (a * (π.act s i * run π r j n (π.update s i (r i))
          (fun l => f (l + hit j i))) + π.act s i*b) := by
        refine sum_congr rfl fun i _ => ?_
        rw [ih _ a b (fun l => f (l + hit j i))]
        ring
      _ = _ := by rw [sum_add_distrib, ← sum_mul, π.total, one_mul]

def run_combination_stmt : Prop :=
  ∀ (k : ℕ) (S : Type) (π : Policy k S) (r : Fin k → ℝ) (j : Fin k)
    (n : ℕ) (s : S) (m : ℕ) (a : Fin m → ℝ) (f : Fin m → ℕ → ℝ),
    (∑ i, run π r j n s (f i) * a i) = run π r j n s (fun l => ∑ i, f i l * a i)

theorem run_combination : run_combination_stmt := by
  intro d A π r j n
  induction n with
  | zero => intro s m a f; rfl
  | succ n ih =>
    intro s m a f
    simp only [run, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp only [mul_assoc, ← mul_sum]
    exact congrArg (π.act s i * ·) (ih _ m a (fun u l => f u (l + hit j i)))

def histogram (π : Policy k S) (r : Fin k → ℝ) (j : Fin k)
    (n : ℕ) (s : S) (b : Fin (n+1)) :=
  run π r j n s (fun l => if l = b.val then 1 else 0)

def histogram_test_stmt : Prop :=
  ∀ (k : ℕ) (S : Type) (π : Policy k S) (r : Fin k → ℝ) (j : Fin k)
    (n : ℕ) (s : S) (f : ℕ → ℝ),
    (∑ b, histogram π r j n s b * f b.val) = run π r j n s f

theorem histogram_test : histogram_test_stmt := by
  intro d A π r j n s f
  unfold histogram
  rw [run_combination d A π r j n s (n+1) (fun b => f b.val)
    (fun b l => if l = b.val then 1 else 0)]
  apply run_congr
  intro l hl
  have hw : l < n+1 := Nat.lt_succ_of_le hl
  let b : Fin (n+1) := ⟨l, hw⟩
  rw [sum_eq_single b]
  · simp [b]
  · intro c _ hc
    have hd : l ≠ c.val := fun h => hc (Fin.ext h.symm)
    rw [if_neg hd, zero_mul]
  · intro hb
    exact False.elim (hb (mem_univ b))

def countLaw (π : Policy k S) (r : Fin k → ℝ) (j : Fin k)
    (n : ℕ) (s : S) : Law n where
  mass := histogram π r j n s
  nonneg := fun _ => run_pos k S π r j n s _ (by intro l; split <;> norm_num)
  total := by
    have ht := histogram_test k S π r j n s (fun _ => 1)
    rw [run_constant k S π r j n s 1] at ht
    simpa only [mul_one] using ht

def count_moments_stmt : Prop :=
  ∀ (k : ℕ) (S : Type) (π : Policy k S) (r : Fin k → ℝ) (j : Fin k)
    (n : ℕ) (s : S) (z : ℝ),
    pulls (countLaw π r j n s) = run π r j n s (fun l => (l : ℝ)) ∧
    missed (countLaw π r j n s) z =
      run π r j n s (fun l => ((n : ℝ)-l)*(1-z)^l)

theorem count_moments : count_moments_stmt := by
  intro d A π r j n s z
  exact ⟨histogram_test d A π r j n s (fun l => (l : ℝ)),
    histogram_test d A π r j n s (fun l => ((n : ℝ)-l)*(1-z)^l)⟩

def count_step_stmt : Prop :=
  ∀ (k : ℕ) (S : Type) (π : Policy k S) (r : Fin k → ℝ) (j : Fin k)
    (n : ℕ) (s : S),
    pulls (countLaw π r j (n+1) s) =
      ∑ i, π.act s i * (pulls (countLaw π r j n (π.update s i (r i))) + hit j i)

theorem count_step : count_step_stmt := by
  intro d A π r j n s
  rw [(count_moments d A π r j (n+1) s 0).1, run]
  refine sum_congr rfl fun i _ => congrArg (π.act s i * ·) ?_
  rw [(count_moments d A π r j n _ 0).1]
  simpa only [one_mul, Nat.cast_add] using
    (run_affine d A π r j n (π.update s i (r i)) 1 (hit j i) (fun l => (l : ℝ)))

def total_pulls_stmt : Prop :=
  ∀ (k : ℕ) (S : Type) (π : Policy k S) (r : Fin k → ℝ) (n : ℕ) (s : S),
    (∑ j, pulls (countLaw π r j n s)) = n

theorem total_pulls : total_pulls_stmt := by
  intro d A π r n
  induction n with
  | zero =>
    intro s
    have h : ∀ j, pulls (countLaw π r j 0 s) = 0 := by
      intro j
      rw [(count_moments d A π r j 0 s 0).1, run, Nat.cast_zero]
    simp only [h, sum_const_zero, Nat.cast_zero]
  | succ n ih =>
    intro s
    have step := fun (j : Fin d) => count_step d A π r j n s
    simp only [step]
    rw [sum_comm]
    have hone : ∀ i : Fin d, (∑ j, (hit j i : ℝ)) = 1 := by
      intro i
      simp [hit]
    simp only [← mul_sum, sum_add_distrib, ih, hone, ← sum_mul, π.total, one_mul,
      Nat.cast_succ]

def run_mono_stmt : Prop :=
  ∀ (k : ℕ) (S : Type) (π : Policy k S) (r : Fin k → ℝ) (j : Fin k)
    (n : ℕ) (s : S) (f g : ℕ → ℝ),
    (∀ l, f l ≤ g l) → run π r j n s f ≤ run π r j n s g

theorem run_mono : run_mono_stmt := by
  intro d A π r j n
  induction n with
  | zero => intro s f g h; exact h 0
  | succ n ih =>
    intro s f g h
    rw [run, run]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (ih _ _ _ fun l => h (l + hit j i)) (π.nonneg s i)

/-- Expected cumulative cost with one arm paying x with probability z,
and otherwise the baseline rewards r. The deterministic gap function g
is charged regardless of the reward realization. -/
def loss (π : Policy k S) (r g : Fin k → ℝ) (j : Fin k) (x z : ℝ) :
    ℕ → S → ℝ
  | 0, _ => 0
  | n+1, s => ∑ i, π.act s i * (g i +
      if i = j then
        (1-z) * loss π r g j x z n (π.update s i (r i)) +
         z * loss π r g j x z n (π.update s i x)
      else loss π r g j x z n (π.update s i (r i)))

def loss_nonneg_stmt : Prop :=
  ∀ (k : ℕ) (S : Type) (π : Policy k S) (r g : Fin k → ℝ) (j : Fin k)
    (x z : ℝ) (n : ℕ) (s : S), 0 ≤ z → z ≤ 1 → (∀ i, 0 ≤ g i) →
    0 ≤ loss π r g j x z n s

theorem loss_nonneg : loss_nonneg_stmt := by
  intro d A π r g j x z n
  induction n with
  | zero => intro s _ _ _; exact le_rfl
  | succ n ih =>
    intro s hz hz1 hg
    rw [loss]
    apply sum_nonneg
    intro i _
    apply mul_nonneg (π.nonneg s i)
    apply add_nonneg (hg i)
    split
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hz1) (ih _ hz hz1 hg))
        (mul_nonneg hz (ih _ hz hz1 hg))
    · exact ih _ hz hz1 hg

def survive (n : ℕ) (z : ℝ) (l : ℕ) : ℝ := ((n : ℝ)-l)*(1-z)^l

def hit_step_stmt : Prop :=
  ∀ (k : ℕ) (S : Type) (π : Policy k S) (r : Fin k → ℝ) (j : Fin k)
    (n : ℕ) (s : S) (z : ℝ),
    run π r j n s (fun l => survive (n+1) z (l+1)) =
      (1-z)*run π r j n s (survive n z)

theorem hit_step : hit_step_stmt := by
  intro d A π r j n s z
  calc
    _ = run π r j n s (fun l => (1-z)*survive n z l + 0) := by
      apply run_congr
      intro l _
      simp only [survive, Nat.cast_add, Nat.cast_one, pow_succ]
      ring
    _ = _ := by rw [run_affine d A π r j n s (1-z) 0 (survive n z), add_zero]

def other_step_stmt : Prop :=
  ∀ (k : ℕ) (S : Type) (π : Policy k S) (r : Fin k → ℝ) (j : Fin k)
    (n : ℕ) (s : S) (z : ℝ), 0 ≤ z → z ≤ 1 →
    run π r j n s (survive (n+1) z) ≤ run π r j n s (survive n z) + 1

theorem other_step : other_step_stmt := by
  intro d A π r j n s z hz hu
  calc
    _ ≤ run π r j n s (fun l => 1*survive n z l + 1) := by
      apply run_mono
      intro l
      have hc := pow_le_one₀ (sub_nonneg.mpr hu) (by linarith : 1-z ≤ 1) (n := l)
      simp only [survive, Nat.cast_add, Nat.cast_one]
      linarith
    _ = _ := by rw [run_affine d A π r j n s 1 1 (survive n z), one_mul]

def loss_survival_stmt : Prop :=
  ∀ (k : ℕ) (S : Type) (π : Policy k S) (r g : Fin k → ℝ) (j : Fin k)
    (x z a : ℝ) (n : ℕ) (s : S), 0 ≤ z → z ≤ 1 → 0 ≤ a → (∀ i, 0 ≤ g i) →
    (∀ i, i ≠ j → a ≤ g i) →
    a * run π r j n s (survive n z) ≤ loss π r g j x z n s

theorem loss_survival : loss_survival_stmt := by
  intro d A π r g j x z a n
  induction n with
  | zero =>
    intro s _ _ _ _ _
    simp [run, loss, survive]
  | succ n ih =>
    intro s hz hu ha hg hgap
    rw [run, loss, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm a (π.act s i)]
    apply mul_le_mul_of_nonneg_left _ (π.nonneg s i)
    have step := ih (π.update s i (r i)) hz hu ha hg hgap
    by_cases heq : i = j
    · rw [if_pos heq]
      have hh : hit j i = 1 := if_pos heq
      simp only [hh]
      rw [hit_step d A π r j n _ z]
      have hx := loss_nonneg d A π r g j x z n (π.update s i x) hz hu hg
      linarith [hg i, mul_le_mul_of_nonneg_left step (sub_nonneg.mpr hu),
        mul_nonneg hz hx]
    · rw [if_neg heq]
      have hh : hit j i = 0 := if_neg heq
      simp only [hh, Nat.add_zero]
      have hs := other_step d A π r j n (π.update s i (r i)) z hz hu
      linarith [mul_le_mul_of_nonneg_left hs ha, hgap i heq]

def bandit_coupling_stmt : Prop :=
  ∀ (k : ℕ) (S : Type) (π : Policy k S) (r g : Fin k → ℝ) (j : Fin k)
    (x z a : ℝ) (n : ℕ) (s : S), 0 ≤ z → z ≤ 1 → 0 ≤ a → (∀ i, 0 ≤ g i) →
    (∀ i, i ≠ j → a ≤ g i) →
    a * missed (countLaw π r j n s) z ≤ loss π r g j x z n s

theorem bandit_coupling : bandit_coupling_stmt := by
  intro d A π r g j x z a n s hz hu ha hg hgap
  rw [(count_moments d A π r j n s z).2]
  exact loss_survival d A π r g j x z a n s hz hu ha hg hgap

def min_count_stmt : Prop :=
  ∀ (k : ℕ) (u : Fin (k+1) → ℝ),
    ∃ j, ((k : ℝ)+1)*u j ≤ ∑ i, u i

theorem min_count : min_count_stmt := by
  intro d u
  obtain ⟨j, _, hj⟩ := exists_min_image (univ : Finset (Fin (d+1))) u univ_nonempty
  refine ⟨j, ?_⟩
  calc
    _ = ∑ _ : Fin (d+1), u j := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ]
    _ ≤ _ := sum_le_sum hj

end Histories

def reference {k : ℕ} (a : ℝ) (i : Fin (k+2)) : ℝ := if i = 0 then a else 0

def penalty {k : ℕ} (a : ℝ) (j i : Fin (k+2)) : ℝ :=
  if i = j then 0 else 2*a - reference a i

def effective_arms (k : ℕ) : ℝ := (k : ℝ)+1+1

def gain_identity_stmt : Prop :=
  ∀ (k : ℕ) (j : Fin (k+2)) (a z : ℝ), j ≠ 0 → 0 < a → 0 < z →
    (∀ i, 0 ≤ penalty a j i) ∧ (∀ i, i ≠ j → a ≤ penalty a j i) ∧
    (∀ i, penalty a j i = 2*a -
      (if i = j then (1-z)*reference a i + z*(2*a/z) else reference a i))

theorem gain_identity : gain_identity_stmt := by
  intro k j a z hj ha hz
  have h : ∀ i, i ≠ j → a ≤ penalty a j i := by
    intro i hi
    rw [penalty, if_neg hi, reference]
    split <;> linarith
  refine ⟨?_, h, ?_⟩
  · intro i
    by_cases he : i = j
    · rw [penalty, if_pos he]
    · exact ha.le.trans (h i he)
  · intro i
    by_cases he : i = j
    · subst i
      rw [penalty, if_pos rfl, if_pos rfl, reference, if_neg hj,
        mul_zero, zero_add, mul_div_cancel₀ _ hz.ne', sub_self]
    · rw [penalty, if_neg he, if_neg he]

/-- Testing just the zero law with one Bernoulli arm, the deterministic
reference and the indicated two-point alternatives suffices. -/
def covers {k : ℕ} {S : Type} (π : Policy (k+2) S) (s : S)
    (N : ℕ) (B : Set ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → e ≤ 1 →
    (∀ (j : Fin (k+2)) (z : ℝ), 0 < z → z ≤ 1 →
      loss π (fun _ => 0) (fun i => if i = j then 0 else z) j 1 z N s ≤ F e) ∧
    ∀ U ∈ B, 1 ≤ U → ∀ a : ℝ, 0 < a → a ≤ U →
      (a * (∑ i : Fin (k+1), pulls (countLaw π (reference a) i.succ N s))
        ≤ max 1 a * F e) ∧
      ∀ (j : Fin (k+2)), j ≠ 0 → ∀ z : ℝ, 0 < z → z ≤ 1 →
        z*(2*a/z)^(1+e) ≤ U^(1+e) →
        loss π (reference a) (penalty a j) j (2*a/z) z N s ≤ U * F e

def deterministic_charge_stmt : Prop :=
  ∀ (a x y f k : ℝ), 0 < a → k*x ≤ y → a*y ≤ max 1 a * f →
    k * (min 1 a*x) ≤ f

theorem deterministic_charge : deterministic_charge_stmt := by
  intro a x y f k ha hx hy
  rcases le_total a 1 with h | h
  · rw [max_eq_left h, one_mul] at hy
    rw [min_eq_right h]
    linarith [mul_le_mul_of_nonneg_left hx ha.le]
  · rw [max_eq_right h] at hy
    rw [min_eq_left h, one_mul]
    exact hx.trans ((mul_le_mul_iff_right₀ ha).mp hy)

def count_extraction_stmt : Prop :=
  ∀ (k : ℕ) (S : Type) (π : Policy (k+2) S) (s : S) (N : ℕ)
    (B : Set ℝ) (F : ℝ → ℝ), covers π s N B F →
    ∃ (w0 : Law N) (w : ℝ → Law N), admissible (effective_arms k) B w0 w F

theorem count_extraction : count_extraction_stmt := by
  intro k S π s N B F hc
  obtain ⟨first, hfirst⟩ := min_count (k+1)
    (fun j => pulls (countLaw π (fun _ => 0) j N s))
  have ex := fun (a : ℝ) => min_count k
    (fun i => pulls (countLaw π (reference a) i.succ N s))
  let other (a : ℝ) := Classical.choose (ex a)
  have hother (a : ℝ) := Classical.choose_spec (ex a)
  refine ⟨countLaw π (fun _ => 0) first N s,
    fun a => countLaw π (reference a) (other a).succ N s, ?_, ?_⟩
  · unfold effective_arms
    rw [Nat.cast_succ, total_pulls] at hfirst
    exact hfirst
  intro e he he1
  obtain ⟨ht, hb⟩ := hc e he he1
  constructor
  · intro z hz hu
    apply le_trans _ (ht first z hz hu)
    apply bandit_coupling _ _ _ _ _ _ _ _ _ _ _ hz.le hu hz.le
    · intro i
      split
      · exact le_rfl
      · exact hz.le
    · intro i hi
      rw [if_neg hi]
  · intro U hB hU a ha hl
    obtain ⟨hdet, hnew⟩ := hb U hB hU a ha hl
    constructor
    · unfold effective_arms
      rw [add_sub_cancel_right]
      exact deterministic_charge _ _ _ _ _ ha (hother a) hdet
    · intro z hz hu hpow
      have hne : (other a).succ ≠ 0 := Fin.succ_ne_zero _
      obtain ⟨hpos, hgap, _⟩ := gain_identity k _ a z hne ha hz
      exact (bandit_coupling _ _ _ _ _ _ _ _ _ _ _ hz.le hu ha.le hpos hgap).trans
        (hnew _ hne z hz hu hpow)

def adaptive_frontier_stmt : Prop :=
  ∀ (k : ℕ) (S : Type) (π : Policy (k+2) S) (s : S) (N : ℕ)
    (B : Set ℝ) (F : ℝ → ℝ), effective_arms k ≤ N → 1 ∈ B → covers π s N B F →
    ∃ m : ℝ, 1 ≤ m ∧ m ≤ (N : ℝ)/effective_arms k ∧
      ∀ e U : ℝ, 0 < e → e ≤ 1 → U ∈ B → 1 ≤ U →
        effective_arms k*m + N * rate e U m ≤ 1040 * F e

theorem adaptive_frontier : adaptive_frontier_stmt := by
  intro k S π s N B F ht h1 hc
  obtain ⟨w0, w, hw⟩ := count_extraction k S π s N B F hc
  have hk : 2 ≤ effective_arms k := by
    unfold effective_arms
    linarith [Nat.cast_nonneg (α := ℝ) k]
  exact profile_lower N _ B w0 w F hk ht h1 hw

def loss_ceiling_stmt : Prop :=
  ∀ (k : ℕ) (S : Type) (π : Policy k S) (r g : Fin k → ℝ) (j : Fin k)
    (x z b : ℝ) (n : ℕ) (s : S), 0 ≤ z → z ≤ 1 → (∀ i, g i ≤ b) →
    loss π r g j x z n s ≤ n*b

theorem loss_ceiling : loss_ceiling_stmt := by
  intro d A π r g j x z b n
  induction n with
  | zero =>
    intro s _ _ _
    simp only [loss, Nat.cast_zero, zero_mul, le_refl]
  | succ n ih =>
    intro s hz hu hg
    rw [loss]
    calc
      _ ≤ ∑ i, π.act s i * (b + n*b) := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (add_le_add (hg i) ?_) (π.nonneg s i)
        have hr := ih (π.update s i (r i)) hz hu hg
        split
        · have ht := ih (π.update s i x) hz hu hg
          linarith [mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hu),
            mul_le_mul_of_nonneg_left ht hz]
        · exact hr
      _ = _ := by rw [← sum_mul, π.total, one_mul, Nat.cast_succ]; ring

def nonempty_cover_stmt : Prop :=
  ∀ (k : ℕ) (S : Type) (π : Policy (k+2) S) (s : S) (N : ℕ) (B : Set ℝ),
    covers π s N B (fun _ => 2*(N : ℝ))

theorem nonempty_cover : nonempty_cover_stmt := by
  intro k S π s N B _ _ _
  have ht := Nat.cast_nonneg (α := ℝ) N
  constructor
  · intro j z hz hu
    have h : ∀ i : Fin (k+2), (if i = j then (0:ℝ) else z) ≤ 2 := by
      intro i
      split <;> linarith
    exact (loss_ceiling _ _ π (fun _ => 0) _ j 1 z 2 N s hz.le hu h).trans (by linarith)
  · intro U _ hU a ha hA
    constructor
    · have hsum := total_pulls (k+2) S π (reference a) N s
      rw [Fin.sum_univ_succ] at hsum
      have hzero := (mean_bounds N (countLaw π (reference a) 0 N s)).1
      have hle : (∑ i : Fin (k+1), pulls (countLaw π (reference a) i.succ N s)) ≤ N := by
        linarith
      calc
        _ ≤ a * N := mul_le_mul_of_nonneg_left hle ha.le
        _ ≤ max 1 a * (2 * (N : ℝ)) := by
          apply mul_le_mul (le_max_right _ _) (by linarith) ht
          exact zero_le_one.trans (le_max_left _ _)
    · intro j _ z hz hu _
      have h : ∀ i, penalty a j i ≤ 2*U := by
        intro i
        unfold penalty reference
        split
        · linarith
        · split <;> linarith
      apply le_trans (loss_ceiling _ _ _ _ _ _ _ _ _ _ _ hz.le hu h)
      exact le_of_eq (by ring)

/-! ## Deterministic charges in the upper bound -/

def eligibleCost (m d : ℝ) (j : ℕ) :=
  if (2:ℝ)^j*d ≤ 4 then 5*m*2^j*d else 0

def early_sum_stmt : Prop :=
  ∀ (m d : ℝ) (L : ℕ), 0 ≤ m → 0 ≤ d →
    let total := ∑ j ∈ range L, eligibleCost m d j
    total ≤ 40*m ∧ total ≤ 5*m*2^L*d

theorem early_sum : early_sum_stmt := by
  intro m d L hm hd
  induction L with
  | zero => dsimp only; rw [range_zero, sum_empty]; constructor <;> positivity
  | succ L ih =>
    dsimp only at ih ⊢
    rw [sum_range_succ, eligibleCost, pow_succ]
    have hx : 0 ≤ m*2^L*d := by positivity
    split
    · next h =>
        have hh := mul_le_mul_of_nonneg_left h hm
        constructor <;> linarith [ih.2]
    · constructor <;> linarith [ih.1, ih.2]

def deviationCost (m d h err : ℝ) (j : ℕ) :=
  if 4 < (2:ℝ)^j*d ∧ 1024*h < d ∧ d/4 < err then 5*m*2^j*d else 0

def batch_charge_stmt : Prop :=
  ∀ (m d Y h err w : ℝ) (j : ℕ), 0 < m → 0 ≤ d → 0 ≤ Y → 0 ≤ h →
    0 ≤ w → w ≤ 5*m*2^j →
    (0 < w → d ≤ Y + err + m/(m*2^j)) →
    w*d ≤ w*(2*Y+1024*h) + eligibleCost m d j + deviationCost m d h err j

theorem batch_charge : batch_charge_stmt := by
  intro m d Y h err w j hm hd hY hh hw hw5 hc
  have pos : 0 < m*2^j := by positivity
  have hlow : 0 ≤ w*(2*Y+1024*h) := by positivity
  have hpay := mul_le_mul_of_nonneg_right hw5 hd
  by_cases hsmall : (2:ℝ)^j*d ≤ 4
  · rw [eligibleCost, if_pos hsmall, deviationCost, if_neg (fun h => (not_lt.mpr hsmall) h.1)]
    linarith
  rw [eligibleCost, if_neg hsmall, add_zero]
  have he : 0 ≤ deviationCost m d h err j := by
    unfold deviationCost
    split
    · positivity
    · exact le_rfl
  by_cases hcheap : d ≤ 2*Y+1024*h
  · exact (mul_le_mul_of_nonneg_left hcheap hw).trans (le_add_of_nonneg_right he)
  rcases eq_or_lt_of_le hw with hw0 | hwp
  · rw [← hw0, zero_mul, zero_mul, zero_add]
    exact he
  have hb : m/(m*2^j) < d/4 := by
    rw [div_lt_iff₀ pos]
    linarith [mul_lt_mul_of_pos_left (lt_of_not_ge hsmall) hm]
  have hex : d/4 < err := by linarith [hc hwp]
  have hgate : 4 < (2:ℝ)^j*d ∧ 1024*h < d ∧ d/4 < err :=
    ⟨lt_of_not_ge hsmall, by linarith, hex⟩
  rw [deviationCost, if_pos hgate]
  exact hpay.trans (le_add_of_nonneg_left hlow)

def arm_charge_stmt : Prop :=
  ∀ (m d Y h : ℝ) (L : ℕ) (w err : ℕ → ℝ),
    0 < m → 0 ≤ d → 0 ≤ Y → 0 ≤ h →
    (∀ j < L, 0 ≤ w j ∧ w j ≤ 5*m*2^j ∧
      (0 < w j → d ≤ Y + err j + m/(m*2^j))) →
    (∑ j ∈ range L, w j*d) ≤
      (∑ j ∈ range L, w j)*(2*Y+1024*h) + 40*m +
        ∑ j ∈ range L, deviationCost m d h (err j) j

theorem arm_charge : arm_charge_stmt := by
  intro m d Y h L w err hm hd hY hh gate
  have hstep : ∀ j ∈ range L, w j*d ≤
      w j*(2*Y+1024*h) + eligibleCost m d j + deviationCost m d h (err j) j := by
    intro j hj
    obtain ⟨hw, hu, hc⟩ := gate j (mem_range.mp hj)
    exact batch_charge m d Y h (err j) (w j) j hm hd hY hh hw hu hc
  have hs := sum_le_sum hstep
  rw [sum_add_distrib, sum_add_distrib] at hs
  rw [sum_mul]
  exact hs.trans (add_le_add (add_le_add le_rfl (early_sum m d L hm.le hd).1) le_rfl)

def batch_regret_stmt : Prop :=
  ∀ (k L : ℕ) (m Y h T : ℝ) (d : Fin k → ℝ)
    (w err : Fin k → ℕ → ℝ), 0 < m → 0 ≤ Y → 0 ≤ h →
    (∀ i, 0 ≤ d i) →
    (∑ i, ∑ j ∈ range L, w i j) ≤ T →
    (∀ i j, j < L → 0 ≤ w i j ∧ w i j ≤ 5*m*2^j ∧
      (0 < w i j → d i ≤ Y + err i j + m/(m*2^j))) →
    (∑ i, ∑ j ∈ range L, w i j * d i) ≤
      T*(2*Y+1024*h) + (k : ℝ)*(40*m) +
        ∑ i, ∑ j ∈ range L, deviationCost m (d i) h (err i j) j

theorem batch_regret : batch_regret_stmt := by
  intro k L m Y h T d w err hm hY hh hd hT hc
  have bound := Finset.sum_le_sum (s := (univ : Finset (Fin k)))
    (fun i _ => arm_charge m (d i) Y h L (w i) (err i) hm (hd i) hY hh (hc i))
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at bound
  have mult := mul_le_mul_of_nonneg_right hT (by positivity : 0 ≤ 2*Y+1024*h)
  exact bound.trans (add_le_add (add_le_add mult le_rfl) le_rfl)

/-- A late doubling tail is summable even for the smallest allowed orders. -/
def variance_tail_stmt : Prop :=
  ∀ (m d D b C : ℝ), 0 < m → 0 < d → 0 ≤ D → D ≤ d → 1 ≤ b*d → 0 ≤ C →
    (5*m*b*d)*(C*(D/(b*d^2))^3) ≤ 5*C*m/(b*d)^2

theorem variance_tail : variance_tail_stmt := by
  intro m d D b C hm hd hD hdD hb hC
  have bpos : 0 < b := by
    by_contra! hn
    linarith [mul_nonpos_of_nonpos_of_nonneg hn hd.le]
  have hp : D^3 ≤ d^3 := by gcongr
  calc
    _ = 5*C*m/(b*d)^2 * (D^3/d^3) := by field_simp
    _ ≤ _ := mul_le_of_le_one_right (by positivity)
      ((div_le_iff₀ (by positivity : 0 < d^3)).mpr (by linarith))

def dyadic_tail_stmt : Prop :=
  ∀ (x : ℝ) (L : ℕ), 0 ≤ x → (∑ j ∈ range L, x / (4:ℝ)^j) ≤ 4*x/3

theorem dyadic_tail : dyadic_tail_stmt := by
  intro x L hx
  have exactSum : (∑ j ∈ range L, x / (4:ℝ)^j) + (4*x/3)/4^L = 4*x/3 := by
    induction L with
    | zero => simp
    | succ L ih =>
      rw [sum_range_succ, pow_succ]
      have he : x/(4:ℝ)^L+(4*x/3)/(4^L*4)=(4*x/3)/4^L := by field_simp; ring
      linarith
  linarith [show 0 ≤ (4*x/3)/4^L by positivity]

/-- Conditional on a loss of size d, this is the comparison factor used
when the later test might remove the reference arm. -/
def removal_stmt : Prop :=
  ∀ (e L d D C v : ℝ), 0 < e → 0 < L → 0 < d → 0 ≤ D → 0 ≤ C →
    v * (d+1/L)^(1+e) ≤ C * D / L^e → d*v ≤ C*D

theorem removal : removal_stmt := by
  intro e L d D C v he hL hd hD hC h
  by_cases hv : v ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos hd.le hv).trans (mul_nonneg hC hD)
  have vpos := lt_of_not_ge hv
  have hle : (1:ℝ) ≤ L * (d+1/L) := by
    rw [mul_add, mul_div_cancel₀ _ hL.ne']
    linarith [mul_pos hL hd]
  have base : 0 < d+1/L := by positivity
  have hp := Real.one_le_rpow hle he.le
  rw [Real.mul_rpow hL.le base.le] at hp
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hL _), Real.rpow_add base, Real.rpow_one] at h
  calc
    d*v ≤ (d+1/L)*v := mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) vpos.le
    _ ≤ (d+1/L)*v*(L^e*(d+1/L)^e) := le_mul_of_one_le_right (by positivity) hp
    _ ≤ _ := by linarith

def test_charge_stmt : Prop :=
  ∀ (L A D : ℝ), 1 ≤ L → 0 ≤ A → A^2 ≤ D →
    L^2 * Real.sqrt L * A ≤ 1 + L^5 * D

theorem test_charge : test_charge_stmt := by
  intro L A D hL _ hD
  have hp : 0 < L := by linarith
  have hs : (L^2*Real.sqrt L*A)^2 ≤ L^5*D := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hp.le]
    linarith [mul_le_mul_of_nonneg_left hD (show 0 ≤ L^5 by positivity)]
  linarith [sq_nonneg (L^2*Real.sqrt L*A-1), show 0 ≤ L^5*D by
    exact mul_nonneg (by positivity) ((sq_nonneg _).trans hD)]

def order_separation_stmt : Prop :=
  ∀ e : ℝ, 0 < e → e < 1/4 →
    (1+e)/(1+2*e) < 1-2*e/3

theorem order_separation : order_separation_stmt := by
  intro e he hu
  have hd : 0 < 1+2*e := by linarith
  rw [div_lt_iff₀ hd]
  linarith [mul_pos he (show 0 < 1-4*e by linarith)]

def anytime_power_stmt : Prop :=
  ∀ e q : ℝ, 0 < e → e ≤ 1 → q ≤ 1/(1+powerIndex e) →
    1/3 ≤ 1-q*e

theorem anytime_power : anytime_power_stmt := by
  intro e q he hu hq
  have hp : 0 < 1 + e := by linarith
  have hx := (exponents e he hu).1
  have h := (le_div_iff₀ (by linarith : 0 < 1 + powerIndex e)).mp hq
  have hh := mul_le_mul_of_nonneg_right h hp.le
  have heq := (exponents e he hu).2.2
  have hq0 : q*(1+2*e) ≤ 1+e := by linarith [congrArg (q * ·) heq]
  apply (mul_le_mul_iff_right₀ (by linarith : 0 < 1 + 2*e)).mp
  linarith [mul_le_mul_of_nonneg_right hq0 he.le,
    mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 2+3*e by linarith)]

end

end TailProfile

-- Public statement comparisons and dependency reports.
example : TailProfile.bernoulli_loss_stmt := TailProfile.bernoulli_loss
#print axioms TailProfile.bernoulli_loss
example : TailProfile.path_bound_stmt := TailProfile.path_bound
#print axioms TailProfile.path_bound
example : TailProfile.mean_bounds_stmt := TailProfile.mean_bounds
#print axioms TailProfile.mean_bounds
example : TailProfile.coupling_stmt := TailProfile.coupling
#print axioms TailProfile.coupling
example : TailProfile.floor_cost_stmt := TailProfile.floor_cost
#print axioms TailProfile.floor_cost
example : TailProfile.exponents_stmt := TailProfile.exponents
#print axioms TailProfile.exponents
example : TailProfile.normalize_stmt := TailProfile.normalize
#print axioms TailProfile.normalize
example : TailProfile.gap_bounds_stmt := TailProfile.gap_bounds
#print axioms TailProfile.gap_bounds
example : TailProfile.spike_range_stmt := TailProfile.spike_range
#print axioms TailProfile.spike_range
example : TailProfile.spike_identity_stmt := TailProfile.spike_identity
#print axioms TailProfile.spike_identity
example : TailProfile.spike_small_stmt := TailProfile.spike_small
#print axioms TailProfile.spike_small
example : TailProfile.spike_large_stmt := TailProfile.spike_large
#print axioms TailProfile.spike_large
example : TailProfile.spike_feasible_stmt := TailProfile.spike_feasible
#print axioms TailProfile.spike_feasible
example : TailProfile.spending_bounds_stmt := TailProfile.spending_bounds
#print axioms TailProfile.spending_bounds
example : TailProfile.budget_bounds_stmt := TailProfile.budget_bounds
#print axioms TailProfile.budget_bounds
example : TailProfile.budget_charge_stmt := TailProfile.budget_charge
#print axioms TailProfile.budget_charge
example : TailProfile.sparse_arm_stmt := TailProfile.sparse_arm
#print axioms TailProfile.sparse_arm
example : TailProfile.spike_cost_stmt := TailProfile.spike_cost
#print axioms TailProfile.spike_cost
example : TailProfile.stochastic_charge_stmt := TailProfile.stochastic_charge
#print axioms TailProfile.stochastic_charge
example : TailProfile.profile_lower_stmt := TailProfile.profile_lower
#print axioms TailProfile.profile_lower
example : TailProfile.run_congr_stmt := TailProfile.run_congr
#print axioms TailProfile.run_congr
example : TailProfile.run_constant_stmt := TailProfile.run_constant
#print axioms TailProfile.run_constant
example : TailProfile.run_pos_stmt := TailProfile.run_pos
#print axioms TailProfile.run_pos
example : TailProfile.run_affine_stmt := TailProfile.run_affine
#print axioms TailProfile.run_affine
example : TailProfile.run_combination_stmt := TailProfile.run_combination
#print axioms TailProfile.run_combination
example : TailProfile.histogram_test_stmt := TailProfile.histogram_test
#print axioms TailProfile.histogram_test
example : TailProfile.count_moments_stmt := TailProfile.count_moments
#print axioms TailProfile.count_moments
example : TailProfile.count_step_stmt := TailProfile.count_step
#print axioms TailProfile.count_step
example : TailProfile.total_pulls_stmt := TailProfile.total_pulls
#print axioms TailProfile.total_pulls
example : TailProfile.run_mono_stmt := TailProfile.run_mono
#print axioms TailProfile.run_mono
example : TailProfile.loss_nonneg_stmt := TailProfile.loss_nonneg
#print axioms TailProfile.loss_nonneg
example : TailProfile.hit_step_stmt := TailProfile.hit_step
#print axioms TailProfile.hit_step
example : TailProfile.other_step_stmt := TailProfile.other_step
#print axioms TailProfile.other_step
example : TailProfile.loss_survival_stmt := TailProfile.loss_survival
#print axioms TailProfile.loss_survival
example : TailProfile.bandit_coupling_stmt := TailProfile.bandit_coupling
#print axioms TailProfile.bandit_coupling
example : TailProfile.min_count_stmt := TailProfile.min_count
#print axioms TailProfile.min_count
example : TailProfile.gain_identity_stmt := TailProfile.gain_identity
#print axioms TailProfile.gain_identity
example : TailProfile.deterministic_charge_stmt := TailProfile.deterministic_charge
#print axioms TailProfile.deterministic_charge
example : TailProfile.count_extraction_stmt := TailProfile.count_extraction
#print axioms TailProfile.count_extraction
example : TailProfile.adaptive_frontier_stmt := TailProfile.adaptive_frontier
#print axioms TailProfile.adaptive_frontier
example : TailProfile.loss_ceiling_stmt := TailProfile.loss_ceiling
#print axioms TailProfile.loss_ceiling
example : TailProfile.nonempty_cover_stmt := TailProfile.nonempty_cover
#print axioms TailProfile.nonempty_cover
example : TailProfile.early_sum_stmt := TailProfile.early_sum
#print axioms TailProfile.early_sum
example : TailProfile.batch_charge_stmt := TailProfile.batch_charge
#print axioms TailProfile.batch_charge
example : TailProfile.arm_charge_stmt := TailProfile.arm_charge
#print axioms TailProfile.arm_charge
example : TailProfile.batch_regret_stmt := TailProfile.batch_regret
#print axioms TailProfile.batch_regret
example : TailProfile.variance_tail_stmt := TailProfile.variance_tail
#print axioms TailProfile.variance_tail
example : TailProfile.dyadic_tail_stmt := TailProfile.dyadic_tail
#print axioms TailProfile.dyadic_tail
example : TailProfile.removal_stmt := TailProfile.removal
#print axioms TailProfile.removal
example : TailProfile.test_charge_stmt := TailProfile.test_charge
#print axioms TailProfile.test_charge
example : TailProfile.order_separation_stmt := TailProfile.order_separation
#print axioms TailProfile.order_separation
example : TailProfile.anytime_power_stmt := TailProfile.anytime_power
#print axioms TailProfile.anytime_power

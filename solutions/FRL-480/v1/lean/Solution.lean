import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

set_option autoImplicit false

namespace FrontierRL.ReplayTD480

noncomputable section

-- Section 1: Elementary real, finite-sum, and telescoping inequalities.

lemma neg_log_one_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -Real.log (1 - x) ≤ 2 * x := by
  have hpos : 0 < 1 - x := by linarith
  have hinv_pos : 0 < (1 - x)⁻¹ := inv_pos.mpr hpos
  have hlog : -Real.log (1 - x) = Real.log ((1 - x)⁻¹) := (Real.log_inv (1 - x)).symm
  rw [hlog]
  have h1 : Real.log ((1 - x)⁻¹) ≤ (1 - x)⁻¹ - 1 := Real.log_le_sub_one_of_pos hinv_pos
  have h2 : (1 - x)⁻¹ - 1 ≤ 2 * x := by
    rw [sub_le_iff_le_add]
    have hmul : 1 ≤ (2 * x + 1) * (1 - x) := by nlinarith
    have := (div_le_iff₀ hpos).mpr hmul
    rw [inv_eq_one_div]
    exact this
  exact h1.trans h2

lemma sq_mul_exp_neg_le_one {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 * Real.exp (-x) ≤ 1 := by
  have h1 : x / 2 ≤ Real.exp (x / 2 - 1) := by
    have := Real.add_one_le_exp (x / 2 - 1)
    linarith
  have he : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have h2 : x ≤ Real.exp (x / 2) := by
    rw [Real.exp_sub] at h1
    have hexp1 : 0 < Real.exp 1 := Real.exp_pos 1
    have h3 : x / 2 * Real.exp 1 ≤ Real.exp (x / 2) := (le_div_iff₀ hexp1).mp h1
    nlinarith
  have hsq : x ^ 2 ≤ (Real.exp (x / 2)) ^ 2 := by nlinarith [Real.exp_pos (x / 2)]
  have hexp_sq : (Real.exp (x / 2)) ^ 2 = Real.exp x := by
    rw [sq, ← Real.exp_add]
    ring_nf
  rw [hexp_sq] at hsq
  have hpos : 0 < Real.exp x := Real.exp_pos x
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one hpos]
  exact hsq

lemma one_sub_exp_neg_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ 1 - Real.exp (-x) := by
  have hpos : 0 < 1 + x := by linarith
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have h2 : Real.exp (-x) ≤ (1 + x)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hpos h1
  have h3 : x / 2 ≤ 1 - (1 + x)⁻¹ := by
    have hmul : (1 - x / 2) * (1 + x) ≥ 1 := by nlinarith
    have hinv : (1 + x)⁻¹ ≤ 1 - x / 2 := by
      rw [inv_eq_one_div, div_le_iff₀ hpos]
      linarith
    linarith
  linarith

lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 : Real.exp (1 / 2 : ℝ) = (Real.exp (-(1 / 2 : ℝ)))⁻¹ := by
    rw [Real.exp_neg, inv_inv]
  rw [h2]
  have h3 := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) h1
  norm_num at h3
  exact h3

lemma bernoulli_hoeffding_mgf {μ t : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (ht : 0 ≤ t) :
    t * μ + Real.log (1 - μ + μ * Real.exp (-t)) ≤ t ^ 2 / 8 := by
  let D : ℝ → ℝ := fun u => 1 - μ + μ * Real.exp (-u)
  have hD_pos : ∀ u : ℝ, 0 < D u := fun u => by
    have : 0 < 1 - μ := by linarith
    have : 0 < μ * Real.exp (-u) := mul_pos hμ0 (Real.exp_pos _)
    dsimp only [D]; linarith
  let q : ℝ → ℝ := fun u => (μ * Real.exp (-u)) / D u
  have hq_deriv : ∀ u : ℝ, HasDerivAt q (-(q u * (1 - q u))) u := fun u => by
    have hnum : HasDerivAt (fun x => μ * Real.exp (-x)) (-(μ * Real.exp (-u))) u := by
      have h1 : HasDerivAt (fun x : ℝ => -x) (-1) u := (hasDerivAt_id u).neg
      have h2 := h1.exp
      convert h2.const_mul μ using 1
      ring
    have hden : HasDerivAt D (-(μ * Real.exp (-u))) u := hnum.const_add (1 - μ)
    have hdiv := hnum.div hden (hD_pos u).ne'
    convert hdiv using 1
    have hDne : D u ≠ 0 := (hD_pos u).ne'
    dsimp only [q]
    field_simp [hDne]
    ring
  let g : ℝ → ℝ := fun u => u / 4 - μ + q u
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (1 / 4 - q u * (1 - q u)) u := fun u => by
    have h1 : HasDerivAt (fun x : ℝ => x / 4) (1 / 4) u := by
      simpa using (hasDerivAt_id u).div_const (4 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => x / 4 - μ) (1 / 4) u := h1.sub_const μ
    simpa [sub_eq_add_neg] using h2.add (hq_deriv u)
  have hg_mono : Monotone g := by
    apply monotone_of_deriv_nonneg
    · exact fun u => (hg_deriv u).differentiableAt
    · intro u
      rw [(hg_deriv u).deriv]
      nlinarith [sq_nonneg (q u - 1 / 2)]
  have hg_zero : g 0 = 0 := by
    dsimp only [g, q, D]
    simp only [neg_zero, Real.exp_zero, mul_one, zero_div, zero_sub]
    have h1 : 1 - μ + μ = 1 := by ring
    rw [h1, div_one]
    ring
  have hg_nonneg : ∀ u : ℝ, 0 ≤ u → 0 ≤ g u := fun u hu => by
    rw [← hg_zero]
    exact hg_mono hu
  let f : ℝ → ℝ := fun u => u ^ 2 / 8 - u * μ - Real.log (D u)
  have hf_deriv : ∀ u : ℝ, HasDerivAt f (g u) u := fun u => by
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 8) (u / 4) u := by
      have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by
        simpa using hasDerivAt_pow 2 u
      convert hp.div_const 8 using 1
      ring
    have h2 : HasDerivAt (fun x : ℝ => x * μ) μ u := by
      simpa using (hasDerivAt_id u).mul_const μ
    have hnum : HasDerivAt (fun x => μ * Real.exp (-x)) (-(μ * Real.exp (-u))) u := by
      have ha : HasDerivAt (fun x : ℝ => -x) (-1) u := (hasDerivAt_id u).neg
      convert ha.exp.const_mul μ using 1
      ring
    have hD_d : HasDerivAt D (-(μ * Real.exp (-u))) u := hnum.const_add (1 - μ)
    have hlog : HasDerivAt (fun x => Real.log (D x)) (-(μ * Real.exp (-u)) / D u) u :=
      hD_d.log (hD_pos u).ne'
    convert (h1.sub h2).sub hlog using 1
    dsimp only [g, q]
    ring
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun u _ => (hf_deriv u).continuousAt.continuousWithinAt
    · exact fun u _ => (hf_deriv u).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [(hf_deriv u).deriv]
      exact hg_nonneg u (interior_subset hu)
  have hf_zero : f 0 = 0 := by
    dsimp only [f, D]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_mul,
      sub_zero, neg_zero, Real.exp_zero, mul_one]
    have h1 : 1 - μ + μ = 1 := by ring
    rw [h1, Real.log_one, sub_zero]
  have hf_nonneg : 0 ≤ f t := by
    rw [← hf_zero]
    exact hf_mono (Set.left_mem_Ici) ht ht
  dsimp only [f, D] at hf_nonneg
  linarith

lemma weighted_cauchy_schwarz {ι : Type*} (s : Finset ι) (w f g : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * f i * g i) ^ 2 ≤
      (∑ i ∈ s, w i * f i ^ 2) * (∑ i ∈ s, w i * g i ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun i => Real.sqrt (w i) * f i) (fun i => Real.sqrt (w i) * g i)
  have h1 : ∑ i ∈ s, (Real.sqrt (w i) * f i) * (Real.sqrt (w i) * g i) =
      ∑ i ∈ s, w i * f i * g i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hsq : Real.sqrt (w i) * Real.sqrt (w i) = w i := Real.mul_self_sqrt (hw i hi)
    calc (Real.sqrt (w i) * f i) * (Real.sqrt (w i) * g i)
        = (Real.sqrt (w i) * Real.sqrt (w i)) * f i * g i := by ring
      _ = w i * f i * g i := by rw [hsq]
  have h2 : ∑ i ∈ s, (Real.sqrt (w i) * f i) ^ 2 = ∑ i ∈ s, w i * f i ^ 2 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  have h3 : ∑ i ∈ s, (Real.sqrt (w i) * g i) ^ 2 = ∑ i ∈ s, w i * g i ^ 2 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rw [h1, h2, h3] at h
  exact h

lemma weighted_minkowski {ι : Type*} (s : Finset ι) (w f g : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    Real.sqrt (∑ i ∈ s, w i * (f i + g i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, w i * f i ^ 2) + Real.sqrt (∑ i ∈ s, w i * g i ^ 2) := by
  have hF : 0 ≤ ∑ i ∈ s, w i * f i ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hG : 0 ≤ ∑ i ∈ s, w i * g i ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hCS := weighted_cauchy_schwarz s w f g hw
  have hcross : ∑ i ∈ s, w i * f i * g i ≤
      Real.sqrt (∑ i ∈ s, w i * f i ^ 2) * Real.sqrt (∑ i ∈ s, w i * g i ^ 2) := by
    rw [← Real.sqrt_mul hF]
    exact Real.le_sqrt_of_sq_le hCS
  have hexpand : ∑ i ∈ s, w i * (f i + g i) ^ 2 =
      (∑ i ∈ s, w i * f i ^ 2) + 2 * (∑ i ∈ s, w i * f i * g i) +
      (∑ i ∈ s, w i * g i ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [Real.sqrt_le_iff]
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  rw [hexpand]
  have hsq : (Real.sqrt (∑ i ∈ s, w i * f i ^ 2) + Real.sqrt (∑ i ∈ s, w i * g i ^ 2)) ^ 2 =
      (∑ i ∈ s, w i * f i ^ 2) +
      2 * (Real.sqrt (∑ i ∈ s, w i * f i ^ 2) * Real.sqrt (∑ i ∈ s, w i * g i ^ 2)) +
      (∑ i ∈ s, w i * g i ^ 2) := by
    have hsF := Real.sq_sqrt hF
    have hsG := Real.sq_sqrt hG
    nlinarith
  rw [hsq]
  linarith

lemma fin_telescope {B : ℕ} (f : Fin (B + 1) → ℝ) :
    ∑ t : Fin B, (f t.succ - f t.castSucc) = f (Fin.last B) - f 0 := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Fin.sum_univ_castSucc]
    have h := ih (fun i => f i.castSucc)
    simp only [Fin.castSucc_zero, Fin.castSucc_succ] at h ⊢
    rw [h]
    have hlast : (Fin.last B).castSucc = (Fin.last B).castSucc := rfl
    have hsucc : (Fin.last B).succ = Fin.last (B + 1) := rfl
    rw [hsucc]
    ring

lemma fin_telescope_vec {d B : ℕ} (f : Fin (B + 1) → EuclideanSpace ℝ (Fin d)) :
    ∑ t : Fin B, (f t.succ - f t.castSucc) = f (Fin.last B) - f 0 := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Fin.sum_univ_castSucc]
    have h := ih (fun i => f i.castSucc)
    simp only [Fin.castSucc_zero, Fin.castSucc_succ] at h ⊢
    rw [h]
    have hsucc : (Fin.last B).succ = Fin.last (B + 1) := rfl
    rw [hsucc]
    abel

lemma sqrt_add_two_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  rw [Real.sqrt_le_iff]
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  have hx' := Real.sq_sqrt hx
  have hy' := Real.sq_sqrt hy
  nlinarith [Real.sqrt_nonneg x, Real.sqrt_nonneg y]

lemma sqrt_add_three_le {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    Real.sqrt (x + y + z) ≤ Real.sqrt x + Real.sqrt y + Real.sqrt z := by
  have h1 := sqrt_add_two_le (add_nonneg hx hy) hz
  have h2 := sqrt_add_two_le hx hy
  linarith

lemma rpow_neg_half_eq_inv_sqrt {x : ℝ} (hx : 0 < x) :
    x ^ (-(1 : ℝ) / 2) = (Real.sqrt x)⁻¹ := by
  rw [neg_div, Real.rpow_neg hx.le, Real.sqrt_eq_rpow]

lemma rpow_neg_half_le_neg_quarter {x : ℝ} (hx : 1 ≤ x) :
    x ^ (-(1 : ℝ) / 2) ≤ x ^ (-(1 : ℝ) / 4) :=
  Real.rpow_le_rpow_of_exponent_le hx (by norm_num)

lemma unroll_scalar_recursion (V ρ u : ℕ → ℝ) (k : ℕ)
    (hρ : ∀ m < k, 0 ≤ ρ m)
    (hstep : ∀ m < k, V (m + 1) ≤ ρ m * V m + u m) :
    V k ≤ (∏ j ∈ Finset.range k, ρ j) * V 0 +
      ∑ m ∈ Finset.range k, (∏ j ∈ Finset.Ico (m + 1) k, ρ j) * u m := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_ih := ih (fun m hm => hρ m (Nat.lt_succ_of_lt hm))
      (fun m hm => hstep m (Nat.lt_succ_of_lt hm))
    have h1 := hstep k (Nat.lt_succ_self k)
    have hρk : 0 ≤ ρ k := hρ k (Nat.lt_succ_self k)
    have h2 : ρ k * V k + u k ≤
        ρ k * ((∏ j ∈ Finset.range k, ρ j) * V 0 +
          ∑ m ∈ Finset.range k, (∏ j ∈ Finset.Ico (m + 1) k, ρ j) * u m) + u k := by
      gcongr
    have h3 : ρ k * ((∏ j ∈ Finset.range k, ρ j) * V 0 +
          ∑ m ∈ Finset.range k, (∏ j ∈ Finset.Ico (m + 1) k, ρ j) * u m) + u k =
        (∏ j ∈ Finset.range (k + 1), ρ j) * V 0 +
          ∑ m ∈ Finset.range (k + 1), (∏ j ∈ Finset.Ico (m + 1) (k + 1), ρ j) * u m := by
      rw [Finset.prod_range_succ, Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty,
        one_mul, mul_add, Finset.mul_sum]
      have hsum : ∑ m ∈ Finset.range k, ρ k * ((∏ j ∈ Finset.Ico (m + 1) k, ρ j) * u m) =
          ∑ m ∈ Finset.range k, (∏ j ∈ Finset.Ico (m + 1) (k + 1), ρ j) * u m := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hle : m + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp hm)
        rw [Finset.prod_Ico_succ_top hle]
        ring
      rw [hsum]
      ring
    linarith

-- Section 2: Model, primitivity from irreducible + aperiodic, positive definiteness, and Lemma 1.

lemma int_eq_toNat_sub (z : ℤ) : z = (z.toNat : ℤ) - ((-z).toNat : ℤ) := by
  omega

lemma schur_semigroup (S : Set ℕ)
    (hpos : ∀ n ∈ S, 0 < n)
    (hadd : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S)
    (hgcd : ∀ g : ℕ, (∀ n ∈ S, g ∣ n) → g = 1) :
    ∃ T₀ : ℕ, ∀ n, T₀ ≤ n → n ∈ S := by
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have h2 : (2 : ℕ) = 1 := hgcd 2 (fun n hn => by rw [h] at hn; exact hn.elim)
    omega
  let S₀ : Set ℕ := {n | n = 0 ∨ n ∈ S}
  have h0 : 0 ∈ S₀ := Or.inl rfl
  have hS₀_add : ∀ a ∈ S₀, ∀ b ∈ S₀, a + b ∈ S₀ := by
    rintro a (rfl | ha) b (rfl | hb)
    · exact Or.inl rfl
    · simpa using Or.inr hb
    · simpa using Or.inr ha
    · exact Or.inr (hadd a ha b hb)
  have hS_add_S₀ : ∀ a ∈ S, ∀ b ∈ S₀, a + b ∈ S := by
    rintro a ha b (rfl | hb)
    · simpa using ha
    · exact hadd a ha b hb
  have hS₀_mul : ∀ k : ℕ, ∀ a ∈ S₀, k * a ∈ S₀ := by
    intro k a ha
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      rw [Nat.succ_mul]
      exact hS₀_add _ ih _ ha
  have hS_mul_pos : ∀ k : ℕ, 0 < k → ∀ a ∈ S, k * a ∈ S := by
    intro k hk a ha
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [Nat.succ_mul]
    have hma : m * a ∈ S₀ := hS₀_mul m a (Or.inr ha)
    rw [Nat.add_comm]
    exact hS_add_S₀ a ha (m * a) hma
  have hbezout : ∀ F : Finset ℕ, (∀ x ∈ F, x ∈ S₀) →
      ∃ A ∈ S₀, ∃ B ∈ S₀, ((F.gcd (fun n : ℕ => n) : ℕ) : ℤ) = (A : ℤ) - (B : ℤ) := by
    intro F
    classical
    refine Finset.induction_on F ?_ ?_
    · intro _
      exact ⟨0, h0, 0, h0, by simp⟩
    · intro a s _ ih hs
      obtain ⟨A, hA, B, hB, hAB⟩ := ih (fun x hx => hs x (Finset.mem_insert_of_mem hx))
      have ha : a ∈ S₀ := hs a (Finset.mem_insert_self a s)
      set g : ℕ := s.gcd (fun n : ℕ => n)
      have hgcd_ins : (insert a s).gcd (fun n : ℕ => n) = Nat.gcd a g := by
        rw [Finset.gcd_insert]
        rfl
      rw [hgcd_ins, Nat.gcd_eq_gcd_ab a g, hAB]
      let u₁ := (Nat.gcdA a g).toNat
      let v₁ := (-(Nat.gcdA a g)).toNat
      let u₂ := (Nat.gcdB a g).toNat
      let v₂ := (-(Nat.gcdB a g)).toNat
      have h1 : Nat.gcdA a g = (u₁ : ℤ) - (v₁ : ℤ) := int_eq_toNat_sub _
      have h2 : Nat.gcdB a g = (u₂ : ℤ) - (v₂ : ℤ) := int_eq_toNat_sub _
      refine ⟨u₁ * a + u₂ * A + v₂ * B, ?_, v₁ * a + v₂ * A + u₂ * B, ?_, ?_⟩
      · exact hS₀_add _ (hS₀_add _ (hS₀_mul u₁ a ha) _ (hS₀_mul u₂ A hA)) _ (hS₀_mul v₂ B hB)
      · exact hS₀_add _ (hS₀_add _ (hS₀_mul v₁ a ha) _ (hS₀_mul v₂ A hA)) _ (hS₀_mul u₂ B hB)
      · rw [h1, h2]
        push_cast
        ring
  have hex_finset : ∀ g : ℕ, 0 < g →
      (∃ F : Finset ℕ, (∀ x ∈ F, x ∈ S) ∧ F.gcd (fun n : ℕ => n) = g) →
      ∃ F : Finset ℕ, (∀ x ∈ F, x ∈ S) ∧ F.gcd (fun n : ℕ => n) = 1 := by
    intro g
    refine Nat.strong_induction_on g ?_
    intro g ih hg ⟨F, hFS, hFg⟩
    by_cases hg1 : g = 1
    · exact ⟨F, hFS, hg1 ▸ hFg⟩
    · have hnot : ¬ (∀ n ∈ S, g ∣ n) := fun hall => hg1 (hgcd g hall)
      push_neg at hnot
      obtain ⟨b, hbS, hndiv⟩ := hnot
      classical
      let F' := insert b F
      have hF'S : ∀ x ∈ F', x ∈ S := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxF
        · exact hbS
        · exact hFS x hxF
      have hF'g : F'.gcd (fun n : ℕ => n) = Nat.gcd b g := by
        rw [show F' = insert b F from rfl, Finset.gcd_insert, hFg]
        rfl
      set g' := Nat.gcd b g
      have hg'_pos : 0 < g' := Nat.gcd_pos_of_pos_right b hg
      have hg'_dvd_g : g' ∣ g := Nat.gcd_dvd_right b g
      have hg'_dvd_b : g' ∣ b := Nat.gcd_dvd_left b g
      have hg'_ne_g : g' ≠ g := fun heq => hndiv (heq ▸ hg'_dvd_b)
      have hg'_lt : g' < g := lt_of_le_of_ne (Nat.le_of_dvd hg hg'_dvd_g) hg'_ne_g
      exact ih g' hg'_lt hg'_pos ⟨F', hF'S, hF'g⟩
  obtain ⟨a₀, ha₀⟩ := hS_ne
  obtain ⟨F, hFS, hFg1⟩ := hex_finset a₀ (hpos a₀ ha₀)
    ⟨{a₀}, fun x hx => by simpa [Finset.mem_singleton.mp hx] using ha₀, by simp⟩
  obtain ⟨A, hA, B, hB, hAB⟩ := hbezout F (fun x hx => Or.inr (hFS x hx))
  rw [hFg1] at hAB
  have hA_eq : A = B + 1 := by omega
  have hAS : A ∈ S := by
    rcases hA with hA0 | hAS
    · omega
    · exact hAS
  by_cases hB0 : B = 0
  · refine ⟨1, fun n hn => ?_⟩
    have h1S : 1 ∈ S := by
      rw [hA_eq, hB0, zero_add] at hAS
      exact hAS
    simpa using hS_mul_pos n (by omega) 1 h1S
  · have hBS : B ∈ S := by
      rcases hB with hB0' | hBS
      · exact (hB0 hB0').elim
      · exact hBS
    have hB_pos : 0 < B := Nat.pos_of_ne_zero hB0
    refine ⟨B * B, fun n hn => ?_⟩
    let q := n / B
    let r := n % B
    have hr_lt : r < B := Nat.mod_lt n hB_pos
    have hq_ge : B ≤ q := by
      exact (Nat.le_div_iff_mul_le hB_pos).mpr hn
    have hqr_pos : 0 < q - r := by omega
    have hdecomp : n = (q - r) * B + r * (B + 1) := by
      have hdiv : B * q + r = n := Nat.div_add_mod n B
      have h1 : (q - r) * B + r * (B + 1) = B * q + r := by
        have hle : r ≤ q := by omega
        zify [hle]
        ring
      rw [h1, hdiv]
    rw [hdecomp]
    exact hS_add_S₀ ((q - r) * B) (hS_mul_pos (q - r) hqr_pos B hBS)
      (r * (B + 1)) (hS₀_mul r (B + 1) (Or.inr (hA_eq ▸ hAS)))

structure TDReplayModel (N d : ℕ) where
  hN : 0 < N
  P : Matrix (Fin N) (Fin N) ℝ
  hP_nonneg : ∀ x y, 0 ≤ P x y
  hP_rowSum : ∀ x, ∑ y, P x y = 1
  hP_irred : ∀ x y, ∃ t : ℕ, 0 < (P ^ t) x y
  hP_aperiodic : ∀ x : Fin N, ∀ p : ℕ,
    (∀ t : ℕ, 0 < t → 0 < (P ^ t) x x → p ∣ t) → p = 1
  π : Fin N → ℝ
  hπ_nonneg : ∀ s, 0 ≤ π s
  hπ_sum : ∑ s, π s = 1
  hπ_stat : ∀ s', ∑ s, π s * P s s' = π s'
  R : Fin N → Fin N → ℝ
  γ : ℝ
  hγ_pos : 0 < γ
  hγ_lt : γ < 1
  φ : Fin N → EuclideanSpace ℝ (Fin d)
  hφ_norm : ∀ s, ‖φ s‖ ≤ 1
  hSigma : ∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 →
    0 < ∑ s, π s * (@inner ℝ _ _ v (φ s)) ^ 2

namespace TDReplayModel

variable {N d : ℕ} (M : TDReplayModel N d)

def nonempty_state (M : TDReplayModel N d) : Nonempty (Fin N) := ⟨⟨0, M.hN⟩⟩

lemma P_pow_nonneg (t : ℕ) (x y : Fin N) : 0 ≤ (M.P ^ t) x y := by
  induction t generalizing x y with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (ih x z) (M.hP_nonneg z y)

lemma P_pow_rowSum (t : ℕ) (x : Fin N) : ∑ y, (M.P ^ t) x y = 1 := by
  induction t generalizing x with
  | zero =>
    simp [Matrix.one_apply]
  | succ t ih =>
    rw [pow_succ]
    simp_rw [Matrix.mul_apply]
    rw [Finset.sum_comm]
    calc ∑ z, ∑ y, (M.P ^ t) x z * M.P z y
        = ∑ z, (M.P ^ t) x z * ∑ y, M.P z y := by
          refine Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ z, (M.P ^ t) x z := by simp [M.hP_rowSum]
      _ = 1 := ih x

lemma π_stat_pow (t : ℕ) (s' : Fin N) : ∑ s, M.π s * (M.P ^ t) s s' = M.π s' := by
  induction t generalizing s' with
  | zero =>
    simp [Matrix.one_apply]
  | succ t ih =>
    rw [pow_succ]
    simp_rw [Matrix.mul_apply]
    calc ∑ s, M.π s * ∑ z, (M.P ^ t) s z * M.P z s'
        = ∑ s, ∑ z, (M.π s * (M.P ^ t) s z) * M.P z s' := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => by ring
      _ = ∑ z, (∑ s, M.π s * (M.P ^ t) s z) * M.P z s' := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ z, M.π z * M.P z s' := by
          refine Finset.sum_congr rfl fun z _ => by rw [ih z]
      _ = M.π s' := M.hπ_stat s'

lemma P_pow_add_ge (a b : ℕ) (x y z : Fin N) :
    (M.P ^ a) x y * (M.P ^ b) y z ≤ (M.P ^ (a + b)) x z := by
  rw [pow_add, Matrix.mul_apply]
  exact Finset.single_le_sum (f := fun w => (M.P ^ a) x w * (M.P ^ b) w z)
    (fun w _ => mul_nonneg (M.P_pow_nonneg a x w) (M.P_pow_nonneg b w z))
    (Finset.mem_univ y)

theorem primitive : ∃ r : ℕ, 0 < r ∧ ∀ x y : Fin N, 0 < (M.P ^ r) x y := by
  let x₀ : Fin N := ⟨0, M.hN⟩
  let S : Set ℕ := {t | 0 < t ∧ 0 < (M.P ^ t) x₀ x₀}
  have hS_pos : ∀ t ∈ S, 0 < t := fun _ ht => ht.1
  have hS_add : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S := by
    intro a ha b hb
    refine ⟨Nat.add_pos_left ha.1 b, ?_⟩
    exact lt_of_lt_of_le (mul_pos ha.2 hb.2) (M.P_pow_add_ge a b x₀ x₀ x₀)
  have hS_gcd : ∀ g : ℕ, (∀ t ∈ S, g ∣ t) → g = 1 := fun g hg =>
    M.hP_aperiodic x₀ g (fun t ht hpos => hg t ⟨ht, hpos⟩)
  obtain ⟨T₀, hT₀⟩ := schur_semigroup S hS_pos hS_add hS_gcd
  choose a ha using fun x : Fin N => M.hP_irred x x₀
  choose b hb using fun y : Fin N => M.hP_irred x₀ y
  let A := Finset.univ.sup a
  let B := Finset.univ.sup b
  let r := A + T₀ + B + 1
  refine ⟨r, by omega, fun x y => ?_⟩
  have hax : a x ≤ A := Finset.le_sup (f := a) (Finset.mem_univ x)
  have hby : b y ≤ B := Finset.le_sup (f := b) (Finset.mem_univ y)
  let mid := r - a x - b y
  have hmid_ge : T₀ ≤ mid := by omega
  have hmid_mem : mid ∈ S := hT₀ mid hmid_ge
  have hr_eq : r = a x + mid + b y := by omega
  rw [hr_eq]
  have h1 : 0 < (M.P ^ (a x + mid)) x x₀ :=
    lt_of_lt_of_le (mul_pos (ha x) hmid_mem.2) (M.P_pow_add_ge (a x) mid x x₀ x₀)
  exact lt_of_lt_of_le (mul_pos h1 (hb y)) (M.P_pow_add_ge (a x + mid) (b y) x x₀ y)

lemma π_pos (s : Fin N) : 0 < M.π s := by
  obtain ⟨r, _, hr⟩ := M.primitive
  have hex : ∃ x : Fin N, 0 < M.π x := by
    by_contra hall
    push_neg at hall
    have hzero : ∑ x : Fin N, M.π x = 0 :=
      Finset.sum_eq_zero fun x _ => le_antisymm (hall x) (M.hπ_nonneg x)
    linarith [M.hπ_sum]
  obtain ⟨x, hx⟩ := hex
  rw [← M.π_stat_pow r s]
  have hle : M.π x * (M.P ^ r) x s ≤ ∑ z, M.π z * (M.P ^ r) z s :=
    Finset.single_le_sum (f := fun z => M.π z * (M.P ^ r) z s)
      (fun z _ => mul_nonneg (M.hπ_nonneg z) (M.P_pow_nonneg r z s))
      (Finset.mem_univ x)
  exact lt_of_lt_of_le (mul_pos hx (hr x s)) hle

lemma π_le_one (s : Fin N) : M.π s ≤ 1 := by
  rw [← M.hπ_sum]
  exact Finset.single_le_sum (fun x _ => M.hπ_nonneg x) (Finset.mem_univ s)

def πMin : ℝ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr M.nonempty_state) M.π

lemma πMin_pos : 0 < M.πMin := by
  rw [πMin, Finset.lt_inf'_iff]
  intro s _
  exact M.π_pos s

lemma πMin_le (s : Fin N) : M.πMin ≤ M.π s :=
  Finset.inf'_le M.π (Finset.mem_univ s)

lemma πMin_le_one : M.πMin ≤ 1 :=
  (M.πMin_le ⟨0, M.hN⟩).trans (M.π_le_one ⟨0, M.hN⟩)

lemma exists_lambdaMin :
    ∃ lam0 : ℝ, 0 < lam0 ∧
      ∀ v : EuclideanSpace ℝ (Fin d),
        lam0 * ‖v‖ ^ 2 ≤ ∑ s, M.π s * (@inner ℝ _ _ v (M.φ s)) ^ 2 := by
  by_cases hd : d = 0
  · subst hd
    refine ⟨1, by norm_num, fun v => ?_⟩
    have hv : v = 0 := Subsingleton.elim v 0
    subst hv
    simp
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    let f : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun v => ∑ s : Fin N, M.π s * (@inner ℝ _ _ v (M.φ s)) ^ 2
    have hf_cont : Continuous f := by
      refine continuous_finset_sum _ fun s _ => ?_
      exact continuous_const.mul ((continuous_id.inner continuous_const).pow 2)
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd_pos⟩ (1 : ℝ)
    have he₀_mem : e₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      simp [e₀]
    have hcomp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      isCompact_sphere 0 1
    obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := hcomp.exists_isMinOn ⟨e₀, he₀_mem⟩ hf_cont.continuousOn
    have hv₀_norm : ‖v₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv₀_mem
    have hv₀_ne : v₀ ≠ 0 := by
      intro h
      rw [h, norm_zero] at hv₀_norm
      norm_num at hv₀_norm
    refine ⟨f v₀, M.hSigma v₀ hv₀_ne, fun v => ?_⟩
    by_cases hv : v = 0
    · subst hv
      simp [f]
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u : EuclideanSpace ℝ (Fin d) := (‖v‖⁻¹) • v
      have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ hvn.ne']
      have hle : f v₀ ≤ f u := hv₀_min hu_mem
      have hfu : f u = (‖v‖ ^ 2)⁻¹ * f v := by
        dsimp only [f, u]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [inner_smul_left]
        simp only [conj_trivial]
        ring
      rw [hfu] at hle
      have hsq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hvn
      have hmul := mul_le_mul_of_nonneg_left hle hsq_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hsq_pos.ne', one_mul] at hmul
      linarith

def lambdaMin : ℝ := Classical.choose M.exists_lambdaMin

lemma lambdaMin_pos : 0 < M.lambdaMin := (Classical.choose_spec M.exists_lambdaMin).1

lemma lambdaMin_le (v : EuclideanSpace ℝ (Fin d)) :
    M.lambdaMin * ‖v‖ ^ 2 ≤ ∑ s, M.π s * (@inner ℝ _ _ v (M.φ s)) ^ 2 :=
  (Classical.choose_spec M.exists_lambdaMin).2 v

def A_op (z : Fin N × Fin N) (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (M.γ * @inner ℝ _ _ (M.φ z.2) v - @inner ℝ _ _ (M.φ z.1) v) • M.φ z.1

def barA : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun v := ∑ s : Fin N, ∑ s' : Fin N, (M.π s * M.P s s') • M.A_op (s, s') v
  map_add' u v := by
    simp only [A_op, inner_add_right, mul_add, add_sub_add_comm, add_smul, smul_add,
      Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [A_op, inner_smul_right, RingHom.id_apply, smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
    congr 1
    ring

def barb : EuclideanSpace ℝ (Fin d) :=
  ∑ s : Fin N, ∑ s' : Fin N, (M.π s * M.P s s' * M.R s s') • M.φ s

def RMax : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨(⟨0, M.hN⟩, ⟨0, M.hN⟩)⟩)
    (fun p : Fin N × Fin N => |M.R p.1 p.2|)

lemma RMax_nonneg : 0 ≤ M.RMax :=
  le_trans (abs_nonneg _)
    (Finset.le_sup' (f := fun p : Fin N × Fin N => |M.R p.1 p.2|)
      (Finset.mem_univ (⟨0, M.hN⟩, ⟨0, M.hN⟩)))

lemma abs_R_le (s s' : Fin N) : |M.R s s'| ≤ M.RMax :=
  Finset.le_sup' (f := fun p : Fin N × Fin N => |M.R p.1 p.2|) (Finset.mem_univ (s, s'))

lemma norm_barb_le : ‖M.barb‖ ≤ M.RMax := by
  calc ‖M.barb‖
      ≤ ∑ s : Fin N, ‖∑ s' : Fin N, (M.π s * M.P s s' * M.R s s') • M.φ s‖ := norm_sum_le _ _
    _ ≤ ∑ s : Fin N, ∑ s' : Fin N, ‖(M.π s * M.P s s' * M.R s s') • M.φ s‖ :=
        Finset.sum_le_sum fun s _ => norm_sum_le _ _
    _ ≤ ∑ s : Fin N, ∑ s' : Fin N, M.π s * M.P s s' * M.RMax := by
        refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun s' _ => ?_
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (M.hπ_nonneg s), abs_of_nonneg (M.hP_nonneg s s')]
        have h1 : M.π s * M.P s s' * |M.R s s'| ≤ M.π s * M.P s s' * M.RMax :=
          mul_le_mul_of_nonneg_left (M.abs_R_le s s') (mul_nonneg (M.hπ_nonneg s) (M.hP_nonneg s s'))
        have h2 : M.π s * M.P s s' * |M.R s s'| * ‖M.φ s‖ ≤ M.π s * M.P s s' * |M.R s s'| * 1 :=
          mul_le_mul_of_nonneg_left (M.hφ_norm s)
            (mul_nonneg (mul_nonneg (M.hπ_nonneg s) (M.hP_nonneg s s')) (abs_nonneg _))
        linarith
    _ = M.RMax := by
        have : ∑ s : Fin N, ∑ s' : Fin N, M.π s * M.P s s' * M.RMax =
            (∑ s : Fin N, M.π s * (∑ s' : Fin N, M.P s s')) * M.RMax := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [this]
        simp [M.hP_rowSum, M.hπ_sum]

lemma barA_coercive (v : EuclideanSpace ℝ (Fin d)) :
    @inner ℝ _ _ v (M.barA v) ≤ -(1 - M.γ) * M.lambdaMin * ‖v‖ ^ 2 := by
  let SSigma : ℝ := ∑ s : Fin N, M.π s * (@inner ℝ _ _ v (M.φ s)) ^ 2
  have hinner : @inner ℝ _ _ v (M.barA v) =
      ∑ s : Fin N, ∑ s' : Fin N,
        M.π s * M.P s s' *
          (M.γ * (@inner ℝ _ _ v (M.φ s) * @inner ℝ _ _ v (M.φ s')) -
            (@inner ℝ _ _ v (M.φ s)) ^ 2) := by
    simp only [barA, LinearMap.coe_mk, AddHom.coe_mk, A_op, inner_sum, inner_smul_right]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
    rw [real_inner_comm (M.φ s') v, real_inner_comm (M.φ s) v]
    ring
  have hstep1 : @inner ℝ _ _ v (M.barA v) ≤
      ∑ s : Fin N, ∑ s' : Fin N,
        M.π s * M.P s s' *
          ((M.γ / 2) * ((@inner ℝ _ _ v (M.φ s)) ^ 2 + (@inner ℝ _ _ v (M.φ s')) ^ 2) -
            (@inner ℝ _ _ v (M.φ s)) ^ 2) := by
    rw [hinner]
    refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun s' _ => ?_
    have hw : 0 ≤ M.π s * M.P s s' := mul_nonneg (M.hπ_nonneg s) (M.hP_nonneg s s')
    have hγ := M.hγ_pos
    have ham : @inner ℝ _ _ v (M.φ s) * @inner ℝ _ _ v (M.φ s') ≤
        ((@inner ℝ _ _ v (M.φ s)) ^ 2 + (@inner ℝ _ _ v (M.φ s')) ^ 2) / 2 := by
      nlinarith [sq_nonneg (@inner ℝ _ _ v (M.φ s) - @inner ℝ _ _ v (M.φ s'))]
    have hlin : M.γ * (@inner ℝ _ _ v (M.φ s) * @inner ℝ _ _ v (M.φ s')) -
          (@inner ℝ _ _ v (M.φ s)) ^ 2 ≤
        (M.γ / 2) * ((@inner ℝ _ _ v (M.φ s)) ^ 2 + (@inner ℝ _ _ v (M.φ s')) ^ 2) -
          (@inner ℝ _ _ v (M.φ s)) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left hlin hw
  have hsum1 : ∑ s : Fin N, ∑ s' : Fin N, M.π s * M.P s s' * (@inner ℝ _ _ v (M.φ s)) ^ 2 = SSigma := by
    dsimp only [SSigma]
    refine Finset.sum_congr rfl fun s _ => ?_
    calc ∑ s' : Fin N, M.π s * M.P s s' * (@inner ℝ _ _ v (M.φ s)) ^ 2
        = M.π s * (∑ s' : Fin N, M.P s s') * (@inner ℝ _ _ v (M.φ s)) ^ 2 := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ = M.π s * (@inner ℝ _ _ v (M.φ s)) ^ 2 := by rw [M.hP_rowSum s, mul_one]
  have hsum2 : ∑ s : Fin N, ∑ s' : Fin N, M.π s * M.P s s' * (@inner ℝ _ _ v (M.φ s')) ^ 2 = SSigma := by
    rw [Finset.sum_comm]
    dsimp only [SSigma]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [← Finset.sum_mul, M.hπ_stat s']
  have hrhs : ∑ s : Fin N, ∑ s' : Fin N,
      M.π s * M.P s s' *
        ((M.γ / 2) * ((@inner ℝ _ _ v (M.φ s)) ^ 2 + (@inner ℝ _ _ v (M.φ s')) ^ 2) -
          (@inner ℝ _ _ v (M.φ s)) ^ 2) = -(1 - M.γ) * SSigma := by
    have hsplit : ∀ s s' : Fin N,
        M.π s * M.P s s' *
          ((M.γ / 2) * ((@inner ℝ _ _ v (M.φ s)) ^ 2 + (@inner ℝ _ _ v (M.φ s')) ^ 2) -
            (@inner ℝ _ _ v (M.φ s)) ^ 2) =
        (M.γ / 2 - 1) * (M.π s * M.P s s' * (@inner ℝ _ _ v (M.φ s)) ^ 2) +
        (M.γ / 2) * (M.π s * M.P s s' * (@inner ℝ _ _ v (M.φ s')) ^ 2) := fun s s' => by ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum1, hsum2]
    ring
  rw [hrhs] at hstep1
  have hSSigma : M.lambdaMin * ‖v‖ ^ 2 ≤ SSigma := M.lambdaMin_le v
  have h1γ : 0 < 1 - M.γ := sub_pos.mpr M.hγ_lt
  nlinarith

theorem existsUnique_thetaStar :
    ∃! θ : EuclideanSpace ℝ (Fin d),
      ∑ s : Fin N, ∑ s' : Fin N,
        (M.π s * M.P s s' *
          (M.R s s' + M.γ * @inner ℝ _ _ (M.φ s') θ - @inner ℝ _ _ (M.φ s) θ)) • M.φ s = 0 := by
  have heq : ∀ θ : EuclideanSpace ℝ (Fin d),
      (∑ s : Fin N, ∑ s' : Fin N,
        (M.π s * M.P s s' *
          (M.R s s' + M.γ * @inner ℝ _ _ (M.φ s') θ - @inner ℝ _ _ (M.φ s) θ)) • M.φ s) =
      M.barA θ + M.barb := by
    intro θ
    simp only [barA, barb, LinearMap.coe_mk, AddHom.coe_mk, A_op, smul_smul,
      ← Finset.sum_add_distrib, ← add_smul]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
    congr 1
    ring
  simp_rw [heq]
  have hinj : Function.Injective M.barA := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hc := M.barA_coercive v
    rw [hv, inner_zero_right] at hc
    have hpos : 0 < (1 - M.γ) * M.lambdaMin := mul_pos (sub_pos.mpr M.hγ_lt) M.lambdaMin_pos
    have hnorm0 : ‖v‖ ^ 2 ≤ 0 := by nlinarith
    have hnorm : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
    exact norm_eq_zero.mp hnorm
  have hsurj : Function.Surjective M.barA := LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨θ, hθ⟩ := hsurj (-M.barb)
  refine ⟨θ, by dsimp only; rw [hθ, neg_add_cancel], fun θ' hθ' => ?_⟩
  apply hinj
  have h1 : M.barA θ' = -M.barb := eq_neg_of_add_eq_zero_left hθ'
  rw [h1, hθ]

def thetaStar : EuclideanSpace ℝ (Fin d) := Classical.choose M.existsUnique_thetaStar

lemma thetaStar_eq :
    ∑ s : Fin N, ∑ s' : Fin N,
      (M.π s * M.P s s' *
        (M.R s s' + M.γ * @inner ℝ _ _ (M.φ s') M.thetaStar -
          @inner ℝ _ _ (M.φ s) M.thetaStar)) • M.φ s = 0 :=
  (Classical.choose_spec M.existsUnique_thetaStar).1

lemma thetaStar_unique (θ : EuclideanSpace ℝ (Fin d))
    (hθ : ∑ s : Fin N, ∑ s' : Fin N,
      (M.π s * M.P s s' *
        (M.R s s' + M.γ * @inner ℝ _ _ (M.φ s') θ - @inner ℝ _ _ (M.φ s) θ)) • M.φ s = 0) :
    θ = M.thetaStar :=
  (Classical.choose_spec M.existsUnique_thetaStar).2 θ hθ

lemma barA_thetaStar_add_barb : M.barA M.thetaStar + M.barb = 0 := by
  have h := M.thetaStar_eq
  convert h using 1
  simp only [barA, barb, LinearMap.coe_mk, AddHom.coe_mk, A_op, smul_smul,
    ← Finset.sum_add_distrib, ← add_smul]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
  congr 1
  ring

lemma thetaStar_norm_le : ‖M.thetaStar‖ ≤ M.RMax / ((1 - M.γ) * M.lambdaMin) := by
  have hc := M.barA_coercive M.thetaStar
  have hbar : M.barA M.thetaStar = -M.barb := eq_neg_of_add_eq_zero_left M.barA_thetaStar_add_barb
  rw [hbar, inner_neg_right] at hc
  have hcs : @inner ℝ _ _ M.thetaStar M.barb ≤ ‖M.thetaStar‖ * ‖M.barb‖ := real_inner_le_norm _ _
  have hb := M.norm_barb_le
  have h1 : (1 - M.γ) * M.lambdaMin * ‖M.thetaStar‖ ^ 2 ≤ ‖M.thetaStar‖ * M.RMax := by
    have h2 : ‖M.thetaStar‖ * ‖M.barb‖ ≤ ‖M.thetaStar‖ * M.RMax :=
      mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    linarith
  have hpos : 0 < (1 - M.γ) * M.lambdaMin := mul_pos (sub_pos.mpr M.hγ_lt) M.lambdaMin_pos
  by_cases h0 : ‖M.thetaStar‖ = 0
  · rw [h0]
    exact div_nonneg M.RMax_nonneg hpos.le
  · have hnp : 0 < ‖M.thetaStar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    rw [le_div_iff₀ hpos]
    nlinarith

def ξ_vec (z : Fin N × Fin N) : EuclideanSpace ℝ (Fin d) :=
  (M.R z.1 z.2 + M.γ * @inner ℝ _ _ (M.φ z.2) M.thetaStar -
    @inner ℝ _ _ (M.φ z.1) M.thetaStar) • M.φ z.1

lemma ξ_vec_eq_add (z : Fin N × Fin N) :
    M.ξ_vec z = M.A_op z M.thetaStar + M.R z.1 z.2 • M.φ z.1 := by
  simp only [ξ_vec, A_op, ← add_smul]
  congr 1
  ring

def M_ξ : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨(⟨0, M.hN⟩, ⟨0, M.hN⟩)⟩)
    (fun z : Fin N × Fin N => ‖M.ξ_vec z‖)

lemma M_ξ_nonneg : 0 ≤ M.M_ξ :=
  le_trans (norm_nonneg _)
    (Finset.le_sup' (f := fun z : Fin N × Fin N => ‖M.ξ_vec z‖)
      (Finset.mem_univ (⟨0, M.hN⟩, ⟨0, M.hN⟩)))

lemma norm_ξ_le (z : Fin N × Fin N) : ‖M.ξ_vec z‖ ≤ M.M_ξ :=
  Finset.le_sup' (f := fun z : Fin N × Fin N => ‖M.ξ_vec z‖) (Finset.mem_univ z)

lemma ξ_mean_zero :
    ∑ s : Fin N, ∑ s' : Fin N, (M.π s * M.P s s') • M.ξ_vec (s, s') = 0 := by
  have h := M.thetaStar_eq
  convert h using 1
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
  simp only [ξ_vec, smul_smul]

-- Section 3: Exact finite-horizon Markov path measure and FIFO replay TD algorithm.

def dirac (x : Fin N) : Fin N → ℝ := fun s => if s = x then 1 else 0

lemma dirac_nonneg (x s : Fin N) : 0 ≤ dirac x s := by
  dsimp only [dirac]; split_ifs <;> norm_num

lemma sum_dirac (x : Fin N) : ∑ s : Fin N, dirac x s = 1 := by
  simp [dirac]

def pathProb (μ : Fin N → ℝ) (T : ℕ) (ω : Fin (T + 1) → Fin N) : ℝ :=
  μ (ω 0) * ∏ t : Fin T, M.P (ω t.castSucc) (ω t.succ)

lemma pathProb_nonneg {μ : Fin N → ℝ} (hμ : ∀ s, 0 ≤ μ s) (T : ℕ)
    (ω : Fin (T + 1) → Fin N) : 0 ≤ M.pathProb μ T ω :=
  mul_nonneg (hμ (ω 0)) (Finset.prod_nonneg fun _ _ => M.hP_nonneg _ _)

def pathExp (μ : Fin N → ℝ) (T : ℕ) (f : (Fin (T + 1) → Fin N) → ℝ) : ℝ :=
  ∑ ω : Fin (T + 1) → Fin N, M.pathProb μ T ω * f ω

def consState (x : Fin N) {m : ℕ} (tail : Fin m → Fin N) : Fin (m + 1) → Fin N := fun i =>
  if h : i.val = 0 then x else tail ⟨i.val - 1, by omega⟩

def snocState {m : ℕ} (pref : Fin m → Fin N) (y : Fin N) : Fin (m + 1) → Fin N := fun i =>
  if h : i.val < m then pref ⟨i.val, h⟩ else y

lemma consState_zero (x : Fin N) {m : ℕ} (tail : Fin m → Fin N) :
    consState x tail 0 = x := by
  simp [consState]

lemma consState_succ (x : Fin N) {m : ℕ} (tail : Fin m → Fin N) (i : Fin m) :
    consState x tail i.succ = tail i := by
  simp [consState]

lemma tail_consState (x : Fin N) {m : ℕ} (tail : Fin m → Fin N) :
    Fin.tail (consState x tail) = tail := by
  funext i
  exact consState_succ x tail i

lemma snocState_castSucc {m : ℕ} (pref : Fin m → Fin N) (y : Fin N) (i : Fin m) :
    snocState pref y i.castSucc = pref i := by
  simp [snocState, i.isLt]

lemma snocState_last {m : ℕ} (pref : Fin m → Fin N) (y : Fin N) :
    snocState pref y (Fin.last m) = y := by
  simp [snocState]

lemma init_snocState {m : ℕ} (pref : Fin m → Fin N) (y : Fin N) :
    Fin.init (snocState pref y) = pref := by
  funext i
  exact snocState_castSucc pref y i

def consEquiv (T : ℕ) : Fin N × (Fin (T + 1) → Fin N) ≃ (Fin (T + 2) → Fin N) where
  toFun p := consState p.1 p.2
  invFun ω := (ω 0, Fin.tail ω)
  left_inv p := by
    rcases p with ⟨x, ω⟩
    apply Prod.ext
    · exact consState_zero x ω
    · exact tail_consState x ω
  right_inv ω := by
    funext i
    dsimp only
    by_cases h : i.val = 0
    · have hi : i = 0 := Fin.ext h
      rw [hi, consState_zero]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h
      have hi : i = (⟨k, by omega⟩ : Fin (T + 1)).succ := Fin.ext (by simp [hk])
      rw [hi, consState_succ]
      rfl

def concatPath (t₁ t₂ : ℕ) (ω₁ : Fin (t₁ + 1) → Fin N) (tail : Fin t₂ → Fin N) :
    Fin (t₁ + t₂ + 1) → Fin N := fun i =>
  if h : i.val ≤ t₁ then ω₁ ⟨i.val, Nat.lt_succ_of_le h⟩
  else tail ⟨i.val - (t₁ + 1), by omega⟩

def prefixPath (t₁ t₂ : ℕ) (ω : Fin (t₁ + t₂ + 1) → Fin N) : Fin (t₁ + 1) → Fin N :=
  fun i => ω ⟨i.val, by omega⟩

def suffixTail (t₁ t₂ : ℕ) (ω : Fin (t₁ + t₂ + 1) → Fin N) : Fin t₂ → Fin N :=
  fun j => ω ⟨t₁ + 1 + j.val, by omega⟩

def splitEquiv (t₁ t₂ : ℕ) :
    (Fin (t₁ + 1) → Fin N) × (Fin t₂ → Fin N) ≃ (Fin (t₁ + t₂ + 1) → Fin N) where
  toFun p := concatPath t₁ t₂ p.1 p.2
  invFun ω := (prefixPath t₁ t₂ ω, suffixTail t₁ t₂ ω)
  left_inv p := by
    rcases p with ⟨ω₁, tail⟩
    apply Prod.ext
    · funext i
      simp only [prefixPath, concatPath]
      have hi : i.val ≤ t₁ := Nat.le_of_lt_succ i.isLt
      simp [hi]
    · funext j
      simp only [suffixTail, concatPath]
      have hj : ¬ (t₁ + 1 + j.val ≤ t₁) := by omega
      simp only [hj, ↓reduceDIte]
      exact congrArg tail (Fin.ext (by dsimp; omega))
  right_inv ω := by
    funext i
    simp only [concatPath, prefixPath, suffixTail]
    split_ifs with h
    · rfl
    · exact congrArg ω (Fin.ext (by dsimp; omega))

def tailProb (x : Fin N) (t₂ : ℕ) (tail : Fin t₂ → Fin N) : ℝ :=
  ∏ j : Fin t₂, M.P (consState x tail j.castSucc) (consState x tail j.succ)

lemma tailProb_nonneg (x : Fin N) (t₂ : ℕ) (tail : Fin t₂ → Fin N) :
    0 ≤ M.tailProb x t₂ tail :=
  Finset.prod_nonneg fun _ _ => M.hP_nonneg _ _

lemma pathProb_concat (μ : Fin N → ℝ) (t₁ t₂ : ℕ)
    (ω₁ : Fin (t₁ + 1) → Fin N) (tail : Fin t₂ → Fin N) :
    M.pathProb μ (t₁ + t₂) (concatPath t₁ t₂ ω₁ tail) =
      M.pathProb μ t₁ ω₁ * M.tailProb (ω₁ (Fin.last t₁)) t₂ tail := by
  unfold pathProb tailProb
  have h0 : concatPath t₁ t₂ ω₁ tail 0 = ω₁ 0 := by
    simp [concatPath]
  rw [h0, mul_assoc]
  congr 1
  rw [Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    have h1 : (Fin.castAdd t₂ i).castSucc.val ≤ t₁ := Nat.le_of_lt i.isLt
    have h2 : (Fin.castAdd t₂ i).succ.val ≤ t₁ := i.isLt
    simp only [concatPath, h1, h2, ↓reduceDIte]
    rfl
  · refine Finset.prod_congr rfl fun j _ => ?_
    have hs : ¬ ((Fin.natAdd t₁ j).succ.val ≤ t₁) := by simp; omega
    have hcs_eq : concatPath t₁ t₂ ω₁ tail (Fin.natAdd t₁ j).castSucc =
        consState (ω₁ (Fin.last t₁)) tail j.castSucc := by
      by_cases hj : j.val = 0
      · have hj0 : j.castSucc = 0 := Fin.ext hj
        have hle : (Fin.natAdd t₁ j).castSucc.val ≤ t₁ := by simp [hj]
        simp only [concatPath, hle, ↓reduceDIte, hj0, consState_zero]
        exact congrArg ω₁ (Fin.ext (by simp [hj]))
      · have hgt : ¬ ((Fin.natAdd t₁ j).castSucc.val ≤ t₁) := by simp; omega
        simp only [concatPath, hgt, ↓reduceDIte]
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj
        have hjs : j.castSucc = (⟨k, by omega⟩ : Fin t₂).succ := Fin.ext (by simp [hk])
        rw [hjs, consState_succ]
        exact congrArg tail (Fin.ext (by dsimp; omega))
    have hsucc_eq : concatPath t₁ t₂ ω₁ tail (Fin.natAdd t₁ j).succ =
        consState (ω₁ (Fin.last t₁)) tail j.succ := by
      simp only [concatPath, hs, ↓reduceDIte, consState_succ]
      exact congrArg tail (Fin.ext (by dsimp; omega))
    rw [hcs_eq, hsucc_eq]

lemma pathExp_split (μ : Fin N → ℝ) (t₁ t₂ : ℕ)
    (F : (Fin (t₁ + t₂ + 1) → Fin N) → ℝ) :
    M.pathExp μ (t₁ + t₂) F =
      ∑ ω₁ : Fin (t₁ + 1) → Fin N, M.pathProb μ t₁ ω₁ *
        ∑ tail : Fin t₂ → Fin N,
          M.tailProb (ω₁ (Fin.last t₁)) t₂ tail * F (concatPath t₁ t₂ ω₁ tail) := by
  unfold pathExp
  rw [← (splitEquiv (N := N) t₁ t₂).sum_comp]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun tail _ => ?_
  change M.pathProb μ (t₁ + t₂) (concatPath t₁ t₂ ω₁ tail) * F (concatPath t₁ t₂ ω₁ tail) = _
  rw [M.pathProb_concat μ t₁ t₂ ω₁ tail]
  ring

lemma tailProb_snoc (x : Fin N) (m : ℕ) (tail : Fin m → Fin N) (y : Fin N) :
    M.tailProb x (m + 1) (snocState tail y) =
      M.tailProb x m tail * M.P (consState x tail (Fin.last m)) y := by
  unfold tailProb
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    have h1 : consState x (snocState tail y) j.castSucc.castSucc =
        consState x tail j.castSucc := by
      by_cases hj : j.val = 0
      · have h0 : j.castSucc = 0 := Fin.ext hj
        have h00 : j.castSucc.castSucc = 0 := Fin.ext hj
        rw [h00, h0, consState_zero, consState_zero]
      · have hlt : j.val - 1 < m := by omega
        simp only [consState, snocState, Fin.coe_castSucc, hj, hlt, ↓reduceDIte]
    have h2 : consState x (snocState tail y) j.castSucc.succ =
        consState x tail j.succ := by
      rw [consState_succ, consState_succ, snocState_castSucc]
    rw [h1, h2]
  · have h1 : consState x (snocState tail y) (Fin.last m).castSucc =
        consState x tail (Fin.last m) := by
      cases m with
      | zero => simp [consState]
      | succ m' =>
        have hlast : (Fin.last (m' + 1)).castSucc = (Fin.last m').castSucc.succ := rfl
        have hlast' : Fin.last (m' + 1) = (Fin.last m').succ := rfl
        rw [hlast, hlast', consState_succ, consState_succ, snocState_castSucc]
    have h2 : consState x (snocState tail y) (Fin.last m).succ = y := by
      rw [consState_succ, snocState_last]
    rw [h1, h2]

def tailSnocEquiv (m : ℕ) : (Fin m → Fin N) × Fin N ≃ (Fin (m + 1) → Fin N) where
  toFun p := snocState p.1 p.2
  invFun tail := (Fin.init tail, tail (Fin.last m))
  left_inv p := by
    rcases p with ⟨tail, y⟩
    apply Prod.ext
    · exact init_snocState tail y
    · exact snocState_last tail y
  right_inv tail := by
    funext i
    dsimp only
    by_cases h : i.val < m
    · simp only [snocState, h, ↓reduceDIte, Fin.init]
      rfl
    · have hi : i = Fin.last m := Fin.ext (by dsimp; omega)
      rw [hi, snocState_last]

lemma sum_tailProb_eq_one (x : Fin N) (m : ℕ) :
    ∑ tail : Fin m → Fin N, M.tailProb x m tail = 1 := by
  induction m with
  | zero => simp [tailProb]
  | succ m ih =>
    rw [← (tailSnocEquiv (N := N) m).sum_comp, Fintype.sum_prod_type]
    change ∑ tail : Fin m → Fin N, ∑ y : Fin N, M.tailProb x (m + 1) (snocState tail y) = 1
    calc ∑ tail : Fin m → Fin N, ∑ y : Fin N, M.tailProb x (m + 1) (snocState tail y)
        = ∑ tail : Fin m → Fin N, M.tailProb x m tail *
            ∑ y : Fin N, M.P (consState x tail (Fin.last m)) y := by
          refine Finset.sum_congr rfl fun tail _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => M.tailProb_snoc x m tail y
      _ = ∑ tail : Fin m → Fin N, M.tailProb x m tail := by simp [M.hP_rowSum]
      _ = 1 := ih

lemma tailProb_marginal (x : Fin N) (m : ℕ) (f : Fin N → ℝ) :
    ∑ tail : Fin m → Fin N, M.tailProb x m tail * f (consState x tail (Fin.last m)) =
      ∑ y : Fin N, (M.P ^ m) x y * f y := by
  induction m generalizing f with
  | zero =>
    simp [tailProb, consState_zero, Matrix.one_apply]
  | succ m ih =>
    rw [← (tailSnocEquiv (N := N) m).sum_comp, Fintype.sum_prod_type]
    change ∑ tail : Fin m → Fin N, ∑ y : Fin N,
      M.tailProb x (m + 1) (snocState tail y) *
        f (consState x (snocState tail y) (Fin.last (m + 1))) = _
    have hstep : ∑ tail : Fin m → Fin N, ∑ y : Fin N,
        M.tailProb x (m + 1) (snocState tail y) *
          f (consState x (snocState tail y) (Fin.last (m + 1))) =
        ∑ tail : Fin m → Fin N, M.tailProb x m tail *
          (∑ y : Fin N, M.P (consState x tail (Fin.last m)) y * f y) := by
      refine Finset.sum_congr rfl fun tail _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hlast : consState x (snocState tail y) (Fin.last (m + 1)) = y := by
        have : Fin.last (m + 1) = (Fin.last m).succ := rfl
        rw [this, consState_succ, snocState_last]
      rw [hlast, M.tailProb_snoc x m tail y]
      ring
    rw [hstep, ih (fun z => ∑ y : Fin N, M.P z y * f y)]
    simp_rw [pow_succ, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => by ring

lemma tailProb_succ_eq_dirac (x : Fin N) (m : ℕ) (g : (Fin (m + 1) → Fin N) → ℝ) :
    ∑ tail : Fin (m + 1) → Fin N, M.tailProb x (m + 1) tail * g tail =
      ∑ y : Fin N, M.P x y * M.pathExp (dirac y) m g := by
  have h1 : ∀ tail : Fin (m + 1) → Fin N,
      M.tailProb x (m + 1) tail =
        M.P x (tail 0) * ∏ j : Fin m, M.P (tail j.castSucc) (tail j.succ) := by
    intro tail
    unfold tailProb
    rw [Fin.prod_univ_succ]
    simp only [Fin.castSucc_zero, consState_zero, consState_succ, Fin.castSucc_succ]
  simp_rw [h1]
  have h2 : ∑ y : Fin N, M.P x y * M.pathExp (dirac y) m g =
      ∑ tail : Fin (m + 1) → Fin N,
        (∑ y : Fin N, M.P x y * dirac y (tail 0)) *
          (∏ j : Fin m, M.P (tail j.castSucc) (tail j.succ)) * g tail := by
    simp only [pathExp, pathProb, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun tail _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [h2]
  refine Finset.sum_congr rfl fun tail _ => ?_
  have hdir : ∑ y : Fin N, M.P x y * dirac y (tail 0) = M.P x (tail 0) := by
    simp [dirac]
  rw [hdir]

lemma sum_pathProb (μ : Fin N → ℝ) (T : ℕ) :
    ∑ ω : Fin (T + 1) → Fin N, M.pathProb μ T ω = ∑ s : Fin N, μ s := by
  induction T with
  | zero =>
    let e : Fin N ≃ (Fin 1 → Fin N) :=
      { toFun := fun s _ => s
        invFun := fun f => f 0
        left_inv := fun _ => rfl
        right_inv := fun f => by funext i; fin_cases i; rfl }
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [pathProb, e]
  | succ T ih =>
    rw [← (tailSnocEquiv (N := N) (T + 1)).sum_comp, Fintype.sum_prod_type]
    change ∑ ω : Fin (T + 1) → Fin N, ∑ y : Fin N, M.pathProb μ (T + 1) (snocState ω y) = _
    have hstep : ∀ ω : Fin (T + 1) → Fin N, ∀ y : Fin N,
        M.pathProb μ (T + 1) (snocState ω y) = M.pathProb μ T ω * M.P (ω (Fin.last T)) y := by
      intro ω y
      unfold pathProb
      rw [Fin.prod_univ_castSucc]
      have h0 : snocState ω y 0 = ω 0 := snocState_castSucc ω y 0
      have hprod : ∏ t : Fin T, M.P (snocState ω y t.castSucc.castSucc)
          (snocState ω y t.castSucc.succ) =
          ∏ t : Fin T, M.P (ω t.castSucc) (ω t.succ) := by
        refine Finset.prod_congr rfl fun t _ => ?_
        rw [snocState_castSucc ω y t.castSucc]
        have hs : t.castSucc.succ = t.succ.castSucc := rfl
        rw [hs, snocState_castSucc ω y t.succ]
      have hlast1 : snocState ω y (Fin.last T).castSucc = ω (Fin.last T) :=
        snocState_castSucc ω y (Fin.last T)
      have hlast2 : snocState ω y (Fin.last T).succ = y := by
        have : (Fin.last T).succ = Fin.last (T + 1) := rfl
        rw [this, snocState_last]
      rw [h0, hprod, hlast1, hlast2]
      ring
    calc ∑ ω : Fin (T + 1) → Fin N, ∑ y : Fin N, M.pathProb μ (T + 1) (snocState ω y)
        = ∑ ω : Fin (T + 1) → Fin N, M.pathProb μ T ω * ∑ y : Fin N, M.P (ω (Fin.last T)) y := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => hstep ω y
      _ = ∑ ω : Fin (T + 1) → Fin N, M.pathProb μ T ω := by simp [M.hP_rowSum]
      _ = ∑ s : Fin N, μ s := ih

lemma pathExp_const (μ : Fin N → ℝ) (T : ℕ) (c : ℝ) :
    M.pathExp μ T (fun _ => c) = c * ∑ s : Fin N, μ s := by
  unfold pathExp
  rw [← Finset.sum_mul, M.sum_pathProb]
  ring

lemma pathExp_add (μ : Fin N → ℝ) (T : ℕ) (f g : (Fin (T + 1) → Fin N) → ℝ) :
    M.pathExp μ T (fun ω => f ω + g ω) = M.pathExp μ T f + M.pathExp μ T g := by
  unfold pathExp
  simp_rw [mul_add, Finset.sum_add_distrib]

lemma pathExp_mul_const (μ : Fin N → ℝ) (T : ℕ) (c : ℝ) (f : (Fin (T + 1) → Fin N) → ℝ) :
    M.pathExp μ T (fun ω => c * f ω) = c * M.pathExp μ T f := by
  unfold pathExp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => by ring

lemma pathExp_mono {μ : Fin N → ℝ} (hμ : ∀ s, 0 ≤ μ s) (T : ℕ)
    {f g : (Fin (T + 1) → Fin N) → ℝ} (hfg : ∀ ω, f ω ≤ g ω) :
    M.pathExp μ T f ≤ M.pathExp μ T g :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hfg ω) (M.pathProb_nonneg hμ T ω)

lemma pathExp_nonneg {μ : Fin N → ℝ} (hμ : ∀ s, 0 ≤ μ s) (T : ℕ)
    {f : (Fin (T + 1) → Fin N) → ℝ} (hf : ∀ ω, 0 ≤ f ω) :
    0 ≤ M.pathExp μ T f :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (M.pathProb_nonneg hμ T ω) (hf ω)

lemma pathExp_extend_right (μ : Fin N → ℝ) {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂)
    (f : (Fin (T₁ + 1) → Fin N) → ℝ) :
    M.pathExp μ T₂ (fun ω => f (fun i => ω ⟨i.val, by omega⟩)) = M.pathExp μ T₁ f := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hT
  rw [M.pathExp_split μ T₁ r]
  unfold pathExp
  refine Finset.sum_congr rfl fun ω₁ _ => ?_
  have hcon : ∀ tail : Fin r → Fin N,
      (fun i : Fin (T₁ + 1) => concatPath T₁ r ω₁ tail ⟨i.val, by omega⟩) = ω₁ := by
    intro tail
    funext i
    have hi : i.val ≤ T₁ := Nat.le_of_lt_succ i.isLt
    simp [concatPath, hi]
  simp_rw [hcon, ← Finset.sum_mul, M.sum_tailProb_eq_one, one_mul]

lemma pathExp_shift_one_stationary (T : ℕ) (f : (Fin (T + 1) → Fin N) → ℝ) :
    M.pathExp M.π (T + 1) (fun ω => f (Fin.tail ω)) = M.pathExp M.π T f := by
  unfold pathExp
  rw [← (consEquiv (N := N) T).sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have htail : ∀ s : Fin N, Fin.tail (consState s ω) = ω := fun s => tail_consState s ω
  have hprob : ∀ s : Fin N,
      M.pathProb M.π (T + 1) (consState s ω) =
        M.π s * M.P s (ω 0) * ∏ t : Fin T, M.P (ω t.castSucc) (ω t.succ) := by
    intro s
    unfold pathProb
    rw [Fin.prod_univ_succ]
    simp only [consState_zero, Fin.castSucc_zero, consState_succ, Fin.castSucc_succ]
    ring
  calc ∑ s : Fin N, M.pathProb M.π (T + 1) (consState s ω) * f (Fin.tail (consState s ω))
      = ∑ s : Fin N, (M.π s * M.P s (ω 0)) *
          ((∏ t : Fin T, M.P (ω t.castSucc) (ω t.succ)) * f ω) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [htail s, hprob s]
        ring
    _ = (∑ s : Fin N, M.π s * M.P s (ω 0)) *
          ((∏ t : Fin T, M.P (ω t.castSucc) (ω t.succ)) * f ω) := (Finset.sum_mul _ _ _).symm
    _ = M.pathProb M.π T ω * f ω := by
        rw [M.hπ_stat (ω 0), pathProb]
        ring

lemma pathExp_shift_stationary (T r : ℕ) (f : (Fin (T + 1) → Fin N) → ℝ) :
    M.pathExp M.π (T + r) (fun ω => f (fun i => ω ⟨r + i.val, by omega⟩)) =
      M.pathExp M.π T f := by
  induction r with
  | zero =>
    simp only [Nat.add_zero, Nat.zero_add, Fin.eta]
  | succ r ih =>
    have hstep := M.pathExp_shift_one_stationary (T + r)
      (fun ω => f (fun i => ω ⟨r + i.val, by omega⟩))
    have heq : (fun ω : Fin (T + r + 1 + 1) → Fin N =>
        f (fun i => ω ⟨r + 1 + i.val, by omega⟩)) =
      (fun ω : Fin (T + r + 1 + 1) → Fin N =>
        f (fun i => Fin.tail ω ⟨r + i.val, by omega⟩)) := by
      funext ω
      congr 1
      funext i
      exact congrArg ω (Fin.ext (by dsimp [Fin.tail]; omega))
    change M.pathExp M.π (T + r + 1)
      (fun ω => f (fun i => ω ⟨r + 1 + i.val, by omega⟩)) = M.pathExp M.π T f
    rw [heq, hstep, ih]

-- FIFO Replay Linear TD algorithm (exact finite-horizon joint distribution).

def tdUpdate (α : ℝ) (B L : ℕ)
    (buf : Fin B → Fin N × Fin N) (idx : Fin L → Fin B)
    (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  θ + (α / (L : ℝ)) • ∑ j : Fin L,
    let z := buf (idx j)
    (M.R z.1 z.2 + M.γ * @inner ℝ _ _ (M.φ z.2) θ - @inner ℝ _ _ (M.φ z.1) θ) • M.φ z.1

lemma tdUpdate_sub_thetaStar (α : ℝ) (B L : ℕ)
    (buf : Fin B → Fin N × Fin N) (idx : Fin L → Fin B)
    (θ : EuclideanSpace ℝ (Fin d)) :
    M.tdUpdate α B L buf idx θ - M.thetaStar =
      (θ - M.thetaStar) +
        α • (((1 / (L : ℝ)) • ∑ j : Fin L, M.A_op (buf (idx j)) (θ - M.thetaStar)) +
             ((1 / (L : ℝ)) • ∑ j : Fin L, M.ξ_vec (buf (idx j)))) := by
  unfold tdUpdate
  have hterm : ∀ j : Fin L,
      (M.R (buf (idx j)).1 (buf (idx j)).2 +
        M.γ * @inner ℝ _ _ (M.φ (buf (idx j)).2) θ -
        @inner ℝ _ _ (M.φ (buf (idx j)).1) θ) • M.φ (buf (idx j)).1 =
      M.A_op (buf (idx j)) (θ - M.thetaStar) + M.ξ_vec (buf (idx j)) := by
    intro j
    simp only [A_op, ξ_vec, inner_sub_right, ← add_smul]
    congr 1
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← smul_add, smul_smul]
  have hdiv : α / (L : ℝ) = α * (1 / (L : ℝ)) := by ring
  rw [hdiv]
  abel

def thetaFin (M : TDReplayModel N d) (θ₀ : EuclideanSpace ℝ (Fin d)) (α : ℝ) (B L : ℕ) :
    (k : ℕ) → (Fin (k + B + 1) → Fin N) → (Fin k → Fin L → Fin B) →
      EuclideanSpace ℝ (Fin d)
  | 0, _, _ => θ₀
  | k + 1, ω, I =>
    let buf : Fin B → Fin N × Fin N := fun b =>
      (ω ⟨k + 1 + b.val, by omega⟩, ω ⟨k + 1 + b.val + 1, by omega⟩)
    let θ_prev := thetaFin M θ₀ α B L k
      (fun i => ω ⟨i.val, by omega⟩) (fun m => I m.castSucc)
    M.tdUpdate α B L buf (I (Fin.last k)) θ_prev

def thetaFinPre (M : TDReplayModel N d) (θ₀ : EuclideanSpace ℝ (Fin d)) (α : ℝ) (B L : ℕ) :
    (k : ℕ) → (Fin (k + B) → Fin N) → (Fin k → Fin L → Fin B) →
      EuclideanSpace ℝ (Fin d)
  | 0, _, _ => θ₀
  | k + 1, ω, I =>
    let buf : Fin B → Fin N × Fin N := fun b =>
      (ω ⟨k + b.val, by omega⟩, ω ⟨k + b.val + 1, by omega⟩)
    let θ_prev := thetaFinPre M θ₀ α B L k
      (fun i => ω ⟨i.val, by omega⟩) (fun m => I m.castSucc)
    M.tdUpdate α B L buf (I (Fin.last k)) θ_prev

lemma thetaFin_eq_thetaFinPre_tail (θ₀ : EuclideanSpace ℝ (Fin d)) (α : ℝ) (B L k : ℕ)
    (ω : Fin (k + B + 1) → Fin N) (I : Fin k → Fin L → Fin B) :
    M.thetaFin θ₀ α B L k ω I = M.thetaFinPre θ₀ α B L k (Fin.tail ω) I := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [thetaFin, thetaFinPre]
    have hbuf : (fun b : Fin B =>
        (ω ⟨k + 1 + b.val, by omega⟩, ω ⟨k + 1 + b.val + 1, by omega⟩)) =
      (fun b : Fin B =>
        (Fin.tail ω ⟨k + b.val, by omega⟩, Fin.tail ω ⟨k + b.val + 1, by omega⟩)) := by
      funext b
      apply Prod.ext
      · exact congrArg ω (Fin.ext (by dsimp [Fin.tail]; omega))
      · exact congrArg ω (Fin.ext (by dsimp [Fin.tail]; omega))
    have hprev : M.thetaFin θ₀ α B L k (fun i => ω ⟨i.val, by omega⟩) (fun m => I m.castSucc) =
        M.thetaFinPre θ₀ α B L k (fun i => Fin.tail ω ⟨i.val, by omega⟩) (fun m => I m.castSucc) := by
      rw [ih]
      rfl
    rw [hbuf, hprev]

def unifAvg {ι : Type*} [Fintype ι] (f : ι → ℝ) : ℝ :=
  (∑ i : ι, f i) / (Fintype.card ι : ℝ)

def condSqErr (θ₀ : EuclideanSpace ℝ (Fin d)) (α : ℝ) (B L k : ℕ)
    (ω : Fin (k + B + 1) → Fin N) : ℝ :=
  unifAvg (fun I : Fin k → Fin L → Fin B => ‖M.thetaFin θ₀ α B L k ω I - M.thetaStar‖ ^ 2)

def expectedSqError (θ₀ : EuclideanSpace ℝ (Fin d)) (α : ℝ) (B L k : ℕ) : ℝ :=
  M.pathExp M.π (k + B) (M.condSqErr θ₀ α B L k)

lemma expectedSqError_nonneg (θ₀ : EuclideanSpace ℝ (Fin d)) (α : ℝ) (B L k : ℕ) :
    0 ≤ M.expectedSqError θ₀ α B L k := by
  apply M.pathExp_nonneg M.hπ_nonneg
  intro ω
  exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

lemma expectedSqError_shift_convention (θ₀ : EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (B' L k : ℕ) :
    M.expectedSqError θ₀ α (B' + 1) L k =
      M.pathExp M.π (k + B')
        (fun ω => unifAvg (fun I : Fin k → Fin L → Fin (B' + 1) =>
          ‖M.thetaFinPre θ₀ α (B' + 1) L k ω I - M.thetaStar‖ ^ 2)) := by
  have hfun : M.condSqErr θ₀ α (B' + 1) L k =
      fun ω : Fin (k + B' + 1 + 1) → Fin N =>
        unifAvg (fun I : Fin k → Fin L → Fin (B' + 1) =>
          ‖M.thetaFinPre θ₀ α (B' + 1) L k (Fin.tail ω) I - M.thetaStar‖ ^ 2) := by
    funext ω
    unfold condSqErr unifAvg
    congr 1
    refine Finset.sum_congr rfl fun I _ => ?_
    dsimp only
    rw [M.thetaFin_eq_thetaFinPre_tail]
  unfold expectedSqError
  change M.pathExp M.π (k + B' + 1) (M.condSqErr θ₀ α (B' + 1) L k) = _
  rw [hfun]
  exact M.pathExp_shift_one_stationary (k + B')
    (fun ω => unifAvg (fun I : Fin k → Fin L → Fin (B' + 1) =>
      ‖M.thetaFinPre θ₀ α (B' + 1) L k ω I - M.thetaStar‖ ^ 2))

-- Section 4: Lemma 2 (Pathwise FIFO telescoping) and Lemma 3 (Conditional trajectory recursion).

def empQuad (B : ℕ) (s : Fin B → Fin N) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (B : ℝ)) * ∑ t : Fin B, (@inner ℝ _ _ v (M.φ (s t))) ^ 2

lemma empQuad_nonneg (B : ℕ) (s : Fin B → Fin N) (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ M.empQuad B s v :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

def barABuf (B : ℕ) (s : Fin (B + 1) → Fin N) (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (1 / (B : ℝ)) • ∑ t : Fin B, M.A_op (s t.castSucc, s t.succ) v

theorem buffer_linear_telescoping {B : ℕ} (hB : 0 < B)
    (s : Fin (B + 1) → Fin N) (v : EuclideanSpace ℝ (Fin d)) :
    @inner ℝ _ _ v (M.barABuf B s v) ≤
      -(1 - M.γ) * M.empQuad B (Fin.init s) v + (M.γ / (2 * (B : ℝ))) * ‖v‖ ^ 2 := by
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  let x : Fin (B + 1) → ℝ := fun i => @inner ℝ _ _ v (M.φ (s i))
  have hinner : @inner ℝ _ _ v (M.barABuf B s v) =
      (1 / (B : ℝ)) * ∑ t : Fin B, x t.castSucc * (M.γ * x t.succ - x t.castSucc) := by
    simp only [barABuf, A_op, inner_smul_right, inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    dsimp only [x]
    rw [real_inner_comm (M.φ (s t.succ)) v, real_inner_comm (M.φ (s t.castSucc)) v]
    ring
  have hterm : ∀ t : Fin B,
      x t.castSucc * (M.γ * x t.succ - x t.castSucc) ≤
        -(1 - M.γ) * (x t.castSucc) ^ 2 +
          (M.γ / 2) * ((x t.succ) ^ 2 - (x t.castSucc) ^ 2) := by
    intro t
    have hγ := M.hγ_pos
    have ham : x t.castSucc * x t.succ ≤ ((x t.castSucc) ^ 2 + (x t.succ) ^ 2) / 2 := by
      nlinarith [sq_nonneg (x t.castSucc - x t.succ)]
    nlinarith
  have hsum : ∑ t : Fin B, x t.castSucc * (M.γ * x t.succ - x t.castSucc) ≤
      -(1 - M.γ) * (∑ t : Fin B, (x t.castSucc) ^ 2) +
        (M.γ / 2) * ((x (Fin.last B)) ^ 2 - (x 0) ^ 2) := by
    calc ∑ t : Fin B, x t.castSucc * (M.γ * x t.succ - x t.castSucc)
        ≤ ∑ t : Fin B, (-(1 - M.γ) * (x t.castSucc) ^ 2 +
            (M.γ / 2) * ((x t.succ) ^ 2 - (x t.castSucc) ^ 2)) :=
          Finset.sum_le_sum fun t _ => hterm t
      _ = -(1 - M.γ) * (∑ t : Fin B, (x t.castSucc) ^ 2) +
          (M.γ / 2) * ∑ t : Fin B, ((x t.succ) ^ 2 - (x t.castSucc) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = -(1 - M.γ) * (∑ t : Fin B, (x t.castSucc) ^ 2) +
          (M.γ / 2) * ((x (Fin.last B)) ^ 2 - (x 0) ^ 2) := by
          rw [fin_telescope (fun i => (x i) ^ 2)]
  have hbound : (x (Fin.last B)) ^ 2 - (x 0) ^ 2 ≤ ‖v‖ ^ 2 := by
    have hcs : |x (Fin.last B)| ≤ ‖v‖ * ‖M.φ (s (Fin.last B))‖ := abs_real_inner_le_norm _ _
    have hφ : ‖M.φ (s (Fin.last B))‖ ≤ 1 := M.hφ_norm _
    have hxlast : |x (Fin.last B)| ≤ ‖v‖ := by
      have : ‖v‖ * ‖M.φ (s (Fin.last B))‖ ≤ ‖v‖ * 1 :=
        mul_le_mul_of_nonneg_left hφ (norm_nonneg _)
      linarith
    have hsq : (x (Fin.last B)) ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (x (Fin.last B)), norm_nonneg v]
    nlinarith [sq_nonneg (x 0)]
  rw [hinner]
  have h1 : (1 / (B : ℝ)) * ∑ t : Fin B, x t.castSucc * (M.γ * x t.succ - x t.castSucc) ≤
      (1 / (B : ℝ)) * (-(1 - M.γ) * (∑ t : Fin B, (x t.castSucc) ^ 2) +
        (M.γ / 2) * ‖v‖ ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hγ := M.hγ_pos
    nlinarith
  have hquad : M.empQuad B (Fin.init s) v = (1 / (B : ℝ)) * ∑ t : Fin B, (x t.castSucc) ^ 2 := rfl
  rw [hquad]
  have hrhs : (1 / (B : ℝ)) * (-(1 - M.γ) * (∑ t : Fin B, (x t.castSucc) ^ 2) +
      (M.γ / 2) * ‖v‖ ^ 2) =
      -(1 - M.γ) * ((1 / (B : ℝ)) * ∑ t : Fin B, (x t.castSucc) ^ 2) +
      (M.γ / (2 * (B : ℝ))) * ‖v‖ ^ 2 := by
    ring
  linarith

theorem buffer_quad_telescoping {B : ℕ} (hB : 0 < B)
    (s : Fin (B + 1) → Fin N) (v : EuclideanSpace ℝ (Fin d)) :
    (1 / (B : ℝ)) * ∑ t : Fin B, ‖M.A_op (s t.castSucc, s t.succ) v‖ ^ 2 ≤
      2 * (1 + M.γ ^ 2) * M.empQuad B (Fin.init s) v +
        (2 * M.γ ^ 2 / (B : ℝ)) * ‖v‖ ^ 2 := by
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  let x : Fin (B + 1) → ℝ := fun i => @inner ℝ _ _ v (M.φ (s i))
  have hterm : ∀ t : Fin B,
      ‖M.A_op (s t.castSucc, s t.succ) v‖ ^ 2 ≤
        2 * (1 + M.γ ^ 2) * (x t.castSucc) ^ 2 +
          2 * M.γ ^ 2 * ((x t.succ) ^ 2 - (x t.castSucc) ^ 2) := by
    intro t
    have hnorm : ‖M.A_op (s t.castSucc, s t.succ) v‖ ^ 2 =
        (M.γ * x t.succ - x t.castSucc) ^ 2 * ‖M.φ (s t.castSucc)‖ ^ 2 := by
      simp only [A_op, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      dsimp only [x]
      rw [real_inner_comm (M.φ (s t.succ)) v, real_inner_comm (M.φ (s t.castSucc)) v]
    have hφ2 : ‖M.φ (s t.castSucc)‖ ^ 2 ≤ 1 := by
      have h1 := M.hφ_norm (s t.castSucc)
      nlinarith [norm_nonneg (M.φ (s t.castSucc))]
    rw [hnorm]
    have hle1 : (M.γ * x t.succ - x t.castSucc) ^ 2 * ‖M.φ (s t.castSucc)‖ ^ 2 ≤
        (M.γ * x t.succ - x t.castSucc) ^ 2 := by
      nlinarith [sq_nonneg (M.γ * x t.succ - x t.castSucc)]
    have hle2 : (M.γ * x t.succ - x t.castSucc) ^ 2 ≤
        2 * (M.γ * x t.succ) ^ 2 + 2 * (x t.castSucc) ^ 2 := by
      nlinarith [sq_nonneg (M.γ * x t.succ + x t.castSucc)]
    linarith
  have hsum : ∑ t : Fin B, ‖M.A_op (s t.castSucc, s t.succ) v‖ ^ 2 ≤
      2 * (1 + M.γ ^ 2) * (∑ t : Fin B, (x t.castSucc) ^ 2) +
        2 * M.γ ^ 2 * ((x (Fin.last B)) ^ 2 - (x 0) ^ 2) := by
    calc ∑ t : Fin B, ‖M.A_op (s t.castSucc, s t.succ) v‖ ^ 2
        ≤ ∑ t : Fin B, (2 * (1 + M.γ ^ 2) * (x t.castSucc) ^ 2 +
            2 * M.γ ^ 2 * ((x t.succ) ^ 2 - (x t.castSucc) ^ 2)) :=
          Finset.sum_le_sum fun t _ => hterm t
      _ = 2 * (1 + M.γ ^ 2) * (∑ t : Fin B, (x t.castSucc) ^ 2) +
          2 * M.γ ^ 2 * ∑ t : Fin B, ((x t.succ) ^ 2 - (x t.castSucc) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 2 * (1 + M.γ ^ 2) * (∑ t : Fin B, (x t.castSucc) ^ 2) +
          2 * M.γ ^ 2 * ((x (Fin.last B)) ^ 2 - (x 0) ^ 2) := by
          rw [fin_telescope (fun i => (x i) ^ 2)]
  have hbound : (x (Fin.last B)) ^ 2 - (x 0) ^ 2 ≤ ‖v‖ ^ 2 := by
    have hcs : |x (Fin.last B)| ≤ ‖v‖ * ‖M.φ (s (Fin.last B))‖ := abs_real_inner_le_norm _ _
    have hφ : ‖M.φ (s (Fin.last B))‖ ≤ 1 := M.hφ_norm _
    have hxlast : |x (Fin.last B)| ≤ ‖v‖ := by
      have : ‖v‖ * ‖M.φ (s (Fin.last B))‖ ≤ ‖v‖ * 1 :=
        mul_le_mul_of_nonneg_left hφ (norm_nonneg _)
      linarith
    have hsq : (x (Fin.last B)) ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (x (Fin.last B)), norm_nonneg v]
    nlinarith [sq_nonneg (x 0)]
  have h1 : (1 / (B : ℝ)) * ∑ t : Fin B, ‖M.A_op (s t.castSucc, s t.succ) v‖ ^ 2 ≤
      (1 / (B : ℝ)) * (2 * (1 + M.γ ^ 2) * (∑ t : Fin B, (x t.castSucc) ^ 2) +
        2 * M.γ ^ 2 * ‖v‖ ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hγ2 : 0 ≤ 2 * M.γ ^ 2 := by positivity
    nlinarith
  have hquad : M.empQuad B (Fin.init s) v = (1 / (B : ℝ)) * ∑ t : Fin B, (x t.castSucc) ^ 2 := rfl
  rw [hquad]
  have hrhs : (1 / (B : ℝ)) * (2 * (1 + M.γ ^ 2) * (∑ t : Fin B, (x t.castSucc) ^ 2) +
      2 * M.γ ^ 2 * ‖v‖ ^ 2) =
      2 * (1 + M.γ ^ 2) * ((1 / (B : ℝ)) * ∑ t : Fin B, (x t.castSucc) ^ 2) +
      (2 * M.γ ^ 2 / (B : ℝ)) * ‖v‖ ^ 2 := by
    ring
  linarith

-- Uniform average lemmas for i.i.d. uniform-with-replacement minibatch draws.

lemma unifAvg_add {ι : Type*} [Fintype ι] (f g : ι → ℝ) :
    unifAvg (fun i => f i + g i) = unifAvg f + unifAvg g := by
  unfold unifAvg
  rw [Finset.sum_add_distrib, add_div]

lemma unifAvg_mul_const {ι : Type*} [Fintype ι] (c : ℝ) (f : ι → ℝ) :
    unifAvg (fun i => c * f i) = c * unifAvg f := by
  unfold unifAvg
  rw [← Finset.mul_sum, mul_div_assoc]

lemma unifAvg_const {ι : Type*} [Fintype ι] [Nonempty ι] (c : ℝ) :
    unifAvg (fun _ : ι => c) = c := by
  unfold unifAvg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hne]

lemma unifAvg_le {ι : Type*} [Fintype ι] {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) :
    unifAvg f ≤ unifAvg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

lemma unifAvg_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (e : ι₁ ≃ ι₂) (f : ι₂ → ℝ) :
    unifAvg (fun i => f (e i)) = unifAvg f := by
  unfold unifAvg
  rw [e.sum_comp, Fintype.card_congr e]

lemma unifAvg_prod {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (f : ι₁ × ι₂ → ℝ) :
    unifAvg f = unifAvg (fun a : ι₁ => unifAvg (fun b : ι₂ => f (a, b))) := by
  unfold unifAvg
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div, div_div, mul_comm]

lemma unifAvg_eval_single {B L : ℕ} (hB : 0 < B) (j : Fin L) (f : Fin B → ℝ) :
    unifAvg (fun idx : Fin L → Fin B => f (idx j)) = (1 / (B : ℝ)) * ∑ b : Fin B, f b := by
  haveI : Nonempty (Fin B) := ⟨⟨0, hB⟩⟩
  let e : (Fin L → Fin B) ≃ Fin B × ({i : Fin L // i ≠ j} → Fin B) :=
    Equiv.piSplitAt j (fun _ : Fin L => Fin B)
  have h1 : unifAvg (fun idx : Fin L → Fin B => f (idx j)) =
      unifAvg (fun p : Fin B × ({i : Fin L // i ≠ j} → Fin B) => f p.1) := by
    rw [← unifAvg_equiv e (fun p => f p.1)]
    rfl
  rw [h1, unifAvg_prod]
  have hinner : ∀ b : Fin B, unifAvg (fun _ : {i : Fin L // i ≠ j} → Fin B => f b) = f b :=
    fun b => unifAvg_const (f b)
  simp_rw [hinner]
  unfold unifAvg
  rw [Fintype.card_fin]
  ring

lemma unifAvg_eval_pair {B L : ℕ} (hB : 0 < B) {j₁ j₂ : Fin L} (hne : j₁ ≠ j₂)
    (f : Fin B → Fin B → ℝ) :
    unifAvg (fun idx : Fin L → Fin B => f (idx j₁) (idx j₂)) =
      (1 / ((B : ℝ) ^ 2)) * ∑ b₁ : Fin B, ∑ b₂ : Fin B, f b₁ b₂ := by
  haveI : Nonempty (Fin B) := ⟨⟨0, hB⟩⟩
  let e₁ : (Fin L → Fin B) ≃ Fin B × ({i : Fin L // i ≠ j₁} → Fin B) :=
    Equiv.piSplitAt j₁ (fun _ : Fin L => Fin B)
  let j₂' : {i : Fin L // i ≠ j₁} := ⟨j₂, hne.symm⟩
  let e₂ : ({i : Fin L // i ≠ j₁} → Fin B) ≃
      Fin B × ({k : {i : Fin L // i ≠ j₁} // k ≠ j₂'} → Fin B) :=
    Equiv.piSplitAt j₂' (fun _ => Fin B)
  have h1 : unifAvg (fun idx : Fin L → Fin B => f (idx j₁) (idx j₂)) =
      unifAvg (fun p : Fin B × ({i : Fin L // i ≠ j₁} → Fin B) => f p.1 (p.2 j₂')) := by
    rw [← unifAvg_equiv e₁ (fun p => f p.1 (p.2 j₂'))]
    rfl
  rw [h1, unifAvg_prod]
  have h2 : ∀ b₁ : Fin B,
      unifAvg (fun g : {i : Fin L // i ≠ j₁} → Fin B => f b₁ (g j₂')) =
        unifAvg (fun b₂ : Fin B => f b₁ b₂) := by
    intro b₁
    have ha : unifAvg (fun g : {i : Fin L // i ≠ j₁} → Fin B => f b₁ (g j₂')) =
        unifAvg (fun q : Fin B × ({k : {i : Fin L // i ≠ j₁} // k ≠ j₂'} → Fin B) =>
          f b₁ q.1) := by
      rw [← unifAvg_equiv e₂ (fun q => f b₁ q.1)]
      rfl
    rw [ha, unifAvg_prod]
    simp_rw [unifAvg_const]
  simp_rw [h2]
  unfold unifAvg
  rw [Fintype.card_fin, ← Finset.sum_div, div_div]
  ring

lemma unifAvg_batch_mean {B L : ℕ} (hB : 0 < B) (hL : 0 < L) (f : Fin B → ℝ) :
    unifAvg (fun idx : Fin L → Fin B => (1 / (L : ℝ)) * ∑ j : Fin L, f (idx j)) =
      (1 / (B : ℝ)) * ∑ b : Fin B, f b := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  rw [unifAvg_mul_const]
  unfold unifAvg
  rw [Finset.sum_comm, Finset.sum_div]
  have hterm : ∀ j : Fin L,
      (∑ idx : Fin L → Fin B, f (idx j)) / (Fintype.card (Fin L → Fin B) : ℝ) =
        (1 / (B : ℝ)) * ∑ b : Fin B, f b := fun j => unifAvg_eval_single hB j f
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hLpos.ne']

lemma unifAvg_batch_sq_le {B L : ℕ} (hB : 0 < B) (hL : 0 < L)
    (v : Fin B → EuclideanSpace ℝ (Fin d)) :
    unifAvg (fun idx : Fin L → Fin B =>
      ‖(1 / (L : ℝ)) • ∑ j : Fin L, v (idx j)‖ ^ 2) ≤
      (1 / (B : ℝ)) * ∑ b : Fin B, ‖v b‖ ^ 2 := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hpt : ∀ idx : Fin L → Fin B,
      ‖(1 / (L : ℝ)) • ∑ j : Fin L, v (idx j)‖ ^ 2 ≤
        (1 / (L : ℝ)) * ∑ j : Fin L, ‖v (idx j)‖ ^ 2 := by
    intro idx
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow]
    have htri : ‖∑ j : Fin L, v (idx j)‖ ≤ ∑ j : Fin L, ‖v (idx j)‖ := norm_sum_le _ _
    have hsq1 : ‖∑ j : Fin L, v (idx j)‖ ^ 2 ≤ (∑ j : Fin L, ‖v (idx j)‖) ^ 2 := by
      nlinarith [norm_nonneg (∑ j : Fin L, v (idx j))]
    have hcs : (∑ j : Fin L, ‖v (idx j)‖) ^ 2 ≤ (L : ℝ) * ∑ j : Fin L, ‖v (idx j)‖ ^ 2 := by
      have hw := weighted_cauchy_schwarz (Finset.univ : Finset (Fin L))
        (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) (fun j => ‖v (idx j)‖) (fun _ _ => by norm_num)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at hw
      exact hw
    have hsq2 : ‖∑ j : Fin L, v (idx j)‖ ^ 2 ≤ (L : ℝ) * ∑ j : Fin L, ‖v (idx j)‖ ^ 2 :=
      hsq1.trans hcs
    have hmul := mul_le_mul_of_nonneg_left hsq2 (by positivity : 0 ≤ (1 / (L : ℝ)) ^ 2)
    have hsimp : (1 / (L : ℝ)) ^ 2 * ((L : ℝ) * ∑ j : Fin L, ‖v (idx j)‖ ^ 2) =
        (1 / (L : ℝ)) * ∑ j : Fin L, ‖v (idx j)‖ ^ 2 := by
      field_simp [hLpos.ne']
    linarith
  exact (unifAvg_le hpt).trans (le_of_eq (unifAvg_batch_mean hB hL (fun b => ‖v b‖ ^ 2)))

lemma unifAvg_batch_var_le {B L : ℕ} (hB : 0 < B) (hL : 0 < L)
    (ξ : Fin B → EuclideanSpace ℝ (Fin d)) {Mbound : ℝ} (hM : ∀ b, ‖ξ b‖ ≤ Mbound) :
    unifAvg (fun idx : Fin L → Fin B =>
      ‖(1 / (L : ℝ)) • ∑ j : Fin L, ξ (idx j)‖ ^ 2) ≤
      ‖(1 / (B : ℝ)) • ∑ b : Fin B, ξ b‖ ^ 2 + Mbound ^ 2 / (L : ℝ) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  let ξbar : EuclideanSpace ℝ (Fin d) := (1 / (B : ℝ)) • ∑ b : Fin B, ξ b
  have hexp : ∀ idx : Fin L → Fin B,
      ‖(1 / (L : ℝ)) • ∑ j : Fin L, ξ (idx j)‖ ^ 2 =
        (1 / (L : ℝ) ^ 2) * ∑ j₁ : Fin L, ∑ j₂ : Fin L,
          @inner ℝ _ _ (ξ (idx j₁)) (ξ (idx j₂)) := by
    intro idx
    rw [← real_inner_self_eq_norm_sq, inner_smul_left, inner_smul_right, sum_inner]
    simp only [conj_trivial, inner_sum]
    ring
  simp_rw [hexp]
  rw [unifAvg_mul_const]
  have hswap : unifAvg (fun idx : Fin L → Fin B =>
      ∑ j₁ : Fin L, ∑ j₂ : Fin L, @inner ℝ _ _ (ξ (idx j₁)) (ξ (idx j₂))) =
      ∑ j₁ : Fin L, ∑ j₂ : Fin L,
        unifAvg (fun idx : Fin L → Fin B => @inner ℝ _ _ (ξ (idx j₁)) (ξ (idx j₂))) := by
    unfold unifAvg
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [Finset.sum_comm, Finset.sum_div]
  rw [hswap]
  have hpair : ∀ j₁ j₂ : Fin L,
      unifAvg (fun idx : Fin L → Fin B => @inner ℝ _ _ (ξ (idx j₁)) (ξ (idx j₂))) =
        if j₁ = j₂ then (1 / (B : ℝ)) * ∑ b : Fin B, ‖ξ b‖ ^ 2 else ‖ξbar‖ ^ 2 := by
    intro j₁ j₂
    split_ifs with heq
    · subst heq
      simp_rw [real_inner_self_eq_norm_sq]
      exact unifAvg_eval_single hB j₁ (fun b => ‖ξ b‖ ^ 2)
    · rw [unifAvg_eval_pair hB heq (fun b₁ b₂ => @inner ℝ _ _ (ξ b₁) (ξ b₂))]
      have hbar : ‖ξbar‖ ^ 2 =
          (1 / (B : ℝ) ^ 2) * ∑ b₁ : Fin B, ∑ b₂ : Fin B, @inner ℝ _ _ (ξ b₁) (ξ b₂) := by
        dsimp only [ξbar]
        rw [← real_inner_self_eq_norm_sq, inner_smul_left, inner_smul_right, sum_inner]
        simp only [conj_trivial, inner_sum]
        ring
      exact hbar.symm
  simp_rw [hpair]
  have hsum_val : ∑ j₁ : Fin L, ∑ j₂ : Fin L,
      (if j₁ = j₂ then (1 / (B : ℝ)) * ∑ b : Fin B, ‖ξ b‖ ^ 2 else ‖ξbar‖ ^ 2) =
      (L : ℝ) * ((1 / (B : ℝ)) * ∑ b : Fin B, ‖ξ b‖ ^ 2) +
        ((L : ℝ) * ((L : ℝ) - 1)) * ‖ξbar‖ ^ 2 := by
    have hinner : ∀ j₁ : Fin L,
        ∑ j₂ : Fin L, (if j₁ = j₂ then (1 / (B : ℝ)) * ∑ b : Fin B, ‖ξ b‖ ^ 2 else ‖ξbar‖ ^ 2) =
          (1 / (B : ℝ)) * ∑ b : Fin B, ‖ξ b‖ ^ 2 + ((L : ℝ) - 1) * ‖ξbar‖ ^ 2 := by
      intro j₁
      have hsplit : ∀ j₂ : Fin L,
          (if j₁ = j₂ then (1 / (B : ℝ)) * ∑ b : Fin B, ‖ξ b‖ ^ 2 else ‖ξbar‖ ^ 2) =
            ‖ξbar‖ ^ 2 +
              (if j₁ = j₂ then ((1 / (B : ℝ)) * ∑ b : Fin B, ‖ξ b‖ ^ 2 - ‖ξbar‖ ^ 2) else 0) := by
        intro j₂; split_ifs <;> ring
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      ring
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hsum_val]
  have hvar : (1 / (L : ℝ) ^ 2) *
      ((L : ℝ) * ((1 / (B : ℝ)) * ∑ b : Fin B, ‖ξ b‖ ^ 2) +
        ((L : ℝ) * ((L : ℝ) - 1)) * ‖ξbar‖ ^ 2) =
      ‖ξbar‖ ^ 2 + (1 / (L : ℝ)) * ((1 / (B : ℝ)) * ∑ b : Fin B, ‖ξ b‖ ^ 2 - ‖ξbar‖ ^ 2) := by
    field_simp [hLpos.ne']
    ring
  rw [hvar]
  have havg_le : (1 / (B : ℝ)) * ∑ b : Fin B, ‖ξ b‖ ^ 2 ≤ Mbound ^ 2 := by
    have hle : ∑ b : Fin B, ‖ξ b‖ ^ 2 ≤ ∑ _b : Fin B, Mbound ^ 2 := by
      refine Finset.sum_le_sum fun b _ => ?_
      have hb := hM b
      nlinarith [norm_nonneg (ξ b)]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 1 / (B : ℝ))
    have hsimp : (1 / (B : ℝ)) * ((B : ℝ) * Mbound ^ 2) = Mbound ^ 2 := by
      field_simp [hBpos.ne']
    linarith
  have hsub : (1 / (B : ℝ)) * ∑ b : Fin B, ‖ξ b‖ ^ 2 - ‖ξbar‖ ^ 2 ≤ Mbound ^ 2 := by
    nlinarith [sq_nonneg ‖ξbar‖]
  have hmulL : (1 / (L : ℝ)) * ((1 / (B : ℝ)) * ∑ b : Fin B, ‖ξ b‖ ^ 2 - ‖ξbar‖ ^ 2) ≤
      Mbound ^ 2 / (L : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ 1 / (L : ℝ))
    have h2 : 1 / (L : ℝ) * Mbound ^ 2 = Mbound ^ 2 / (L : ℝ) := by ring
    linarith
  linarith

-- Good-buffer event and Lemma 3 scalar recursion.

def c₀ : ℝ := (1 - M.γ) * M.lambdaMin / 4

lemma c₀_pos : 0 < M.c₀ := by
  unfold c₀
  have h1 : 0 < 1 - M.γ := sub_pos.mpr M.hγ_lt
  have h2 : 0 < M.lambdaMin := M.lambdaMin_pos
  positivity

def goodStates (B : ℕ) (s : Fin B → Fin N) : Prop :=
  ∀ x : Fin N, M.π x / 2 ≤ ((Finset.univ.filter (fun t : Fin B => s t = x)).card : ℝ) / (B : ℝ)

lemma empQuad_ge_of_goodStates {B : ℕ} (hB : 0 < B) {s : Fin B → Fin N}
    (hg : M.goodStates B s) (v : EuclideanSpace ℝ (Fin d)) :
    (M.lambdaMin / 2) * ‖v‖ ^ 2 ≤ M.empQuad B s v := by
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hgroup : ∑ t : Fin B, (@inner ℝ _ _ v (M.φ (s t))) ^ 2 =
      ∑ x : Fin N, ((Finset.univ.filter (fun t : Fin B => s t = x)).card : ℝ) *
        (@inner ℝ _ _ v (M.φ x)) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := s) (t := (Finset.univ : Finset (Fin N)))
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hcon : ∑ t ∈ Finset.univ.filter (fun t : Fin B => s t = x),
        (@inner ℝ _ _ v (M.φ (s t))) ^ 2 =
        ∑ _t ∈ Finset.univ.filter (fun t : Fin B => s t = x),
          (@inner ℝ _ _ v (M.φ x)) ^ 2 := by
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [(Finset.mem_filter.mp ht).2]
    rw [hcon, Finset.sum_const, nsmul_eq_mul]
  unfold empQuad
  rw [hgroup, Finset.mul_sum]
  have hle : ∑ x : Fin N, (M.π x / 2) * (@inner ℝ _ _ v (M.φ x)) ^ 2 ≤
      ∑ x : Fin N, (1 / (B : ℝ)) *
        (((Finset.univ.filter (fun t : Fin B => s t = x)).card : ℝ) *
          (@inner ℝ _ _ v (M.φ x)) ^ 2) := by
    refine Finset.sum_le_sum fun x _ => ?_
    have hgx := hg x
    have h1 : (1 / (B : ℝ)) * (((Finset.univ.filter (fun t : Fin B => s t = x)).card : ℝ) *
        (@inner ℝ _ _ v (M.φ x)) ^ 2) =
        (((Finset.univ.filter (fun t : Fin B => s t = x)).card : ℝ) / (B : ℝ)) *
          (@inner ℝ _ _ v (M.φ x)) ^ 2 := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right hgx (sq_nonneg _)
  have hlam := M.lambdaMin_le v
  have hhalf : ∑ x : Fin N, (M.π x / 2) * (@inner ℝ _ _ v (M.φ x)) ^ 2 =
      (1 / 2) * ∑ x : Fin N, M.π x * (@inner ℝ _ _ v (M.φ x)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hhalf] at hle
  linarith

def barXiBuf (B : ℕ) (s : Fin (B + 1) → Fin N) : EuclideanSpace ℝ (Fin d) :=
  (1 / (B : ℝ)) • ∑ t : Fin B, M.ξ_vec (s t.castSucc, s t.succ)

lemma norm_barXiBuf_le {B : ℕ} (hB : 0 < B) (s : Fin (B + 1) → Fin N) :
    ‖M.barXiBuf B s‖ ≤ M.M_ξ := by
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  unfold barXiBuf
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hsum : ‖∑ t : Fin B, M.ξ_vec (s t.castSucc, s t.succ)‖ ≤ (B : ℝ) * M.M_ξ := by
    calc ‖∑ t : Fin B, M.ξ_vec (s t.castSucc, s t.succ)‖
        ≤ ∑ t : Fin B, ‖M.ξ_vec (s t.castSucc, s t.succ)‖ := norm_sum_le _ _
      _ ≤ ∑ _t : Fin B, M.M_ξ := Finset.sum_le_sum fun t _ => M.norm_ξ_le _
      _ = (B : ℝ) * M.M_ξ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (B : ℝ))
  have hsimp : (1 / (B : ℝ)) * ((B : ℝ) * M.M_ξ) = M.M_ξ := by field_simp [hBpos.ne']
  linarith

def aParam (α : ℝ) : ℝ := M.c₀ * α / 2

def bExp (α : ℝ) (B : ℕ) : ℝ := 3 * α / (B : ℝ)

def rhoBuf (α : ℝ) (B : ℕ) (s : Fin B → Fin N) : ℝ :=
  by classical exact if M.goodStates B s then 1 - M.aParam α else 1 + bExp α B

def uBuf (α : ℝ) (B L : ℕ) (s : Fin (B + 1) → Fin N) : ℝ :=
  by classical exact
    (α / M.c₀ + 2 * α ^ 2) * ‖M.barXiBuf B s‖ ^ 2 +
    (if M.goodStates B (Fin.init s) then 0 else α * ((B : ℝ) + 2 * α) * M.M_ξ ^ 2) +
    2 * α ^ 2 * M.M_ξ ^ 2 / (L : ℝ)

lemma rhoBuf_nonneg {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 1 / (2 * M.c₀))
    (B : ℕ) (s : Fin B → Fin N) : 0 ≤ M.rhoBuf α B s := by
  classical
  unfold rhoBuf aParam bExp
  split_ifs
  · have hc0 := M.c₀_pos
    have hmul : M.c₀ * α ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hα2 hc0.le
      have hsimp : M.c₀ * (1 / (2 * M.c₀)) = 1 / 2 := by field_simp [hc0.ne']
      linarith
    linarith
  · positivity

lemma uBuf_nonneg {α : ℝ} (hα0 : 0 < α) (B L : ℕ) (s : Fin (B + 1) → Fin N) :
    0 ≤ M.uBuf α B L s := by
  classical
  unfold uBuf
  have hc0 := M.c₀_pos
  have h1 : 0 ≤ (α / M.c₀ + 2 * α ^ 2) * ‖M.barXiBuf B s‖ ^ 2 := by positivity
  have h2 : 0 ≤ (if M.goodStates B (Fin.init s) then (0 : ℝ)
      else α * ((B : ℝ) + 2 * α) * M.M_ξ ^ 2) := by
    split_ifs <;> positivity
  have h3 : 0 ≤ 2 * α ^ 2 * M.M_ξ ^ 2 / (L : ℝ) := by positivity
  linarith

lemma two_mul_le_weighted_sq {c x y : ℝ} (hc : 0 < c) :
    2 * x * y ≤ c * x ^ 2 + (1 / c) * y ^ 2 := by
  have hsq : 0 ≤ (c * x - y) ^ 2 := sq_nonneg _
  have hdiv := div_nonneg hsq hc.le
  have halg : (c * x - y) ^ 2 / c = c * x ^ 2 - 2 * x * y + (1 / c) * y ^ 2 := by
    field_simp [hc.ne']
    ring
  linarith

theorem one_step_batch_bound {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ (1 - M.γ) / (4 * (1 + M.γ ^ 2)))
    {B L : ℕ} (hB : 0 < B) (hB_c0 : 4 / M.c₀ ≤ (B : ℝ)) (hL : 0 < L)
    (s : Fin (B + 1) → Fin N) (θ : EuclideanSpace ℝ (Fin d)) :
    unifAvg (fun idx : Fin L → Fin B =>
      ‖M.tdUpdate α B L (fun t => (s t.castSucc, s t.succ)) idx θ - M.thetaStar‖ ^ 2) ≤
      M.rhoBuf α B (Fin.init s) * ‖θ - M.thetaStar‖ ^ 2 + M.uBuf α B L s := by
  haveI : Nonempty (Fin L → Fin B) := ⟨fun _ => ⟨0, hB⟩⟩
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hc0 := M.c₀_pos
  let e : EuclideanSpace ℝ (Fin d) := θ - M.thetaStar
  let buf : Fin B → Fin N × Fin N := fun t => (s t.castSucc, s t.succ)
  let Ahat : (Fin L → Fin B) → EuclideanSpace ℝ (Fin d) :=
    fun idx => (1 / (L : ℝ)) • ∑ j : Fin L, M.A_op (buf (idx j)) e
  let xiHat : (Fin L → Fin B) → EuclideanSpace ℝ (Fin d) :=
    fun idx => (1 / (L : ℝ)) • ∑ j : Fin L, M.ξ_vec (buf (idx j))
  have hpt : ∀ idx : Fin L → Fin B,
      ‖M.tdUpdate α B L buf idx θ - M.thetaStar‖ ^ 2 ≤
        ‖e‖ ^ 2 + 2 * α * @inner ℝ _ _ e (Ahat idx) + 2 * α * @inner ℝ _ _ e (xiHat idx) +
          2 * α ^ 2 * ‖Ahat idx‖ ^ 2 + 2 * α ^ 2 * ‖xiHat idx‖ ^ 2 := by
    intro idx
    rw [M.tdUpdate_sub_thetaStar α B L buf idx θ]
    change ‖e + α • (Ahat idx + xiHat idx)‖ ^ 2 ≤ _
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hα0, mul_pow,
      inner_smul_right, inner_add_right]
    have hnorm_sum : ‖Ahat idx + xiHat idx‖ ^ 2 ≤ 2 * ‖Ahat idx‖ ^ 2 + 2 * ‖xiHat idx‖ ^ 2 := by
      have h1 : ‖Ahat idx + xiHat idx‖ ≤ ‖Ahat idx‖ + ‖xiHat idx‖ := norm_add_le _ _
      nlinarith [norm_nonneg (Ahat idx + xiHat idx), sq_nonneg (‖Ahat idx‖ - ‖xiHat idx‖)]
    nlinarith [sq_nonneg α]
  have havg1 : unifAvg (fun idx : Fin L → Fin B => ‖M.tdUpdate α B L buf idx θ - M.thetaStar‖ ^ 2) ≤
      ‖e‖ ^ 2 + 2 * α * unifAvg (fun idx => @inner ℝ _ _ e (Ahat idx)) +
        2 * α * unifAvg (fun idx => @inner ℝ _ _ e (xiHat idx)) +
        2 * α ^ 2 * unifAvg (fun idx => ‖Ahat idx‖ ^ 2) +
        2 * α ^ 2 * unifAvg (fun idx => ‖xiHat idx‖ ^ 2) := by
    have hle := unifAvg_le hpt
    simp_rw [unifAvg_add, unifAvg_mul_const, unifAvg_const] at hle
    exact hle
  have hAmean : unifAvg (fun idx => @inner ℝ _ _ e (Ahat idx)) = @inner ℝ _ _ e (M.barABuf B s e) := by
    have hinner : ∀ idx : Fin L → Fin B,
        @inner ℝ _ _ e (Ahat idx) =
          (1 / (L : ℝ)) * ∑ j : Fin L, @inner ℝ _ _ e (M.A_op (buf (idx j)) e) := by
      intro idx
      dsimp only [Ahat]
      rw [inner_smul_right, inner_sum]
    simp_rw [hinner]
    rw [unifAvg_batch_mean hB hL (fun b => @inner ℝ _ _ e (M.A_op (buf b) e))]
    unfold barABuf
    rw [inner_smul_right, inner_sum]
  have hXiMean : unifAvg (fun idx => @inner ℝ _ _ e (xiHat idx)) =
      @inner ℝ _ _ e (M.barXiBuf B s) := by
    have hinner : ∀ idx : Fin L → Fin B,
        @inner ℝ _ _ e (xiHat idx) =
          (1 / (L : ℝ)) * ∑ j : Fin L, @inner ℝ _ _ e (M.ξ_vec (buf (idx j))) := by
      intro idx
      dsimp only [xiHat]
      rw [inner_smul_right, inner_sum]
    simp_rw [hinner]
    rw [unifAvg_batch_mean hB hL (fun b => @inner ℝ _ _ e (M.ξ_vec (buf b)))]
    unfold barXiBuf
    rw [inner_smul_right, inner_sum]
  have hAsq : unifAvg (fun idx => ‖Ahat idx‖ ^ 2) ≤
      (1 / (B : ℝ)) * ∑ t : Fin B, ‖M.A_op (buf t) e‖ ^ 2 :=
    unifAvg_batch_sq_le hB hL (fun b => M.A_op (buf b) e)
  have hXiSq : unifAvg (fun idx => ‖xiHat idx‖ ^ 2) ≤
      ‖M.barXiBuf B s‖ ^ 2 + M.M_ξ ^ 2 / (L : ℝ) :=
    unifAvg_batch_var_le hB hL (fun b => M.ξ_vec (buf b)) (fun b => M.norm_ξ_le (buf b))
  have hL2a := M.buffer_linear_telescoping hB s e
  have hL2b := M.buffer_quad_telescoping hB s e
  have hα_lt : α ≤ 1 / 4 := by
    have h1 : 1 - M.γ < 1 := by linarith [M.hγ_pos]
    have h2 : (4 : ℝ) ≤ 4 * (1 + M.γ ^ 2) := by nlinarith [sq_nonneg M.γ]
    have h3 : (1 - M.γ) / (4 * (1 + M.γ ^ 2)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [sq_nonneg M.γ, M.hγ_pos]
    linarith
  have hcoeff_quad : α * (1 - M.γ) ≤ 2 * α * (1 - M.γ) - 4 * α ^ 2 * (1 + M.γ ^ 2) := by
    have hmul : 4 * α * (1 + M.γ ^ 2) ≤ 1 - M.γ := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (1 + M.γ ^ 2))).mp hα1
      linarith
    nlinarith
  have hcoeff_bdry : M.γ + 4 * α * M.γ ^ 2 ≤ 2 := by
    have hγ0 := M.hγ_pos
    have hγ1 := M.hγ_lt
    nlinarith only [hγ0, hγ1, hα0, hα_lt]
  have hquad_nonneg := M.empQuad_nonneg B (Fin.init s) e
  have hmid : unifAvg (fun idx : Fin L → Fin B => ‖M.tdUpdate α B L buf idx θ - M.thetaStar‖ ^ 2) ≤
      (1 + 2 * α / (B : ℝ)) * ‖e‖ ^ 2 - α * (1 - M.γ) * M.empQuad B (Fin.init s) e +
        2 * α * @inner ℝ _ _ e (M.barXiBuf B s) +
        2 * α ^ 2 * ‖M.barXiBuf B s‖ ^ 2 +
        2 * α ^ 2 * M.M_ξ ^ 2 / (L : ℝ) := by
    rw [hAmean, hXiMean] at havg1
    have h1 : 2 * α * @inner ℝ _ _ e (M.barABuf B s e) ≤
        2 * α * (-(1 - M.γ) * M.empQuad B (Fin.init s) e + (M.γ / (2 * (B : ℝ))) * ‖e‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hL2a (by positivity)
    have h2 : 2 * α ^ 2 * unifAvg (fun idx => ‖Ahat idx‖ ^ 2) ≤
        2 * α ^ 2 * (2 * (1 + M.γ ^ 2) * M.empQuad B (Fin.init s) e +
          (2 * M.γ ^ 2 / (B : ℝ)) * ‖e‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (hAsq.trans hL2b) (by positivity)
    have h3 : 2 * α ^ 2 * unifAvg (fun idx => ‖xiHat idx‖ ^ 2) ≤
        2 * α ^ 2 * (‖M.barXiBuf B s‖ ^ 2 + M.M_ξ ^ 2 / (L : ℝ)) :=
      mul_le_mul_of_nonneg_left hXiSq (by positivity)
    have hbdry : (α * (M.γ + 4 * α * M.γ ^ 2) / (B : ℝ)) * ‖e‖ ^ 2 ≤
        (2 * α / (B : ℝ)) * ‖e‖ ^ 2 := by
      have hdiv : α * (M.γ + 4 * α * M.γ ^ 2) / (B : ℝ) ≤ 2 * α / (B : ℝ) := by
        apply div_le_div_of_nonneg_right _ hBpos.le
        nlinarith only [hα0, hcoeff_bdry]
      exact mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)
    have hqstep : -(2 * α * (1 - M.γ) - 4 * α ^ 2 * (1 + M.γ ^ 2)) * M.empQuad B (Fin.init s) e ≤
        -α * (1 - M.γ) * M.empQuad B (Fin.init s) e := by
      nlinarith only [hcoeff_quad, hquad_nonneg]
    have halg : 2 * α * (-(1 - M.γ) * M.empQuad B (Fin.init s) e +
          (M.γ / (2 * (B : ℝ))) * ‖e‖ ^ 2) +
        2 * α ^ 2 * (2 * (1 + M.γ ^ 2) * M.empQuad B (Fin.init s) e +
          (2 * M.γ ^ 2 / (B : ℝ)) * ‖e‖ ^ 2) =
        (α * (M.γ + 4 * α * M.γ ^ 2) / (B : ℝ)) * ‖e‖ ^ 2 -
          (2 * α * (1 - M.γ) - 4 * α ^ 2 * (1 + M.γ ^ 2)) * M.empQuad B (Fin.init s) e := by
      field_simp [hBpos.ne']
      ring
    have halg2 : 2 * α ^ 2 * (‖M.barXiBuf B s‖ ^ 2 + M.M_ξ ^ 2 / (L : ℝ)) =
        2 * α ^ 2 * ‖M.barXiBuf B s‖ ^ 2 + 2 * α ^ 2 * M.M_ξ ^ 2 / (L : ℝ) := by
      ring
    have halg3 : (1 + 2 * α / (B : ℝ)) * ‖e‖ ^ 2 = ‖e‖ ^ 2 + (2 * α / (B : ℝ)) * ‖e‖ ^ 2 := by
      ring
    linarith only [havg1, h1, h2, h3, hbdry, hqstep, halg, halg2, halg3]
  classical
  unfold rhoBuf uBuf aParam bExp
  by_cases hg : M.goodStates B (Fin.init s)
  · simp only [hg, ↓reduceIte, add_zero]
    have hSigma_good := M.empQuad_ge_of_goodStates hB hg e
    have hdrift : -α * (1 - M.γ) * M.empQuad B (Fin.init s) e ≤ -2 * M.c₀ * α * ‖e‖ ^ 2 := by
      have h1γ : 0 < 1 - M.γ := sub_pos.mpr M.hγ_lt
      have hmul := mul_le_mul_of_nonneg_left hSigma_good (mul_nonneg hα0.le h1γ.le)
      have hring : α * (1 - M.γ) * (M.lambdaMin / 2 * ‖e‖ ^ 2) = 2 * M.c₀ * α * ‖e‖ ^ 2 := by
        unfold c₀; ring
      linarith only [hmul, hring]
    have hyoung : 2 * @inner ℝ _ _ e (M.barXiBuf B s) ≤
        M.c₀ * ‖e‖ ^ 2 + (1 / M.c₀) * ‖M.barXiBuf B s‖ ^ 2 := by
      have hcs : @inner ℝ _ _ e (M.barXiBuf B s) ≤ ‖e‖ * ‖M.barXiBuf B s‖ := real_inner_le_norm _ _
      have hw := two_mul_le_weighted_sq (x := ‖e‖) (y := ‖M.barXiBuf B s‖) hc0
      linarith only [hcs, hw]
    have h2B : 2 * α / (B : ℝ) ≤ M.c₀ * α / 2 := by
      have h1 : 4 ≤ M.c₀ * (B : ℝ) := by
        have h2 := (div_le_iff₀ hc0).mp hB_c0
        linarith only [h2]
      rw [div_le_iff₀ hBpos]
      nlinarith only [h1, hα0]
    have hyoung_α : 2 * α * @inner ℝ _ _ e (M.barXiBuf B s) ≤
        M.c₀ * α * ‖e‖ ^ 2 + (α / M.c₀) * ‖M.barXiBuf B s‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hyoung hα0.le
      have hring : α * (M.c₀ * ‖e‖ ^ 2 + 1 / M.c₀ * ‖M.barXiBuf B s‖ ^ 2) =
          M.c₀ * α * ‖e‖ ^ 2 + α / M.c₀ * ‖M.barXiBuf B s‖ ^ 2 := by ring
      linarith only [h1, hring]
    have h2Be : (2 * α / (B : ℝ)) * ‖e‖ ^ 2 ≤ (M.c₀ * α / 2) * ‖e‖ ^ 2 :=
      mul_le_mul_of_nonneg_right h2B (sq_nonneg _)
    have halg_e : (1 + 2 * α / (B : ℝ)) * ‖e‖ ^ 2 = ‖e‖ ^ 2 + (2 * α / (B : ℝ)) * ‖e‖ ^ 2 := by
      ring
    have halg_r : (1 - M.c₀ * α / 2) * ‖e‖ ^ 2 = ‖e‖ ^ 2 - (M.c₀ * α / 2) * ‖e‖ ^ 2 := by
      ring
    have halg_x : (α / M.c₀ + 2 * α ^ 2) * ‖M.barXiBuf B s‖ ^ 2 =
        (α / M.c₀) * ‖M.barXiBuf B s‖ ^ 2 + 2 * α ^ 2 * ‖M.barXiBuf B s‖ ^ 2 := by ring
    change unifAvg (fun idx : Fin L → Fin B => ‖M.tdUpdate α B L buf idx θ - M.thetaStar‖ ^ 2) ≤
      (1 - M.c₀ * α / 2) * ‖e‖ ^ 2 +
        ((α / M.c₀ + 2 * α ^ 2) * ‖M.barXiBuf B s‖ ^ 2 + 2 * α ^ 2 * M.M_ξ ^ 2 / (L : ℝ))
    linarith only [hmid, hdrift, hyoung_α, h2Be, halg_e, halg_r, halg_x]
  · simp only [hg, ↓reduceIte]
    have hdrop : -α * (1 - M.γ) * M.empQuad B (Fin.init s) e ≤ 0 := by
      have h1γ : 0 < 1 - M.γ := sub_pos.mpr M.hγ_lt
      have hpos : 0 ≤ α * (1 - M.γ) * M.empQuad B (Fin.init s) e :=
        mul_nonneg (mul_nonneg hα0.le h1γ.le) hquad_nonneg
      linarith only [hpos]
    have hyoung : 2 * @inner ℝ _ _ e (M.barXiBuf B s) ≤
        (1 / (B : ℝ)) * ‖e‖ ^ 2 + (B : ℝ) * ‖M.barXiBuf B s‖ ^ 2 := by
      have hcs : @inner ℝ _ _ e (M.barXiBuf B s) ≤ ‖e‖ * ‖M.barXiBuf B s‖ := real_inner_le_norm _ _
      have hw := two_mul_le_weighted_sq (c := 1 / (B : ℝ)) (x := ‖e‖) (y := ‖M.barXiBuf B s‖)
        (by positivity)
      have hinv : 1 / (1 / (B : ℝ)) = (B : ℝ) := one_div_one_div _
      rw [hinv] at hw
      linarith only [hcs, hw]
    have hyoung_α : 2 * α * @inner ℝ _ _ e (M.barXiBuf B s) ≤
        (α / (B : ℝ)) * ‖e‖ ^ 2 + α * (B : ℝ) * ‖M.barXiBuf B s‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hyoung hα0.le
      have hring : α * (1 / (B : ℝ) * ‖e‖ ^ 2 + (B : ℝ) * ‖M.barXiBuf B s‖ ^ 2) =
          α / (B : ℝ) * ‖e‖ ^ 2 + α * (B : ℝ) * ‖M.barXiBuf B s‖ ^ 2 := by ring
      linarith only [h1, hring]
    have hxi_sq : ‖M.barXiBuf B s‖ ^ 2 ≤ M.M_ξ ^ 2 := by
      have hb := M.norm_barXiBuf_le hB s
      nlinarith only [hb, norm_nonneg (M.barXiBuf B s)]
    have hxi_extra : 0 ≤ (α / M.c₀ + 2 * α ^ 2) * ‖M.barXiBuf B s‖ ^ 2 := by positivity
    have hxi_bad : α * ((B : ℝ) + 2 * α) * ‖M.barXiBuf B s‖ ^ 2 ≤
        α * ((B : ℝ) + 2 * α) * M.M_ξ ^ 2 :=
      mul_le_mul_of_nonneg_left hxi_sq (by positivity)
    have halg_b1 : (1 + 2 * α / (B : ℝ)) * ‖e‖ ^ 2 + (α / (B : ℝ)) * ‖e‖ ^ 2 =
        (1 + 3 * α / (B : ℝ)) * ‖e‖ ^ 2 := by ring
    have halg_b2 : α * (B : ℝ) * ‖M.barXiBuf B s‖ ^ 2 + 2 * α ^ 2 * ‖M.barXiBuf B s‖ ^ 2 =
        α * ((B : ℝ) + 2 * α) * ‖M.barXiBuf B s‖ ^ 2 := by ring
    change unifAvg (fun idx : Fin L → Fin B => ‖M.tdUpdate α B L buf idx θ - M.thetaStar‖ ^ 2) ≤
      (1 + 3 * α / (B : ℝ)) * ‖e‖ ^ 2 +
        ((α / M.c₀ + 2 * α ^ 2) * ‖M.barXiBuf B s‖ ^ 2 +
          α * ((B : ℝ) + 2 * α) * M.M_ξ ^ 2 + 2 * α ^ 2 * M.M_ξ ^ 2 / (L : ℝ))
    linarith only [hmid, hdrop, hyoung_α, hxi_extra, hxi_bad, halg_b1, halg_b2]

def batchSnocEquiv (k B L : ℕ) :
    (Fin k → Fin L → Fin B) × (Fin L → Fin B) ≃ (Fin (k + 1) → Fin L → Fin B) where
  toFun p m := if h : m.val < k then p.1 ⟨m.val, h⟩ else p.2
  invFun I := (fun m => I m.castSucc, I (Fin.last k))
  left_inv p := by
    rcases p with ⟨I_prev, idx⟩
    apply Prod.ext
    · funext m
      simp [m.isLt]
    · simp
  right_inv I := by
    funext m
    by_cases h : m.val < k
    · simp only [h, ↓reduceDIte]
      exact congrArg I (Fin.ext rfl)
    · simp only [h, ↓reduceDIte]
      exact congrArg I (Fin.ext (by dsimp; omega))

def winStates {T : ℕ} (B j : ℕ) (h : j + B ≤ T) (ω : Fin (T + 1) → Fin N) : Fin B → Fin N :=
  fun t => ω ⟨j + 1 + t.val, by omega⟩

def winBuf {T : ℕ} (B j : ℕ) (h : j + B + 1 ≤ T) (ω : Fin (T + 1) → Fin N) :
    Fin (B + 1) → Fin N :=
  fun t => ω ⟨j + 1 + t.val, by omega⟩

lemma condSqErr_zero (θ₀ : EuclideanSpace ℝ (Fin d)) (α : ℝ) (B L : ℕ)
    (ω : Fin (0 + B + 1) → Fin N) :
    M.condSqErr θ₀ α B L 0 ω = ‖θ₀ - M.thetaStar‖ ^ 2 := by
  unfold condSqErr thetaFin
  exact unifAvg_const _

theorem condSqErr_step (θ₀ : EuclideanSpace ℝ (Fin d)) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ (1 - M.γ) / (4 * (1 + M.γ ^ 2)))
    {B L : ℕ} (hB : 0 < B) (hB_c0 : 4 / M.c₀ ≤ (B : ℝ)) (hL : 0 < L)
    (k : ℕ) (ω : Fin (k + 1 + B + 1) → Fin N) :
    M.condSqErr θ₀ α B L (k + 1) ω ≤
      M.rhoBuf α B (winStates B k (by omega) ω) *
        M.condSqErr θ₀ α B L k (fun i => ω ⟨i.val, by omega⟩) +
      M.uBuf α B L (winBuf B k (by omega) ω) := by
  haveI : Nonempty (Fin k → Fin L → Fin B) := ⟨fun _ _ => ⟨0, hB⟩⟩
  unfold condSqErr
  rw [← unifAvg_equiv (batchSnocEquiv k B L)]
  rw [unifAvg_prod]
  let s : Fin (B + 1) → Fin N := winBuf B k (by omega) ω
  have hinit : Fin.init s = winStates B k (by omega) ω := by
    funext t; rfl
  have hinner : ∀ I_prev : Fin k → Fin L → Fin B,
      unifAvg (fun idx : Fin L → Fin B =>
        ‖M.thetaFin θ₀ α B L (k + 1) ω (batchSnocEquiv k B L (I_prev, idx)) - M.thetaStar‖ ^ 2) ≤
        M.rhoBuf α B (winStates B k (by omega) ω) *
          ‖M.thetaFin θ₀ α B L k (fun i => ω ⟨i.val, by omega⟩) I_prev - M.thetaStar‖ ^ 2 +
        M.uBuf α B L s := by
    intro I_prev
    have hfun : (fun idx : Fin L → Fin B =>
        ‖M.thetaFin θ₀ α B L (k + 1) ω (batchSnocEquiv k B L (I_prev, idx)) - M.thetaStar‖ ^ 2) =
      (fun idx : Fin L → Fin B =>
        ‖M.tdUpdate α B L (fun t => (s t.castSucc, s t.succ)) idx
          (M.thetaFin θ₀ α B L k (fun i => ω ⟨i.val, by omega⟩) I_prev) - M.thetaStar‖ ^ 2) := by
      funext idx
      simp only [thetaFin]
      have hcast : (fun m : Fin k => batchSnocEquiv k B L (I_prev, idx) m.castSucc) = I_prev := by
        funext m
        simp [batchSnocEquiv, m.isLt]
      have hlast : batchSnocEquiv k B L (I_prev, idx) (Fin.last k) = idx := by
        simp [batchSnocEquiv]
      rw [hcast, hlast]
      rfl
    rw [hfun, ← hinit]
    exact M.one_step_batch_bound hα0 hα1 hB hB_c0 hL s _
  have havg := unifAvg_le hinner
  rw [unifAvg_add, unifAvg_mul_const, unifAvg_const] at havg
  exact havg

theorem condSqErr_unroll (θ₀ : EuclideanSpace ℝ (Fin d)) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ (1 - M.γ) / (4 * (1 + M.γ ^ 2)))
    (hα2 : α ≤ 1 / (2 * M.c₀))
    {B L : ℕ} (hB : 0 < B) (hB_c0 : 4 / M.c₀ ≤ (B : ℝ)) (hL : 0 < L)
    (k : ℕ) (ω : Fin (k + B + 1) → Fin N) :
    M.condSqErr θ₀ α B L k ω ≤
      (∏ j ∈ Finset.range k,
        if hj : j < k then M.rhoBuf α B (winStates B j (by omega) ω) else 1) *
        ‖θ₀ - M.thetaStar‖ ^ 2 +
      ∑ m ∈ Finset.range k,
        (∏ j ∈ Finset.Ico (m + 1) k,
          if hj : j < k then M.rhoBuf α B (winStates B j (by omega) ω) else 1) *
        (if hm : m < k then M.uBuf α B L (winBuf B m (by omega) ω) else 0) := by
  let V : ℕ → ℝ := fun m =>
    if hm : m ≤ k then M.condSqErr θ₀ α B L m (fun i => ω ⟨i.val, by omega⟩) else 0
  let ρ : ℕ → ℝ := fun j =>
    if hj : j < k then M.rhoBuf α B (winStates B j (by omega) ω) else 1
  let u : ℕ → ℝ := fun m =>
    if hm : m < k then M.uBuf α B L (winBuf B m (by omega) ω) else 0
  have hV0 : V 0 = ‖θ₀ - M.thetaStar‖ ^ 2 := by
    simp only [V, Nat.zero_le, ↓reduceDIte]
    exact M.condSqErr_zero θ₀ α B L _
  have hVk : V k = M.condSqErr θ₀ α B L k ω := by
    simp only [V, le_refl, ↓reduceDIte, Fin.eta]
  have hρ : ∀ m < k, 0 ≤ ρ m := by
    intro m hm
    simp only [ρ, hm, ↓reduceDIte]
    exact M.rhoBuf_nonneg hα0 hα2 B _
  have hstep : ∀ m < k, V (m + 1) ≤ ρ m * V m + u m := by
    intro m hm
    have hm1 : m + 1 ≤ k := Nat.succ_le_of_lt hm
    have hm0 : m ≤ k := Nat.le_of_lt hm
    simp only [V, ρ, u, hm, hm1, hm0, ↓reduceDIte]
    exact M.condSqErr_step θ₀ hα0 hα1 hB hB_c0 hL m (fun i => ω ⟨i.val, by omega⟩)
  have hunroll := unroll_scalar_recursion V ρ u k hρ hstep
  rwa [hVk, hV0] at hunroll

theorem expectedSqError_unroll (θ₀ : EuclideanSpace ℝ (Fin d)) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ (1 - M.γ) / (4 * (1 + M.γ ^ 2)))
    (hα2 : α ≤ 1 / (2 * M.c₀))
    {B L : ℕ} (hB : 0 < B) (hB_c0 : 4 / M.c₀ ≤ (B : ℝ)) (hL : 0 < L) (k : ℕ) :
    M.expectedSqError θ₀ α B L k ≤
      ‖θ₀ - M.thetaStar‖ ^ 2 *
        M.pathExp M.π (k + B)
          (fun ω => ∏ j ∈ Finset.range k,
            if hj : j < k then M.rhoBuf α B (winStates B j (by omega) ω) else 1) +
      ∑ m ∈ Finset.range k,
        M.pathExp M.π (k + B)
          (fun ω =>
            (∏ j ∈ Finset.Ico (m + 1) k,
              if hj : j < k then M.rhoBuf α B (winStates B j (by omega) ω) else 1) *
            (if hm : m < k then M.uBuf α B L (winBuf B m (by omega) ω) else 0)) := by
  unfold expectedSqError
  have h1 := M.pathExp_mono M.hπ_nonneg (k + B)
    (fun ω => M.condSqErr_unroll θ₀ hα0 hα1 hα2 hB hB_c0 hL k ω)
  rw [M.pathExp_add] at h1
  have hfirst : M.pathExp M.π (k + B)
      (fun ω => (∏ j ∈ Finset.range k,
        if hj : j < k then M.rhoBuf α B (winStates B j (by omega) ω) else 1) *
        ‖θ₀ - M.thetaStar‖ ^ 2) =
      ‖θ₀ - M.thetaStar‖ ^ 2 * M.pathExp M.π (k + B)
        (fun ω => ∏ j ∈ Finset.range k,
          if hj : j < k then M.rhoBuf α B (winStates B j (by omega) ω) else 1) := by
    rw [← M.pathExp_mul_const]
    unfold pathExp
    refine Finset.sum_congr rfl fun ω _ => by ring
  have hsecond : M.pathExp M.π (k + B)
      (fun ω => ∑ m ∈ Finset.range k,
        (∏ j ∈ Finset.Ico (m + 1) k,
          if hj : j < k then M.rhoBuf α B (winStates B j (by omega) ω) else 1) *
        (if hm : m < k then M.uBuf α B L (winBuf B m (by omega) ω) else 0)) =
      ∑ m ∈ Finset.range k, M.pathExp M.π (k + B)
        (fun ω =>
          (∏ j ∈ Finset.Ico (m + 1) k,
            if hj : j < k then M.rhoBuf α B (winStates B j (by omega) ω) else 1) *
          (if hm : m < k then M.uBuf α B L (winBuf B m (by omega) ω) else 0)) := by
    unfold pathExp
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hfirst, hsecond] at h1
  exact h1

-- Section 5: Lemma 4 (Doeblin L1 contraction and uniform exponential concentration).

lemma doeblin_l1_contraction (Q : Matrix (Fin N) (Fin N) ℝ)
    (hQ_row : ∀ x, ∑ y, Q x y = 1) (π : Fin N → ℝ) (hπ_sum : ∑ y, π y = 1)
    {δ : ℝ} (hδ : ∀ x y, δ * π y ≤ Q x y)
    (μ ν : Fin N → ℝ) (hsum : ∑ x, μ x = ∑ x, ν x) :
    ∑ y : Fin N, |∑ x : Fin N, (μ x - ν x) * Q x y| ≤
      (1 - δ) * ∑ x : Fin N, |μ x - ν x| := by
  let R : Fin N → Fin N → ℝ := fun x y => Q x y - δ * π y
  have hR_nonneg : ∀ x y, 0 ≤ R x y := fun x y => sub_nonneg.mpr (hδ x y)
  have hR_row : ∀ x, ∑ y : Fin N, R x y = 1 - δ := by
    intro x
    simp only [R, Finset.sum_sub_distrib, hQ_row x, ← Finset.mul_sum, hπ_sum, mul_one]
  have hsub_zero : ∑ x : Fin N, (μ x - ν x) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, sub_self]
  have hshift : ∀ y : Fin N,
      ∑ x : Fin N, (μ x - ν x) * Q x y = ∑ x : Fin N, (μ x - ν x) * R x y := by
    intro y
    have hzero : ∑ x : Fin N, (μ x - ν x) * (δ * π y) = 0 := by
      rw [← Finset.sum_mul, hsub_zero, zero_mul]
    have hsplit : ∑ x : Fin N, (μ x - ν x) * Q x y =
        (∑ x : Fin N, (μ x - ν x) * R x y) + ∑ x : Fin N, (μ x - ν x) * (δ * π y) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by dsimp only [R]; ring
    rw [hsplit, hzero, add_zero]
  calc ∑ y : Fin N, |∑ x : Fin N, (μ x - ν x) * Q x y|
      = ∑ y : Fin N, |∑ x : Fin N, (μ x - ν x) * R x y| := by simp_rw [hshift]
    _ ≤ ∑ y : Fin N, ∑ x : Fin N, |(μ x - ν x) * R x y| :=
        Finset.sum_le_sum fun y _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y : Fin N, ∑ x : Fin N, |μ x - ν x| * R x y := by
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
        rw [abs_mul, abs_of_nonneg (hR_nonneg x y)]
    _ = ∑ x : Fin N, |μ x - ν x| * ∑ y : Fin N, R x y := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    _ = (1 - δ) * ∑ x : Fin N, |μ x - ν x| := by
        simp_rw [hR_row]
        rw [← Finset.sum_mul, mul_comm]

lemma stochastic_l1_nonexpansive (Q : Matrix (Fin N) (Fin N) ℝ)
    (hQ_nonneg : ∀ x y, 0 ≤ Q x y) (hQ_row : ∀ x, ∑ y, Q x y = 1)
    (μ ν : Fin N → ℝ) :
    ∑ y : Fin N, |∑ x : Fin N, (μ x - ν x) * Q x y| ≤ ∑ x : Fin N, |μ x - ν x| := by
  calc ∑ y : Fin N, |∑ x : Fin N, (μ x - ν x) * Q x y|
      ≤ ∑ y : Fin N, ∑ x : Fin N, |(μ x - ν x) * Q x y| :=
        Finset.sum_le_sum fun y _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y : Fin N, ∑ x : Fin N, |μ x - ν x| * Q x y := by
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
        rw [abs_mul, abs_of_nonneg (hQ_nonneg x y)]
    _ = ∑ x : Fin N, |μ x - ν x| * ∑ y : Fin N, Q x y := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ x : Fin N, |μ x - ν x| := by simp [hQ_row]

lemma doeblin_l1_iter {r : ℕ} {δ : ℝ} (hδ : ∀ x y, δ * M.π y ≤ (M.P ^ r) x y)
    (x : Fin N) (k : ℕ) :
    ∑ y : Fin N, |(M.P ^ (k * r)) x y - M.π y| ≤ 2 * (1 - δ) ^ k := by
  have hδ_le : δ ≤ 1 := by
    have hsum : ∑ y : Fin N, δ * M.π y ≤ ∑ y : Fin N, (M.P ^ r) x y :=
      Finset.sum_le_sum fun y _ => hδ x y
    rw [← Finset.mul_sum, M.hπ_sum, mul_one, M.P_pow_rowSum r x] at hsum
    exact hsum
  induction k with
  | zero =>
    simp only [Nat.zero_mul, pow_zero, mul_one, Matrix.one_apply]
    calc ∑ y : Fin N, |(if x = y then (1 : ℝ) else 0) - M.π y|
        ≤ ∑ y : Fin N, ((if x = y then (1 : ℝ) else 0) + M.π y) := by
          refine Finset.sum_le_sum fun y _ => ?_
          have h1 : 0 ≤ (if x = y then (1 : ℝ) else 0) := by split_ifs <;> norm_num
          have h2 : 0 ≤ M.π y := M.hπ_nonneg y
          calc |(if x = y then (1 : ℝ) else 0) - M.π y|
              ≤ |if x = y then (1 : ℝ) else 0| + |M.π y| := abs_sub _ _
            _ = (if x = y then (1 : ℝ) else 0) + M.π y := by
                rw [abs_of_nonneg h1, abs_of_nonneg h2]
      _ = (∑ y : Fin N, if x = y then (1 : ℝ) else 0) + ∑ y : Fin N, M.π y :=
          Finset.sum_add_distrib
      _ = 2 := by
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, M.hπ_sum]
          norm_num
  | succ k ih =>
    have hpow : (k + 1) * r = k * r + r := by ring
    rw [hpow]
    have hrepr : ∀ y : Fin N,
        (M.P ^ (k * r + r)) x y - M.π y =
          ∑ z : Fin N, ((M.P ^ (k * r)) x z - M.π z) * (M.P ^ r) z y := by
      intro y
      rw [pow_add, Matrix.mul_apply, ← M.π_stat_pow r y]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => by ring
    simp_rw [hrepr]
    have hsum_eq : ∑ z : Fin N, (M.P ^ (k * r)) x z = ∑ z : Fin N, M.π z := by
      rw [M.P_pow_rowSum, M.hπ_sum]
    have hstep := doeblin_l1_contraction (M.P ^ r) (M.P_pow_rowSum r) M.π M.hπ_sum hδ
      (fun z => (M.P ^ (k * r)) x z) M.π hsum_eq
    have hnonneg : 0 ≤ 1 - δ := sub_nonneg.mpr hδ_le
    calc ∑ y : Fin N, |∑ z : Fin N, ((M.P ^ (k * r)) x z - M.π z) * (M.P ^ r) z y|
        ≤ (1 - δ) * ∑ z : Fin N, |(M.P ^ (k * r)) x z - M.π z| := hstep
      _ ≤ (1 - δ) * (2 * (1 - δ) ^ k) := mul_le_mul_of_nonneg_left ih hnonneg
      _ = 2 * (1 - δ) ^ (k + 1) := by rw [pow_succ]; ring

lemma exists_m0 :
    ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ x s : Fin N, |(M.P ^ m₀) x s - M.π s| ≤ M.π s / 4 := by
  obtain ⟨r, hr_pos, hr⟩ := M.primitive
  have hne : (Finset.univ : Finset (Fin N × Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨(⟨0, M.hN⟩, ⟨0, M.hN⟩)⟩
  let δ : ℝ := Finset.univ.inf' hne (fun p : Fin N × Fin N => (M.P ^ r) p.1 p.2 / M.π p.2)
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_inf'_iff]
    intro p _
    exact div_pos (hr p.1 p.2) (M.π_pos p.2)
  have hδ_le_mat : ∀ x y : Fin N, δ * M.π y ≤ (M.P ^ r) x y := by
    intro x y
    have h1 : δ ≤ (M.P ^ r) x y / M.π y :=
      Finset.inf'_le (fun p : Fin N × Fin N => (M.P ^ r) p.1 p.2 / M.π p.2)
        (Finset.mem_univ (x, y))
    exact (le_div_iff₀ (M.π_pos y)).mp h1
  have hδ_le_one : δ ≤ 1 := by
    have hsum : ∑ y : Fin N, δ * M.π y ≤ ∑ y : Fin N, (M.P ^ r) ⟨0, M.hN⟩ y :=
      Finset.sum_le_sum fun y _ => hδ_le_mat ⟨0, M.hN⟩ y
    rw [← Finset.mul_sum, M.hπ_sum, mul_one, M.P_pow_rowSum r ⟨0, M.hN⟩] at hsum
    exact hsum
  have h1δ_nonneg : 0 ≤ 1 - δ := sub_nonneg.mpr hδ_le_one
  have h1δ_lt : 1 - δ < 1 := by linarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos M.πMin_pos (by norm_num : (0 : ℝ) < 8)) h1δ_lt
  refine ⟨(k + 1) * r, Nat.mul_pos (Nat.succ_pos k) hr_pos, fun x s => ?_⟩
  have hl1 := M.doeblin_l1_iter hδ_le_mat x (k + 1)
  have hpow_le : (1 - δ) ^ (k + 1) ≤ (1 - δ) ^ k := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg h1δ_nonneg k) h1δ_lt.le
  have hsingle : |(M.P ^ ((k + 1) * r)) x s - M.π s| ≤
      ∑ y : Fin N, |(M.P ^ ((k + 1) * r)) x y - M.π y| :=
    Finset.single_le_sum (f := fun y => |(M.P ^ ((k + 1) * r)) x y - M.π y|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ s)
  have hπmin : M.πMin ≤ M.π s := M.πMin_le s
  linarith

def m0 : ℕ := Classical.choose M.exists_m0

lemma m0_pos : 0 < M.m0 := (Classical.choose_spec M.exists_m0).1

lemma m0_abs_le (x s : Fin N) : |(M.P ^ M.m0) x s - M.π s| ≤ M.π s / 4 :=
  (Classical.choose_spec M.exists_m0).2 x s

lemma m0_ge (x s : Fin N) : (3 / 4) * M.π s ≤ (M.P ^ M.m0) x s := by
  have h := M.m0_abs_le x s
  rw [abs_le] at h
  linarith

def kappa : ℝ := (4 : ℝ) ^ (-(1 : ℝ) / (M.m0 : ℝ))

lemma kappa_pos : 0 < M.kappa := Real.rpow_pos_of_pos (by norm_num) _

lemma kappa_lt_one : M.kappa < 1 := by
  unfold kappa
  have hm0 : (0 : ℝ) < (M.m0 : ℝ) := Nat.cast_pos.mpr M.m0_pos
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by exact div_neg_of_neg_of_pos (by norm_num) hm0)

lemma doeblin_geom_decay (t : ℕ) (x : Fin N) :
    ∑ y : Fin N, |(M.P ^ t) x y - M.π y| ≤ 8 * M.kappa ^ t := by
  let q := t / M.m0
  let r := t % M.m0
  have ht_eq : t = q * M.m0 + r := by
    have hdiv := Nat.div_add_mod t M.m0
    rw [Nat.mul_comm] at hdiv
    exact hdiv.symm
  have hr_lt : r < M.m0 := Nat.mod_lt t M.m0_pos
  have hrepr : ∀ y : Fin N,
      (M.P ^ (q * M.m0 + r)) x y - M.π y =
        ∑ z : Fin N, ((M.P ^ (q * M.m0)) x z - M.π z) * (M.P ^ r) z y := by
    intro y
    rw [pow_add, Matrix.mul_apply, ← M.π_stat_pow r y, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => by ring
  have hsum_eq : ∑ z : Fin N, (M.P ^ (q * M.m0)) x z = ∑ z : Fin N, M.π z := by
    rw [M.P_pow_rowSum, M.hπ_sum]
  have h1 : ∑ y : Fin N, |(M.P ^ t) x y - M.π y| ≤
      ∑ z : Fin N, |(M.P ^ (q * M.m0)) x z - M.π z| := by
    rw [ht_eq]
    simp_rw [hrepr]
    exact stochastic_l1_nonexpansive (M.P ^ r) (M.P_pow_nonneg r) (M.P_pow_rowSum r)
      (fun z => (M.P ^ (q * M.m0)) x z) M.π
  have h2 : ∑ z : Fin N, |(M.P ^ (q * M.m0)) x z - M.π z| ≤ 2 * (1 / 4 : ℝ) ^ q := by
    have h := M.doeblin_l1_iter (r := M.m0) (δ := 3 / 4) M.m0_ge x q
    norm_num at h
    exact h
  have h3 : 2 * (1 / 4 : ℝ) ^ q ≤ 8 * M.kappa ^ t := by
    have hm0 : (0 : ℝ) < (M.m0 : ℝ) := Nat.cast_pos.mpr M.m0_pos
    have hkappa_pow : M.kappa ^ t = (4 : ℝ) ^ (-(t : ℝ) / (M.m0 : ℝ)) := by
      unfold kappa
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
      congr 1
      ring
    have hlhs : 2 * (1 / 4 : ℝ) ^ q = 8 * (4 : ℝ) ^ (-((q : ℝ) + 1)) := by
      have h4inv : (4 : ℝ) ^ (-((q : ℝ) + 1)) = (4 : ℝ)⁻¹ * ((4 : ℝ)⁻¹) ^ q := by
        rw [neg_add, Real.rpow_add (by norm_num : (0 : ℝ) < 4),
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), Real.rpow_natCast,
          Real.rpow_neg_one, inv_pow]
        ring
      rw [h4inv]
      ring
    have hexp : -((q : ℝ) + 1) ≤ -(t : ℝ) / (M.m0 : ℝ) := by
      have hnat : t ≤ (q + 1) * M.m0 := by
        have : q * M.m0 + r < q * M.m0 + M.m0 := Nat.add_lt_add_left hr_lt _
        linarith [ht_eq]
      have hreal : (t : ℝ) ≤ ((q : ℝ) + 1) * (M.m0 : ℝ) := by exact_mod_cast hnat
      have hdiv : (t : ℝ) / (M.m0 : ℝ) ≤ (q : ℝ) + 1 := (div_le_iff₀ hm0).mpr hreal
      rw [neg_div]
      linarith
    rw [hlhs, hkappa_pow]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp) (by norm_num)
  exact h1.trans (h2.trans h3)

-- Subsequence Hoeffding peeling along m0-spaced states.

lemma pathExp_congr_horizon (μ : Fin N → ℝ) {T₁ T₂ : ℕ} (hT : T₁ = T₂)
    (f₁ : (Fin (T₁ + 1) → Fin N) → ℝ) (f₂ : (Fin (T₂ + 1) → Fin N) → ℝ)
    (hf : ∀ ω : Fin (T₁ + 1) → Fin N, f₁ ω = f₂ (fun i => ω ⟨i.val, by omega⟩)) :
    M.pathExp μ T₁ f₁ = M.pathExp μ T₂ f₂ := by
  subst hT
  unfold pathExp
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [hf ω]

lemma subseq_idx_lt (start n m : ℕ) (i : Fin n) :
    start + (i.val + 1) * m < start + n * m + 1 := by
  have h1 : (i.val + 1) * m ≤ n * m := Nat.mul_le_mul_right m i.isLt
  omega

lemma subseq_hoeffding_peel (x s : Fin N) (start n : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    M.pathExp (dirac x) (start + n * M.m0)
      (fun ω => Real.exp (lam * ∑ i : Fin n,
        ((3 / 4) * M.π s -
          (if ω ⟨start + (i.val + 1) * M.m0, subseq_idx_lt start n M.m0 i⟩ = s then (1 : ℝ) else 0)))) ≤
      Real.exp ((lam ^ 2 / 8) * (n : ℝ)) := by
  let μs : ℝ := (3 / 4) * M.π s
  have hμs0 : 0 < μs := mul_pos (by norm_num) (M.π_pos s)
  have hμs1 : μs < 1 := by dsimp only [μs]; linarith [M.π_le_one s]
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero,
      Real.exp_zero, Nat.cast_zero]
    rw [M.pathExp_const, sum_dirac, mul_one]
  | succ n ih =>
    have hsplit_eq : start + (n + 1) * M.m0 = (start + n * M.m0) + M.m0 := by ring
    have hidx_split : ∀ i : Fin (n + 1),
        start + (i.val + 1) * M.m0 < (start + n * M.m0) + M.m0 + 1 := fun i => by
      have := subseq_idx_lt start (n + 1) M.m0 i
      omega
    change M.pathExp (dirac x) (start + (n + 1) * M.m0)
      (fun ω => Real.exp (lam * ∑ i : Fin (n + 1),
        (μs - (if ω ⟨start + (i.val + 1) * M.m0, subseq_idx_lt start (n + 1) M.m0 i⟩ = s then (1 : ℝ) else 0)))) ≤ _
    have hcast_eq :
        M.pathExp (dirac x) (start + (n + 1) * M.m0)
          (fun ω => Real.exp (lam * ∑ i : Fin (n + 1),
            (μs - (if ω ⟨start + (i.val + 1) * M.m0, subseq_idx_lt start (n + 1) M.m0 i⟩ = s then (1 : ℝ) else 0)))) =
        M.pathExp (dirac x) ((start + n * M.m0) + M.m0)
          (fun ω => Real.exp (lam * ∑ i : Fin (n + 1),
            (μs - (if ω ⟨start + (i.val + 1) * M.m0, hidx_split i⟩ = s then (1 : ℝ) else 0)))) :=
      M.pathExp_congr_horizon (dirac x) hsplit_eq _ _ (fun _ => rfl)
    rw [hcast_eq, M.pathExp_split (dirac x) (start + n * M.m0) M.m0]
    have hinner : ∀ ω₁ : Fin (start + n * M.m0 + 1) → Fin N,
        ∑ tail : Fin M.m0 → Fin N,
          M.tailProb (ω₁ (Fin.last (start + n * M.m0))) M.m0 tail *
            Real.exp (lam * ∑ i : Fin (n + 1),
              (μs - (if concatPath (start + n * M.m0) M.m0 ω₁ tail
                  ⟨start + (i.val + 1) * M.m0, hidx_split i⟩ = s then (1 : ℝ) else 0))) ≤
          Real.exp (lam * ∑ i : Fin n,
              (μs - (if ω₁ ⟨start + (i.val + 1) * M.m0, subseq_idx_lt start n M.m0 i⟩ = s then (1 : ℝ) else 0))) *
            Real.exp (lam ^ 2 / 8) := by
      intro ω₁
      set z := ω₁ (Fin.last (start + n * M.m0))
      set pref := Real.exp (lam * ∑ i : Fin n,
        (μs - (if ω₁ ⟨start + (i.val + 1) * M.m0, subseq_idx_lt start n M.m0 i⟩ = s then (1 : ℝ) else 0)))
      have hfactor : ∀ tail : Fin M.m0 → Fin N,
          Real.exp (lam * ∑ i : Fin (n + 1),
            (μs - (if concatPath (start + n * M.m0) M.m0 ω₁ tail
                ⟨start + (i.val + 1) * M.m0, hidx_split i⟩ = s then (1 : ℝ) else 0))) =
          pref * Real.exp (lam * (μs - (if consState z tail (Fin.last M.m0) = s then (1 : ℝ) else 0))) := by
        intro tail
        rw [Fin.sum_univ_castSucc, mul_add, Real.exp_add]
        congr 1
        · dsimp only [pref]
          congr 2
          refine Finset.sum_congr rfl fun i _ => ?_
          have hle : start + (i.val + 1) * M.m0 ≤ start + n * M.m0 := by
            have hi : (i.val + 1) * M.m0 ≤ n * M.m0 := Nat.mul_le_mul_right M.m0 i.isLt
            omega
          simp only [Fin.coe_castSucc, concatPath, hle, ↓reduceDIte]
        · have hgt : ¬ (start + (n + 1) * M.m0 ≤ start + n * M.m0) := by
            have hm0 := M.m0_pos
            rw [Nat.add_mul, one_mul]
            omega
          have hlast_eq : concatPath (start + n * M.m0) M.m0 ω₁ tail
              ⟨start + (n + 1) * M.m0, hidx_split (Fin.last n)⟩ = consState z tail (Fin.last M.m0) := by
            simp only [concatPath, hgt, ↓reduceDIte]
            have hm0 := M.m0_pos
            have hcons : consState z tail (Fin.last M.m0) = tail ⟨M.m0 - 1, by omega⟩ := by
              simp [consState, hm0.ne']
            rw [hcons]
            exact congrArg tail (Fin.ext (by dsimp; omega))
          simp only [Fin.val_last, hlast_eq]
      simp_rw [hfactor]
      have hpull : ∑ tail : Fin M.m0 → Fin N,
          M.tailProb z M.m0 tail *
            (pref * Real.exp (lam * (μs - (if consState z tail (Fin.last M.m0) = s then (1 : ℝ) else 0)))) =
          pref * ∑ tail : Fin M.m0 → Fin N,
            M.tailProb z M.m0 tail *
              Real.exp (lam * (μs - (if consState z tail (Fin.last M.m0) = s then (1 : ℝ) else 0))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun tail _ => by ring
      rw [hpull, M.tailProb_marginal z M.m0 (fun y => Real.exp (lam * (μs - (if y = s then (1 : ℝ) else 0))))]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      have hbern : ∑ y : Fin N, (M.P ^ M.m0) z y *
          Real.exp (lam * (μs - (if y = s then (1 : ℝ) else 0))) =
          Real.exp (lam * μs) * (1 - (M.P ^ M.m0) z s * (1 - Real.exp (-lam))) := by
        have hsplit : ∀ y : Fin N,
            (M.P ^ M.m0) z y * Real.exp (lam * (μs - (if y = s then (1 : ℝ) else 0))) =
            (M.P ^ M.m0) z y * Real.exp (lam * μs) +
              (if y = s then (M.P ^ M.m0) z s * (Real.exp (lam * (μs - 1)) - Real.exp (lam * μs)) else 0) := by
          intro y
          split_ifs with hy
          · subst hy; ring
          · simp only [sub_zero, add_zero]
        simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, M.P_pow_rowSum, one_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        have hexp_sub : Real.exp (lam * (μs - 1)) = Real.exp (lam * μs) * Real.exp (-lam) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hexp_sub]
        ring
      rw [hbern]
      have hdom : Real.exp (lam * μs) * (1 - (M.P ^ M.m0) z s * (1 - Real.exp (-lam))) ≤
          Real.exp (lam * μs) * (1 - μs + μs * Real.exp (-lam)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        have hge : μs ≤ (M.P ^ M.m0) z s := M.m0_ge z s
        have h1e : 0 ≤ 1 - Real.exp (-lam) := by
          have : Real.exp (-lam) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          linarith
        nlinarith
      have hhoef : Real.exp (lam * μs) * (1 - μs + μs * Real.exp (-lam)) ≤ Real.exp (lam ^ 2 / 8) := by
        have hpos_arg : 0 < 1 - μs + μs * Real.exp (-lam) := by
          have h1 : 0 < 1 - μs := by linarith
          have h2 : 0 < μs * Real.exp (-lam) := mul_pos hμs0 (Real.exp_pos _)
          linarith
        have hrew : Real.exp (lam * μs) * (1 - μs + μs * Real.exp (-lam)) =
            Real.exp (lam * μs + Real.log (1 - μs + μs * Real.exp (-lam))) := by
          rw [Real.exp_add, Real.exp_log hpos_arg]
        rw [hrew]
        exact Real.exp_le_exp.mpr (bernoulli_hoeffding_mgf hμs0 hμs1 hlam)
      exact hdom.trans hhoef
    calc ∑ ω₁ : Fin (start + n * M.m0 + 1) → Fin N,
          M.pathProb (dirac x) (start + n * M.m0) ω₁ *
            ∑ tail : Fin M.m0 → Fin N,
              M.tailProb (ω₁ (Fin.last (start + n * M.m0))) M.m0 tail *
                Real.exp (lam * ∑ i : Fin (n + 1),
                  (μs - (if concatPath (start + n * M.m0) M.m0 ω₁ tail
                      ⟨start + (i.val + 1) * M.m0, hidx_split i⟩ = s then (1 : ℝ) else 0)))
        ≤ ∑ ω₁ : Fin (start + n * M.m0 + 1) → Fin N,
          M.pathProb (dirac x) (start + n * M.m0) ω₁ *
            (Real.exp (lam * ∑ i : Fin n,
                (μs - (if ω₁ ⟨start + (i.val + 1) * M.m0, subseq_idx_lt start n M.m0 i⟩ = s then (1 : ℝ) else 0))) *
              Real.exp (lam ^ 2 / 8)) := by
          refine Finset.sum_le_sum fun ω₁ _ =>
            mul_le_mul_of_nonneg_left (hinner ω₁) (M.pathProb_nonneg (dirac_nonneg x) _ _)
      _ = M.pathExp (dirac x) (start + n * M.m0)
            (fun ω₁ => Real.exp (lam * ∑ i : Fin n,
              (μs - (if ω₁ ⟨start + (i.val + 1) * M.m0, subseq_idx_lt start n M.m0 i⟩ = s then (1 : ℝ) else 0)))) *
            Real.exp (lam ^ 2 / 8) := by
          unfold pathExp
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ω₁ _ => by ring
      _ ≤ Real.exp ((lam ^ 2 / 8) * (n : ℝ)) * Real.exp (lam ^ 2 / 8) :=
          mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
      _ = Real.exp ((lam ^ 2 / 8) * ((n + 1 : ℕ) : ℝ)) := by
          rw [← Real.exp_add]
          congr 1
          push_cast
          ring

def badInd (B : ℕ) (s : Fin B → Fin N) : ℝ :=
  by classical exact if M.goodStates B s then 0 else 1

lemma badInd_nonneg (B : ℕ) (s : Fin B → Fin N) : 0 ≤ M.badInd B s := by
  classical unfold badInd; split_ifs <;> norm_num

lemma badInd_le_one (B : ℕ) (s : Fin B → Fin N) : M.badInd B s ≤ 1 := by
  classical unfold badInd; split_ifs <;> norm_num

def badBlockProb (x : Fin N) (B : ℕ) : ℝ :=
  if hB : 0 < B then
    M.pathExp (dirac x) (B - 1) (fun ω => M.badInd B (fun t : Fin B => ω ⟨t.val, by omega⟩))
  else 0

lemma badBlockProb_nonneg (x : Fin N) (B : ℕ) : 0 ≤ M.badBlockProb x B := by
  unfold badBlockProb
  split_ifs
  · exact M.pathExp_nonneg (dirac_nonneg x) _ (fun _ => M.badInd_nonneg _ _)
  · norm_num

lemma badBlockProb_le_one (x : Fin N) (B : ℕ) : M.badBlockProb x B ≤ 1 := by
  unfold badBlockProb
  split_ifs
  · calc M.pathExp (dirac x) (B - 1) _
        ≤ M.pathExp (dirac x) (B - 1) (fun _ => 1) :=
          M.pathExp_mono (dirac_nonneg x) _ (fun _ => M.badInd_le_one _ _)
      _ = 1 := by rw [M.pathExp_const, sum_dirac, mul_one]
  · norm_num

def pStar (B : ℕ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr M.nonempty_state) (fun x : Fin N => M.badBlockProb x B)

lemma pStar_nonneg (B : ℕ) : 0 ≤ M.pStar B :=
  le_trans (M.badBlockProb_nonneg ⟨0, M.hN⟩ B)
    (Finset.le_sup' (f := fun x : Fin N => M.badBlockProb x B) (Finset.mem_univ ⟨0, M.hN⟩))

lemma badBlockProb_le_pStar (x : Fin N) (B : ℕ) : M.badBlockProb x B ≤ M.pStar B :=
  Finset.le_sup' (f := fun x : Fin N => M.badBlockProb x B) (Finset.mem_univ x)

lemma pStar_le_one (B : ℕ) : M.pStar B ≤ 1 := by
  rw [pStar, Finset.sup'_le_iff]
  intro x _
  exact M.badBlockProb_le_one x B

def cStar : ℝ := 3 * M.πMin ^ 2 / (160 * (M.m0 : ℝ))

def K1 : ℝ := 2 * (N : ℝ) * (M.m0 : ℝ)

lemma cStar_pos : 0 < M.cStar := by
  unfold cStar
  have h1 := M.πMin_pos
  have h2 : (0 : ℝ) < (M.m0 : ℝ) := Nat.cast_pos.mpr M.m0_pos
  positivity

lemma K1_pos : 0 < M.K1 := by
  unfold K1
  have h1 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr M.hN
  have h2 : (0 : ℝ) < (M.m0 : ℝ) := Nat.cast_pos.mpr M.m0_pos
  positivity

theorem markov_emp_freq_concentration {B : ℕ} (hB : 0 < B) :
    M.pStar B ≤ M.K1 * Real.exp (-M.cStar * (B : ℝ)) := by
  have hm0_pos : 0 < M.m0 := M.m0_pos
  have hm0_rpos : (0 : ℝ) < (M.m0 : ℝ) := Nat.cast_pos.mpr hm0_pos
  have hN_rpos : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast M.hN
  have hm0_ge1 : (1 : ℝ) ≤ (M.m0 : ℝ) := by exact_mod_cast hm0_pos
  by_cases hsmall : B < 5 * M.m0
  · have h5 : M.cStar * (B : ℝ) ≤ 1 / 2 := by
      have hB_lt : (B : ℝ) ≤ 5 * (M.m0 : ℝ) := by exact_mod_cast hsmall.le
      have hπ : M.πMin ^ 2 ≤ 1 := by
        have h1 := M.πMin_pos
        have h2 := M.πMin_le_one
        nlinarith
      calc M.cStar * (B : ℝ)
          ≤ M.cStar * (5 * (M.m0 : ℝ)) :=
            mul_le_mul_of_nonneg_left hB_lt M.cStar_pos.le
        _ = 3 * M.πMin ^ 2 / 32 := by
            unfold cStar
            field_simp [hm0_rpos.ne']
            ring
        _ ≤ 1 / 2 := by linarith
    have hexp : Real.exp (M.cStar * (B : ℝ)) ≤ 2 :=
      (Real.exp_le_exp.mpr h5).trans exp_half_le_two
    have hK1 : (2 : ℝ) ≤ M.K1 := by
      unfold K1
      nlinarith
    have hinv : (1 : ℝ) ≤ M.K1 * Real.exp (-M.cStar * (B : ℝ)) := by
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos _)]
      linarith
    exact (M.pStar_le_one B).trans hinv
  · push_neg at hsmall
    rw [pStar, Finset.sup'_le_iff]
    intro x _
    unfold badBlockProb
    simp only [hB, ↓reduceDIte]
    let Kr : Fin M.m0 → ℕ := fun r => (B - 1 - r.val) / M.m0
    have hKr_bound : ∀ r : Fin M.m0, r.val + Kr r * M.m0 ≤ B - 1 := by
      intro r
      have hr : r.val < M.m0 := r.isLt
      have hmul : Kr r * M.m0 ≤ B - 1 - r.val := Nat.div_mul_le_self _ _
      omega
    have hKr_lower : ∀ r : Fin M.m0, (3 * (B : ℝ)) / (5 * (M.m0 : ℝ)) ≤ (Kr r : ℝ) := by
      intro r
      have hr : r.val < M.m0 := r.isLt
      have hdiv : B - 1 - r.val < (Kr r + 1) * M.m0 := by
        have h1 : Kr r * M.m0 + (B - 1 - r.val) % M.m0 = B - 1 - r.val := by
          have := Nat.div_add_mod (B - 1 - r.val) M.m0
          rwa [Nat.mul_comm] at this
        have h2 := Nat.mod_lt (B - 1 - r.val) hm0_pos
        have h3 : (Kr r + 1) * M.m0 = Kr r * M.m0 + M.m0 := by ring
        omega
      have hnat : B ≤ Kr r * M.m0 + 2 * M.m0 := by
        have h3 : (Kr r + 1) * M.m0 = Kr r * M.m0 + M.m0 := by ring
        omega
      have hnat5 : 3 * B ≤ 5 * (Kr r * M.m0) := by omega
      have hreal : 3 * (B : ℝ) ≤ (Kr r : ℝ) * (5 * (M.m0 : ℝ)) := by
        have : ((3 * B : ℕ) : ℝ) ≤ ((5 * (Kr r * M.m0) : ℕ) : ℝ) := by exact_mod_cast hnat5
        push_cast at this
        linarith
      exact (div_le_iff₀ (by positivity)).mpr hreal
    have hsum_Kr : ∑ r : Fin M.m0, Kr r = B - M.m0 := by
      let S : Finset (Fin B) := Finset.univ.filter (fun t : Fin B => M.m0 ≤ t.val)
      have hcardS : S.card = B - M.m0 := by
        let e : Fin (B - M.m0) ≃ {t : Fin B // M.m0 ≤ t.val} :=
          { toFun := fun i => ⟨⟨M.m0 + i.val, by omega⟩, by dsimp; omega⟩
            invFun := fun t => ⟨t.1.val - M.m0, by omega⟩
            left_inv := fun i => Fin.ext (by dsimp; omega)
            right_inv := fun t => Subtype.ext (Fin.ext (by dsimp; omega)) }
        rw [← Fintype.card_coe]
        have h1 : Fintype.card {t : Fin B // t ∈ S} = Fintype.card {t : Fin B // M.m0 ≤ t.val} := by
          refine Fintype.card_congr ?_
          exact
            { toFun := fun t => ⟨t.1, (Finset.mem_filter.mp t.2).2⟩
              invFun := fun t => ⟨t.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [h1, ← Fintype.card_congr e, Fintype.card_fin]
      have hbij : ∑ r : Fin M.m0, Kr r = S.card := by
        have hcard_sigma : Fintype.card (Σ r : Fin M.m0, Fin (Kr r)) = ∑ r : Fin M.m0, Kr r := by
          simp [Fintype.card_sigma]
        rw [← hcard_sigma, ← Fintype.card_coe]
        refine Fintype.card_congr ?_
        refine
          { toFun := fun p =>
              ⟨⟨p.1.val + (p.2.val + 1) * M.m0, by
                have := hKr_bound p.1
                have hp2 : p.2.val + 1 ≤ Kr p.1 := p.2.isLt
                have : (p.2.val + 1) * M.m0 ≤ Kr p.1 * M.m0 := Nat.mul_le_mul_right _ hp2
                omega⟩,
               Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                 have : M.m0 ≤ (p.2.val + 1) * M.m0 := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
                 dsimp; omega⟩⟩
            invFun := fun t =>
              let ht : M.m0 ≤ t.1.val := (Finset.mem_filter.mp t.2).2
              ⟨⟨t.1.val % M.m0, Nat.mod_lt _ hm0_pos⟩,
               ⟨t.1.val / M.m0 - 1, by
                 have hdiv := Nat.div_add_mod t.1.val M.m0
                 have hq : 1 ≤ t.1.val / M.m0 := (Nat.le_div_iff_mul_le hm0_pos).mpr (by omega)
                 have hsub : t.1.val - t.1.val % M.m0 = M.m0 * (t.1.val / M.m0) := by omega
                 have hle : t.1.val - t.1.val % M.m0 ≤ B - 1 - t.1.val % M.m0 := by omega
                 have hdiv2 : t.1.val / M.m0 ≤ (B - 1 - t.1.val % M.m0) / M.m0 := by
                   refine (Nat.le_div_iff_mul_le hm0_pos).mpr ?_
                   rw [Nat.mul_comm]
                   omega
                 dsimp [Kr]; omega⟩⟩
            left_inv := fun p => by
              rcases p with ⟨r, i⟩
              have hmod : (r.val + (i.val + 1) * M.m0) % M.m0 = r.val := by
                rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
              have hdiv : (r.val + (i.val + 1) * M.m0) / M.m0 = i.val + 1 := by
                rw [Nat.add_mul_div_right _ _ hm0_pos, Nat.div_eq_of_lt r.isLt, zero_add]
              apply Sigma.ext
              · exact Fin.ext hmod
              · exact (Fin.heq_ext_iff (congrArg Kr (Fin.ext hmod))).mpr (by dsimp; omega)
            right_inv := fun t => by
              apply Subtype.ext
              apply Fin.ext
              have ht : M.m0 ≤ t.1.val := (Finset.mem_filter.mp t.2).2
              have hq : 1 ≤ t.1.val / M.m0 := (Nat.le_div_iff_mul_le hm0_pos).mpr (by omega)
              have hdiv := Nat.div_add_mod t.1.val M.m0
              dsimp
              have h1 : (t.1.val / M.m0 - 1 + 1) * M.m0 = M.m0 * (t.1.val / M.m0) := by
                rw [Nat.sub_add_cancel hq, Nat.mul_comm]
              omega }
      rw [hbij, hcardS]
    let badSub : Fin N → Fin M.m0 → (Fin (B - 1 + 1) → Fin N) → ℝ := fun s r ω =>
      by classical exact
        if (∑ i : Fin (Kr r),
          (if ω ⟨r.val + (i.val + 1) * M.m0, by
            have := hKr_bound r
            have hi : i.val + 1 ≤ Kr r := i.isLt
            have : (i.val + 1) * M.m0 ≤ Kr r * M.m0 := Nat.mul_le_mul_right _ hi
            omega⟩ = s then (1 : ℝ) else 0)) < (5 / 8) * M.π s * (Kr r : ℝ)
        then 1 else 0
    have hpt_union : ∀ ω : Fin (B - 1 + 1) → Fin N,
        M.badInd B (fun t : Fin B => ω ⟨t.val, by omega⟩) ≤
          ∑ s : Fin N, ∑ r : Fin M.m0, badSub s r ω := by
      intro ω
      classical
      unfold badInd
      by_cases hg : M.goodStates B (fun t : Fin B => ω ⟨t.val, by omega⟩)
      · simp only [hg, ↓reduceIte]
        exact Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun r _ => by
          dsimp only [badSub]; split_ifs <;> norm_num
      · simp only [hg, ↓reduceIte]
        have hex : ∃ s : Fin N, ∃ r : Fin M.m0, badSub s r ω = 1 := by
          by_contra hall
          push_neg at hall
          apply hg
          intro s
          have hall_r : ∀ r : Fin M.m0,
              (5 / 8) * M.π s * (Kr r : ℝ) ≤
                ∑ i : Fin (Kr r),
                  (if ω ⟨r.val + (i.val + 1) * M.m0, by
                    have := hKr_bound r
                    have hi : i.val + 1 ≤ Kr r := i.isLt
                    have : (i.val + 1) * M.m0 ≤ Kr r * M.m0 := Nat.mul_le_mul_right _ hi
                    omega⟩ = s then (1 : ℝ) else 0) := by
            intro r
            have hne := hall s r
            dsimp only [badSub] at hne
            split_ifs at hne with hlt
            · exact (hne rfl).elim
            · linarith
          have hsum_ge : (5 / 8) * M.π s * ((B - M.m0 : ℕ) : ℝ) ≤
              ∑ r : Fin M.m0, ∑ i : Fin (Kr r),
                (if ω ⟨r.val + (i.val + 1) * M.m0, by
                  have := hKr_bound r
                  have hi : i.val + 1 ≤ Kr r := i.isLt
                  have : (i.val + 1) * M.m0 ≤ Kr r * M.m0 := Nat.mul_le_mul_right _ hi
                  omega⟩ = s then (1 : ℝ) else 0) := by
            calc (5 / 8) * M.π s * ((B - M.m0 : ℕ) : ℝ)
                = (5 / 8) * M.π s * (∑ r : Fin M.m0, (Kr r : ℝ)) := by
                  rw [← Nat.cast_sum, hsum_Kr]
              _ = ∑ r : Fin M.m0, (5 / 8) * M.π s * (Kr r : ℝ) := Finset.mul_sum _ _ _
              _ ≤ _ := Finset.sum_le_sum fun r _ => hall_r r
          have hsub_sum :
              ∑ r : Fin M.m0, ∑ i : Fin (Kr r),
                (if ω ⟨r.val + (i.val + 1) * M.m0, by
                  have := hKr_bound r
                  have hi : i.val + 1 ≤ Kr r := i.isLt
                  have : (i.val + 1) * M.m0 ≤ Kr r * M.m0 := Nat.mul_le_mul_right _ hi
                  omega⟩ = s then (1 : ℝ) else 0) ≤
              ((Finset.univ.filter (fun t : Fin B => ω ⟨t.val, by omega⟩ = s)).card : ℝ) := by
            have hcard_eq :
                ((Finset.univ.filter (fun t : Fin B => ω ⟨t.val, by omega⟩ = s)).card : ℝ) =
                ∑ t : Fin B, (if ω ⟨t.val, by omega⟩ = s then (1 : ℝ) else 0) := by
              rw [Finset.sum_boole]
            rw [hcard_eq]
            let f_emb : (Σ r : Fin M.m0, Fin (Kr r)) → Fin B := fun p =>
              ⟨p.1.val + (p.2.val + 1) * M.m0, by
                have := hKr_bound p.1
                have hp2 : p.2.val + 1 ≤ Kr p.1 := p.2.isLt
                have : (p.2.val + 1) * M.m0 ≤ Kr p.1 * M.m0 := Nat.mul_le_mul_right _ hp2
                omega⟩
            have hsigma_eq :
                (∑ r : Fin M.m0, ∑ i : Fin (Kr r),
                  (if ω ⟨r.val + (i.val + 1) * M.m0, by
                    have := hKr_bound r
                    have hi : i.val + 1 ≤ Kr r := i.isLt
                    have : (i.val + 1) * M.m0 ≤ Kr r * M.m0 := Nat.mul_le_mul_right _ hi
                    omega⟩ = s then (1 : ℝ) else 0)) =
                ∑ p : (Σ r : Fin M.m0, Fin (Kr r)),
                  (if ω ⟨(f_emb p).val, by omega⟩ = s then (1 : ℝ) else 0) :=
              (Fintype.sum_sigma (fun p : (Σ r : Fin M.m0, Fin (Kr r)) =>
                if ω ⟨(f_emb p).val, by omega⟩ = s then (1 : ℝ) else 0)).symm
            rw [hsigma_eq]
            have hinj : Function.Injective f_emb := by
              rintro ⟨r₁, i₁⟩ ⟨r₂, i₂⟩ heq
              have hval : r₁.val + (i₁.val + 1) * M.m0 = r₂.val + (i₂.val + 1) * M.m0 :=
                congrArg Fin.val heq
              have hmod : r₁.val = r₂.val := by
                have h1 : (r₁.val + (i₁.val + 1) * M.m0) % M.m0 = r₁.val := by
                  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r₁.isLt]
                have h2 : (r₂.val + (i₂.val + 1) * M.m0) % M.m0 = r₂.val := by
                  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r₂.isLt]
                rw [hval] at h1
                omega
              have hr_eq : r₁ = r₂ := Fin.ext hmod
              subst hr_eq
              have hi_eq : i₁.val = i₂.val := by
                have : (i₁.val + 1) * M.m0 = (i₂.val + 1) * M.m0 := by omega
                have := Nat.eq_of_mul_eq_mul_right hm0_pos this
                omega
              exact Sigma.ext rfl (heq_of_eq (Fin.ext hi_eq))
            calc ∑ p : (Σ r : Fin M.m0, Fin (Kr r)),
                  (if ω ⟨(f_emb p).val, by omega⟩ = s then (1 : ℝ) else 0)
                = ∑ t ∈ Finset.univ.image f_emb, (if ω ⟨t.val, by omega⟩ = s then (1 : ℝ) else 0) :=
                  (Finset.sum_image (f := fun t : Fin B =>
                    if ω ⟨t.val, by omega⟩ = s then (1 : ℝ) else 0)
                    (fun a _ b _ h => hinj h)).symm
              _ ≤ ∑ t : Fin B, (if ω ⟨t.val, by omega⟩ = s then (1 : ℝ) else 0) :=
                  Finset.sum_le_univ_sum_of_nonneg (fun t => by split_ifs <;> norm_num)
          have hBm0 : (4 / 5 : ℝ) * (B : ℝ) ≤ ((B - M.m0 : ℕ) : ℝ) := by
            have hle : M.m0 ≤ B := by omega
            rw [Nat.cast_sub hle]
            have h5 : 5 * (M.m0 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hsmall
            linarith
          have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
          have hfin : (M.π s / 2) * (B : ℝ) ≤
              ((Finset.univ.filter (fun t : Fin B => ω ⟨t.val, by omega⟩ = s)).card : ℝ) := by
            have hπ0 := (M.π_pos s).le
            nlinarith
          exact (le_div_iff₀ hBpos).mpr hfin
        obtain ⟨s₀, r₀, hsr⟩ := hex
        have hle1 : badSub s₀ r₀ ω ≤ ∑ r : Fin M.m0, badSub s₀ r ω :=
          Finset.single_le_sum (f := fun r => badSub s₀ r ω)
            (fun r _ => by dsimp only [badSub]; split_ifs <;> norm_num)
            (Finset.mem_univ r₀)
        have hle2 : ∑ r : Fin M.m0, badSub s₀ r ω ≤ ∑ s : Fin N, ∑ r : Fin M.m0, badSub s r ω :=
          Finset.single_le_sum (f := fun s => ∑ r : Fin M.m0, badSub s r ω)
            (fun s _ => Finset.sum_nonneg fun r _ => by dsimp only [badSub]; split_ifs <;> norm_num)
            (Finset.mem_univ s₀)
        linarith
    have hsub_bound : ∀ s : Fin N, ∀ r : Fin M.m0,
        M.pathExp (dirac x) (B - 1) (badSub s r) ≤ Real.exp (-M.cStar * (B : ℝ)) := by
      intro s r
      let lam : ℝ := M.π s / 2
      have hlam : 0 ≤ lam := by dsimp only [lam]; linarith [M.π_pos s]
      let eps : ℝ := M.π s / 8
      have hmarkov : ∀ ω : Fin (B - 1 + 1) → Fin N,
          badSub s r ω ≤
            Real.exp (-lam * eps * (Kr r : ℝ)) *
              Real.exp (lam * ∑ i : Fin (Kr r),
                ((3 / 4) * M.π s -
                  (if ω ⟨r.val + (i.val + 1) * M.m0, by
                    have := hKr_bound r
                    have hi : i.val + 1 ≤ Kr r := i.isLt
                    have : (i.val + 1) * M.m0 ≤ Kr r * M.m0 := Nat.mul_le_mul_right _ hi
                    omega⟩ = s then (1 : ℝ) else 0))) := by
        intro ω
        classical
        dsimp only [badSub]
        split_ifs with hlt
        · rw [← Real.exp_add]
          apply Real.one_le_exp
          have hsum_diff :
              ∑ i : Fin (Kr r),
                ((3 / 4) * M.π s -
                  (if ω ⟨r.val + (i.val + 1) * M.m0, by
                    have := hKr_bound r
                    have hi : i.val + 1 ≤ Kr r := i.isLt
                    have : (i.val + 1) * M.m0 ≤ Kr r * M.m0 := Nat.mul_le_mul_right _ hi
                    omega⟩ = s then (1 : ℝ) else 0)) =
              (3 / 4) * M.π s * (Kr r : ℝ) -
                ∑ i : Fin (Kr r),
                  (if ω ⟨r.val + (i.val + 1) * M.m0, by
                    have := hKr_bound r
                    have hi : i.val + 1 ≤ Kr r := i.isLt
                    have : (i.val + 1) * M.m0 ≤ Kr r * M.m0 := Nat.mul_le_mul_right _ hi
                    omega⟩ = s then (1 : ℝ) else 0) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
            ring
          rw [hsum_diff]
          have hge : eps * (Kr r : ℝ) ≤ (3 / 4) * M.π s * (Kr r : ℝ) -
              ∑ i : Fin (Kr r),
                (if ω ⟨r.val + (i.val + 1) * M.m0, by
                  have := hKr_bound r
                  have hi : i.val + 1 ≤ Kr r := i.isLt
                  have : (i.val + 1) * M.m0 ≤ Kr r * M.m0 := Nat.mul_le_mul_right _ hi
                  omega⟩ = s then (1 : ℝ) else 0) := by
            dsimp only [eps]; linarith
          nlinarith
        · exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
      have h1 := M.pathExp_mono (dirac_nonneg x) (B - 1) hmarkov
      rw [M.pathExp_mul_const] at h1
      have hext := M.pathExp_extend_right (dirac x) (hKr_bound r)
        (fun ω : Fin (r.val + Kr r * M.m0 + 1) → Fin N =>
          Real.exp (lam * ∑ i : Fin (Kr r),
            ((3 / 4) * M.π s -
              (if ω ⟨r.val + (i.val + 1) * M.m0, subseq_idx_lt r.val (Kr r) M.m0 i⟩ = s then (1 : ℝ) else 0))))
      have hpeel := M.subseq_hoeffding_peel x s r.val (Kr r) hlam
      have h2 : M.pathExp (dirac x) (B - 1) (badSub s r) ≤
          Real.exp (-lam * eps * (Kr r : ℝ)) * Real.exp ((lam ^ 2 / 8) * (Kr r : ℝ)) := by
        rw [hext] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hpeel (Real.exp_pos _).le)
      rw [← Real.exp_add] at h2
      refine h2.trans (Real.exp_le_exp.mpr ?_)
      have hcoef : -lam * eps * (Kr r : ℝ) + lam ^ 2 / 8 * (Kr r : ℝ) =
          -(M.π s ^ 2 / 32) * (Kr r : ℝ) := by
        dsimp only [lam, eps]; ring
      rw [hcoef]
      have hπsq : M.πMin ^ 2 ≤ M.π s ^ 2 := by
        have h1 := M.πMin_pos
        have h2 := M.πMin_le s
        nlinarith
      have hKr := hKr_lower r
      have hprod : M.cStar * (B : ℝ) ≤ (M.π s ^ 2 / 32) * (Kr r : ℝ) := by
        have hc_eq : M.cStar * (B : ℝ) = (M.πMin ^ 2 / 32) * ((3 * (B : ℝ)) / (5 * (M.m0 : ℝ))) := by
          unfold cStar
          field_simp [hm0_rpos.ne']
          ring
        rw [hc_eq]
        exact mul_le_mul (by linarith) hKr (by positivity) (by positivity)
      linarith
    have hmono := M.pathExp_mono (dirac_nonneg x) (B - 1) hpt_union
    have hswap : M.pathExp (dirac x) (B - 1) (fun ω => ∑ s : Fin N, ∑ r : Fin M.m0, badSub s r ω) =
        ∑ s : Fin N, ∑ r : Fin M.m0, M.pathExp (dirac x) (B - 1) (badSub s r) := by
      unfold pathExp
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm]
    rw [hswap] at hmono
    have hsum_le : ∑ s : Fin N, ∑ r : Fin M.m0, M.pathExp (dirac x) (B - 1) (badSub s r) ≤
        ((N : ℝ) * (M.m0 : ℝ)) * Real.exp (-M.cStar * (B : ℝ)) := by
      calc ∑ s : Fin N, ∑ r : Fin M.m0, M.pathExp (dirac x) (B - 1) (badSub s r)
          ≤ ∑ _s : Fin N, ∑ _r : Fin M.m0, Real.exp (-M.cStar * (B : ℝ)) :=
            Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun r _ => hsub_bound s r
        _ = ((N : ℝ) * (M.m0 : ℝ)) * Real.exp (-M.cStar * (B : ℝ)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hK1_ge : ((N : ℝ) * (M.m0 : ℝ)) * Real.exp (-M.cStar * (B : ℝ)) ≤
        M.K1 * Real.exp (-M.cStar * (B : ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      unfold K1
      nlinarith
    exact hmono.trans (hsum_le.trans hK1_ge)

-- Section 6: Lemma 5 (Interleaved mod-B block Jensen product-moment bound).

def alpha0 : ℝ :=
  min ((1 - M.γ) / (4 * (1 + M.γ ^ 2)))
    (min (1 / (2 * M.c₀)) (M.cStar / (2 * (6 + 2 * M.c₀))))

lemma alpha0_pos : 0 < M.alpha0 := by
  unfold alpha0
  have h1γ : 0 < 1 - M.γ := sub_pos.mpr M.hγ_lt
  have hc0 := M.c₀_pos
  have hcs := M.cStar_pos
  refine lt_min (by positivity) (lt_min (by positivity) (by positivity))

lemma alpha0_le_quad : M.alpha0 ≤ (1 - M.γ) / (4 * (1 + M.γ ^ 2)) := min_le_left _ _

lemma alpha0_le_c0 : M.alpha0 ≤ 1 / (2 * M.c₀) := (min_le_right _ _).trans (min_le_left _ _)

lemma alpha0_le_cStar : M.alpha0 ≤ M.cStar / (2 * (6 + 2 * M.c₀)) :=
  (min_le_right _ _).trans (min_le_right _ _)

lemma aParam_pos {α : ℝ} (hα0 : 0 < α) : 0 < M.aParam α := by
  unfold aParam
  have hc0 := M.c₀_pos
  positivity

lemma aParam_le_quarter {α : ℝ} (hα2 : α ≤ 1 / (2 * M.c₀)) : M.aParam α ≤ 1 / 4 := by
  unfold aParam
  have hc0 := M.c₀_pos
  have hmul : M.c₀ * α ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hα2 hc0.le
    have h2 : M.c₀ * (1 / (2 * M.c₀)) = 1 / 2 := by field_simp [hc0.ne']
    linarith
  linarith

def betaParam (α : ℝ) (B : ℕ) : ℝ :=
  2 * Real.log ((1 + bExp α B) / (1 - M.aParam α))

lemma betaParam_pos {α : ℝ} (hα0 : 0 < α) (hα : α ≤ M.alpha0) {B : ℕ} (hB : 0 < B) :
    0 < M.betaParam α B := by
  have ha0 : 0 < M.aParam α := M.aParam_pos hα0
  have ha1 : M.aParam α ≤ 1 / 4 := M.aParam_le_quarter (hα.trans M.alpha0_le_c0)
  have hb0 : 0 < bExp α B := by
    unfold bExp
    have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
    positivity
  unfold betaParam
  apply mul_pos (by norm_num)
  apply Real.log_pos
  rw [one_lt_div (by linarith)]
  linarith

lemma betaParam_le_half_cStar {α : ℝ} (hα0 : 0 < α) (hα : α ≤ M.alpha0) {B : ℕ} (hB : 0 < B) :
    M.betaParam α B ≤ M.cStar / 2 := by
  have ha0 : 0 < M.aParam α := M.aParam_pos hα0
  have ha1 : M.aParam α ≤ 1 / 4 := M.aParam_le_quarter (hα.trans M.alpha0_le_c0)
  have hb0 : 0 < bExp α B := by
    unfold bExp
    have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
    positivity
  have h1b_pos : 0 < 1 + bExp α B := by linarith
  have h1a_pos : 0 < 1 - M.aParam α := by linarith
  have hlog_div : Real.log ((1 + bExp α B) / (1 - M.aParam α)) =
      Real.log (1 + bExp α B) - Real.log (1 - M.aParam α) :=
    Real.log_div h1b_pos.ne' h1a_pos.ne'
  have hlog1 : Real.log (1 + bExp α B) ≤ bExp α B := by
    have := Real.log_le_sub_one_of_pos h1b_pos
    linarith
  have hlog2 : -Real.log (1 - M.aParam α) ≤ 2 * M.aParam α :=
    neg_log_one_sub_le ha0.le (by linarith)
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hb_le : bExp α B ≤ 3 * α := by
    unfold bExp
    exact div_le_self (by positivity) hB1
  have hα_cs : (6 + 2 * M.c₀) * α ≤ M.cStar / 2 := by
    have hle := hα.trans M.alpha0_le_cStar
    have hc0 := M.c₀_pos
    have hpos : 0 < 2 * (6 + 2 * M.c₀) := by positivity
    have hmul := (le_div_iff₀ hpos).mp hle
    linarith
  unfold betaParam
  rw [hlog_div]
  have ha_eq : 4 * M.aParam α = 2 * M.c₀ * α := by unfold aParam; ring
  linarith

def B0 (α : ℝ) : ℕ :=
  max 1 (max ⌈4 / M.c₀⌉₊ (max ⌈2 * M.K1 / M.cStar⌉₊ ⌈2 * M.K1 / (M.cStar * M.aParam α)⌉₊))

lemma B0_pos (α : ℝ) : 0 < M.B0 α := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

lemma B0_ge_four_div_c0 {α : ℝ} {B : ℕ} (hB : M.B0 α ≤ B) : 4 / M.c₀ ≤ (B : ℝ) := by
  have h1 : ⌈4 / M.c₀⌉₊ ≤ B := ((le_max_left _ _).trans (le_max_right _ _)).trans hB
  exact (Nat.le_ceil _).trans (by exact_mod_cast h1)

lemma B0_exp_le_one {α : ℝ} {B : ℕ} (hB : M.B0 α ≤ B) :
    M.K1 * Real.exp (-M.cStar * (B : ℝ) / 2) ≤ 1 := by
  have hB_pos : 0 < B := lt_of_lt_of_le (M.B0_pos α) hB
  have hB_rpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB_pos
  have hcs := M.cStar_pos
  have hK1 := M.K1_pos
  have h2 : ⌈2 * M.K1 / M.cStar⌉₊ ≤ B :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hB
  have hB_ge : 2 * M.K1 / M.cStar ≤ (B : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h2)
  have hy_pos : 0 < M.cStar * (B : ℝ) / 2 := by positivity
  have hexp_ge : M.cStar * (B : ℝ) / 2 ≤ Real.exp (M.cStar * (B : ℝ) / 2) := by
    linarith [Real.add_one_le_exp (M.cStar * (B : ℝ) / 2)]
  have hexp_neg : Real.exp (-M.cStar * (B : ℝ) / 2) ≤ 2 / (M.cStar * (B : ℝ)) := by
    have heq : -M.cStar * (B : ℝ) / 2 = -(M.cStar * (B : ℝ) / 2) := by ring
    rw [heq, Real.exp_neg]
    have hinv := inv_anti₀ hy_pos hexp_ge
    have hinv2 : (M.cStar * (B : ℝ) / 2)⁻¹ = 2 / (M.cStar * (B : ℝ)) := by field_simp [hcs.ne', hB_rpos.ne']
    linarith
  have hmul : M.K1 * Real.exp (-M.cStar * (B : ℝ) / 2) ≤ (2 * M.K1 / M.cStar) / (B : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hexp_neg hK1.le
    have hring : M.K1 * (2 / (M.cStar * (B : ℝ))) = (2 * M.K1 / M.cStar) / (B : ℝ) := by ring
    linarith
  have hdiv1 : (2 * M.K1 / M.cStar) / (B : ℝ) ≤ 1 := (div_le_one hB_rpos).mpr hB_ge
  linarith

lemma B0_exp_div_le_a {α : ℝ} (hα0 : 0 < α) {B : ℕ} (hB : M.B0 α ≤ B) :
    M.K1 * Real.exp (-M.cStar * (B : ℝ) / 2) / (B : ℝ) ≤ M.aParam α := by
  have hB_pos : 0 < B := lt_of_lt_of_le (M.B0_pos α) hB
  have hB_rpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB_pos
  have hB_ge1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_pos
  have hcs := M.cStar_pos
  have hK1 := M.K1_pos
  have ha := M.aParam_pos hα0
  have h2 : ⌈2 * M.K1 / (M.cStar * M.aParam α)⌉₊ ≤ B :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hB
  have hB_ge : 2 * M.K1 / (M.cStar * M.aParam α) ≤ (B : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast h2)
  have hy_pos : 0 < M.cStar * (B : ℝ) / 2 := by positivity
  have hexp_ge : M.cStar * (B : ℝ) / 2 ≤ Real.exp (M.cStar * (B : ℝ) / 2) := by
    linarith [Real.add_one_le_exp (M.cStar * (B : ℝ) / 2)]
  have hexp_neg : Real.exp (-M.cStar * (B : ℝ) / 2) ≤ 2 / (M.cStar * (B : ℝ)) := by
    have heq : -M.cStar * (B : ℝ) / 2 = -(M.cStar * (B : ℝ) / 2) := by ring
    rw [heq, Real.exp_neg]
    have hinv := inv_anti₀ hy_pos hexp_ge
    have hinv2 : (M.cStar * (B : ℝ) / 2)⁻¹ = 2 / (M.cStar * (B : ℝ)) := by field_simp [hcs.ne', hB_rpos.ne']
    linarith
  have hmul : M.K1 * Real.exp (-M.cStar * (B : ℝ) / 2) ≤ (2 * M.K1 / M.cStar) / (B : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hexp_neg hK1.le
    have hring : M.K1 * (2 / (M.cStar * (B : ℝ))) = (2 * M.K1 / M.cStar) / (B : ℝ) := by ring
    linarith
  have hle_a : (2 * M.K1 / M.cStar) / (B : ℝ) ≤ M.aParam α := by
    rw [div_le_iff₀ hB_rpos]
    have h1 := (div_le_iff₀ (mul_pos hcs ha)).mp hB_ge
    rw [div_le_iff₀ hcs]
    linarith
  have hdiv_le : M.K1 * Real.exp (-M.cStar * (B : ℝ) / 2) / (B : ℝ) ≤
      M.K1 * Real.exp (-M.cStar * (B : ℝ) / 2) :=
    div_le_self (by positivity) hB_ge1
  linarith

lemma block_idx_lt (s c B : ℕ) (ℓ : Fin c) (t : Fin B) :
    s + ℓ.val * B + 1 + t.val < s + c * B + 1 := by
  have h1 : (ℓ.val + 1) * B ≤ c * B := Nat.mul_le_mul_right B ℓ.isLt
  have h2 : ℓ.val * B + B = (ℓ.val + 1) * B := by ring
  omega

lemma residue_block_peel {B : ℕ} (hB : 0 < B) (s c : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) :
    M.pathExp M.π (s + c * B)
      (fun ω => Real.exp (θ * ∑ ℓ : Fin c,
        M.badInd B (fun t : Fin B => ω ⟨s + ℓ.val * B + 1 + t.val, block_idx_lt s c B ℓ t⟩))) ≤
      (1 + Real.exp θ * M.pStar B) ^ c := by
  induction c with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Real.exp_zero, pow_zero]
    rw [M.pathExp_const, M.hπ_sum, mul_one]
  | succ c ih =>
    have hsplit_eq : s + (c + 1) * B = (s + c * B) + B := by ring
    have hidx_split : ∀ (ℓ : Fin (c + 1)) (t : Fin B),
        s + ℓ.val * B + 1 + t.val < (s + c * B) + B + 1 := fun ℓ t => by
      have := block_idx_lt s (c + 1) B ℓ t
      omega
    have hcast_eq :
        M.pathExp M.π (s + (c + 1) * B)
          (fun ω => Real.exp (θ * ∑ ℓ : Fin (c + 1),
            M.badInd B (fun t : Fin B =>
              ω ⟨s + ℓ.val * B + 1 + t.val, block_idx_lt s (c + 1) B ℓ t⟩))) =
        M.pathExp M.π ((s + c * B) + B)
          (fun ω => Real.exp (θ * ∑ ℓ : Fin (c + 1),
            M.badInd B (fun t : Fin B =>
              ω ⟨s + ℓ.val * B + 1 + t.val, hidx_split ℓ t⟩))) :=
      M.pathExp_congr_horizon M.π hsplit_eq _ _ (fun _ => rfl)
    rw [hcast_eq, M.pathExp_split M.π (s + c * B) B]
    have hinner : ∀ ω₁ : Fin (s + c * B + 1) → Fin N,
        ∑ tail : Fin B → Fin N,
          M.tailProb (ω₁ (Fin.last (s + c * B))) B tail *
            Real.exp (θ * ∑ ℓ : Fin (c + 1),
              M.badInd B (fun t : Fin B =>
                concatPath (s + c * B) B ω₁ tail
                  ⟨s + ℓ.val * B + 1 + t.val, hidx_split ℓ t⟩)) ≤
          Real.exp (θ * ∑ ℓ : Fin c,
              M.badInd B (fun t : Fin B =>
                ω₁ ⟨s + ℓ.val * B + 1 + t.val, block_idx_lt s c B ℓ t⟩)) *
            (1 + Real.exp θ * M.pStar B) := by
      intro ω₁
      set z := ω₁ (Fin.last (s + c * B))
      set pref := Real.exp (θ * ∑ ℓ : Fin c,
        M.badInd B (fun t : Fin B =>
          ω₁ ⟨s + ℓ.val * B + 1 + t.val, block_idx_lt s c B ℓ t⟩))
      have hfactor : ∀ tail : Fin B → Fin N,
          Real.exp (θ * ∑ ℓ : Fin (c + 1),
            M.badInd B (fun t : Fin B =>
              concatPath (s + c * B) B ω₁ tail
                ⟨s + ℓ.val * B + 1 + t.val, hidx_split ℓ t⟩)) =
          pref * Real.exp (θ * M.badInd B tail) := by
        intro tail
        rw [Fin.sum_univ_castSucc, mul_add, Real.exp_add]
        congr 1
        · dsimp only [pref]
          congr 2
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          congr 1
          funext t
          have hle : s + ℓ.val * B + 1 + t.val ≤ s + c * B := by
            have := block_idx_lt s c B ℓ t
            omega
          simp only [Fin.coe_castSucc, concatPath, hle, ↓reduceDIte]
        · congr 3
          funext t
          have hgt : ¬ (s + c * B + 1 + t.val ≤ s + c * B) := by omega
          simp only [Fin.val_last, concatPath, hgt, ↓reduceDIte]
          exact congrArg tail (Fin.ext (by dsimp; omega))
      simp_rw [hfactor]
      have hpull : ∑ tail : Fin B → Fin N,
          M.tailProb z B tail * (pref * Real.exp (θ * M.badInd B tail)) =
          pref * ∑ tail : Fin B → Fin N, M.tailProb z B tail * Real.exp (θ * M.badInd B tail) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun tail _ => by ring
      rw [hpull]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      obtain ⟨B', hB'⟩ := Nat.exists_eq_succ_of_ne_zero hB.ne'
      subst hB'
      rw [M.tailProb_succ_eq_dirac z B' (fun tail => Real.exp (θ * M.badInd (B' + 1) tail))]
      have hy_le : ∀ y : Fin N,
          M.pathExp (dirac y) B' (fun tail => Real.exp (θ * M.badInd (B' + 1) tail)) ≤
            1 + Real.exp θ * M.pStar (B' + 1) := by
        intro y
        have hlin : ∀ tail : Fin (B' + 1) → Fin N,
            Real.exp (θ * M.badInd (B' + 1) tail) =
              1 + (Real.exp θ - 1) * M.badInd (B' + 1) tail := by
          intro tail
          classical
          unfold badInd
          split_ifs <;> simp
        simp_rw [hlin]
        rw [M.pathExp_add, M.pathExp_const, sum_dirac, mul_one, M.pathExp_mul_const]
        have hbb : M.pathExp (dirac y) B' (fun tail => M.badInd (B' + 1) tail) =
            M.badBlockProb y (B' + 1) := by
          unfold badBlockProb
          simp only [Nat.succ_pos, ↓reduceDIte]
          rfl
        rw [hbb]
        have h1e : 0 ≤ Real.exp θ - 1 := sub_nonneg.mpr (Real.one_le_exp hθ)
        have hprob_nn := M.badBlockProb_nonneg y (B' + 1)
        have hprob_le := M.badBlockProb_le_pStar y (B' + 1)
        nlinarith [Real.exp_pos θ]
      calc ∑ y : Fin N, M.P z y * M.pathExp (dirac y) B'
              (fun tail => Real.exp (θ * M.badInd (B' + 1) tail))
          ≤ ∑ y : Fin N, M.P z y * (1 + Real.exp θ * M.pStar (B' + 1)) :=
            Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hy_le y) (M.hP_nonneg z y)
        _ = (∑ y : Fin N, M.P z y) * (1 + Real.exp θ * M.pStar (B' + 1)) :=
            (Finset.sum_mul _ _ _).symm
        _ = 1 + Real.exp θ * M.pStar (B' + 1) := by rw [M.hP_rowSum z, one_mul]
    have hfac_nn : 0 ≤ 1 + Real.exp θ * M.pStar B := by
      have := M.pStar_nonneg B
      positivity
    calc ∑ ω₁ : Fin (s + c * B + 1) → Fin N,
          M.pathProb M.π (s + c * B) ω₁ *
            ∑ tail : Fin B → Fin N,
              M.tailProb (ω₁ (Fin.last (s + c * B))) B tail *
                Real.exp (θ * ∑ ℓ : Fin (c + 1),
                  M.badInd B (fun t : Fin B =>
                    concatPath (s + c * B) B ω₁ tail
                      ⟨s + ℓ.val * B + 1 + t.val, hidx_split ℓ t⟩))
        ≤ ∑ ω₁ : Fin (s + c * B + 1) → Fin N,
          M.pathProb M.π (s + c * B) ω₁ *
            (Real.exp (θ * ∑ ℓ : Fin c,
                M.badInd B (fun t : Fin B =>
                  ω₁ ⟨s + ℓ.val * B + 1 + t.val, block_idx_lt s c B ℓ t⟩)) *
              (1 + Real.exp θ * M.pStar B)) := by
          refine Finset.sum_le_sum fun ω₁ _ =>
            mul_le_mul_of_nonneg_left (hinner ω₁) (M.pathProb_nonneg M.hπ_nonneg _ _)
      _ = M.pathExp M.π (s + c * B)
            (fun ω₁ => Real.exp (θ * ∑ ℓ : Fin c,
              M.badInd B (fun t : Fin B =>
                ω₁ ⟨s + ℓ.val * B + 1 + t.val, block_idx_lt s c B ℓ t⟩))) *
            (1 + Real.exp θ * M.pStar B) := by
          unfold pathExp
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ω₁ _ => by ring
      _ ≤ (1 + Real.exp θ * M.pStar B) ^ c * (1 + Real.exp θ * M.pStar B) :=
          mul_le_mul_of_nonneg_right ih hfac_nn
      _ = (1 + Real.exp θ * M.pStar B) ^ (c + 1) := (pow_succ _ _).symm

lemma interleaved_block_bound_zero {α : ℝ} (hα0 : 0 < α) (hα : α ≤ M.alpha0)
    {B : ℕ} (hB0 : M.B0 α ≤ B) (n : ℕ) :
    M.pathExp M.π (n + B)
      (fun ω => ∏ j : Fin n, (M.rhoBuf α B (winStates B j.val (by omega) ω)) ^ 2) ≤
      2 * Real.exp (-M.aParam α * (n : ℝ)) := by
  have hB : 0 < B := lt_of_lt_of_le (M.B0_pos α) hB0
  have hB_rpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have ha0 : 0 < M.aParam α := M.aParam_pos hα0
  have ha1 : M.aParam α ≤ 1 / 4 := M.aParam_le_quarter (hα.trans M.alpha0_le_c0)
  have h1a_pos : 0 < 1 - M.aParam α := by linarith
  have hb0 : 0 < bExp α B := by unfold bExp; positivity
  have h1b_pos : 0 < 1 + bExp α B := by linarith
  have hβ0 : 0 < M.betaParam α B := M.betaParam_pos hα0 hα hB
  have hβ_le : M.betaParam α B ≤ M.cStar / 2 := M.betaParam_le_half_cStar hα0 hα hB
  let Nn : (Fin (n + B + 1) → Fin N) → ℝ := fun ω =>
    ∑ j : Fin n, M.badInd B (winStates B j.val (by omega) ω)
  have hprod_le : ∀ ω : Fin (n + B + 1) → Fin N,
      (∏ j : Fin n, (M.rhoBuf α B (winStates B j.val (by omega) ω)) ^ 2) ≤
        Real.exp (-2 * M.aParam α * (n : ℝ)) * Real.exp (M.betaParam α B * Nn ω) := by
    intro ω
    have hterm : ∀ j : Fin n,
        (M.rhoBuf α B (winStates B j.val (by omega) ω)) ^ 2 =
          (1 - M.aParam α) ^ 2 *
            Real.exp (M.betaParam α B * M.badInd B (winStates B j.val (by omega) ω)) := by
      intro j
      classical
      unfold rhoBuf badInd betaParam
      split_ifs
      · simp
      · rw [mul_one, mul_comm (2 : ℝ), Real.exp_mul, Real.exp_log (div_pos h1b_pos h1a_pos),
          Real.rpow_two]
        field_simp [h1a_pos.ne']
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    have h1a_exp : 1 - M.aParam α ≤ Real.exp (-M.aParam α) := by
      linarith [Real.add_one_le_exp (-M.aParam α)]
    have hsq : (1 - M.aParam α) ^ 2 ≤ Real.exp (-2 * M.aParam α) := by
      have h1 : (1 - M.aParam α) ^ 2 ≤ (Real.exp (-M.aParam α)) ^ 2 :=
        pow_le_pow_left₀ h1a_pos.le h1a_exp 2
      have h2 : (Real.exp (-M.aParam α)) ^ 2 = Real.exp (-2 * M.aParam α) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      linarith
    calc ((1 - M.aParam α) ^ 2) ^ n
        ≤ (Real.exp (-2 * M.aParam α)) ^ n := pow_le_pow_left₀ (sq_nonneg _) hsq n
      _ = Real.exp (-2 * M.aParam α * (n : ℝ)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  let Nres : Fin B → (Fin (n + B + 1) → Fin N) → ℝ := fun s ω =>
    ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val % B = s.val),
      M.badInd B (winStates B j.val (by omega) ω)
  have hpart : ∀ ω : Fin (n + B + 1) → Fin N, Nn ω = ∑ s : Fin B, Nres s ω := by
    intro ω
    dsimp only [Nn, Nres]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun j : Fin n => (⟨j.val % B, Nat.mod_lt j.val hB⟩ : Fin B))
      (t := (Finset.univ : Finset (Fin B))) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun s _ => ?_
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext j
    simp [Fin.ext_iff]
  have hjensen : ∀ ω : Fin (n + B + 1) → Fin N,
      Real.exp (M.betaParam α B * Nn ω) ≤
        (1 / (B : ℝ)) * ∑ s : Fin B, Real.exp (M.betaParam α B * (B : ℝ) * Nres s ω) := by
    intro ω
    have hsum_w : ∑ _s : Fin B, (1 / (B : ℝ)) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hB_rpos.ne']
    have hconv := ConvexOn.map_sum_le convexOn_exp (t := (Finset.univ : Finset (Fin B)))
      (w := fun _ => 1 / (B : ℝ))
      (p := fun s => M.betaParam α B * (B : ℝ) * Nres s ω)
      (fun _ _ => by positivity) hsum_w (fun _ _ => Set.mem_univ _)
    have harg : ∑ s : Fin B, (1 / (B : ℝ)) • (M.betaParam α B * (B : ℝ) * Nres s ω) =
        M.betaParam α B * Nn ω := by
      rw [hpart ω, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [smul_eq_mul]
      field_simp [hB_rpos.ne']
    rw [harg] at hconv
    simpa only [smul_eq_mul, ← Finset.mul_sum] using hconv
  let base : ℝ := 1 + Real.exp (M.betaParam α B * (B : ℝ)) * M.pStar B
  have hbase_ge1 : 1 ≤ base := by
    dsimp only [base]
    have := M.pStar_nonneg B
    linarith [mul_nonneg (Real.exp_pos (M.betaParam α B * (B : ℝ))).le this]
  have hres_bound : ∀ s : Fin B,
      M.pathExp M.π (n + B) (fun ω => Real.exp (M.betaParam α B * (B : ℝ) * Nres s ω)) ≤
        base ^ ((n : ℝ) / (B : ℝ) + 1) := by
    intro s
    by_cases hsn : n ≤ s.val
    · have hempty : Finset.univ.filter (fun j : Fin n => j.val % B = s.val) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro j _
        have hlt : j.val < B := lt_of_lt_of_le j.isLt (hsn.trans s.isLt.le)
        rw [Nat.mod_eq_of_lt hlt]
        omega
      have hzero : ∀ ω : Fin (n + B + 1) → Fin N,
          Real.exp (M.betaParam α B * (B : ℝ) * Nres s ω) = 1 := by
        intro ω
        dsimp only [Nres]
        rw [hempty, Finset.sum_empty, mul_zero, Real.exp_zero]
      simp_rw [hzero]
      rw [M.pathExp_const, M.hπ_sum, mul_one]
      exact Real.one_le_rpow hbase_ge1 (by positivity)
    · push_neg at hsn
      let c : ℕ := (n - 1 - s.val) / B + 1
      have hc_bound : s.val + c * B ≤ n + B := by
        have hdiv : ((n - 1 - s.val) / B) * B ≤ n - 1 - s.val := Nat.div_mul_le_self _ _
        have hmul : c * B = ((n - 1 - s.val) / B) * B + B := by dsimp only [c]; ring
        omega
      have hc_le_real : (c : ℝ) ≤ (n : ℝ) / (B : ℝ) + 1 := by
        have hdiv : ((n - 1 - s.val) / B) * B ≤ n := by
          have := Nat.div_mul_le_self (n - 1 - s.val) B
          omega
        have hreal : (((n - 1 - s.val) / B : ℕ) : ℝ) * (B : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast hdiv
        have hle_div : (((n - 1 - s.val) / B : ℕ) : ℝ) ≤ (n : ℝ) / (B : ℝ) :=
          (le_div_iff₀ hB_rpos).mpr hreal
        have hc_cast : (c : ℝ) = (((n - 1 - s.val) / B : ℕ) : ℝ) + 1 := by
          dsimp only [c]; push_cast; ring
        linarith
      have hNres_eq : ∀ ω : Fin (n + B + 1) → Fin N,
          Nres s ω = ∑ ℓ : Fin c,
            M.badInd B (fun t : Fin B =>
              ω ⟨s.val + ℓ.val * B + 1 + t.val, by
                have := block_idx_lt s.val c B ℓ t; omega⟩) := by
        intro ω
        dsimp only [Nres]
        symm
        refine Finset.sum_nbij (fun ℓ : Fin c => (⟨s.val + ℓ.val * B, by
            have hℓ : ℓ.val ≤ (n - 1 - s.val) / B := Nat.le_of_lt_succ ℓ.isLt
            have hm : ℓ.val * B ≤ ((n - 1 - s.val) / B) * B := Nat.mul_le_mul_right B hℓ
            have hd : ((n - 1 - s.val) / B) * B ≤ n - 1 - s.val := Nat.div_mul_le_self _ _
            omega⟩ : Fin n)) ?_ ?_ ?_ ?_
        · intro ℓ _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt s.isLt]
        · intro ℓ₁ _ ℓ₂ _ heq
          have hv : s.val + ℓ₁.val * B = s.val + ℓ₂.val * B := congrArg Fin.val heq
          have hm : ℓ₁.val * B = ℓ₂.val * B := by omega
          exact Fin.ext (Nat.eq_of_mul_eq_mul_right hB hm)
        · intro j hj
          have hmod : j.val % B = s.val := (Finset.mem_filter.mp hj).2
          have hdiv_add := Nat.div_add_mod j.val B
          have hq_le : j.val / B < c := by
            have h1 : B * (j.val / B) ≤ n - 1 - s.val := by omega
            have h2 : j.val / B ≤ (n - 1 - s.val) / B := by
              refine (Nat.le_div_iff_mul_le hB).mpr ?_
              rw [Nat.mul_comm]
              exact h1
            dsimp only [c]; omega
          refine ⟨⟨j.val / B, hq_le⟩, Finset.mem_univ _, ?_⟩
          apply Fin.ext
          dsimp
          have hcomm : (j.val / B) * B = B * (j.val / B) := Nat.mul_comm _ _
          omega
        · intro ℓ _
          rfl
      simp_rw [hNres_eq]
      have hext := M.pathExp_extend_right M.π hc_bound
        (fun ω : Fin (s.val + c * B + 1) → Fin N =>
          Real.exp (M.betaParam α B * (B : ℝ) * ∑ ℓ : Fin c,
            M.badInd B (fun t : Fin B => ω ⟨s.val + ℓ.val * B + 1 + t.val, block_idx_lt s.val c B ℓ t⟩)))
      rw [hext]
      have hpeel := M.residue_block_peel hB s.val c (mul_nonneg hβ0.le hB_rpos.le)
      refine hpeel.trans ?_
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hbase_ge1 hc_le_real
  have hE_exp : M.pathExp M.π (n + B) (fun ω => Real.exp (M.betaParam α B * Nn ω)) ≤
      2 * Real.exp (M.aParam α * (n : ℝ)) := by
    have h1 := M.pathExp_mono M.hπ_nonneg (n + B) hjensen
    rw [M.pathExp_mul_const] at h1
    have hswap : M.pathExp M.π (n + B)
        (fun ω => ∑ s : Fin B, Real.exp (M.betaParam α B * (B : ℝ) * Nres s ω)) =
        ∑ s : Fin B, M.pathExp M.π (n + B)
          (fun ω => Real.exp (M.betaParam α B * (B : ℝ) * Nres s ω)) := by
      unfold pathExp
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hswap] at h1
    have havg : (1 / (B : ℝ)) * ∑ s : Fin B, M.pathExp M.π (n + B)
        (fun ω => Real.exp (M.betaParam α B * (B : ℝ) * Nres s ω)) ≤
        base ^ ((n : ℝ) / (B : ℝ) + 1) := by
      have hsum : ∑ s : Fin B, M.pathExp M.π (n + B)
          (fun ω => Real.exp (M.betaParam α B * (B : ℝ) * Nres s ω)) ≤
          (B : ℝ) * base ^ ((n : ℝ) / (B : ℝ) + 1) := by
        calc _ ≤ ∑ _s : Fin B, base ^ ((n : ℝ) / (B : ℝ) + 1) :=
              Finset.sum_le_sum fun s _ => hres_bound s
          _ = (B : ℝ) * base ^ ((n : ℝ) / (B : ℝ) + 1) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (B : ℝ))
      have hsimp : (1 / (B : ℝ)) * ((B : ℝ) * base ^ ((n : ℝ) / (B : ℝ) + 1)) =
          base ^ ((n : ℝ) / (B : ℝ) + 1) := by field_simp [hB_rpos.ne']
      linarith
    have hbase_le : base ≤ 1 + M.K1 * Real.exp (-M.cStar * (B : ℝ) / 2) := by
      dsimp only [base]
      have hp := M.markov_emp_freq_concentration hB
      have hmul : Real.exp (M.betaParam α B * (B : ℝ)) * M.pStar B ≤
          M.K1 * Real.exp (-M.cStar * (B : ℝ) / 2) := by
        calc Real.exp (M.betaParam α B * (B : ℝ)) * M.pStar B
            ≤ Real.exp (M.betaParam α B * (B : ℝ)) * (M.K1 * Real.exp (-M.cStar * (B : ℝ))) :=
              mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le
          _ = M.K1 * Real.exp ((M.betaParam α B - M.cStar) * (B : ℝ)) := by
              have hadd : Real.exp (M.betaParam α B * (B : ℝ)) * Real.exp (-M.cStar * (B : ℝ)) =
                  Real.exp ((M.betaParam α B - M.cStar) * (B : ℝ)) := by
                rw [← Real.exp_add]; congr 1; ring
              rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, hadd]
          _ ≤ M.K1 * Real.exp (-M.cStar * (B : ℝ) / 2) := by
              apply mul_le_mul_of_nonneg_left _ M.K1_pos.le
              apply Real.exp_le_exp.mpr
              nlinarith
      linarith
    set η := M.K1 * Real.exp (-M.cStar * (B : ℝ) / 2)
    have hη_nn : 0 ≤ η := mul_nonneg M.K1_pos.le (Real.exp_pos _).le
    have hη_le1 : η ≤ 1 := M.B0_exp_le_one hB0
    have hη_div : η / (B : ℝ) ≤ M.aParam α := M.B0_exp_div_le_a hα0 hB0
    have hbase_pos : 0 < base := lt_of_lt_of_le zero_lt_one hbase_ge1
    have hpow_split : base ^ ((n : ℝ) / (B : ℝ) + 1) = base * base ^ ((n : ℝ) / (B : ℝ)) := by
      rw [Real.rpow_add hbase_pos, Real.rpow_one, mul_comm]
    have hfac1 : base ≤ 2 := by linarith
    have hfac2 : base ^ ((n : ℝ) / (B : ℝ)) ≤ Real.exp (M.aParam α * (n : ℝ)) := by
      have h1e : base ≤ Real.exp η := hbase_le.trans (by linarith [Real.add_one_le_exp η])
      calc base ^ ((n : ℝ) / (B : ℝ))
          ≤ (Real.exp η) ^ ((n : ℝ) / (B : ℝ)) :=
            Real.rpow_le_rpow hbase_pos.le h1e (by positivity)
        _ = Real.exp (η * ((n : ℝ) / (B : ℝ))) := (Real.exp_mul η _).symm
        _ ≤ Real.exp (M.aParam α * (n : ℝ)) := by
            apply Real.exp_le_exp.mpr
            have hrew : η * ((n : ℝ) / (B : ℝ)) = (η / (B : ℝ)) * (n : ℝ) := by ring
            rw [hrew]
            exact mul_le_mul_of_nonneg_right hη_div (Nat.cast_nonneg n)
    have hprod_fac : base * base ^ ((n : ℝ) / (B : ℝ)) ≤ 2 * Real.exp (M.aParam α * (n : ℝ)) :=
      mul_le_mul hfac1 hfac2 (Real.rpow_nonneg hbase_pos.le _) (by norm_num)
    linarith [h1, havg, hpow_split, hprod_fac]
  have hmain := M.pathExp_mono M.hπ_nonneg (n + B) hprod_le
  rw [M.pathExp_mul_const] at hmain
  have hmul := mul_le_mul_of_nonneg_left hE_exp (Real.exp_pos (-2 * M.aParam α * (n : ℝ))).le
  have hcombine : Real.exp (-2 * M.aParam α * (n : ℝ)) * (2 * Real.exp (M.aParam α * (n : ℝ))) =
      2 * Real.exp (-M.aParam α * (n : ℝ)) := by
    have : Real.exp (-2 * M.aParam α * (n : ℝ)) * Real.exp (M.aParam α * (n : ℝ)) =
        Real.exp (-M.aParam α * (n : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  linarith

theorem interleaved_block_bound {α : ℝ} (hα0 : 0 < α) (hα : α ≤ M.alpha0)
    {B : ℕ} (hB0 : M.B0 α ≤ B) (m n T : ℕ) (hT : m + n + B ≤ T) :
    M.pathExp M.π T
      (fun ω => ∏ j ∈ Finset.Ico m (m + n),
        if hj : j + B ≤ T then (M.rhoBuf α B (winStates B j hj ω)) ^ 2 else 1) ≤
      2 * Real.exp (-M.aParam α * (n : ℝ)) := by
  have hT' : n + B + m ≤ T := by omega
  have hrewrite :
      M.pathExp M.π T
        (fun ω => ∏ j ∈ Finset.Ico m (m + n),
          if hj : j + B ≤ T then (M.rhoBuf α B (winStates B j hj ω)) ^ 2 else 1) =
      M.pathExp M.π T
        (fun ω => ∏ j : Fin n,
          (M.rhoBuf α B (fun t : Fin B => ω ⟨m + j.val + 1 + t.val, by omega⟩)) ^ 2) := by
    unfold pathExp
    refine Finset.sum_congr rfl fun ω _ => ?_
    congr 1
    symm
    refine Finset.prod_nbij (fun j : Fin n => m + j.val) ?_ ?_ ?_ ?_
    · intro j _
      simp only [Finset.mem_Ico]
      omega
    · intro j₁ _ j₂ _ heq
      dsimp only at heq
      exact Fin.ext (by omega)
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_Ico] at hj
      refine ⟨⟨j - m, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · intro j _
      have hj : m + j.val + B ≤ T := by omega
      simp only [hj, ↓reduceDIte]
      rfl
  rw [hrewrite]
  have hext := M.pathExp_extend_right M.π hT'
    (fun ω : Fin (n + B + m + 1) → Fin N =>
      ∏ j : Fin n,
        (M.rhoBuf α B (fun t : Fin B => ω ⟨m + j.val + 1 + t.val, by omega⟩)) ^ 2)
  rw [hext]
  have hshift := M.pathExp_shift_stationary (n + B) m
    (fun ω : Fin (n + B + 1) → Fin N =>
      ∏ j : Fin n, (M.rhoBuf α B (winStates B j.val (by omega) ω)) ^ 2)
  have hfun_eq :
      (fun ω : Fin (n + B + m + 1) → Fin N =>
        ∏ j : Fin n, (M.rhoBuf α B (fun t : Fin B => ω ⟨m + j.val + 1 + t.val, by omega⟩)) ^ 2) =
      (fun ω : Fin (n + B + m + 1) → Fin N =>
        ∏ j : Fin n,
          (M.rhoBuf α B (winStates (T := n + B) B j.val (by omega)
            (fun i => ω ⟨m + i.val, by omega⟩))) ^ 2) := by
    funext ω
    refine Finset.prod_congr rfl fun j _ => ?_
    apply congrArg (fun x : ℝ => x ^ 2)
    apply congrArg (M.rhoBuf α B)
    funext t
    exact congrArg ω (Fin.ext (by dsimp [winStates]; omega))
  rw [hfun_eq, hshift]
  exact M.interleaved_block_bound_zero hα0 hα hB0 n

-- Section 7: Lemma 6 (Poisson potential and martingale fourth-moment noise control).

def bar_h (s : Fin N) : EuclideanSpace ℝ (Fin d) :=
  ∑ s' : Fin N, M.P s s' • M.ξ_vec (s, s')

lemma norm_bar_h_le (s : Fin N) : ‖M.bar_h s‖ ≤ M.M_ξ := by
  calc ‖M.bar_h s‖
      ≤ ∑ s' : Fin N, ‖M.P s s' • M.ξ_vec (s, s')‖ := norm_sum_le _ _
    _ ≤ ∑ s' : Fin N, M.P s s' * M.M_ξ := by
        refine Finset.sum_le_sum fun s' _ => ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (M.hP_nonneg s s')]
        exact mul_le_mul_of_nonneg_left (M.norm_ξ_le _) (M.hP_nonneg s s')
    _ = (∑ s' : Fin N, M.P s s') * M.M_ξ := (Finset.sum_mul _ _ _).symm
    _ = M.M_ξ := by rw [M.hP_rowSum s, one_mul]

lemma sum_π_bar_h : ∑ s : Fin N, M.π s • M.bar_h s = 0 := by
  have h1 : ∑ s : Fin N, M.π s • M.bar_h s =
      ∑ s : Fin N, ∑ s' : Fin N, (M.π s * M.P s s') • M.ξ_vec (s, s') := by
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold bar_h
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun s' _ => by rw [smul_smul]
  rw [h1]
  exact M.ξ_mean_zero

def P_pow_apply (t : ℕ) (f : Fin N → EuclideanSpace ℝ (Fin d)) (s : Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ y : Fin N, (M.P ^ t) s y • f y

lemma P_pow_apply_zero (f : Fin N → EuclideanSpace ℝ (Fin d)) (s : Fin N) :
    M.P_pow_apply 0 f s = f s := by
  unfold P_pow_apply
  have h1 : ∀ y : Fin N, (M.P ^ 0) s y • f y = if y = s then f s else 0 := by
    intro y
    rw [pow_zero, Matrix.one_apply]
    by_cases h : y = s
    · subst h; simp
    · have h' : s ≠ y := Ne.symm h
      simp [h, h']
  simp_rw [h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma P_pow_apply_succ (t : ℕ) (f : Fin N → EuclideanSpace ℝ (Fin d)) (s : Fin N) :
    M.P_pow_apply (t + 1) f s = ∑ s' : Fin N, M.P s s' • M.P_pow_apply t f s' := by
  unfold P_pow_apply
  have h1 : ∑ s' : Fin N, M.P s s' • ∑ y : Fin N, (M.P ^ t) s' y • f y =
      ∑ y : Fin N, (∑ s' : Fin N, M.P s s' * (M.P ^ t) s' y) • f y := by
    calc ∑ s' : Fin N, M.P s s' • ∑ y : Fin N, (M.P ^ t) s' y • f y
        = ∑ s' : Fin N, ∑ y : Fin N, (M.P s s' * (M.P ^ t) s' y) • f y := by
          refine Finset.sum_congr rfl fun s' _ => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun y _ => by rw [smul_smul]
      _ = ∑ y : Fin N, ∑ s' : Fin N, (M.P s s' * (M.P ^ t) s' y) • f y := Finset.sum_comm
      _ = ∑ y : Fin N, (∑ s' : Fin N, M.P s s' * (M.P ^ t) s' y) • f y := by
          refine Finset.sum_congr rfl fun y _ => Finset.sum_smul.symm
  rw [h1]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [pow_succ', Matrix.mul_apply]

lemma norm_P_pow_bar_h_le (t : ℕ) (s : Fin N) :
    ‖M.P_pow_apply t M.bar_h s‖ ≤ 8 * M.M_ξ * M.kappa ^ t := by
  have hcent : M.P_pow_apply t M.bar_h s =
      ∑ y : Fin N, ((M.P ^ t) s y - M.π y) • M.bar_h y := by
    unfold P_pow_apply
    have hsub : ∑ y : Fin N, ((M.P ^ t) s y - M.π y) • M.bar_h y =
        (∑ y : Fin N, (M.P ^ t) s y • M.bar_h y) - ∑ y : Fin N, M.π y • M.bar_h y := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => sub_smul _ _ _
    rw [hsub, M.sum_π_bar_h, sub_zero]
  rw [hcent]
  calc ‖∑ y : Fin N, ((M.P ^ t) s y - M.π y) • M.bar_h y‖
      ≤ ∑ y : Fin N, ‖((M.P ^ t) s y - M.π y) • M.bar_h y‖ := norm_sum_le _ _
    _ ≤ ∑ y : Fin N, |(M.P ^ t) s y - M.π y| * M.M_ξ := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (M.norm_bar_h_le y) (abs_nonneg _)
    _ = (∑ y : Fin N, |(M.P ^ t) s y - M.π y|) * M.M_ξ := (Finset.sum_mul _ _ _).symm
    _ ≤ (8 * M.kappa ^ t) * M.M_ξ :=
        mul_le_mul_of_nonneg_right (M.doeblin_geom_decay t s) M.M_ξ_nonneg
    _ = 8 * M.M_ξ * M.kappa ^ t := by ring

def M_g : ℝ := 8 * M.M_ξ / (1 - M.kappa)

lemma M_g_nonneg : 0 ≤ M.M_g := by
  unfold M_g
  have h1 : 0 < 1 - M.kappa := sub_pos.mpr M.kappa_lt_one
  have h2 := M.M_ξ_nonneg
  positivity

lemma summable_P_pow_bar_h_norm (s : Fin N) :
    Summable (fun t : ℕ => ‖M.P_pow_apply t M.bar_h s‖) := by
  have hgeom : Summable (fun t : ℕ => 8 * M.M_ξ * M.kappa ^ t) :=
    (summable_geometric_of_lt_one M.kappa_pos.le M.kappa_lt_one).mul_left (8 * M.M_ξ)
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun t => M.norm_P_pow_bar_h_le t s) hgeom

lemma summable_P_pow_bar_h (s : Fin N) :
    Summable (fun t : ℕ => M.P_pow_apply t M.bar_h s) :=
  (M.summable_P_pow_bar_h_norm s).of_norm

def poissonPotential (s : Fin N) : EuclideanSpace ℝ (Fin d) :=
  ∑' t : ℕ, M.P_pow_apply t M.bar_h s

lemma norm_poissonPotential_le (s : Fin N) : ‖M.poissonPotential s‖ ≤ M.M_g := by
  have hgeom : Summable (fun t : ℕ => 8 * M.M_ξ * M.kappa ^ t) :=
    (summable_geometric_of_lt_one M.kappa_pos.le M.kappa_lt_one).mul_left (8 * M.M_ξ)
  calc ‖M.poissonPotential s‖
      ≤ ∑' t : ℕ, ‖M.P_pow_apply t M.bar_h s‖ :=
        norm_tsum_le_tsum_norm (M.summable_P_pow_bar_h_norm s)
    _ ≤ ∑' t : ℕ, 8 * M.M_ξ * M.kappa ^ t :=
        (M.summable_P_pow_bar_h_norm s).tsum_le_tsum (fun t => M.norm_P_pow_bar_h_le t s) hgeom
    _ = 8 * M.M_ξ * ∑' t : ℕ, M.kappa ^ t := tsum_mul_left
    _ = 8 * M.M_ξ * (1 - M.kappa)⁻¹ := by
        rw [tsum_geometric_of_lt_one M.kappa_pos.le M.kappa_lt_one]
    _ = M.M_g := by unfold M_g; rw [div_eq_mul_inv]

theorem poisson_eq (s : Fin N) :
    M.poissonPotential s - ∑ s' : Fin N, M.P s s' • M.poissonPotential s' = M.bar_h s := by
  have h0 : M.poissonPotential s =
      M.P_pow_apply 0 M.bar_h s + ∑' t : ℕ, M.P_pow_apply (t + 1) M.bar_h s :=
    (M.summable_P_pow_bar_h s).tsum_eq_zero_add
  have htail : ∑ s' : Fin N, M.P s s' • M.poissonPotential s' =
      ∑' t : ℕ, M.P_pow_apply (t + 1) M.bar_h s := by
    have hhs : HasSum (fun t : ℕ => ∑ s' : Fin N, M.P s s' • M.P_pow_apply t M.bar_h s')
        (∑ s' : Fin N, M.P s s' • M.poissonPotential s') := by
      refine hasSum_sum fun s' _ => ?_
      exact ((M.summable_P_pow_bar_h s').hasSum).const_smul (M.P s s')
    have hfun : (fun t : ℕ => ∑ s' : Fin N, M.P s s' • M.P_pow_apply t M.bar_h s') =
        (fun t : ℕ => M.P_pow_apply (t + 1) M.bar_h s) := by
      funext t
      exact (M.P_pow_apply_succ t M.bar_h s).symm
    rw [hfun] at hhs
    exact hhs.tsum_eq.symm
  rw [h0, M.P_pow_apply_zero, htail, add_sub_cancel_right]

-- Martingale difference decomposition and elementary fourth-moment bound.

def martDiff (s s' : Fin N) : EuclideanSpace ℝ (Fin d) :=
  M.ξ_vec (s, s') + M.poissonPotential s' - M.poissonPotential s

def M_D : ℝ := M.M_ξ + 2 * M.M_g

lemma M_D_nonneg : 0 ≤ M.M_D := by
  unfold M_D
  have h1 := M.M_ξ_nonneg
  have h2 := M.M_g_nonneg
  linarith

lemma norm_martDiff_le (s s' : Fin N) : ‖M.martDiff s s'‖ ≤ M.M_D := by
  unfold martDiff M_D
  calc ‖M.ξ_vec (s, s') + M.poissonPotential s' - M.poissonPotential s‖
      ≤ ‖M.ξ_vec (s, s') + M.poissonPotential s'‖ + ‖M.poissonPotential s‖ := norm_sub_le _ _
    _ ≤ ‖M.ξ_vec (s, s')‖ + ‖M.poissonPotential s'‖ + ‖M.poissonPotential s‖ := by
        linarith [norm_add_le (M.ξ_vec (s, s')) (M.poissonPotential s')]
    _ ≤ M.M_ξ + 2 * M.M_g := by
        linarith [M.norm_ξ_le (s, s'), M.norm_poissonPotential_le s', M.norm_poissonPotential_le s]

lemma martDiff_cond_zero (s : Fin N) :
    ∑ s' : Fin N, M.P s s' • M.martDiff s s' = 0 := by
  unfold martDiff
  simp only [smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hconst : ∑ s' : Fin N, M.P s s' • M.poissonPotential s = M.poissonPotential s := by
    rw [← Finset.sum_smul, M.hP_rowSum s, one_smul]
  rw [hconst]
  change M.bar_h s + ∑ s' : Fin N, M.P s s' • M.poissonPotential s' - M.poissonPotential s = 0
  have hpeq := M.poisson_eq s
  rw [← hpeq]
  abel

def martSum (n : ℕ) (ω : Fin (n + 1) → Fin N) : EuclideanSpace ℝ (Fin d) :=
  ∑ t : Fin n, M.martDiff (ω t.castSucc) (ω t.succ)

lemma martSum_succ (n : ℕ) (ω : Fin (n + 2) → Fin N) :
    M.martSum (n + 1) ω =
      M.martSum n (Fin.init ω) + M.martDiff (ω (Fin.last n).castSucc) (ω (Fin.last (n + 1))) := by
  unfold martSum
  rw [Fin.sum_univ_castSucc]
  rfl

lemma mart_orthog (n : ℕ) (v : (Fin (n + 1) → Fin N) → EuclideanSpace ℝ (Fin d)) :
    M.pathExp M.π (n + 1)
      (fun ω => @inner ℝ _ _ (v (Fin.init ω))
        (M.martDiff (ω (Fin.last n).castSucc) (ω (Fin.last (n + 1))))) = 0 := by
  rw [M.pathExp_split M.π n 1]
  refine Finset.sum_eq_zero fun ω₁ _ => ?_
  have hinner : ∑ tail : Fin 1 → Fin N,
      M.tailProb (ω₁ (Fin.last n)) 1 tail *
        @inner ℝ _ _ (v (Fin.init (concatPath n 1 ω₁ tail)))
          (M.martDiff (concatPath n 1 ω₁ tail (Fin.last n).castSucc)
            (concatPath n 1 ω₁ tail (Fin.last (n + 1)))) = 0 := by
    let e : Fin N ≃ (Fin 1 → Fin N) :=
      { toFun := fun y _ => y
        invFun := fun tail => tail 0
        left_inv := fun _ => rfl
        right_inv := fun tail => by funext i; fin_cases i; rfl }
    rw [← e.sum_comp]
    have hterm : ∀ y : Fin N,
        M.tailProb (ω₁ (Fin.last n)) 1 (e y) *
          @inner ℝ _ _ (v (Fin.init (concatPath n 1 ω₁ (e y))))
            (M.martDiff (concatPath n 1 ω₁ (e y) (Fin.last n).castSucc)
              (concatPath n 1 ω₁ (e y) (Fin.last (n + 1)))) =
        @inner ℝ _ _ (v ω₁) (M.P (ω₁ (Fin.last n)) y • M.martDiff (ω₁ (Fin.last n)) y) := by
      intro y
      have htp : M.tailProb (ω₁ (Fin.last n)) 1 (e y) = M.P (ω₁ (Fin.last n)) y := by
        unfold tailProb
        rw [Fin.prod_univ_one]
        simp [consState, e]
      have hinit : Fin.init (concatPath n 1 ω₁ (e y)) = ω₁ := by
        funext i
        have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
        simp [Fin.init, concatPath, hi]
      have hcs : concatPath n 1 ω₁ (e y) (Fin.last n).castSucc = ω₁ (Fin.last n) := by
        simp only [concatPath, Fin.coe_castSucc, Fin.val_last, le_refl, ↓reduceDIte]
        rfl
      have hlast : concatPath n 1 ω₁ (e y) (Fin.last (n + 1)) = y := by
        have hgt : ¬ (n + 1 ≤ n) := by omega
        simp [concatPath, hgt, e]
      rw [htp, hinit, hcs, hlast, inner_smul_right]
    simp_rw [hterm, ← inner_sum, M.martDiff_cond_zero, inner_zero_right]
  rw [hinner, mul_zero]

lemma mart_second_moment (n : ℕ) :
    M.pathExp M.π n (fun ω => ‖M.martSum n ω‖ ^ 2) ≤ (n : ℝ) * M.M_D ^ 2 := by
  induction n with
  | zero =>
    simp [martSum, pathExp]
  | succ n ih =>
    have hexp : ∀ ω : Fin (n + 2) → Fin N,
        ‖M.martSum (n + 1) ω‖ ^ 2 =
          ‖M.martSum n (Fin.init ω)‖ ^ 2 +
          2 * @inner ℝ _ _ (M.martSum n (Fin.init ω))
            (M.martDiff (ω (Fin.last n).castSucc) (ω (Fin.last (n + 1)))) +
          ‖M.martDiff (ω (Fin.last n).castSucc) (ω (Fin.last (n + 1)))‖ ^ 2 := by
      intro ω
      rw [M.martSum_succ, norm_add_sq_real]
    simp_rw [hexp]
    rw [M.pathExp_add, M.pathExp_add, M.pathExp_mul_const, M.mart_orthog n (M.martSum n),
      mul_zero, add_zero]
    have hprev : M.pathExp M.π (n + 1) (fun ω => ‖M.martSum n (Fin.init ω)‖ ^ 2) =
        M.pathExp M.π n (fun ω => ‖M.martSum n ω‖ ^ 2) :=
      M.pathExp_extend_right M.π (Nat.le_succ n) (fun ω => ‖M.martSum n ω‖ ^ 2)
    have hdiff : M.pathExp M.π (n + 1)
        (fun ω => ‖M.martDiff (ω (Fin.last n).castSucc) (ω (Fin.last (n + 1)))‖ ^ 2) ≤
        M.M_D ^ 2 := by
      calc M.pathExp M.π (n + 1)
              (fun ω => ‖M.martDiff (ω (Fin.last n).castSucc) (ω (Fin.last (n + 1)))‖ ^ 2)
          ≤ M.pathExp M.π (n + 1) (fun _ => M.M_D ^ 2) := by
            refine M.pathExp_mono M.hπ_nonneg (n + 1) fun ω => ?_
            have hb := M.norm_martDiff_le (ω (Fin.last n).castSucc) (ω (Fin.last (n + 1)))
            nlinarith [norm_nonneg (M.martDiff (ω (Fin.last n).castSucc) (ω (Fin.last (n + 1))))]
        _ = M.M_D ^ 2 := by rw [M.pathExp_const, M.hπ_sum, mul_one]
    rw [hprev]
    push_cast
    linarith

lemma mart_fourth_moment (n : ℕ) :
    M.pathExp M.π n (fun ω => ‖M.martSum n ω‖ ^ 4) ≤ 4 * (n : ℝ) ^ 2 * M.M_D ^ 4 := by
  induction n with
  | zero =>
    simp [martSum, pathExp]
  | succ n ih =>
    have hpt : ∀ ω : Fin (n + 2) → Fin N,
        ‖M.martSum (n + 1) ω‖ ^ 4 ≤
          ‖M.martSum n (Fin.init ω)‖ ^ 4 +
          4 * @inner ℝ _ _ ((‖M.martSum n (Fin.init ω)‖ ^ 2) • M.martSum n (Fin.init ω))
            (M.martDiff (ω (Fin.last n).castSucc) (ω (Fin.last (n + 1)))) +
          8 * M.M_D ^ 2 * ‖M.martSum n (Fin.init ω)‖ ^ 2 +
          3 * M.M_D ^ 4 := by
      intro ω
      rw [M.martSum_succ]
      set u := M.martSum n (Fin.init ω)
      set w := M.martDiff (ω (Fin.last n).castSucc) (ω (Fin.last (n + 1)))
      have hw : ‖w‖ ≤ M.M_D := M.norm_martDiff_le _ _
      have hw_nn : 0 ≤ ‖w‖ := norm_nonneg w
      have hu_nn : 0 ≤ ‖u‖ := norm_nonneg u
      have hMD_nn : 0 ≤ M.M_D := M.M_D_nonneg
      have hsq : ‖u + w‖ ^ 2 = ‖u‖ ^ 2 + 2 * @inner ℝ _ _ u w + ‖w‖ ^ 2 := norm_add_sq_real u w
      have h4 : ‖u + w‖ ^ 4 = (‖u + w‖ ^ 2) ^ 2 := by ring
      rw [h4, hsq, inner_smul_left]
      simp only [conj_trivial]
      have hcs : |@inner ℝ _ _ u w| ≤ ‖u‖ * ‖w‖ := abs_real_inner_le_norm u w
      have hcs_sq : (@inner ℝ _ _ u w) ^ 2 ≤ ‖u‖ ^ 2 * ‖w‖ ^ 2 := by
        rw [← sq_abs]
        have h1 : |@inner ℝ _ _ u w| ^ 2 ≤ (‖u‖ * ‖w‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hcs 2
        linarith [mul_pow ‖u‖ ‖w‖ 2]
      have hw2 : ‖w‖ ^ 2 ≤ M.M_D ^ 2 := pow_le_pow_left₀ hw_nn hw 2
      have hw3 : ‖w‖ ^ 3 ≤ M.M_D ^ 3 := pow_le_pow_left₀ hw_nn hw 3
      have hw4 : ‖w‖ ^ 4 ≤ M.M_D ^ 4 := pow_le_pow_left₀ hw_nn hw 4
      have ht1 : 2 * ‖u‖ ^ 2 * ‖w‖ ^ 2 ≤ 2 * M.M_D ^ 2 * ‖u‖ ^ 2 := by nlinarith
      have ht2 : 4 * (@inner ℝ _ _ u w) ^ 2 ≤ 4 * M.M_D ^ 2 * ‖u‖ ^ 2 := by
        have : ‖u‖ ^ 2 * ‖w‖ ^ 2 ≤ ‖u‖ ^ 2 * M.M_D ^ 2 :=
          mul_le_mul_of_nonneg_left hw2 (sq_nonneg _)
        linarith
      have ht3 : 4 * @inner ℝ _ _ u w * ‖w‖ ^ 2 ≤ 2 * M.M_D ^ 2 * ‖u‖ ^ 2 + 2 * M.M_D ^ 4 := by
        have hle1 : @inner ℝ _ _ u w ≤ ‖u‖ * ‖w‖ := real_inner_le_norm u w
        have hle2 : 4 * @inner ℝ _ _ u w * ‖w‖ ^ 2 ≤ 4 * ‖u‖ * ‖w‖ ^ 3 := by
          have := mul_le_mul_of_nonneg_right hle1 (sq_nonneg ‖w‖)
          linarith
        have hle3 : 4 * ‖u‖ * ‖w‖ ^ 3 ≤ 4 * ‖u‖ * M.M_D ^ 3 := by
          have := mul_le_mul_of_nonneg_left hw3 (by positivity : 0 ≤ 4 * ‖u‖)
          linarith
        have hy : 4 * ‖u‖ * M.M_D ^ 3 ≤ 2 * M.M_D ^ 2 * ‖u‖ ^ 2 + 2 * M.M_D ^ 4 := by
          nlinarith [sq_nonneg (M.M_D * ‖u‖ - M.M_D ^ 2)]
        linarith
      have hexp4 : (‖u‖ ^ 2 + 2 * @inner ℝ _ _ u w + ‖w‖ ^ 2) ^ 2 =
          ‖u‖ ^ 4 + 4 * (‖u‖ ^ 2 * @inner ℝ _ _ u w) + 2 * ‖u‖ ^ 2 * ‖w‖ ^ 2 +
            4 * (@inner ℝ _ _ u w) ^ 2 + 4 * @inner ℝ _ _ u w * ‖w‖ ^ 2 + ‖w‖ ^ 4 := by ring
      linarith
    have hmono := M.pathExp_mono M.hπ_nonneg (n + 1) hpt
    rw [M.pathExp_add, M.pathExp_add, M.pathExp_add, M.pathExp_mul_const,
      M.mart_orthog n (fun ω => (‖M.martSum n ω‖ ^ 2) • M.martSum n ω),
      mul_zero, add_zero, M.pathExp_mul_const, M.pathExp_const, M.hπ_sum, mul_one] at hmono
    have hprev4 : M.pathExp M.π (n + 1) (fun ω => ‖M.martSum n (Fin.init ω)‖ ^ 4) =
        M.pathExp M.π n (fun ω => ‖M.martSum n ω‖ ^ 4) :=
      M.pathExp_extend_right M.π (Nat.le_succ n) (fun ω => ‖M.martSum n ω‖ ^ 4)
    have hprev2 : M.pathExp M.π (n + 1) (fun ω => ‖M.martSum n (Fin.init ω)‖ ^ 2) =
        M.pathExp M.π n (fun ω => ‖M.martSum n ω‖ ^ 2) :=
      M.pathExp_extend_right M.π (Nat.le_succ n) (fun ω => ‖M.martSum n ω‖ ^ 2)
    rw [hprev4, hprev2] at hmono
    have h2m := M.mart_second_moment n
    have h8 : 8 * M.M_D ^ 2 * M.pathExp M.π n (fun ω => ‖M.martSum n ω‖ ^ 2) ≤
        8 * (n : ℝ) * M.M_D ^ 4 := by
      have h1 := mul_le_mul_of_nonneg_left h2m (by positivity : 0 ≤ 8 * M.M_D ^ 2)
      have hring : 8 * M.M_D ^ 2 * ((n : ℝ) * M.M_D ^ 2) = 8 * (n : ℝ) * M.M_D ^ 4 := by ring
      linarith
    have hMD4 : 0 ≤ M.M_D ^ 4 := by positivity
    have hquad : 4 * (n : ℝ) ^ 2 * M.M_D ^ 4 + 8 * (n : ℝ) * M.M_D ^ 4 + 3 * M.M_D ^ 4 ≤
        4 * ((n + 1 : ℕ) : ℝ) ^ 2 * M.M_D ^ 4 := by
      push_cast
      nlinarith
    linarith

def C4 : ℝ := 32 * M.M_D ^ 4 + 128 * M.M_g ^ 4

lemma C4_nonneg : 0 ≤ M.C4 := by unfold C4; positivity

lemma emp_noise_fourth_moment_zero {B : ℕ} (hB : 0 < B) :
    M.pathExp M.π B (fun ω => ‖M.barXiBuf B ω‖ ^ 4) ≤ M.C4 / (B : ℝ) ^ 2 := by
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hdecomp : ∀ ω : Fin (B + 1) → Fin N,
      ∑ t : Fin B, M.ξ_vec (ω t.castSucc, ω t.succ) =
        M.martSum B ω + (M.poissonPotential (ω 0) - M.poissonPotential (ω (Fin.last B))) := by
    intro ω
    have htele := fin_telescope_vec (fun i : Fin (B + 1) => M.poissonPotential (ω i))
    have hmart : M.martSum B ω =
        (∑ t : Fin B, M.ξ_vec (ω t.castSucc, ω t.succ)) +
        ∑ t : Fin B, (M.poissonPotential (ω t.succ) - M.poissonPotential (ω t.castSucc)) := by
      unfold martSum martDiff
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => by abel
    rw [hmart, htele]
    abel
  have hpt : ∀ ω : Fin (B + 1) → Fin N,
      ‖M.barXiBuf B ω‖ ^ 4 ≤
        (8 / (B : ℝ) ^ 4) * ‖M.martSum B ω‖ ^ 4 + 128 * M.M_g ^ 4 / (B : ℝ) ^ 4 := by
    intro ω
    unfold barXiBuf
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow, hdecomp ω]
    set u := M.martSum B ω
    set v := M.poissonPotential (ω 0) - M.poissonPotential (ω (Fin.last B))
    have hv : ‖v‖ ≤ 2 * M.M_g := by
      calc ‖M.poissonPotential (ω 0) - M.poissonPotential (ω (Fin.last B))‖
          ≤ ‖M.poissonPotential (ω 0)‖ + ‖M.poissonPotential (ω (Fin.last B))‖ := norm_sub_le _ _
        _ ≤ 2 * M.M_g := by linarith [M.norm_poissonPotential_le (ω 0), M.norm_poissonPotential_le (ω (Fin.last B))]
    have hv4 : ‖v‖ ^ 4 ≤ 16 * M.M_g ^ 4 := by
      have h1 : ‖v‖ ^ 4 ≤ (2 * M.M_g) ^ 4 := pow_le_pow_left₀ (norm_nonneg v) hv 4
      linarith [show (2 * M.M_g) ^ 4 = 16 * M.M_g ^ 4 by ring]
    have hpow4 : ‖u + v‖ ^ 4 ≤ 8 * (‖u‖ ^ 4 + ‖v‖ ^ 4) := by
      have htri : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
      have hsq : ‖u + v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
        nlinarith [norm_nonneg (u + v), sq_nonneg (‖u‖ - ‖v‖)]
      have h4 : ‖u + v‖ ^ 4 ≤ 4 * (‖u‖ ^ 2 + ‖v‖ ^ 2) ^ 2 := by
        have h1 := pow_le_pow_left₀ (sq_nonneg ‖u + v‖) hsq 2
        have h2 : (‖u + v‖ ^ 2) ^ 2 = ‖u + v‖ ^ 4 := by ring
        have h3 : (2 * (‖u‖ ^ 2 + ‖v‖ ^ 2)) ^ 2 = 4 * (‖u‖ ^ 2 + ‖v‖ ^ 2) ^ 2 := by ring
        linarith
      nlinarith [sq_nonneg (‖u‖ ^ 2 - ‖v‖ ^ 2)]
    have hmul := mul_le_mul_of_nonneg_left (hpow4.trans (by linarith : 8 * (‖u‖ ^ 4 + ‖v‖ ^ 4) ≤ 8 * ‖u‖ ^ 4 + 128 * M.M_g ^ 4))
      (by positivity : 0 ≤ (1 / (B : ℝ)) ^ 4)
    have hring : (1 / (B : ℝ)) ^ 4 * (8 * ‖u‖ ^ 4 + 128 * M.M_g ^ 4) =
        (8 / (B : ℝ) ^ 4) * ‖u‖ ^ 4 + 128 * M.M_g ^ 4 / (B : ℝ) ^ 4 := by ring
    linarith
  have hmono := M.pathExp_mono M.hπ_nonneg B hpt
  rw [M.pathExp_add, M.pathExp_mul_const, M.pathExp_const, M.hπ_sum, mul_one] at hmono
  have h4m := M.mart_fourth_moment B
  have hterm1 : (8 / (B : ℝ) ^ 4) * M.pathExp M.π B (fun ω => ‖M.martSum B ω‖ ^ 4) ≤
      32 * M.M_D ^ 4 / (B : ℝ) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left h4m (by positivity : 0 ≤ 8 / (B : ℝ) ^ 4)
    have hring : (8 / (B : ℝ) ^ 4) * (4 * (B : ℝ) ^ 2 * M.M_D ^ 4) =
        32 * M.M_D ^ 4 / (B : ℝ) ^ 2 := by field_simp [hBpos.ne']; ring
    linarith
  have hterm2 : 128 * M.M_g ^ 4 / (B : ℝ) ^ 4 ≤ 128 * M.M_g ^ 4 / (B : ℝ) ^ 2 := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have hB2 : (1 : ℝ) ≤ (B : ℝ) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (B : ℝ)]
  unfold C4
  have hadd : 32 * M.M_D ^ 4 / (B : ℝ) ^ 2 + 128 * M.M_g ^ 4 / (B : ℝ) ^ 2 =
      (32 * M.M_D ^ 4 + 128 * M.M_g ^ 4) / (B : ℝ) ^ 2 := by ring
  linarith

theorem emp_noise_fourth_moment {B : ℕ} (hB : 0 < B) (m T : ℕ) (hT : m + B + 1 ≤ T) :
    M.pathExp M.π T (fun ω => ‖M.barXiBuf B (winBuf B m hT ω)‖ ^ 4) ≤ M.C4 / (B : ℝ) ^ 2 := by
  have hT' : B + (m + 1) ≤ T := by omega
  have hext := M.pathExp_extend_right M.π hT'
    (fun ω : Fin (B + (m + 1) + 1) → Fin N =>
      ‖M.barXiBuf B (fun t : Fin (B + 1) => ω ⟨m + 1 + t.val, by omega⟩)‖ ^ 4)
  have hshift := M.pathExp_shift_stationary B (m + 1)
    (fun ω : Fin (B + 1) → Fin N => ‖M.barXiBuf B ω‖ ^ 4)
  have hcon : M.pathExp M.π T (fun ω => ‖M.barXiBuf B (winBuf B m hT ω)‖ ^ 4) =
      M.pathExp M.π (B + (m + 1))
        (fun ω => ‖M.barXiBuf B (fun t : Fin (B + 1) => ω ⟨m + 1 + t.val, by omega⟩)‖ ^ 4) := by
    exact hext
  rw [hcon, hshift]
  exact M.emp_noise_fourth_moment_zero hB

-- Section 8: Final assembly (Main Theorem FRL-480 v1).

lemma pathExp_π_eq_sum_dirac (T : ℕ) (f : (Fin (T + 1) → Fin N) → ℝ) :
    M.pathExp M.π T f = ∑ x : Fin N, M.π x * M.pathExp (dirac x) T f := by
  unfold pathExp pathProb
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hdir : ∀ x : Fin N,
      M.π x * (dirac x (ω 0) * (∏ t : Fin T, M.P (ω t.castSucc) (ω t.succ)) * f ω) =
        (M.π x * dirac x (ω 0)) * ((∏ t : Fin T, M.P (ω t.castSucc) (ω t.succ)) * f ω) :=
    fun x => by ring
  simp_rw [hdir, ← Finset.sum_mul]
  have hsum : ∑ x : Fin N, M.π x * dirac x (ω 0) = M.π (ω 0) := by
    simp [dirac]
  rw [hsum]
  ring

lemma stationary_badProb_le_pStar {B : ℕ} (hB : 0 < B) (m T : ℕ) (hT : m + B ≤ T) :
    M.pathExp M.π T (fun ω => M.badInd B (winStates B m hT ω)) ≤ M.pStar B := by
  obtain ⟨B', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hB.ne'
  have hT' : B' + (m + 1) ≤ T := by omega
  have hext := M.pathExp_extend_right M.π hT'
    (fun ω : Fin (B' + (m + 1) + 1) → Fin N =>
      M.badInd (B' + 1) (fun t : Fin (B' + 1) => ω ⟨m + 1 + t.val, by omega⟩))
  have hshift := M.pathExp_shift_stationary B' (m + 1)
    (fun ω : Fin (B' + 1) → Fin N => M.badInd (B' + 1) ω)
  have hcon : M.pathExp M.π T (fun ω => M.badInd (B' + 1) (winStates (B' + 1) m hT ω)) =
      M.pathExp M.π (B' + (m + 1))
        (fun ω => M.badInd (B' + 1) (fun t : Fin (B' + 1) => ω ⟨m + 1 + t.val, by omega⟩)) := hext
  rw [hcon, hshift, M.pathExp_π_eq_sum_dirac]
  have hbb : ∀ x : Fin N, M.pathExp (dirac x) B' (fun ω => M.badInd (B' + 1) ω) =
      M.badBlockProb x (B' + 1) := by
    intro x
    unfold badBlockProb
    simp only [Nat.succ_pos, ↓reduceDIte]
    rfl
  simp_rw [hbb]
  calc ∑ x : Fin N, M.π x * M.badBlockProb x (B' + 1)
      ≤ ∑ x : Fin N, M.π x * M.pStar (B' + 1) :=
        Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (M.badBlockProb_le_pStar x (B' + 1)) (M.hπ_nonneg x)
    _ = (∑ x : Fin N, M.π x) * M.pStar (B' + 1) := (Finset.sum_mul _ _ _).symm
    _ = M.pStar (B' + 1) := by rw [M.hπ_sum, one_mul]

def K_B : ℝ :=
  (1 / M.c₀ + 2 * M.alpha0) * Real.sqrt M.C4 +
    4 * (1 + 2 * M.alpha0) * M.M_ξ ^ 2 * Real.sqrt M.K1 / M.cStar ^ 2

def K_L : ℝ := 2 * M.alpha0 * M.M_ξ ^ 2

lemma K_B_nonneg : 0 ≤ M.K_B := by
  unfold K_B
  have hc0 := M.c₀_pos
  have hα0 := M.alpha0_pos
  have hcs := M.cStar_pos
  positivity

lemma K_L_nonneg : 0 ≤ M.K_L := by
  unfold K_L
  have hα0 := M.alpha0_pos
  positivity

lemma uBuf_L2_bound {α : ℝ} (hα0 : 0 < α) (hα : α ≤ M.alpha0)
    {B L : ℕ} (hB : 0 < B) (hL : 0 < L) (m T : ℕ) (hT : m + B + 1 ≤ T) :
    Real.sqrt (M.pathExp M.π T (fun ω => (M.uBuf α B L (winBuf B m hT ω)) ^ 2)) ≤
      α * (M.K_B / (B : ℝ) + M.K_L / (L : ℝ)) := by
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hc0 := M.c₀_pos
  have hcs := M.cStar_pos
  have hα0_pos := M.alpha0_pos
  let f1 : (Fin (T + 1) → Fin N) → ℝ := fun ω =>
    (α / M.c₀ + 2 * α ^ 2) * ‖M.barXiBuf B (winBuf B m hT ω)‖ ^ 2
  let f2 : (Fin (T + 1) → Fin N) → ℝ := fun ω =>
    α * ((B : ℝ) + 2 * α) * M.M_ξ ^ 2 * M.badInd B (winStates B m (by omega) ω)
  let f3 : (Fin (T + 1) → Fin N) → ℝ := fun _ => 2 * α ^ 2 * M.M_ξ ^ 2 / (L : ℝ)
  have hu_eq : ∀ ω : Fin (T + 1) → Fin N,
      M.uBuf α B L (winBuf B m hT ω) = (f1 ω + f2 ω) + f3 ω := by
    intro ω
    classical
    dsimp only [f1, f2, f3]
    unfold uBuf badInd
    have hinit : Fin.init (winBuf B m hT ω) = winStates B m (by omega) ω := by
      funext t; rfl
    rw [hinit]
    split_ifs <;> ring
  simp_rw [hu_eq]
  have hw : ∀ ω ∈ (Finset.univ : Finset (Fin (T + 1) → Fin N)), 0 ≤ M.pathProb M.π T ω :=
    fun ω _ => M.pathProb_nonneg M.hπ_nonneg T ω
  have hmink1 := weighted_minkowski Finset.univ (M.pathProb M.π T) (fun ω => f1 ω + f2 ω) f3 hw
  have hmink2 := weighted_minkowski Finset.univ (M.pathProb M.π T) f1 f2 hw
  have hterm1 : Real.sqrt (M.pathExp M.π T (fun ω => (f1 ω) ^ 2)) ≤
      α * ((1 / M.c₀ + 2 * M.alpha0) * Real.sqrt M.C4) / (B : ℝ) := by
    have hsq : ∀ ω : Fin (T + 1) → Fin N,
        (f1 ω) ^ 2 = (α / M.c₀ + 2 * α ^ 2) ^ 2 * ‖M.barXiBuf B (winBuf B m hT ω)‖ ^ 4 := by
      intro ω; dsimp only [f1]; ring
    simp_rw [hsq]
    rw [M.pathExp_mul_const]
    have h4 := M.emp_noise_fourth_moment hB m T hT
    have hcoef : α / M.c₀ + 2 * α ^ 2 ≤ α * (1 / M.c₀ + 2 * M.alpha0) := by
      have : α * (1 / M.c₀ + 2 * M.alpha0) = α / M.c₀ + 2 * α * M.alpha0 := by ring
      nlinarith
    have hle : (α / M.c₀ + 2 * α ^ 2) ^ 2 *
          M.pathExp M.π T (fun ω => ‖M.barXiBuf B (winBuf B m hT ω)‖ ^ 4) ≤
        (α * (1 / M.c₀ + 2 * M.alpha0)) ^ 2 * (M.C4 / (B : ℝ) ^ 2) := by
      apply mul_le_mul (pow_le_pow_left₀ (by positivity) hcoef 2) h4
        (M.pathExp_nonneg M.hπ_nonneg T (fun _ => by positivity)) (by positivity)
    calc Real.sqrt ((α / M.c₀ + 2 * α ^ 2) ^ 2 *
              M.pathExp M.π T (fun ω => ‖M.barXiBuf B (winBuf B m hT ω)‖ ^ 4))
        ≤ Real.sqrt ((α * (1 / M.c₀ + 2 * M.alpha0)) ^ 2 * (M.C4 / (B : ℝ) ^ 2)) :=
          Real.sqrt_le_sqrt hle
      _ = α * ((1 / M.c₀ + 2 * M.alpha0) * Real.sqrt M.C4) / (B : ℝ) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_div M.C4_nonneg,
            Real.sqrt_sq (by positivity), Real.sqrt_sq hBpos.le]
          ring
  have hterm2 : Real.sqrt (M.pathExp M.π T (fun ω => (f2 ω) ^ 2)) ≤
      α * (4 * (1 + 2 * M.alpha0) * M.M_ξ ^ 2 * Real.sqrt M.K1 / M.cStar ^ 2) / (B : ℝ) := by
    have hbad_sq : ∀ ω : Fin (T + 1) → Fin N,
        (M.badInd B (winStates B m (by omega) ω)) ^ 2 = M.badInd B (winStates B m (by omega) ω) := by
      intro ω; classical unfold badInd; split_ifs <;> norm_num
    have hsq : ∀ ω : Fin (T + 1) → Fin N,
        (f2 ω) ^ 2 = (α * ((B : ℝ) + 2 * α) * M.M_ξ ^ 2) ^ 2 *
          M.badInd B (winStates B m (by omega) ω) := by
      intro ω
      dsimp only [f2]
      rw [mul_pow, hbad_sq ω]
    simp_rw [hsq]
    rw [M.pathExp_mul_const]
    have hp := (M.stationary_badProb_le_pStar hB m T (by omega)).trans
      (M.markov_emp_freq_concentration hB)
    have hle : (α * ((B : ℝ) + 2 * α) * M.M_ξ ^ 2) ^ 2 *
          M.pathExp M.π T (fun ω => M.badInd B (winStates B m (by omega) ω)) ≤
        (α * ((B : ℝ) + 2 * M.alpha0) * M.M_ξ ^ 2) ^ 2 * (M.K1 * Real.exp (-M.cStar * (B : ℝ))) := by
      have hfac : α * ((B : ℝ) + 2 * α) * M.M_ξ ^ 2 ≤ α * ((B : ℝ) + 2 * M.alpha0) * M.M_ξ ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) hα0.le) (sq_nonneg _)
      apply mul_le_mul (pow_le_pow_left₀ (by positivity) hfac 2) hp
        (M.pathExp_nonneg M.hπ_nonneg T (fun _ => M.badInd_nonneg _ _)) (by positivity)
    have hsqrt_exp : Real.sqrt (Real.exp (-M.cStar * (B : ℝ))) = Real.exp (-M.cStar * (B : ℝ) / 2) := by
      rw [← Real.exp_half]
    have hkill : ((B : ℝ) + 2 * M.alpha0) * Real.exp (-M.cStar * (B : ℝ) / 2) ≤
        4 * (1 + 2 * M.alpha0) / (M.cStar ^ 2 * (B : ℝ)) := by
      have hx := sq_mul_exp_neg_le_one (x := M.cStar * (B : ℝ) / 2) (by positivity)
      have hneg : -(M.cStar * (B : ℝ) / 2) = -M.cStar * (B : ℝ) / 2 := by ring
      rw [hneg] at hx
      have hB2_exp : (B : ℝ) ^ 2 * Real.exp (-M.cStar * (B : ℝ) / 2) ≤ 4 / M.cStar ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hcs)]
        have halg : (M.cStar * (B : ℝ) / 2) ^ 2 * Real.exp (-M.cStar * (B : ℝ) / 2) =
            ((B : ℝ) ^ 2 * Real.exp (-M.cStar * (B : ℝ) / 2) * M.cStar ^ 2) / 4 := by ring
        linarith
      have hB_exp : (B : ℝ) * Real.exp (-M.cStar * (B : ℝ) / 2) ≤ 4 / (M.cStar ^ 2 * (B : ℝ)) := by
        rw [le_div_iff₀ (mul_pos (sq_pos_of_pos hcs) hBpos)]
        have h1 := (le_div_iff₀ (sq_pos_of_pos hcs)).mp hB2_exp
        linarith
      have hlin : (B : ℝ) + 2 * M.alpha0 ≤ (1 + 2 * M.alpha0) * (B : ℝ) := by nlinarith
      calc ((B : ℝ) + 2 * M.alpha0) * Real.exp (-M.cStar * (B : ℝ) / 2)
          ≤ ((1 + 2 * M.alpha0) * (B : ℝ)) * Real.exp (-M.cStar * (B : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le
        _ = (1 + 2 * M.alpha0) * ((B : ℝ) * Real.exp (-M.cStar * (B : ℝ) / 2)) := by ring
        _ ≤ (1 + 2 * M.alpha0) * (4 / (M.cStar ^ 2 * (B : ℝ))) :=
            mul_le_mul_of_nonneg_left hB_exp (by positivity)
        _ = 4 * (1 + 2 * M.alpha0) / (M.cStar ^ 2 * (B : ℝ)) := by ring
    calc Real.sqrt ((α * ((B : ℝ) + 2 * α) * M.M_ξ ^ 2) ^ 2 *
              M.pathExp M.π T (fun ω => M.badInd B (winStates B m (by omega) ω)))
        ≤ Real.sqrt ((α * ((B : ℝ) + 2 * M.alpha0) * M.M_ξ ^ 2) ^ 2 *
              (M.K1 * Real.exp (-M.cStar * (B : ℝ)))) := Real.sqrt_le_sqrt hle
      _ = α * M.M_ξ ^ 2 * Real.sqrt M.K1 *
            (((B : ℝ) + 2 * M.alpha0) * Real.exp (-M.cStar * (B : ℝ) / 2)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul M.K1_pos.le,
            Real.sqrt_sq (by positivity), hsqrt_exp]
          ring
      _ ≤ α * M.M_ξ ^ 2 * Real.sqrt M.K1 * (4 * (1 + 2 * M.alpha0) / (M.cStar ^ 2 * (B : ℝ))) :=
          mul_le_mul_of_nonneg_left hkill (by positivity)
      _ = α * (4 * (1 + 2 * M.alpha0) * M.M_ξ ^ 2 * Real.sqrt M.K1 / M.cStar ^ 2) / (B : ℝ) := by
          ring
  have hterm3 : Real.sqrt (M.pathExp M.π T (fun ω => (f3 ω) ^ 2)) ≤ α * (M.K_L / (L : ℝ)) := by
    dsimp only [f3]
    rw [M.pathExp_const, M.hπ_sum, mul_one, Real.sqrt_sq (by positivity)]
    unfold K_L
    have h1 : 2 * α ^ 2 * M.M_ξ ^ 2 ≤ α * (2 * M.alpha0 * M.M_ξ ^ 2) := by
      have hαsq : α * α ≤ α * M.alpha0 := mul_le_mul_of_nonneg_left hα hα0.le
      have hmul := mul_le_mul_of_nonneg_right hαsq (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg M.M_ξ))
      linarith
    have h2 := div_le_div_of_nonneg_right h1 hLpos.le
    have hring : α * (2 * M.alpha0 * M.M_ξ ^ 2) / (L : ℝ) =
        α * (2 * M.alpha0 * M.M_ξ ^ 2 / (L : ℝ)) := by ring
    linarith
  have hcombine :
      α * ((1 / M.c₀ + 2 * M.alpha0) * Real.sqrt M.C4) / (B : ℝ) +
        α * (4 * (1 + 2 * M.alpha0) * M.M_ξ ^ 2 * Real.sqrt M.K1 / M.cStar ^ 2) / (B : ℝ) +
        α * (M.K_L / (L : ℝ)) =
      α * (M.K_B / (B : ℝ) + M.K_L / (L : ℝ)) := by
    unfold K_B
    ring
  unfold pathExp at hterm1 hterm2 hterm3 ⊢
  dsimp only at hmink1
  linarith only [hmink1, hmink2, hterm1, hterm2, hterm3, hcombine]

def C_const : ℝ :=
  max (Real.sqrt (Real.sqrt 2))
    (max (Real.sqrt (8 * Real.sqrt 2 * M.K_B / M.c₀))
         (Real.sqrt (8 * Real.sqrt 2 * M.K_L / M.c₀)))

lemma C_const_pos : 0 < M.C_const :=
  lt_of_lt_of_le (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by norm_num))) (le_max_left _ _)

def qParam (α : ℝ) : ℝ := Real.exp (-M.aParam α / 4)

lemma qParam_pos (α : ℝ) : 0 < M.qParam α := Real.exp_pos _

lemma qParam_lt_one {α : ℝ} (hα0 : 0 < α) : M.qParam α < 1 := by
  unfold qParam
  rw [Real.exp_lt_one_iff]
  linarith [M.aParam_pos hα0]

theorem frl_480_strong (θ₀ : EuclideanSpace ℝ (Fin d)) {α : ℝ}
    (hα0 : 0 < α) (hα : α ≤ M.alpha0)
    {B L : ℕ} (hB0 : M.B0 α ≤ B) (hL : 0 < L) (k : ℕ) :
    Real.sqrt (M.expectedSqError θ₀ α B L k) ≤
      M.C_const * ((M.qParam α) ^ k * ‖θ₀ - M.thetaStar‖ +
        (B : ℝ) ^ (-(1 : ℝ) / 2) + (L : ℝ) ^ (-(1 : ℝ) / 2)) := by
  have hB : 0 < B := lt_of_lt_of_le (M.B0_pos α) hB0
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hα1 : α ≤ (1 - M.γ) / (4 * (1 + M.γ ^ 2)) := hα.trans M.alpha0_le_quad
  have hα2 : α ≤ 1 / (2 * M.c₀) := hα.trans M.alpha0_le_c0
  have hB_c0 : 4 / M.c₀ ≤ (B : ℝ) := M.B0_ge_four_div_c0 hB0
  have ha0 : 0 < M.aParam α := M.aParam_pos hα0
  have ha1 : M.aParam α ≤ 1 / 4 := M.aParam_le_quarter hα2
  have hc0 := M.c₀_pos
  have hunroll := M.expectedSqError_unroll θ₀ hα0 hα1 hα2 hB hB_c0 hL k
  have hw : ∀ ω ∈ (Finset.univ : Finset (Fin (k + B + 1) → Fin N)),
      0 ≤ M.pathProb M.π (k + B) ω := fun ω _ => M.pathProb_nonneg M.hπ_nonneg _ ω
  -- 1. Initial-error product expectation bound.
  have hinit_exp :
      M.pathExp M.π (k + B)
        (fun ω => ∏ j ∈ Finset.range k,
          if hj : j < k then M.rhoBuf α B (winStates B j (by omega) ω) else 1) ≤
      Real.sqrt 2 * Real.exp (-M.aParam α * (k : ℝ) / 2) := by
    let P0 : (Fin (k + B + 1) → Fin N) → ℝ := fun ω =>
      ∏ j ∈ Finset.range k, if hj : j < k then M.rhoBuf α B (winStates B j (by omega) ω) else 1
    have hcs := weighted_cauchy_schwarz Finset.univ (M.pathProb M.π (k + B)) P0 (fun _ => 1) hw
    have hcs_lhs : ∑ ω : Fin (k + B + 1) → Fin N, M.pathProb M.π (k + B) ω * P0 ω * 1 =
        M.pathExp M.π (k + B) P0 := by
      unfold pathExp; simp
    have hcs_rhs1 : ∑ ω : Fin (k + B + 1) → Fin N, M.pathProb M.π (k + B) ω * (1 : ℝ) ^ 2 = 1 := by
      simp [M.sum_pathProb, M.hπ_sum]
    rw [hcs_lhs, hcs_rhs1, mul_one] at hcs
    have hsq_eq : (∑ ω : Fin (k + B + 1) → Fin N, M.pathProb M.π (k + B) ω * (P0 ω) ^ 2) =
        M.pathExp M.π (k + B)
          (fun ω => ∏ j ∈ Finset.Ico 0 (0 + k),
            if hj : j + B ≤ k + B then (M.rhoBuf α B (winStates B j hj ω)) ^ 2 else 1) := by
      unfold pathExp
      refine Finset.sum_congr rfl fun ω _ => ?_
      congr 1
      dsimp only [P0]
      rw [Nat.zero_add, ← Nat.Ico_zero_eq_range, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hjk : j < k := (Finset.mem_Ico.mp hj).2
      have hjB : j + B ≤ k + B := by omega
      simp only [hjk, hjB, ↓reduceDIte]
    have hL5 := M.interleaved_block_bound hα0 hα hB0 0 k (k + B) (by omega)
    rw [hsq_eq] at hcs
    have hle_sq : (M.pathExp M.π (k + B) P0) ^ 2 ≤ 2 * Real.exp (-M.aParam α * (k : ℝ)) :=
      hcs.trans hL5
    have hsqrt := Real.le_sqrt_of_sq_le hle_sq
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.exp_half] at hsqrt
    have heq : -M.aParam α * (k : ℝ) / 2 = -M.aParam α * (k : ℝ) / 2 := rfl
    exact hsqrt
  -- 2. Accumulated noise sum bound.
  have hnoise_term : ∀ m ∈ Finset.range k,
      M.pathExp M.π (k + B)
        (fun ω =>
          (∏ j ∈ Finset.Ico (m + 1) k,
            if hj : j < k then M.rhoBuf α B (winStates B j (by omega) ω) else 1) *
          (if hm : m < k then M.uBuf α B L (winBuf B m (by omega) ω) else 0)) ≤
      Real.sqrt 2 * Real.exp (-M.aParam α * ((k - 1 - m : ℕ) : ℝ) / 2) *
        (α * (M.K_B / (B : ℝ) + M.K_L / (L : ℝ))) := by
    intro m hm
    have hmk : m < k := Finset.mem_range.mp hm
    let Pm : (Fin (k + B + 1) → Fin N) → ℝ := fun ω =>
      ∏ j ∈ Finset.Ico (m + 1) k,
        if hj : j < k then M.rhoBuf α B (winStates B j (by omega) ω) else 1
    let Um : (Fin (k + B + 1) → Fin N) → ℝ := fun ω =>
      M.uBuf α B L (winBuf B m (by omega) ω)
    have hcs := weighted_cauchy_schwarz Finset.univ (M.pathProb M.π (k + B)) Pm Um hw
    have hcs_lhs : ∑ ω : Fin (k + B + 1) → Fin N, M.pathProb M.π (k + B) ω * Pm ω * Um ω =
        M.pathExp M.π (k + B)
          (fun ω =>
            (∏ j ∈ Finset.Ico (m + 1) k,
              if hj : j < k then M.rhoBuf α B (winStates B j (by omega) ω) else 1) *
            (if hm' : m < k then M.uBuf α B L (winBuf B m (by omega) ω) else 0)) := by
      unfold pathExp
      refine Finset.sum_congr rfl fun ω _ => ?_
      simp only [hmk, ↓reduceDIte, Pm, Um]
      ring
    rw [hcs_lhs] at hcs
    have hPm_nn : 0 ≤ ∑ ω : Fin (k + B + 1) → Fin N, M.pathProb M.π (k + B) ω * (Pm ω) ^ 2 :=
      Finset.sum_nonneg fun ω _ => mul_nonneg (M.pathProb_nonneg M.hπ_nonneg _ _) (sq_nonneg _)
    have hcs_sqrt :
        M.pathExp M.π (k + B)
          (fun ω =>
            (∏ j ∈ Finset.Ico (m + 1) k,
              if hj : j < k then M.rhoBuf α B (winStates B j (by omega) ω) else 1) *
            (if hm' : m < k then M.uBuf α B L (winBuf B m (by omega) ω) else 0)) ≤
        Real.sqrt (M.pathExp M.π (k + B) (fun ω => (Pm ω) ^ 2)) *
          Real.sqrt (M.pathExp M.π (k + B) (fun ω => (Um ω) ^ 2)) := by
      change _ ≤ Real.sqrt (∑ ω, M.pathProb M.π (k + B) ω * (Pm ω) ^ 2) *
          Real.sqrt (∑ ω, M.pathProb M.π (k + B) ω * (Um ω) ^ 2)
      rw [← Real.sqrt_mul hPm_nn]
      exact Real.le_sqrt_of_sq_le hcs
    have hPm_sq : M.pathExp M.π (k + B) (fun ω => (Pm ω) ^ 2) ≤
        2 * Real.exp (-M.aParam α * ((k - 1 - m : ℕ) : ℝ)) := by
      have heq_idx : m + 1 + (k - 1 - m) = k := by omega
      have heq_fn : M.pathExp M.π (k + B) (fun ω => (Pm ω) ^ 2) =
          M.pathExp M.π (k + B)
            (fun ω => ∏ j ∈ Finset.Ico (m + 1) (m + 1 + (k - 1 - m)),
              if hj : j + B ≤ k + B then (M.rhoBuf α B (winStates B j hj ω)) ^ 2 else 1) := by
        unfold pathExp
        refine Finset.sum_congr rfl fun ω _ => ?_
        congr 1
        dsimp only [Pm]
        rw [heq_idx, ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun j hj => ?_
        have hjk : j < k := (Finset.mem_Ico.mp hj).2
        have hjB : j + B ≤ k + B := by omega
        simp only [hjk, hjB, ↓reduceDIte]
      rw [heq_fn]
      exact M.interleaved_block_bound hα0 hα hB0 (m + 1) (k - 1 - m) (k + B) (by omega)
    have hPm_sqrt : Real.sqrt (M.pathExp M.π (k + B) (fun ω => (Pm ω) ^ 2)) ≤
        Real.sqrt 2 * Real.exp (-M.aParam α * ((k - 1 - m : ℕ) : ℝ) / 2) := by
      have h1 := Real.sqrt_le_sqrt hPm_sq
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.exp_half] at h1
      exact h1
    have hUm_sqrt : Real.sqrt (M.pathExp M.π (k + B) (fun ω => (Um ω) ^ 2)) ≤
        α * (M.K_B / (B : ℝ) + M.K_L / (L : ℝ)) :=
      M.uBuf_L2_bound hα0 hα hB hL m (k + B) (by omega)
    exact hcs_sqrt.trans (mul_le_mul hPm_sqrt hUm_sqrt (Real.sqrt_nonneg _) (by positivity))
  -- 3. Geometric sum with exact α cancellation.
  have hgeom_sum :
      ∑ m ∈ Finset.range k, Real.exp (-M.aParam α * ((k - 1 - m : ℕ) : ℝ) / 2) ≤
        8 / (M.c₀ * α) := by
    let r : ℝ := Real.exp (-M.aParam α / 2)
    have hr0 : 0 ≤ r := (Real.exp_pos _).le
    have hr_lt1 : r < 1 := by
      dsimp only [r]
      rw [Real.exp_lt_one_iff]
      linarith
    have hpow : ∀ m : ℕ, Real.exp (-M.aParam α * (m : ℝ) / 2) = r ^ m := by
      intro m
      dsimp only [r]
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have hrefl : ∑ m ∈ Finset.range k, Real.exp (-M.aParam α * ((k - 1 - m : ℕ) : ℝ) / 2) =
        ∑ j ∈ Finset.range k, r ^ j := by
      have h1 : ∑ m ∈ Finset.range k, Real.exp (-M.aParam α * ((k - 1 - m : ℕ) : ℝ) / 2) =
          ∑ m ∈ Finset.range k, r ^ (k - 1 - m) :=
        Finset.sum_congr rfl fun m _ => hpow (k - 1 - m)
      rw [h1]
      exact Finset.sum_range_reflect (fun j => r ^ j) k
    rw [hrefl, geom_sum_eq hr_lt1.ne]
    have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt1
    have hgeom_le : (r ^ k - 1) / (r - 1) ≤ 1 / (1 - r) := by
      have heq : (r ^ k - 1) / (r - 1) = (1 - r ^ k) / (1 - r) := by
        have hne1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr_lt1.ne
        have hne2 : 1 - r ≠ 0 := h1r_pos.ne'
        field_simp [hne1, hne2]
        ring
      rw [heq]
      apply div_le_div_of_nonneg_right _ h1r_pos.le
      linarith [pow_nonneg hr0 k]
    have h1r_ge : M.c₀ * α / 8 ≤ 1 - r := by
      have hsub := one_sub_exp_neg_ge (x := M.aParam α / 2) (by linarith) (by linarith)
      have hreq : -(M.aParam α / 2) = -M.aParam α / 2 := by ring
      rw [hreq] at hsub
      have ha_eq : M.aParam α / 2 / 2 = M.c₀ * α / 8 := by unfold aParam; ring
      dsimp only [r]
      linarith
    have hinv_le : 1 / (1 - r) ≤ 8 / (M.c₀ * α) := by
      have hca_pos : 0 < M.c₀ * α / 8 := by positivity
      have h1 := one_div_le_one_div_of_le hca_pos h1r_ge
      have h2 : 1 / (M.c₀ * α / 8) = 8 / (M.c₀ * α) := by field_simp [hc0.ne', hα0.ne']
      linarith
    exact hgeom_le.trans hinv_le
  have hnoise_sum :
      ∑ m ∈ Finset.range k,
        M.pathExp M.π (k + B)
          (fun ω =>
            (∏ j ∈ Finset.Ico (m + 1) k,
              if hj : j < k then M.rhoBuf α B (winStates B j (by omega) ω) else 1) *
            (if hm : m < k then M.uBuf α B L (winBuf B m (by omega) ω) else 0)) ≤
      8 * Real.sqrt 2 * M.K_B / (M.c₀ * (B : ℝ)) +
        8 * Real.sqrt 2 * M.K_L / (M.c₀ * (L : ℝ)) := by
    have hfac_nn : 0 ≤ α * (M.K_B / (B : ℝ) + M.K_L / (L : ℝ)) := by
      have hKB := M.K_B_nonneg
      have hKL := M.K_L_nonneg
      positivity
    calc ∑ m ∈ Finset.range k, _
        ≤ ∑ m ∈ Finset.range k,
            Real.sqrt 2 * Real.exp (-M.aParam α * ((k - 1 - m : ℕ) : ℝ) / 2) *
              (α * (M.K_B / (B : ℝ) + M.K_L / (L : ℝ))) :=
          Finset.sum_le_sum fun m hm => hnoise_term m hm
      _ = (Real.sqrt 2 * (α * (M.K_B / (B : ℝ) + M.K_L / (L : ℝ)))) *
            ∑ m ∈ Finset.range k, Real.exp (-M.aParam α * ((k - 1 - m : ℕ) : ℝ) / 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by ring
      _ ≤ (Real.sqrt 2 * (α * (M.K_B / (B : ℝ) + M.K_L / (L : ℝ)))) * (8 / (M.c₀ * α)) :=
          mul_le_mul_of_nonneg_left hgeom_sum (by positivity)
      _ = 8 * Real.sqrt 2 * M.K_B / (M.c₀ * (B : ℝ)) +
            8 * Real.sqrt 2 * M.K_L / (M.c₀ * (L : ℝ)) := by
          field_simp [hc0.ne', hα0.ne', hBpos.ne', hLpos.ne']
  -- 4. Combine and take square roots.
  have hsq_total : M.expectedSqError θ₀ α B L k ≤
      Real.sqrt 2 * Real.exp (-M.aParam α * (k : ℝ) / 2) * ‖θ₀ - M.thetaStar‖ ^ 2 +
        8 * Real.sqrt 2 * M.K_B / (M.c₀ * (B : ℝ)) +
        8 * Real.sqrt 2 * M.K_L / (M.c₀ * (L : ℝ)) := by
    have hinit_mul : ‖θ₀ - M.thetaStar‖ ^ 2 *
        M.pathExp M.π (k + B)
          (fun ω => ∏ j ∈ Finset.range k,
            if hj : j < k then M.rhoBuf α B (winStates B j (by omega) ω) else 1) ≤
        Real.sqrt 2 * Real.exp (-M.aParam α * (k : ℝ) / 2) * ‖θ₀ - M.thetaStar‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hinit_exp (sq_nonneg ‖θ₀ - M.thetaStar‖)
      linarith
    linarith
  have hKB := M.K_B_nonneg
  have hKL := M.K_L_nonneg
  have ht1_nn : 0 ≤ Real.sqrt 2 * Real.exp (-M.aParam α * (k : ℝ) / 2) * ‖θ₀ - M.thetaStar‖ ^ 2 := by
    positivity
  have ht2_nn : 0 ≤ 8 * Real.sqrt 2 * M.K_B / (M.c₀ * (B : ℝ)) := by positivity
  have ht3_nn : 0 ≤ 8 * Real.sqrt 2 * M.K_L / (M.c₀ * (L : ℝ)) := by positivity
  have hsqrt1 : Real.sqrt (Real.sqrt 2 * Real.exp (-M.aParam α * (k : ℝ) / 2) * ‖θ₀ - M.thetaStar‖ ^ 2) ≤
      M.C_const * ((M.qParam α) ^ k * ‖θ₀ - M.thetaStar‖) := by
    have heq_q : Real.exp (-M.aParam α * (k : ℝ) / 2) = ((M.qParam α) ^ k) ^ 2 := by
      unfold qParam
      rw [← Real.exp_nat_mul, sq, ← Real.exp_add]
      congr 1
      ring
    have hq_nn : 0 ≤ Real.sqrt 2 * ((M.qParam α) ^ k) ^ 2 :=
      mul_nonneg (Real.sqrt_nonneg 2) (sq_nonneg _)
    rw [heq_q, Real.sqrt_mul hq_nn, Real.sqrt_mul (Real.sqrt_nonneg 2),
      Real.sqrt_sq (pow_nonneg (M.qParam_pos α).le k), Real.sqrt_sq (norm_nonneg _), mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _)
      (mul_nonneg (pow_nonneg (M.qParam_pos α).le k) (norm_nonneg _))
  have hsqrt2 : Real.sqrt (8 * Real.sqrt 2 * M.K_B / (M.c₀ * (B : ℝ))) ≤
      M.C_const * (B : ℝ) ^ (-(1 : ℝ) / 2) := by
    have hsplit : 8 * Real.sqrt 2 * M.K_B / (M.c₀ * (B : ℝ)) =
        (8 * Real.sqrt 2 * M.K_B / M.c₀) * (B : ℝ)⁻¹ := by
      field_simp [hc0.ne', hBpos.ne']
    rw [hsplit, Real.sqrt_mul (by positivity), Real.sqrt_inv, ← rpow_neg_half_eq_inv_sqrt hBpos]
    have hC : Real.sqrt (8 * Real.sqrt 2 * M.K_B / M.c₀) ≤ M.C_const :=
      (le_max_left _ _).trans (le_max_right _ _)
    exact mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hBpos.le _)
  have hsqrt3 : Real.sqrt (8 * Real.sqrt 2 * M.K_L / (M.c₀ * (L : ℝ))) ≤
      M.C_const * (L : ℝ) ^ (-(1 : ℝ) / 2) := by
    have hsplit : 8 * Real.sqrt 2 * M.K_L / (M.c₀ * (L : ℝ)) =
        (8 * Real.sqrt 2 * M.K_L / M.c₀) * (L : ℝ)⁻¹ := by
      field_simp [hc0.ne', hLpos.ne']
    rw [hsplit, Real.sqrt_mul (by positivity), Real.sqrt_inv, ← rpow_neg_half_eq_inv_sqrt hLpos]
    have hC : Real.sqrt (8 * Real.sqrt 2 * M.K_L / M.c₀) ≤ M.C_const :=
      (le_max_right _ _).trans (le_max_right _ _)
    exact mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hLpos.le _)
  have hroot := (Real.sqrt_le_sqrt hsq_total).trans (sqrt_add_three_le ht1_nn ht2_nn ht3_nn)
  linarith

theorem frl_480_target (θ₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ α₀ : ℝ, 0 < α₀ ∧
      ∀ α : ℝ, 0 < α → α ≤ α₀ →
        ∃ (C q : ℝ) (B₀ L₀ : ℕ),
          0 < C ∧ 0 < q ∧ q < 1 ∧ 0 < B₀ ∧ 0 < L₀ ∧
          ∀ (B L k : ℕ), B₀ ≤ B → L₀ ≤ L → L ≤ B →
            Real.sqrt (M.expectedSqError θ₀ α B L k) ≤
              C * (q ^ k * ‖θ₀ - M.thetaStar‖ +
                (B : ℝ) ^ (-(1 : ℝ) / 4) + (L : ℝ) ^ (-(1 : ℝ) / 4)) := by
  refine ⟨M.alpha0, M.alpha0_pos, fun α hα0 hα => ?_⟩
  refine ⟨M.C_const, M.qParam α, M.B0 α, 1, M.C_const_pos, M.qParam_pos α, M.qParam_lt_one hα0,
    M.B0_pos α, Nat.zero_lt_one, fun B L k hB0 hL1 _ => ?_⟩
  have hB_ge1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (lt_of_lt_of_le (M.B0_pos α) hB0)
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
  have hstrong := M.frl_480_strong θ₀ hα0 hα hB0 hL1 k
  have hBr := rpow_neg_half_le_neg_quarter hB_ge1
  have hLr := rpow_neg_half_le_neg_quarter hL_ge1
  have hC := M.C_const_pos.le
  have hstep : M.C_const * ((M.qParam α) ^ k * ‖θ₀ - M.thetaStar‖ +
        (B : ℝ) ^ (-(1 : ℝ) / 2) + (L : ℝ) ^ (-(1 : ℝ) / 2)) ≤
      M.C_const * ((M.qParam α) ^ k * ‖θ₀ - M.thetaStar‖ +
        (B : ℝ) ^ (-(1 : ℝ) / 4) + (L : ℝ) ^ (-(1 : ℝ) / 4)) :=
    mul_le_mul_of_nonneg_left (by linarith) hC
  exact hstrong.trans hstep

end TDReplayModel

def witness2State : TDReplayModel 2 1 where
  hN := by omega
  P := Matrix.of (fun _ _ => (1 / 2 : ℝ))
  hP_nonneg := fun _ _ => by norm_num
  hP_rowSum := fun _ => by rw [Fin.sum_univ_two]; norm_num
  hP_irred := fun _ _ => ⟨1, by simp⟩
  hP_aperiodic := fun _ p hp =>
    Nat.eq_one_of_dvd_one (hp 1 Nat.zero_lt_one (by simp))
  π := fun _ => (1 / 2 : ℝ)
  hπ_nonneg := fun _ => by norm_num
  hπ_sum := by rw [Fin.sum_univ_two]; norm_num
  hπ_stat := fun _ => by rw [Fin.sum_univ_two]; norm_num
  R := fun _ _ => 1
  γ := 1 / 2
  hγ_pos := by norm_num
  hγ_lt := by norm_num
  φ := fun s => if s = 0 then 0 else EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  hφ_norm := fun s => by
    split_ifs
    · simp
    · simp
  hSigma := fun v hv => by
    rw [Fin.sum_univ_two]
    have h0 : @inner ℝ _ _ v (0 : EuclideanSpace ℝ (Fin 1)) = 0 := inner_zero_right v
    have h1 : @inner ℝ _ _ v (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = v 0 := by
      simp [PiLp.inner_apply]
    have hv0 : v 0 ≠ 0 := by
      intro hz
      apply hv
      ext i
      fin_cases i
      exact hz
    simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, h0, h1]
    have hsq : 0 < (v 0) ^ 2 := sq_pos_of_ne_zero hv0
    linarith

end

end FrontierRL.ReplayTD480

namespace FrontierRL.ReplayTD480.Certificate

def modelNonvacuous : Prop := Nonempty (TDReplayModel 2 1)

theorem checkedModelNonvacuous : modelNonvacuous := ⟨witness2State⟩

def modelWellPosed : Prop :=
  ∀ (N d : ℕ) (M : TDReplayModel N d),
    (∃ r : ℕ, 0 < r ∧ ∀ x y : Fin N, 0 < (M.P ^ r) x y) ∧
    (∀ s : Fin N, 0 < M.π s) ∧
    (∃ lam0 : ℝ, 0 < lam0 ∧
      ∀ v : EuclideanSpace ℝ (Fin d),
        lam0 * ‖v‖ ^ 2 ≤ ∑ s, M.π s * (@inner ℝ _ _ v (M.φ s)) ^ 2) ∧
    (∃! θ : EuclideanSpace ℝ (Fin d),
      ∑ s : Fin N, ∑ s' : Fin N,
        (M.π s * M.P s s' *
          (M.R s s' + M.γ * @inner ℝ _ _ (M.φ s') θ - @inner ℝ _ _ (M.φ s) θ)) • M.φ s = 0) ∧
    ‖M.thetaStar‖ ≤ M.RMax / ((1 - M.γ) * M.lambdaMin)

theorem checkedModelWellPosed : modelWellPosed :=
  fun _ _ M =>
    ⟨M.primitive, M.π_pos, M.exists_lambdaMin, M.existsUnique_thetaStar, M.thetaStar_norm_le⟩

def bufferTelescoping : Prop :=
  ∀ (N d : ℕ) (M : TDReplayModel N d) (B : ℕ), 0 < B →
    ∀ (s : Fin (B + 1) → Fin N) (v : EuclideanSpace ℝ (Fin d)),
      @inner ℝ _ _ v (M.barABuf B s v) ≤
        -(1 - M.γ) * M.empQuad B (Fin.init s) v + (M.γ / (2 * (B : ℝ))) * ‖v‖ ^ 2 ∧
      (1 / (B : ℝ)) * ∑ t : Fin B, ‖M.A_op (s t.castSucc, s t.succ) v‖ ^ 2 ≤
        2 * (1 + M.γ ^ 2) * M.empQuad B (Fin.init s) v +
          (2 * M.γ ^ 2 / (B : ℝ)) * ‖v‖ ^ 2

theorem checkedBufferTelescoping : bufferTelescoping :=
  fun _ _ M _ hB s v =>
    ⟨M.buffer_linear_telescoping hB s v, M.buffer_quad_telescoping hB s v⟩

def conditionalRecursion : Prop :=
  ∀ (N d : ℕ) (M : TDReplayModel N d) (θ₀ : EuclideanSpace ℝ (Fin d))
    (α : ℝ), 0 < α → α ≤ (1 - M.γ) / (4 * (1 + M.γ ^ 2)) → α ≤ 1 / (2 * M.c₀) →
    ∀ (B L k : ℕ), 0 < B → 4 / M.c₀ ≤ (B : ℝ) → 0 < L →
      M.expectedSqError θ₀ α B L k ≤
        ‖θ₀ - M.thetaStar‖ ^ 2 *
          M.pathExp M.π (k + B)
            (fun ω => ∏ j ∈ Finset.range k,
              if hj : j < k then M.rhoBuf α B (TDReplayModel.winStates B j (by omega) ω) else 1) +
        ∑ m ∈ Finset.range k,
          M.pathExp M.π (k + B)
            (fun ω =>
              (∏ j ∈ Finset.Ico (m + 1) k,
                if hj : j < k then M.rhoBuf α B (TDReplayModel.winStates B j (by omega) ω) else 1) *
              (if hm : m < k then M.uBuf α B L (TDReplayModel.winBuf B m (by omega) ω) else 0))

theorem checkedConditionalRecursion : conditionalRecursion :=
  fun _ _ M θ₀ _ hα0 hα1 hα2 _ _ k hB hB_c0 hL =>
    M.expectedSqError_unroll θ₀ hα0 hα1 hα2 hB hB_c0 hL k

def shiftConventionInvariance : Prop :=
  ∀ (N d : ℕ) (M : TDReplayModel N d) (θ₀ : EuclideanSpace ℝ (Fin d))
    (α : ℝ) (B' L k : ℕ),
    M.expectedSqError θ₀ α (B' + 1) L k =
      M.pathExp M.π (k + B')
        (fun ω => TDReplayModel.unifAvg (fun I : Fin k → Fin L → Fin (B' + 1) =>
          ‖M.thetaFinPre θ₀ α (B' + 1) L k ω I - M.thetaStar‖ ^ 2))

theorem checkedShiftConventionInvariance : shiftConventionInvariance :=
  fun _ _ M θ₀ α B' L k => M.expectedSqError_shift_convention θ₀ α B' L k

def uniformConcentration : Prop :=
  ∀ (N d : ℕ) (M : TDReplayModel N d),
    0 < M.m0 ∧ 0 < M.cStar ∧ 0 < M.K1 ∧
    (∀ x s : Fin N, |(M.P ^ M.m0) x s - M.π s| ≤ M.π s / 4) ∧
    (∀ B : ℕ, 0 < B → M.pStar B ≤ M.K1 * Real.exp (-M.cStar * (B : ℝ)))

theorem checkedUniformConcentration : uniformConcentration :=
  fun _ _ M =>
    ⟨M.m0_pos, M.cStar_pos, M.K1_pos, M.m0_abs_le, fun _ hB => M.markov_emp_freq_concentration hB⟩

def interleavedBlockProduct : Prop :=
  ∀ (N d : ℕ) (M : TDReplayModel N d) (α : ℝ),
    0 < α → α ≤ M.alpha0 →
    ∀ (B m n T : ℕ), M.B0 α ≤ B → m + n + B ≤ T →
      M.pathExp M.π T
        (fun ω => ∏ j ∈ Finset.Ico m (m + n),
          if hj : j + B ≤ T then
            (M.rhoBuf α B (TDReplayModel.winStates B j hj ω)) ^ 2
          else 1) ≤
        2 * Real.exp (-M.aParam α * (n : ℝ))

theorem checkedInterleavedBlockProduct : interleavedBlockProduct :=
  fun _ _ M _ hα0 hα _ m n T hB0 hT =>
    M.interleaved_block_bound hα0 hα hB0 m n T hT

def poissonFourthMoment : Prop :=
  ∀ (N d : ℕ) (M : TDReplayModel N d),
    (∀ t : ℕ, ∀ x : Fin N, ∑ y : Fin N, |(M.P ^ t) x y - M.π y| ≤ 8 * M.kappa ^ t) ∧
    (∀ s : Fin N, ‖M.poissonPotential s‖ ≤ M.M_g ∧
      M.poissonPotential s - ∑ s' : Fin N, M.P s s' • M.poissonPotential s' = M.bar_h s) ∧
    (∀ (B m T : ℕ), 0 < B → ∀ hT : m + B + 1 ≤ T,
      M.pathExp M.π T (fun ω => ‖M.barXiBuf B (TDReplayModel.winBuf B m hT ω)‖ ^ 4) ≤
        M.C4 / (B : ℝ) ^ 2)

theorem checkedPoissonFourthMoment : poissonFourthMoment :=
  fun _ _ M =>
    ⟨M.doeblin_geom_decay,
     fun s => ⟨M.norm_poissonPotential_le s, M.poisson_eq s⟩,
     fun _ m T hB hT => M.emp_noise_fourth_moment hB m T hT⟩

def strongRateFRL480 : Prop :=
  ∀ (N d : ℕ) (M : TDReplayModel N d) (θ₀ : EuclideanSpace ℝ (Fin d)),
    ∃ α₀ : ℝ, 0 < α₀ ∧
      ∀ α : ℝ, 0 < α → α ≤ α₀ →
        ∃ (C q : ℝ) (B₀ : ℕ),
          0 < C ∧ 0 < q ∧ q < 1 ∧ 0 < B₀ ∧
          ∀ (B L k : ℕ), B₀ ≤ B → 0 < L →
            Real.sqrt (M.expectedSqError θ₀ α B L k) ≤
              C * (q ^ k * ‖θ₀ - M.thetaStar‖ +
                (B : ℝ) ^ (-(1 : ℝ) / 2) + (L : ℝ) ^ (-(1 : ℝ) / 2))

theorem checkedStrongRateFRL480 : strongRateFRL480 :=
  fun _ _ M θ₀ =>
    ⟨M.alpha0, M.alpha0_pos, fun α hα0 hα =>
      ⟨M.C_const, M.qParam α, M.B0 α, M.C_const_pos, M.qParam_pos α, M.qParam_lt_one hα0,
        M.B0_pos α, fun _ _ k hB0 hL => M.frl_480_strong θ₀ hα0 hα hB0 hL k⟩⟩

def targetFRL480 : Prop :=
  ∀ (N d : ℕ) (M : TDReplayModel N d) (θ₀ : EuclideanSpace ℝ (Fin d)),
    ∃ α₀ : ℝ, 0 < α₀ ∧
      ∀ α : ℝ, 0 < α → α ≤ α₀ →
        ∃ (C q : ℝ) (B₀ L₀ : ℕ),
          0 < C ∧ 0 < q ∧ q < 1 ∧ 0 < B₀ ∧ 0 < L₀ ∧
          ∀ (B L k : ℕ), B₀ ≤ B → L₀ ≤ L → L ≤ B →
            Real.sqrt (M.expectedSqError θ₀ α B L k) ≤
              C * (q ^ k * ‖θ₀ - M.thetaStar‖ +
                (B : ℝ) ^ (-(1 : ℝ) / 4) + (L : ℝ) ^ (-(1 : ℝ) / 4))

theorem checkedFRL480 : targetFRL480 :=
  fun _ _ M θ₀ => M.frl_480_target θ₀

end FrontierRL.ReplayTD480.Certificate

-- Public target comparisons and axiom reports.
example : FrontierRL.ReplayTD480.Certificate.modelNonvacuous := FrontierRL.ReplayTD480.Certificate.checkedModelNonvacuous
#print axioms FrontierRL.ReplayTD480.Certificate.checkedModelNonvacuous
example : FrontierRL.ReplayTD480.Certificate.modelWellPosed := FrontierRL.ReplayTD480.Certificate.checkedModelWellPosed
#print axioms FrontierRL.ReplayTD480.Certificate.checkedModelWellPosed
example : FrontierRL.ReplayTD480.Certificate.bufferTelescoping := FrontierRL.ReplayTD480.Certificate.checkedBufferTelescoping
#print axioms FrontierRL.ReplayTD480.Certificate.checkedBufferTelescoping
example : FrontierRL.ReplayTD480.Certificate.conditionalRecursion := FrontierRL.ReplayTD480.Certificate.checkedConditionalRecursion
#print axioms FrontierRL.ReplayTD480.Certificate.checkedConditionalRecursion
example : FrontierRL.ReplayTD480.Certificate.shiftConventionInvariance := FrontierRL.ReplayTD480.Certificate.checkedShiftConventionInvariance
#print axioms FrontierRL.ReplayTD480.Certificate.checkedShiftConventionInvariance
example : FrontierRL.ReplayTD480.Certificate.uniformConcentration := FrontierRL.ReplayTD480.Certificate.checkedUniformConcentration
#print axioms FrontierRL.ReplayTD480.Certificate.checkedUniformConcentration
example : FrontierRL.ReplayTD480.Certificate.interleavedBlockProduct := FrontierRL.ReplayTD480.Certificate.checkedInterleavedBlockProduct
#print axioms FrontierRL.ReplayTD480.Certificate.checkedInterleavedBlockProduct
example : FrontierRL.ReplayTD480.Certificate.poissonFourthMoment := FrontierRL.ReplayTD480.Certificate.checkedPoissonFourthMoment
#print axioms FrontierRL.ReplayTD480.Certificate.checkedPoissonFourthMoment
example : FrontierRL.ReplayTD480.Certificate.strongRateFRL480 := FrontierRL.ReplayTD480.Certificate.checkedStrongRateFRL480
#print axioms FrontierRL.ReplayTD480.Certificate.checkedStrongRateFRL480
example : FrontierRL.ReplayTD480.Certificate.targetFRL480 := FrontierRL.ReplayTD480.Certificate.checkedFRL480
#print axioms FrontierRL.ReplayTD480.Certificate.checkedFRL480


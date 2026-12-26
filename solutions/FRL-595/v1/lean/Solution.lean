import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Streaming emphatic TD by waiting for returns

The finite algebra of the sampler and its feature-space guarantees.
The conditional moment hypotheses used later are stated explicitly.
-/

open Finset Filter Topology
open scoped BigOperators

namespace StreamingTD

noncomputable section

/-! ## An excursion reservoir and a rejection step -/

/-- Conditional expectation of a test function at the retained position. -/
def reservoir (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => (n : ℝ) / (n + 1) * reservoir f n + f n / (n + 1)

def reservoir_total_stmt : Prop :=
  ∀ (f : ℕ → ℝ) (n : ℕ), n * reservoir f n = ∑ i ∈ range n, f i

theorem reservoir_total : reservoir_total_stmt := by
  intro f n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [reservoir, Nat.cast_succ, sum_range_succ, ← ih]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp

def excursion_balance_stmt : Prop :=
  ∀ {S : Type} (s : ℕ → S) (L : ℕ) (f : S → ℝ), s L = s 0 →
    L * reservoir (fun i => f (s i)) L = ∑ i ∈ range L, f (s (i+1))

theorem excursion_balance : excursion_balance_stmt := by
  intro S s L f h
  rw [reservoir_total]
  have he : (∑ i ∈ range L, (f (s (i+1)) - f (s i))) = 0 := by
    rw [sum_range_sub (fun i => f (s i)), h, sub_self]
  rw [sum_sub_distrib] at he
  exact (sub_eq_zero.mp he).symm

/-- Each rejected visit triggers the same request. A finite cutoff pays zero on timeout. -/
def visits (event failure : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => event + failure * visits event failure n

def rejection_law_stmt : Prop :=
  ∀ {A : Type} [Fintype A] (μ π ρ f : A → ℝ) (B : ℝ), 1 ≤ B →
    (∀ a, μ a * ρ a = π a) → (∑ a, π a) = 1 →
    let take := ∑ a, μ a * (ρ a / B) * f a
    let miss := 1 - ∑ a, μ a * (ρ a / B)
    (∀ n : ℕ, visits take miss n = (1 - (1 - 1/B)^n) * (∑ a, π a * f a)) ∧
    Tendsto (visits take miss) atTop (𝓝 (∑ a, π a * f a))

theorem rejection_law : rejection_law_stmt := by
  intro A inst μ π ρ f B hb hρ hp take miss
  have hpos : 0 < B := by linarith
  have hmiss : miss = 1 - 1 / B := by
    dsimp [miss]
    simp_rw [← mul_div_assoc, hρ]
    rw [← Finset.sum_div, hp]
  have htake : take = (∑ a, π a * f a) / B := by
    dsimp [take]
    simp_rw [← mul_div_assoc, hρ, div_mul_eq_mul_div]
    rw [Finset.sum_div]
  have h : ∀ n : ℕ, visits take miss n = (1 - (1 - 1/B)^n) * (∑ a, π a * f a) := by
    intro n
    induction n with
    | zero => simp [visits]
    | succ n ih =>
      rw [visits, ih, hmiss, htake, pow_succ]
      ring
  refine ⟨h, ?_⟩
  have lo : 0 ≤ 1 - 1/B := sub_nonneg.mpr ((div_le_iff₀ hpos).mpr (by linarith))
  have hi : 1 - 1/B < 1 := sub_lt_self _ (by positivity)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one lo hi
  rw [funext h]
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub ht).mul
    (tendsto_const_nhds (x := ∑ a, π a * f a))

/-! ## Weighted origin law and contraction -/

section Kernel

variable {S : Type} [Fintype S]

def push (x : S → ℝ) (P : S → S → ℝ) (t : S) : ℝ := ∑ s, x s * P s t

def applyP (P : S → S → ℝ) (x : S → ℝ) (s : S) : ℝ := ∑ t, P s t * x t

def energy (w x : S → ℝ) := ∑ s, w s * (x s)^2

def pairing (w x y : S → ℝ) := ∑ s, w s * x s * y s

structure Transition (P : S → S → ℝ) : Prop where
  pos : ∀ s t, 0 ≤ P s t
  total : ∀ s, ∑ t, P s t = 1

structure Flow (g : ℝ) (P : S → S → ℝ) (d w : S → ℝ) : Prop where
  prob : ∀ s, 0 < d s
  norm : ∑ s, d s = 1
  nonneg : ∀ s, 0 ≤ w s
  balance : ∀ s, w s = (1-g) * d s + g * push w P s

/-- The balance equation counts the expected mass arriving at each requested
state, including its final visit. Stopping thins this mass by 1−g. -/
def stop_mass_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (g L : ℝ) (P : I → I → ℝ) (d v : I → ℝ),
    0 < L → 0 ≤ g → g < 1 → Transition P → (∀ s, 0 < d s) → (∑ s, d s) = 1 →
    (∀ s, 0 ≤ v s) → (∀ s, v s = L * d s + g * push v P s) →
    let w := fun s => (1-g)/L * v s
    Flow g P d w ∧ (∀ s, 0 < w s) ∧ (∑ s, w s) = 1 ∧
      (∀ f : I → ℝ, ∑ s, (1-g) * v s * f s = L * ∑ s, w s * f s)

theorem stop_mass : stop_mass_stmt := by
  intro I inst g L P d v hL hg hu hP hd h1 hv hflow w
  have hc : 0 < (1-g)/L := div_pos (by linarith) hL
  have bal : Flow g P d w := by
    refine ⟨hd, h1, fun s => mul_nonneg hc.le (hv s), ?_⟩
    intro s
    have he : push w P s = (1-g)/L * push v P s := by
      simp only [push, w, mul_sum, mul_assoc]
    rw [he]
    change (1-g)/L * v s = _
    rw [hflow s]
    field_simp
  have hmass : ∑ s, push w P s = ∑ s, w s := by
    simp only [push]
    rw [sum_comm]
    apply sum_congr rfl
    intro s _
    rw [← mul_sum, hP.total, mul_one]
  refine ⟨bal, ?_, ?_, ?_⟩
  · intro s
    have hp : 0 ≤ push w P s := sum_nonneg fun t _ => mul_nonneg (bal.nonneg t) (hP.pos t s)
    rw [bal.balance s]
    exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (hd s)) (mul_nonneg hg hp)
  · have hh := Finset.sum_congr (s₁ := univ) rfl (fun s _ => bal.balance s)
    rw [sum_add_distrib, ← mul_sum univ d, ← mul_sum univ (push w P), h1, hmass] at hh
    apply mul_left_cancel₀ (sub_ne_zero.mpr hu.ne')
    linarith
  · intro f
    rw [mul_sum]
    apply sum_congr rfl
    intro s _
    dsimp [w]
    field_simp

lemma jensen_row (P : S → S → ℝ) (hp : Transition P) (s : S) (x : S → ℝ) :
    (applyP P x s)^2 ≤ ∑ t, P s t * (x t)^2 := by
  let a := applyP P x s
  have h : 0 ≤ ∑ t, P s t * (x t - a)^2 :=
    sum_nonneg fun t _ => mul_nonneg (hp.pos s t) (sq_nonneg _)
  have ee : (∑ t, P s t * (x t - a)^2) =
      (∑ t, P s t * x t ^ 2) - 2 * a * (∑ t, P s t * x t) + a^2 * (∑ t, P s t) := by
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro t _
    ring
  rw [ee, hp.total] at h
  change 0 ≤ (∑ t, P s t * x t ^ 2) - 2 * a * a + a^2 * 1 at h
  change a^2 ≤ _
  linarith

def discounted (g : ℝ) (P : S → S → ℝ) (x : S → ℝ) := fun s => g * applyP P x s

def emphatic_contraction_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (g : ℝ) (P : I → I → ℝ) (d w x : I → ℝ),
    0 ≤ g → g < 1 → Transition P → Flow g P d w →
    energy w (discounted g P x) ≤ g * (energy w x - (1-g) * energy d x) ∧
    energy w (discounted g P x) ≤ g * energy w x

theorem emphatic_contraction : emphatic_contraction_stmt := by
  intro I inst g P d w x hg hu hp hw
  have h : energy w (discounted g P x) ≤ g * (energy w x - (1-g) * energy d x) := by
    calc
      _ ≤ ∑ s, ∑ t, g^2 * (w s * P s t) * (x t)^2 := by
        apply sum_le_sum
        intro s _
        simp only [discounted, mul_pow, ← mul_assoc]
        convert mul_le_mul_of_nonneg_left (jensen_row P hp s x)
          (mul_nonneg (hw.nonneg s) (sq_nonneg g)) using 1
        rw [mul_sum]
        apply sum_congr rfl
        intro t _
        ring
      _ = _ := by
        rw [sum_comm]
        simp only [energy, mul_sum, ← sum_sub_distrib]
        apply sum_congr rfl
        intro t _
        rw [← sum_mul, ← mul_sum]
        change g^2 * push w P t * (x t)^2 = _
        rw [hw.balance t]
        ring
  have hd : 0 ≤ energy d x := sum_nonneg fun i _ => mul_nonneg (hw.prob i).le (sq_nonneg _)
  exact ⟨h, h.trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (mul_nonneg (by linarith) hd)) hg)⟩

end Kernel

/-! ## Projected TD for arbitrary full-column-rank features

The proof compares the fixed point directly with every predictor, without
assuming an approximation bound or the existence of a best approximation.
-/

section Prediction

variable {S D : Type} [Fintype S] [Fintype D]

def kernelMap (g : ℝ) (P : S → S → ℝ) : (S → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun := discounted g P
  map_add' x y := by
    ext i
    simp only [discounted, applyP, Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' a x := by
    ext i
    simp only [discounted, applyP, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_left_comm a g]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro s _
    ring

def features (φ : S → D → ℝ) : (D → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun x s := ∑ j, φ s j * x j
  map_add' x y := by ext s; simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' a x := by
    ext s
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring

def moments (w : S → ℝ) (φ : S → D → ℝ) : (S → ℝ) →ₗ[ℝ] (D → ℝ) where
  toFun y j := ∑ s, w s * φ s j * y s
  map_add' x y := by ext j; simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' a x := by
    ext j
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    rw [mul_sum]
    apply sum_congr rfl
    intro s _
    ring

def residual (g : ℝ) (P : S → S → ℝ) := LinearMap.id - kernelMap g P

def normal (g : ℝ) (P : S → S → ℝ) (w : S → ℝ) (φ : S → D → ℝ) :=
  (moments w φ).comp ((residual g P).comp (features φ))

lemma zero_pairing (w : S → ℝ) (φ : S → D → ℝ) (v : S → ℝ)
    (h : moments w φ v = 0) (b : D → ℝ) :
    pairing w (features φ b) v = 0 := by
  calc
    _ = ∑ j, b j * moments w φ v j := by
      change (∑ s, w s * (∑ j, φ s j * b j) * v s) =
        ∑ j, b j * (∑ s, w s * φ s j * v s)
      simp only [mul_sum, sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro s _
      apply sum_congr rfl
      intro j _
      ring
    _ = 0 := by simp [h]

lemma pointwise (g : ℝ) (P : S → S → ℝ) (v : S → ℝ) (s : S) :
    residual g P v s = v s - discounted g P v s := rfl

lemma positive_weight {g : ℝ} {P : S → S → ℝ} {d w : S → ℝ} (hg : 0 ≤ g)
    (hu : g < 1) (hp : Transition P) (hw : Flow g P d w) (s : S) : 0 < w s := by
  have hn : 0 ≤ push w P s := sum_nonneg fun t _ => mul_nonneg (hw.nonneg t) (hp.pos t s)
  rw [hw.balance]
  exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (hw.prob s)) (mul_nonneg hg hn)

def coercivity_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (g : ℝ) (P : I → I → ℝ) (d w x : I → ℝ),
    0 ≤ g → g < 1 → Transition P → Flow g P d w →
    (1-g) * energy w x ≤ 2 * pairing w x (residual g P x)

theorem coercivity : coercivity_stmt := by
  intro I inst g P d w x hg hu hp hw
  have h := (emphatic_contraction g P d w x hg hu hp hw).2
  have hy : energy w x - energy w (discounted g P x) ≤
      2 * pairing w x (residual g P x) := by
    simp only [energy, pairing, ← sum_sub_distrib, mul_sum]
    apply sum_le_sum
    intro s _
    rw [pointwise]
    nlinarith [mul_nonneg (hw.nonneg s) (sq_nonneg (x s - discounted g P x s))]
  linarith

def projected_exists_unique_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (g : ℝ) (P : I → I → ℝ)
    (d w : I → ℝ) (φ : I → J → ℝ) (r : I → ℝ),
    0 ≤ g → g < 1 → Transition P → Flow g P d w → Function.Injective (features φ) →
    ∃! θ, normal g P w φ θ = moments w φ r

theorem projected_exists_unique : projected_exists_unique_stmt := by
  intro I J si sj g P d w φ r hg hu hp hw hr
  have hz : ∀ b, normal g P w φ b = 0 → b = 0 := by
    intro b hb
    have hc := coercivity g P d w (features φ b) hg hu hp hw
    rw [zero_pairing w φ (residual g P (features φ b)) hb b, mul_zero] at hc
    apply hr
    rw [map_zero]
    ext s
    by_contra ne
    have ht : 0 < w s * (features φ b s)^2 :=
      mul_pos (positive_weight hg hu hp hw s) (sq_pos_of_ne_zero ne)
    have he : 0 < energy w (features φ b) := ht.trans_le
      (single_le_sum (f := fun i => w i * (features φ b i)^2)
        (fun i _ => mul_nonneg (hw.nonneg i) (sq_nonneg _)) (mem_univ s))
    exact (mul_pos (sub_pos.mpr hu) he).not_ge hc
  have hi : Function.Injective (normal g P w φ) := by
    intro b c heq
    exact sub_eq_zero.mp (hz (b-c) (by rw [map_sub, heq, sub_self]))
  obtain ⟨θ, hθ⟩ := (LinearMap.injective_iff_surjective.mp hi) (moments w φ r)
  exact ⟨θ, hθ, fun b hb => hi (hb.trans hθ.symm)⟩

def universal_approximation_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (g : ℝ) (P : I → I → ℝ)
    (d w : I → ℝ) (φ : I → J → ℝ) (v r : I → ℝ) (θ b : J → ℝ),
    0 ≤ g → g < 1 → Transition P → Flow g P d w →
    residual g P v = r → normal g P w φ θ = moments w φ r →
    (1-g) * energy w (v - features φ θ) + g*(1-g) * energy d (v - features φ θ)
      ≤ energy w (v - features φ b)

theorem universal_approximation : universal_approximation_stmt := by
  intro I J si sj g P d w φ v r θ b hg hu hp hw hv hθ
  let x := v - features φ θ
  let z := features φ (b-θ)
  let y := discounted g P x
  have horth : pairing w z (residual g P x) = 0 := by
    apply zero_pairing
    change moments w φ (residual g P (v - features φ θ)) = 0
    rw [map_sub, map_sub, hv]
    exact sub_eq_zero.mpr hθ.symm
  have hc : energy w y ≤ g * (energy w x - (1-g) * energy d x) :=
    (emphatic_contraction g P d w x hg hu hp hw).1
  have hi : energy w x - energy w y ≤ energy w (x-z) +
      2 * pairing w z (residual g P x) := by
    simp only [energy, pairing, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [Pi.sub_apply, pointwise]
    change w i * (x i)^2 - w i * (y i)^2 ≤
      w i * (x i - z i)^2 + 2 * (w i * z i * (x i - y i))
    nlinarith [mul_nonneg (hw.nonneg i) (sq_nonneg (z i - y i))]
  have he : x-z = v - features φ b := by
    dsimp [x,z]
    rw [map_sub, sub_sub_sub_cancel_right]
  rw [he, horth] at hi
  change (1-g) * energy w x + g*(1-g) * energy d x ≤ _
  linarith

end Prediction

/-! ## Finite averaging estimates

For the norm estimates E can itself be the space of square-integrable
random vectors. The noise norm is then bounded by martingale orthogonality.
Here step i+1 has reciprocal u(i)^2, and e i is its incoming error.
-/

def second_moment_envelope_stmt : Prop :=
  ∀ (r a : ℕ → ℝ) (m c K : ℝ), 0 < m → 0 ≤ c → 0 ≤ K → 2*c ≤ m*K →
    r 0 ≤ K * a 0 →
    (∀ i, 0 ≤ a (i+1) ∧ a (i+1) ≤ a i ∧ m * a (i+1) ≤ 1) →
    (∀ i, 2 * (a i - a (i+1)) ≤ m * (a (i+1))^2) →
    (∀ i, r (i+1) ≤ (1 - m*a (i+1))*r i + c*(a (i+1))^2) →
    ∀ i, r i ≤ K * a i

theorem second_moment_envelope : second_moment_envelope_stmt := by
  intro r a m c K hm _ hc hk h0 ha hd hr i
  induction i with
  | zero => exact h0
  | succ i ih =>
    obtain ⟨hp, hl, hu⟩ := ha i
    have hd' := mul_le_mul_of_nonneg_left (hd i) hc
    have hk' := mul_le_mul_of_nonneg_right hk (sq_nonneg (a (i+1)))
    have hl' := mul_le_mul_of_nonneg_left hl
      (show 0 ≤ K * m * a (i+1) from mul_nonneg (mul_nonneg hc hm.le) hp)
    apply (hr i).trans
    apply (add_le_add_right (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hu)) _).trans
    linarith

def abel_identity_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →ₗ[ℝ] E) (e ξ : ℕ → E) (b : ℕ → ℝ),
    (∀ i, A (e i) = ξ i + b i • (e i - e (i+1))) →
    ∀ n, A (∑ i ∈ range (n+1), e i) =
      (∑ i ∈ range (n+1), ξ i) + b 0 • e 0 - b n • e (n+1) +
      ∑ i ∈ range n, (b (i+1)-b i) • e (i+1)

theorem abel_identity : abel_identity_stmt := by
  intro E ne ns A e ξ b h n
  induction n with
  | zero =>
    rw [sum_range_succ e 0, sum_range_succ ξ 0, range_zero]
    simp only [sum_empty, zero_add, add_zero, h, smul_sub]
    abel
  | succ n ih =>
    rw [sum_range_succ e, map_add, ih, h, smul_sub, sum_range_succ ξ (n+1),
        sum_range_succ (fun i => (b (i+1) - b i) • e (i+1)), sub_smul]
    abel

def finite_averaging_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →ₗ[ℝ] E) (e ξ : ℕ → E) (u : ℕ → ℝ) (K : ℝ),
    0 ≤ K → (∀ i, 0 ≤ u i) → (∀ i, u i ≤ u (i+1) ∧ u (i+1) ≤ 2 * u i) →
    (∀ i, A (e i) = ξ i + (u i)^2 • (e i - e (i+1))) →
    (∀ i, u i * ‖e (i+1)‖ ≤ K) →
    ∀ n, ‖A (∑ i ∈ range (n+1), e i)‖ ≤
      ‖∑ i ∈ range (n+1), ξ i‖ + (u 0)^2 * ‖e 0‖ + 4*K*u n

theorem finite_averaging : finite_averaging_stmt := by
  intro E ne ns A e ξ u K hk hp hu he hr n
  have hz : ∀ i, ‖((u (i+1))^2 - (u i)^2) • e (i+1)‖ ≤ 3*K * (u (i+1) - u i) := by
    intro i
    obtain ⟨hlo, hhi⟩ := hu i
    have hsq : 0 ≤ (u (i+1))^2 - (u i)^2 := by nlinarith [hp i]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hsq]
    have h1 := mul_le_mul_of_nonneg_right hhi (norm_nonneg (e (i+1)))
    have h2 : (u i + u (i+1)) * ‖e (i+1)‖ ≤ 3*K := by linarith [hr i]
    nlinarith only [mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hlo)]
  let q := fun i => ((u (i+1))^2 - (u i)^2) • e (i+1)
  have hs : ‖∑ i ∈ range n, q i‖ ≤ 3*K*(u n - u 0) := by
    refine (norm_sum_le _ q).trans ?_
    rw [← sum_range_sub u, mul_sum]
    exact sum_le_sum fun i _ => hz i
  have hn : ‖(u n)^2 • e (n+1)‖ ≤ K * u n := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith only [mul_le_mul_of_nonneg_right (hr n) (hp n)]
  have h0 : ‖(u 0)^2 • e 0‖ = (u 0)^2 * ‖e 0‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  rw [abel_identity A e ξ (fun i => (u i)^2) he n]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_sub_le _ _) hs).trans ?_
  refine (add_le_add (add_le_add (norm_add_le _ _) hn) (le_refl _)).trans ?_
  rw [h0]
  linarith [mul_nonneg hk (hp 0)]

/-! ## The raw clock

The first estimate is pathwise. The lengths need not be independent of
the transitions used for learning. The second estimate uses a *finite*
dyadic sum and no independence of a selected snapshot and its cost.
-/

lemma log_root {x : ℝ} (hx : 0 ≤ x) : Real.log (1+x) ≤ 2 * Real.sqrt x := by
  have h : 1+x ≤ (1 + Real.sqrt x)^2 := by
    nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x]
  have hi := Real.log_le_log (show 0 < 1+x by linarith) h
  rw [Real.log_pow, Nat.cast_ofNat] at hi
  have hj := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.sqrt x by positivity)
  linarith

def skeleton_control_stmt : Prop :=
  ∀ (n : ℕ) (a L : ℕ → ℝ) (T : ℝ), (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ L i) →
    (∑ i ∈ range n, L i) ≤ T →
    (∑ i ∈ range n, Real.log (1 + 2*a i*L i))^2 ≤ 8*T*(∑ i ∈ range n, a i)

theorem skeleton_control : skeleton_control_stmt := by
  intro n a L T ha hl ht
  have law : ∀ i, 0 ≤ 2 * a i * L i :=
    fun i => mul_nonneg (mul_nonneg (by norm_num) (ha i)) (hl i)
  have hs : 0 ≤ ∑ i ∈ range n, Real.log (1 + 2*a i*L i) :=
    sum_nonneg fun i _ => Real.log_nonneg (le_add_of_nonneg_right (law i))
  have bound : (∑ i ∈ range n, Real.log (1 + 2*a i*L i)) ≤
      2 * ∑ i ∈ range n, Real.sqrt (2 * a i) * Real.sqrt (L i) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    have hi := log_root (law i)
    rw [Real.sqrt_mul (mul_nonneg (by norm_num) (ha i))] at hi
    exact hi
  have hc := sum_mul_sq_le_sq_mul_sq (range n) (fun i => Real.sqrt (2 * a i))
    (fun i => Real.sqrt (L i))
  have e1 : (∑ i ∈ range n, Real.sqrt (2 * a i)^2) = 2 * ∑ i ∈ range n, a i := by
    rw [mul_sum]
    exact sum_congr rfl (fun i _ => Real.sq_sqrt (mul_nonneg (by norm_num) (ha i)))
  have e2 : (∑ i ∈ range n, Real.sqrt (L i)^2) = ∑ i ∈ range n, L i :=
    sum_congr rfl (fun i _ => Real.sq_sqrt (hl i))
  rw [e1, e2] at hc
  have hu := hc.trans (mul_le_mul_of_nonneg_left ht
    (mul_nonneg (by norm_num) (sum_nonneg fun i _ => ha i)))
  apply (pow_le_pow_left₀ hs bound 2).trans
  rw [mul_pow]
  linarith

def clock_transfer_stmt : Prop :=
  ∀ (m : ℕ) (base T c C bad risk : ℝ) (charge snapshot : ℕ → ℝ),
    0 < T → 0 < c → 0 ≤ C → c*T ≤ base →
    (∀ j < m, 0 ≤ charge j ∧ charge j ≤ snapshot j ∧
      base * 2^j * snapshot j ≤ C) →
    risk ≤ bad + ∑ j ∈ range m, charge j →
    risk ≤ bad + 2*C/(c*T)

theorem clock_transfer : clock_transfer_stmt := by
  intro m base T c C bad risk charge snapshot ht hc hC hb hj h
  have hct := mul_pos hc ht
  have hp := hct.trans_le hb
  have hh : ∀ j < m, c*T*charge j ≤ (1/2 : ℝ)^j*C := by
    intro j hjm
    obtain ⟨h0, h1, h2⟩ := hj j hjm
    rw [one_div, inv_pow, le_inv_mul_iff₀ (show (0 : ℝ) < 2^j by positivity)]
    have h3 := mul_le_mul hb h1 h0 hp.le
    have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 2^j by positivity)
    linarith
  refine h.trans (add_le_add (le_refl _) ((le_div_iff₀ hct).mpr ?_))
  rw [mul_comm, mul_sum]
  apply (sum_le_sum (fun i hi => hh i (mem_range.mp hi))).trans
  rw [← sum_mul, geom_sum_eq (show (1/2 : ℝ) ≠ 1 by norm_num)]
  apply mul_le_mul_of_nonneg_right _ hC
  rw [div_le_iff_of_neg (show (1/2 : ℝ) - 1 < 0 by norm_num)]
  linarith [show 0 ≤ (1/2 : ℝ)^m by positivity]

/-- At most one start at any time. Index lag k starting at zero for a
duration of k+1 transitions. The start event can depend on earlier blocks. -/
def raw_direction_stmt : Prop :=
  ∀ (t : ℕ) (charge start cost : ℕ → ℝ) (K B : ℝ), 0 ≤ K →
    (∀ k, 0 ≤ cost k) → (∑ k ∈ range t, cost k) ≤ B →
    (∀ k < t, start k ≤ K ∧ charge k ≤ (1+start k)*cost k) →
    (∑ k ∈ range t, charge k) ≤ (1+K)*B

theorem raw_direction : raw_direction_stmt := by
  intro t charge start cost K B hk hn hb h
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (show 0 ≤ 1+K by linarith))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  obtain ⟨hu, hc⟩ := h i (mem_range.mp hi)
  exact hc.trans (mul_le_mul_of_nonneg_right (by linarith) (hn i))

/-! ## Couplings and moment bounds on a general probability space -/

open MeasureTheory

def dependent_snapshots_stmt : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (m : ℕ) (base T c C : ℝ) (bad risk : Ω → ℝ) (Z : ℕ → Ω → ℝ),
    0 < T → 0 < c → 0 ≤ C → c*T ≤ base →
    Integrable bad μ → Integrable risk μ → (∀ ω, 0 ≤ bad ω) →
    (∀ j < m, Integrable (Z j) μ ∧ (∀ ω, 0 ≤ Z j ω) ∧
        base * 2^j * (∫ ω, Z j ω ∂μ) ≤ C) →
    (∀ ω, risk ω ≤ bad ω ∨ ∃ j < m, risk ω = Z j ω) →
    (∫ ω, risk ω ∂μ) ≤ (∫ ω, bad ω ∂μ) + 2*C/(c*T)

theorem dependent_snapshots : dependent_snapshots_stmt := by
  intro Ω ms μ m base T c C bad risk Z ht hc hC hb ib ir hp hz hsel
  let f := fun j => ∫ ω, Z j ω ∂μ
  have hsi : ∀ j ∈ range m, Integrable (Z j) μ := fun j hj => (hz j (mem_range.mp hj)).1
  have hnp : ∀ j ∈ range m, ∀ ω, 0 ≤ Z j ω := fun j hj => (hz j (mem_range.mp hj)).2.1
  apply clock_transfer m base T c C _ _ f f ht hc hC hb
  · intro j hj
    exact ⟨integral_nonneg (hz j hj).2.1, le_rfl, (hz j hj).2.2⟩
  · have hi : Integrable (fun ω => ∑ j ∈ range m, Z j ω) μ := integrable_finset_sum _ hsi
    have hu : ∀ ω, risk ω ≤ bad ω + ∑ j ∈ range m, Z j ω := by
      intro ω
      rcases hsel ω with h | ⟨j,hj,he⟩
      · exact h.trans (le_add_of_nonneg_right (sum_nonneg fun i h => hnp i h ω))
      · rw [he]
        exact (single_le_sum (f := fun i => Z i ω) (fun i h => hnp i h ω) (mem_range.mpr hj)).trans
          (le_add_of_nonneg_left (hp ω))
    have h := integral_mono ir (ib.add hi) hu
    simp only [Pi.add_apply] at h
    rw [integral_add ib hi, integral_finset_sum _ hsi] at h
    exact h

/-- On a common transcript even a randomized predictor, using the
same private coins, must return the same answer. -/
def coupling_risk_stmt : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Set Ω) (x y : Ω → ℝ) (u v n a : ℝ), MeasurableSet E → 7/8 ≤ μ.real E →
    (∀ ω ∈ E, x ω = y ω) → Integrable (fun ω => (x ω - u)^2) μ →
    Integrable (fun ω => (y ω - v)^2) μ →
    0 ≤ n → a^2 ≤ n * (v-u)^2 → n * (∫ ω, (x ω - u)^2 ∂μ) ≤ a^2/64 →
    27 * a^2/64 ≤ n * (∫ ω, (y ω - v)^2 ∂μ)

theorem coupling_risk : coupling_risk_stmt := by
  intro Ω ms μ pm E x y u v n a hm hp hxy hx hy hn ha hb
  have hco : ∀ ω ∈ E, (v-u)^2/2 ≤ (x ω - u)^2 + (y ω - v)^2 := by
    intro ω hω
    rw [hxy ω hω]
    nlinarith [sq_nonneg (2 * y ω - u - v)]
  have hboth : Integrable (fun ω => (x ω - u)^2 + (y ω - v)^2) μ := hx.add hy
  have h := setIntegral_mono_on
    (show IntegrableOn (fun _ => (v-u)^2/2) E μ from (integrable_const _).integrableOn)
    hboth.integrableOn hm hco
  have h' := h.trans (setIntegral_le_integral hboth
    (Eventually.of_forall fun ω => add_nonneg (sq_nonneg _) (sq_nonneg _)))
  rw [setIntegral_const, smul_eq_mul, integral_add hx hy] at h'
  have ht := (mul_le_mul_of_nonneg_right hp
    (show 0 ≤ (v-u)^2/2 by positivity)).trans h'
  have hu := mul_le_mul_of_nonneg_left ht hn
  linarith

def unbounded_scaled_risk_stmt : Prop :=
  ∀ (r a : ℕ → ℝ) (n : ℕ → ℕ),
    (∀ k : ℕ, (k : ℝ) ≤ a k) → (∀ k, k ≤ n k) →
    (∀ k, 27 * (a k)^2 / 64 ≤ n k * r (n k)) →
    ¬ ∃ C : ℝ, ∃ N : ℕ, ∀ j ≥ N, (j : ℝ) * r j ≤ C

theorem unbounded_scaled_risk : unbounded_scaled_risk_stmt := by
  intro r a n ha hn hr
  rintro ⟨C,N,h⟩
  obtain ⟨k,hk⟩ := exists_nat_gt (64 * |C| + 1)
  let j := N+k
  have hj : N ≤ n j := (Nat.le_add_right _ _).trans (hn _)
  have hj' : (k : ℝ) ≤ j := Nat.cast_le.mpr (Nat.le_add_left k N)
  have hlo := (hr j).trans (h (n j) hj)
  have hgt := hk.trans_le (hj'.trans (ha j))
  nlinarith [le_abs_self C, abs_nonneg C, sq_nonneg (a j - 1)]

/-! ## Martingale orthogonality and pathwise stability

This section starts from pairwise orthogonality in expectation or an
already convergent sequence of cumulative innovations, respectively.
-/

open scoped InnerProductSpace

def orthogonal_noise_stmt : Prop :=
  ∀ {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure Ω) (ξ : ℕ → Ω → E)
    (C : ℝ), (∀ i j, Integrable (fun ω => ⟪ξ i ω, ξ j ω⟫_ℝ) μ) →
    (∀ i j, i ≠ j → (∫ ω, ⟪ξ i ω, ξ j ω⟫_ℝ ∂μ) = 0) →
    (∀ i, (∫ ω, ‖ξ i ω‖^2 ∂μ) ≤ C) →
    ∀ n, (∫ ω, ‖∑ i ∈ range n, ξ i ω‖^2 ∂μ) ≤ n*C

theorem orthogonal_noise : orthogonal_noise_stmt := by
  intro Ω E ms ne ns μ ξ C hi hzero hc n
  simp only [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum]
  have hint : ∀ i ∈ range n, Integrable
      (fun ω => ∑ j ∈ range n, ⟪ξ i ω, ξ j ω⟫_ℝ) μ := by
    intro i _
    exact integrable_finset_sum _ fun j _ => hi i j
  rw [integral_finset_sum _ hint]
  calc
    _ ≤ ∑ _i ∈ range n, C := by
      apply sum_le_sum
      intro i h
      rw [integral_finset_sum _ (fun j _ => hi i j)]
      rw [sum_eq_single_of_mem i h]
      · simpa only [real_inner_self_eq_norm_sq] using hc i
      · intro j _ hne
        exact hzero i j hne.symm
    _ = _ := by simp

/-- For a linear contraction perturbed by increments of a convergent
sequence M, subtract its tail first. The bound does not multiply the
length of the interval by the maximum tail. -/
def tail_bound_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →ₗ[ℝ] E) (e M : ℕ → E) (L : E) (a : ℕ → ℝ) (c B : ℝ),
    0 < c → 0 ≤ B → (∀ i, 0 ≤ a i ∧ c*a i ≤ 1) →
    (∀ i x, ‖x - a i • A x‖ ≤ (1-c*a i)*‖x‖) →
    (∀ x, ‖A x‖ ≤ B * ‖x‖) →
    (∀ i, e (i+1) = e i - a i • A (e i) + (M (i+1) - M i)) →
    ∀ (m : ℕ) (r : ℝ), 0 ≤ r → (∀ i ≥ m, ‖M i - L‖ ≤ r) →
    ∀ n, ‖e (m+n) - (M (m+n)-L)‖ ≤
      (∏ j ∈ range n, (1-c*a (m+j))) * ‖e m - (M m-L)‖ + B*r/c

theorem tail_bound : tail_bound_stmt := by
  intro E ne ns A e M L a c B hc hb ha hcon hop step m r hr ht n
  induction n with
  | zero =>
    simpa using le_add_of_nonneg_right
      (a := ‖e m - (M m-L)‖) (div_nonneg (mul_nonneg hb hr) hc.le)
  | succ n ih =>
    let k := m+n
    let y := M k-L
    let z := e k - y
    let q := 1-c*a k
    obtain ⟨ha0,ha1⟩ := ha k
    have hq : 0 ≤ q := sub_nonneg.mpr ha1
    have he : e (k+1) - (M (k+1)-L) = z - a k • A z - a k • A y := by
      dsimp [z,y]
      rw [step, map_sub, smul_sub]
      abel
    have hM : ‖a k • A y‖ ≤ a k*(B*r) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha0]
      exact mul_le_mul_of_nonneg_left
        ((hop y).trans (mul_le_mul_of_nonneg_left (ht k (Nat.le_add_right m n)) hb)) ha0
    rw [Nat.add_succ, he, prod_range_succ]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add ((hcon k z).trans (mul_le_mul_of_nonneg_left ih hq)) hM).trans ?_
    change q * _ + _ ≤ _ * q * _ + _
    dsimp [q]
    field_simp
    ring_nf
    exact le_rfl

def pathwise_limit_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →ₗ[ℝ] E) (e M : ℕ → E) (L : E) (a : ℕ → ℝ) (c B : ℝ),
    0 < c → 0 ≤ B → (∀ i, 0 ≤ a i ∧ c*a i ≤ 1) →
    (∀ i x, ‖x - a i • A x‖ ≤ (1-c*a i)*‖x‖) →
    (∀ x, ‖A x‖ ≤ B * ‖x‖) →
    (∀ i, e (i+1) = e i - a i • A (e i) + (M (i+1) - M i)) →
    (∀ m, Tendsto (fun n => ∏ j ∈ range n, (1-c*a (m+j))) atTop (𝓝 0)) →
    Tendsto M atTop (𝓝 L) → Tendsto e atTop (𝓝 0)

theorem pathwise_limit : pathwise_limit_stmt := by
  intro E ne ns A e M L a c B hc hb ha hcon hop step hprod hM
  rw [Metric.tendsto_atTop]
  intro ε hε
  let r := ε / (2*(1+B/c))
  have hr : 0 < r := by dsimp [r]; positivity
  have heps : r + B*r/c = ε/2 := by
    have hh : 0 < 1+B/c := by positivity
    dsimp [r]
    field_simp
  obtain ⟨m,hm⟩ := Metric.tendsto_atTop.mp hM r hr
  have ht : ∀ i ≥ m, ‖M i-L‖ ≤ r := by
    intro i hi
    simpa [dist_eq_norm] using (hm i hi).le
  have h := (hprod m).mul_const ‖e m - (M m-L)‖
  rw [zero_mul] at h
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp h (ε/2) (half_pos hε)
  refine ⟨m+N, ?_⟩
  intro i hi
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right m N).trans hi)
  have hh := hN n (Nat.le_of_add_le_add_left hi)
  rw [Real.dist_eq, sub_zero, abs_lt] at hh
  have ht' := tail_bound A e M L a c B hc hb ha hcon hop step m r hr.le ht n
  have hn := norm_sub_le (e (m+n) - (M (m+n)-L)) (-(M (m+n)-L))
  rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at hn
  rw [dist_zero_right]
  linarith [ht (m+n) (Nat.le_add_right m n)]

end

end StreamingTD

-- Public statement comparisons and dependency reports.
example : StreamingTD.reservoir_total_stmt := StreamingTD.reservoir_total
#print axioms StreamingTD.reservoir_total
example : StreamingTD.excursion_balance_stmt := StreamingTD.excursion_balance
#print axioms StreamingTD.excursion_balance
example : StreamingTD.rejection_law_stmt := StreamingTD.rejection_law
#print axioms StreamingTD.rejection_law
example : StreamingTD.stop_mass_stmt := StreamingTD.stop_mass
#print axioms StreamingTD.stop_mass
example : StreamingTD.emphatic_contraction_stmt := StreamingTD.emphatic_contraction
#print axioms StreamingTD.emphatic_contraction
example : StreamingTD.coercivity_stmt := StreamingTD.coercivity
#print axioms StreamingTD.coercivity
example : StreamingTD.projected_exists_unique_stmt := StreamingTD.projected_exists_unique
#print axioms StreamingTD.projected_exists_unique
example : StreamingTD.universal_approximation_stmt := StreamingTD.universal_approximation
#print axioms StreamingTD.universal_approximation
example : StreamingTD.second_moment_envelope_stmt := StreamingTD.second_moment_envelope
#print axioms StreamingTD.second_moment_envelope
example : StreamingTD.abel_identity_stmt := StreamingTD.abel_identity
#print axioms StreamingTD.abel_identity
example : StreamingTD.finite_averaging_stmt := StreamingTD.finite_averaging
#print axioms StreamingTD.finite_averaging
example : StreamingTD.skeleton_control_stmt := StreamingTD.skeleton_control
#print axioms StreamingTD.skeleton_control
example : StreamingTD.clock_transfer_stmt := StreamingTD.clock_transfer
#print axioms StreamingTD.clock_transfer
example : StreamingTD.raw_direction_stmt := StreamingTD.raw_direction
#print axioms StreamingTD.raw_direction
example : StreamingTD.dependent_snapshots_stmt := StreamingTD.dependent_snapshots
#print axioms StreamingTD.dependent_snapshots
example : StreamingTD.coupling_risk_stmt := StreamingTD.coupling_risk
#print axioms StreamingTD.coupling_risk
example : StreamingTD.unbounded_scaled_risk_stmt := StreamingTD.unbounded_scaled_risk
#print axioms StreamingTD.unbounded_scaled_risk
example : StreamingTD.orthogonal_noise_stmt := StreamingTD.orthogonal_noise
#print axioms StreamingTD.orthogonal_noise
example : StreamingTD.tail_bound_stmt := StreamingTD.tail_bound
#print axioms StreamingTD.tail_bound
example : StreamingTD.pathwise_limit_stmt := StreamingTD.pathwise_limit
#print axioms StreamingTD.pathwise_limit
